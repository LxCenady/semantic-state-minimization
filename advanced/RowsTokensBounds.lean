import RowsTokens

/-! Preserve the state bounds and online quantifiers under conversion
between savings and actual minimum token costs. -/
namespace SSM.Rows.Menu
open SSM.Exposed SSM.Window
noncomputable section
open scoped Classical
variable {I A Y Z : Type} {L K : ℕ} [Fintype I] [Fintype A] (d : I → Dictionary A L)

omit [Fintype I] [Fintype A] in
theorem score_cast (xs : Batch A) (i : I) :
    score (profile d) xs i = (score (d i).savings xs : ℤ) := by
  induction xs with
  | nil => simp [score]
  | cons w xs ih =>
    change (profile d w + score (profile d) xs) i =
      (((d i).savings w + score (d i).savings xs : ℤ) : ℚ)
    rw [Pi.add_apply,ih,Int.cast_add]
    rfl

omit [Fintype I] in
theorem score_id (pos : 0 < K) (w : Stream A) (i : I) :
    score (profile d) (rows w) i + (costs d w i : ℚ) =
      (textLength (pooled K (rows w)) : ℚ) := by
  rw [textLength_pooled pos,score_cast]
  exact_mod_cast cost_identity d w i

theorem token_profile_upper (N K : ℕ) (pos : 0 < K) :
    (Fintype.card ((controller d).State N K) : ℝ) ≤
      (Fintype.card (controller d).Control * ((4:ℝ)*(L+1)) ^ Fintype.card I) *
      realScale N K ^ rho (profile d) K ∧
    ∃ (init : (controller d).State N K)
      (update : (controller d).State N K → Option A → (controller d).State N K)
      (decode : (controller d).State N K → Table A → I → ℕ),
      ∀ w : Stream A, w.length ≤ N →
        decode (w.foldl update init) (pooled K (rows w)) = costs d w := by
  obtain ⟨init,step,read,ok⟩ := (profile_upper d N K).2
  refine ⟨real_upper d N K,init,step,
    fun z t i => ⌊(textLength t : ℚ) - read z t i⌋₊,?_⟩
  intro w len
  funext i
  dsimp only
  rw [ok w len,← score_id d pos w i,add_sub_cancel_left,Nat.floor_natCast]

theorem token_profile_lower (N K : ℕ) (pos : 0 < K) {S : Type} [Fintype S]
    (encode : Stream A → S) (read : S → ℕ → Table A → I → ℕ)
    (ok : ∀ w, w.length ≤ N → read (encode w) w.length (pooled K (rows w)) = costs d w) :
    realScale N K ^ rho (profile d) K ≤
      ((2:ℝ) * factor (Fintype.card I) (Fintype.card (State d))) ^ Fintype.card I *
        Fintype.card S := by
  apply real_lower d N K encode (fun z l t i => (textLength t : ℚ) - read z l t i)
  intro w len
  funext i
  rw [ok w len,← score_id d pos w i,add_sub_cancel_right]

variable [Nonempty I]

def TokenBounds (r : Reference d) (legal : (I → ℕ) → Z → Prop) :=
  ∃ U D : ℝ, 0 < U ∧ 0 < D ∧ ∀ N K : ℕ, 0 < K →
    ((Fintype.card (Storage d r N K):ℝ) ≤ U * realScale N K ^ rho (selected d r) K ∧
      ∃ (init : Storage d r N K) (step : Storage d r N K → Option A → Storage d r N K)
        (read : Storage d r N K → Table A → Z), ∀ w : Stream A, w.length ≤ N →
        legal (costs d w) (read (w.foldl step init) (pooled K (rows w)))) ∧
    ∀ (S : Type) [Fintype S] (encode : Stream A → S) (read : S → ℕ → Table A → Z),
      Online K encode →
      (∀ w, w.length ≤ N → legal (costs d w) (read (encode w) w.length (pooled K (rows w)))) →
      realScale N K ^ rho (selected d r) K ≤ D * Fintype.card S

theorem convert_bounds {r : Reference d} {legal : (I → ℤ) → Y → Prop}
    {target : (I → ℕ) → Z → Prop} (h : Bounds d r legal)
    (toCost : Table A → Y → Z) (toSaving : Table A → Z → Y)
    (right : ∀ k : ℕ, 0 < k → ∀ w y, legal (values d w) y →
      target (costs d w) (toCost (pooled k (rows w)) y))
    (left : ∀ k : ℕ, 0 < k → ∀ w z, target (costs d w) z →
      legal (values d w) (toSaving (pooled k (rows w)) z)) :
    TokenBounds d r target := by
  obtain ⟨U,D,u,v,H⟩ := h
  refine ⟨U,D,u,v,?_⟩
  intro N K pos
  obtain ⟨⟨bound,init,step,read,ok⟩,low⟩ := H N K
  refine ⟨⟨bound,init,step,fun z t => toCost t (read z t),
    fun w hw => right K pos _ _ (ok w hw)⟩,?_⟩
  intro S fs encode reply online valid
  exact low S encode (fun z l t => toSaving t (reply z l t)) online
    (fun w hw => left K pos _ _ (valid w hw))

theorem token_outputs :
    TokenBounds d none Minimum ∧ Nonempty (maxima d) ∧
    ∀ j : maxima d, TokenBounds d (some j) Cheapest ∧ TokenBounds d (some j) Minimizers := by
  obtain ⟨val,nonempty,all⟩ := row_outputs d
  refine ⟨convert_bounds d val (fun t y => ((textLength t : ℤ) - y).toNat)
    (fun t k => (textLength t : ℤ) - k) (fun _ => minimum_of_value d)
      (fun _ => value_of_minimum d),nonempty,?_⟩
  intro j
  exact ⟨convert_bounds d (all j).1 (fun _ => id) (fun _ => id)
      (fun _ _ w i => (wins_iff_cheapest d w i).mp)
      (fun _ _ w i => (wins_iff_cheapest d w i).mpr),
    convert_bounds d (all j).2 (fun _ => id) (fun _ => id)
      (fun _ _ w B => (winners_iff_minimizers d w B).mp)
      (fun _ _ w B => (winners_iff_minimizers d w B).mpr)⟩

end
end SSM.Rows.Menu
#print axioms SSM.Rows.Menu.token_profile_upper
#print axioms SSM.Rows.Menu.token_profile_lower
#print axioms SSM.Rows.Menu.token_outputs
