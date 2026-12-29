import RelativeCore

/-! Upper bound by finite descent through translated coordinate faces. -/
namespace SSM.Relative
noncomputable section
open SSM.Semantic SSM.Growth
open scoped Classical BigOperators
variable {n : ℕ} {Y Z : Type} (f : Counts n → Y) (g : Counts n → Z)

/-- Measure the image of the old hidden space in the target quotient.
Only this subspace needs to be separated within an old class. -/
theorem probe (S : Face n) :
    ∃ A : Counter n (localRank f g S),
      ∀ v ∈ hidden f S, A v = 0 → v ∈ hidden g S := by
  let V := variation f g S
  obtain ⟨p,hp⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let e : V ≃ₗ[ℚ] Space (localRank f g S) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Space,localRank,V])
  refine ⟨e.toLinearMap.comp (p.comp (observe g S)),?_⟩
  intro v hv hz
  let w : V := ⟨observe g S v, Submodule.mem_map.mpr ⟨v,hv,rfl⟩⟩
  have eq : p (observe g S v) = w := LinearMap.congr_fun hp w
  change e (p (observe g S v)) = 0 at hz
  rw [eq,← map_zero e] at hz
  exact (observe_zero _ _ _).mp (congrArg Subtype.val (e.injective hz))

theorem values {k : ℕ} (A : Counter n k) :
    ∃ C : ℕ, ∀ N, ((ball n N).image (fun x => A (vec x))).card ≤ C*(N+1)^k := by
  let M := LinearMap.toMatrix' A
  obtain ⟨C,hC⟩ := vector_upper M
  have h : M.rank ≤ k := by simpa using M.rank_le_card_height
  refine ⟨C, fun N => le_trans ?_ ((hC N).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)))⟩
  unfold ball reached
  rw [Finset.image_image]
  have eq : (fun x => A (vec x)) ∘ hist = totals M := funext fun w => (matrix_totals A w).symm
  rw [eq]

def core (b : Counts n) (S : Face n) (p : Policy) (N : ℕ) (a : Counts n) :=
  ((domain f b S N a).filter (fun x => S ⊆ large p x)).image (fun x => residual g (b+x))

theorem core_bound (b : Counts n) (S : Face n) (p : Policy) (ok : SoundPolicy (residual g b) p) :
    ∃ C : ℕ, ∀ N a, (core f g b S p N a).card ≤ C*(N+1)^cost f g := by
  obtain ⟨A,hA⟩ := probe (residual f b) (residual g b) S
  obtain ⟨C,hC⟩ := values A
  refine ⟨Fintype.card (Label p n)*C,?_⟩
  intro N a
  let symbols := (ball n N).image (fun x => A (vec x))
  let all := (Finset.univ : Finset (Label p n)) ×ˢ symbols
  have cover : (core f g b S p N a).card ≤ all.card := by
    have win (v) (hv : v ∈ core f g b S p N a) :
        ∃ x ∈ ball n N, On S x ∧ Future f (b+x) a ∧ S ⊆ large p x ∧
          residual g (b+x) = v := by
      simpa only [core,domain,Finset.mem_image,Finset.mem_filter,and_assoc] using hv
    choose! x hx onx rel sub out using win
    refine Finset.card_le_card_of_injOn (fun v => (label p (x v), A (vec (x v)))) ?_ ?_
    · intro v hv
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨_,hx v hv,rfl⟩⟩
    · intro v hv w hw he
      have lb := congrArg Prod.fst he
      have val : A (vec (x v)) = A (vec (x w)) := congrArg Prod.snd he
      have eq : Future (residual f b) (x v) (x w) :=
        (shifted _ _ _ _).mpr (fun z => (rel v hv z).trans (rel w hw z).symm)
      have mem : vec (x v) - vec (x w) ∈ hidden (residual f b) S :=
        Submodule.subset_span ⟨_,_,onx v hv,onx w hw,eq,rfl⟩
      have rej := hA _ mem (by rw [map_sub,val,sub_self])
      have same := ok _ _ lb (hidden_mono _ (sub v hv) rej)
      exact (out v hv).symm.trans (((residual_eq _ _ _).mpr
        ((shifted _ _ _ _).mp same)).trans (out w hw))
  refine cover.trans ?_
  rw [Finset.card_product, Finset.card_univ, mul_assoc]
  exact Nat.mul_le_mul_left _ ((hC N).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_cost f g b S))))

def single (i : Fin n) (k : ℕ) : Counts n := fun j => if j = i then k else 0

/-- A shallow coordinate is frozen in the context. Its value, not just its
presence or absence, may change the local dimension. -/
theorem slice_bound (S : Face n) :
    ∀ b, ∃ C : ℕ, ∀ N a, (answers f g b S N a).card ≤ C*(N+1)^cost f g := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro b
    obtain ⟨p,hp⟩ := policy_exists (residual g b)
    obtain ⟨D,hD⟩ := core_bound f g b S p hp
    let I := {i // i ∈ S} × Fin p.bound
    let sub (i : I) := S.erase i.1.val
    let pos (i : I) := b + single i.1.val i.2.val
    choose C hC using fun i : I =>
      ih (sub i) (Finset.erase_ssubset i.1.property) (pos i)
    refine ⟨D + ∑ i, C i,?_⟩
    intro N a
    let next (i : I) := answers f g (pos i) (sub i) N a
    have cover : answers f g b S N a ⊆
        core f g b S p N a ∪ Finset.univ.biUnion next := by
      intro v hv
      obtain ⟨x,hx,onx,rel,rfl⟩ := (mem_answers _ _ _ _ _ _ _).mp hv
      by_cases full : S ⊆ large p x
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_ball _ _).mpr hx,onx,rel⟩,full⟩,rfl⟩)
      obtain ⟨j,hj,hsmall⟩ := Finset.not_subset.mp full
      rw [large_iff,not_le] at hsmall
      let i : I := (⟨j,hj⟩,⟨x j,hsmall⟩)
      let y : Counts n := fun k => if k = j then 0 else x k
      have decomp : x = single j (x j) + y := by
        funext k
        by_cases h : k = j <;> simp [single,y,h]
      have build : pos i + y = b+x := by
        change b + single j (x j) + y = b+x
        rw [add_assoc, ← decomp]
      have len : mass y ≤ N := by
        rw [decomp,mass_add] at hx
        omega
      have onY : On (sub i) y := by
        intro k hk
        by_cases h : k = j
        · simp [y,h]
        have off : k ∉ S := fun e => hk (Finset.mem_erase.mpr ⟨h,e⟩)
        simp [y,h,onx k off]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        (mem_answers _ _ _ _ _ _ _).mpr ⟨y,len,onY,by rwa [build],by rw [build]⟩⟩)
    apply (Finset.card_le_card cover).trans
    apply (Finset.card_union_le _ _).trans
    rw [add_mul,Finset.sum_mul]
    exact Nat.add_le_add (hD N a) (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => hC i N a))

theorem upper : ∃ C : ℕ, ∀ N, ambiguity f g N ≤ C*(N+1)^cost f g := by
  obtain ⟨C,hC⟩ := slice_bound f g Finset.univ 0
  exact ⟨C,fun N => Finset.sup_le fun a _ => hC N a⟩

end
end SSM.Relative
