import Schedule

/-!
Loss from the finite cover of any remaining block persists in a
joint code. Fix a head input, restrict to labels correct on that head,
and use a smaller code on the tail. Count these restrictions with the
head-selector certificate. This works without independent cache cells.
-/
noncomputable section
open scoped Classical
namespace E82.Slice
open Finset
variable {C I J P Y M : Type} [Fintype C] [Fintype J] [Fintype P] [Fintype Y]
  [Fintype M] [AddCommGroup Y] {K : ℕ} {pages : I → Finset P} {T : J → Finset P}

def survivors (code : Joint.Code pages T Y M C (K+1)) (x : J × (P → Y)) : Finset C :=
  univ.filter fun c =>
    code.out c 0 (code.send c 0 x.1 x.2) = ∑ u ∈ T x.1, x.2 u

/-- Keep only labels able to answer the fixed first bank. -/
def restrictHead (code : Joint.Code pages T Y M C (K+1)) (x : J × (P → Y)) :
    Joint.Code pages T Y M (↥(survivors code x)) K where
  install z := ⟨code.install (Fin.cons x z), mem_filter.mpr ⟨mem_univ _, by
    simpa only [Fin.cons_zero] using code.ok (Fin.cons x z) 0⟩⟩
  plan c i := code.plan c.val i.succ
  send c i := code.send c.val i.succ
  out c i := code.out c.val i.succ
  localRead c i := code.localRead c.val i.succ
  ok z i := by simpa only [Fin.cons_succ] using code.ok (Fin.cons x z) i.succ

theorem sum_survivors (code : Joint.Code pages T Y M C (K+1)) (d : ℕ)
    (full : ∀ j, (T j).Nonempty)
    (cap : ∀ p, (univ.filter fun j => T j ⊆ pages p).card ≤ d) :
    (∑ x, (survivors code x).card) * Fintype.card Y ≤
      Fintype.card C * (Fintype.card J + (Fintype.card M - 1)*d) *
        Fintype.card Y ^ Fintype.card P := by
  let ok := fun c : C => SumLower.successPairs T
    (fun j v => code.out c 0 (code.send c 0 j v))
  have eq : (∑ x, (survivors code x).card) = ∑ c, (ok c).card := by
    calc
      _ = ∑ x : J × (P → Y), ∑ c : C,
          if code.out c 0 (code.send c 0 x.1 x.2) = ∑ u ∈ T x.1, x.2 u then 1 else 0 := by
        simp only [survivors, sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_comm]; simp only [ok, SumLower.successPairs, sum_boole, Nat.cast_id]
  rw [eq, sum_mul]
  calc
    _ ≤ ∑ _c : C, (Fintype.card J + (Fintype.card M - 1)*d) *
        Fintype.card Y ^ Fintype.card P := sum_le_sum fun c _ =>
      SumLower.total_bound T (pages (code.plan c 0)) d full
        (code.send c 0) (fun _ => code.out c 0) (code.localRead c 0) (cap _)
    _ = _ := by simp [mul_assoc]

/-- Any s-bank lower bound L on the label count survives with the
full fractional growth factor for all other banks. -/
theorem lift_block (pages : I → Finset P) (T : J → Finset P) (Y M : Type)
    [Fintype Y] [Fintype M] [AddCommGroup Y] (d L s : ℕ)
    (full : ∀ j, (T j).Nonempty)
    (cap : ∀ p, (univ.filter fun j => T j ⊆ pages p).card ≤ d)
    (base : ∀ (B : Type) [Fintype B], Joint.Code pages T Y M B s → L ≤ Fintype.card B)
    (k : ℕ) (B : Type) [Fintype B] (code : Joint.Code pages T Y M B (s+k)) :
    L * (Fintype.card J * Fintype.card Y)^k ≤
      Fintype.card B * (Fintype.card J + (Fintype.card M - 1)*d)^k := by
  induction k generalizing B with
  | zero => simpa only [pow_zero, mul_one] using base B code
  | succ k ih =>
    let N := Fintype.card J * Fintype.card Y
    let D := Fintype.card J + (Fintype.card M - 1)*d
    let U := Fintype.card Y ^ Fintype.card P
    have h (x : J × (P → Y)) : L * N^k ≤ (survivors code x).card * D^k := by
      simpa only [Fintype.card_coe] using ih _ (restrictHead code x)
    have all : (Fintype.card J * U) * (L * N^k) ≤ (∑ x, (survivors code x).card) * D^k := by
      rw [sum_mul]
      have hs := sum_le_sum (s := univ) (fun x _ => h x)
      simpa [U, Fintype.card_prod, Fintype.card_fun] using hs
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < U from Nat.pow_pos Fintype.card_pos)
    calc
      _ = (Fintype.card J * U) * (L * N^k) * Fintype.card Y := by
        rw [pow_succ]; unfold N; ac_rfl
      _ ≤ (∑ x, (survivors code x).card) * D^k * Fintype.card Y :=
        Nat.mul_le_mul_right _ all
      _ = (∑ x, (survivors code x).card) * Fintype.card Y * D^k := by ac_rfl
      _ ≤ Fintype.card B * D * U * D^k :=
        Nat.mul_le_mul_right _ (sum_survivors code d full cap)
      _ = _ := by rw [pow_succ]; unfold D; ac_rfl

/-- Any single-bank lower bound L on the label count survives with the
full fractional growth factor for all other banks. -/
theorem lift_lower (pages : I → Finset P) (T : J → Finset P) (Y M : Type)
    [Fintype Y] [Fintype M] [AddCommGroup Y] (d L : ℕ)
    (full : ∀ j, (T j).Nonempty)
    (cap : ∀ p, (univ.filter fun j => T j ⊆ pages p).card ≤ d)
    (base : ∀ (B : Type) [Fintype B], Joint.Code pages T Y M B 1 → L ≤ Fintype.card B)
    (k : ℕ) (B : Type) [Fintype B] (code : Joint.Code pages T Y M B (k+1)) :
    L * (Fintype.card J * Fintype.card Y)^k ≤
      Fintype.card B * (Fintype.card J + (Fintype.card M - 1)*d)^k := by
  rw [Nat.add_comm k 1] at code
  exact lift_block pages T Y M d L 1 full cap base k B code

theorem schedule_lower (h d k : ℕ) (full : ∀ j, (T j).Nonempty)
    (cap : ∀ p, (univ.filter fun j => T j ⊆ pages p).card ≤ d)
    (hard : ∀ (B : Type) [Fintype B], Schedule.PlanCover pages T B 1 → h ≤ Fintype.card B)
    (code : Joint.Code pages T Y M C (k+1)) :
    min h (Fintype.card Y) * (Fintype.card J * Fintype.card Y)^k ≤
      Fintype.card C * (Fintype.card J + (Fintype.card M - 1)*d)^k := by
  refine lift_lower pages T Y M d _ full cap ?_ k C code
  intro B _ proto
  rcases lt_or_ge (Fintype.card B) (Fintype.card Y) with few | enough
  · exact (min_le_left _ _).trans (hard B (Schedule.necessary proto few))
  · exact (min_le_right _ _).trans enough

omit [Fintype J] [Fintype M] in
/-- If there are too few labels to cover one bank's paths, pick a path
in EACH bank that all labels miss. Then each label succeeds on at most
1 / |Y|^K of assignments, no matter how wide the message. -/
theorem avoid_all (h : ℕ)
    (hard : ∀ (B : Type) [Fintype B], Schedule.PlanCover pages T B 1 → h ≤ Fintype.card B)
    (code : Joint.Code pages T Y M C K) :
    min h (Fintype.card Y ^ K) ≤ Fintype.card C := by
  rcases le_or_gt h (Fintype.card C) with many | few
  · exact (min_le_left _ _).trans many
  have evade (i : Fin K) : ∃ j, ∀ c : C, ¬ T j ⊆ pages (code.plan c i) := by
    by_contra! all
    apply (not_le.mpr few)
    apply hard
    refine ⟨fun c _ => code.plan c i, fun path => ?_⟩
    obtain ⟨c,hc⟩ := all (path 0)
    exact ⟨c, fun a => by rw [Subsingleton.elim a 0]; exact hc⟩
  choose path missing using evade
  let U := Fintype.card Y ^ Fintype.card P
  let edge := fun c i => SumLower.success (T (path i))
    (fun x => code.out c i (code.send c i (path i) x))
  let box := fun c => Fintype.piFinset (edge c)
  have bound (c : C) (i : Fin K) : (edge c i).card * Fintype.card Y ≤ U := by
    obtain ⟨u, hu, miss⟩ := not_subset.mp (missing i c)
    have hm := SumLower.injection_bound (T (path i)) u hu
      (fun x => code.out c i (code.send c i (path i) x)) (fun _ => ())
      (fun x y _ other => congrArg (code.out c i) (code.localRead c i (path i) x y
        fun a ha => other a (fun e => miss (e ▸ ha))))
    simpa only [Fintype.card_unit, one_mul, edge, U] using hm
  have small (c : C) : (box c).card * Fintype.card Y ^ K ≤ U ^ K := by
    dsimp only [box]
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ i, ((edge c i).card * Fintype.card Y) := by
        rw [prod_mul_distrib]; simp
      _ ≤ ∏ _i : Fin K, U := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => bound c i)
      _ = _ := by simp
  have sub : (univ : Finset (Fin K → P → Y)) ⊆ univ.biUnion box := by
    intro x _
    let db := fun i => (path i, x i)
    refine mem_biUnion.mpr ⟨code.install db, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    exact fun i => mem_filter.mpr ⟨mem_univ _, code.ok db i⟩
  have pos : 0 < U := Nat.pow_pos Fintype.card_pos
  apply (min_le_right _ _).trans
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := K) pos)
  calc
    _ = (univ : Finset (Fin K → P → Y)).card * Fintype.card Y ^ K := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Nat.mul_comm]
    _ ≤ (∑ c : C, (box c).card) * Fintype.card Y ^ K :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _c : C, U ^ K := by rw [sum_mul]; exact sum_le_sum fun c _ => small c
    _ = _ := by simp

/-- A tunable tail trades an integral floor against fractional growth.
The assertion holds simultaneously for every s+k decomposition. -/
theorem block_lower (h d s k : ℕ) (full : ∀ j, (T j).Nonempty)
    (cap : ∀ p, (univ.filter fun j => T j ⊆ pages p).card ≤ d)
    (hard : ∀ (B : Type) [Fintype B], Schedule.PlanCover pages T B 1 → h ≤ Fintype.card B)
    (code : Joint.Code pages T Y M C (s+k)) :
    min h (Fintype.card Y ^ s) * (Fintype.card J * Fintype.card Y)^k ≤
      Fintype.card C * (Fintype.card J + (Fintype.card M - 1)*d)^k :=
  lift_block pages T Y M d _ s full cap (fun _ _ proto => avoid_all h hard proto) k C code

end E82.Slice
#print axioms E82.Slice.lift_block
#print axioms E82.Slice.avoid_all
#print axioms E82.Slice.block_lower
#print axioms E82.Slice.sum_survivors
#print axioms E82.Slice.lift_lower
#print axioms E82.Slice.schedule_lower
