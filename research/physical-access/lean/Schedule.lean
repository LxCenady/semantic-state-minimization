import Joint

/-!
An exact finite threshold. For a sum over a hidden nonempty set of pages,
when the cache alphabet has fewer letters than the page alphabet it must
already index a full schedule cover. With a whole-answer reply, this
condition is sufficient. No large-product argument is needed.
-/
noncomputable section
open scoped Classical
namespace E82.Schedule
open Finset
variable {C I J P Y M : Type} [Fintype C] [Fintype P] [Fintype Y] [AddCommGroup Y]
  {K : ℕ} {pages : I → Finset P} {T : J → Finset P}

def PlanCover (pages : I → Finset P) (T : J → Finset P) (C : Type) (K : ℕ) : Prop :=
  ∃ plan : C → Fin K → I, ∀ path : Fin K → J, ∃ c : C,
    ∀ i, T (path i) ⊆ pages (plan c i)

/-- Each plan missing any required page is correct on at most one out
of every |Y| page assignments. A single assignment defeats ALL missing
plans for a fixed bank and selector, even for a very wide reply. -/
theorem evade (code : Joint.Code pages T Y M C K) (few : Fintype.card C < Fintype.card Y)
    (i : Fin K) (j : J) :
    ∃ x : P → Y, ∀ c : C,
      code.out c i (code.send c i j x) = ∑ u ∈ T j, x u →
      T j ⊆ pages (code.plan c i) := by
  let U := Fintype.card Y ^ Fintype.card P
  let bad := univ.filter fun c : C => ¬ T j ⊆ pages (code.plan c i)
  let good := fun c : C => SumLower.success (T j)
    (fun x => code.out c i (code.send c i j x))
  have small (c : C) (hc : c ∈ bad) : (good c).card * Fintype.card Y ≤ U := by
    obtain ⟨u, hu, missing⟩ := not_subset.mp (mem_filter.mp hc).2
    have h := SumLower.injection_bound (T j) u hu
      (fun x => code.out c i (code.send c i j x)) (fun _ => ())
      (fun x y _ other => congrArg (code.out c i) (code.localRead c i j x y
        fun k hk => other k (fun h => missing (h ▸ hk))))
    simpa only [Fintype.card_unit, one_mul, good, U] using h
  by_contra! no
  have sub : (univ : Finset (P → Y)) ⊆ bad.biUnion good := by
    intro x _
    obtain ⟨c, correct, miss⟩ := no x
    exact mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, miss⟩,
      mem_filter.mpr ⟨mem_univ _, correct⟩⟩
  have pos : 0 < U := Nat.pow_pos Fintype.card_pos
  have impossible : U * Fintype.card Y < U * Fintype.card Y := by
    calc
      _ = (univ : Finset (P → Y)).card * Fintype.card Y := by
        rw [card_univ, Fintype.card_fun]
      _ ≤ (∑ c ∈ bad, (good c).card) * Fintype.card Y :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ ≤ ∑ _c ∈ bad, U := by rw [sum_mul]; exact sum_le_sum small
      _ = bad.card * U := by simp
      _ < Fintype.card Y * U :=
        Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (card_le_univ bad) few) pos
      _ = _ := Nat.mul_comm _ _
  exact (lt_irrefl _ impossible)

theorem necessary (code : Joint.Code pages T Y M C K)
    (few : Fintype.card C < Fintype.card Y) : PlanCover pages T C K := by
  refine ⟨code.plan, fun path => ?_⟩
  choose x hx using fun i => evade code few i (path i)
  let db := fun i => (path i, x i)
  exact ⟨code.install db, fun i => hx i (code.install db) (code.ok db i)⟩

omit [Fintype C] [Fintype P] [Fintype Y] in
theorem sufficient (h : PlanCover pages T C K) :
    Nonempty (Joint.Code pages T Y Y C K) := by
  obtain ⟨plan, covers⟩ := h
  choose label hits using covers
  let install := fun db : Fin K → J × (P → Y) => label (fun i => (db i).1)
  let send := fun (c : C) (i : Fin K) (j : J) (v : P → Y) =>
    if T j ⊆ pages (plan c i) then ∑ u ∈ T j, v u else 0
  refine ⟨⟨install,plan,send,fun _ _ y => y,?_,?_⟩⟩
  · intro c i j x y same
    unfold send
    split
    · rename_i h
      exact sum_congr rfl fun u hu => same u (h hu)
    · rfl
  · intro x i
    exact if_pos (hits (fun i => (x i).1) i)

theorem plan_iff (few : Fintype.card C < Fintype.card Y) :
    Nonempty (Joint.Code pages T Y Y C K) ↔ PlanCover pages T C K :=
  ⟨fun ⟨code⟩ => necessary code few, sufficient⟩

/-- For one bank and a full reply, store the whole answer OR index a
schedule cover. This disjunction is also necessary, even for coded caches. -/
theorem single_iff [Nonempty I] :
    Nonempty (Joint.Code pages T Y Y C 1) ↔
      Fintype.card Y ≤ Fintype.card C ∨ PlanCover pages T C 1 := by
  constructor
  · intro h
    rcases le_or_gt (Fintype.card Y) (Fintype.card C) with enough | few
    · exact Or.inl enough
    · exact Or.inr ((plan_iff few).mp h)
  · rintro (enough | cov)
    · obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le enough
      let decode := Function.extend emb (fun y : Y => y) (fun _ => (0 : Y))
      let install := fun x : Fin 1 → J × (P → Y) => emb (∑ u ∈ T (x 0).1, (x 0).2 u)
      refine ⟨⟨install,fun _ _ => Classical.arbitrary I, fun _ _ _ _ => 0,
        fun c _ _ => decode c,fun _ _ _ _ _ _ => rfl, ?_⟩⟩
      intro x i
      rw [Subsingleton.elim i 0]
      exact emb.injective.extend_apply _ _ _
    · exact sufficient cov

end E82.Schedule
#print axioms E82.Schedule.evade
#print axioms E82.Schedule.necessary
#print axioms E82.Schedule.sufficient
#print axioms E82.Schedule.plan_iff
#print axioms E82.Schedule.single_iff
