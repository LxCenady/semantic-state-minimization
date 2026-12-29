import Distinguished
import Mathlib.Computability.Halting

/-! A genuine computability boundary for uniform synthesis. A family
of total primitive recursive Boolean queries has degree zero throughout,
yet no computable procedure can bound the onset of even one collision. -/
namespace SSM.NoUniform
open Nat.Partrec (Code)
open Nat.Partrec.Code SSM.Semantic

def seen (c : Code) (t : ℕ) := (evaln t c 0).isSome
def ask (c : Code) (x : Counts 1) := seen c (x 0)
def unary (t : ℕ) : Counts 1 := fun _ => t

theorem seen_prim : Primrec fun p : Code × ℕ => seen p.1 p.2 :=
  Primrec.option_isSome.comp (evaln_prim.comp
    ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem seen_iff (c : Code) : (eval c 0).Dom ↔ ∃ t, seen c t = true := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨t,ht⟩ := evaln_complete.mp h
    exact ⟨t,Option.isSome_iff_exists.mpr ⟨a,ht⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp ht
    exact ⟨a,evaln_sound h⟩

theorem seen_mono {c : Code} {s t : ℕ} (le : s ≤ t) (h : seen c s = true) :
    seen c t = true := by
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨a,evaln_mono le ha⟩

theorem stabilizes (c : Code) : ∃ b, ∀ t, b ≤ t → seen c t = seen c b := by
  by_cases e : ∃ t, seen c t = true
  · obtain ⟨b,h⟩ := e
    exact ⟨b,fun _ le => (seen_mono le h).trans h.symm⟩
  · push_neg at e
    exact ⟨0,fun t _ => (Bool.eq_false_iff.mpr (e t)).trans (Bool.eq_false_iff.mpr (e 0)).symm⟩

theorem zero_degree (c : Code) : degree (ask c) = 0 := by
  obtain ⟨T,dist,eq⟩ := attained (ask c)
  rw [← eq,Finset.card_eq_zero]
  by_contra ne
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  have onT (a : ℕ) : On T (unary a) :=
    fun i hi => False.elim (hi ((Subsingleton.elim j i) ▸ hj))
  obtain ⟨b,h⟩ := stabilizes c
  have same : Future (ask c) (unary b) (unary (b+1)) := by
    intro z
    simp only [ask,unary,Pi.add_apply]
    exact (h _ (by omega)).trans (h _ (by omega)).symm
  have bad : b = b+1 := congrFun (dist _ _ (onT _) (onT _) same) 0
  omega

theorem collision_decides {c : Code} {a b : ℕ} (lt : a < b)
    (eq : Future (ask c) (unary a) (unary b)) :
    (eval c 0).Dom ↔ seen c a = true := by
  rw [seen_iff]
  refine ⟨?_,fun h => ⟨a,h⟩⟩
  rintro ⟨t,h⟩
  have loop (j : ℕ) : seen c (a+j*(b-a)) = seen c a := by
    induction j with
    | zero => simp
    | succ j ih =>
      have r : seen c (a+j*(b-a)) = seen c (b+j*(b-a)) := eq (unary (j*(b-a)))
      rw [Nat.succ_mul,show a+(j*(b-a)+(b-a)) = b+j*(b-a) by omega,← r,ih]
  rw [← loop t]
  have le := Nat.le_mul_of_pos_right t (show 0 < b-a by omega)
  exact seen_mono (by omega) h

theorem no_collision_bound :
    ¬ ∃ B : Code → ℕ, Computable B ∧ ∀ c, ∃ a b : ℕ, a ≤ B c ∧ a < b ∧
      Future (ask c) (unary a) (unary b) := by
  rintro ⟨B,comp,h⟩
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c => seen c (B c),seen_prim.to_comp.comp (Computable.id.pair comp),?_⟩
  funext c
  obtain ⟨a,b,le,lt,eq⟩ := h c
  exact propext ⟨fun h => seen_mono le ((collision_decides lt eq).mp h),
    fun e => (seen_iff c).mpr ⟨B c,e⟩⟩

/-- No computable upper bound on *any* sufficient number of finite
states, even on this promised degree-zero family. -/
theorem no_state_bound :
    ¬ ∃ B : Code → ℕ, Computable B ∧ ∀ c,
      ∃ (C : Type) (_ : Fintype C) (init : C) (step : C → Fin 1 → C) (read : C → Bool),
        Fintype.card C ≤ B c ∧
        ∀ u : Word 1, read (u.foldl step init) = ask c (hist u) := by
  rintro ⟨B,comp,machine⟩
  apply no_collision_bound
  refine ⟨B,comp,?_⟩
  intro c
  obtain ⟨C,fin,init,step,read,small,correct⟩ := machine c
  letI : Fintype C := fin
  let u (i : Fin (B c+1)) := realize (unary i.val)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (u i).foldl step init) (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le small)
  have rel := reflects_all _ init step read correct ((u i).length+(u j).length)
    (u i) (u j) (by omega) (by omega) eq
  simp only [u,realizes] at rel
  rcases lt_or_gt_of_ne ne with a|a
  · exact ⟨i,j,Nat.le_of_lt_succ i.isLt,a,rel⟩
  · exact ⟨j,i,Nat.le_of_lt_succ j.isLt,a,fun z => (rel z).symm⟩

def expose (c : Code) (x : Counts 1) : ℕ := cond (seen c (x 0)) (x 0) 0

theorem expose_prim : Primrec fun p : Code × ℕ => expose p.1 (unary p.2) :=
  Primrec.cond seen_prim Primrec.snd (Primrec.const 0)

theorem positive_iff (c : Code) : 0 < degree (expose c) ↔ (eval c 0).Dom := by
  rw [seen_iff]
  constructor
  · intro pos
    by_contra h
    push_neg at h
    obtain ⟨S,dist,eq⟩ := attained (expose c)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (eq.symm ▸ pos)
    have all (i : Fin 1) : i ∈ S := (Subsingleton.elim j i) ▸ hj
    have onS (x : Counts 1) : On S x := fun i hi => False.elim (hi (all i))
    have e : Future (expose c) (unary 0) (unary 1) := by
      intro z
      simp [expose,fun a => Bool.eq_false_iff.mpr (h a)]
    have bad : (0:ℕ) = 1 := congrFun (dist _ _ (onS _) (onS _) e) 0
    omega
  · rintro ⟨k,hk⟩
    have dist : Distinguished (expose c) {0} := by
      intro x y _ _ rel
      have e := rel (unary k)
      simp only [expose,Pi.add_apply,unary,seen_mono (Nat.le_add_left k _) hk,cond_true] at e
      funext i
      rw [Subsingleton.elim i 0]
      omega
    simpa using distinguished_le _ _ dist

theorem no_degree_test : ¬ ComputablePred (fun c => 0 < degree (expose c)) :=
  fun h => ComputablePred.halting_problem 0 (h.of_eq positive_iff)

end SSM.NoUniform
#print axioms SSM.NoUniform.seen_prim
#print axioms SSM.NoUniform.zero_degree
#print axioms SSM.NoUniform.no_state_bound
#print axioms SSM.NoUniform.no_degree_test
