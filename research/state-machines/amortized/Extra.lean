import Partition
import Fibre
noncomputable section
open Finset Split FDRelation
namespace FDStar
variable {n : ℕ} {S : Type}

def act (p : Equiv.Perm (W n)) (x : X n) : Option Act → X n
  | some a => f x a
  | none => Sum.map p id x

lemma original (n : ℕ) : Covered (@f n) o observe 2 rel := by
  refine ⟨startH,?_,?_⟩
  · intro s x
    cases x with
    | inl => exact fun h => by change s = 0 at h; subst s; rfl
    | inr i => fin_cases s <;> fin_cases i <;> simp [o,rel,observe]
  · intro s a
    fin_cases s
    · cases a with
      | rot =>
        refine ⟨fun _ => 0,?_⟩
        rintro (x|i) hx
        · exact ⟨0,rfl⟩
        · simp [rel] at hx
      | showC =>
        refine ⟨fun _ => 0,?_⟩
        rintro (x|i) hx
        · exact ⟨0,rfl⟩
        · simp [rel] at hx
      | test j u v diff =>
        refine ⟨![(if j then 2 else 1),3],?_⟩
        rintro (x|i) hx
        · simp only [f]
          by_cases hu : x 0 = u
          · exact ⟨0,by cases j <;> simp [hu,lo,c,rel]⟩
          · by_cases hv : x 0 = v
            · exact ⟨0,by cases j <;> simp [hv,Ne.symm diff,hi,c,rel]⟩
            · exact ⟨1,by simp [hu,hv,c,rel]⟩
        · simp [rel] at hx
    · apply smallRow startH _ a (c n 0) (c n 1)
      rintro (x|i) <;> simp [rel,c]
    · apply smallRow startH _ a (c n 1) (c n 2)
      rintro (x|i) <;> simp [rel,c]
    · apply smallRow startH _ a (c n 3) (c n 3)
      rintro (x|i) <;> simp [rel,c]

theorem hist_exact (p : Equiv.Perm (W n)) :
    Realizable (act p) o observe 2 ∧
    ∀ (S : Type) [Fintype S] (r : S → Fin 3), Realizable (act p) o r 2 → 4 ≤ Fintype.card S := by
  constructor
  · apply (cover_iff _ _ _).mpr
    refine ⟨rel,startH,(original n).2.1,?_⟩
    intro s a
    cases a with
    | some a => exact (original n).2.2 s a
    | none => exact ⟨fun _ => s,by rintro (x|i) hx <;> exact ⟨0,hx⟩⟩
  · intro T _ r h
    obtain ⟨C,hc⟩ := (cover_iff _ _ _).mp h
    exact hist_lower ((cover_iff _ _ _).mpr
      ⟨C,hc.1,hc.2.1,fun s a => hc.2.2 s (some a)⟩)

def spin (n : ℕ) : Equiv.Perm (W n) :=
  Equiv.ofBijective rot ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y he
    funext i
    have hh := congrFun he (⟨(i.val+n)%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1))
    simpa only [rot,Nat.mod_add_mod,Nat.add_assoc,Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt,Fin.eta] using hh, rfl⟩)

theorem root_cell {π : Equiv.Perm (W n)} {z : X n → S} {r : S → Fin 3}
    (H : FDBlock.Canon (act π) o 2 z r) (s : S) :
    (FDBlock.cell (fun x : W n => z (root x)) s).card ≤ 2^(2*n+1) := by
  classical
  have h : Fixed z r := ⟨H.1,H.2.1,fun s a => H.2.2 s (some a)⟩
  let p := fun x : W n => z (root x)
  obtain ⟨d,hd⟩ : ∃ d : S → B → S, ∀ x : W n, ∃ i, p (rot x) = d (p x) i := by
    have rows (s : S) := h.2.2 s .rot
    choose d hd using rows
    exact ⟨d,fun x => hd (p x) (root x) rfl⟩
  choose e he using hd
  obtain ⟨b,hb⟩ := tag h

  let U := FDBlock.cell p s
  let pack (x : ↥U) : (Fin (n+1) → B) × (Fin n → B) :=
    (fun i => b ((@rot n)^[i.val] x.val), fun i => e ((@rot n)^[i.val] x.val))
  have hi : Function.Injective pack := by
    intro ⟨x,hx⟩ ⟨y,hy⟩ eq
    have init : p x = p y := (FDBlock.mem_cell.mp hx).trans (FDBlock.mem_cell.mp hy).symm
    have tagEq (i : Fin (n+1)) : b ((@rot n)^[i.val] x) = b ((@rot n)^[i.val] y) :=
      congrArg (fun a => a.1 i) eq
    have edgeEq (i : Fin n) : e ((@rot n)^[i.val] x) = e ((@rot n)^[i.val] y) :=
      congrArg (fun a => a.2 i) eq
    have same (k : ℕ) (hk : k ≤ n) : p ((@rot n)^[k] x) = p ((@rot n)^[k] y) := by
      induction k with
      | zero => exact init
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',he,he,ih (by omega)]
        exact congrArg _ (edgeEq ⟨k,hk⟩)
    apply Subtype.ext
    change x = y
    funext i
    have eq' := hb _ _ (same i.val (by omega)) (tagEq i)
    simpa only [read_rot,Nat.mod_eq_of_lt i.isLt,Fin.eta] using eq'

  have hh := Fintype.card_le_of_injective pack hi
  simpa only [U,p,B,Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,← pow_add,show n+1+n = 2*n+1 by omega] using hh

#print axioms hist_exact
#print axioms root_cell
end FDStar
