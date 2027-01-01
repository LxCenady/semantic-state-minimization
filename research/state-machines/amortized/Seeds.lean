import Disclosure
noncomputable section
open Finset Split
namespace FDStar
variable {n : ℕ}

lemma period (x : W n) (j : ℕ) (i : Fin (n+1)) :
    ((@rot n)^[j] x) i = x ⟨(i.val+j)%(n+1),Nat.mod_lt _ (by omega)⟩ := by
  induction j generalizing x with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih]
    simp [rot,Nat.mod_add_mod,Nat.add_assoc]

lemma periodic (x : W n) : (@rot n)^[n+1] x = x := by
  funext i
  simp [period,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

lemma seeds (n : ℕ) :
    ∃ D, Starts (spin n) D ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ i j : ℕ,
      (@rot n)^[i] x = (@rot n)^[j] y → x = y := by
  classical
  let e := Fintype.equivFin (W n)
  let D := univ.filter fun x : W n => ∀ i : ℕ, e x ≤ e (rot^[i] x)
  have minimal (x : W n) : ∃ i, ∀ j, e (rot^[i] x) ≤ e (rot^[j] x) := by
    let T := univ.filter (fun y => ∃ j, rot^[j] x = y)
    obtain ⟨y,hy,hh⟩ := exists_min_image T e
      ⟨x,mem_filter.mpr ⟨mem_univ _,0,rfl⟩⟩
    obtain ⟨j,rfl⟩ := (mem_filter.mp hy).2
    exact ⟨j,fun i => hh _ (mem_filter.mpr ⟨mem_univ _,i,rfl⟩)⟩
  have undo (i : ℕ) (x : W n) : rot^[n*i] (rot^[i] x) = x := by
    rw [← Function.iterate_add_apply,← Nat.succ_mul,Function.iterate_mul,
      show (@rot n)^[n+1] = id from funext periodic]
    simp
  refine ⟨D,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := minimal x
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,fun j => by rw [← Function.iterate_add_apply]; exact hi _⟩,
      n*i,undo i x⟩
  · intro x hx y hy i j he
    apply e.injective
    apply le_antisymm
    · have h := (mem_filter.mp hx).2 (n*j+i)
      rwa [Function.iterate_add_apply,he,undo] at h
    · have h := (mem_filter.mp hy).2 (n*i+j)
      rwa [Function.iterate_add_apply,← he,undo] at h

def short (n k : ℕ) : Finset (W n) := by
  classical exact univ.filter fun x => ∃ i : Fin k, 0 < i.val ∧ rot^[i.val] x = x
lemma short_count (n k : ℕ) : (short n k).card ≤ k * 8^k := by
  classical
  have ex (x : ↥(short n k)) : ∃ i : Fin k, 0 < i.val ∧ rot^[i.val] x.val = x.val := by
    have h := x.property
    unfold short at h
    exact (mem_filter.mp h).2
  choose i hi hp using ex
  let g (x : ↥(short n k)) : Fin k × (Fin k → L) :=
    (i x,fun j => (rot^[j.val] x.val) 0)
  have hg : Function.Injective g := by
    intro x y h
    have he : i x = i y := congrArg Prod.fst h
    have step (z : ↥(short n k)) (d t : ℕ) (hd : i z = d) :
        rot^[t] z.val = rot^[t%d] z.val := by
      have hr : rot^[d] z.val = z.val := by rw [← hd];exact hp z
      conv_lhs => rw [← Nat.mod_add_div t d, Function.iterate_add_apply,Function.iterate_mul,
        Function.iterate_fixed hr]
    apply Subtype.ext
    funext j
    have ht : j.val % (i y).val < k := (Nat.mod_lt _ (hi y)).trans (i y).isLt
    have hh : (rot^[j.val % (i y).val] x.val) 0 = (rot^[j.val % (i y).val] y.val) 0 :=
      congrFun (congrArg Prod.snd h) ⟨_,ht⟩
    rw [← step x _ _ (congrArg Fin.val he),← step y _ _ rfl,read_rot,read_rot] at hh
    simpa [Nat.mod_eq_of_lt j.isLt] using hh
  simpa [L,B,Fintype.card_fun] using Fintype.card_le_of_injective g hg

lemma few_seeds (n k : ℕ) :
    ∃ D, Starts (spin n) D ∧ D.card * k ≤ 8^(n+1) + k*8^k*k := by
  classical
  obtain ⟨D,hd,hu⟩ := seeds n
  let S := D \ short n k
  let f (p : W n × ℕ) := rot^[p.2] p.1
  have hc (x : W n) (hx : x ∈ S) (i j : ℕ) (hj : j < k) (hij : i < j)
      (h : rot^[i] x = rot^[j] x) : False := by
    have hv : rot^[j-i] x = x := by
      apply ((spin n).injective.iterate i)
      change rot^[i] (rot^[j-i] x) = rot^[i] x
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le hij.le,h]
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,⟨j-i,by omega⟩,by simp;omega,hv⟩)
  have hf : Set.InjOn f ↑(S ×ˢ range k) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hxy := hu x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 i j he
    subst y
    rcases lt_trichotomy i j with h|h|h
    · exact (hc x hx i j (mem_range.mp hj) h he).elim
    · rw [h]
    · exact (hc x hx j i (mem_range.mp hi) h he.symm).elim
  have h1 := card_le_univ ((S ×ˢ range k).image f)
  rw [card_image_iff.mpr hf,card_product,card_range,
    show Fintype.card (W n) = 8^(n+1) by simp [W,L,B,Fintype.card_fun]] at h1
  have h2 : D.card ≤ S.card + k*8^k := by
    have h3 := card_sdiff_add_card D (short n k)
    have h4 := card_le_card (subset_union_left (s₁ := D) (s₂ := short n k))
    unfold S
    have h5 := short_count n k
    omega
  exact ⟨D,hd,(Nat.mul_le_mul_right k h2).trans (by rw [add_mul];exact Nat.add_le_add_right h1 _)⟩
#print axioms few_seeds
end FDStar
