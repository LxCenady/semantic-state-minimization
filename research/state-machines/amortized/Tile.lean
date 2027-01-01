import Blocks
noncomputable section
open Finset
namespace FDStar
variable {V : Type} [DecidableEq V] {x y z : V} {s p : Equiv.Perm V}
variable {col : V → Split.L} {R : Finset V}

def signature (s p : Equiv.Perm V) (col : V → Split.L) (x : V) :=
  (col x,decide (s x = x),decide (p x = x),decide (p x = s x))

lemma tile (hx : star s p x ⊆ R) (hy : star s p y ⊆ R) (hz : star s p z ⊆ R)
    (hxy : Disjoint (star s p x) (star s p y)) (hxz : Disjoint (star s p x) (star s p z))
    (hyz : Disjoint (star s p y) (star s p z))
    (sig : signature s p col x = signature s p col y) :
    ∃ T ⊆ R, ∃ P, Good s p col T P ∧ 2*P.card+1 ≤ T.card ∧ T.card ≤ 7 := by
  simp only [signature,Prod.mk.injEq,decide_eq_decide] at sig
  obtain ⟨hc,hs,hp,he⟩ := sig
  have xy (a b) (ha : a = x ∨ a = s x ∨ a = p x) (hb : b = y ∨ b = s y ∨ b = p y) : a ≠ b :=
    fun eq => disjoint_left.mp hxy (show a ∈ star s p x by simpa [star] using ha)
      (by rw [eq];simpa [star] using hb)
  have xz (a) (ha : a = x ∨ a = s x ∨ a = p x) : a ≠ z :=
    fun eq => disjoint_left.mp hxz (show a ∈ star s p x by simpa [star] using ha)
      (by rw [eq];simp [star])
  have yz (a) (ha : a = y ∨ a = s y ∨ a = p y) : a ≠ z :=
    fun eq => disjoint_left.mp hyz (show a ∈ star s p y by simpa [star] using ha)
      (by rw [eq];simp [star])
  have hne := xy x y (Or.inl rfl) (Or.inl rfl)
  have hz1 := xz x (Or.inl rfl)
  have hz2 := yz y (Or.inl rfl)
  let B := ({x,y,z} : Finset V)
  let C := ({s x,s y} : Finset V)
  let D := ({p x,p y} : Finset V)
  have bc : B.card = 3 := by simp [B,hne,hz1,hz2]
  have cc : C.card = 2 := by simp [C,hne]
  have dc : D.card = 2 := by simp [D,hne]
  have bs : B ⊆ R := by simp [Finset.insert_subset_iff,B,hx (by simp [star] : x ∈ star s p x), hy (by simp [star] : y ∈ star s p y),hz (by simp [star] : z ∈ star s p z)]
  have cs : C ⊆ R := by simp [Finset.insert_subset_iff,C,hx (by simp [star] : s x ∈ star s p x), hy (by simp [star] : s y ∈ star s p y)]
  have ds : D ⊆ R := by simp [Finset.insert_subset_iff,D,hx (by simp [star] : p x ∈ star s p x), hy (by simp [star] : p y ∈ star s p y)]
  have cb (h : s x ≠ x) : Disjoint B C := by
    have h' := mt hs.mpr h
    simp [B,C,disjoint_left,Ne.symm h,Ne.symm h',
      xy x (s y) (by simp) (by simp), Ne.symm (xy (s x) y (by simp) (by simp)),
      Ne.symm (xz (s x) (by simp)), Ne.symm (yz (s y) (by simp))]
  have db (h : p x ≠ x) : Disjoint B D := by
    have h' := mt hp.mpr h
    simp [B,D,disjoint_left,Ne.symm h,Ne.symm h',
      xy x (p y) (by simp) (by simp), Ne.symm (xy (p x) y (by simp) (by simp)),
      Ne.symm (xz (p x) (by simp)), Ne.symm (yz (p y) (by simp))]
  have cd (h : p x ≠ s x) : Disjoint C D := by
    have h' := mt he.mpr h
    simp [C,D,disjoint_left,Ne.symm h,Ne.symm h',hne,
      xy (s x) (p y) (by simp) (by simp),Ne.symm (xy (p x) (s y) (by simp) (by simp))]
  have aux : ∃ T ⊆ R, ∃ P, Good s p col T P ∧ Disjoint B T ∧
      2*P.card ≤ T.card ∧ T.card ≤ 4 ∧ (s x = x ∨ C ∈ P) ∧ (p x = x ∨ D ∈ P) := by
    by_cases a : s x = x
    · by_cases b : p x = x
      · exact ⟨∅,empty_subset _,∅,by constructor <;> simp,by simp,by simp,by simp,.inl a,.inl b⟩
      · exact ⟨D,ds,{D},tiny dc.le,db b,by simp [dc],by omega,.inl a,.inr (by simp)⟩
    · by_cases b : p x = x
      · exact ⟨C,cs,{C},tiny cc.le,cb a,by simp [cc],by omega,.inr (by simp),.inl b⟩
      · by_cases h : p x = s x
        · have eq : D = C := by simp only [D,C,h,he.mp h]
          exact ⟨C,cs,{C},tiny cc.le,cb a,by simp [cc],by omega,.inr (by simp),.inr (by simp [eq])⟩
        · have m := card_union_of_disjoint (cd h)
          refine ⟨_,union_subset cs ds,_,separate (tiny cc.le) (tiny dc.le) (cd h),
            disjoint_union_right.mpr ⟨cb a,db b⟩,?_,by omega,.inr (by simp),.inr (by simp)⟩
          have hh := card_union_le ({C} : Finset (Finset V)) {D}
          simp only [card_singleton] at hh
          omega
  obtain ⟨T,ht,P,hg,hd,h1,h2,ha,hb⟩ := aux
  have safe : Safe s p col (insert B P) B := by
    refine .inr ⟨x,y,z,rfl,hc,?_,?_⟩
    · rcases ha with a|a
      · exact ⟨B,by simp,by simp [B,a],by simp [B,hs.mp a]⟩
      · exact ⟨C,mem_insert_of_mem a,by simp [C],by simp [C]⟩
    · rcases hb with a|a
      · exact ⟨B,by simp,by simp [B,a],by simp [B,hp.mp a]⟩
      · exact ⟨D,mem_insert_of_mem a,by simp [D],by simp [D]⟩
  have h3 := card_union_of_disjoint hd
  have h4 := card_insert_le B P
  exact ⟨_,union_subset bs ht,_,prepend hg hd safe,by omega,by omega⟩
end FDStar
