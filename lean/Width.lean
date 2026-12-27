import Std

-- Fixed order, one bit of presence per atom. Projection tables forget row ids.
namespace Width

abbrev Row := Nat → Prop
abbrev Family := Row → Prop

def Adj (r : Row) (x y : Nat) :=
  x < y ∧ r x ∧ r y ∧ ∀ z, x < z → z < y → ¬ r z

def Edge (F : Family) (x y : Nat) := ∃ r, F r ∧ Adj r x y

def DegreeLE (F : Family) (d : Nat) :=
  ∀ x, ∃ s : List Nat, s.length ≤ d ∧ ∀ y, Edge F x y → y ∈ s

def Covered (F G : Family) (k : Nat) :=
  ∀ t : List Nat, t.length ≤ k → ∀ r, F r →
    ∃ u, G u ∧ ∀ i ∈ t, r i ↔ u i

theorem first {r : Row} {x y : Nat} (lt : x < y) (hx : r x) (hy : r y) :
    ∃ z, z ≤ y ∧ Adj r x z := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : ∃ z, x < z ∧ z < y ∧ r z
    · obtain ⟨z,hxz,hzy,hz⟩ := h
      obtain ⟨w,hw,e⟩ := ih z hzy hxz hz
      exact ⟨w,by omega,e⟩
    · exact ⟨y,Nat.le_refl _,lt,hx,hy,fun i hxi hiy hi => h ⟨i,hxi,hiy,hi⟩⟩

theorem transfer {F G : Family} {d x y : Nat}
    (deg : DegreeLE F d) (proj : Covered F G (d+1))
    (prev : ∀ z, z < y → Edge G x z → Edge F x z)
    (e : Edge F x y) : Edge G x y := by
  obtain ⟨s,hs,all⟩ := deg x
  have mem := all y e
  have pos : 0 < s.length := List.length_pos_of_mem mem
  have len : (x :: y :: s.erase y).length ≤ d+1 := by
    rw [List.length_cons,List.length_cons,List.length_erase_of_mem mem]
    omega
  obtain ⟨r,hr,hxy,hx,hy,skip⟩ := e
  obtain ⟨u,hu,matchRow⟩ := proj _ len r hr
  have a := (matchRow x (by simp)).mp hx
  have b := (matchRow y (by simp)).mp hy
  obtain ⟨z,hz,adj⟩ := first hxy a b
  by_cases eq : z = y
  · subst z
    exact ⟨u,hu,adj⟩
  · have earlier := prev z (by omega) ⟨u,hu,adj⟩
    have inside := (List.mem_erase_of_ne eq).mpr (all z earlier)
    have rz := (matchRow z (by simp [inside])).mpr adj.2.2.1
    exact False.elim (skip z adj.1 (by omega) rz)

theorem sufficient {F G : Family} {d : Nat}
    (a : DegreeLE F d) (b : DegreeLE G d)
    (p : Covered F G (d+1)) (q : Covered G F (d+1)) (x y : Nat) :
    Edge F x y ↔ Edge G x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    exact ⟨transfer a p (fun z h => (ih z h).mpr),
           transfer b q (fun z h => (ih z h).mp)⟩

-- Two families on positions 0,...,d. Remove the only row giving edge (0,d).
def full (d : Nat) : Family := fun r => ∀ i, r i → i ≤ d
def minus (d : Nat) : Family := fun r => full d r ∧ ¬ Adj r 0 d

theorem missing (d : Nat) (t : List Nat) (len : t.length ≤ d) :
    ∃ j, j ≤ d ∧ j ∉ t := by
  induction d generalizing t with
  | zero =>
    have h : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨0,Nat.le_refl _,by simp [h]⟩
  | succ n ih =>
    by_cases h : n+1 ∈ t
    · obtain ⟨j,hj,absent⟩ := ih (t.erase (n+1)) (by
        rw [List.length_erase_of_mem h]
        omega)
      exact ⟨j,by omega,fun m =>
        absent ((List.mem_erase_of_ne (by omega : j ≠ n+1)).mpr m)⟩
    · exact ⟨n+1,Nat.le_refl _,h⟩

theorem blind (d : Nat) : Covered (full d) (minus d) d := by
  intro t len r hr
  by_cases h : Adj r 0 d
  · obtain ⟨j,hj,out⟩ := missing d t len
    let u : Row := fun i => if i = j then ¬ r i else r i
    have range : full d u := by
      intro i hi
      by_cases eq : i = j
      · exact eq.symm ▸ hj
      · exact hr i (by simpa [u,eq] using hi)
    have no : ¬ Adj u 0 d := by
      intro e
      by_cases a : 0 = j
      · exact (by simpa [u,a] using e.2.1 : ¬ r 0) h.2.1
      by_cases b : d = j
      · exact (by simpa [u,b] using e.2.2.1 : ¬ r d) h.2.2.1
      have absent := h.2.2.2 j (by omega) (by omega)
      exact e.2.2.2 j (by omega) (by omega) (by simpa [u] using absent)
    refine ⟨u,⟨range,no⟩,?_⟩
    intro i hi
    have ne : i ≠ j := fun eq => out (eq ▸ hi)
    simp [u,ne]
  · exact ⟨r,⟨hr,h⟩,fun _ _ => Iff.rfl⟩

theorem bounded {F : Family} {d : Nat} (h : ∀ r, F r → full d r) :
    DegreeLE F d := by
  intro x
  refine ⟨List.range' 1 d,by simp,?_⟩
  rintro y ⟨r,hr,lt,_,hy,_⟩
  have top := h r hr y hy
  simp only [List.mem_range']
  exact ⟨y-1,by omega,by simp; omega⟩

theorem necessary {d : Nat} (pos : d > 0) :
    ∃ F G, DegreeLE F d ∧ DegreeLE G d ∧ Covered F G d ∧ Covered G F d ∧
      Edge F 0 d ∧ ¬ Edge G 0 d := by
  refine ⟨full d,minus d,bounded (fun _ h => h),bounded (fun _ h => h.1),
    blind d,fun _ _ r h => ⟨r,h.1,fun _ _ => Iff.rfl⟩,?_,?_⟩
  · exact ⟨fun i => i = 0 ∨ i = d,fun i hi => by omega,
           pos,Or.inl rfl,Or.inr rfl,fun i lo hi h => by omega⟩
  · rintro ⟨r,hr,e⟩
    exact hr.2 e

#print axioms sufficient
#print axioms necessary
end Width
