import MapEnvelope

/-! Realize any monotone family of rational subspaces supported face by
face. This also permits changing the amount of adaptive information while
keeping every fixed counter map, including its width and coefficients. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n k : ℕ} {Y Z : Type}

abbrev Family (n : ℕ) := Face n → Submodule ℚ (Space n)

def Regular (H : Family n) := Monotone H ∧ ∀ S, ∀ v ∈ H S, On S v

variable (H : Family n)

def tests (S : Face n) : Counter n n := (projection_exists (H S)).choose

theorem tests_zero (S : Face n) (v : Space n) :
    tests H S v = 0 ↔ v ∈ H S := (projection_exists (H S)).choose_spec v

def realize (x : Counts n) := (supp x,tests H (supp x) (vec x))

theorem realize_future (reg : Regular H) {x y : Counts n} {S : Face n}
    (hx : supp x = S) (hy : supp y = S) (hv : vec x - vec y ∈ H S) :
    Future (realize H) x y := by
  intro z
  have add (a b : Counts n) : supp (a+b) = supp a ∪ supp b := by
    ext
    simp [supp,Nat.add_eq_zero_iff]
    tauto
  unfold realize
  rw [add,add,hx,hy,Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  rw [← sub_eq_zero,← map_sub,tests_zero,vec_add,vec_add,add_sub_add_right_eq_sub]
  exact reg.1 Finset.subset_union_left hv

theorem realize_hidden (reg : Regular H) : hidden (realize H) = H := by
  funext S
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hx,_,h,rfl⟩
    have now : realize H x = realize H y := by simpa using h 0
    obtain ⟨hxy,he⟩ := Prod.mk.inj now
    apply reg.1 (on_iff.mp hx)
    rw [hxy] at he
    rw [← tests_zero,map_sub,hxy,he,sub_self]
  · intro v hv
    obtain ⟨b,x,y,hb,hx,hy,e⟩ := rational_difference S v (reg.2 S v hv)
    apply ((hidden (realize H) S).smul_mem_iff
      (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
    let t : Counts n := fun i => if i ∈ S then 1 else 0
    have ex : supp (x+t) = S := pad_support hx
    have ey : supp (y+t) = S := pad_support hy
    have delta : vec (x+t) - vec (y+t) = (b:ℚ) • v := by
      rw [vec_add,vec_add,add_sub_add_right_eq_sub,e]
    apply Submodule.subset_span
    refine ⟨x+t,y+t,on_iff.mpr ex.le,on_iff.mpr ey.le,realize_future H reg ex ey ?_,delta.symm⟩
    rw [delta]
    exact Submodule.smul_mem _ _ hv

variable (f : Counts n → Y) (g : Counts n → Z)

theorem hidden_regular : Regular (hidden f) :=
  ⟨fun _ _ s => hidden_mono f s,fun _ _ h => hidden_on f h⟩

theorem representable :
    (∃ (X : Type) (q : Counts n → X), hidden q = H) ↔ Regular H := by
  constructor
  · rintro ⟨_,q,rfl⟩
    exact hidden_regular q
  · exact fun r => ⟨_,realize H,realize_hidden H r⟩

def Same := ∀ w : ℕ, ∀ A : Counter n w, Online f A ↔ Online g A

theorem same_good : Same f g ↔ ∀ v, Good f v ↔ Good g v := by
  constructor
  · intro eq v
    have a : Transfers f g := fun w A => (eq w A).mp
    have b : Transfers g f := fun w A => (eq w A).mpr
    exact ⟨(transfers_iff f g).mp a v,(transfers_iff g f).mp b v⟩
  · intro e w A
    simp only [online_good,e]

theorem degree_anti (h : hidden f ≤ hidden g) : degree g ≤ degree f := by
  obtain ⟨S,s,eq⟩ := attained g
  apply (intrinsic_degree f).2
  exact ⟨S,(distinguished_iff f S).mpr
    (bot_unique ((h S).trans ((distinguished_iff g S).mp s).le)),eq⟩

end
end SSM.MapCore

#print axioms SSM.MapCore.representable
#print axioms SSM.MapCore.same_good
#print axioms SSM.MapCore.degree_anti
