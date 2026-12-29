import MapCore

/-! Realizability of the least hidden family with a given fixed-map semantics.
It gives the *largest* unrestricted state exponent among these queries. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n k : ℕ} {Y Z : Type}

variable (f : Counts n → Y)

def project (S : Face n) : Counter n n := (projection_exists (envelope f S)).choose

theorem project_zero (S : Face n) (v : Space n) :
    project f S v = 0 ↔ v ∈ envelope f S :=
  (projection_exists (envelope f S)).choose_spec v

/-- Tag a support by the projection associated with its pruned kernel. -/
def canonical (x : Counts n) := (supp x,project f (supp x) (vec x))

theorem envelope_mono {S T : Face n} (sub : S ⊆ T) :
    envelope f S ≤ envelope f T := hidden_mono f (core_mono f sub)

theorem canonical_future {x y : Counts n} {S : Face n}
    (hx : supp x = S) (hy : supp y = S) (hv : vec x - vec y ∈ envelope f S) :
    Future (canonical f) x y := by
  intro z
  have add (a b : Counts n) : supp (a+b) = supp a ∪ supp b := by
    ext
    simp [supp,Nat.add_eq_zero_iff]
    tauto
  unfold canonical
  rw [add,add,hx,hy,Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  rw [← sub_eq_zero,← map_sub,project_zero,vec_add,vec_add,add_sub_add_right_eq_sub]
  exact envelope_mono f Finset.subset_union_left hv

theorem canonical_hidden (S : Face n) : hidden (canonical f) S = envelope f S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,y,hx,_,h,rfl⟩
    have now : canonical f x = canonical f y := by simpa using h 0
    obtain ⟨hxy,he⟩ := Prod.mk.inj now
    apply envelope_mono f (on_iff.mp hx)
    rw [hxy] at he
    rw [← project_zero,map_sub,hxy,he,sub_self]
  · intro v hv
    have onv : On S v := hidden_on f (envelope_le f _ hv)
    obtain ⟨b,x,y,hb,hx,hy,e⟩ := rational_difference S v onv
    apply ((hidden (canonical f) S).smul_mem_iff
      (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
    let t : Counts n := fun i => if i ∈ S then 1 else 0
    have ex : supp (x+t) = S := pad_support hx
    have ey : supp (y+t) = S := pad_support hy
    have delta : vec (x+t) - vec (y+t) = (b:ℚ) • v := by
      rw [vec_add,vec_add,add_sub_add_right_eq_sub,e]
    apply Submodule.subset_span
    refine ⟨x+t,y+t,on_iff.mpr ex.le,on_iff.mpr ey.le,canonical_future f ex ey ?_,delta.symm⟩
    rw [delta]
    exact Submodule.smul_mem _ _ hv

theorem canonical_good (v : Space n) : Good (canonical f) v ↔ Good f v := by
  unfold Good
  rw [canonical_hidden]
  refine ⟨fun h => envelope_le f _ h,fun h => ?_⟩
  rw [← span_good]
  exact Submodule.subset_span ⟨on_support.mpr (Finset.Subset.refl _),h⟩

theorem canonical_maps (A : Counter n k) :
    Online f A ↔ Online (canonical f) A := by
  simp only [online_good,canonical_good]

theorem least_family :
    IsLeast {h : Face n → Submodule ℚ (Space n) |
      ∃ (Z : Type) (g : Counts n → Z), Transfers f g ∧ hidden g = h} (envelope f) := by
  refine ⟨⟨_,canonical f,fun _ _ => (canonical_maps f _).mp,funext (canonical_hidden f)⟩,?_⟩
  rintro _ ⟨_,g,h,rfl⟩ S
  exact le_trans ((transfers_envelope f g).mp h S) (envelope_le g S)

theorem envelope_bottom (S : Face n) : envelope f S = ⊥ ↔ core f S = ∅ := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := (stable_iff f _).mp (stable f S)
    have zero : v ∈ envelope f S := by
      rw [envelope,← eq]
      exact hv
    rw [h,Submodule.mem_bot] at zero
    rw [← eq,zero]
    simp [support]
  · intro h
    apply bot_unique
    intro v hv
    have hsub := on_support.mp (hidden_on f hv)
    rw [h] at hsub
    rw [Submodule.mem_bot]
    funext i
    exact (on_support.mpr hsub) i (by simp)

theorem canonical_degree :
    IsGreatest {k : ℕ | ∃ S : Face n, core f S = ∅ ∧ S.card = k} (degree (canonical f)) := by
  simpa only [distinguished_iff,canonical_hidden,envelope_bottom] using
    intrinsic_degree (canonical f)

/-- The bound is even valid among all queries admitting every map of f.
It is attained while keeping exactly the same admissible maps. -/
theorem largest_degree :
    IsGreatest {k : ℕ | ∃ (Z : Type) (g : Counts n → Z),
      Transfers f g ∧ degree g = k} (degree (canonical f)) := by
  refine ⟨⟨_,canonical f,fun _ _ => (canonical_maps f _).mp,rfl⟩,?_⟩
  rintro _ ⟨_,g,h,rfl⟩
  obtain ⟨S,hd,he⟩ := attained g
  apply (canonical_degree f).2
  refine ⟨S,(envelope_bottom f S).mp ?_,he⟩
  have le := (least_family f).2 (show hidden g ∈ _ from ⟨_,g,h,rfl⟩) S
  exact bot_unique (le.trans ((distinguished_iff g S).mp hd).le)

end
end SSM.MapCore

#print axioms SSM.MapCore.canonical_hidden
#print axioms SSM.MapCore.canonical_maps
#print axioms SSM.MapCore.least_family
#print axioms SSM.MapCore.canonical_degree
#print axioms SSM.MapCore.largest_degree
