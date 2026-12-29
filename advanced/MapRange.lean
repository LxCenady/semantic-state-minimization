import MapSpectrum
import FaceExponential

/-! Sharp ambiguity of the adaptive exponent with the *same* fixed maps.
The class consisting of all injective rational counters already attains
every positive exponent on n letters. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n k : ℕ} {Y Z : Type}

open SSM.FaceExponential

theorem sparse_degree [NeZero n] (pos : 0 < k) (kn : k ≤ n) :
    degree (observeAt (n:=n) k) = k := by
  let q := observeAt (n:=n) k
  apply le_antisymm
  · obtain ⟨S,d,e⟩ := attained q
    rw [← e]
    by_contra bad
    have b := lt_of_not_ge bad
    obtain ⟨i,hi,ne⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) (first S)
    let v : Space n := Pi.single i 1
    have h : v ∈ hidden q S := by
      apply (dense_hidden b _).mpr
      refine ⟨fun j hj => ?_,?_⟩
      · exact Pi.single_eq_of_ne (show j ≠ i from fun eq => hj (eq.symm ▸ hi)) _
      · exact Pi.single_eq_of_ne ne.symm _
    rw [(distinguished_iff _ _).mp d,Submodule.mem_bot] at h
    have nz := congrFun h i
    simp [v] at nz
  · obtain ⟨S,_,eq⟩ := Finset.exists_subset_card_eq
      (show k ≤ (Finset.univ : Face n).card by simpa using kn)
    exact (intrinsic_degree q).2 ⟨S,(distinguished_iff _ _).mpr (sparse_hidden eq.le),eq⟩

theorem all_injective [NeZero n] (k : ℕ) :
    Same (observeAt (n:=n) 1) (observeAt k) :=
  fun _ A => (injective_iff 1 A).trans (injective_iff k A).symm

theorem nonzero_degree [NeZero n] (f : Counts n → Y)
    (all : ∀ w : ℕ, ∀ A : Counter n w, Online f A → Function.Injective A) :
    1 ≤ degree f := by
  by_contra low
  have bad (i : Fin n) : hidden f {i} ≠ ⊥ := by
    intro h
    have le := distinguished_le f {i} ((distinguished_iff f _).mpr h)
    rw [Finset.card_singleton] at le
    exact low le
  let i : Fin n := 0
  obtain ⟨w,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (bad i)
  have supp : support w = {i} := by
    have sub : support w ⊆ {i} := on_support.mp (hidden_on f mem)
    have active : i ∈ support w := by
      by_contra no
      apply nz
      funext j
      exact by_contra fun ne => no ((Finset.mem_singleton.mp (sub (mem_support.mpr ne))) ▸
        (mem_support.mpr ne : j ∈ support w))
    exact Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr active)
  have good : Good f w := by rwa [Good,supp]
  obtain ⟨A,h,_,ker⟩ := line_test f f w
  have zero : w ∈ LinearMap.ker A := ker.symm ▸ Submodule.subset_span (Set.mem_singleton w)
  exact nz ((all n A (h.mpr good)) (by rw [map_zero];exact zero))

theorem full_interval [NeZero n] :
    spectrum (observeAt (n:=n) 1) = Set.Icc 1 n := by
  ext k
  constructor
  · rintro ⟨_,q,h,rfl⟩
    obtain ⟨S,_,e⟩ := attained q
    exact ⟨nonzero_degree q (fun w A ha => (injective_iff _ A).mp ((h w A).mpr ha)),
      e ▸ (by simpa using Finset.card_le_univ S : S.card ≤ n)⟩
  · rintro ⟨pos,kn⟩
    exact ⟨_,observeAt k,all_injective k,sparse_degree pos kn⟩

end
end SSM.MapCore

#print axioms SSM.MapCore.full_interval
