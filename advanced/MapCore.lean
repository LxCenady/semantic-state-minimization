import FaceMinimal

/-! Compare two count queries by all admissible fixed linear maps.
A single kernel line probes a rational direction on its own support.
For explicit partial tables only the domains of the target rows need a test. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n m k : ℕ} {Y Z : Type}

def support (v : Space n) : Face n := Finset.univ.filter fun i => v i ≠ 0

theorem mem_support {v : Space n} {i : Fin n} : i ∈ support v ↔ v i ≠ 0 := by
  simp [support]

theorem on_support {v : Space n} {S : Face n} : On S v ↔ support v ⊆ S := by
  simp only [On,Finset.subset_iff,mem_support]
  exact forall_congr' fun _ => by tauto

theorem support_smul {c : ℚ} (h : c ≠ 0) (v : Space n) :
    support (c • v) = support v := by
  ext i
  simp [mem_support,Pi.smul_apply,h]

variable (f : Counts n → Y) (g : Counts n → Z)

def Good (v : Space n) : Prop := v ∈ hidden f (support v)

/-- The controller and the output type may differ on the two sides.
The actual rational linear map is kept fixed, including its width. -/
def Transfers : Prop := ∀ k : ℕ, ∀ A : Counter n k, Online f A → Online g A

theorem online_good (A : Counter n k) :
    Online f A ↔ ∀ v, A v = 0 → Good f v := by
  rw [online_iff]
  constructor
  · exact fun h v hv => h _ v (on_support.mpr (Finset.Subset.refl _)) hv
  · exact fun h _ v vs hv => hidden_mono f (on_support.mp vs) (h v hv)

theorem line_test (v : Space n) :
    ∃ A : Counter n n, (Online f A ↔ Good f v) ∧
      (Online g A ↔ Good g v) ∧ LinearMap.ker A = Submodule.span ℚ {v} := by
  obtain ⟨A,hA⟩ := projection_exists (Submodule.span ℚ {v})
  have test {X : Type} (q : Counts n → X) : Online q A ↔ Good q v := by
    rw [online_good]
    constructor
    · exact fun h => h v ((hA _).mpr (Submodule.subset_span rfl))
    · intro h w hw
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ((hA _).mp hw)
      by_cases zero : c = 0
      · rw [zero,zero_smul]
        exact Submodule.zero_mem _
      · unfold Good
        rw [support_smul zero]
        exact Submodule.smul_mem _ _ h
  exact ⟨A,test f,test g,Submodule.ext fun v => (LinearMap.mem_ker).trans (hA v)⟩

theorem transfers_iff :
    Transfers f g ↔ ∀ v, Good f v → Good g v := by
  constructor
  · intro h v hv
    obtain ⟨A,ha,hb,_⟩ := line_test f g v
    exact hb.mp (h _ A (ha.mpr hv))
  · intro h k A hA
    exact (online_good g A).mpr fun v hv => h v ((online_good f A).mp hA v hv)

/-- One deletion round. Coordinates forced to vanish on the current
hidden space cannot belong to a feasible line with this support. -/
def prune (S : Face n) : Face n :=
  S.filter fun i => ∃ v ∈ hidden f S, v i ≠ 0

theorem prune_sub (S : Face n) : prune f S ⊆ S := Finset.filter_subset _ _

theorem prune_mono {S T : Face n} (h : S ⊆ T) : prune f S ⊆ prune f T := by
  intro i hi
  obtain ⟨hi,v,hv,vnz⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h hi,v,hidden_mono f h hv,vnz⟩

theorem prune_support {v : Space n} (hv : Good f v) :
    prune f (support v) = support v := by
  refine Finset.Subset.antisymm (prune_sub f _) ?_
  exact fun i h => Finset.mem_filter.mpr ⟨h,v,hv,mem_support.mp h⟩

theorem prune_stable (S : Face n) (t : ℕ) (ht : S.card ≤ t) :
    prune f ((prune f)^[t] S) = (prune f)^[t] S := by
  induction t generalizing S with
  | zero =>
    have emp : S = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [emp,prune]
  | succ t ih =>
    by_cases same : prune f S = S
    · rw [Function.iterate_fixed same,same]
    · have sub := Finset.ssubset_iff_subset_ne.mpr ⟨prune_sub f S,same⟩
      have lt := Finset.card_lt_card sub
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

def core (S : Face n) : Face n := (prune f)^[n] S

theorem stable (S : Face n) : prune f (core f S) = core f S :=
  prune_stable f S n (by simpa using Finset.card_le_univ S)

theorem core_sub (S : Face n) : core f S ⊆ S := by
  suffices ∀ t : ℕ, (prune f)^[t] S ⊆ S from this n
  intro t
  induction t with
  | zero => exact Finset.Subset.refl _
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans (prune_sub f _) ih

theorem greatest {U S : Face n} (hu : prune f U = U) (h : U ⊆ S) :
    U ⊆ core f S := by
  suffices ∀ t : ℕ, U ⊆ (prune f)^[t] S from this n
  intro t
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact hu ▸ prune_mono f ih

theorem core_mono {S T : Face n} (h : S ⊆ T) : core f S ⊆ core f T :=
  greatest f (stable f S) (Finset.Subset.trans (core_sub f S) h)

/-- A single rational multiplier simultaneously avoids all cancellations on u. -/
theorem avoid (u v : Space n) :
    ∃ c : ℚ, support u ⊆ support (v + c • u) := by
  obtain ⟨c,hc⟩ := Infinite.exists_not_mem_finset
    ((support u).image fun i => -(v i) / u i)
  refine ⟨c,fun i hi => mem_support.mpr ?_⟩
  intro h
  apply hc
  refine Finset.mem_image.mpr ⟨i,hi,?_⟩
  apply (div_eq_iff (mem_support.mp hi)).mpr
  change v i + c * u i = 0 at h
  exact (neg_eq_of_add_eq_zero_right h)

/-- Coordinatewise witnesses can be made simultaneous. This is where using
an infinite field matters. Zero coordinates outside S stay zero. -/
theorem simultaneous (S T : Face n) (h : T ⊆ prune f S) :
    ∃ v ∈ hidden f S, T ⊆ support v := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,Submodule.zero_mem _,Finset.empty_subset _⟩
  | @insert i T hi ih =>
    obtain ⟨hit,hT⟩ := Finset.insert_subset_iff.mp h
    obtain ⟨_,w,hw,wi⟩ := Finset.mem_filter.mp hit
    obtain ⟨v,hv,sub⟩ := ih hT
    by_cases j : v i ≠ 0
    · exact ⟨v,hv,Finset.insert_subset (mem_support.mpr j) sub⟩
    · obtain ⟨c,keep⟩ := avoid v w
      refine ⟨w+c • v,Submodule.add_mem _ hw (Submodule.smul_mem _ _ hv),
        Finset.insert_subset (mem_support.mpr ?_) (Finset.Subset.trans sub keep)⟩
      simp [not_ne_iff.mp j,wi]

theorem stable_iff (S : Face n) :
    prune f S = S ↔ ∃ v, Good f v ∧ support v = S := by
  constructor
  · intro h
    obtain ⟨v,hv,sub⟩ := simultaneous f S S h.ge
    have eq := Finset.Subset.antisymm (on_support.mp (hidden_on f hv)) sub
    exact ⟨v,by simpa only [Good,eq] using hv,eq⟩
  · rintro ⟨v,hv,rfl⟩
    exact prune_support f hv

def envelope (S : Face n) : Submodule ℚ (Space n) := hidden f (core f S)

theorem envelope_le (S : Face n) : envelope f S ≤ hidden f S :=
  hidden_mono f (core_sub f S)

/-- Canonical family determined by feasible maps, on active and inactive faces. -/
theorem span_good (S : Face n) :
    Submodule.span ℚ {v : Space n | On S v ∧ Good f v} = envelope f S := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨vs,hv⟩
    exact hidden_mono f (greatest f (prune_support f hv) (on_support.mp vs)) hv
  · let W := Submodule.span ℚ {v : Space n | On S v ∧ Good f v}
    obtain ⟨u,hu,eu⟩ := (stable_iff f _).mp (stable f S)
    have on_s (v : Space n) (he : support v = core f S) : On S v :=
      on_support.mpr (he ▸ core_sub f S)
    have uh : u ∈ hidden f (core f S) := eu ▸ hu
    have uw : u ∈ W := Submodule.subset_span ⟨on_s _ eu,hu⟩
    intro v hv
    obtain ⟨c,keep⟩ := avoid u v
    have vh := (hidden f (core f S)).add_mem hv (Submodule.smul_mem _ c uh)
    have ev : support (v + c • u) = core f S :=
      Finset.Subset.antisymm (on_support.mp (hidden_on f vh)) (eu ▸ keep)
    have vw : v + c • u ∈ W := Submodule.subset_span
      ⟨on_s _ ev,by simpa only [Good,ev] using vh⟩
    simpa only [add_sub_cancel_right] using W.sub_mem vw (W.smul_mem c uw)

theorem transfers_envelope :
    Transfers f g ↔ ∀ S, envelope f S ≤ envelope g S := by
  rw [transfers_iff]
  constructor
  · intro h S
    rw [← span_good,← span_good]
    exact Submodule.span_mono fun _ hv => ⟨hv.1,h _ hv.2⟩
  · intro h v hv
    apply envelope_le g (support v)
    apply h
    rw [← span_good]
    exact Submodule.subset_span ⟨on_support.mpr (Finset.Subset.refl _),hv⟩

theorem same_maps :
    (∀ k : ℕ, ∀ A : Counter n k, Online f A ↔ Online g A) ↔
      ∀ S, envelope f S = envelope g S := by
  constructor
  · intro h S
    exact le_antisymm ((transfers_envelope f g).mp (fun k A => (h k A).mp) S)
      ((transfers_envelope g f).mp (fun k A => (h k A).mpr) S)
  · intro h k A
    exact ⟨(transfers_envelope f g).mpr (fun S => (h S).le) k A,
      (transfers_envelope g f).mpr (fun S => (h S).ge) k A⟩

/-- No enumeration of faces is required for an explicit target table.
One support fixed point per distinct row domain suffices. -/
theorem transfers_table (P : Table m n) :
    Transfers f (readTable P) ↔
    ∀ i : Fin m, ∀ v ∈ envelope f (domain P i), score P i v = 0 := by
  constructor
  · intro h i v hv
    have le := (transfers_envelope f (readTable P)).mp h (domain P i)
    have mem := envelope_le (readTable P) _ (le hv)
    exact ((table_spec P) _ v (hidden_on _ mem)).mp mem i (Finset.Subset.refl _)
  · intro h
    rw [transfers_iff]
    intro v hv
    apply ((table_spec P) _ _ (on_support.mpr (Finset.Subset.refl _))).mpr
    intro i sub
    apply h
    rw [← span_good]
    exact Submodule.subset_span ⟨on_support.mpr sub,hv⟩

/-- A failed implication has a line certificate on its exact support.
There is a concrete map of width n separating the two systems. -/
theorem failure (P : Table m n) :
    ¬ Transfers f (readTable P) ↔
    ∃ (i : Fin m) (v : Space n) (A : Counter n n), support v ⊆ domain P i ∧
      Good f v ∧ score P i v ≠ 0 ∧ LinearMap.ker A = Submodule.span ℚ {v} ∧
      Online f A ∧ ¬ Online (readTable P) A := by
  constructor
  · intro h
    rw [transfers_iff] at h
    push_neg at h
    obtain ⟨v,hv,hp⟩ := h
    obtain ⟨A,ha,hb,hker⟩ := line_test f (readTable P) v
    have bad := mt (((table_spec P) (support v) v
      (on_support.mpr (Finset.Subset.refl _))).mpr) hp
    push_neg at bad
    obtain ⟨i,sub,ne⟩ := bad
    exact ⟨i,v,A,sub,hv,ne,hker,ha.mpr hv,mt hb.mp hp⟩
  · rintro ⟨_,_,A,_,_,_,_,ok,bad⟩ h
    exact bad (h n A ok)

/-- Testing only square maps already determines the complete fixed-map family. -/
theorem square_suffices :
    Transfers f g ↔ ∀ A : Counter n n, Online f A → Online g A := by
  constructor
  · intro h
    exact h n
  · intro h
    apply (transfers_iff f g).mpr
    intro v hv
    obtain ⟨A,ha,hb,_⟩ := line_test f g v
    exact hb.mp (h A (ha.mpr hv))

end
end SSM.MapCore

#print axioms SSM.MapCore.line_test
#print axioms SSM.MapCore.transfers_iff
#print axioms SSM.MapCore.stable
#print axioms SSM.MapCore.span_good
#print axioms SSM.MapCore.same_maps
#print axioms SSM.MapCore.transfers_table
#print axioms SSM.MapCore.failure
#print axioms SSM.MapCore.square_suffices
