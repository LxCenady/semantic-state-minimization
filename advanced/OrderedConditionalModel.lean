import OrderedConditionalCodec

/-! A shared ordered partition for the two unary workloads. Both query
families may repeat a signature on disconnected sets of cells. -/
namespace SSM.OrderedWorkload.Conditional
open List Runs
variable {A B V K : Type} [LinearOrder V] {r m p n : ℕ}

theorem zip_fn (f : Fin n → A) (g : Fin n → B) :
    zip (ofFn f) (ofFn g) = ofFn (fun i => (f i,g i)) := by
  have h := List.zip_map' (l:=List.finRange n) (f:=f) (g:=g)
  simpa only [List.finRange,List.map_ofFn,Function.comp_id] using h

variable (q : Workload V r m) (d : Workload V r p)

def joint (i : Fin r) := (q.signature i,d.signature i)
def pattern := compress (ofFn (joint q d))

theorem zip_joint (same : q.band = d.band) (x : Snapshot V n) :
    zip (q.word x) (d.word x) = ofFn (joint q d ∘ (q.band ∘ x.val)) := by
  rw [Workload.word,Workload.word,zip_fn]
  apply congrArg ofFn
  funext i
  simp only [Function.comp_apply,joint,q.factor,d.factor,same]

theorem image_zip (same : q.band = d.band) (w : Pattern (Fin m → Bool) (Fin p → Bool)) :
    (∃ z : Snapshot V n, zip (q.word z) (d.word z) = w) ↔
      w.length = n ∧ compress w <+ pattern q d := by
  rw [← mem_reachable,pattern,reachable_compress,mem_reachable,← image_iff]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,q.mono.comp z.property,(zip_joint q d same z).symm⟩
  · rintro ⟨i,h,rfl⟩
    obtain ⟨rep,inv⟩ := q.onto.hasRightInverse
    have hr : Monotone rep := by
      intro a b hab
      rcases hab.eq_or_lt with e|l
      · exact (congrArg rep e).le
      · exact le_of_not_gt fun g => (not_le_of_gt l)
          (by simpa only [inv a,inv b] using q.mono (le_of_lt g))
    refine ⟨⟨_,hr.comp h⟩,?_⟩
    rw [zip_joint q d same]
    apply congrArg ofFn
    funext j
    exact congrArg (joint q d) (inv (i j))

theorem compat_iff (same : q.band = d.band)
    (x : List (Fin m → Bool)) (y : List (Fin p → Bool)) (len : x.length = n) :
    Compat (pattern q d) x y ↔
      ∃ z : Snapshot V n, q.word z = x ∧ d.word z = y := by
  constructor
  · rintro ⟨hy,sub⟩
    obtain ⟨z,hz⟩ := (image_zip q d same (n:=n) (zip x y)).mpr
      ⟨by simp only [length_zip,hy,min_self,len],sub⟩
    have e : (q.word z).length = (d.word z).length := by simp [Workload.word]
    refine ⟨z,?_,?_⟩
    · simpa only [map_fst_zip e.le,map_fst_zip hy.ge] using congrArg (map Prod.fst) hz
    · simpa only [map_snd_zip e.ge,map_snd_zip hy.le] using congrArg (map Prod.snd) hz
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨by simp [Workload.word],((image_zip q d same _).mp ⟨z,rfl⟩).2⟩

abbrev Fixed (x : Snapshot V n) := {z : Snapshot V n // q.word z = q.word x}

theorem fixed_iff (key : Fin n → K) (inj : Function.Injective key) (x z : Snapshot V n) :
    q.word z = q.word x ↔ q.Same key z x :=
  (q.same_iff_word key inj z x).symm

def states (x : Snapshot V n) := count (pattern q d) (q.word x)

def encode (same : q.band = d.band) (x : Snapshot V n) (z : Fixed q x) :
    Fin (states q d x) :=
  codec (pattern q d) (q.word x) ⟨d.word z.val,
    (compat_iff q d same _ _ (n:=n) (by simp [Workload.word])).mpr ⟨z.val,z.property,rfl⟩⟩

theorem encode_onto (same : q.band = d.band) (x : Snapshot V n) :
    Function.Surjective (encode q d same x) := by
  intro c
  obtain ⟨⟨y,hy⟩,rfl⟩ := (codec (pattern q d) (q.word x)).surjective c
  obtain ⟨z,hz,he⟩ := (compat_iff q d same _ _ (n:=n) (by simp [Workload.word])).mp hy
  exact ⟨⟨z,hz⟩,congrArg (codec _ _) (Subtype.ext he)⟩

theorem recover (same : q.band = d.band) (x : Snapshot V n) (z : Fixed q x) :
    unrank (plan (q.word x)) (pattern q d) (encode q d same x z).val = d.word z.val := by
  exact congrArg Subtype.val ((codec (pattern q d) (q.word x)).symm_apply_apply ⟨d.word z.val,
    (compat_iff q d same _ _ (n:=n) (by simp [Workload.word])).mpr ⟨z.val,z.property,rfl⟩⟩)

end SSM.OrderedWorkload.Conditional
#print axioms SSM.OrderedWorkload.Conditional.compat_iff
#print axioms SSM.OrderedWorkload.Conditional.encode_onto
#print axioms SSM.OrderedWorkload.Conditional.recover
