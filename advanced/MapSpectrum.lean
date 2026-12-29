import MapPins

/-! All adaptive growth exponents compatible with one family of fixed maps.
The minimum is a finite optimization over choices of zero coordinates.
Every intermediate integer is realized, even by a partial rational table. -/
namespace SSM.MapCore
noncomputable section
open scoped Classical BigOperators
open SSM.Semantic SSM.FixedMatrix SSM.FaceTests
variable {n k : ℕ} {Y Z : Type}

variable (f : Counts n → Y) (g : Counts n → Z)

def LowWitness (k : ℕ) :=
  ∃ p, Valid f p ∧ ∀ S, ceiling f p S = ⊥ → S.card ≤ k

def low := sInf {k | LowWitness f k}
def high := degree (canonical f)

theorem necessary (e : Same f g) : LowWitness f (degree g) := by
  obtain ⟨p,hp,sub⟩ := bounded_by_pins f g e
  exact ⟨p,hp,fun S zero => distinguished_le g S
    ((distinguished_iff g S).mpr (bot_unique ((sub _).trans zero.le)))⟩

theorem low_attained : LowWitness f (low f) :=
  Nat.sInf_mem (show {k | LowWitness f k}.Nonempty from
    ⟨degree f,necessary f f (fun _ _ => Iff.rfl)⟩)

theorem bounds (e : Same f g) : low f ≤ degree g ∧ degree g ≤ high f :=
  ⟨Nat.sInf_le (show degree g ∈ {k | LowWitness f k} from necessary f g e),
    (largest_degree f).2 ⟨_,g,fun _ A => (e _ A).mp,rfl⟩⟩

def splice (p : Pins n) (k : ℕ) (S : Face n) :=
  if S.card ≤ k then envelope f S else ceiling f p S

theorem splice_bounds {p : Pins n} (hp : Valid f p) (k : ℕ) :
    envelope f ≤ splice f p k ∧ splice f p k ≤ ceiling f p := by
  have h := envelope_ceiling f p hp
  constructor <;> intro S <;> rw [splice] <;> split <;> first | exact le_rfl | exact h S

theorem splice_regular {p : Pins n} (hp : Valid f p) (k : ℕ) :
    Regular (splice f p k) := by
  have c := ceiling_regular f p
  have b := splice_bounds f hp k
  refine ⟨?_,fun S v h => c.2 _ v (b.2 S h)⟩
  intro S T st
  by_cases e : S.card ≤ k
  · rw [splice,if_pos e]
    exact (envelope_mono f st).trans (b.1 T)
  · have t := mt (Finset.card_le_card st).trans e
    rw [splice,splice,if_neg e,if_neg t]
    exact c.1 st

theorem interpolate {p : Pins n} (hp : Valid f p)
    (small : ∀ S, ceiling f p S = ⊥ → S.card ≤ k) (large : k ≤ high f) :
    Same f (realize (splice f p k)) ∧ degree (realize (splice f p k)) = k := by
  let g := realize (splice f p k)
  have eq : hidden g = splice f p k := realize_hidden _ (splice_regular f hp k)
  have b := splice_bounds f hp k
  refine ⟨(classification f g).mpr (by rw [eq];exact ⟨b.1,p,hp,b.2⟩),?_⟩
  change degree g = k
  apply le_antisymm
  · obtain ⟨S,h,he⟩ := attained g
    rw [← he]
    by_contra e
    apply e
    have z := (distinguished_iff g S).mp h
    rw [eq,splice,if_neg e] at z
    exact small _ z
  · obtain ⟨T,empty,card⟩ := (canonical_degree f).1
    obtain ⟨S,sub,hs⟩ := Finset.exists_subset_card_eq (s:=T)
      (large.trans (show high f ≤ T.card from card.ge))
    rw [← hs]
    apply distinguished_le g
    apply (distinguished_iff g S).mpr
    rw [eq,splice,if_pos hs.le,envelope_bottom]
    exact Finset.subset_empty.mp ((core_mono f sub).trans empty.le)

def spectrum (f : Counts n → Y) :=
  {k : ℕ | ∃ (X : Type) (q : Counts n → X), Same f q ∧ degree q = k}

theorem interval : spectrum f = Set.Icc (low f) (high f) := by
  ext k
  constructor
  · rintro ⟨_,q,h,rfl⟩
    exact bounds f q h
  · intro hk
    obtain ⟨p,hp,h⟩ := low_attained f
    exact ⟨_,_,interpolate f hp (fun S e => (h S e).trans hk.1) hk.2⟩

theorem table_interval :
    {k | ∃ P : Table (rows n) n, Same f (readTable P) ∧ degree (readTable P) = k} =
      Set.Icc (low f) (high f) := by
  rw [← interval]
  ext k
  constructor
  · rintro ⟨P,e,h⟩
    exact ⟨_,readTable P,e,h⟩
  · rintro ⟨_,q,h,rfl⟩
    have eq : hidden (readTable (compile q)) = hidden q := funext (compile_hidden q)
    refine ⟨compile q,fun _ A => (h _ A).trans (preserves_every_map q A),?_⟩
    exact le_antisymm (degree_anti q _ eq.ge) (degree_anti _ q eq.le)

end
end SSM.MapCore

#print axioms SSM.MapCore.interval
#print axioms SSM.MapCore.table_interval
