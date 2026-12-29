import AsyncTargets

/-! Arbitrary joint machines and their interval hulls. No coordinatewise
encoding or shared witness for different coordinates is assumed. -/
namespace SSM.Async
noncomputable section
open scoped Classical
variable {I S : Type}

/-- A word is stored newest first. Every finite prefix is tested by
universal quantification over words, including the empty word. -/
def Legal (A : I → Set ℝ) (w : List (I × ℝ)) := ∀ a ∈ w, a.2 ∈ A a.1

theorem legal_cons {i : I} {v : ℝ} {A : I → Set ℝ} {w : List (I × ℝ)} :
    Legal A ((i,v)::w) ↔ v ∈ A i ∧ Legal A w := by
  simp [Legal]

def truth (p : I → Cell) : List (I × ℝ) → I → ℝ
  | [], _ => 0
  | (i,v)::w, j => if j = i then (p j).write v (truth p w j) else truth p w j

/-- Both the transition and the read may depend on the entire private
state. No input except the selected address and value is supplied. -/
structure Code (I S : Type) where
  initial : S
  step : I → ℝ → S → S
  read : S → I → ℝ

namespace Code

variable (m : Code I S) (A : I → Set ℝ) (p : I → Cell)

def run : List (I × ℝ) → S
  | [] => m.initial
  | (i,v)::w => m.step i v (run w)

def Correct := ∀ w, Legal A w → ∀ i, |m.read (m.run w) i - truth p w i| ≤ (p i).ε

def reached : Set S := {s | ∃ w, Legal A w ∧ m.run w = s}

def start : m.reached A := ⟨m.initial,[],by simp [Legal],rfl⟩

def next (s : m.reached A) (i : I) (v : ℝ) (hv : v ∈ A i) : m.reached A :=
  ⟨m.step i v s.val,by
    obtain ⟨w,hw,e⟩ := s.property
    exact ⟨(i,v)::w,legal_cons.mpr ⟨hv,hw⟩,by rw [run,e]⟩⟩

/-- Values from all legal words attaining exactly this label. -/
def fiber (s : m.reached A) (i : I) : Set ℝ :=
  {x | ∃ w, Legal A w ∧ m.run w = s.val ∧ truth p w i = x}

def lo (s : m.reached A) (i : I) := sInf (m.fiber A p s i)
def hi (s : m.reached A) (i : I) := sSup (m.fiber A p s i)

theorem inhabited (s : m.reached A) (i : I) : (m.fiber A p s i).Nonempty := by
  obtain ⟨w,hw,e⟩ := s.property
  exact ⟨_,w,hw,e,rfl⟩

theorem limits (ok : m.Correct A p) (s : m.reached A) (i : I) :
    m.read s.val i - (p i).ε ∈ lowerBounds (m.fiber A p s i) ∧
    m.read s.val i + (p i).ε ∈ upperBounds (m.fiber A p s i) := by
  constructor <;> rintro _ ⟨w,hw,e,rfl⟩ <;> have h := abs_le.mp (ok w hw i) <;>
    rw [e] at h <;> linarith

theorem encloses (ok : m.Correct A p) (s : m.reached A) (i : I)
    {x : ℝ} (hx : x ∈ m.fiber A p s i) :
    m.lo A p s i ≤ x ∧ x ≤ m.hi A p s i := by
  obtain ⟨l,u⟩ := m.limits A p ok s i
  exact ⟨csInf_le ⟨_,l⟩ hx, le_csSup ⟨_,u⟩ hx⟩

theorem diameter (ok : m.Correct A p) (s : m.reached A) (i : I) :
    m.lo A p s i ≤ m.hi A p s i ∧ m.hi A p s i - m.lo A p s i ≤ 2*(p i).ε := by
  have non := m.inhabited A p s i
  obtain ⟨x,hx⟩ := m.inhabited A p s i
  obtain ⟨h1,h2⟩ := m.encloses A p ok s i hx
  obtain ⟨l,u⟩ := m.limits A p ok s i
  refine ⟨h1.trans h2,?_⟩
  unfold lo hi
  linarith [le_csInf non (fun _ h => l h),csSup_le non (fun _ h => u h)]

/-- Extending a bound to the closed hull does not require an extremal
word. The zero slope (a full overwrite) is treated separately. -/
theorem affine_hull {X : Set ℝ} (non : X.Nonempty) {k b l u : ℝ} (hk : 0 ≤ k)
    (h : ∀ x ∈ X, l ≤ k*x+b ∧ k*x+b ≤ u) :
    l ≤ k*sInf X+b ∧ k*sSup X+b ≤ u := by
  rcases hk.eq_or_lt with e|pos
  · obtain ⟨x,hx⟩ := non
    simpa only [← e,zero_mul,zero_add] using h x hx
  · have hl : (l-b)/k ≤ sInf X := by
      refine le_csInf non fun x hx => (div_le_iff₀ pos).mpr ?_
      linarith [(h x hx).1]
    have hu : sSup X ≤ (u-b)/k := by
      refine csSup_le non fun x hx => (le_div_iff₀ pos).mpr ?_
      linarith [(h x hx).2]
    constructor <;> linarith [(div_le_iff₀ pos).mp hl,(le_div_iff₀ pos).mp hu]

theorem selected (ok : m.Correct A p) (s : m.reached A) (i : I) (v : ℝ) (hv : v ∈ A i) :
    m.lo A p (m.next A s i v hv) i ≤ (p i).write v (m.lo A p s i) ∧
    (p i).write v (m.hi A p s i) ≤ m.hi A p (m.next A s i v hv) i := by
  apply affine_hull (m.inhabited A p s i) (sub_nonneg.mpr (p i).contract)
  rintro _ ⟨w,hw,e,rfl⟩
  apply m.encloses A p ok
  exact ⟨(i,v)::w,legal_cons.mpr ⟨hv,hw⟩,by rw [run,e]; rfl,by simp [truth,Cell.write]⟩

theorem untouched (ok : m.Correct A p) (s : m.reached A) (i : I) (v : ℝ) (hv : v ∈ A i)
    (j : I) (hne : j ≠ i) :
    m.lo A p (m.next A s i v hv) j ≤ m.lo A p s j ∧
    m.hi A p s j ≤ m.hi A p (m.next A s i v hv) j := by
  have h : ∀ x ∈ m.fiber A p s j, m.lo A p (m.next A s i v hv) j ≤ x ∧
      x ≤ m.hi A p (m.next A s i v hv) j := by
    rintro _ ⟨w,hw,e,rfl⟩
    apply m.encloses A p ok
    exact ⟨(i,v)::w,legal_cons.mpr ⟨hv,hw⟩,by rw [run,e]; rfl,by simp [truth,hne]⟩
  exact ⟨le_csInf (m.inhabited A p s j) fun x hx => (h x hx).1,
    csSup_le (m.inhabited A p s j) fun x hx => (h x hx).2⟩

end Code
end
end SSM.Async
#print axioms SSM.Async.Code.selected
#print axioms SSM.Async.Code.untouched
#print axioms SSM.Async.Code.diameter
