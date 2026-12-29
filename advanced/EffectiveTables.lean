import StreamingBridge
import Mathlib.Computability.Reduce

/-! Sparse rational tables and genuine all-length three-counter machines.
Indices are arbitrary names. Repeated specifications must agree. A conflict
decodes to a fixed negative instance. The finite table uses one row and one
column per occurrence, so unused names need no space. -/
namespace SSM.Effective
open SSM.FixedMatrix SSM.StreamingBridge SSM.RankThreePolynomial

abbrev Key := ℕ × ℕ × ℕ × ℕ
abbrev QCode := ℕ × ℕ × ℕ
abbrev Cell := Key × Key × QCode
abbrev Sparse := List Cell
abbrev Triple := Fin 3 → ℚ

def qval (q : QCode) : ℚ := ((q.1 : ℚ) - q.2.1) / (q.2.2 + 1 : ℚ)
def dot (x y : Triple) : ℚ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2
def Fits (u v : Key → Triple) (e : Cell) := dot (u e.1) (v e.2.1) = qval e.2.2
def Factored (s : Sparse) := ∃ u v, ∀ e ∈ s, Fits u v e

def agree (s : Sparse) :=
  ∀ e ∈ s, ∀ d ∈ s, d.1 = e.1 → d.2.1 = e.2.1 → qval d.2.2 = qval e.2.2

def cellAt (s : Sparse) (r c : Key) : Option ℚ :=
  ((s.find? fun e => decide (e.1 = r ∧ e.2.1 = c))).map fun e => qval e.2.2

def expand (s : Sparse) : Table s.length s.length :=
  fun i j => cellAt s (s.get i).1 (s.get j).2.1

theorem at_iff (s : Sparse) (ok : agree s) (r c : Key) (a : ℚ) :
    cellAt s r c = some a ↔ ∃ e ∈ s, e.1 = r ∧ e.2.1 = c ∧ qval e.2.2 = a := by
  let p := fun e : Cell => decide (e.1 = r ∧ e.2.1 = c)
  have found {e : Cell} (he : s.find? p = some e) : e ∈ s ∧ e.1 = r ∧ e.2.1 = c :=
    ⟨List.mem_of_find?_eq_some he, of_decide_eq_true (List.find?_some (p:=p) he)⟩
  change (s.find? p).map _ = _ ↔ _
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨mem,hr,hc⟩ := found he
    exact ⟨e,mem,hr,hc,eq⟩
  · rintro ⟨e,mem,rh,ch,rfl⟩
    have h : (s.find? p).isSome := List.find?_isSome.mpr ⟨e,mem,by simp [p,rh,ch]⟩
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨md,hr,hc⟩ := found hd
    rw [hd]
    exact congrArg some (ok e mem d md (hr.trans rh.symm) (hc.trans ch.symm))

theorem factors_agree {s : Sparse} (h : Factored s) : agree s := by
  obtain ⟨u,v,fit⟩ := h
  intro e he d hd hr hc
  rw [← fit d hd,← fit e he,hr,hc]

/-- Extend factors from representative indices to the whole name space. -/
theorem by_name {s : Sparse} (ok : agree s) :
    CompletionRankLE (expand s) 3 ↔ Factored s := by
  constructor
  · rintro ⟨M,rk,fit⟩
    obtain ⟨u,v,eq⟩ := factors_of_rank _ _ M rk
    have extend (k : Cell → Key) (f : Fin s.length → Triple) :
        ∃ g : Key → Triple, ∀ e ∈ s, ∃ i, g (k e) = f i ∧ k (s.get i) = k e := by
      classical
      let g := fun a : Key => if h : ∃ i, k (s.get i) = a then f h.choose else 0
      refine ⟨g,?_⟩
      intro e he
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
      have h : ∃ i, k (s.get i) = k e := ⟨i,by rw [hi]⟩
      exact ⟨h.choose,dif_pos h,h.choose_spec⟩
    obtain ⟨U,hU⟩ := extend (fun e => e.1) u
    obtain ⟨V,hV⟩ := extend (fun e => e.2.1) v
    refine ⟨U,V,?_⟩
    intro e he
    obtain ⟨i,ui,hi⟩ := hU e he
    obtain ⟨j,vj,hj⟩ := hV e he
    have ce := (at_iff s ok _ _ _).mpr ⟨e,he,hi.symm,hj.symm,rfl⟩
    unfold Fits
    rw [ui,vj]
    exact (eq i j).symm.trans (fit i j _ ce)
  · rintro ⟨u,v,h⟩
    refine ⟨_,rank_of_factors _ _ (fun i => u (s.get i).1) (fun j => v (s.get j).2.1),?_⟩
    intro i j a ha
    obtain ⟨e,he,hr,hc,rfl⟩ := (at_iff s ok _ _ _).mp ha
    change dot (u (s.get i).1) (v (s.get j).2.1) = _
    rw [← hr,← hc]
    exact h e he

def impossible : Table 4 4 := fun i j => some ((1 : Matrix (Fin 4) (Fin 4) ℚ) i j)

theorem impossible_three : ¬ StreamingValid impossible 3 := by
  rw [streaming_summary_iff_completion]
  rintro ⟨M,rk,fit⟩
  have eq : M = 1 := Matrix.ext (fun i j => fit i j _ rfl)
  simp [eq,Matrix.rank_one] at rk

def Three (s : Sparse) : Prop := by
  classical
  exact if agree s then StreamingValid (expand s) 3 else StreamingValid impossible 3

theorem three_iff (s : Sparse) : Three s ↔ Factored s := by
  unfold Three
  split
  · rename_i ok
    exact (streaming_summary_iff_completion _ _).trans (by_name ok)
  · rename_i no
    exact iff_of_false impossible_three (fun h => no (factors_agree h))

end SSM.Effective
#print axioms SSM.Effective.three_iff
