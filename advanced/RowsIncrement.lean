import RowsDictionary

/-! Optimal segmentation increments depend only on a finite suffix and
bounded recent differences of the optimum. -/
namespace SSM.Rows.Dictionary
open SSM.Exposed
noncomputable section
open scoped Classical
variable {A : Type} {L : ℕ} (d : Dictionary A L)

def before (v : List A) (i : ℕ) := v.take (v.length-i)

def gap (v : List A) (i : ℕ) := d.best v - d.best (before v i)

def inc (v : List A) (a : A) := d.best (v++[a]) - d.best v

theorem before_past (v : List A) (i : ℕ) : before v i ++ past i v = v :=
  List.take_append_drop _ _

theorem gap_add (v : List A) (i : ℕ) :
    d.gap v i + d.best (before v i) = d.best v := by
  apply Nat.sub_add_cancel
  exact (d.prefix_bound _ _).trans_eq (congrArg d.best (before_past v i))

theorem gap_bound (v : List A) (i : ℕ) : d.gap v i ≤ i+L := by
  have h := d.cut_bound (d.optimal v).1 _ _ (before_past v i).symm
  have hb := d.best_bound (past i v)
  have len : (past i v).length ≤ i := by rw [past,List.length_drop]; omega
  unfold gap
  omega

theorem inc_add (v : List A) (a : A) : d.best v + d.inc v a = d.best (v++[a]) :=
  Nat.add_sub_of_le (d.prefix_bound _ _)

theorem inc_bound (v : List A) (a : A) : d.inc v a ≤ L := by
  have h := d.cut_bound (d.optimal (v++[a])).1 v [a] rfl
  have hs := d.best_bound [a]
  simp at hs
  unfold inc
  omega

theorem gap_push (v : List A) (a : A) (i : ℕ) :
    d.gap (v++[a]) (i+1) = d.inc v a + d.gap v i := by
  have e : before (v++[a]) (i+1) = before v i := by
    simp only [before,List.length_append,List.length_singleton,
      Nat.add_sub_add_right,List.take_append_of_le_length (Nat.sub_le _ _)]
  have hi := d.inc_add v a
  have hg := d.gap_add v i
  rw [gap,e]
  omega

/-- The last-token recurrence in maximum form. A zero-length history
corresponds to taking the last letter as a singleton. -/
theorem candidate (v : List A) (a : A) (t : List A)
    (suf : t <:+ v) (tok : d.token (t++[a])) :
    t.length - d.gap v t.length ≤ d.inc v a := by
  have e : before v t.length ++ t = v := by
    have ht := (suffix_eq t v).mp suf
    exact (congrArg (List.append (before v t.length)) ht).trans (before_past v t.length)
  have hp : d.Parse (v++[a]) (d.best (before v t.length) + ((t++[a]).length-1)) := by
    have h := Parse.push (d.optimal (before v t.length)).1 tok
    rwa [← List.append_assoc,e] at h
  have h := (d.optimal _).2 hp
  have hg := d.gap_add v t.length
  have hi := d.inc_add v a
  rw [List.length_append,List.length_singleton] at h
  omega

theorem attained (v : List A) (a : A) :
    ∃ t : List A, t <:+ v ∧ d.token (t++[a]) ∧
      d.inc v a = t.length - d.gap v t.length := by
  have h := (d.optimal (v++[a])).1
  generalize hw : v++[a] = w at h
  generalize hk : d.best w = k at h
  cases h with
  | nil => simp at hw
  | @push x m u parse tok =>
    rcases List.eq_nil_or_concat u with rfl|⟨t,b,rfl⟩
    · have := (d.bounds _ tok).1
      simp at this
    rw [List.concat_eq_append] at tok hw hk
    rw [← List.append_assoc,← List.concat_eq_append,← List.concat_eq_append] at hw
    obtain ⟨rfl,rfl⟩ := List.concat_inj.mp hw
    have hs : t <:+ x++t := List.suffix_append _ _
    refine ⟨t,hs,tok,le_antisymm ?_ (d.candidate _ _ _ hs tok)⟩
    have bnd := (d.optimal x).2 parse
    have hg := d.gap_add (x++t) t.length
    have e : before (x++t) t.length = x := by simp [before]
    rw [e] at hg
    rw [← List.append_assoc,List.length_append,List.length_singleton] at hk
    have hi := d.inc_add (x++t) a
    omega

theorem inc_le {x y : List A} (hp : past L x = past L y)
    (hg : ∀ i, i ≤ L → d.gap x i = d.gap y i) (a : A) : d.inc x a ≤ d.inc y a := by
  obtain ⟨t,hs,ht,e⟩ := d.attained x a
  have l : t.length ≤ L := by
    have := (d.bounds _ ht).2
    simp at this
    exact this
  have sy : t <:+ y :=
    (suffix_eq _ _).mpr (((suffix_eq _ _).mp hs).trans (past_mono hp l))
  rw [e,hg _ l]
  exact d.candidate y a t sy ht

theorem inc_eq {x y : List A} (hp : past L x = past L y)
    (hg : ∀ i, i ≤ L → d.gap x i = d.gap y i) (a : A) : d.inc x a = d.inc y a :=
  le_antisymm (d.inc_le hp hg a) (d.inc_le hp.symm (fun i h => (hg i h).symm) a)

end
end SSM.Rows.Dictionary
#print axioms SSM.Rows.Dictionary.inc_bound
#print axioms SSM.Rows.Dictionary.candidate
#print axioms SSM.Rows.Dictionary.attained
#print axioms SSM.Rows.Dictionary.inc_eq
