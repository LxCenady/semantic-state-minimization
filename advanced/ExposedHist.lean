import Mathlib.Tactic

/-! Overlapping substring counts for §3. Words here are chronological.
A start contributes once exactly when its remaining suffix begins with
the pattern. The table omits empty patterns and patterns longer than K. -/
namespace SSM.Exposed
noncomputable section
open scoped Classical
variable {A : Type} {x y v : List A} {K j : ℕ}

def occurs (v : List A) : List A → ℕ
  | [] => 0
  | a::w => (if v <+: a::w then 1 else 0) + occurs v w

def hist (K : ℕ) (w v : List A) : ℕ :=
  if 1 ≤ v.length ∧ v.length ≤ K then occurs v w else 0

def past (j : ℕ) (w : List A) := w.drop (w.length-j)

def Agree (K : ℕ) (x y : List A) :=
  x.length = y.length ∧ hist K x = hist K y ∧ past (K-1) x = past (K-1) y

def Match (K : ℕ) (x y : List A) :=
  Agree K x y ∧ x.take (K-1) = y.take (K-1)

theorem past_snoc (j : ℕ) (w : List A) (a : A) :
    past (j+1) (w++[a]) = past j w ++ [a] := by
  simp only [past,List.length_append,List.length_cons,List.length_nil,
    Nat.add_sub_add_right,List.drop_append_of_le_length (Nat.sub_le w.length j)]

theorem past_past (le : j ≤ K) (w : List A) : past j (past K w) = past j w := by
  simp only [past,List.length_drop,List.drop_drop]
  congr 1
  omega

theorem past_mono (e : past K x = past K y) (le : j ≤ K) : past j x = past j y := by
  rw [← past_past le x,e,past_past le y]

theorem suffix_eq (v w : List A) : v <:+ w ↔ v = past v.length w :=
  List.suffix_iff_eq_drop

theorem prefix_snoc (v w : List A) (a : A) :
    (if v <+: w++[a] then 1 else 0 : ℕ) =
    (if v <+: w then 1 else 0) + (if v = w++[a] then 1 else 0) := by
  by_cases le : v.length ≤ w.length
  · have ne : v ≠ w++[a] := by intro h; simp [h] at le
    have eq : (v <+: w++[a]) ↔ v <+: w := by
      rw [List.prefix_iff_eq_take,List.prefix_iff_eq_take,
        List.take_append_of_le_length le]
    simp only [eq,if_neg ne,add_zero]
  · have no : ¬v <+: w := fun h => le h.length_le
    have eq : (v <+: w++[a]) ↔ v = w++[a] := by
      refine ⟨fun h => ?_,by rintro rfl; exact List.prefix_rfl⟩
      have l := h.length_le
      rw [List.prefix_iff_eq_take,List.take_of_length_le] at h
      · exact h
      · simp at l ⊢
        omega
    simp only [eq,if_neg no,zero_add]

theorem suffix_cons (v w : List A) (a : A) :
    (if v <:+ a::w then 1 else 0 : ℕ) =
    (if v <:+ w then 1 else 0) + (if v = a::w then 1 else 0) := by
  by_cases le : v.length ≤ w.length
  · have ne : v ≠ a::w := by intro h; simp [h] at le
    have eq : (v <:+ a::w) ↔ v <:+ w := by
      rw [suffix_eq,suffix_eq]
      simp only [past,List.length_cons,show w.length+1-v.length = w.length-v.length+1 by omega,
        List.drop_succ_cons]
    simp only [eq,if_neg ne,add_zero]
  · have no : ¬v <:+ w := fun h => le h.length_le
    have eq : (v <:+ a::w) ↔ v = a::w := by
      refine ⟨fun h => ?_,by rintro rfl; exact List.suffix_refl _⟩
      rw [suffix_eq] at h
      simpa only [past,List.length_cons,show w.length+1-v.length = 0 by omega,
        List.drop_zero] using h
    simp only [eq,if_neg no,zero_add]

theorem occurs_snoc (pos : 0 < v.length) (w : List A) (a : A) :
    occurs v (w++[a]) = occurs v w + (if v <:+ w++[a] then 1 else 0) := by
  induction w with
  | nil =>
    have pn : ¬v <+: [] := fun h => (not_lt_of_ge h.length_le) pos
    have sn : ¬v <:+ [] := fun h => (not_lt_of_ge h.length_le) pos
    have e := prefix_snoc v [] a
    simp only [List.nil_append,occurs,suffix_cons,pn,sn,↓reduceIte,zero_add,add_zero] at e ⊢
    exact e
  | cons b w ih =>
    have e := prefix_snoc v (b::w) a
    rw [List.cons_append] at e
    rw [List.cons_append,occurs,occurs,e,ih,suffix_cons]
    omega

theorem hist_eq_iff : hist K x = hist K y ↔
    ∀ v : List A, 0 < v.length → v.length ≤ K → occurs v x = occurs v y := by
  constructor
  · intro h v pos le
    simpa only [hist,if_pos (show 1 ≤ v.length ∧ v.length ≤ K from ⟨pos,le⟩)] using congrFun h v
  · intro h
    funext v
    unfold hist
    split
    next hv => exact h v hv.1 hv.2
    next => rfl

theorem Agree.snoc (h : Agree K x y) (a : A) : Agree K (x++[a]) (y++[a]) := by
  obtain ⟨len,eq,p⟩ := h
  have past_eq (n : ℕ) (le : n ≤ K) : past n (x++[a]) = past n (y++[a]) := by
    cases n with
    | zero => simp [past]
    | succ n => rw [past_snoc,past_snoc,past_mono p (show n ≤ K-1 by omega)]
  refine ⟨by simp [len],hist_eq_iff.mpr ?_,past_eq _ (Nat.sub_le _ _)⟩
  intro v pos le
  have iff : (v <:+ x++[a]) ↔ v <:+ y++[a] := by rw [suffix_eq,suffix_eq,past_eq _ le]
  rw [occurs_snoc pos,occurs_snoc pos,hist_eq_iff.mp eq v pos le]
  simp only [iff]

theorem Agree.append (h : Agree K x y) (w : List A) : Agree K (x++w) (y++w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih => simpa [List.append_assoc] using ih.snoc a

theorem Match.snoc (h : Match K x y) (a : A) : Match K (x++[a]) (y++[a]) := by
  refine ⟨h.1.snoc a,?_⟩
  by_cases le : K-1 ≤ x.length
  · rw [List.take_append_of_le_length le,List.take_append_of_le_length (le.trans_eq h.1.1)]
    exact h.2
  · have len := h.1.1
    have e := h.2
    rw [List.take_of_length_le (by omega : x.length ≤ K-1),
        List.take_of_length_le (by omega : y.length ≤ K-1)] at e
    rw [e]

theorem Match.append_right (h : Match K x y) (w : List A) :
    Match K (x++w) (y++w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih => simpa [List.append_assoc] using ih.snoc a

theorem Match.cons (h : Match K x y) (a : A) : Match K (a::x) (a::y) := by
  obtain ⟨⟨len,eq,p⟩,front⟩ := h
  have head (n : ℕ) (le : n ≤ K) : (a::x).take n = (a::y).take n := by
    cases n with
    | zero => rfl
    | succ n =>
      have h := congrArg (List.take n) front
      rw [List.take_take,List.take_take,min_eq_left (by omega : n ≤ K-1)] at h
      simp [h]
  refine ⟨⟨by simp [len],hist_eq_iff.mpr ?_,?_⟩,head _ (Nat.sub_le _ _)⟩
  · intro v pos le
    have iff : (v <+: a::x) ↔ v <+: a::y := by
      rw [List.prefix_iff_eq_take,List.prefix_iff_eq_take,head _ le]
    simp only [occurs,iff,hist_eq_iff.mp eq v pos le]
  · by_cases le : K-1 ≤ x.length
    · have h' (w : List A) (hw : K-1 ≤ w.length) : past (K-1) (a::w) = past (K-1) w := by
        simp only [past,List.length_cons,show w.length+1-(K-1) = w.length-(K-1)+1 by omega,
          List.drop_succ_cons]
      rw [h' x le,h' y (le.trans_eq len),p]
    · rw [List.take_of_length_le (by omega : x.length ≤ K-1),
          List.take_of_length_le (by omega : y.length ≤ K-1)] at front
      rw [front]

theorem Match.append_left (h : Match K x y) (w : List A) :
    Match K (w++x) (w++y) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ih.cons a

theorem Match.append {u v : List A} (h : Match K x y) (e : Match K u v) :
    Match K (x++u) (y++v) := by
  obtain ⟨⟨a,b,c⟩,d⟩ := h.append_right u
  obtain ⟨⟨a',b',c'⟩,d'⟩ := e.append_left y
  exact ⟨⟨a.trans a',b.trans b',c.trans c'⟩,d.trans d'⟩

end
end SSM.Exposed
#print axioms SSM.Exposed.Agree.append
#print axioms SSM.Exposed.Match.append
