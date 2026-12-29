import ExposedHist

/-! Transferring any number of periods across a connector padded by the
same period on both sides. Histograms count every overlapping occurrence. -/
namespace SSM.Exposed
noncomputable section
open scoped Classical
variable {A : Type} {K j : ℕ} {x y z : List A}

theorem Match.refl (w : List A) : Match K w w := ⟨⟨rfl,rfl,rfl⟩,rfl⟩

theorem Match.symm (h : Match K x y) : Match K y x :=
  ⟨⟨h.1.1.symm,h.1.2.1.symm,h.1.2.2.symm⟩,h.2.symm⟩

theorem Match.trans (h : Match K x y) (e : Match K y z) : Match K x z :=
  ⟨⟨h.1.1.trans e.1.1,h.1.2.1.trans e.1.2.1,h.1.2.2.trans e.1.2.2⟩,h.2.trans e.2⟩

theorem past_append (x y : List A) (le : j ≤ y.length) : past j (x++y) = past j y := by
  rw [past,past,List.length_append,show x.length+y.length-j=x.length+(y.length-j) by omega,
    List.drop_append]

theorem past_extend (eq : past j x = past j y) (w : List A) :
    past j (x++w) = past j (y++w) := by
  induction w using List.reverseRecOn with
  | nil => simpa using eq
  | append_singleton w a ih =>
    rw [← List.append_assoc,← List.append_assoc]
    cases j with
    | zero => simp [past]
    | succ j => rw [past_snoc,past_snoc,past_mono ih (Nat.le_succ j)]

/-- Equal contexts make the additional counts equal. The old lengths
and the old histograms themselves need not agree. -/
theorem occurs_append_balance (eq : past (K-1) x = past (K-1) y)
    (v : List A) (pos : 0 < v.length) (le : v.length ≤ K) (w : List A) :
    occurs v (x++w) + occurs v y = occurs v (y++w) + occurs v x := by
  induction w using List.reverseRecOn with
  | nil => simp [add_comm]
  | append_singleton w a ih =>
    have suf : (v <:+ (x++w)++[a]) ↔ v <:+ (y++w)++[a] := by
      rw [suffix_eq,suffix_eq]
      cases t : v.length with
      | zero => omega
      | succ n =>
        rw [past_snoc,past_snoc,past_mono (past_extend eq w) (show n ≤ K-1 by omega)]
    rw [← List.append_assoc,← List.append_assoc,occurs_snoc pos,occurs_snoc pos]
    simp only [suf]
    omega

def copies (s : List A) : ℕ → List A
  | 0 => []
  | n+1 => s ++ copies s n

theorem copies_len (s : List A) (i : ℕ) : (copies s i).length = i*s.length := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [copies,List.length_append,ih]; ring

theorem copies_add (s : List A) (i j : ℕ) : copies s (i+j) = copies s i ++ copies s j := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem commute_copies (s : List A) (n : ℕ) : copies s n ++ s = s ++ copies s n := by
  have h := copies_add s n 1
  simpa [copies] using h.symm

def padded (s c : List A) (K : ℕ) := copies s K ++ c ++ copies s K

theorem move_one (s c : List A) (K : ℕ) :
    Match K (s++padded s c K) (padded s c K++s) := by
  by_cases empty : s = []
  · subst s
    simp only [List.nil_append,List.append_nil]
    exact Match.refl _
  let p := copies s K
  have plen : K-1 ≤ p.length := by
    have pos : 1 ≤ s.length := List.length_pos_iff.mpr empty
    rw [show p = copies s K from rfl,copies_len]
    exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right K pos)
  have cp : p++s = s++p := commute_copies _ _
  have pe : past (K-1) (p++s) = past (K-1) p := by rw [cp,past_append s p plen]
  have last : past (K-1) (p++(c++p)) = past (K-1) p := by
    rw [← List.append_assoc,past_append _ p plen]
  have e : s++padded s c K = (p++s)++(c++p) := by
    rw [cp]
    simp [padded,p]
  have f : padded s c K++s = (p++(c++p))++s := by simp [padded,p]
  rw [e,f]
  refine ⟨⟨by simp only [List.length_append]; omega,hist_eq_iff.mpr ?_,?_⟩,?_⟩
  · intro v pos le
    have h1 := occurs_append_balance (K:=K) pe v pos le (c++p)
    have h2 := occurs_append_balance (K:=K) last v pos le s
    omega
  · exact (past_extend pe (c++p)).trans
      (last.trans (pe.symm.trans (past_extend last s).symm))
  · simp only [List.append_assoc,List.take_append_of_le_length plen]

theorem slide (s c : List A) (K i : ℕ) :
    Match K (copies s i ++ padded s c K) (padded s c K ++ copies s i) := by
  induction i with
  | zero =>
    simp only [copies,List.nil_append,List.append_nil]
    exact Match.refl _
  | succ i ih =>
    rw [copies,List.append_assoc]
    refine (ih.append_left s).trans ?_
    simpa only [List.append_assoc] using (move_one s c K).append_right (copies s i)

def split_run (s c : List A) (K m i : ℕ) :=
  (copies s i ++ padded s c K) ++ copies s (m-i)

theorem split_match (s c : List A) (K m i : ℕ) (le : i ≤ m) :
    Match K (split_run s c K m i) (padded s c K ++ copies s m) := by
  have h := (slide s c K i).append_right (copies s (m-i))
  rw [List.append_assoc (padded s c K),← copies_add,Nat.add_sub_of_le le] at h
  exact h

end
end SSM.Exposed
#print axioms SSM.Exposed.split_match
