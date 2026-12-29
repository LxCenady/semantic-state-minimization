import Scales

/-! Snapshot upper bound using only the present state. Equality of the
exact projected state fixes every finite zero-padded digit buffer. -/
namespace SSM.Digits
noncomputable section
open scoped Classical
variable {D J A : Type} {r s ε : ℝ} {L : ℕ} (d : Alphabet D J r s)

theorem padded_value (u : List D) (n : ℕ) :
    value d (u ++ List.replicate n d.zero) = value d u := by
  funext j
  have h : value d (List.replicate n d.zero) j = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,value,d.pad,ih]
  rw [append_value,h,mul_zero,add_zero]

theorem digits_unique (u v : List D) (len : u.length = v.length)
    (eq : value d u = value d v) : u = v := by
  by_contra ne
  obtain ⟨j,h⟩ := block_gap d u v len ne
  rw [eq,sub_self,abs_zero] at h
  exact not_lt.mpr h (mul_pos (d.pos.trans_le d.spacing) (pow_pos d.pos _))

theorem same_buffer (u v : List D) (eq : value d u = value d v) (L : ℕ) :
    buffer d L u = buffer d L v := by
  have e := digits_unique d (u ++ List.replicate (L+v.length) d.zero)
    (v ++ List.replicate (L+u.length) d.zero) (by simp; omega)
    (by rw [padded_value,padded_value,eq])
  rw [List.replicate_add,List.replicate_add L u.length,← List.append_assoc,
    ← List.append_assoc] at e
  have h := congrArg (List.take L) e
  rw [List.take_append_of_le_length (by simp),
    List.take_append_of_le_length (l₁:=v ++ List.replicate L d.zero) (by simp)] at h
  exact Subtype.ext h

/-- Only the present vector of exact projected reads is supplied. -/
def snapshot (L : ℕ) (y : J → ℝ) : List.Vector D L :=
  if h : ∃ u, value d u = y then buffer d L h.choose else buffer d L []

theorem snapshot_value (L : ℕ) (u : List D) :
    snapshot d L (value d u) = buffer d L u := by
  rw [snapshot,dif_pos (show ∃ v, value d v = value d u from ⟨u,rfl⟩)]
  exact same_buffer d _ _ (Exists.choose_spec (show ∃ v, value d v = value d u from ⟨u,rfl⟩)) L

theorem two_copies (hl : 0 < L) (u v : List.Vector D L) (ne : u ≠ v) :
    ∃ j, r^L < |value d (copies u.val 2) j - value d (copies v.val 2) j| := by
  obtain ⟨j,h⟩ := block_gap d u.val v.val (u.property.trans v.property.symm)
    (fun e => ne (Subtype.ext e))
  rw [u.property] at h
  have lo : r^L ≤ s*r^(L-1) := by
    have e : r^L = r*r^(L-1) := by rw [← pow_succ',Nat.sub_add_cancel hl]
    exact e.le.trans (mul_le_mul_of_nonneg_right d.spacing (pow_pos d.pos _).le)
  have h₂ (x : List.Vector D L) :
      value d (copies x.val 2) j = (1+r^L)*value d x.val j := by
    simp only [copies,List.append_nil,append_value,x.property,add_mul,one_mul]
  refine ⟨j,?_⟩
  rw [h₂,h₂,← mul_sub,abs_mul,abs_of_pos (add_pos zero_lt_one (pow_pos d.pos _))]
  exact lt_of_le_of_lt (lo.trans h)
    (lt_mul_of_one_lt_left (lt_of_lt_of_le (pow_pos d.pos _) (lo.trans h))
      (lt_add_of_pos_right _ (pow_pos d.pos _)))

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable (write : A → V) (P : V →ₗ[ℝ] (J → ℝ)) (project : A → D)

theorem exact_snapshot_label (hits : ∀ a j, s * P (write a) j = d.inc (project a) j)
    (L : ℕ) (w : List A) :
    snapshot d L (P (state r s write w)) = w.foldr (shift project) (buffer d L []) := by
  rw [funext (projection d write P project hits w),snapshot_value,online_buffer]

def SnapshotSize (r s : ℝ) (write : A → V) (P : V →ₗ[ℝ] (J → ℝ)) (ε : ℝ) (m : ℕ) :=
  ∃ (encode : V → Fin m) (read : Fin m → J → ℝ),
    ∀ (w : List A) j,
      |read (encode (state r s write w)) j - P (state r s write w) j| ≤ ε

theorem snapshot_optimal [Fintype D]
    (hits : ∀ a j, s * P (write a) j = d.inc (project a) j)
    (onto : Function.Surjective project)
    (hl : 0 < L) (tol : r^L ≤ 2*ε) (strict : 2*ε < s*r^(L-1)/(1-r^L)) :
    IsLeast {m | SnapshotSize r s write P ε m} (Fintype.card D ^ L) := by
  let e := Fintype.equivFinOfCardEq (card_vector (α:=D) L)
  constructor
  · refine ⟨fun x => e (snapshot d L (P x)),fun z j => value d (e.symm z).val j + r^L/2,?_⟩
    intro w j
    simp only [Equiv.symm_apply_apply,exact_snapshot_label d write P project hits,online_buffer,
      projection d write P project hits]
    exact buffer_error d tol _ _
  · rintro m ⟨enc,read,ok⟩
    rw [← Fintype.card_fin m]
    refine snapshot_lower d project onto hl strict (fun w => enc (state r s write w))
      (fun z _ j => read z j) ?_
    intro w j
    rw [← projection d write P project hits]
    exact ok w j

end
end SSM.Digits
#print axioms SSM.Digits.exact_snapshot_label
#print axioms SSM.Digits.two_copies
#print axioms SSM.Digits.snapshot_optimal
