import RowsData

/-! Unit-cost segmentation and its exact concatenation defect. L bounds
the saving of one token, so the maximum token length is L+1. -/
namespace SSM.Rows
open SSM.Window
noncomputable section
open scoped Classical
variable {A : Type} {L : ℕ}

structure Dictionary (A : Type) (L : ℕ) where
  token : List A → Prop
  single : ∀ a, token [a]
  bounds : ∀ t, token t → 1 ≤ t.length ∧ t.length ≤ L+1

namespace Dictionary
variable (d : Dictionary A L)

inductive Parse : List A → ℕ → Prop where
  | nil : Parse [] 0
  | push {x n t} : Parse x n → d.token t → Parse (x++t) (n+(t.length-1))

theorem spelling (x : List A) : d.Parse x 0 := by
  induction x using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton x a ih => exact .push ih (d.single a)

theorem parse_bound {x : List A} {n : ℕ} (p : d.Parse x n) :
    n ≤ x.length - 1 := by
  induction p with
  | nil => exact le_rfl
  | push _ _ ih => rw [List.length_append]; omega

theorem parse_append {x y : List A} {n m : ℕ} (p : d.Parse x n) (q : d.Parse y m) :
    d.Parse (x++y) (n+m) := by
  induction q with
  | nil => simpa using p
  | push _ ht ih => rw [← List.append_assoc,← Nat.add_assoc]; exact .push ih ht

def best (x : List A) := Nat.findGreatest (d.Parse x) x.length

theorem optimal (x : List A) : IsGreatest {n | d.Parse x n} (d.best x) :=
  ⟨Nat.findGreatest_spec (Nat.zero_le _) (d.spelling x),
    fun _ hp => Nat.le_findGreatest ((d.parse_bound hp).trans (Nat.sub_le _ _)) hp⟩

theorem best_bound (x : List A) : d.best x ≤ x.length - 1 := d.parse_bound (d.optimal x).1

theorem best_add (x y : List A) : d.best x + d.best y ≤ d.best (x++y) :=
  (d.optimal _).2 (d.parse_append (d.optimal x).1 (d.optimal y).1)

theorem prefix_bound (x y : List A) : d.best x ≤ d.best (x++y) :=
  (Nat.le_add_right _ _).trans (d.best_add x y)

/-- A cut either falls before the final token or passes through it. In
the latter case dropping that token loses at most L in savings. -/
theorem cut_bound {w : List A} {n : ℕ} (p : d.Parse w n) :
    ∀ x y, w = x++y → n ≤ d.best x + d.best y + L := by
  induction p with
  | nil => exact fun _ _ _ => Nat.zero_le _
  | @push v k t hv ht ih =>
    intro x y eq
    rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,_⟩|⟨u,rfl,rfl⟩
    · have h1 := (d.optimal v).2 hv
      have h2 := d.prefix_bound v u
      have h3 := (d.bounds t ht).2
      omega
    · have h1 := ih x u rfl
      have h2 : d.best u + (t.length-1) ≤ d.best (u++t) :=
        (d.optimal _).2 (.push (d.optimal u).1 ht)
      omega

def savings (x : List A) : ℤ := d.best x

theorem zero : d.savings [] = 0 := by
  have h := d.best_bound []
  simp [savings] at *
  omega

theorem singleton (a : A) : d.savings [a] = 0 := by
  have h := d.best_bound [a]
  simp [savings] at *
  omega

theorem defect : Defect d.savings L := by
  intro x y
  have hi := d.cut_bound (d.optimal (x++y)).1 x y rfl
  have lo := d.best_add x y
  unfold savings
  rw [abs_le]
  omega

/-- The parse count is exactly the difference between symbol and token
counts for an actual concatenation of legal tokens. -/
theorem parse_tokens {w : List A} {n : ℕ} :
    d.Parse w n ↔ ∃ ts : Batch A, (∀ t ∈ ts, d.token t) ∧
      ts.flatten = w ∧ n + ts.length = w.length := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],by simp,rfl,rfl⟩
    | @push v k t hv ht ih =>
      obtain ⟨ts,ok,hf,hlen⟩ := ih
      refine ⟨ts++[t],?_,by simp [hf],?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with g|g
        · exact ok u g
        · simpa [(List.mem_singleton.mp g)] using ht
      · have hp := (d.bounds t ht).1
        simp only [List.length_append,List.length_singleton]
        omega
  · rintro ⟨ts,ok,rfl,hlen⟩
    induction ts using List.reverseRecOn generalizing n with
    | nil =>
      simp at hlen
      subst n
      exact .nil
    | append_singleton ts t ih =>
      have ht := ok t (by simp)
      have hs : ∀ u ∈ ts, d.token u := fun u hu => ok u (by simp [hu])
      have prev : ∃ m, d.Parse ts.flatten m ∧ m + ts.length = ts.flatten.length := by
        have le : ts.length ≤ ts.flatten.length := by
          clear ih hlen ok
          induction ts with
          | nil => simp
          | cons a ts ih =>
            have h := (d.bounds a (hs a (by simp))).1
            have g := ih (fun u hu => hs u (by simp [hu]))
            rw [List.length_cons,List.flatten_cons,List.length_append]
            omega
        exact ⟨_,ih hs (Nat.sub_add_cancel le),Nat.sub_add_cancel le⟩
      obtain ⟨m,hp,hm⟩ := prev
      simp only [List.flatten_append,List.flatten_singleton,List.length_append,
        List.length_singleton] at hlen ⊢
      have pos := (d.bounds t ht).1
      rw [show n = m + (t.length-1) by omega]
      exact .push hp ht

end Dictionary
end
end SSM.Rows
#print axioms SSM.Rows.Dictionary.optimal
#print axioms SSM.Rows.Dictionary.defect
#print axioms SSM.Rows.Dictionary.parse_tokens
