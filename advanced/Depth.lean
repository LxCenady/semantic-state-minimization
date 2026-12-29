import Modulus

/-! The compiler maximizes a bad depth on each nonempty face. Testing a
candidate threshold needs only pairs supported on the face under test.
No universal quantification over counter matrices is involved. -/
namespace SSM.Semantic
open scoped Classical
variable {n : ℕ} {Y : Type} (f : Counts n → Y)

def BadDepth (M B : ℕ) := ∃ (S : Face n) (x y : Counts n),
  On S x ∧ On S y ∧ deep S B x ∧ deep S B y ∧ (∀ i, x i ≡ y i [MOD M]) ∧
  vec x - vec y ∈ hidden f S ∧ ¬ Future f x y

theorem depth_iff (p : Policy) : SoundPolicy f p ↔ ¬BadDepth f p.modulus p.bound := by
  constructor
  · rintro ok ⟨S,x,y,hx,hy,dx,dy,res,e,bad⟩
    have incl : S ⊆ large p x := fun i hi => (large_iff _ _ _).mpr (dx i hi)
    have lab : label p x = label p y := by
      funext i
      apply Prod.ext
      · apply Fin.ext
        by_cases hi : i ∈ S
        · exact (min_eq_right (dx i hi)).trans (min_eq_right (dy i hi)).symm
        · simp [label,hx i hi,hy i hi]
      · exact Fin.ext (res i)
    exact bad (ok x y lab (hidden_mono f incl e))
  · intro no x y eq hv
    let S := large p x
    let cut (u : Counts n) : Counts n := fun i => if i ∈ S then u i else 0
    let tail : Counts n := fun i => if i ∈ S then 0 else x i
    have onS (u) : On S (cut u) := by intro i hi; simp [cut,hi]
    have outside (i) (hi : i ∉ S) : x i = y i := by
      have e := caps eq i
      have lt : x i < p.bound := lt_of_not_ge (fun h => hi ((large_iff _ _ _).mpr h))
      omega
    have dx : deep S p.bound (cut x) := by
      intro i hi
      simp only [cut,if_pos hi]
      exact (large_iff _ _ _).mp hi
    have dy : deep S p.bound (cut y) := by
      intro i hi
      simp only [cut,if_pos hi]
      exact (large_iff _ _ _).mp (by rw [← large_eq eq]; exact hi)
    have res (i) : cut x i ≡ cut y i [MOD p.modulus] := by
      by_cases hi : i ∈ S
      · simpa only [cut,if_pos hi] using residues eq i
      · simp only [cut,if_neg hi]; rfl
    have addx : cut x + tail = x := by
      funext i
      by_cases hi : i ∈ S <;> simp [cut,tail,hi]
    have addy : cut y + tail = y := by
      funext i
      by_cases hi : i ∈ S
      · simp [cut,tail,hi]
      · simp [cut,tail,hi,outside i hi]
    have delta : vec (cut x) - vec (cut y) = vec x - vec y := by
      conv_rhs => rw [← addx,← addy,vec_add,vec_add,add_sub_add_right_eq_sub]
    have rel : Future f (cut x) (cut y) := by
      exact Classical.byContradiction fun bad =>
        no ⟨S,_,_,onS x,onS y,dx,dy,res,by rw [delta]; exact hv,bad⟩
    simpa only [addx,addy] using extend f rel tail

theorem bad_down {M B b : ℕ} (le : b ≤ B) (h : BadDepth f M B) : BadDepth f M b := by
  obtain ⟨S,x,y,hx,hy,dx,dy,rest⟩ := h
  exact ⟨S,x,y,hx,hy,fun i hi => le.trans (dx i hi),fun i hi => le.trans (dy i hi),rest⟩

theorem threshold_test {M : ℕ} (pos : 0 < M) (clear : Clears f M) :
    ∃ L : ℕ, ∀ B, SoundPolicy f ⟨B,M,pos⟩ ↔ L ≤ B := by
  have ex := policy_at f pos clear
  refine ⟨Nat.find ex,fun B => ⟨fun h => Nat.find_min' ex h,?_⟩⟩
  intro le
  exact (depth_iff _ _).mpr fun h =>
    (depth_iff _ _).mp (Nat.find_spec ex) (bad_down f le h)

end SSM.Semantic
#print axioms SSM.Semantic.depth_iff
#print axioms SSM.Semantic.threshold_test
