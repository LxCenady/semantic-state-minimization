import FixedMatrix

/-! Future equality for total queries on insertion counts. No definability
assumption is needed for the algebraic statements in this file. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical

abbrev Counts (n : ℕ) := Fin n → ℕ
abbrev Space (n : ℕ) := Fin n → ℚ
abbrev Face (n : ℕ) := Finset (Fin n)

variable {n : ℕ} {Y : Type} (f : Counts n → Y)

def Future (x y : Counts n) : Prop := ∀ z, f (x + z) = f (y + z)

theorem extend {x y : Counts n} (h : Future f x y) (w : Counts n) :
    Future f (x + w) (y + w) := fun z => by rw [add_assoc,add_assoc]; exact h _

theorem plus {x y a b : Counts n} (h : Future f x y) (g : Future f a b) :
    Future f (x + a) (y + b) := by
  intro z
  exact (extend f h a z).trans (by rw [add_comm y a,add_comm y b]; exact extend f g y z)

theorem scale {x y : Counts n} (h : Future f x y) (t : ℕ) :
    Future f (t • x) (t • y) := by
  induction t with
  | zero => simp [Future]
  | succ t ih => rw [succ_nsmul,succ_nsmul]; exact plus f ih h

def On {R : Type} [Zero R] (S : Face n) (x : Fin n → R) := ∀ i, i ∉ S → x i = 0

def vec (x : Counts n) : Space n := fun i => x i

theorem vec_inj : Function.Injective (vec (n:=n)) := by
  intro x y h
  funext i
  exact_mod_cast (show (x i : ℚ) = y i from congrFun h i)

theorem vec_add (x y : Counts n) : vec (x+y) = vec x + vec y := by
  ext; simp [vec]

theorem vec_scale (t : ℕ) (x : Counts n) : vec (t • x) = (t:ℚ) • vec x := by
  ext; simp [vec]

def moves (S : Face n) : Set (Space n) :=
  {d | ∃ x y, On S x ∧ On S y ∧ Future f x y ∧ d = vec x - vec y}

def hidden (S : Face n) : Submodule ℚ (Space n) := Submodule.span ℚ (moves f S)

theorem times_move {S : Face n} {v : Space n} (hv : v ∈ moves f S) (t : ℕ) :
    (t:ℚ) • v ∈ moves f S := by
  obtain ⟨x,y,hx,hy,eq,rfl⟩ := hv
  exact ⟨t • x,t • y,fun i hi => by simp [hx i hi],fun i hi => by simp [hy i hi],
    scale f eq t,by rw [vec_scale,vec_scale,smul_sub]⟩

theorem add_moves {S : Face n} {v u : Space n} (hv : v ∈ moves f S) (hu : u ∈ moves f S) :
    v+u ∈ moves f S := by
  obtain ⟨x,y,hx,hy,eq,rfl⟩ := hv
  obtain ⟨a,b,ha,hb,eq',rfl⟩ := hu
  exact ⟨x+a,y+b,fun i hi => by simp [hx i hi,ha i hi],
    fun i hi => by simp [hy i hi,hb i hi],plus f eq eq',by rw [vec_add,vec_add]; abel⟩

theorem int_move {S : Face n} {v : Space n} (hv : v ∈ moves f S) (t : ℤ) :
    (t:ℚ) • v ∈ moves f S := by
  cases t with
  | ofNat t => simpa using times_move f hv t
  | negSucc t =>
    have neg : -v ∈ moves f S := by
      obtain ⟨x,y,hx,hy,eq,rfl⟩ := hv
      exact ⟨y,x,hy,hx,fun z => (eq z).symm,neg_sub _ _⟩
    rw [Int.negSucc_eq,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,neg_smul,← smul_neg]
    simpa only [Nat.cast_add,Nat.cast_one] using times_move f neg (t+1)

/-- A rational hidden direction has a positive integer multiple that is an
actual difference of two future-equivalent nonnegative histories on the face. -/
theorem clear_move {S : Face n} {v : Space n} (hv : v ∈ hidden f S) :
    ∃ m : ℕ, 0 < m ∧ (m:ℚ) • v ∈ moves f S := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1,by decide,by simpa using hx⟩
  | zero =>
    refine ⟨1,by decide,0,0,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,?_⟩
    simp
  | add x y _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
    have h := add_moves f (times_move f ea b) (times_move f eb a)
    rw [Nat.cast_mul,smul_add]
    simpa only [← mul_smul,mul_comm (b:ℚ) (a:ℚ)] using h
  | smul c x _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    refine ⟨c.den*a,Nat.mul_pos c.den_pos ha,?_⟩
    rw [Nat.cast_mul,← mul_smul,mul_right_comm,Rat.den_mul_eq_num,mul_smul]
    exact int_move f ea c.num

theorem hidden_mono {S T : Face n} (h : S ⊆ T) : hidden f S ≤ hidden f T := by
  apply Submodule.span_mono
  rintro _ ⟨x,y,hx,hy,eq,rfl⟩
  exact ⟨x,y,fun i hi => hx i (fun e => hi (h e)),fun i hi => hy i (fun e => hi (h e)),eq,rfl⟩

end
end SSM.Semantic
#print axioms SSM.Semantic.clear_move
