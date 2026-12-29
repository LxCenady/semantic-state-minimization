import FiniteLabels
import StreamingBridge

/-! All-length word streams. Control may inspect the *current* counters,
but may not reconstruct its state afresh from the whole history. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical
open SSM.RationalKernel SSM.StreamingBridge

variable {n k : ℕ} {Y C : Type}
abbrev Counter (n k : ℕ) := Space n →ₗ[ℚ] Space k
abbrev Word (n : ℕ) := List (Fin n)
def hist (w : Word n) : Counts n := fun i => w.count i

theorem hist_append (u v : Word n) : hist (u++v) = hist u + hist v := by
  ext; simp [hist]

def realize (x : Counts n) : Word n := canonical (fun i => (x i : ℤ))

theorem realizes (x : Counts n) : hist (realize x) = x := by
  have h := canonical_count (fun i => (x i : ℤ)) (fun i => Int.natCast_nonneg _)
  funext i
  exact_mod_cast (show ((hist (realize x) i) : ℤ) = x i from congrFun h i)

def tick (A : Counter n k) (u : Space k → C → Fin n → C)
    (s : Space k × C) (i : Fin n) : Space k × C :=
  (s.1 + A (vec (hist [i])),u s.1 s.2 i)

def run (A : Counter n k) (c : C) (u : Space k → C → Fin n → C) (w : Word n) :=
  w.foldl (tick A u) (0,c)

theorem run_total (A : Counter n k) (c : C) (u : Space k → C → Fin n → C) (w : Word n) :
    (run A c u w).1 = A (vec (hist w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hz : vec (hist ([] : Word n)) = 0 := by ext; simp [vec,hist]
    rw [hz,map_zero]; rfl
  | append_singleton w i ih =>
    rw [hist_append,vec_add,map_add,← ih]
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,tick]

variable (f : Counts n → Y)

def Online (A : Counter n k) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (c : C) (u : Space k → C → Fin n → C)
    (read : Space k × C → Y), ∀ w, read (run A c u w) = f (hist w)

def Admissible (A : Counter n k) : Prop :=
  ∀ S : Face n, ∀ v : Space n, On S v → A v = 0 → v ∈ hidden f S

theorem continuation (A : Counter n k) (c : C) (u : Space k → C → Fin n → C)
    (read : Space k × C → Y) (ok : ∀ w, read (run A c u w) = f (hist w))
    {x y : Counts n} (eq : run A c u (realize x) = run A c u (realize y)) :
    Future f x y := by
  intro z
  have shared : run A c u (realize x ++ realize z) = run A c u (realize y ++ realize z) := by
    unfold run at *
    rw [List.foldl_append,List.foldl_append,eq]
  have e := congrArg read shared
  simpa only [ok,hist_append,realizes] using e

/-- Necessity on nonnegative histories. Interpolate between c copies of
each prefix. The c+1 points force a collision even for order-sensitive control. -/
theorem hidden_of_collision (A : Counter n k) (ok : Online f A)
    (S : Face n) (x y : Counts n) (hx : On S x) (hy : On S y)
    (eq : A (vec x) = A (vec y)) : vec x - vec y ∈ hidden f S := by
  obtain ⟨C,fin,c,u,read,correct⟩ := ok
  letI : Fintype C := fin
  let m := Fintype.card C
  let line (i : Fin (m+1)) := i.val • x + (m-i.val) • y
  have onLine (i) : On S (line i) := by
    intro j hj
    simp [line,hx j hj,hy j hj]
  have mix (i : Fin (m+1)) :
      vec (line i) = (i.val:ℚ) • (vec x - vec y) + (m:ℚ) • vec y := by
    unfold line
    rw [vec_add,vec_scale,vec_scale,Nat.cast_sub (Nat.le_of_lt_succ i.isLt),sub_smul,smul_sub]
    abel
  have constant (i) : (run A c u (realize (line i))).1 = (m:ℚ) • A (vec y) := by
    rw [run_total,realizes,mix,map_add,map_smul,map_smul,map_sub,eq,sub_self,smul_zero,zero_add]
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (run A c u (realize (line i))).2) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have rel := continuation f A c u read correct
    (Prod.ext ((constant i).trans (constant j).symm) same)
  have mem : vec (line i) - vec (line j) ∈ hidden f S :=
    Submodule.subset_span ⟨_,_,onLine i,onLine j,rel,rfl⟩
  rw [mix,mix,add_sub_add_right_eq_sub,← sub_smul] at mem
  have nz : (i.val:ℚ) - j.val ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne ne))
  exact ((hidden f S).smul_mem_iff nz).mp mem

theorem rational_difference (S : Face n) (v : Space n) (hv : On S v) :
    ∃ (b : ℕ) (x y : Counts n), b ≠ 0 ∧ On S x ∧ On S y ∧
      (b:ℚ) • v = vec x - vec y := by
  obtain ⟨b,hb,z,hz⟩ := clear_denominators n v
  have ho (i) (hi : i ∉ S) : z i = 0 := by
    have e := congrFun hz i
    simpa [hv i hi,asRat] using e
  refine ⟨b,fun i => (z i).toNat,fun i => (-z i).toNat,hb,
    fun i hi => by simp [ho i hi],fun i hi => by simp [ho i hi],?_⟩
  rw [← hz]
  funext i
  have e : z i = ((z i).toNat:ℤ) - ((-z i).toNat:ℤ) := by omega
  change (z i:ℚ) = ((z i).toNat:ℚ) - ((-z i).toNat:ℚ)
  exact_mod_cast e

theorem necessary (A : Counter n k) (ok : Online f A) : Admissible f A := by
  intro S v hv zero
  obtain ⟨b,x,y,hb,hx,hy,h⟩ := rational_difference S v hv
  have eq : A (vec x) = A (vec y) := by
    rw [← sub_eq_zero,← map_sub,← h,map_smul,zero,smul_zero]
  apply ((hidden f S).smul_mem_iff (by exact_mod_cast hb : (b:ℚ) ≠ 0)).mp
  rw [h]
  exact hidden_of_collision f A ok S x y hx hy eq

/-- Only an existence lemma. Unreachable labels may decode arbitrarily. -/
theorem decoder {U V W : Type} [Nonempty U] (key : U → V) (answer : U → W)
    (ok : ∀ x y, key x = key y → answer x = answer y) :
    ∃ d : V → W, ∀ x, d (key x) = answer x := by
  let pick (v : V) := if h : ∃ x, key x = v then Classical.choose h else Classical.arbitrary U
  refine ⟨fun v => answer (pick v),fun x => ok _ _ ?_⟩
  have h : ∃ u, key u = key x := ⟨x,rfl⟩
  simpa only [pick,dif_pos h] using Classical.choose_spec h

def Standard (p : Policy) (A : Counter n k) : Prop :=
  ∃ d : Space k × Label p n → Y, ∀ x, d (A (vec x),label p x) = f x

theorem standard_of_admissible (p : Policy) (hp : SoundPolicy f p)
    (A : Counter n k) (ok : Admissible f A) : Standard f p A := by
  apply decoder (fun x => (A (vec x),label p x)) f
  intro x y h
  obtain ⟨ha,hl⟩ := Prod.mk.inj h
  have hv := ok _ _ (label_support hl) (by rw [map_sub,ha,sub_self])
  simpa using hp x y hl hv 0

theorem online_of_standard (p : Policy) (A : Counter n k) (h : Standard f p A) :
    Online f A := by
  obtain ⟨d,hd⟩ := h
  let u (_ : Space k) (l : Label p n) (i) := advance p l (hist [i])
  let c := label p (hist ([] : Word n))
  refine ⟨Label p n,inferInstance,c,u,d,?_⟩
  intro w
  have inv : (run A c u w).2 = label p (hist w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w i ih =>
      rw [hist_append,← label_update,← ih]
      simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,tick,u]
  rw [← hd,← run_total A c u w,← inv]

/-- The policy depends only on the query. One and the same finite automaton
works for *all* widths and all valid rational maps, with varying readout. -/
theorem uniform_criterion :
    ∃ p : Policy, SoundPolicy f p ∧ ∀ k (A : Counter n k),
      (Online f A ↔ Admissible f A) ∧ (Admissible f A ↔ Standard f p A) := by
  obtain ⟨p,hp⟩ := policy_exists f
  refine ⟨p,hp,fun k A => ?_⟩
  exact ⟨⟨necessary f A,fun h => online_of_standard f p A (standard_of_admissible f p hp A h)⟩,
    ⟨standard_of_admissible f p hp A,fun h => necessary f A (online_of_standard f p A h)⟩⟩

theorem online_iff (A : Counter n k) : Online f A ↔ Admissible f A := by
  obtain ⟨_,_,h⟩ := uniform_criterion f
  exact (h k A).1

end
end SSM.Semantic
#print axioms SSM.Semantic.uniform_criterion
