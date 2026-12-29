import Semantic

/-! Uniform stabilization of the future congruence on all coordinate faces.
A finite basis of *pairs* suffices. Subtracting such a pair is performed
only on the proof indices. Histories in the machine are never decremented. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical

variable {n : ℕ} {Y : Type} (f : Counts n → Y)

def deep (S : Face n) (B : ℕ) (w : Counts n) : Prop := ∀ i ∈ S, B ≤ w i

def stable (S : Face n) (p : Counts n × Counts n) (B M : ℕ) : Prop :=
  ∀ w, deep S B w → ∀ m : ℕ, M ∣ m → Future f (m • p.1 + w) (m • p.2 + w)

/-- Repeating a move reuses the same buffer each time. -/
theorem repeat_buffer {x y w : Counts n} (h : Future f (x+w) (y+w)) (t : ℕ) :
    Future f (t • x + w) (t • y + w) := by
  induction t with
  | zero => simp [Future]
  | succ t ih =>
    rw [succ_nsmul,succ_nsmul]
    intro z
    calc
      _ = (f (t • x + y + w + z)) := by
        convert extend f h (t • x) z using 2 <;> abel
      _ = _ := by convert extend f ih y z using 2 <;> abel

theorem buffered (S : Face n) (p : Counts n × Counts n) {M : ℕ}
    (h : (M:ℚ) • (vec p.1 - vec p.2) ∈ moves f S) :
    ∃ B, stable f S p B M := by
  obtain ⟨u,v,_,hv,eq,e⟩ := h
  have same : M • p.1 + v = M • p.2 + u := by
    apply vec_inj
    rw [vec_add,vec_add,vec_scale,vec_scale,add_comm _ (vec u)]
    rw [smul_sub] at e
    exact sub_eq_sub_iff_add_eq_add.mp e
  refine ⟨Finset.univ.sup v,?_⟩
  rintro w hw m ⟨t,rfl⟩
  have le : v ≤ w := by
    intro i
    by_cases hi : i ∈ S
    · exact (Finset.le_sup (f:=v) (Finset.mem_univ i)).trans (hw i hi)
    · rw [hv i hi]; exact Nat.zero_le _
  have h0 : Future f (M • p.1 + v) (M • p.2 + v) := by
    rw [same,add_comm _ u,add_comm _ v]
    exact extend f eq _
  rw [mul_comm M t,mul_smul,mul_smul]
  have hx := extend f (repeat_buffer f h0 t) (w-v)
  have cancel : v + (w-v) = w := by
    funext i
    exact Nat.add_sub_of_le (le i)
  simpa only [add_assoc,cancel] using hx

theorem single_buffer (S : Face n) (p : Counts n × Counts n)
    (h : vec p.1 - vec p.2 ∈ hidden f S) :
    ∃ B M, 0 < M ∧ stable f S p B M := by
  obtain ⟨M,hM,ok⟩ := clear_move f h
  obtain ⟨B,hB⟩ := buffered f S p ok
  exact ⟨B,M,hM,hB⟩

theorem common_constants {ι : Type} [Fintype ι] (P : ι → ℕ → ℕ → Prop)
    (ex : ∀ i, ∃ B M, 0 < M ∧ P i B M)
    (mono : ∀ i b m B M, b ≤ B → m ∣ M → P i b m → P i B M) :
    ∃ B M, 0 < M ∧ ∀ i, P i B M := by
  choose b m h using ex
  exact ⟨Finset.univ.sup b,∏ i, m i,Finset.prod_pos (fun i _ => (h i).1),
    fun i => mono i _ _ _ _ (Finset.le_sup (f:=b) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (h i).2⟩

theorem stable_mono (S : Face n) (p : Counts n × Counts n) (b m B M : ℕ)
    (le : b ≤ B) (dvd : m ∣ M) (h : stable f S p b m) : stable f S p B M :=
  fun w hw k hk => h w (fun i hi => le.trans (hw i hi)) k (dvd.trans hk)

theorem stable_add (S : Face n) (p q : Counts n × Counts n) {B M : ℕ}
    (hp : stable f S p B M) (hq : stable f S q B M) : stable f S (p+q) B M := by
  intro w hw m hm z
  simp only [Prod.fst_add,Prod.snd_add,smul_add]
  calc
    _ = f (m • p.2 + m • q.1 + w + z) := by
      convert extend f (hp w hw m hm) (m • q.1) z using 2 <;> abel
    _ = _ := by convert extend f (hq w hw m hm) (m • p.2) z using 2 <;> abel

theorem pairs_pwo (s : Set (Counts n × Counts n)) : s.IsPWO := by
  have p : (Set.univ : Set (Counts n)).IsPWO := Pi.isPWO _
  exact (p.prod p).mono (by simp)

def pairs (S : Face n) : Set (Counts n × Counts n) :=
  {p | vec p.1 - vec p.2 ∈ hidden f S}

theorem sub_pair {S : Face n} {p q : Counts n × Counts n} (le : q ≤ p)
    (hp : p ∈ pairs f S) (hq : q ∈ pairs f S) : p-q ∈ pairs f S := by
  have e : ∀ a b : Counts n, b ≤ a → vec (a-b) = vec a - vec b := by
    intro a b h
    ext i
    simp [vec,Nat.cast_sub (h i)]
  change vec (p.1-q.1) - vec (p.2-q.2) ∈ hidden f S
  rw [e _ _ le.1,e _ _ le.2,sub_sub_sub_comm]
  exact (hidden f S).sub_mem hp hq

/-- A finite set of pairs controls every choice of threshold and modulus. -/
theorem finite_tests (S : Face n) :
    ∃ U : Finset (Counts n × Counts n), (∀ p ∈ U, p ∈ pairs f S) ∧
      ∀ B M, (∀ p ∈ U, stable f S p B M) →
        ∀ p ∈ pairs f S, stable f S p B M := by
  let T := {p | p ∈ pairs f S ∧ p ≠ 0}
  let U := {p | p ∈ T ∧ ∀ q ∈ T, q ≤ p → q = p}
  have anti : IsAntichain (· ≤ ·) U := by
    intro p hp q hq ne le
    exact ne (hq.2 p hp.1 le)
  let fin := anti.finite_of_partiallyWellOrderedOn (pairs_pwo U)
  refine ⟨fin.toFinset,fun p hp => ((fin.mem_toFinset.mp hp).1).1,?_⟩
  intro B M base p hp
  apply Set.WellFoundedOn.induction (P:=fun q => stable f S q B M) (pairs_pwo _).isWF hp
  intro y hy ih
  by_cases zero : y = 0
  · subst y; intro w _ m _ z; rfl
  by_cases h : ∀ q ∈ T, q ≤ y → q = y
  · exact base y (fin.mem_toFinset.mpr ⟨⟨hy,zero⟩,h⟩)
  push_neg at h
  obtain ⟨q,hq,le,ne⟩ := h
  have eq : q + (y-q) = y := by
    apply Prod.ext
    · exact funext fun i => Nat.add_sub_of_le (le.1 i)
    · exact funext fun i => Nat.add_sub_of_le (le.2 i)
  have smaller : y-q < y := by
    have hle : y-q ≤ y := ⟨fun _ => Nat.sub_le _ _,fun _ => Nat.sub_le _ _⟩
    refine lt_of_le_of_ne hle ?_
    intro e
    rw [e] at eq
    exact hq.2 (add_right_cancel (eq.trans (zero_add y).symm))
  have res := stable_add f S q (y-q) (ih q hq.1 (lt_of_le_of_ne le ne))
    (ih (y-q) (sub_pair f le hy hq.1) smaller)
  rwa [eq] at res

theorem face_constants (S : Face n) :
    ∃ B M, 0 < M ∧ ∀ p ∈ pairs f S, stable f S p B M := by
  obtain ⟨U,mem,lift⟩ := finite_tests f S
  obtain ⟨B,M,pos,base⟩ := common_constants
    (fun i : U => stable f S i.val)
    (fun i => single_buffer f S _ (mem i i.property)) (fun i => stable_mono f S i.val)
  exact ⟨B,M,pos,lift B M (fun p hp => base ⟨p,hp⟩)⟩

/-- B and M are fixed before the face and before the two histories. -/
theorem uniform :
    ∃ B M, 0 < M ∧ ∀ S : Face n, ∀ p ∈ pairs f S, stable f S p B M :=
  common_constants (fun S B M => ∀ p ∈ pairs f S, stable f S p B M) (face_constants f)
    (fun S b m B M le dvd h p hp => stable_mono f S p b m B M le dvd (h p hp))

end
end SSM.Semantic
#print axioms SSM.Semantic.uniform
