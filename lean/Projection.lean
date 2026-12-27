import Std

namespace Projection
variable {T : Type} [DecidableEq T]

-- Each token belongs to the word indexed by it, exactly once.
-- Members of one word all index the very same ordered word.
structure Blocks (T : Type) [DecidableEq T] where
  word : T → List T
  once : ∀ x, (word x).count x = 1
  same : ∀ x y, y ∈ word x → word y = word x

def Best (w : T → Nat) (b : List T) (x : T) :=
  x ∈ b ∧ ∀ y ∈ b, w x ≤ w y

theorem exists_best (w : T → Nat) (b : List T) (hne : b ≠ []) :
    ∃ x, Best w b x := by
  induction b with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x,by simp [Best]⟩
    obtain ⟨y,hy,hw⟩ := ih h
    by_cases g : w x ≤ w y
    · refine ⟨x,by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans g (hw _ m)
    · refine ⟨y,by simp [hy],?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · omega
      · exact hw _ m

variable (B : Blocks T) (w : T → Nat)

theorem nonempty (x : T) : B.word x ≠ [] := by
  have h := B.once x
  intro e
  simp [e] at h

noncomputable def rep (x : T) :=
  Classical.choose (exists_best w (B.word x) (nonempty B x))

theorem minimal (x : T) : Best w (B.word x) (rep B w x) :=
  Classical.choose_spec (exists_best w (B.word x) (nonempty B x))

theorem same_rep (x y : T) (h : y ∈ B.word x) :
    rep B w y = rep B w x := by
  have eq := B.same x y h
  unfold rep
  congr 1
  rw [eq]

noncomputable def phi (x : T) : List T :=
  if x = rep B w x then B.word x else []

theorem on_word (x : T) : (B.word x).flatMap (phi B w) = B.word x := by
  have hk : ∀ l : List T, (∀ y ∈ l, y ∈ B.word x) →
      l.flatMap (phi B w) = (List.replicate (l.count (rep B w x)) (B.word x)).flatten := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro h
      have mem := h y (by simp)
      rw [List.flatMap_cons, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),
        phi, same_rep B w x y mem, B.same x y mem, List.count_cons]
      by_cases e : y = rep B w x
      · simp [e, List.replicate_succ]
      · simp [e]
  have h := B.once (rep B w x)
  rw [B.same x _ (minimal B w x).1] at h
  rw [hk _ (fun _ hz => hz), h]
  simp

theorem retract (ids : List T) :
    (ids.flatMap B.word).flatMap (phi B w) = ids.flatMap B.word := by
  simp only [List.flatMap_assoc, on_word]

theorem count_phi (x y : T) :
    (phi B w y).count x = if y = rep B w x then 1 else 0 := by
  by_cases mem : x ∈ B.word y
  · have e := B.same y x mem
    have h := B.once x
    rw [e] at h
    rw [phi,same_rep B w y x mem]
    split <;> simp [h]
  · have ne : y ≠ rep B w x := by
      intro eq
      apply mem
      rw [eq,B.same x _ (minimal B w x).1]
      exact List.count_pos_iff.mp (by rw [B.once]; decide)
    rw [phi,if_neg ne]
    split <;> simp [List.count_eq_zero.mpr mem]

theorem count_map (x : T) (s : List T) :
    (s.flatMap (phi B w)).count x = s.count (rep B w x) := by
  induction s with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.count_append,count_phi,ih,List.count_cons]
    simp [Nat.add_comm]

theorem whole (s : List T) :
    ∃ ids : List T, s.flatMap (phi B w) = ids.flatMap B.word := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ids,e⟩ := ih
    rw [List.flatMap_cons,e,phi]
    split
    · exact ⟨x::ids,rfl⟩
    · exact ⟨ids,rfl⟩

-- Only the dictionary is deduplicated. A parse can refer to one phrase many times.
def trim : List (List T) → List (List T)
  | [] => []
  | x :: xs => if x = [] ∨ x ∈ trim xs then trim xs else x :: trim xs

theorem trim_mem (s : List T) (D : List (List T)) :
    s ∈ trim D ↔ s ≠ [] ∧ s ∈ D := by
  induction D generalizing s with
  | nil => simp [trim]
  | cons x xs ih =>
    rw [trim]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      constructor
      · exact fun e => ⟨e.1, Or.inr e.2⟩
      · rintro ⟨hs, rfl | hm⟩
        · exact ⟨hs, ((ih _).mp (h.resolve_left hs)).2⟩
        · exact ⟨hs,hm⟩
    · simp only [List.mem_cons, ih]
      rename_i h
      constructor
      · rintro (rfl | ⟨ne,hm⟩)
        · exact ⟨fun e => h (Or.inl e), Or.inl rfl⟩
        · exact ⟨ne,Or.inr hm⟩
      · rintro ⟨ne,hx⟩
        exact hx.imp id (fun hm => ⟨ne,hm⟩)

theorem trim_ok (D : List (List T)) :
    (trim D).Nodup ∧ (trim D).length ≤ D.length ∧
    ∀ x, (trim D).flatten.count x ≤ D.flatten.count x := by
  induction D with
  | nil => simp [trim]
  | cons s ss ih =>
    rw [trim]
    obtain ⟨hn,hl,hc⟩ := ih
    split
    · refine ⟨hn,by simp; omega,?_⟩
      intro x
      rw [List.flatten_cons,List.count_append]
      exact Nat.le_trans (hc x) (Nat.le_add_left _ _)
    · rename_i h
      refine ⟨List.nodup_cons.mpr ⟨fun h' => h (Or.inr h'),hn⟩,by simp [hl],?_⟩
      intro x
      simp only [List.flatten_cons,List.count_append]
      exact Nat.add_le_add_left (hc x) _

omit [DecidableEq T] in
theorem map_flat (f : T → List T) (D : List (List T)) :
    (D.map (List.flatMap f)).flatten = D.flatten.flatMap f := by
  induction D with
  | nil => rfl
  | cons s ss ih => simp only [List.map_cons,List.flatten_cons,List.flatMap_append,ih]

def Parses (D : List (List T)) (s : List T) (k : Nat) :=
  ∃ p : List (List T), (∀ d ∈ p, d ∈ D) ∧ p.flatten = s ∧ p.length ≤ k

theorem dominates (D : List (List T)) :
    ∃ D' : List (List T), D'.Nodup ∧ D'.length ≤ D.length ∧
      (∀ x, D'.flatten.count x ≤ D.flatten.count x) ∧
      (∀ d ∈ D', d ≠ [] ∧ ∃ ids : List T, d = ids.flatMap B.word) ∧
      (∀ ids : List T, ∀ k, Parses D (ids.flatMap B.word) k →
        Parses D' (ids.flatMap B.word) k) := by
  let freq := fun x => D.flatten.count x
  let f := phi B freq
  let E := D.map (List.flatMap f)
  obtain ⟨hn,hl,hc⟩ := trim_ok E
  refine ⟨trim E,hn,by simpa [E] using hl,?_,?_,?_⟩
  · intro x
    apply Nat.le_trans (hc x)
    unfold E f
    rw [map_flat,count_map]
    exact (minimal B freq x).2 x (List.count_pos_iff.mp (by rw [B.once]; decide))
  · intro d hd
    obtain ⟨hne,hm⟩ := (trim_mem d E).mp hd
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨hne,whole B freq s⟩
  · rintro ids k ⟨p,hp,eq,le⟩
    let p' := p.map (List.flatMap f)
    refine ⟨p'.filter (fun d => decide (d ≠ [])),?_,?_,?_⟩
    · intro d hd
      obtain ⟨hm,ne⟩ := List.mem_filter.mp hd
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
      exact (trim_mem _ E).mpr ⟨of_decide_eq_true ne,List.mem_map.mpr ⟨s,hp s hs,rfl⟩⟩
    · rw [List.flatten_filter_ne_nil]
      unfold p' f
      rw [map_flat,eq,retract]
    · apply Nat.le_trans List.filter_sublist.length_le
      simpa [p'] using le

#print axioms exists_best
#print axioms retract
#print axioms count_map
#print axioms whole
#print axioms trim_ok
#print axioms dominates
end Projection
