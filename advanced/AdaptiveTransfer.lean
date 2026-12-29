import SemanticTable

/-! Transfer state counts in both directions. Only one direction uses
continuations. For bounded machines that direction requires an explicit
distinguishing horizon, recorded in the theorem statements. -/
namespace SSM.Semantic
noncomputable section
open scoped Classical
open SSM.Adaptive SSM.FixedMatrix SSM.Growth

variable {n m : ℕ} {Y : Type}

def tailCounts (p : Policy) (x : Counts n) : Counts n := fun i => x i - p.bound

theorem tail_on (p : Policy) (x : Counts n) : On (large p x) (tailCounts p x) := by
  intro i hi
  rw [large_iff] at hi
  exact Nat.sub_eq_zero_of_le (Nat.le_of_lt (lt_of_not_ge hi))

theorem tail_delta {p : Policy} {x y : Counts n} (h : label p x = label p y) :
    vec (tailCounts p x) - vec (tailCounts p y) = vec x - vec y := by
  funext i
  have t := caps h i
  have sum : x i - p.bound + y i = x i + (y i - p.bound) := by omega
  change ((x i - p.bound:ℕ):ℚ) - ((y i - p.bound:ℕ):ℚ) = (x i:ℚ) - y i
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact_mod_cast sum

theorem tail_tick (p : Policy) (x : Counts n) (a : Fin n) :
    tailCounts p (x + hist [a]) =
      if (label p x a).1.val = p.bound then tailCounts p x + hist [a] else tailCounts p x := by
  change _ = if min (x a) p.bound = p.bound then _ else _
  funext i
  by_cases h : i = a
  · subst i
    split <;> simp only [tailCounts,Pi.add_apply,hist,List.count_singleton,
      beq_self_eq_true,if_true] <;> omega
  · split <;> simp [tailCounts,hist,Ne.symm h]

theorem tail_word (p : Policy) (w : Word n) :
    ∃ u : Word n, u.length ≤ w.length ∧ hist u = tailCounts p (hist w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],by simp,by ext; simp [tailCounts,hist]⟩
  | append_singleton w a ih =>
    obtain ⟨v,hv,e⟩ := ih
    rw [hist_append,tail_tick]
    split
    · exact ⟨v++[a],by simp [hv],by rw [hist_append,e]⟩
    · exact ⟨v,by simp; omega,e⟩

theorem read_tick (P : Table m n) (x : Counts n) (a : Fin n) :
    readTable P (x + hist [a]) = step P (readTable P x) a := by
  have h := profile_step P (realize x) a
  rwa [← table_word,← table_word,hist_append,realizes] at h

abbrev Packed (p : Policy) (m n : ℕ) := Label p n × (Fin m → Option ℚ)

def packed (P : Table m n) (p : Policy) (x : Counts n) : Packed p m n :=
  (label p x,readTable P (tailCounts p x))

def packStep (P : Table m n) (p : Policy) (s : Packed p m n) (a : Fin n) : Packed p m n :=
  (advance p s.1 (hist [a]),if (s.1 a).1.val = p.bound then step P s.2 a else s.2)

theorem pack_fold (P : Table m n) (p : Policy) (w : Word n) :
    w.foldl (packStep P p) (packed P p 0) = packed P p (hist w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [List.foldl_append,ih,hist_append]
    simp only [List.foldl_cons,List.foldl_nil,packStep,packed,label_update,tail_tick]
    split <;> simp only [read_tick]

variable (f : Counts n → Y)

theorem pack_read (p : Policy) (hp : SoundPolicy f p) :
    ∃ d : Packed p (rows n) n → Y, ∀ x, d (packed (compile f) p x) = f x := by
  apply decoder _ _
  intro x y h
  obtain ⟨hl,he⟩ := Prod.mk.inj h
  have hy : On (large p x) (tailCounts p y) := by rw [large_eq hl]; exact tail_on _ _
  have hiddenDiff := table_detects f (tail_on p x) hy he
  rw [tail_delta hl] at hiddenDiff
  simpa using hp x y hl hiddenDiff 0

theorem pack_bound (P : Table m n) (p : Policy) (N : ℕ) :
    reached (fun w => w.foldl (packStep P p) (packed P p 0)) N ≤
    Fintype.card (Label p n) * reached (profile P) N := by
  have sub : (words n N).image (fun w => w.foldl (packStep P p) (packed P p 0)) ⊆
      Finset.univ ×ˢ (words n N).image (profile P) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u,len,eq⟩ := tail_word p w
    rw [pack_fold]
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr
      ⟨u,(mem_words u N).mpr (len.trans ((mem_words w N).mp hw)),?_⟩⟩
    rw [← table_word,eq]
    rfl
  simpa only [reached,Finset.card_product,Finset.card_univ] using Finset.card_le_card sub

/-- An unrestricted implementation may use any state type. The read and
update laws are required only on the promised prefixes for bounded runs. -/
def Correct {C : Type} (init : C) (update : C → Fin n → C) (read : C → Y) (H : ℕ) :=
  ∀ w : Word n, w.length ≤ H → read (w.foldl update init) = f (hist w)

def Reflects {C : Type} (state : Word n → C) (N : ℕ) : Prop :=
  ∀ u v : Word n, u.length ≤ N → v.length ≤ N → state u = state v →
    Future f (hist u) (hist v)

theorem reflects_all {C : Type} (init : C) (update : C → Fin n → C) (read : C → Y)
    (ok : ∀ w : Word n, read (w.foldl update init) = f (hist w)) (N : ℕ) :
    Reflects f (fun w => w.foldl update init) N := by
  intro u v _ _ e z
  change u.foldl update init = v.foldl update init at e
  have cmp := (ok (u++realize z)).symm.trans
    ((show read ((u++realize z).foldl update init) =
      read ((v++realize z).foldl update init) by rw [List.foldl_append,List.foldl_append,e]).trans
      (ok (v++realize z)))
  simpa only [hist_append,realizes] using cmp

/-- If two prefixes have the same support and are future equivalent,
they agree on *all* currently defined rows of the compiled table. -/
theorem profile_of_future {u v : Word n} (e : supp (hist u) = supp (hist v))
    (h : Future f (hist u) (hist v)) : profile (compile f) u = profile (compile f) v := by
  apply table_equal f e
  exact Submodule.subset_span ⟨_,_,on_iff.mpr (fun _ t => t),on_iff.mpr (by rw [e]),h,rfl⟩

theorem lower_transfer {C : Type} [DecidableEq C] (state : Word n → C) (N : ℕ)
    (ok : Reflects f state N) :
    reached (profile (compile f)) N ≤ Fintype.card (Face n) * reached state N := by
  let key (w : Word n) := (supp (hist w),state w)
  let W := words n N
  letI : Nonempty ↥W := ⟨⟨[],(mem_words [] N).mpr (Nat.zero_le _)⟩⟩
  have det (u v : ↥W) (e : key u.val = key v.val) :
      profile (compile f) u.val = profile (compile f) v.val := by
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact profile_of_future f a (ok u.val v.val ((mem_words _ N).mp u.property)
      ((mem_words _ N).mp v.property) b)
  obtain ⟨d,hd⟩ := decoder (fun w : ↥W => key w.val) (fun w => profile (compile f) w.val) det
  have le : reached (profile (compile f)) N ≤ reached key N :=
    decoded_le N d (fun w hw => hd ⟨w,(mem_words w N).mpr hw⟩)
  have sub : W.image key ⊆ Finset.univ ×ˢ W.image state := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩
  apply le.trans
  simpa only [reached,W,Finset.card_product,Finset.card_univ] using Finset.card_le_card sub

def degree := q (compile f)
def overhead := (degree f + 1)^degree f * Fintype.card (Face n)

theorem state_lower {C : Type} [DecidableEq C] (state : Word n → C) (N : ℕ)
    (ok : Reflects f state N) :
    (N+1)^degree f ≤ overhead f * reached state N := by
  unfold overhead
  rw [mul_assoc]
  exact (adaptive_lower (compile f) N).trans (Nat.mul_le_mul_left _ (lower_transfer f state N ok))

theorem all_length_lower {C : Type} [DecidableEq C] (init : C)
    (update : C → Fin n → C) (read : C → Y)
    (ok : ∀ w : Word n, read (w.foldl update init) = f (hist w)) (N : ℕ) :
    (N+1)^degree f ≤ overhead f * reached (fun w => w.foldl update init) N :=
  state_lower f _ N (reflects_all f init update read ok N)

/-- A single all-length machine, not a different lookup table at each N. -/
theorem adaptive_compiler :
    ∃ (p : Policy) (d : Packed p (rows n) n → Y) (C : ℕ),
      let state := fun w : Word n => w.foldl (packStep (compile f) p) (packed (compile f) p 0)
      (∀ w, d (state w) = f (hist w)) ∧ ∀ N, reached state N ≤ C*(N+1)^degree f := by
  obtain ⟨p,hp⟩ := policy_exists f
  obtain ⟨d,hd⟩ := pack_read f p hp
  obtain ⟨C,hC⟩ := adaptive_upper (compile f)
  refine ⟨p,d,Fintype.card (Label p n) * C,?_,?_⟩
  · intro w
    simp only [pack_fold,hd]
  · intro N
    rw [mul_assoc]
    exact (pack_bound (compile f) p N).trans (Nat.mul_le_mul_left _ (hC N))

end
end SSM.Semantic
#print axioms SSM.Semantic.lower_transfer
#print axioms SSM.Semantic.all_length_lower
#print axioms SSM.Semantic.adaptive_compiler
