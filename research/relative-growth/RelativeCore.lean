import ShortSuffix

/-!
Relative growth of future states. Both workloads are total insertion-count
queries. The receiver knows the exact old future class, not a particular
representation with unadvertised side information. A prefix bound never
bounds the length of the distinguishing continuation.
-/
namespace SSM.Relative
noncomputable section
open SSM.Semantic SSM.Growth
open scoped Classical BigOperators
variable {n : ℕ} {Y Z : Type}

/-- The complete future class as a function of a common suffix. -/
def residual (f : Counts n → Y) (x : Counts n) : Counts n → Y := fun z => f (x + z)

theorem residual_eq (f : Counts n → Y) (x y : Counts n) :
    residual f x = residual f y ↔ Future f x y :=
  ⟨fun h z => congrFun h z, fun h => funext h⟩

theorem shifted (f : Counts n → Y) (b x y : Counts n) :
    Future (residual f b) x y ↔ Future f (b+x) (b+y) := by
  simp only [Future,residual,add_assoc]

/-- Dimension of the image of the old hidden space in the target quotient. -/
def variation (f : Counts n → Y) (g : Counts n → Z) (S : Face n) :=
  (hidden f S).map (observe g S)

def localRank (f : Counts n → Y) (g : Counts n → Z) (S : Face n) :=
  Module.finrank ℚ (variation f g S)

variable (f : Counts n → Y) (g : Counts n → Z)

def occurs (r : ℕ) : Prop :=
  ∃ (b : Counts n) (S : Face n), localRank (residual f b) (residual g b) S = r

def cost : ℕ := Nat.findGreatest (occurs f g) n

theorem rank_le (S : Face n) : localRank f g S ≤ n := by
  simpa only [localRank,Space,Module.finrank_pi,Fintype.card_fin] using
    (variation f g S).finrank_le

theorem le_cost (b : Counts n) (S : Face n) :
    localRank (residual f b) (residual g b) S ≤ cost f g :=
  Nat.le_findGreatest (rank_le _ _ _) ⟨b,S,rfl⟩

theorem cost_witness : occurs f g (cost f g) :=
  Nat.findGreatest_spec (rank_le (residual f 0) (residual g 0) ∅) ⟨0,∅,rfl⟩

def ball (n N : ℕ) : Finset (Counts n) := (words n N).image hist

theorem mem_ball (x : Counts n) (N : ℕ) : x ∈ ball n N ↔ mass x ≤ N := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    rwa [mass_hist, ← mem_words]
  · intro h
    exact Finset.mem_image.mpr ⟨realize x, (mem_words _ _).mpr (by rwa [realize_length]), realizes x⟩

/-- Points in a translated face consistent with the old state of a. -/
def domain (b : Counts n) (S : Face n) (N : ℕ) (a : Counts n) :=
  (ball n N).filter (fun x => On S x ∧ Future f (b+x) a)

def answers (b : Counts n) (S : Face n) (N : ℕ) (a : Counts n) :=
  (domain f b S N a).image (fun x => residual g (b+x))

theorem mem_answers (b : Counts n) (S : Face n) (N : ℕ) (a : Counts n) (v : Counts n → Z) :
    v ∈ answers f g b S N a ↔
      ∃ x, mass x ≤ N ∧ On S x ∧ Future f (b+x) a ∧ residual g (b+x) = v := by
  simp only [answers,domain,Finset.mem_image,Finset.mem_filter,mem_ball,and_assoc]

/-- The exact set of target classes in the old class represented by a. -/
def fibre (N : ℕ) (a : Counts n) := answers f g 0 Finset.univ N a

theorem mem_fibre (N : ℕ) (a : Counts n) (v : Counts n → Z) :
    v ∈ fibre f g N a ↔ ∃ x, mass x ≤ N ∧ Future f x a ∧ residual g x = v := by
  simp [fibre,mem_answers,On]

/-- Supremum over a finite ball. Every nonempty fibre has such a representative. -/
def ambiguity (N : ℕ) : ℕ := (ball n N).sup fun a => (fibre f g N a).card

theorem fibre_le (N : ℕ) (a : Counts n) :
    (fibre f g N a).card ≤ ambiguity f g N := by
  by_cases h : (fibre f g N a).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨x,hx,eq,_⟩ := (mem_fibre f g N a v).mp hv
    have same : fibre f g N a = fibre f g N x := by
      ext u
      rw [mem_fibre,mem_fibre]
      have sub (y) : Future f y a ↔ Future f y x := by
        rw [← residual_eq,← residual_eq,(residual_eq _ _ _).mpr eq]
      simp only [sub]
    rw [same]
    exact Finset.le_sup (f:=fun a => (fibre f g N a).card) ((mem_ball _ _).mpr hx)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem ambiguity_pos (N : ℕ) : 1 ≤ ambiguity f g N := by
  apply le_trans _ (fibre_le f g N 0)
  exact Finset.card_pos.mpr ⟨_,(mem_fibre f g N 0 _).mpr
    ⟨0, by simp [mass],fun _ => rfl,rfl⟩⟩

theorem ambiguity_mono {N M : ℕ} (hm : N ≤ M) : ambiguity f g N ≤ ambiguity f g M := by
  refine Finset.sup_le fun a _ => le_trans (Finset.card_le_card ?_) (fibre_le f g M a)
  intro v hv
  obtain ⟨x,hx,e,rfl⟩ := (mem_fibre f g N a v).mp hv
  exact (mem_fibre _ _ _ _ _).mpr ⟨x,hx.trans hm,e,rfl⟩

end
end SSM.Relative
