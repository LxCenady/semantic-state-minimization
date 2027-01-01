import E84History
/-! Converse for one arbitrary state. No independence restriction on the encoder. -/
open Finset Real
noncomputable section
namespace E84

variable {α : Type*} {K n i : ℕ} {p : ℕ → ℝ} {t : ℝ} {s : Finset α} {X : ℕ → α → ℕ}

lemma by_cells {β : Type*} [DecidableEq β] {f : α → β} {u v : α → ℝ}
    (h : ∀ x ∈ s, ∑ y ∈ s.filter (fun z => f z = f x), u y ≤
        ∑ y ∈ s.filter (fun z => f z = f x), v y) :
    ∑ x ∈ s, u x ≤ ∑ x ∈ s, v x := by
  have ha : ∀ x ∈ s, f x ∈ s.image f := fun x hx => mem_image_of_mem f hx
  rw [← sum_fiberwise_of_maps_to ha u,← sum_fiberwise_of_maps_to ha v]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact h x hx

lemma row (hf : ∀ x ∈ s, X i x < K)
    (hp : ∀ j < K, 0 < p j) (ht : 0 < t) :
    ∑ x ∈ s, (log κ + log t + 1 + step s X i x + log (p (X i x))) ≤
      ∑ x ∈ s, t * (grid K p (fun j => step s (bin X j) i x / log 2) +
        p (X i x)/(2*log 2)) := by
  apply by_cells (s:=s) (f:=pre X i)
    (u:=fun x => log κ + log t + 1 + step s X i x + log (p (X i x)))
    (v:=fun x => t * (grid K p (fun j => step s (bin X j) i x / log 2) +
        p (X i x)/(2*log 2)))
  intro x hx
  let T := cell s X i x
  have hf' : ∀ y ∈ T, X i y < K := fun y hy => hf y (mem_filter.mp hy).1
  have ha : ∀ y ∈ T, step s X i y = loss T (X i) y := by
    intro y hy
    have he : cell s X i y = T := by
      unfold T cell
      rw [(mem_filter.mp hy).2]
    rw [step,he]
  have h := letter (s:=T) ⟨x,self_mem hx X i⟩ hf' hp ht
  have hg := grid_mono (K:=K) (p:=p) (fun j hj => (hp j hj).le)
    (y:=fun j => ∑ y ∈ T, loss T (cut (X i) j) y / log 2)
    (z:=fun j => ∑ y ∈ T, step s (bin X j) i y / log 2)
    (fun j _ => read_refine (X:=X) (Y:=bin X j) (i:=i) (s:=s) hx (below s X i x j))
  change ∑ y ∈ T, (log κ + log t + 1 + step s X i y + log (p (X i y))) ≤
      ∑ y ∈ T, t * (grid K p (fun j => step s (bin X j) i y / log 2) +
        p (X i y)/(2*log 2))
  rw [sum_congr (s₁:=T) (f:=fun y => log κ + log t + 1 + step s X i y + log (p (X i y))) rfl (g:=fun y => log κ + log t + 1 + loss T (X i) y + log (p (X i y)))
      (fun y hy => by simp only [ha y hy]),← mul_sum,sum_add_distrib (s:=T) (f:=fun y =>
      grid K p (fun j => step s (bin X j) i y / log 2)), ← sum_div,
      ← grid_sum K p T (fun y j => step s (bin X j) i y / log 2)]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hg le_rfl) ht.le)

/-- Every admissible word has the prescribed marginal type. -/
structure TypeClass (X : ℕ → α → ℕ) (s : Finset α) (n K : ℕ) (p : ℕ → ℝ) : Prop where
  npos : 0 < n
  kpos : 0 < K
  pos : ∀ j < K, 0 < p j
  total : ∑ j ∈ range K, p j = 1
  letters : ∀ x ∈ s, ∀ i < n, X i x < K
  masses : ∀ x ∈ s, ∀ j < K, (((range n).filter fun i => X i x=j).card:ℝ) = (n:ℝ)*p j
  injective : Set.InjOn (pre X n) ↑s

lemma TypeClass.restrict (h : TypeClass X s n K p) {u : Finset α} (hu : u ⊆ s) :
    TypeClass X u n K p :=
  ⟨h.npos,h.kpos,h.pos,h.total,fun x hx => h.letters x (hu hx),
    fun x hx => h.masses x (hu hx),h.injective.mono hu⟩

lemma TypeClass.tally (h : TypeClass X s n K p) (u : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ x ∈ s, u (X i x) =
    (s.card:ℝ)*n * ∑ j ∈ range K, p j * u j := by
  rw [sum_comm,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun x hx => ?_
  have ha : ∀ i ∈ range n, X i x ∈ range K :=
    fun i hi => mem_range.mpr (h.letters x hx i (mem_range.mp hi))
  rw [← sum_fiberwise_of_maps_to' (g:=fun i => X i x) ha u,mul_sum]
  exact sum_congr rfl fun j hj => by rw [sum_const,nsmul_eq_mul,h.masses x hx j (mem_range.mp hj),mul_assoc]

def bill (s : Finset α) (X : ℕ → α → ℕ) (n j : ℕ) :=
  ∑ i ∈ range n, ∑ x ∈ s, step s (bin X j) i x / log 2

lemma aggregate (h : TypeClass X s n K p) (ht : 0 < t) :
    (s.card:ℝ)*n*(log κ + log t + 1) + s.card*log s.card +
    (s.card:ℝ)*n*(∑ j ∈ range K, p j * log (p j)) ≤
    t*(grid K p (bill s X n) +
      (s.card:ℝ)*n*(∑ j ∈ range K, p j * p j)/(2*log 2)) := by
  have hr := sum_le_sum (s:=range n) (fun i hi =>
    row (X:=X) (i:=i) (fun x hx => h.letters x hx i (mem_range.mp hi)) h.pos ht)
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← sum_div] at hr
  rw [full_steps X h.injective,h.tally (fun j => log (p j)),h.tally p] at hr
  rw [bill_fun,grid_sum K p (range n) (fun i j => ∑ x ∈ s, step s (bin X j) i x / log 2)]
  simp_rw [show ∀ i, grid K p (fun j => ∑ x ∈ s, step s (bin X j) i x / log 2) = ∑ y ∈ s, grid K p (fun j => step s (bin X j) i y / log 2) from
    fun i => grid_sum K p s (fun y j => step s (bin X j) i y / log 2)]
  linarith only [hr]
where
  bill_fun : bill s X n = fun j => ∑ i ∈ range n, ∑ x ∈ s, step s (bin X j) i x / log 2 := rfl

end E84
