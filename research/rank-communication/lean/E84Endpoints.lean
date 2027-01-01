import E84Defect
open Real Finset
noncomputable section
namespace E84

variable {n K S B : ℕ}

/-- The store can see even the detailed ranking within every tied or
coarsened cell. Only these K+1 requests can subsequently be requested. -/
def requests (f : Fin n → Fin K) (t : Fin (K+1)) (σ : Ranking n) (i : Fin n) :=
  decide ((f (σ i)).val<t.val)

lemma endpoint_capacity (f : Fin n → Fin K) (h : Codes univ (requests f) S B) :
    Can (atLetter n K) (orbit f) n K S B := by
  classical
  obtain ⟨z,hz⟩ := (codes_iff _ _).mp h
  have ex (x) : ∃ σ : Ranking n, x ∈ orbit f → f ∘ σ=x := by
    by_cases hx : x ∈ orbit f
    · obtain ⟨σ,_,e⟩ := mem_image.mp hx
      exact ⟨σ,fun _ => e⟩
    exact ⟨Equiv.refl _,fun h => (hx h).elim⟩
  choose rep hr using ex
  refine ⟨z ∘ rep,fun a j hj => ?_⟩
  refine le_trans (card_le_card ?_) (hz a ⟨j,Nat.lt_succ_of_le hj⟩)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  refine mem_image.mpr ⟨rep x,mem_filter.mpr ⟨mem_univ _,hc⟩,?_⟩
  rw [pre_letter]
  funext i
  change decide (((f ∘ rep x) i).val<j) = _
  rw [hr x hx]

/-- From arbitrary detailed rankings and arbitrary initial encoders to
the count-of-types form of the finite certificate. -/
theorem certified_finite (f : Fin n → Fin K) (hn : 0<n) (hf : ∀ j,0<mult f j)
    (hc : Codes univ (requests f) S B) :
    let p := freq f
    κ * exp (-((S:ℝ)*log 2 + log ((K+n-1).choose n))/n)
      - (∑ j ∈ range K,p j * p j)/(2*log 2) ≤
      (1 - (p 0 + p (K-1))/2)*B/n := by
  have he := finite_converse (profile hn hf) (orbit_ne f) (endpoint_capacity f hc)
  refine le_trans (sub_le_sub ?_ le_rfl) he
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) kappa_pos.le
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [(le_div_iff₀ ltwo).mp (defect_le hn hf)]

def internal (K : ℕ) (j : Fin (K-1)) : Fin (K+1) := ⟨j.val+1, by omega⟩
def signatures {K n : ℕ} (x : Fin n → Fin K) (j : Fin (K-1)) (i : Fin n) :=
  decide ((x i).val<j.val+1)

lemma signatures_inj : Function.Injective (signatures (K:=K) (n:=n)) := by
  intro x y he
  funext i
  have h : ∀ j<K-1, (x i).val<j+1 ↔ (y i).val<j+1 := by
    intro j hj
    have e := congrFun (congrFun he ⟨j,hj⟩) i
    simpa only [signatures,decide_eq_decide] using e
  have hx := (x i).isLt
  have hy := (y i).isLt
  refine Fin.ext (le_antisymm ?_ ?_)
  · by_contra! ha
    have h1 := (h (y i).val (by omega)).mpr (Nat.lt_succ_self _)
    omega
  · by_contra! ha
    have h1 := (h (x i).val (by omega)).mp (Nat.lt_succ_self _)
    omega

theorem all_lists (f : Fin n → Fin K) :
    (univ.image (fun σ j => requests f (internal K j) σ)).card = (orbit f).card := by
  have h := card_image_of_injective (orbit f) signatures_inj
  rw [orbit,image_image] at h
  exact h

theorem joint_endpoints (f : Fin n → Fin K) (h : Codes univ (requests f) S B) :
    bits (n.factorial/den f) ≤ S+(K-1)*B := by
  have hc := joint _ _ (internal K) h
  have hp : 0<den f := prod_pos fun _ _ => Nat.factorial_pos _
  rw [all_lists] at hc
  rw [← shape_card f,Nat.mul_div_cancel _ hp]
  exact hc

/-- With the coarser label of each occurrence already installed, how many
different detailed assignments remain? No inference from a single example. -/
theorem refine_fiber {L : ℕ} (f : Fin n → Fin K) (g : Fin K → Fin L)
    (z : Fin n → Fin L) (hz : z ∈ orbit (g ∘ f)) :
    ((orbit f).filter (fun x => g ∘ x=z)).card * den f = den (g ∘ f) := by
  let s := univ.filter fun σ : Ranking n => (g ∘ f) ∘ σ=z
  have he : s.image (fun σ : Ranking n => f ∘ σ) = (orbit f).filter (fun x => g ∘ x=z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ σ),(mem_filter.mp hσ).2⟩
    intro hx
    obtain ⟨hv,hx⟩ := mem_filter.mp hx
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have ha := card_eq_sum_card_image (fun σ : Ranking n => f ∘ σ) s
  rw [he,show s.card=den (g ∘ f) from fiber_exact _ hz] at ha
  rw [ha]
  have ht : ∀ x ∈ (orbit f).filter (fun v => g ∘ v=z),
      (s.filter (fun σ : Ranking n => f ∘ σ=x)).card=den f := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    refine Eq.trans ?_ (fiber_exact f a)
    congr 1
    ext σ
    simp only [s,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (fun h => by rw [Function.comp_assoc,h,b])
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul]
  rfl

theorem refinement_bits {L : ℕ} (f : Fin n → Fin K) (g : Fin K → Fin L)
    (z : Fin n → Fin L) (hz : z ∈ orbit (g ∘ f)) :
    EncodableAt ((orbit f).filter (fun x => g ∘ x=z)) B ↔
      bits (den (g ∘ f)/den f) ≤ B := by
  have hp : 0<den f := prod_pos fun _ _ => Nat.factorial_pos _
  rw [encodable_iff,← refine_fiber f g z hz,Nat.mul_div_cancel _ hp]
end E84
