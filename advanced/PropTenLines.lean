import PropTenGrouping
import PropTenFinite

/-! The four line inequalities of Proposition 10 for every stationary
machine. Horizontal coverage after a common overwrite is proved directly
on actual histories. No spurious point of a rectangle needs to be reachable. -/
namespace SSM.Slice
noncomputable section
open scoped Classical
open Finset SSM.Async

theorem min_line {a b : ℝ} (lt : a < b) (count : ℝ → ℕ) :
    ∃ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, count x ≤ count y := by
  obtain ⟨c,hc⟩ := exists_between lt
  have ex : ∃ n, ∃ x ∈ Set.Ioo a b, count x = n := ⟨_,c,hc,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec ex
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [e]
  exact le_of_not_gt (fun h => Nat.find_min ex h ⟨y,hy,rfl⟩)

namespace Rate
variable (r : Rate) {δ u : ℝ} {k : ℕ} {S : Type}

def Lines (δ u : ℝ) (k N Q T : ℕ) :=
  1 ≤ Q*δ ∧ r.a ≤ T*δ ∧
  r.a*Q+(1-r.a)*T ≤ N*δ ∧ 1 ≤ δ*(u*Q+k*(1-u)*T)

theorem machine_lines (pos : 0 < δ) (hu : 0 < u) (lt : u < 1) (eq : 1/r.a = k+u)
    (c : Machine S) (ok : r.Accurate δ c) (fin : (c.reached inputs).Finite) :
    ∃ Q T, r.Lines δ u k (Nat.card (c.reached inputs)) Q T := by
  letI := fin.fintype
  let R := c.reached inputs
  let F : Finset R := univ
  let X (s : R) := Segment.around (c.read s.val 0) δ pos.le
  let Y (s : R) := Segment.around (c.read s.val 1) δ pos.le
  let Z (s : R) := Segment.around (c.read s.val 0/r.a) (δ/r.a) (div_pos pos r.pos).le
  obtain ⟨l,hl,low⟩ := min_line r.pos (fun y => (hits F Y y).card)
  obtain ⟨h,hh,high⟩ := min_line r.small (fun y => (hits F Y y).card)
  let Q := hits F Y l
  let T := hits F Y h
  have legal : h ∈ inputs 1 := ⟨r.pos.le.trans hh.1.le,hh.2.le⟩
  let f (s : R) : R := c.next inputs s 1 h legal
  have maps : ∀ s ∈ Q, f s ∈ T := by
    intro s _
    refine mem_filter.mpr ⟨mem_univ _,Segment.has_around.mpr ?_⟩
    obtain ⟨w,hw,e⟩ := s.property
    have est := ok ((1,h)::w) (legal_cons.mpr ⟨legal,hw⟩) 1
    rw [Code.run,e,value,if_pos rfl] at est
    exact est
  have wx (s : R) : (X s).width = δ := Segment.width_around
  have wy (s : R) : (Y s).width = δ := Segment.width_around
  have wz (s : R) : (Z s).width = (k+u)*δ := by
    rw [← eq,one_div,inv_mul_eq_div]
    exact Segment.width_around
  have actual (w : Word) (hw : Safe w) (y : ℝ) (ey : r.value w 1 = y) :
      (⟨c.run w,w,hw,rfl⟩ : R) ∈ hits F Y y := by
    refine mem_filter.mpr ⟨mem_univ _,Segment.has_around.mpr ?_⟩
    rw [← ey]
    exact ok w hw 1
  have both : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∃ s ∈ Q, (X s).has x ∧ (Z (f s)).has x := by
    intro x hx
    obtain ⟨w,hw,_,ex,ey⟩ := r.realize (x:=x) (y:=l)
      ⟨⟨hx.1.le,hx.2.le⟩,⟨hl.1.le,hl.2.le.trans r.small.le⟩,Or.inr hl.2.le⟩
    refine ⟨_,actual w hw l ey,Segment.has_around.mpr ?_,Segment.has_around.mpr ?_⟩
    · rw [← ex]
      exact ok w hw 0
    · have est := ok ((1,h)::w) (legal_cons.mpr ⟨legal,hw⟩) 0
      rw [Code.run,value,if_neg (by decide : (0:Fin 2) ≠ 1),ex] at est
      change |c.read (c.step 1 h (c.run w)) 0/r.a-x| ≤ δ/r.a/2
      have hdiv := div_le_div_of_nonneg_right est r.pos.le
      rwa [show c.read (c.step 1 h (c.run w)) 0/r.a-x =
           (c.read (c.step 1 h (c.run w)) 0-r.a*x)/r.a by field_simp [r.pos.ne'],
           abs_div,abs_of_pos r.pos,show δ/r.a/2=δ/2/r.a by ring]
  have upper : ∀ x ∈ Set.Ioo 0 r.a, ∃ s ∈ T, (X s).has x := by
    intro x hx
    obtain ⟨w,hw,_,ex,ey⟩ := r.realize (x:=x) (y:=h)
      ⟨⟨hx.1.le,hx.2.le.trans r.small.le⟩,legal,Or.inl hx.2.le⟩
    refine ⟨_,actual w hw h ey,Segment.has_around.mpr ?_⟩
    rw [← ex]
    exact ok w hw 0
  refine ⟨Q.card,T.card,?_,?_,?_,grouped_cover Q T f maps X Z δ u pos k hu lt wx wz both⟩
  · have hq := cover_length Q X one_pos (by
      intro x hx
      obtain ⟨s,hs,h,_⟩ := both x hx
      exact ⟨s,hs,h⟩)
    simpa only [wx,sum_const,nsmul_eq_mul] using hq
  · simpa only [wx,sum_const,nsmul_eq_mul] using cover_length T X r.pos upper
  · have l1 := integrate F Y 0 r.a Q.card r.pos low
    have l2 := integrate F Y r.a 1 T.card r.small high
    have sum := mass_le F Y 0 1
    simp only [wy,sum_const,nsmul_eq_mul] at sum
    have card : F.card = Nat.card (c.reached inputs) := by
      rw [Nat.card_eq_fintype_card]
      exact card_univ
    rw [card] at sum
    linarith

theorem optimal_lines (pos : 0 < δ) (hu : 0 < u) (lt : u < 1) (eq : 1/r.a = k+u) :
    ∃ Q T, r.Lines δ u k (r.online δ) Q T := by
  obtain ⟨_,c,ok,fin,e⟩ := r.attained pos
  rw [← e]
  exact r.machine_lines pos hu lt eq c ok fin

end Rate
end
end SSM.Slice
#print axioms SSM.Slice.Rate.optimal_lines
