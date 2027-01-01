import E84Endpoints

/-! A stable output of a threshold. Grade 0 is the best. The lowest
selected grade is emitted first, then better grades, with occurrence
order inside equal grades. Both parties know the grade multiplicities. -/
open Finset
namespace E84.Order
variable {n K L t b : ℕ} {f x y : Fin n → Fin K}

def group (j : ℕ) (x : Fin n → Fin K) :=
  univ.filter (fun i => (x i).val=j)

def ordered (x : Fin n → Fin K) : ℕ → List (Fin n)
  | 0 => []
  | j+1 => (group j x).sort (· ≤ ·) ++ ordered x j

lemma count (hx : x ∈ orbit f) (hy : y ∈ orbit f) (j : ℕ) (hj : j<K) :
    (group j x).card = (group j y).card := by
  have h := (mult_orbit hx ⟨j,hj⟩).trans (mult_orbit hy ⟨j,hj⟩).symm
  simpa only [mult,group,← Fin.val_inj,Fin.val_mk] using h

theorem ordered_iff (hx : x ∈ orbit f) (hy : y ∈ orbit f) (ht : t≤K) :
    ordered x t = ordered y t ↔ ∀ j<t, group j x = group j y := by
  induction t with
  | zero => simp [ordered]
  | succ j ih =>
    rw [ordered,ordered]
    constructor
    · intro e
      have h : ((group j x).sort (· ≤ ·)).length=((group j y).sort (· ≤ ·)).length :=
        by rw [length_sort,length_sort]; exact count hx hy j ht
      have left := List.append_inj_left e h
      have right := List.append_inj_right e h
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (ih (by omega)).mp right k hlt
      ext a
      rw [← mem_sort (· ≤ ·),← mem_sort (· ≤ ·) (s:=group k y),left]
    · intro h
      rw [h j (by omega),(ih (by omega)).mpr (fun i hi => h i (by omega))]

def members (x : Fin n → Fin K) (t : ℕ) := univ.filter (fun i => (x i).val<t)

lemma groups_iff : (∀ j<t, group j x = group j y) ↔
    (∀ q≤t,members x q = members y q) := by
  constructor
  · intro h q hq
    ext i
    simp only [members,mem_filter,mem_univ,true_and]
    constructor
    · intro e
      have he := h (x i).val (by omega)
      have hm : i ∈ group (x i).val y := he ▸ (by simp [group])
      exact lt_of_eq_of_lt (mem_filter.mp hm).2 e
    · intro e
      have he := h (y i).val (by omega)
      have hm : i ∈ group (y i).val x := he.symm ▸ (by simp [group])
      exact lt_of_eq_of_lt (mem_filter.mp hm).2 e
  · intro h j hj
    have he (a : Fin n → Fin K) : group j a = members a (j+1) \ members a j := by
      ext i
      simp only [group,members,mem_sdiff,mem_filter,mem_univ,true_and]
      omega
    rw [he,he,h _ (by omega),h j hj.le]

theorem order_is_all_cuts (hx : x ∈ orbit f) (hy : y ∈ orbit f) (ht : t≤K) :
    ordered x t = ordered y t ↔ ∀ q≤t,members x q = members y q :=
  (ordered_iff hx hy ht).trans groups_iff

/-- The fine classes keep all selected grades. Beyond the cut, only the
previously installed distinctions are retained: g is injective there. -/
theorem ordered_price (g : Fin K → Fin L) (z : Fin n → Fin L)
    (hz : z ∈ orbit (g ∘ f)) (ht : t≤K)
    (tail : ∀ i j : Fin K, t ≤ i.val → t ≤ j.val → g i=g j → i=j) :
    EncodableAt (((orbit f).filter (fun x => g ∘ x=z)).image (fun x => ordered x t)) b ↔
      bits (den (g ∘ f)/den f) ≤ b := by
  have hinj : Set.InjOn (fun x : Fin n → Fin K => ordered x t) ↑((orbit f).filter (fun x => g ∘ x=z)) := by
    intro x hx y hy he
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    have hg := (ordered_iff h1 h3 ht).mp he
    funext i
    by_cases ha : (x i).val<t
    · have hm : i ∈ group (x i).val y := by rw [← hg _ ha];simp [group]
      exact Fin.ext (mem_filter.mp hm).2.symm
    by_cases hb : (y i).val<t
    · have hm : i ∈ group (y i).val x := by rw [hg _ hb];simp [group]
      exact Fin.ext (mem_filter.mp hm).2
    exact tail _ _ (not_lt.mp ha) (not_lt.mp hb) (congrFun (h2.trans h4.symm) i)
  rw [encodable_iff,card_image_of_injOn hinj,← refinement_bits f g z hz,encodable_iff]

/-- The two-source rule must preserve the ordered occurrence identifiers;
membership and score histograms alone do not imply injectivity of a merge. -/
theorem combined {α β γ : Type} [DecidableEq γ] (A : Finset α) (B : Finset β)
    (merge : α × β → γ) (restore : γ → α × β)
    (h : ∀ a ∈ A,∀ b ∈ B,restore (merge (a,b))=(a,b)) :
    EncodableAt ((A ×ˢ B).image merge) b ↔ bits (A.card*B.card) ≤ b := by
  have hi : Set.InjOn merge ↑(A ×ˢ B) := by
    rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 he
    obtain ⟨ha,hb⟩ := mem_product.mp h1
    obtain ⟨hc,hd⟩ := mem_product.mp h2
    exact (h _ ha _ hb).symm.trans ((congrArg restore he).trans (h _ hc _ hd))
  rw [encodable_iff,card_image_of_injOn hi,card_product]

end E84.Order
