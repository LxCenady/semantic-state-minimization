import E84Strip

/-! A Boolean vector is a subset of row identifiers. A permutation supported
by F has *every* prefix in F. Assign its occurrences strictly increasing
times from K slots. This discretizes the order-statistic construction of
Andoni, Dallant, Kozma and Yu, §3.1, without using a continuous channel. -/
open Finset Real
noncomputable section
namespace E84.Sparse

variable {n K : ℕ}

abbrev Family (n : ℕ) := Finset (Fin n → Bool)

def chains (F : Family n) : Finset (Ranking n) :=
  univ.filter (fun σ => ∀ t : Fin (n+1), answer t.val σ ∈ F)

lemma chain_iff {F : Family n} {σ : Ranking n} :
    σ ∈ chains F ↔ ∀ t : Fin (n+1), answer t.val σ ∈ F := by simp [chains]

abbrev Slots (n K : ℕ) := {s : Finset (Fin K) // s.card=n}

def clock (s : Slots n K) := s.val.orderEmbOfFin s.property

def time (i : ℕ) (u : Ranking n × Slots n K) :=
  if h : i<n then (clock u.2 (u.1 ⟨i,h⟩)).val else 0

lemma injective_time :
    Function.Injective (pre (@time n K) n) := by
  rintro ⟨σ,s⟩ ⟨τ,t⟩ he
  have hs : ∀ i : Fin n, clock s (σ i) = clock t (τ i) := by
    intro i
    apply Fin.ext
    simpa [pre,time,i.isLt] using congrFun he i
  have hu : s=t := by
    apply Subtype.ext
    have eq : Set.range (clock s) = Set.range (clock t) := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨i,rfl⟩ := σ.surjective x
        exact ⟨τ i,(hs i).symm⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨i,rfl⟩ := τ.surjective x
        exact ⟨σ i,hs i⟩
    simp only [clock,range_orderEmbOfFin] at eq
    exact coe_injective eq
  subst t
  exact Prod.ext (Equiv.ext fun i => (clock s).injective (hs i)) rfl

lemma clock_cut (s : Slots n K) (j : ℕ) :
    ∃ t : Fin (n+1), ∀ a : Fin n, (clock s a).val < j ↔ a.val < t.val := by
  let u := univ.filter (fun a : Fin n => (clock s a).val<j)
  let t := u.sup (fun a => a.val+1)
  have ht : t ≤ n := Finset.sup_le (fun x _ => x.isLt)
  refine ⟨⟨t,ht.trans_lt (Nat.lt_succ_self _)⟩,fun a => ⟨fun ha => ?_,fun ha => ?_⟩⟩
  · exact Finset.le_sup (f:=fun a : Fin n => a.val+1) (show a ∈ u by simp [u,ha])
  · change a.val<t at ha
    by_contra h
    apply (not_le.mpr ha)
    apply Finset.sup_le
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact (clock s).strictMono.lt_iff_lt.mp
      (show clock s i < clock s a from Fin.lt_def.mpr (hi'.trans_le (not_lt.mp h)))

theorem extend_grid {F : Family n} (hf : (chains F).Nonempty)
    (hn : 0<n) (hk : n≤K) :
    κ * exp (log ((chains F).card*(K.choose n:ℝ)) / n) / K ≤
      log F.card/log 2/n + 1/(K:ℝ)/(2*log 2) := by
  let z := chains F ×ˢ (univ : Finset (Slots n K))
  have ez : z.card = (chains F).card * K.choose n := by
    simp [z,Slots,Fintype.card_finset_len]
  have hz : z.Nonempty := card_pos.mp (by rw [ez];exact Nat.mul_pos hf.card_pos (Nat.choose_pos hk))
  rw [← Nat.cast_mul,← ez]
  refine uniform_bound hz hn (hn.trans_le hk) (X:=@time n K)
    (fun x _ i hi => by simpa only [time,dif_pos hi] using (clock x.2 (x.1 ⟨i,hi⟩)).isLt)
    injective_time.injOn ?_
  intro j _
  apply card_le_card
  intro y hy
  obtain ⟨⟨σ,s⟩,hσ,rfl⟩ := mem_image.mp hy
  obtain ⟨t,ht⟩ := clock_cut s j
  have he : pre (bin (@time n K) j) n (σ,s) = answer t.val σ := by
    funext i
    simp [pre,bin,cut,time,i.isLt,answer,ht]
  rw [he]
  exact chain_iff.mp (mem_product.mp hσ).1 t

end E84.Sparse
