import Disclosure
noncomputable section
open Finset FDBlock
namespace FDStar
variable {V : Type} [Fintype V] [DecidableEq V] {s p : Equiv.Perm V} {t L A M : ℕ}

lemma rename {c : V → Bin t} {k : Ticket V t L A M} (hk : Valid s p c k)
    (τ : Equiv.Perm (Fin t)) :
    ∃ k' : Ticket V t L A M, Valid s p (Equiv.optionCongr τ ∘ c) k' := by
  rcases k with ⟨u,v,d,e,J,H,a,b,f⟩
  obtain ⟨hs,hp,hD,hj,hl,ha,hA,hb,hf⟩ := hk
  let E := Equiv.optionCongr τ
  let re (r : Row t) := fun i h => E (r (τ.symm i) h)
  have row (w : Equiv.Perm V) r h (hr : edgeRow c w r h) : edgeRow (E ∘ c) w (re r) h := by
    intro x i hi
    have h1 : c x = some (τ.symm i) := E.injective (by
      rw [show E (c x) = some i from hi]; simp [E])
    exact congrArg E (hr x _ h1)
  have he (x) : (E ∘ c) x = none ↔ c x = none := by simp [E]
  refine ⟨⟨re u,re v,d,e,J,H,E ∘ a,b,f⟩,row _ _ _ hs,row _ _ _ hp,hD,?_,hl,?_,hA,?_,hf⟩
  · intro x hx hx'
    exact hj x ((he _).mp hx) (mt (he _).mpr hx')
  · intro i
    change E (a i) = _
    rw [ha,recall,recall]
    split <;> rfl
  · intro x hx
    obtain ⟨h1,⟨h2,h3⟩,h4⟩ := hb x hx
    have hh : cell (E ∘ c) ((E ∘ c) (p x)) = cell c (c (p x)) := by ext; simp
    exact ⟨mt (he _).mp h1,⟨mt (he _).mp h2,by rw [hh];exact h3⟩,by rw [hh];exact h4⟩

def event (s : Equiv.Perm V) (t L A M : ℕ) : Finset (Equiv.Perm V) := by
  classical exact univ.filter fun p => possible s p t L A M

lemma count_tickets (s : Equiv.Perm V) (t L A : ℕ) (hm : 0 < M) :
    (event s t L A M).card * t.factorial ≤
      (t+1)^(4*t+L) * 16^(Fintype.card V) * M^A * (Fintype.card V)^(Fintype.card V - A) := by
  classical
  let U := event s t L A M
  have h (p : ↥U) := issue (s := s) (p := p.val) (t := t) (L := L) (A := A)
    (by have hv := p.property; unfold U event at hv; exact (mem_filter.mp hv).2) hm
  choose c hc hk using h
  have h' (p : ↥U) (τ : Equiv.Perm (Fin t)) := rename (hk p).choose_spec τ
  choose ticket ht using h'
  have hi : Function.Injective (fun x : ↥U × Equiv.Perm (Fin t) => ticket x.1 x.2) := by
    rintro ⟨p,τ⟩ ⟨p',τ'⟩ eq
    change ticket p τ = ticket p' τ' at eq
    have h1 := ht p τ
    rw [eq] at h1
    obtain ⟨h2,h3⟩ := decode h1 (ht p' τ')
    have he : p = p' := Subtype.ext h3
    subst p'
    apply congrArg (Prod.mk p)
    apply Equiv.ext
    intro i
    obtain ⟨x,hx⟩ := hc p i
    simpa [hx] using congrFun h2 x
  have hh := Fintype.card_le_of_injective _ hi
  simp only [Ticket,Row,Bit,Bin,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Fintype.card_finset,Fintype.card_coe,Fintype.card_perm] at hh
  apply le_trans hh
  apply le_of_eq
  rw [pow_add,show 4*t = 2*t + 2*t by omega,pow_add,pow_mul,
    show (16 : ℕ)^Fintype.card V = (2^Fintype.card V)^4 by rw [← pow_mul,mul_comm,pow_mul]; rfl]
  ring

#print axioms count_tickets
end FDStar
