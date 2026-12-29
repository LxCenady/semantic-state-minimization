import ExposedControl

/-! The profile-to-action reduction for Proposition 5. Lower-bound
budgets are uniform over arbitrary packed families and private state spaces.
The upper reduction costs one fixed finite control factor. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open Separation
variable {Q A J S I Y B : Type} {K N : ℕ} (d : System Q A J)

def Outputs (K N : ℕ) (c : Machine A S) (profile : (J → ℤ) → B) :=
  ∃ read : S → ℕ → (List A → ℕ) → B, ∀ w, w.length ≤ N →
    c.reply K read w = profile (d.total d.o w)

variable [Fintype Q] [Fintype A] [Fintype J] [Nonempty J]
  {L : Finset J} (reps : d.Reps L)

theorem decoder [Nonempty Y] {c : Machine A S} {profile : (J → ℤ) → B}
    (has : d.Outputs K N c profile) (legal : (J → ℤ) → Y → Prop)
    (available : ∀ w, ∃ y, legal (d.total d.o w) y)
    (compatible : ∀ x y, d.aux reps x = d.aux reps y →
      profile (d.total d.o x) = profile (d.total d.o y) →
      ∀ b, legal (d.total d.o x) b → legal (d.total d.o y) b) :
    d.Solves K N (d.augment reps c) legal := by
  obtain ⟨read,h⟩ := has
  have select (s : d.Control reps) (b : B) :
      ∃ a : Y, ∀ w, d.aux reps w = s → profile (d.total d.o w) = b →
        legal (d.total d.o w) a := by
    by_cases seen : ∃ x, d.aux reps x = s ∧ profile (d.total d.o x) = b
    · obtain ⟨x,e,u⟩ := seen
      obtain ⟨a,ok⟩ := available x
      exact ⟨a,fun w l r => compatible x w (e.trans l.symm) (u.trans r.symm) a ok⟩
    · exact ⟨Classical.arbitrary _,fun x e u => (seen ⟨x,e,u⟩).elim⟩
  choose decode good using select
  refine ⟨fun z t f => decode z.2 (read z.1 t f),?_⟩
  intro w hw
  rw [Machine.reply,d.augment_correct]
  exact good _ _ w rfl (h _ hw).symm

theorem value_upper {c : Machine A S} (ok : d.Outputs K N c (scores L)) :
    d.Solves K N (d.augment reps c) Value := by
  refine d.decoder reps ok Value ?_ ?_
  · intro w
    obtain ⟨i,win⟩ := d.maximum w
    exact ⟨_,i,win,rfl⟩
  · rintro x y e h b ⟨i,win,rfl⟩
    have p := d.scores_eq h
    have t := d.recover_winner reps e p i win
    rw [add_zero] at t
    exact ⟨i,d.transfer_winner reps e p i win,t.symm⟩

theorem decision_upper {c : Machine A S} {ref : J}
    (ok : d.Outputs K N c (gaps L ref)) :
    d.Solves K N (d.augment reps c) Wins ∧ d.Solves K N (d.augment reps c) Winners := by
  refine ⟨d.decoder reps ok Wins d.maximum ?_,d.decoder reps ok Winners ?_ ?_⟩
  · exact fun _ _ e h => d.transfer_winner reps e (d.gaps_eq h)
  · exact fun w => ⟨{i | Wins (d.total d.o w) i},fun _ => Iff.rfl⟩
  · intro x y e h B w i
    exact (w i).trans ⟨d.transfer_winner reps e (d.gaps_eq h) i,
      d.transfer_winner reps e.symm (d.gaps_eq h.symm) i⟩

theorem control_factor [Fintype S] :
    Fintype.card (S × d.Control reps) = Fintype.card S * Fintype.card (d.Control reps) :=
  Fintype.card_prod _ _

omit [Nonempty J] in
/-- This constant precedes the family, the window and horizon, and the
machine. Distinct profiles on matching rooted loops suffice. -/
theorem value_transfer (reps' : d.Reps L) :
    ∃ C : ℕ, ∀ (I S : Type) [Fintype I] [Fintype S] (n K N : ℕ) (x : I → d.Loop),
      d.Packed K n x → Function.Injective (fun i => scores L (x i).val) →
      2*n+(1+n+n)*C ≤ N → ∀ c : Machine A S, d.Solves K N c Value →
      Fintype.card I ≤ Fintype.card S := by
  obtain ⟨C,h⟩ := d.separate_values
  refine ⟨C,?_⟩
  intro I S _ _ n K N x packed inj time c ok
  refine packed_lower packed Different ?_ time ok ?_
  · intro i j ne
    obtain ⟨a,e⟩ := Function.ne_iff.mp (inj.ne ne)
    exact h _ _ a.val (d.exposed_rep (reps'.1 _ a.property)) e
  · rintro f g y apart ⟨i,hi,e⟩ ⟨j,hj,e'⟩
    exact apart i j hi hj (e.trans e'.symm)

theorem decision_transfer (reps' : d.Reps L) (ref : J) (hr : ref ∈ L) :
    ∃ C : ℕ, ∀ (I S : Type) [Fintype I] [Fintype S] (n K N : ℕ) (x : I → d.Loop),
      d.Packed K n x → Function.Injective (fun i => gaps L ref (x i).val) →
      2*n+(1+n+n)*C ≤ N → ∀ c : Machine A S,
      (d.Solves K N c Wins ∨ d.Solves K N c Winners) → Fintype.card I ≤ Fintype.card S := by
  obtain ⟨C,h⟩ := d.separate_decisions
  refine ⟨C,?_⟩
  intro I S _ _ n K N x packed inj time c ok
  have split (i j) (ne : i ≠ j) : (x i).Test C DisjointWinners (x j) := by
    obtain ⟨a,e⟩ := Function.ne_iff.mp (inj.ne ne)
    exact h _ _ a.val ref (d.exposed_rep (reps'.1 _ a.property)) (d.exposed_rep (reps'.1 _ hr)) e
  rcases ok with one|all
  · exact packed_lower packed _ split time one fun _ _ i apart => apart i
  · refine packed_lower packed _ split time all ?_
    intro f g B apart wf wg
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have win : Wins f i := fun j => hi j (Finset.mem_univ _)
    exact apart i win ((wg i).mp ((wf i).mpr win))

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.value_upper
#print axioms SSM.Exposed.System.decision_upper
#print axioms SSM.Exposed.System.value_transfer
#print axioms SSM.Exposed.System.decision_transfer
