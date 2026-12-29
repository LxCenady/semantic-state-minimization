import TwoScaleUpper
import TwoScaleGrid

/-! Project the edge weights themselves. Keep the controller, initial
state, word and public data unchanged. The projection is additive and
its coordinates are enumerated using the finite index type. -/
namespace SSM.Exposed.System
noncomputable section
open scoped Classical
open SSM.TwoScale SSM.CycleDefect SSM.VectorDefect SSM.RationalKernel
variable {Q A J E I S : Type} [Fintype E] (d : System Q A J)
    (P : (J → ℤ) →+ (E → ℤ))

def takeScores (L : Finset J) : (J → ℤ) →+ (↥L → ℤ) where
  toFun := scores L
  map_zero' := rfl
  map_add' _ _ := rfl

def takeGaps (L : Finset J) (ref : J) : (J → ℤ) →+ (↥L → ℤ) where
  toFun := gaps L ref
  map_zero' := by ext; simp [gaps]
  map_add' _ _ := by ext; simp [gaps]; ring

def project : System Q A (Fin (Fintype.card E)) where
  step := d.step
  o := d.o
  connected := d.connected
  weight p a i := P (d.weight p a) ((Fintype.equivFin E).symm i)

theorem project_total (p : Q) (w : List A) (i : Fin (Fintype.card E)) :
    (d.project P).total p w i = P (d.total p w) ((Fintype.equivFin E).symm i) := by
  induction w generalizing p with
  | nil =>
    rw [show d.total p [] = 0 from rfl,map_zero]
    rfl
  | cons a w ih =>
    change P (d.weight p a) _ + (d.project P).total (d.step p a) w i = _
    rw [ih,show d.total p (a::w) = d.weight p a + d.total (d.step p a) w from rfl,
      map_add,Pi.add_apply]

theorem project_val (p : Q) (w : List A) (i : Fin (Fintype.card E)) :
    val (d.project P) p w i = (P (d.total p w) ((Fintype.equivFin E).symm i):ℚ) := by
  rw [← d.project_total]
  generalize d.project P = M
  induction w generalizing p with
  | nil => simp [val,path,total,score]
  | cons a w ih =>
    change (M.weight p a i:ℚ) + val M (M.step p a) w i =
      ((M.weight p a i + M.total (M.step p a) w i : ℤ):ℚ)
    rw [ih,Int.cast_add]

theorem project_outputs {c : Machine A S} {K N : ℕ}
    (ok : (d.project P).Outputs K N c id) : d.Outputs K N c P := by
  obtain ⟨f,h⟩ := ok
  refine ⟨fun s n t e => f s n t (Fintype.equivFin E e),?_⟩
  intro w hw
  funext e
  change c.reply K f w (Fintype.equivFin E e) = _
  rw [h w hw,id]
  exact (d.project_total P _ _ _).trans (by simp [project])

def unproject (x : (d.project P).Loop) : d.Loop := ⟨x.word,x.closed⟩

theorem project_grid {n K u v B : ℕ} (grid : Grid (d.project P) K n u v B) :
    ∃ (I : Type) (_ : Fintype I) (x : I → d.Loop), d.Packed K n x ∧
      Function.Injective (fun i => P (x i).val) ∧ scale u v n K ≤ B * Fintype.card I := by
  obtain ⟨I,fi,x,pack,inj,size⟩ := grid
  refine ⟨I,fi,fun i => d.unproject P (x i),pack,?_,size⟩
  intro i j eq
  apply inj
  funext k
  change P (d.total d.o (x i).word) = P (d.total d.o (x j).word) at eq
  change val (d.project P) d.o (x i).word k = val (d.project P) d.o (x j).word k
  rw [project_val,project_val,eq]

end
end SSM.Exposed.System
#print axioms SSM.Exposed.System.project_outputs
#print axioms SSM.Exposed.System.project_grid
