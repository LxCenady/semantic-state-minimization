import RowsOutputBoundary

/-! Convert equal-index grids into actual online lower bounds.
Doubling is charged to the serialized input length. -/
namespace SSM.Rows.Menu
noncomputable section
open scoped Classical
open SSM.Window SSM.Exposed
variable {I A Y S : Type} {L : ℕ} [Fintype I] [Fintype A]
    (d : I → Dictionary A L) {r : Reference d} {legal : (I → ℤ) → Y → Prop}
    {K N n m B C rank : ℕ} {encode : Stream A → S}

def Witnesses (r : Reference d) (legal : (I → ℤ) → Y → Prop) (C : ℕ) :=
  ∀ x y : (system d).Loop, projectZ d r x.val ≠ projectZ d r y.val →
      x.Test C (noCommon legal) y

def Correct (legal : (I → ℤ) → Y → Prop) (N K : ℕ)
    (encode : Stream A → S) (read : S → ℕ → Table A → Y) :=
  ∀ w, w.length ≤ N → legal (values d w) (read (encode w) w.length (pooled K (rows w)))

theorem distinguish_batches (tests : Witnesses d r legal C)
    (online : Online K encode) (read : S → ℕ → Table A → Y)
    (ok : Correct d legal N K encode read)
    (budget : 2*n + (1+n+n)*C ≤ N)
    (xs ys : Batch A) (bound : (serialize xs).length ≤ n)
    (len : (serialize xs).length = (serialize ys).length)
    (table : pooled K (rows (serialize xs)) = pooled K (rows (serialize ys)))
    (same : encode (serialize xs ++ serialize xs) = encode (serialize ys ++ serialize ys)) :
    score (selected d r) (rows (serialize xs)) = score (selected d r) (rows (serialize ys)) := by
  by_cases h : projectZ d r (batchLoop d xs).val = projectZ d r (batchLoop d ys).val
  · rw [System.Loop.val,System.Loop.val,total_eq,total_eq] at h
    funext i
    rw [selected_score,selected_score]
    exact congrArg Int.cast (congrFun h i)
  obtain ⟨z,l,disjoint⟩ := tests _ _ h
  change z.word.length ≤ (1+(serialize xs).length+(serialize ys).length)*C at l
  have lim := l.trans (Nat.mul_le_mul_right C (by omega : 1+(serialize xs).length+
    (serialize ys).length ≤ 1+n+n))
  let u := (serialize xs ++ serialize xs) ++ z.word
  let v := (serialize ys ++ serialize ys) ++ z.word
  have hu := ok u (by simp only [u,List.length_append]; omega)
  have hv := ok v (by simp only [v,List.length_append]; omega)
  have eq := same_double_reply online read len table same z.word
  change read (encode u) u.length (pooled K (rows u)) =
    read (encode v) v.length (pooled K (rows v)) at eq
  rw [eq,← total_eq] at hu
  rw [← total_eq] at hv
  exact (disjoint _ hu hv).elim

theorem output_grid [Fintype S] (tests : Witnesses d r legal C)
    (online : Online K encode) (read : S → ℕ → Table A → Y)
    (ok : Correct d legal N K encode read)
    (budget : 2*n + (1+n+n)*C ≤ N)
    (pairs : Pairs (selected d r) K B rank) (fit : rank*m*B ≤ n) :
    (m+1)^rank ≤ Fintype.card S := by
  have inj : Function.Injective
      (fun z : Fin rank → Fin (m+1) => encode (pairs.word z ++ pairs.word z)) := by
    intro z t e
    apply pairs.distinct (selected_zero d r)
    exact distinguish_batches d tests online read ok budget
      (pack pairs.x pairs.y z) (pack pairs.x pairs.y t) ((pairs.cost_bound z).trans fit)
      ((pairs.size z).trans (pairs.size t).symm)
      ((pairs.common_table z).trans (pairs.common_table t).symm) e
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

end
end SSM.Rows.Menu
#print axioms SSM.Rows.Menu.output_grid
