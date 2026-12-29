import RowsOutputTasks

/-! Public data stay equal under every common suffix after a separator.
The lower bound grants both clock and pooled table to every transition. -/
namespace SSM.Rows
noncomputable section
open SSM.Exposed SSM.Window
variable {A S Y : Type} {K : ℕ}

theorem scan_tail (xs : Batch A) (z : Stream A) :
    scan (serialize xs ++ z) = (xs ++ (scan z).1,(scan z).2) := by
  induction z using List.reverseRecOn with
  | nil => simp [scan,scan_serialize]
  | append_singleton z a ih =>
    rw [← List.append_assoc,scan_push,ih,scan_push]
    cases a <;> simp [emit]

theorem pooled_tail (K : ℕ) (xs : Batch A) (z : Stream A) :
    pooled K (rows (serialize xs ++ z)) = pooled K xs + pooled K (rows z) := by
  rw [rows,scan_tail]
  simp only [List.append_assoc,pooled_add,rows]

def Online (K : ℕ) (encode : Stream A → S) :=
  ∀ x y, x.length = y.length → pooled K (rows x) = pooled K (rows y) →
    encode x = encode y → ∀ a, encode (x++[a]) = encode (y++[a])

theorem online_update {encode : Stream A → S} (step : S → ℕ → Table A → Option A → S)
    (next : ∀ x a, encode (x++[a]) = step (encode x) x.length (pooled K (rows x)) a) :
    Online K encode := by
  intro x y hl ht he a
  rw [next,next,hl,ht,he]

theorem online_fold (s : S) (step : S → Option A → S) :
    Online K (fun w => w.foldl step s) := by
  apply online_update (fun z _ _ a => step z a)
  intro x a
  simp

theorem same_reply {encode : Stream A → S} (online : Online K encode)
    (read : S → ℕ → Table A → Y) {xs ys : Batch A}
    (len : (serialize xs).length = (serialize ys).length) (table : pooled K xs = pooled K ys)
    (same : encode (serialize xs) = encode (serialize ys)) (z : Stream A) :
    read (encode (serialize xs ++ z)) (serialize xs ++ z).length
        (pooled K (rows (serialize xs ++ z))) =
      read (encode (serialize ys ++ z)) (serialize ys ++ z).length
        (pooled K (rows (serialize ys ++ z))) := by
  have e : encode (serialize xs ++ z) = encode (serialize ys ++ z) := by
    induction z using List.reverseRecOn with
    | nil => simpa using same
    | append_singleton z a ih =>
      rw [← List.append_assoc,← List.append_assoc]
      exact online _ _ (by simp [len]) (by rw [pooled_tail,pooled_tail,table]) ih a
  rw [e,List.length_append,List.length_append,len,pooled_tail,pooled_tail,table]

theorem same_double_reply {encode : Stream A → S} (online : Online K encode)
    (read : S → ℕ → Table A → Y) {xs ys : Batch A}
    (len : (serialize xs).length = (serialize ys).length)
    (table : pooled K (rows (serialize xs)) = pooled K (rows (serialize ys)))
    (same : encode (serialize xs ++ serialize xs) = encode (serialize ys ++ serialize ys))
    (z : Stream A) :
    let u := (serialize xs ++ serialize xs) ++ z
    let v := (serialize ys ++ serialize ys) ++ z
    read (encode u) u.length (pooled K (rows u)) = read (encode v) v.length (pooled K (rows v)) := by
  have h (xs : Batch A) : serialize xs ++ serialize xs = serialize (xs++xs) := by
    simp [serialize]
  rw [pooled_serialize,pooled_serialize] at table
  rw [h,h] at same ⊢
  exact same_reply online read (by rw [← h,← h]; simp [len])
    (by rw [pooled_add,pooled_add,table]) same z

end
end SSM.Rows
#print axioms SSM.Rows.same_double_reply
