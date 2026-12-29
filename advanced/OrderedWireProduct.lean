import OrderedWireColex

/-! The accumulator uses the earlier run as the more significant digit.
Its rows are split by known lengths, never by the new letter changes. -/
namespace SSM.OrderedWorkload.Wire
open List Runs
variable {A B : Type} {b c : Book B} {P T : List B → Prop}

def product (a b : Book B) : Book B where
  rows := a.rows + b.rows
  states := a.states * b.states
  decode r := a.decode (r / b.states) ++ b.decode (r % b.states)
  encode y := a.encode (y.take a.rows) * b.states + b.encode (y.drop a.rows)

def Cat (P T : List B → Prop) (y : List B) :=
  ∃ v z, y = v ++ z ∧ P v ∧ T z

theorem product_rank {v z : List B} (len : v.length = b.rows) :
    (product b c).encode (v ++ z) = b.encode v * c.states + c.encode z := by
  simp only [product,← len,take_left,drop_left]

theorem product_exact (h : Exact b P) (g : Exact c T) :
    Exact (product b c) (Cat P T) := by
  constructor
  · rintro _ ⟨v,z,rfl,hv,hz⟩
    simp [product,h.size _ hv,g.size _ hz]
  · rintro _ ⟨v,z,rfl,hv,hz⟩
    obtain ⟨lo,e⟩ := h.enc _ hv
    obtain ⟨hi,f⟩ := g.enc _ hz
    obtain ⟨bound,div,mod⟩ := Conditional.digit _ _ _ _ lo hi
    rw [product_rank (h.size _ hv)]
    exact ⟨bound,by simp only [product,div,mod,e,f]⟩
  · intro i hi
    change i < b.states * c.states at hi
    have pos : 0 < c.states := Nat.pos_of_ne_zero fun e => by simp [e] at hi
    obtain ⟨v,e⟩ := h.dec _ ((Nat.div_lt_iff_lt_mul pos).mpr hi)
    obtain ⟨z,f⟩ := g.dec _ (Nat.mod_lt i pos)
    refine ⟨⟨_,_,rfl,v,z⟩,?_⟩
    change (product b c).encode (b.decode (i / c.states) ++ c.decode (i % c.states)) = _
    rw [product_rank (h.size _ v),e,f,Nat.div_add_mod']

theorem cat_assoc (P T U : List B → Prop) (y : List B) :
    Cat (Cat P T) U y ↔ Cat P (Cat T U) y := by
  constructor
  · rintro ⟨_,z,rfl,⟨u,v,rfl,h,g⟩,f⟩
    exact ⟨u,v++z,append_assoc _ _ _,h,v,z,rfl,g,f⟩
  · rintro ⟨u,_,rfl,h,⟨v,z,rfl,g,f⟩⟩
    exact ⟨u++v,z,(append_assoc _ _ _).symm,⟨u,v,rfl,h,g⟩,f⟩

theorem cat_nil (P : List B → Prop) (y : List B) :
    Cat P (· = []) y ↔ P y := by
  constructor
  · rintro ⟨v,z,rfl,h,rfl⟩
    simpa using h
  · exact fun h => ⟨y,[],(append_nil _).symm,h,rfl⟩

variable [DecidableEq A] [DecidableEq B]
def localCells (s : List (A × B)) (a : A) :=
  (s.filter fun q => q.1 = a).map Prod.snd

def Independent (s : List (A × B)) : List (A × ℕ) → List B → Prop
  | [] => (· = [])
  | (a,n)::ds => Cat (Feasible (localCells s a) (n+1)) (Independent s ds)

variable [Inhabited B]
def appendBook (s : List (A × B)) (b : Book B) (p : A × ℕ) :=
  product b (automatic (compress (localCells s p.1)) (p.2+1))

def anchors (s : List (A × B)) (x : List A) : Book B :=
  (Conditional.plan x).foldl (appendBook s) (runs [] 0)

variable [Fintype B]
theorem fold_exact (s : List (A × B)) (ds : List (A × ℕ)) (h : Exact b P) :
    Exact (ds.foldl (appendBook s) b) (Cat P (Independent s ds)) := by
  induction ds generalizing b P with
  | nil => exact h.congr fun y => (cat_nil P y).symm
  | cons p ds ih =>
    obtain ⟨a,n⟩ := p
    have t := (auto_exact (compress (localCells s a)) (n+1)).congr
      (feasible_compress (localCells s a) (n+1))
    exact (ih (product_exact h t)).congr (cat_assoc _ _ _)

theorem anchors_blocks (s : List (A × B)) (x : List A) :
    Exact (anchors s x) (Independent s (Conditional.plan x)) := by
  apply (fold_exact s (Conditional.plan x) (runs_exact [] 0)).congr
  intro y
  constructor
  · rintro ⟨v,z,rfl,h,g⟩
    rw [length_eq_zero_iff.mp h.1,nil_append]
    exact g
  · intro h
    exact ⟨[],y,rfl,⟨rfl,by simp [compress]⟩,h⟩

end SSM.OrderedWorkload.Wire
#print axioms SSM.OrderedWorkload.Wire.product_exact
#print axioms SSM.OrderedWorkload.Wire.anchors_blocks
