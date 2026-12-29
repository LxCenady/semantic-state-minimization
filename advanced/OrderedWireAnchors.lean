import OrderedWireOrder

/-! For connected old cells, a legal sequence of old runs fixes the
order of the cells across runs. Local choices are then independent. -/
namespace SSM.OrderedWorkload.Wire
open List Runs Conditional
variable {A B : Type} [DecidableEq A] [DecidableEq B]
variable (s : List (A × B)) (a : A) (x : List A)

theorem joint_append (conn : Connected s)
    (legal : a :: compress x <+ compress (s.map Prod.fst))
    (v z : List B) (len : z.length = x.length) :
    (compress v).map (Prod.mk a) ++ compress (zip x z) <+ s ↔
      compress v <+ localCells s a ∧ compress (zip x z) <+ s := by
  rw [← local_iff]
  constructor
  · intro h
    exact ⟨(sublist_append_left _ _).trans h,(sublist_append_right _ _).trans h⟩
  · rintro ⟨h,g⟩
    have hx (p : A × B) (hp : p ∈ compress (zip x z)) : p.1 ∈ x := by
      have m := mem_map_of_mem (f:=Prod.fst) ((compress_sublist (zip x z)).subset hp)
      rwa [map_fst_zip len.ge] at m
    apply append_ordered h g
    · intro p hp q hq eq
      obtain ⟨b,_,rfl⟩ := mem_map.mp hp
      exact (in_order conn legal (hx q hq)).1 (congrArg Prod.fst eq)
    · intro p hp q hq bad
      obtain ⟨b,_,rfl⟩ := mem_map.mp hp
      exact (in_order conn legal (hx q hq)).2 (bad.map Prod.fst)

theorem split_anchor (conn : Connected s) (diff : x.head? ≠ some a)
    (legal : a :: compress x <+ compress (s.map Prod.fst))
    (v z : List B) :
    Compat s (replicate v.length a ++ x) (v ++ z) ↔
      compress v <+ localCells s a ∧ Compat s x z := by
  simp only [Compat,length_append,length_replicate,Nat.add_right_inj]
  rw [zip_append length_replicate,zip_const,compress_block a v x z diff]
  by_cases h : z.length = x.length
  · rw [joint_append s a x conn legal v z h]
    simp [h]
  · simp [h]

theorem blocks_iff (ds : List (A × ℕ)) (conn : Connected s)
    (good : Good ds) (legal : Legal s (old ds)) (y : List B) :
    Independent s ds y ↔ Compat s (old ds) y := by
  induction ds generalizing y with
  | nil => simp [Independent,Compat,old,compress]
  | cons p ds ih =>
    obtain ⟨a,n⟩ := p
    rw [Legal,old_compress _ _ _ good] at legal
    have tl : Legal s (old ds) := (sublist_cons_self _ _).trans legal
    have split := split_anchor s a (old ds) conn good.1 legal
    rw [Independent,old]
    constructor
    · rintro ⟨v,z,rfl,⟨len,h⟩,g⟩
      rw [← len]
      exact (split v z).mpr ⟨h,(ih good.2 tl z).mp g⟩
    · intro hy
      have e := hy.1
      rw [length_append,length_replicate] at e
      have len : (y.take (n+1)).length = n+1 := by rw [length_take]; omega
      have h := split (y.take (n+1)) (y.drop (n+1))
      rw [len,take_append_drop] at h
      obtain ⟨g,f⟩ := h.mp hy
      exact ⟨_,_,(take_append_drop _ _).symm,⟨len,g⟩,(ih good.2 tl _).mpr f⟩

variable [Inhabited B] [Fintype B]

theorem anchors_exact (conn : Connected s) (legal : Legal s x) :
    Exact (anchors s x) (Compat s x) := by
  apply (anchors_blocks s x).congr
  intro y
  have e := (plan_ok x).1
  have h := blocks_iff s (plan x) conn (plan_ok x).2 (by rwa [e]) y
  rwa [e] at h

def anchors_to_weighted (conn : Connected s) (legal : Legal s x) :
    Fin (anchors s x).states ≃ Fin (weighted s x).states :=
  permutation (anchors_exact s x conn legal) (weighted_exact s x)

theorem anchors_size (conn : Connected s) (legal : Legal s x) :
    (anchors s x).states = Conditional.count s x :=
  equal_states (anchors_exact s x conn legal) (weighted_exact s x)

theorem convert_anchors (conn : Connected s) (legal : Legal s x)
    {i : ℕ} (hi : i < (anchors s x).states) :
    recode (anchors s x) (weighted s x) i < (weighted s x).states ∧
    (weighted s x).decode (recode (anchors s x) (weighted s x) i) = (anchors s x).decode i ∧
    recode (weighted s x) (anchors s x) (recode (anchors s x) (weighted s x) i) = i :=
  recode_ok (anchors_exact s x conn legal) (weighted_exact s x) hi

end SSM.OrderedWorkload.Wire
#print axioms SSM.OrderedWorkload.Wire.blocks_iff
#print axioms SSM.OrderedWorkload.Wire.anchors_exact
#print axioms SSM.OrderedWorkload.Wire.anchors_to_weighted
#print axioms SSM.OrderedWorkload.Wire.convert_anchors
