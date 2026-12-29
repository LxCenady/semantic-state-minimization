import OrderedWireProduct

/-! When each old symbol occupies one contiguous interval, its cells all
precede the cells for every later symbol of a legal old word. -/
namespace SSM.OrderedWorkload.Wire
open List Runs Conditional
variable {A B : Type}

theorem pair_cons {a b : A} {s : List A} (h : [a,b] <+ s) :
    a ∈ s ∧ b ∈ s := ⟨h.subset (by simp),h.subset (by simp)⟩

theorem no_reverse {a b : A} {s : List A} (nodup : s.Nodup) (h : [a,b] <+ s) :
    ¬[b,a] <+ s := by
  induction s with
  | nil => simp at h
  | cons c s ih =>
    obtain ⟨no,nd⟩ := nodup_cons.mp nodup
    intro g
    rcases sublist_cons_iff.mp h with h|⟨u,e,h⟩
    · rcases sublist_cons_iff.mp g with g|⟨u,e,g⟩
      · exact ih nd h g
      · exact no ((List.cons.inj e).1 ▸ (pair_cons h).2)
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      rcases sublist_cons_iff.mp g with g|⟨v,f,g⟩
      · exact no (pair_cons g).2
      · obtain ⟨rfl,rfl⟩ := List.cons.inj f
        exact no (singleton_sublist.mp g)

theorem append_ordered {u v s : List A} (hu : u <+ s) (hv : v <+ s)
    (diff : ∀ p ∈ u, ∀ q ∈ v, p ≠ q)
    (ord : ∀ p ∈ u, ∀ q ∈ v, ¬[q,p] <+ s) :
    u ++ v <+ s := by
  induction s generalizing u with
  | nil => simp_all
  | cons c s ih =>
    cases u with
    | nil => exact hv
    | cons p u =>
      rcases sublist_cons_iff.mp hv with g|⟨w,rfl,hv⟩
      · rcases sublist_cons_iff.mp hu with hu|⟨t,e,h⟩
        · exact (ih hu g diff (fun a ha b hb bad => ord a ha b hb (bad.cons c))).cons c
        · obtain ⟨rfl,rfl⟩ := List.cons.inj e
          exact (ih h g (fun a ha => diff a (mem_cons_of_mem _ ha)) (fun a ha b hb bad =>
            ord a (mem_cons_of_mem _ ha) b hb (bad.cons p))).cons₂ p
      · by_cases e : p = c
        · exact False.elim (diff p mem_cons_self c mem_cons_self e)
        · have h : p ∈ s := (mem_cons.mp (hu.subset mem_cons_self)).resolve_left e
          exact False.elim (ord p mem_cons_self c mem_cons_self
            ((singleton_sublist.mpr h).cons₂ c))

variable [DecidableEq A]

theorem pair_compress {a b : A} {s : List A} (ne : a ≠ b) (h : [a,b] <+ s) :
    [a,b] <+ compress s := by
  have hp : [a,b] ∈ pool s 2 := (mem_pool _ _ _).mpr ⟨h,rfl,by simp [ne]⟩
  rw [← pool_compress] at hp
  exact ((mem_pool _ _ _).mp hp).1

theorem mem_compressed {a : A} {s : List A} (h : a ∈ s) : a ∈ compress s := by
  have hp : [a] ∈ pool s 1 := (mem_pool _ _ _).mpr ⟨singleton_sublist.mpr h,rfl,by simp⟩
  rw [← pool_compress] at hp
  exact singleton_sublist.mp ((mem_pool _ _ _).mp hp).1

theorem old_compress (a : A) (n : ℕ) (ds : List (A × ℕ)) (hg : Good ((a,n)::ds)) :
    compress (old ((a,n)::ds)) = a :: compress (old ds) := by
  rw [old]
  induction n with
  | zero =>
    simp only [replicate_succ,replicate_zero,cons_append,nil_append,compress,if_neg hg.1]
  | succ n ih =>
    rw [replicate_succ,cons_append,compress,if_pos]
    · exact ih (show Good ((a,n)::ds) from hg)
    · rw [replicate_succ,cons_append,head?_cons]

def Connected (s : List (A × B)) := (compress (s.map Prod.fst)).Nodup
def Legal (s : List (A × B)) (x : List A) := compress x <+ compress (s.map Prod.fst)

theorem in_order {s : List (A × B)} {a : A} {x : List A} (conn : Connected s)
    (legal : a :: compress x <+ compress (s.map Prod.fst)) {c : A} (hc : c ∈ x) :
    a ≠ c ∧ ¬[c,a] <+ s.map Prod.fst := by
  have hp : [a,c] <+ compress (s.map Prod.fst) :=
    ((singleton_sublist.mpr (mem_compressed hc)).cons₂ a).trans legal
  have ne : a ≠ c := by simpa using List.Nodup.sublist hp conn
  exact ⟨ne,fun h => no_reverse conn hp (pair_compress (Ne.symm ne) h)⟩

theorem local_iff (s : List (A × B)) (a : A) (u : List B) :
    u.map (Prod.mk a) <+ s ↔ u <+ localCells s a := by
  let f := fun q : A × B => decide (q.1 = a)
  constructor
  · intro h
    have e : (u.map (Prod.mk a)).filter f = u.map (Prod.mk a) := by
      apply filter_eq_self.mpr
      intro p hp
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      simp [f]
    have g := h.filter f
    rw [e] at g
    simpa [localCells,List.map_map,Function.comp_def,f] using g.map Prod.snd
  · intro h
    have g := h.map (Prod.mk a)
    have e : (localCells s a).map (Prod.mk a) = s.filter f := by
      rw [localCells,List.map_map]
      change ((s.filter f).map _) = _
      conv_rhs => rw [← List.map_id (s.filter f)]
      apply List.map_inj_left.mpr
      rintro ⟨c,b⟩ hp
      have hc := (List.mem_filter.mp hp).2
      simp [f] at hc
      subst c
      rfl
    rw [e] at g
    exact g.trans (filter_sublist)

end SSM.OrderedWorkload.Wire
#print axioms SSM.OrderedWorkload.Wire.in_order
#print axioms SSM.OrderedWorkload.Wire.append_ordered
#print axioms SSM.OrderedWorkload.Wire.local_iff
