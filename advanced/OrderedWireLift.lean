import OrderedWireAnchors

/-! Transport a verified finite-alphabet book to concrete labels via
an injective renaming. No hypotheses on the order of the labels. -/
namespace SSM.OrderedWorkload.Wire
open List Runs Conditional
variable {A B C : Type}

def liftBook (f : B → C) (g : C → B) (b : Book B) : Book C where
  rows := b.rows
  states := b.states
  decode i := (b.decode i).map f
  encode y := b.encode (y.map g)

def Image (f : B → C) (P : List B → Prop) (y : List C) :=
  ∃ u, P u ∧ u.map f = y

theorem lift_exact {b : Book B} {P : List B → Prop} {f : B → C} {g : C → B}
    (inv : Function.LeftInverse g f) (h : Exact b P) :
    Exact (liftBook f g b) (Image f P) := by
  have e : g ∘ f = id := funext inv
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    rw [length_map]
    exact h.size u hu
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨lo,eq⟩ := h.enc _ hu
    simp only [liftBook,map_map,e,map_id,lo,eq,and_self]
  · intro i hi
    obtain ⟨v,eq⟩ := h.dec i hi
    exact ⟨⟨_,v,rfl⟩,by simp only [liftBook,map_map,e,map_id,eq]⟩

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem realizable (s : List B) (n : ℕ) (y : List B) :
    Feasible s n y ↔ ∃ i : Fin n → Fin s.length, Monotone i ∧ ofFn (s.get ∘ i) = y := by
  rw [Runs.image_iff,List.ofFn_get]
  rfl

theorem feasible_image (f : B → C) (s : List B) (n : ℕ) (y : List C) :
    Image f (Feasible s n) y ↔ Feasible (s.map f) n y := by
  have e := Runs.image_iff (n:=n) (f ∘ s.get) y
  rw [← List.map_ofFn,List.ofFn_get] at e
  rw [Feasible,← e]
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (realizable _ _ _).mp h
    exact ⟨i,hi,(map_ofFn (s.get ∘ i) f).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(realizable _ _ _).mpr ⟨i,hi,rfl⟩,map_ofFn _ _⟩

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem zip_map_new (f : B → C) (x : List A) (y : List B) :
    (zip x y).map (Prod.map id f) = zip x (y.map f) := by
  simpa using (List.zip_map (l₁:=x) (l₂:=y) (f:=id) (g:=f)).symm

theorem compat_image {f : B → C} {g : C → B}
    (inv : Function.LeftInverse g f) (s : List (A × B)) (x : List A) (y : List C) :
    Image f (Compat s x) y ↔ Compat (s.map (Prod.map id f)) x y := by
  constructor
  · rintro ⟨u,⟨len,h⟩,rfl⟩
    have v : Feasible s x.length (zip x u) := ⟨by simp [len],h⟩
    have sub := (feasible_image (Prod.map id f) _ _ _).mp ⟨_,v,rfl⟩
    rw [zip_map_new] at sub
    exact ⟨by simpa using len,sub.2⟩
  · rintro ⟨len,h⟩
    have v : Feasible (s.map (Prod.map id f)) x.length (zip x y) := ⟨by simp [len],h⟩
    obtain ⟨u,hu,e⟩ := (feasible_image _ _ _ _).mpr v
    have inv' : (Prod.map (@id A) g) ∘ (Prod.map id f) = id := by
      funext p
      exact Prod.ext rfl (inv p.2)
    have he : zip x (y.map g) = u := by
      rw [← zip_map_new,← e,map_map,inv',map_id]
    have hs : (y.map g).map f = y := by
      have eq : zip x ((y.map g).map f) = zip x y := by rw [← zip_map_new,he,e]
      have len' : ((y.map g).map f).length = x.length := by simp [len]
      simpa only [map_snd_zip len'.le,map_snd_zip len.le] using congrArg (map Prod.snd) eq
    exact ⟨y.map g,⟨by simp [len],by rw [he]; exact hu.2⟩,hs⟩

end SSM.OrderedWorkload.Wire
#print axioms SSM.OrderedWorkload.Wire.lift_exact
#print axioms SSM.OrderedWorkload.Wire.feasible_image
#print axioms SSM.OrderedWorkload.Wire.compat_image
