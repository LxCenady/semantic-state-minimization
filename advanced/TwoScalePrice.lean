import TwoScaleFamilies

/-! A closed word returns both the finite control and the last l letters.
A price records its integer reward in rational coordinates, the length
and the *change* in the complete public histogram, including seams. -/
namespace SSM.TwoScale
noncomputable section
open scoped Classical BigOperators
open SSM.Exposed SSM.CycleDefect SSM.Certificates SSM.VectorDefect SSM.RationalKernel
variable {Q A : Type} {d : ℕ} (M : System Q A (Fin d))

abbrev Signal (A : Type) := ℚ × (List A → ℚ)
abbrev Charge (A : Type) (d : ℕ) := Vec d × Signal A

def signal (l : ℕ) (w : List A) : Signal A :=
  (w.length,fun v => hist (l+1) w v)

theorem signal_balance {x y : List A} {l : ℕ} (e : past l x = past l y) (w : List A) :
    signal l (x++w) - signal l x = signal l (y++w) - signal l y := by
  apply Prod.ext
  · simp [signal]
  funext v
  simp only [signal,Prod.snd_sub,Pi.sub_apply,hist]
  split
  · next h =>
      rw [sub_eq_sub_iff_add_eq_add]
      exact_mod_cast occurs_append_balance (K:=l+1) e v h.1 h.2 w
  · simp

theorem signal_match {x y : List A} {l : ℕ} (e : signal l x = signal l y)
    (s : past l x = past l y) (t : x.take l = y.take l) : Match (l+1) x y := by
  refine ⟨⟨?_,?_,s⟩,t⟩
  · exact_mod_cast (show (x.length:ℚ) = (y.length:ℚ) from congrArg Prod.fst e)
  · funext v
    exact_mod_cast (show (hist (l+1) x v:ℚ) = (hist (l+1) y v:ℚ) from
      congrFun (congrArg Prod.snd e) v)

variable [Nonempty A]
def pad (A : Type) [Nonempty A] (l : ℕ) := List.replicate l (Classical.arbitrary A)

theorem pad_len (A : Type) [Nonempty A] (l : ℕ) : (pad A l).length = l := by
  simp [pad]

theorem pad_past (A : Type) [Nonempty A] (l : ℕ) : past l (pad A l) = pad A l := by
  simp [past,pad_len]

def root (l : ℕ) := run M.step M.o (pad A l)

def Closed (l : ℕ) (x : List A) :=
  run M.step (root M l) x = root M l ∧ past l (pad A l ++ x) = pad A l

def price (l : ℕ) (x : List A) : Charge A d :=
  (val M (root M l) x, signal l (pad A l ++ x) - signal l (pad A l))

variable {l C E : ℕ} {x y : List A}
theorem closed_nil (l : ℕ) : Closed M l [] :=
  ⟨rfl,by simpa using pad_past A l⟩

theorem closed_append (hx : Closed M l x) (hy : Closed M l y) :
    Closed M l (x++y) := by
  refine ⟨by rw [run_append,hx.1,hy.1],?_⟩
  rw [← List.append_assoc,past_extend (hx.2.trans (pad_past A l).symm),hy.2]

theorem price_append (hx : Closed M l x) (y : List A) :
    price M l (x++y) = price M l x + price M l y := by
  apply Prod.ext
  · simp only [price,val_append,hx.1,Prod.fst_add]
  · have h := signal_balance (hx.2.trans (pad_past A l).symm) y
    simp only [price,Prod.snd_add,← List.append_assoc,← h]
    abel

def Aligned (C l : ℕ) (u : Charge A d) : Prop :=
  ∃ x y, Closed M l x ∧ Closed M l y ∧
    x.length+y.length ≤ C*(l+1) ∧ price M l x - price M l y = u

theorem aligned_zero (l : ℕ) : Aligned M 0 l 0 :=
  ⟨[],[],closed_nil M l,closed_nil M l,by simp,sub_self _⟩

variable {u v : Charge A d}
theorem aligned_neg (a : Aligned M C l u) : Aligned M C l (-u) := by
  obtain ⟨x,y,hx,hy,len,rfl⟩ := a
  exact ⟨y,x,hy,hx,by rwa [Nat.add_comm],(neg_sub _ _).symm⟩

theorem aligned_add (a : Aligned M C l u) (b : Aligned M E l v) :
    Aligned M (C+E) l (u+v) := by
  obtain ⟨x,y,hx,hy,l1,rfl⟩ := a
  obtain ⟨s,t,hs,ht,l2,rfl⟩ := b
  refine ⟨x++s,y++t,closed_append M hx hs,closed_append M hy ht,?_,?_⟩
  · rw [add_mul,List.length_append,List.length_append]
    omega
  · rw [price_append M hx,price_append M hy,add_sub_add_comm]


end
end SSM.TwoScale

#print axioms SSM.TwoScale.signal_balance
#print axioms SSM.TwoScale.aligned_add
