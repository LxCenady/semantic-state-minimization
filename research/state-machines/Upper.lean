import Split

namespace Split
open FDRelation
variable {n : ℕ} {S : Type}

lemma smallRow {C : S → X n → Prop} (start : ∀ x, ∃ s, C s x)
    (s : S) (a : Act) (x y : X n) (h : ∀ w, C s w → w = x ∨ w = y) :
    ∃ d : B → S, ∀ w, C s w → ∃ i, C (d i) (f w a) := by
  obtain ⟨u,hu⟩ := start (f x a)
  obtain ⟨v,hv⟩ := start (f y a)
  refine ⟨![u,v], fun w hw => ?_⟩
  rcases h w hw with rfl|rfl
  · exact ⟨0,hu⟩
  · exact ⟨1,hv⟩

def observe : Fin 4 → Fin 3 := ![0,1,1,2]
def rel (s : Fin 4) : X n → Prop
  | .inl _ => s = 0
  | .inr i => (s = 1 ∧ (i = 0 ∨ i = 1)) ∨ (s = 2 ∧ (i = 1 ∨ i = 2)) ∨
              (s = 3 ∧ i = 3)

lemma startH (x : X n) : ∃ s, rel s x := by
  cases x with
  | inl => exact ⟨0,rfl⟩
  | inr i => fin_cases i <;> simp [rel]

theorem hist_upper (n : ℕ) : Realizable (@f n) o observe 2 := by
  apply (cover_iff _ _ _).mpr
  refine ⟨rel,startH,?_,?_⟩
  · intro s x
    cases x with
    | inl => exact fun h => by change s = 0 at h; subst s; rfl
    | inr i => fin_cases s <;> fin_cases i <;> simp [o,rel,observe]
  · intro s a
    fin_cases s
    · cases a with
      | rot =>
        refine ⟨fun _ => 0,?_⟩
        rintro (x|i) hx
        · exact ⟨0,rfl⟩
        · simp [rel] at hx
      | showC =>
        refine ⟨fun _ => 0,?_⟩
        rintro (x|i) hx
        · exact ⟨0,rfl⟩
        · simp [rel] at hx
      | test j u v diff =>
        refine ⟨![(if j then 2 else 1),3],?_⟩
        rintro (x|i) hx
        · simp only [f]
          by_cases hu : x 0 = u
          · exact ⟨0,by cases j <;> simp [hu,lo,c,rel]⟩
          · by_cases hv : x 0 = v
            · exact ⟨0,by cases j <;> simp [hv,Ne.symm diff,hi,c,rel]⟩
            · exact ⟨1,by simp [hu,hv,c,rel]⟩
        · simp [rel] at hx
    · apply smallRow startH _ a (c n 0) (c n 1)
      rintro (x|i) <;> simp [rel,c]
    · apply smallRow startH _ a (c n 1) (c n 2)
      rintro (x|i) <;> simp [rel,c]
    · apply smallRow startH _ a (c n 3) (c n 3)
      rintro (x|i) <;> simp [rel,c]

abbrev Storage (n : ℕ) := ((Fin (n+1) → B) × B) ⊕ Fin 3
def z : X n → Storage n
  | .inl x => .inl (fun i => (x i).1, (x 0).2.1)
  | .inr i => .inr (![0,1,1,2] i)
def read : Storage n → Fin 3
  | .inl _ => 0
  | .inr i => ![1,1,2] i

theorem fixed_upper (n : ℕ) : Fixed (@z n) read := by
  refine ⟨fun x => ⟨z x,rfl⟩,?_,?_⟩
  · rintro _ (x|i) rfl
    · rfl
    · fin_cases i <;> rfl
  · rintro (⟨w,b⟩|i) a
    · cases a with
      | showC =>
        refine ⟨fun _ => .inl (w,b),?_⟩
        rintro (x|i) hx
        · exact ⟨0,hx⟩
        · simp [z] at hx
      | rot =>
        refine ⟨fun t => .inl (fun j => w ⟨(j.val+1)%(n+1),Nat.mod_lt _ (by omega)⟩,t),?_⟩
        rintro (x|i) hx
        · simp only [z,Sum.inl.injEq,Prod.mk.injEq] at hx
          refine ⟨((rot x) 0).2.1,?_⟩
          rw [← hx.1]
          rfl
        · simp [z] at hx
      | test j u v diff =>
        let g : L → Storage n := fun l =>
          z (c n (if l = u then lo j else if l = v then hi j else 3))
        refine ⟨fun t => g (w 0,b,t),?_⟩
        rintro (x|i) hx
        · simp only [z,Sum.inl.injEq,Prod.mk.injEq] at hx
          refine ⟨(x 0).2.2,?_⟩
          rw [← hx.1,← hx.2]
          rfl
        · simp [z] at hx
    · have h : ∀ x : X n, ∃ s, z x = s := fun x => ⟨_,rfl⟩
      fin_cases i
      · apply smallRow (C := fun s x => z x = s) h _ a (c n 0) (c n 0)
        rintro (x|i)
        · simp [z]
        · fin_cases i <;> simp [z,c]
      · apply smallRow (C := fun s x => z x = s) h _ a (c n 1) (c n 2)
        rintro (x|i)
        · simp [z]
        · fin_cases i <;> simp [z,c]
      · apply smallRow (C := fun s x => z x = s) h _ a (c n 3) (c n 3)
        rintro (x|i)
        · simp [z]
        · fin_cases i <;> simp [z,c]

theorem gap (n : ℕ) :
    (Realizable (@f n) o observe 2 ∧
      (∀ (S : Type) [Fintype S] (r : S → Fin 3), Realizable (@f n) o r 2 → 4 ≤ Fintype.card S)) ∧
    ((Fixed (@z n) read ∧ Fintype.card (Storage n) = 2^(n+2) + 3) ∧
      (∀ (S : Type) [Fintype S] (z' : X n → S) (r : S → Fin 3),
        Fixed z' r → 2^(n+2) + 3 ≤ Fintype.card S)) := by
  refine ⟨⟨hist_upper n, fun _ _ _ => hist_lower⟩,
    ⟨fixed_upper n,?_⟩,fun _ _ _ _ => fixed_lower⟩
  simp only [Storage,B,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [show n+2 = (n+1)+1 by rfl, pow_succ 2 (n+1)]

#print axioms hist_upper
#print axioms fixed_upper
#print axioms gap
end Split
