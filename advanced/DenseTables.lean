import EffectiveReductions

/-! The sparse encoding does not hide a decision oracle in its decoder.
Compile it primitively recursively to ordinary square arrays of optional
rational literals, including the conflict case. -/
namespace SSM.Effective
open Primrec SSM.FixedMatrix SSM.StreamingBridge

def sameQ (a b : QCode) : Bool :=
  decide (a.1*(b.2.2+1)+b.2.1*(a.2.2+1) = b.1*(a.2.2+1)+a.2.1*(b.2.2+1))

theorem sameQ_iff (a b : QCode) : sameQ a b = true ↔ qval a = qval b := by
  rw [sameQ,decide_eq_true_eq,qval,qval,div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have ex : (a.1:ℚ)*(b.2.2+1)+b.2.1*(a.2.2+1:ℚ) =
        (b.1:ℚ)*(a.2.2+1)+a.2.1*(b.2.2+1:ℚ) := by exact_mod_cast h
    linarith
  · intro h
    exact_mod_cast (show (a.1:ℚ)*(b.2.2+1)+b.2.1*(a.2.2+1:ℚ) =
        (b.1:ℚ)*(a.2.2+1)+a.2.1*(b.2.2+1:ℚ) by linarith)

theorem sameQ_prim : Primrec₂ sameQ := by
  have a : Primrec fun t : QCode × QCode => t.1.1 := fst.comp fst
  have b : Primrec fun t : QCode × QCode => t.1.2.1 := fst.comp (snd.comp fst)
  have c : Primrec fun t : QCode × QCode => t.1.2.2 + 1 := succ.comp (snd.comp (snd.comp fst))
  have u : Primrec fun t : QCode × QCode => t.2.1 := fst.comp snd
  have v : Primrec fun t : QCode × QCode => t.2.2.1 := fst.comp (snd.comp snd)
  have w : Primrec fun t : QCode × QCode => t.2.2.2 + 1 := succ.comp (snd.comp (snd.comp snd))
  exact Primrec.eq.comp (nat_add.comp (nat_mul.comp a w) (nat_mul.comp v c))
    (nat_add.comp (nat_mul.comp u c) (nat_mul.comp b w))

def pairCheck (e d : Cell) : Bool :=
  if d.1 = e.1 ∧ d.2.1 = e.2.1 then sameQ d.2.2 e.2.2 else true

theorem pairCheck_prim : Primrec₂ pairCheck :=
  Primrec.ite ((Primrec.eq.comp (fst.comp snd) (fst.comp fst)).and
    (Primrec.eq.comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp fst))))
    (sameQ_prim.comp (snd.comp (snd.comp snd)) (snd.comp (snd.comp fst))) (const true)

def validate (s : Sparse) : Bool :=
  s.foldr (fun e t => s.foldr (fun d b => pairCheck e d && b) true && t) true

theorem fold_all {α : Type} (s : List α) (f : α → Bool) :
    s.foldr (fun d b => f d && b) true = true ↔ ∀ d ∈ s, f d = true := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.foldr_cons,Bool.and_eq_true,ih,List.forall_mem_cons]

theorem validate_iff (s : Sparse) : validate s = true ↔ agree s := by
  unfold validate agree
  rw [fold_all]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  rw [fold_all]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  by_cases hr : d.1 = e.1 <;> by_cases hc : d.2.1 = e.2.1 <;>
    simp [pairCheck,hr,hc,sameQ_iff]

theorem validate_prim : Primrec validate := by
  have one : Primrec fun t : Sparse × Cell =>
      t.1.foldr (fun d b => pairCheck t.2 d && b) true :=
    list_foldr fst (const true) (Primrec.and.comp
      (pairCheck_prim.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact list_foldr Primrec.id (const true) (Primrec.and.comp
    (one.comp (fst.pair (fst.comp snd))) (snd.comp snd)).to₂

abbrev Dense := List (List (Option QCode))

def scan (s : Sparse) (r c : Key) : Option QCode :=
  s.foldr (fun e v => if e.1 = r ∧ e.2.1 = c then some e.2.2 else v) none

theorem scan_prim : Primrec fun t : Sparse × Key × Key => scan t.1 t.2.1 t.2.2 :=
  list_foldr fst (const none)
    (Primrec.ite ((Primrec.eq.comp (fst.comp (fst.comp snd)) (fst.comp (snd.comp fst))).and
      (Primrec.eq.comp (fst.comp (snd.comp (fst.comp snd))) (snd.comp (snd.comp fst))))
      (option_some.comp (snd.comp (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂

theorem scan_cell (s : Sparse) (r c : Key) : (scan s r c).map qval = cellAt s r c := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    unfold scan cellAt at *
    by_cases h : e.1 = r ∧ e.2.1 = c
    · simp [h,h.1,h.2]
    · simp only [List.foldr_cons,if_neg h,List.find?_cons,decide_eq_true_eq]
      simpa [h] using ih

def array (s : Sparse) : Dense := s.map (fun r => s.map (fun c => scan s r.1 c.2.1))

theorem array_prim : Primrec array :=
  list_map Primrec.id (list_map fst (scan_prim.comp
    ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair (fst.comp (snd.comp snd))))).to₂).to₂

def readArray (a : Dense) : Table a.length a.length :=
  fun i j => (a.get i)[j.val]?.join.map qval

def DenseThree (a : Dense) : Prop := StreamingValid (readArray a) 3

theorem whole (s : Sparse) : DenseThree (array s) ↔ StreamingValid (expand s) 3 := by
  have key : (array s).length = s.length := List.length_map _
  let f := fun i : Fin (array s).length => Fin.cast key i
  have eq : ∀ i j, readArray (array s) i j = expand s (f i) (f j) := by
    intro i j
    have h : j.val < s.length := (f j).isLt
    simp only [readArray,array,List.get_eq_getElem,List.getElem_map,List.getElem?_map,List.getElem?_eq_getElem h,
      Option.map_some]
    exact scan_cell _ _ _
  have transfer {k l : ℕ} (h : k = l) (P : Table k k) (Q : Table l l)
      (e : ∀ i j, P i j = Q (Fin.cast h i) (Fin.cast h j)) :
      StreamingValid P 3 ↔ StreamingValid Q 3 := by
    subst l
    have same : P = Q := funext fun i => funext fun j => e i j
    rw [same]
  exact transfer key _ _ eq

def diagonal4 : Dense :=
  [[some pq,some zq,some zq,some zq],
   [some zq,some pq,some zq,some zq],
   [some zq,some zq,some pq,some zq],
   [some zq,some zq,some zq,some pq]]

theorem diag_bad : ¬ DenseThree diagonal4 := by
  have h : (readArray diagonal4 : Table 4 4) = impossible := by
    funext i j
    change Fin 4 at i j
    fin_cases i <;> fin_cases j <;>
      norm_num [diagonal4,readArray,impossible,Matrix.one_apply,qval,pq,zq]
  change ¬ StreamingValid (readArray diagonal4) 3
  rw [h]
  exact impossible_three

def dense (s : Sparse) : Dense := bif validate s then array s else diagonal4

theorem dense_prim : Primrec dense := Primrec.cond validate_prim array_prim (const diagonal4)

theorem dense_correct (s : Sparse) : Three s ↔ DenseThree (dense s) := by
  by_cases h : agree s
  · have ok := (validate_iff s).mpr h
    simpa only [Three,if_pos h,dense,ok,cond_true] using (whole s).symm
  · have bad : validate s = false := Bool.eq_false_iff.mpr (fun e => h ((validate_iff s).mp e))
    simp [Three,h,dense,bad,impossible_three,diag_bad]

theorem dense_reduction : ManyOneReducible H10Q DenseThree :=
  polynomial_reduction.trans ⟨dense,dense_prim.to_comp,dense_correct⟩

theorem dense_corollary15 (neg : ¬ ComputablePred H10Q) : ¬ ComputablePred DenseThree :=
  fun h => neg (ComputablePred.computable_of_manyOneReducible dense_reduction h)
end SSM.Effective
#print axioms SSM.Effective.dense_reduction
#print axioms SSM.Effective.dense_corollary15
