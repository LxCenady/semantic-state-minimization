import RelativeGrowth

/-! Specializations to synthesis from scratch and to pre-existing counters. -/
namespace SSM.Relative
noncomputable section
open SSM.Semantic SSM.Growth
open scoped Classical BigOperators
variable {n : ℕ} {Y Z : Type} (f : Counts n → Y) (g : Counts n → Z)

theorem cost_le_degree : cost f g ≤ degree g := by
  obtain ⟨p,d,C,ok,size⟩ := adaptive_compiler g
  let machine := packStep (compile g) p
  let init := packed (compile g) p 0
  let state (w : Word n) := w.foldl machine init
  have agree : ∀ u v, state u = state v → residual g (hist u) = residual g (hist v) := by
    intro u v e
    exact (residual_eq _ _ _).mpr (reflects_all g init machine d ok
      (max u.length v.length) u v (le_max_left _ _) (le_max_right _ _) e)
  obtain ⟨get,hget⟩ := decoder state (fun w => residual g (hist w)) agree
  refine exponent_le f g _ C fun N => le_trans ?_ (size N)
  refine Finset.sup_le fun a _ => Finset.card_le_card_of_surjOn get ?_
  intro v hv
  obtain ⟨x,hx,_,rfl⟩ := (mem_fibre f g N a v).mp hv
  exact ⟨state (realize x),Finset.mem_image.mpr ⟨realize x,
    (mem_words _ _).mpr (by rwa [realize_length]),rfl⟩,by rw [hget,realizes]⟩

def blank (_ : Counts n) := ()

theorem from_scratch : cost (blank (n:=n)) g = degree g := by
  refine le_antisymm (cost_le_degree _ _) ?_
  obtain ⟨C,hC⟩ := upper blank g
  let state (w : Word n) := residual g (hist w)
  have le (N) : (N+1)^degree g ≤ (overhead g*C)*(N+1)^cost blank g := by
    have cap : reached state N ≤ ambiguity blank g N := by
      refine le_trans (Finset.card_le_card ?_) (fibre_le _ _ _ 0)
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (mem_fibre _ _ _ _ _).mpr
        ⟨hist w,by rw [mass_hist];exact (mem_words _ _).mp hw,fun _ => rfl,rfl⟩
    have ok : Reflects g state N := fun u v _ _ e => (residual_eq _ _ _).mp e
    rw [mul_assoc]
    exact (state_lower g state N ok).trans (Nat.mul_le_mul_left _ (cap.trans (hC N)))
  by_contra! bad
  let N := overhead g*C
  have e := (Nat.pow_le_pow_right (show 0 < N+1 by omega)
    (show cost blank g+1 ≤ degree g from bad)).trans (le N)
  rw [pow_succ'] at e
  exact (not_lt.mpr e) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self N) (by positivity))

variable {k : ℕ} (A : Counter n k)

def counters (x : Counts n) := A (vec x)

def counterState (v : Space k) (z : Counts n) := v + A (vec z)

theorem counter_eq (x : Counts n) :
    counterState A (A (vec x)) = residual (counters A) x := by
  funext z
  simp [counterState,counters,residual,vec_add]

theorem bounded_of_online (h : Online g A) : cost (counters A) g = 0 := by
  obtain ⟨p,hp⟩ := policy_exists g
  obtain ⟨out,ok⟩ := standard_of_admissible g p hp A (necessary g A h)
  apply Nat.eq_zero_of_le_zero
  apply exponent_le _ _ 0 (Fintype.card (Label p n))
  intro N
  simp only [pow_zero,mul_one]
  refine Finset.sup_le fun a _ => ?_
  let get (l : Label p n) := fun z => out (A (vec a) + A (vec z), advance p l z)
  have surj : Set.SurjOn get ↑(Finset.univ : Finset (Label p n))
      ↑(fibre (counters A) g N a) := by
    intro v hv
    obtain ⟨x,_,rel,rfl⟩ := (mem_fibre _ _ _ _ _).mp hv
    have eq : A (vec x) = A (vec a) := by simpa [counters] using rel 0
    refine ⟨label p x,Finset.mem_univ _,?_⟩
    funext z
    simp only [get,residual,← eq,label_update,← map_add,← vec_add,ok]
  simpa only [Finset.card_univ] using Finset.card_le_card_of_surjOn get surj

theorem online_of_bounded (h : cost (counters A) g = 0) : Online g A := by
  obtain ⟨K,hK⟩ := (bounded_iff _ _).mp h
  let code (x : Counts n) : Fin K :=
    ⟨ordinal (counters A) g x, (ordinal_bound _ _ x le_rfl).trans_le
      ((exact _ _ _ _).mp (hK _))⟩
  let init := code (hist ([] : Word n))
  let tick' (v : Space k) (l : Fin K) (i : Fin n) :=
    let t := step (counters A) g (counterState A v) l.val (hist [i])
    if h : t < K then (⟨t,h⟩ : Fin K) else init
  let out (s : Space k × Fin K) :=
    recover (counters A) g (counterState A s.1) s.2.val 0
  refine ⟨Fin K,inferInstance,init,tick',out,?_⟩
  intro w
  have inv : (run A init tick' w).2 = code (hist w) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w i ih =>
      change (run A init tick' (w++[i])).2 = _
      have hh : (run A init tick' (w++[i])).2 =
          tick' (run A init tick' w).1 (run A init tick' w).2 i := by
        simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,tick]
      rw [hh,ih,run_total,hist_append]
      simp only [tick',counter_eq,code,update]
      rw [dif_pos (code (hist w + hist [i])).isLt]
  simp only [out,run_total,inv,counter_eq,code,read,residual,add_zero]

theorem reuse_iff : cost (counters A) g = 0 ↔ Online g A :=
  ⟨online_of_bounded g A, bounded_of_online g A⟩

#print axioms cost_le_degree
#print axioms from_scratch
#print axioms reuse_iff

end
end SSM.Relative
