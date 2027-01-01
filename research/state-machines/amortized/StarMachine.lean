import Extra
noncomputable section
open Finset Split FDRelation
namespace FDStar
variable {n : ℕ} {π : Equiv.Perm (W n)}
abbrev Label {n : ℕ} (P : Finset (Finset (W n))) := ↥P ⊕ Fin 4

lemma install {P : Finset (Finset (W n))}
    (h : Good (spin n) π (fun x => x 0) univ P) :
    ∃ (z : X n → Label P) (r : Label P → Fin 3), FDBlock.Canon (act π) o 2 z r := by
  classical
  have hb (x : W n) : ∃ B : ↥P, x ∈ B.val := by
    obtain ⟨B,hB,hx⟩ := h.hit _ (mem_univ x)
    exact ⟨⟨B,hB⟩,hx⟩
  choose code hc using hb
  have same {x y} (hxy : linked P x y) : code x = code y := by
    obtain ⟨B,hB,hx,hy⟩ := hxy
    exact Subtype.ext ((h.unique _ (code x).property _ hB x (hc x) hx).trans
      (h.unique _ (code y).property _ hB y (hc y) hy).symm)
  let z : X n → Label P := Sum.map code id
  let r : Label P → Fin 3 := Sum.elim (fun _ => 0) (fun i => o (c n i))
  refine ⟨z,r,fun _ => ⟨_,rfl⟩,?_,?_⟩
  · rintro _ (_|_) rfl <;> rfl
  · rintro (B|i) a
    · let target (x : W n) := z (act π (root x) a)
      have ha : (B.val.image target).card ≤ 2 := by
        rcases h.safe B.val B.property with hn|⟨x,y,w,eq,head,hs,hp⟩
        · exact card_image_le.trans hn
        have he : target x = target y := by
          rcases a with _|(_|⟨j,u,v,d⟩|_)
          · exact congrArg Sum.inl (same hp)
          · exact congrArg Sum.inl (same hs)
          · change x 0 = y 0 at head
            simp [target,root,act,f,head]
          · exact congrArg Sum.inl (same ⟨_,B.property,by rw [eq];simp,by rw [eq];simp⟩)
        rw [eq,image_insert,image_insert,image_singleton,he,insert_idem]
        exact card_le_two
      obtain ⟨row,hr⟩ := FDBlock.listRow _ (.inl B) ha
      refine ⟨row,?_⟩
      rintro (x|i) hx
      · have h' : code x = B := Sum.inl.inj hx
        exact hr (target x) (mem_image_of_mem _ (by rw [← h']; exact hc x))
      · contradiction
    · refine ⟨fun _ => z (act π (.inr i) a),?_⟩
      rintro (x|j) hx
      · contradiction
      · obtain rfl : j = i := Sum.inr.inj hx
        exact ⟨0,rfl⟩

/-- A uniform bound for every permutation. -/
theorem deterministic_upper (π : Equiv.Perm (W n)) :
    ∃ (T : Type) (t : Fintype T) (z : X n → T) (r : T → Fin 3),
      FDBlock.Canon (act π) o 2 z r ∧ 42 * @Fintype.card T t ≤ 20 * 8^(n+1) + 1341 := by
  obtain ⟨P,hp,hc⟩ := partition_bound (spin n) π (fun x => x 0)
  obtain ⟨z,r,h⟩ := install hp
  refine ⟨_,inferInstance,z,r,h,?_⟩
  have hw : Fintype.card (W n) = 8^(n+1) := by simp [W,L,B,Fintype.card_fun]
  rw [hw] at hc
  simp only [Label,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
  omega

def feasible (π : Equiv.Perm (W n)) (k : ℕ) :=
  ∃ (T : Type) (t : Fintype T) (z : X n → T) (r : T → Fin 3),
    FDBlock.Canon (act π) o 2 z r ∧ @Fintype.card T t = k

lemma existsSize (π : Equiv.Perm (W n)) : ∃ k, feasible π k := by
  obtain ⟨T,t,z,r,h,_⟩ := deterministic_upper π
  exact ⟨_,T,t,z,r,h,rfl⟩
open Classical in
def need (π : Equiv.Perm (W n)) := Nat.find (existsSize π)

theorem upper (π : Equiv.Perm (W n)) : 42 * need π ≤ 20 * 8^(n+1) + 1341 := by
  classical
  obtain ⟨T,t,z,r,h,hc⟩ := deterministic_upper π
  exact le_trans (Nat.mul_le_mul_left _ (Nat.find_min' (existsSize π)
    (show feasible π (Fintype.card T) from ⟨_,t,z,r,h,rfl⟩))) hc

theorem width (π : Equiv.Perm (W n)) (hn : 3 ≤ n)
    (big : 8^(n+1) < 4 * need π) : E84.bits (need π) = 3*(n+1)-1 := by
  have hN : 4096 ≤ 8^(n+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 8) (by omega : 4 ≤ n+1)
  have h := upper π
  have h1 : 8^(n+1) = 2^(3*(n+1)-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega),pow_mul]; rfl
  have h2 : 8^(n+1) = 2^(3*(n+1)-2)*4 := by
    rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega),pow_mul]; rfl
  have lo : ¬ E84.bits (need π) ≤ 3*(n+1)-2 := by rw [E84.fits]; omega
  have hi : E84.bits (need π) ≤ 3*(n+1)-1 := by rw [E84.fits]; omega
  omega
#print axioms upper
#print axioms width
end FDStar
