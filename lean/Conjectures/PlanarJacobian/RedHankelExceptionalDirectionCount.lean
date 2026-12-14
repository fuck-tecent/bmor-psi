import Mathlib

section
open Polynomial Classical

-- A singular leading matrix accounts for the direction at infinity.
private lemma hkPencil {k : Type*} [Field k] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) k)
    (h : ∃ a b : k, (a • A + b • B).det ≠ 0) (S : Finset k)
    (hs : ∀ b ∈ S, (A + b • B).det = 0) :
    S.card + (if B.det = 0 then 1 else 0) ≤ n := by
  classical
  let f : k[X] := ((X : k[X]) • B.map C + A.map C).det
  have he (t : k) : f.eval t = (A + t • B).det := by
    change (evalRingHom t) ((X : k[X]) • B.map C + A.map C).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    simp [add_comm]
    exact mul_comm _ _
  have hd : f.natDegree ≤ n := by simpa [f] using natDegree_det_X_add_C_le B A
  have hc : f.coeff n = B.det := by simpa [f] using coeff_det_X_add_C_card B A
  have hf : f ≠ 0 := by
    intro hz
    obtain ⟨a,b,hne⟩ := h
    apply hne
    by_cases ha : a = 0
    · rw [ha,zero_smul,zero_add,Matrix.det_smul,← hc,hz]
      simp
    have e : a • A + b • B = a • (A + (b/a) • B) := by
      rw [smul_add,smul_smul,mul_div_cancel₀ _ ha]
    rw [e,Matrix.det_smul,← he,hz]
    simp
  have hl : S.card ≤ f.natDegree := by
    refine (Finset.card_le_card ?_).trans ((Multiset.toFinset_card_le f.roots).trans
      (card_roots' f))
    intro b hb
    rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def,he]
    exact hs b hb
  split
  · rename_i hz
    have hn : f.natDegree ≠ n := by
      intro e
      rw [hz,← e,coeff_natDegree] at hc
      exact (leadingCoeff_ne_zero.mpr hf) hc
    omega
  · omega

end

open MvPolynomial

set_option maxHeartbeats 600000 in

theorem Conjectures.PlanarJacobian.RedHankelExceptionalDirectionCount : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P : A,
    let m := P.totalDegree
    3 ≤ m →
    let D : A → A := J P

    ∀ z : Fin 2 → k,
    let W := fun a b c : k =>
      let U := MvPolynomial.C a * X 0 + MvPolynomial.C b * X 1 + MvPolynomial.C c
      Matrix.det (fun i j : Fin (m+1) => MvPolynomial.eval z ((D^[i.val+j.val+1]) U))
    (∃ a b : k, W a b 0 ≠ 0) →
    (∀ a b c t : k, W (t*a) (t*b) c = t^(m+1)*W a b 0) ∧
    ∀ S : Finset k, (∀ b ∈ S, W 1 b 0 = 0) →
      S.card + (if W 0 1 0 = 0 then 1 else 0) ≤ m+1) := by
  classical
  intro k _ _ A X J P m _ D z W h
  have hD (u v : A) (a b c : k) :
      D (C a*u + C b*v + C c) = C a*D u + C b*D v := by
    dsimp only [D,J]
    simp only [map_add,pderiv_C]
    rw [pderiv_C_mul,pderiv_C_mul,pderiv_C_mul,pderiv_C_mul]
    ring
  have hi (n : ℕ) (a b c : k) :
      D^[n+1] (C a*X 0 + C b*X 1 + C c) =
        C a*D^[n+1] (X 0) + C b*D^[n+1] (X 1) := by
    induction n with
    | zero => exact hD _ _ _ _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply' D (n+1),ih,Function.iterate_succ_apply' D (n+1),
        Function.iterate_succ_apply' D (n+1)]
      simpa only [map_zero,add_zero] using hD (D^[n+1] (X 0)) (D^[n+1] (X 1)) a b 0
  let R : Fin 2 → Matrix (Fin (m+1)) (Fin (m+1)) k := fun u i j =>
    eval z ((D^[i.val+j.val+1]) (X u))
  have hw (a b c : k) : W a b c = (a • R 0 + b • R 1).det := by
    dsimp only [W]
    congr 1
    ext i j
    simp only [hi,map_add,map_mul,eval_C]
    rfl
  constructor
  · intro a b c t
    rw [hw,hw,mul_smul,mul_smul,← smul_add,Matrix.det_smul,Fintype.card_fin]
  intro S hs
  have hn : ∃ a b : k, (a • R 0 + b • R 1).det ≠ 0 := by
    obtain ⟨a,b,hab⟩ := h
    rw [hw] at hab
    exact ⟨a,b,hab⟩
  have hh (b : k) (hb : b ∈ S) : (R 0 + b • R 1).det = 0 := by
    simpa only [hw, one_smul] using hs b hb
  rw [hw,zero_smul,zero_add,one_smul]
  exact hkPencil _ _ hn S hh
