import Conjectures.Goldbach.FctCube15.CDFifth

namespace FctCube15.CD

open Polynomial Module

noncomputable section

theorem degA : A.natDegree ≤ 2 := by
  unfold A
  compute_degree!

theorem degF : F.natDegree = 5 := by
  have h : (A^2).natDegree ≤ 4 := by
    rw [natDegree_pow]
    have := degA
    omega
  have hf : (4*X^5 : ℚ[X]).natDegree = 5 := by compute_degree!
  unfold F
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hf]

private abbrev P (n : ℕ) := ↥(degreeLT ℚ n)

private theorem prank (n : ℕ) : finrank ℚ (P n) = n := by
  rw [(degreeLTEquiv ℚ n).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem pbound {n : ℕ} (x : P (n+1)) :
    (x : ℚ[X]).natDegree ≤ n := by
  by_cases h : (x : ℚ[X]) = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp x.property))

private noncomputable def remLin (q : ℚ[X]) (hq : q ≠ 0) (n : ℕ) (hd : q.natDegree = n) :
    ℚ[X] →ₗ[ℚ] P n :=
  (modByMonicHom (q * C q.leadingCoeff⁻¹)).codRestrict (degreeLT ℚ n) (by
    intro p
    rw [mem_degreeLT, modByMonicHom_apply]
    have h := degree_modByMonic_lt p (monic_mul_leadingCoeff_inv hq)
    rwa [degree_eq_natDegree (monic_mul_leadingCoeff_inv hq).ne_zero,
      natDegree_mul_leadingCoeff_inv q hq, hd] at h)

private theorem remLin_dvd {q : ℚ[X]} {hq : q ≠ 0} {n : ℕ} {hd : q.natDegree = n}
    {p : ℚ[X]} (he : remLin q hq n hd p = 0) : q ∣ p := by
  have h : p %ₘ (q * C q.leadingCoeff⁻¹) = 0 := congrArg Subtype.val he
  exact dvd_trans (dvd_mul_right _ _) ((modByMonic_eq_zero_iff_dvd
    (monic_mul_leadingCoeff_inv hq)).mp h)

private abbrev Input := P 4 × P 2 × P 3
private abbrev Output := ℚ × P 2 × P 5

private def linearConditions (U V B : ℚ[X]) (hu : U.Monic) (hdeg : U.natDegree=2) :
    Input →ₗ[ℚ] Output where
  toFun t :=
    let L : ℚ[X] := t.1.val
    let G : ℚ[X] := t.2.1.val
    let H : ℚ[X] := t.2.2.val
    (L.coeff 0 - 125 * G.coeff 0, remLin U hu.ne_zero 2 hdeg (L + V*G),
      remLin F (by intro h; have := degF; simp [h] at this) 5 degF
        (X^2*(2*L - A*G) - A*B*H))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, coeff_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp; ring
    · dsimp; rw [mul_add, add_add_add_comm, map_add]
    · dsimp
      rw [mul_add, mul_add, add_sub_add_comm, mul_add, mul_add, add_sub_add_comm, map_add]
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      RingHom.id_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp; ring
    · dsimp; rw [mul_smul_comm, ← smul_add, map_smul]
    · dsimp
      rw [mul_smul_comm, mul_smul_comm, ← smul_sub, mul_smul_comm,
        mul_smul_comm, ← smul_sub, map_smul]

private theorem linear_solution (U V B : ℚ[X]) (hu : U.Monic) (hdeg : U.natDegree=2) :
    ∃ L G H : ℚ[X], (L ≠ 0 ∨ G ≠ 0 ∨ H ≠ 0) ∧
    L.natDegree ≤ 3 ∧ G.natDegree ≤ 1 ∧ H.natDegree ≤ 2 ∧
    L.coeff 0 = 125 * G.coeff 0 ∧ U ∣ L + V*G ∧
    F ∣ X^2*(2*L - A*G) - A*B*H := by
  let f := linearConditions U V B hu hdeg
  have hn : ¬ Function.Injective f := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Input, Output, finrank_prod, prank, finrank_self] at h
    omega
  rw [← LinearMap.ker_eq_bot] at hn
  obtain ⟨⟨l,g,h⟩, hz, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  rw [LinearMap.mem_ker] at hz
  refine ⟨l.val,g.val,h.val,?_,pbound l,pbound g,pbound h,?_,?_,?_⟩
  · contrapose! hne
    exact Prod.ext (Subtype.ext hne.1) (Prod.ext (Subtype.ext hne.2.1) (Subtype.ext hne.2.2))
  · exact sub_eq_zero.mp (congrArg Prod.fst hz)
  · exact remLin_dvd (congrArg (fun t => t.2.1) hz)
  · exact remLin_dvd (congrArg (fun t => t.2.2) hz)

private def identityPoly (U L G H : ℚ[X]) := L^2 - A*L*G - X^5*G^2 + X*U*H^2

private theorem dvdF {U L G H B : ℚ[X]} (hi : Irreducible F) (hs : F ∣ B^2-U)
    (h : F ∣ X^2*(2*L - A*G) - A*B*H) : F ∣ identityPoly U L G H := by
  have hx : IsCoprime F (4*X^4 : ℚ[X]) := hi.coprime_iff_not_dvd.mpr (by
    intro hd
    have h4 : (4*X^4 : ℚ[X]).natDegree = 4 := by compute_degree!
    have h' := natDegree_le_of_dvd hd (by simp)
    rw [degF, h4] at h'
    omega)
  apply hx.dvd_of_dvd_mul_left
  rw [show 4*X^4*identityPoly U L G H =
      (X^2*(2*L - A*G) - A*B*H)*(X^2*(2*L - A*G) + A*B*H) +
      (B^2 - U)*(A^2*H^2) + F*(U*H^2-X^4*G^2) by unfold F identityPoly; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hs _))
    (dvd_mul_right _ _)

private theorem dvdXU {U V L G H : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree=2)
    (he : U ∣ V^2 + A*V - X^5) (h0 : U.coeff 0=0 → V.coeff 0=0) (hne : U ≠ X^2)
    (hl : L.coeff 0 = 125 * G.coeff 0) (hg : U ∣ L + V*G) :
    X*U ∣ identityPoly U L G H := by
  have hud : U ∣ identityPoly U L G H := by
    rw [show identityPoly U L G H = (L+V*G)*(L-V*G-A*G) +
        (V^2+A*V-X^5)*G^2 + U*(X*H^2) by unfold identityPoly; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left he _))
      (dvd_mul_right _ _)
  by_cases hxu : X ∣ U
  · have hV := X_dvd_iff.mpr (h0 (X_dvd_iff.mp hxu))
    have hL : X ∣ L := by
      simpa using dvd_sub (dvd_trans hxu hg) (dvd_mul_of_dvd_left hV G)
    have hG : X ∣ G := by
      rw [X_dvd_iff]
      have hh := (X_dvd_iff.mp hL).symm.trans hl
      linarith
    have h2 : X^2 ∣ identityPoly U L G H := by
      obtain ⟨l,el⟩ := hL
      obtain ⟨g,eg⟩ := hG
      obtain ⟨u,eu⟩ := hxu
      refine ⟨l^2 - A*l*g - X^5*g^2 + u*H^2, ?_⟩
      unfold identityPoly
      rw [el,eg,eu]; ring
    obtain ⟨q,hq⟩ := hxu
    have hcop : IsCoprime X q := irreducible_X.coprime_iff_not_dvd.mpr (by
      intro hd
      apply hne
      apply eq_of_monic_of_dvd_of_natDegree_le (monic_X_pow 2) hu
      · rw [sq, hq]
        exact mul_dvd_mul_left _ hd
      · rw [hdeg, natDegree_X_pow])
    have hq' := dvd_trans (show q ∣ U by rw [hq]; exact dvd_mul_left _ _) hud
    rw [show X*U = X^2*q by rw [hq]; ring]
    exact hcop.pow_left.mul_dvd h2 hq'
  · apply (irreducible_X.coprime_iff_not_dvd.mpr hxu).mul_dvd _ hud
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at hl
    simp [identityPoly, A, hl]
    ring

theorem polyHalf (U V : ℚ[X]) (hu : U.Monic) (hdeg : U.natDegree=2)
    (he : U ∣ V^2 + A*V - X^5) (h0 : U.coeff 0=0 → V.coeff 0=0)
    (hne : U ≠ X^2) (hi : Irreducible F) (hs : ∃ B : ℚ[X], F ∣ B^2-U) :
    PolyHalf U V := by
  obtain ⟨B, hB⟩ := hs
  obtain ⟨L,G,H,hn,hl,hg,hh,h₀,h₁,h₂⟩ := linear_solution U V B hu hdeg
  refine ⟨L,G,H,hn,hl,hg,hh,h₀,h₁,?_⟩
  have hxu : (X*U).natDegree=3 := by rw [natDegree_mul X_ne_zero hu.ne_zero, natDegree_X,hdeg]
  have hcop : IsCoprime F (X*U) := hi.coprime_iff_not_dvd.mpr (by
    intro hd
    have h := natDegree_le_of_dvd hd (mul_ne_zero X_ne_zero hu.ne_zero)
    rw [degF, hxu] at h
    omega)
  have hw : identityPoly U L G H = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt (hcop.mul_dvd (dvdF hi hB h₂)
      (dvdXU hu hdeg he h0 hne h₀ h₁))
    rw [natDegree_mul hi.ne_zero (mul_ne_zero X_ne_zero hu.ne_zero), degF, hxu]
    unfold identityPoly
    have ha := degA
    compute_degree!
    omega
  unfold identityPoly at hw
  linear_combination hw

end
end FctCube15.CD
