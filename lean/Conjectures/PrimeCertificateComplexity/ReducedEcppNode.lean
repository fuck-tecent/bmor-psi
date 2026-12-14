import Mathlib
import Conjectures.PrimeCertificateComplexity.ReducedEcppNode.ManinTwist

theorem Conjectures.PrimeCertificateComplexity.ReducedEcppNode : (by
  classical
  exact
    ∀ (N q a b x y : ℕ), 1 < N → N.Coprime 6 → q.Prime →
      N.Coprime (4*a^3+27*b^2) →
      (Real.sqrt (Real.sqrt N) + 1)^2 < (q : ℝ) →
      (∀ (l : ℕ) (hl : l.Prime), l ∣ N →
        letI : Fact l.Prime := ⟨hl⟩
        let E : WeierstrassCurve.Affine (ZMod l) := ⟨0,0,0,a,b⟩
        ∃ h : E.Nonsingular (x : ZMod l) (y : ZMod l),
          q • (WeierstrassCurve.Affine.Point.some (W' := E) (x : ZMod l) (y : ZMod l) h) = 0) →
      N.Prime) := by
  classical
  intro N q a b x y hN h6 hq hgood hbig hpoints
  by_contra hnot
  let l := N.minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have hld : l ∣ N := Nat.minFac_dvd N
  have hl2 : l ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hc6 := h6.of_dvd_left hld
  have hlne2 : l ≠ 2 := fun h => (hl.coprime_iff_not_dvd.mp hc6) (h ▸ (by decide : 2 ∣ 6))
  let _ : Fact l.Prime := ⟨hl⟩
  let W : WeierstrassCurve (ZMod l) := ⟨0,0,0,a,b⟩
  let _ : W.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have hdisc : (4 * (a : ZMod l)^3 + 27 * (b : ZMod l)^2) ≠ 0 := by
    intro h
    have hh : ((4*a^3 + 27*b^2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
    exact (hl.coprime_iff_not_dvd.mp (hgood.of_dvd_left hld))
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have hh : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
    exact hlne2 (Nat.dvd_antisymm hh (by
      have hle := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hh
      have he : l = 2 := le_antisymm hle hl.two_le
      rw [he]))
  have h16 : (-16 : ZMod l) ≠ 0 := by
    convert neg_ne_zero.mpr (pow_ne_zero 4 h2) using 1
    ring
  have hΔ : W.Δ ≠ 0 := by
    rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
    change -64*0^3*(b : ZMod l) + 16*0^2*(a : ZMod l)^2 - 64*(a : ZMod l)^3 -
      432*(b : ZMod l)^2 + 288*0*(a : ZMod l)*(b : ZMod l) ≠ 0
    have he :
        -64*0^3*(b : ZMod l) + 16*0^2*(a : ZMod l)^2 - 64*(a : ZMod l)^3 -
          432*(b : ZMod l)^2 + 288*0*(a : ZMod l)*(b : ZMod l) =
        (-16 : ZMod l) * (4*(a : ZMod l)^3+27*(b : ZMod l)^2) := by ring
    rw [he]
    exact mul_ne_zero h16 hdisc
  let _ : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨hxy, hmul⟩ := hpoints l hl hld
  let P : W.toAffine.Point := WeierstrassCurve.Affine.Point.some _ _ hxy
  have hP : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hxy
  have hdvd : addOrderOf P ∣ q := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmul
  have horder : addOrderOf P = q := by
    rcases (Nat.dvd_prime hq).mp hdvd with h | h
    · exact False.elim (hP (AddMonoid.addOrderOf_eq_one_iff.mp h))
    · exact h
  let C := Nat.card W.toAffine.Point
  have hqC : q ∣ C := horder ▸ addOrderOf_dvd_natCard P
  have hfin : Finite W.toAffine.Point := by infer_instance
  have hCpos : 0 < C := Nat.card_pos
  have hC : (q : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.le_of_dvd hCpos hqC
  have hH := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF W
  have hH' : ((l : ℝ) + 1 - (C : ℝ))^2 ≤ 4*(l : ℝ) := by
    rw [Nat.card_eq_fintype_card, ZMod.card] at hH
    exact_mod_cast hH
  have hl_sqrt : (l : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hh : (l : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast hl2
    have hsq : (l : ℝ)^2 ≤ (Real.sqrt (N : ℝ))^2 := by
      simpa only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ N)] using hh
    simpa only [abs_of_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ (l : ℝ)), abs_of_nonneg (Real.sqrt_nonneg _)]
      using sq_le_sq.mp hsq
  have hHabs : |(l : ℝ) + 1 - (C : ℝ)| ≤ 2 * Real.sqrt (l : ℝ) := by
    have hsq : ((l : ℝ) + 1 - (C : ℝ))^2 ≤ (2 * Real.sqrt (l : ℝ))^2 := by
      nlinarith only [hH', Real.sq_sqrt (by positivity : (0 : ℝ) ≤ l)]
    simpa only [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (l : ℝ))]
      using (sq_le_sq.mp hsq)
  have hlocal : (C : ℝ) ≤ (Real.sqrt (l : ℝ) + 1)^2 := by
    have hh := (abs_le.mp hHabs).1
    nlinarith only [hh, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ l)]
  have hglobal : (Real.sqrt (l : ℝ) + 1)^2 ≤ (Real.sqrt (Real.sqrt N) + 1)^2 := by
    gcongr
  exact (not_lt_of_ge (hC.trans (hlocal.trans hglobal))) hbig
