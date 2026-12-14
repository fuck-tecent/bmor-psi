import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Group.MinimalAxioms
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T12

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Authors include Chris Birkbeck
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
section
section
namespace WeierstrassCurve
open MvPowerSeries
variable {O : Type*} [CommRing O]
noncomputable def fracCurve (W : WeierstrassCurve O) (σ : Type*) (KK : Type*)
    [CommRing KK] [Algebra (MvPowerSeries σ O) KK] : WeierstrassCurve KK :=
  W.map <| (algebraMap (MvPowerSeries σ O) KK).comp (algebraMap O (MvPowerSeries σ O))
theorem fracCurve_def (W : WeierstrassCurve O) (σ : Type*) (KK : Type*) [CommRing KK]
    [Algebra (MvPowerSeries σ O) KK] : fracCurve W σ KK =
      W.map ((algebraMap (MvPowerSeries σ O) KK).comp (algebraMap O (MvPowerSeries σ O))) :=
  (rfl)
variable (W : WeierstrassCurve O) {σ : Type*} {KK : Type*} [Field KK]
  [Algebra (MvPowerSeries σ O) KK]
private theorem algebraMap_subst_formalW_wEquation {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)) = wEquationRHS
      (fracCurve W σ KK) (algebraMap (MvPowerSeries σ O) KK q)
      (algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W))) := by
  conv_lhs => rw [subst_formalW_wEquation W hq]
  simp [fracCurve_def, wEquationRHS_def]
private theorem subst_formalInverseDenom_mul {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverseDenom W) *
        PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1) = 1 := by
  have h := congrArg (PowerSeries.substAlgHom hq) (mul_invOfUnit_formalInverseDenom W)
  simp only [map_mul, map_one] at h
  simpa only [PowerSeries.coe_substAlgHom hq] using h
private theorem subst_formalInverse_eq {q : MvPowerSeries σ O} (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverse W) =
      -(q * PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  rw [formalInverse_def, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_neg, map_mul]
  rw [PowerSeries.coe_substAlgHom hq, PowerSeries.subst_X hq]
private theorem subst_formalInverseDenom_eq {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst q (formalInverseDenom W) =
      1 - C W.a₁ * q - C W.a₃ * PowerSeries.subst q (formalW W) := by
  rw [formalInverseDenom_def, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_sub, map_one, map_mul, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
private theorem subst_formalW_subst_formalInverse {q : MvPowerSeries σ O}
    (hq : PowerSeries.HasSubst q) :
    PowerSeries.subst (PowerSeries.subst q (formalInverse W)) (formalW W) =
      -(PowerSeries.subst q (formalW W) *
        PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  rw [← PowerSeries.subst_comp_subst_apply (hasSubst_formalInverse W) hq,
    subst_formalInverse_formalW, ← PowerSeries.coe_substAlgHom hq]
  simp only [map_neg, map_mul]
private theorem map_subst_pair_X_formalAdd {σ' S : Type*} [CommRing S] (φ : O →+* S)
    (s₁ s₂ : σ') :
    MvPowerSeries.map φ (subst (pairSubstitution (X s₁ : MvPowerSeries σ' O) (X s₂))
        (formalAdd W)) =
      subst (pairSubstitution (X s₁ : MvPowerSeries σ' S) (X s₂)) (formalAdd (W.map φ)) := by
  rw [MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _) (constantCoeff_X _)),
    map_formalAdd]
  congr 1
  funext i
  rcases i with u | u <;> simp
private theorem subst_subst_pair_formalAdd_eq_X {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst g (subst (pairSubstitution a b)
      (formalAdd W)) = PowerSeries.X := by
  rw [subst_comp_subst_apply (hasSubst_pair ha hb) hg,
    show (fun s : Unit ⊕ Unit ↦ subst g (Sum.elim (fun _ ↦ a) (fun _ ↦ b) s)) =
      (Sum.elim X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) from
      funext fun s ↦ by rcases s with _ | _; exacts [hga, hgb]]
  exact subst_unitR_formalAdd W
private theorem subst_subst_pair_formalAdd_eq_zero {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = 0) (hgb : subst g b = 0) :
    subst g (subst (pairSubstitution a b)
      (formalAdd W)) = 0 := by
  rw [subst_comp_subst_apply (hasSubst_pair ha hb) hg,
    show (fun s : Unit ⊕ Unit ↦ subst g (Sum.elim (fun _ ↦ a) (fun _ ↦ b) s)) =
      (0 : Unit ⊕ Unit → MvPowerSeries Unit O) from
      funext fun s ↦ by rcases s with _ | _; exacts [hga, hgb]]
  exact subst_zero_of_constantCoeff_zero (constantCoeff_formalAdd W)
theorem subst_pair_formalAdd_ne_zero [Nontrivial O] {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a b : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hga : subst g a = PowerSeries.X) (hgb : subst g b = 0) :
    subst (pairSubstitution a b) (formalAdd W) ≠ 0 :=
  ne_of_subst_eq_X_of_subst_eq_zero (subst_subst_pair_formalAdd_eq_X W hg ha hb hga hgb)
    (by rw [← coe_substAlgHom hg, map_zero])
private theorem subst_subst_formalInverse_eq_zero {σ' : Type*}
    {g : σ' → MvPowerSeries Unit O} (hg : HasSubst g) {a : MvPowerSeries σ' O}
    (ha : constantCoeff a = 0) (hga : subst g a = 0) :
    subst g (subst (fun _ : Unit ↦ a) (formalInverse W)) = 0 := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ ↦ ha) hg,
    show (fun _ : Unit ↦ subst g a) = (0 : Unit → MvPowerSeries Unit O) from
      funext fun _ ↦ hga]
  exact subst_zero_of_constantCoeff_zero (constantCoeff_formalInverse W)
variable [IsDomain O]
private theorem subst_formalW_ne_zero {q : MvPowerSeries σ O} (hq : constantCoeff q = 0)
    (hq0 : q ≠ 0) : PowerSeries.subst q (formalW W) ≠ 0 := by
  have hs : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero hq
  have hexp : PowerSeries.subst q (formalW W) = q ^ 3 * PowerSeries.subst q (formalU W) := by
    conv_lhs => rw [formalW_eq_X_pow_mul_formalU]
    rw [← PowerSeries.coe_substAlgHom hs, map_mul, map_pow, PowerSeries.coe_substAlgHom hs,
      PowerSeries.subst_X hs]
  rw [hexp]
  refine mul_ne_zero (pow_ne_zero 3 hq0) fun h ↦ ?_
  have hc := congrArg constantCoeff h
  rw [map_zero, PowerSeries.constantCoeff_subst hs] at hc
  rw [finsum_eq_single _ 0 fun d hd ↦ ?_] at hc
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalU, pow_zero, map_one,
      smul_eq_mul, mul_one] at hc
    exact one_ne_zero hc
  · rw [map_pow, hq, zero_pow hd, smul_zero]
variable [IsFractionRing (MvPowerSeries σ O) KK]
theorem algebraMap_subst_formalW_ne_zero {q : MvPowerSeries σ O}
    (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)) ≠ 0 := fun h ↦
  W.subst_formalW_ne_zero hq hq0
    (IsFractionRing.injective (MvPowerSeries σ O) KK (by rw [h, map_zero]))
noncomputable def thetaPoint (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    (fracCurve W σ KK).toAffine.Point :=
  Affine.Point.some _ _ (chord_point_nonsingular (fracCurve W σ KK)
    (by
      simpa [wEquationRHS_def] using
        W.algebraMap_subst_formalW_wEquation (KK := KK)
          (PowerSeries.HasSubst.of_constantCoeff_zero hq))
    (W.algebraMap_subst_formalW_ne_zero hq hq0)
    hΔ)
theorem thetaPoint_eq_some (hΔ : (fracCurve W σ KK).Δ ≠ 0) {q : MvPowerSeries σ O}
    (hq : constantCoeff q = 0) (hq0 : q ≠ 0)
    (h : (fracCurve W σ KK).toAffine.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK q /
        algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)))
      (-1 / algebraMap (MvPowerSeries σ O) KK (PowerSeries.subst q (formalW W)))) :
    W.thetaPoint hΔ hq hq0 = .some _ _ h :=
  (rfl)
variable [DecidableEq KK] in
private theorem thetaPoint_add (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0)
    (hx : q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) ≠ 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ O) KK
  set Λp := subst (pairSubstitution q₁ q₂) (formalSlope W)
  set Np := subst (pairSubstitution q₁ q₂) (formalIntercept W)
  set Tp := subst (pairSubstitution q₁ q₂) (formalThirdRoot W)
  set w₁ := PowerSeries.subst q₁ (formalW W)
  set w₂ := PowerSeries.subst q₂ (formalW W)
  set wT := PowerSeries.subst Tp (formalW W)
  have hslope : ρ Λp * (ρ q₂ - ρ q₁) = ρ w₂ - ρ w₁ := by
    rw [← map_sub, ← map_sub, ← map_mul]
    exact congrArg ρ (subst_pair_formalSlope_mul W h₁ h₂)
  have hNint : ρ Np = ρ w₁ - ρ Λp * ρ q₁ := by
    rw [← map_mul, ← map_sub]
    exact congrArg ρ (subst_pair_formalIntercept_eq_inl W h₁ h₂)
  have hwTeq : ρ wT = ρ Λp * ρ Tp + ρ Np := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_formalW W h₁ h₂)
    simp only [map_add, map_mul] at h
    exact h
  have hT₃ : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) * (ρ Tp + ρ q₁ + ρ q₂) =
      -((fracCurve W σ KK).a₁ * ρ Λp + (fracCurve W σ KK).a₂ * ρ Np +
        (fracCurve W σ KK).a₃ * ρ Λp ^ 2 + 2 * (fracCurve W σ KK).a₄ * ρ Λp * ρ Np +
        3 * (fracCurve W σ KK).a₆ * ρ Λp ^ 2 * ρ Np) := by
    have h := congrArg ρ (subst_pair_formalThirdRoot_relation W h₁ h₂)
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_ofNat] at h
    simpa [fracCurve, MvPowerSeries.c_eq_algebraMap] using h
  have hA : (1 + (fracCurve W σ KK).a₂ * ρ Λp + (fracCurve W σ KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ KK).a₆ * ρ Λp ^ 3) ≠ 0 := by
    intro h
    refine subst_pair_thirdRootDenom_ne_zero W h₁ h₂ (hinj ?_)
    simpa [fracCurve, MvPowerSeries.c_eq_algebraMap, map_zero] using h
  have hTp0 : Tp ≠ 0 := subst_pair_formalThirdRoot_ne_zero W h₁ h₂ hN
  have hw₁0 : ρ w₁ ≠ 0 := W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ w₂ ≠ 0 := W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hTc : constantCoeff Tp = 0 := constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hwT0 : ρ wT ≠ 0 := W.algebraMap_subst_formalW_ne_zero hTc hTp0
  have hxρ : ρ q₁ * ρ w₂ - ρ q₂ * ρ w₁ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact fun h ↦ hx (hinj (by rw [h, map_zero]))
  have hwq₁ := by
    simpa [wEquationRHS_def] using
      W.algebraMap_subst_formalW_wEquation (KK := KK)
        (PowerSeries.HasSubst.of_constantCoeff_zero h₁)
  have hwq₂ := by
    simpa [wEquationRHS_def] using
      W.algebraMap_subst_formalW_wEquation (KK := KK)
        (PowerSeries.HasSubst.of_constantCoeff_zero h₂)
  obtain ⟨h₃, hadd⟩ := chord_point_add (fracCurve W σ KK) hwq₁ hwq₂ hslope hNint hT₃ hwTeq hA
    hw₁0 hw₂0 hwT0 hxρ
    (chord_point_nonsingular (fracCurve W σ KK) hwq₁ hw₁0 hΔ)
    (chord_point_nonsingular (fracCurve W σ KK) hwq₂ hw₂0 hΔ)
  refine Eq.trans (show W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 =
    Affine.Point.some _ _ h₃ from hadd) ?_
  set sp := PowerSeries.subst Tp (PowerSeries.invOfUnit (formalInverseDenom W) 1)
  have hu : ρ (PowerSeries.subst Tp (formalInverseDenom W)) * ρ sp = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (subst_pair_formalInverseDenom_mul W h₁ h₂)
  have hsp0 := right_ne_zero_of_mul_eq_one hu
  have hueq : ρ (PowerSeries.subst Tp (formalInverseDenom W)) =
      1 - (fracCurve W σ KK).a₁ * ρ Tp - (fracCurve W σ KK).a₃ * ρ wT := by
    have h := congrArg ρ (subst_pair_formalInverseDenom_eq W h₁ h₂)
    simp only [map_sub, map_mul, map_one, MvPowerSeries.c_eq_algebraMap] at h
    exact h
  have hFeq : ρ (subst (pairSubstitution q₁ q₂) (formalAdd W)) = -(ρ Tp * ρ sp) := by
    have h := congrArg ρ (subst_pair_formalAdd_eq W h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  have hwFeq : ρ (PowerSeries.subst (subst (pairSubstitution q₁ q₂) (formalAdd W)) (formalW W))
      = -(ρ wT * ρ sp) := by
    have h := congrArg ρ (subst_pair_formalW_formalAdd W h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  rw [thetaPoint]
  simp only [Affine.Point.some.injEq]
  constructor
  · rw [hFeq, hwFeq]
    field_simp
  · rw [hwFeq, div_eq_div_iff hwT0 (neg_ne_zero.mpr (mul_ne_zero hwT0 hsp0))]
    linear_combination (-(ρ wT)) * hu + (ρ wT * ρ sp) * hueq
private theorem thetaPoint_neg (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) (hq0 : q ≠ 0)
    (hi : constantCoeff (PowerSeries.subst q (formalInverse W)) = 0)
    (hi0 : PowerSeries.subst q (formalInverse W) ≠ 0) :
    W.thetaPoint hΔ hi hi0 = -W.thetaPoint hΔ hq hq0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK with hρ
  have hs : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero hq
  have hu := congrArg ρ (W.subst_formalInverseDenom_mul hs)
  have hIeq := congrArg ρ (W.subst_formalInverse_eq hs)
  have hwIeq := congrArg ρ (W.subst_formalW_subst_formalInverse hs)
  simp only [map_neg, map_mul, map_one] at hu hIeq hwIeq
  have hsp0 := right_ne_zero_of_mul_eq_one hu
  have hueq : ρ (PowerSeries.subst q (formalInverseDenom W)) =
      1 - (fracCurve W σ KK).a₁ * ρ q -
        (fracCurve W σ KK).a₃ * ρ (PowerSeries.subst q (formalW W)) := by
    have h := congrArg ρ (W.subst_formalInverseDenom_eq hs)
    simp only [map_sub, map_mul, map_one, MvPowerSeries.c_eq_algebraMap] at h
    exact h
  have hw0 : ρ (PowerSeries.subst q (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero hq hq0
  simp only [thetaPoint, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [← hρ]
  constructor
  · rw [hIeq, hwIeq]
    field_simp
  · rw [hwIeq, Affine.negY]
    field_simp
    linear_combination
      ρ (PowerSeries.subst q (PowerSeries.invOfUnit (formalInverseDenom W) 1)) * hueq - hu
private theorem thetaPoint_inj (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h : W.thetaPoint hΔ h₁ hq₁0 = W.thetaPoint hΔ h₂ hq₂0) : q₁ = q₂ := by
  classical
  set ρ := algebraMap (MvPowerSeries σ O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ O) KK
  simp only [thetaPoint, Affine.Point.some.injEq] at h
  simp only [← hρ] at h
  have hw₁0 : ρ (PowerSeries.subst q₁ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ (PowerSeries.subst q₂ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hw : ρ (PowerSeries.subst q₁ (formalW W)) = ρ (PowerSeries.subst q₂ (formalW W)) := by
    have h2 := h.2
    field_simp at h2
    linear_combination h2
  refine hinj ?_
  have h1 := h.1
  rw [div_eq_div_iff hw₁0 hw₂0, hw] at h1
  exact mul_right_cancel₀ hw₂0 h1
private theorem pair_intercept_ne_zero_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W)) :
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0 := by
  classical
  intro h0
  set ρ := algebraMap (MvPowerSeries σ O) KK
  have hs₂ : PowerSeries.HasSubst q₂ := PowerSeries.HasSubst.of_constantCoeff_zero h₂
  have hqw : q₁ * PowerSeries.subst q₂ (formalW W) -
      q₂ * PowerSeries.subst q₁ (formalW W) = 0 := by
    rw [subst_pair_formalIntercept_mul_sub W h₁ h₂, h0, zero_mul]
  have hw₁0 : ρ (PowerSeries.subst q₁ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₁ hq₁0
  have hw₂0 : ρ (PowerSeries.subst q₂ (formalW W)) ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero h₂ hq₂0
  have hx : ρ q₁ / ρ (PowerSeries.subst q₁ (formalW W)) =
      ρ q₂ / ρ (PowerSeries.subst q₂ (formalW W)) := by
    rw [div_eq_div_iff hw₁0 hw₂0, ← map_mul, ← map_mul]
    exact congrArg ρ (by linear_combination hqw)
  have hxr : (W.thetaPoint hΔ h₁ hq₁0).xRep = (W.thetaPoint hΔ h₂ hq₂0).xRep := by
    simp only [thetaPoint, Affine.Point.xRep_some, Matrix.vecCons_inj, and_true]
    exact hx
  have hcase := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have hs0 := right_ne_zero_of_mul_eq_one (W.subst_formalInverseDenom_mul hs₂)
  have hi : constantCoeff (PowerSeries.subst q₂ (formalInverse W)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero h₂ (formalInverse W) (constantCoeff_formalInverse W)
  have hi0 : PowerSeries.subst q₂ (formalInverse W) ≠ 0 := by
    rw [W.subst_formalInverse_eq hs₂]
    exact neg_ne_zero.mpr (mul_ne_zero hq₂0 hs0)
  rcases hcase with hc | hc
  · exact hne₁ (W.thetaPoint_inj hΔ h₁ h₂ hq₁0 hq₂0 hc)
  · rw [← W.thetaPoint_neg hΔ h₂ hq₂0 hi hi0] at hc
    exact hne₂ (W.thetaPoint_inj hΔ h₁ hi hq₁0 hi0 hc)
variable [DecidableEq KK] in
private theorem thetaPoint_add_of_ne (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ PowerSeries.subst q₂ (formalInverse W))
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  have hN := W.pair_intercept_ne_zero_of_ne hΔ h₁ h₂ hq₁0 hq₂0 hne₁ hne₂
  refine W.thetaPoint_add hΔ h₁ h₂ hq₁0 hq₂0 hN ?_ hF hF0
  rw [subst_pair_formalIntercept_mul_sub W h₁ h₂]
  exact mul_ne_zero hN (sub_ne_zero.mpr hne₁)
variable [DecidableEq KK] in
theorem thetaPoint_add_of_subst_separates (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {g : σ → MvPowerSeries Unit O} (hg : HasSubst g)
    {q₁ q₂ : MvPowerSeries σ O} (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (hg₁ : subst g q₁ = PowerSeries.X) (hg₂ : subst g q₂ = 0)
    (hF : constantCoeff (subst (pairSubstitution q₁ q₂) (formalAdd W)) = 0)
    (hF0 : subst (pairSubstitution q₁ q₂)
      (formalAdd W) ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 :=
  W.thetaPoint_add_of_ne hΔ h₁ h₂ hq₁0 hq₂0 (ne_of_subst_eq_X_of_subst_eq_zero hg₁ hg₂)
    (ne_of_subst_eq_X_of_subst_eq_zero hg₁ (subst_subst_formalInverse_eq_zero W hg h₂ hg₂)) hF hF0
omit [IsDomain O] in
theorem fracCurve_Δ_ne_zero (hΔ : W.Δ ≠ 0) : (fracCurve W σ KK).Δ ≠ 0 := by
  rw [fracCurve_def, map_Δ, RingHom.comp_apply,
    map_ne_zero_iff _ (IsFractionRing.injective (MvPowerSeries σ O) KK), ← c_eq_algebraMap,
    map_ne_zero_iff _ C_injective]
  exact hΔ
private theorem assoc_formalAdd_universal :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
          (X (Sum.inr (Sum.inl ())))) (formalAdd Universal.curve))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd Universal.curve) =
    subst (pairSubstitution (X (Sum.inl ()) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial Coeff ℤ))
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd Universal.curve)))
      (formalAdd Universal.curve) := by
  classical
  set R := MvPolynomial Coeff ℤ
  set KK := FractionRing (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
  set χ := coordSpecialize (O := R) (Sum.inl () : Unit ⊕ Unit ⊕ Unit)
  have hχ : HasSubst χ := hasSubst_coordSpecialize _
  have hΔ := fracCurve_Δ_ne_zero Universal.curve (σ := Unit ⊕ Unit ⊕ Unit) (KK := KK)
    Universal.curve_Δ_ne_zero
  have hc₁ : constantCoeff (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) = 0 :=
    constantCoeff_X _
  have hc₂ : constantCoeff (X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) = 0 :=
    constantCoeff_X _
  have hc₃ : constantCoeff (X (Sum.inr (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) = 0 :=
    constantCoeff_X _
  have h10 : (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have h20 : (X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have h30 : (X (Sum.inr (Sum.inr ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R) ≠ 0 :=
    nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have hχ1 := subst_coordSpecialize_X_self (O := R) (Sum.inl () : Unit ⊕ Unit ⊕ Unit)
  have hχ2 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inl ())) (by simp)
  have hχ3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  set χ' := coordSpecialize (O := R) (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)
  have hχ' : HasSubst χ' := hasSubst_coordSpecialize _
  have hχ'2 := subst_coordSpecialize_X_self (O := R) (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)
  have hχ'3 := subst_coordSpecialize_X_of_ne (O := R)
    (i := (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)) (j := Sum.inr (Sum.inr ())) (by simp)
  set F₁₂ := subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
    (X (Sum.inr (Sum.inl ())))) (formalAdd Universal.curve)
  set F₂₃ := subst (pairSubstitution
    (X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) R)
    (X (Sum.inr (Sum.inr ())))) (formalAdd Universal.curve)
  have hF₁₂c : constantCoeff F₁₂ = 0 :=
    constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _)
  have hF₂₃c : constantCoeff F₂₃ = 0 :=
    constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _)
  have hχF₁₂ : subst χ F₁₂ = PowerSeries.X :=
    subst_subst_pair_formalAdd_eq_X Universal.curve hχ hc₁ hc₂ hχ1 hχ2
  have hχF₂₃ : subst χ F₂₃ = 0 :=
    subst_subst_pair_formalAdd_eq_zero Universal.curve hχ hc₂ hc₃ hχ2 hχ3
  have hF₁₂0 : F₁₂ ≠ 0 := subst_pair_formalAdd_ne_zero Universal.curve hχ hc₁ hc₂ hχ1 hχ2
  have hF₂₃0 : F₂₃ ≠ 0 := subst_pair_formalAdd_ne_zero Universal.curve hχ' hc₂ hc₃ hχ'2 hχ'3
  have hLc := constantCoeff_subst_eq_zero (hasSubst_pair hF₁₂c hc₃)
    (by rintro (j | j) <;> simp [hF₁₂c]) (constantCoeff_formalAdd Universal.curve)
  have hRc := constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hF₂₃c)
    (by rintro (j | j) <;> simp [hF₂₃c]) (constantCoeff_formalAdd Universal.curve)
  have hL0 := subst_pair_formalAdd_ne_zero Universal.curve hχ hF₁₂c hc₃ hχF₁₂ hχ3
  have hR0 := subst_pair_formalAdd_ne_zero Universal.curve hχ hc₁ hF₂₃c hχ1 hχF₂₃
  have e₁₂ := thetaPoint_add_of_subst_separates Universal.curve (KK := KK) hΔ hχ hc₁ hc₂ h10 h20
    hχ1 hχ2 hF₁₂c hF₁₂0
  have e₂₃ := thetaPoint_add_of_subst_separates Universal.curve (KK := KK) hΔ hχ' hc₂ hc₃ h20 h30
    hχ'2 hχ'3 hF₂₃c hF₂₃0
  have eL := thetaPoint_add_of_subst_separates Universal.curve (KK := KK) hΔ hχ hF₁₂c hc₃ hF₁₂0
    h30 hχF₁₂ hχ3 hLc hL0
  have eR := thetaPoint_add_of_subst_separates Universal.curve (KK := KK) hΔ hχ hc₁ hF₂₃c h10
    hF₂₃0 hχ1 hχF₂₃ hRc hR0
  have hpts : Universal.curve.thetaPoint hΔ hLc hL0 = Universal.curve.thetaPoint hΔ hRc hR0 := by
    rw [← eL, ← e₁₂, ← eR, ← e₂₃, add_assoc]
  exact thetaPoint_inj Universal.curve hΔ hLc hRc hL0 hR0 hpts
omit [IsDomain O] in
theorem formalAdd_assoc :
    subst (pairSubstitution
        (subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
          (X (Sum.inr (Sum.inl ())))) (formalAdd W))
        (X (Sum.inr (Sum.inr ()))))
      (formalAdd W) =
    subst (pairSubstitution (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O)
        (subst (pairSubstitution (X (Sum.inr (Sum.inl ()))) (X (Sum.inr (Sum.inr ()))))
          (formalAdd W)))
      (formalAdd W) := by
  have h := congrArg (MvPowerSeries.map W.specialize) assoc_formalAdd_universal
  rw [MvPowerSeries.map_subst (hasSubst_pair
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _)) (constantCoeff_X _)),
    MvPowerSeries.map_subst (hasSubst_pair (constantCoeff_X _)
      (constantCoeff_subst_pair_formalAdd Universal.curve (constantCoeff_X _)
        (constantCoeff_X _))),
    ← map_formalAdd] at h
  refine .trans ?_ (.trans h ?_)
  all_goals
    congr 1
    · funext i
      rcases i with u | u <;> simp [map_subst_pair_X_formalAdd, map_specialize]
    · simp [map_specialize]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.PairEval
section
section
open PowerSeries MvPowerSeries
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] (W : WeierstrassCurve O)
omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] [IsLinearTopology O O] in
private theorem pair_mem {I : Ideal O} {k : ℕ} {t₁ t₂ : O} (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) :
    ∀ i, (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) i ∈ I ^ k := by
  rintro (_ | _) <;> [exact hk₁; exact hk₂]
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
private theorem continuous_ringHomId : Continuous (RingHom.id O) := by simpa using continuous_id
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
private theorem hasEval_pair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) :=
  MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by rintro (_ | _) <;> assumption
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
private theorem hasEval_of_mem_pow {I : Ideal O} (hI : IsAdic I) {k : ℕ} (hk : k ≠ 0) {t : O}
    (ht : t ∈ I ^ k) : PowerSeries.HasEval t :=
  hI.isTopologicallyNilpotent_of_mem (Ideal.pow_le_self hk ht)
private noncomputable def evalPair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : MvPowerSeries (Unit ⊕ Unit) O →+* O :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id O) continuous_ringHomId (hasEval_pair h₁ h₂)
private theorem coe_evalPair {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    ⇑(evalPair h₁ h₂) = MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) :=
  MvPowerSeries.coe_eval₂Hom (φ := RingHom.id O) _ (hasEval_pair h₁ h₂)
noncomputable def formalSlopeEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalSlope
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalSlopeEval_def (t₁ t₂ : O) :
    W.formalSlopeEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalSlope := (rfl)
noncomputable def formalInterceptEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalIntercept
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalInterceptEval_def (t₁ t₂ : O) :
    W.formalInterceptEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalIntercept := (rfl)
noncomputable def formalThirdRootEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalThirdRoot
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalThirdRootEval_def (t₁ t₂ : O) :
    W.formalThirdRootEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalThirdRoot := (rfl)
noncomputable def formalAddEval (t₁ t₂ : O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.formalAdd
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalAddEval_def (t₁ t₂ : O) :
    W.formalAddEval t₁ t₂ =
      MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        W.formalAdd := (rfl)
open MvPowerSeries.WithPiTopology in
theorem hasEval_formalAddEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : PowerSeries.HasEval (W.formalAddEval t₁ t₂) := by
  have hnil := isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_formalAdd W)
  have h := IsTopologicallyNilpotent.map (φ := MvPowerSeries.aeval (hasEval_pair h₁ h₂))
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂)) hnil
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h
theorem formalSlopeEval_mul_sub {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalSlopeEval t₁ t₂ * (t₂ - t₁) = W.formalWEval t₂ - W.formalWEval t₁ := by
  have h := congrArg (evalPair h₁ h₂) W.formalSlope_mul_X_add
  simp only [map_mul, map_add] at h
  have h' : W.formalSlopeEval t₁ t₂ * t₂ + W.formalWEval t₁ =
      W.formalSlopeEval t₁ t₂ * t₁ + W.formalWEval t₂ := by
    simpa [formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl, Sum.elim_inr,
      PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
      MvPowerSeries.eval₂_X] using h
  linear_combination h'
theorem formalInterceptEval_eq {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₁ - W.formalSlopeEval t₁ t₂ * t₁ := by
  have h := congrArg (evalPair h₁ h₂) W.formalIntercept_def
  rw [map_sub, map_mul] at h
  simpa [formalInterceptEval, formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl,
    Sum.elim_inr, PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
    MvPowerSeries.eval₂_X] using h
theorem formalInterceptEval_eq_inr {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalInterceptEval t₁ t₂ = W.formalWEval t₂ - W.formalSlopeEval t₁ t₂ * t₂ := by
  have h := congrArg (evalPair h₁ h₂) W.formalIntercept_eq_inr
  rw [map_sub, map_mul] at h
  simpa [formalInterceptEval, formalSlopeEval, W.formalWEval_def, coe_evalPair, Sum.elim_inl,
    Sum.elim_inr, PowerSeries.eval₂_id_toMvPowerSeries (hasEval_pair h₁ h₂),
    MvPowerSeries.eval₂_X] using h
theorem formalSlopeEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalSlopeEval t₁ t₂ ∈ I ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact MvPowerSeries.eval₂_mem_pow (φ := RingHom.id O) continuous_ringHomId
      (hasEval_pair (hasEval_of_mem_pow hI hk hk₁) (hasEval_of_mem_pow hI hk hk₂)) hI
      (pair_mem hk₁ hk₂) W.formalSlope (by simp)
theorem formalThirdRootEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalThirdRootEval t₁ t₂ ∈ I ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact MvPowerSeries.eval₂_mem_pow (φ := RingHom.id O) continuous_ringHomId
      (hasEval_pair (hasEval_of_mem_pow hI hk hk₁) (hasEval_of_mem_pow hI hk hk₂)) hI
      (pair_mem hk₁ hk₂) W.formalThirdRoot (by simp)
theorem formalThirdRootEval_relation {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    (1 + W.a₂ * W.formalSlopeEval t₁ t₂ + W.a₄ * W.formalSlopeEval t₁ t₂ ^ 2 +
        W.a₆ * W.formalSlopeEval t₁ t₂ ^ 3) *
      (W.formalThirdRootEval t₁ t₂ + t₁ + t₂) =
      -(W.a₁ * W.formalSlopeEval t₁ t₂ + W.a₂ * W.formalInterceptEval t₁ t₂ +
        W.a₃ * W.formalSlopeEval t₁ t₂ ^ 2 +
        2 * W.a₄ * W.formalSlopeEval t₁ t₂ * W.formalInterceptEval t₁ t₂ +
        3 * W.a₆ * W.formalSlopeEval t₁ t₂ ^ 2 * W.formalInterceptEval t₁ t₂) := by
  have hT := congrArg (evalPair h₁ h₂) W.formalThirdRoot_def
  have hD := congrArg (evalPair h₁ h₂) (MvPowerSeries.mul_invOfUnit
    (1 + MvPowerSeries.C W.a₂ * W.formalSlope + MvPowerSeries.C W.a₄ * W.formalSlope ^ 2 +
      MvPowerSeries.C W.a₆ * W.formalSlope ^ 3) 1 (by simp))
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, coe_evalPair,
    MvPowerSeries.eval₂_X, MvPowerSeries.eval₂_C, RingHom.id_apply, Sum.elim_inl,
    Sum.elim_inr] at hT hD
  simp only [← W.formalSlopeEval_def, ← W.formalInterceptEval_def,
    ← W.formalThirdRootEval_def] at hT hD
  set L := W.formalSlopeEval t₁ t₂
  set N := W.formalInterceptEval t₁ t₂
  set T := W.formalThirdRootEval t₁ t₂
  set d := MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
    (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.formalSlope +
      MvPowerSeries.C W.a₄ * W.formalSlope ^ 2 + MvPowerSeries.C W.a₆ * W.formalSlope ^ 3) 1)
  clear_value L N T d
  linear_combination (1 + W.a₂ * L + W.a₄ * L ^ 2 + W.a₆ * L ^ 3) * hT -
    (W.a₁ * L + W.a₂ * N + W.a₃ * L ^ 2 + 2 * W.a₄ * L * N + 3 * W.a₆ * L ^ 2 * N) * hD
open MvPowerSeries.WithPiTopology in
theorem hasEval_formalThirdRootEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : PowerSeries.HasEval (W.formalThirdRootEval t₁ t₂) := by
  have hnil := isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_formalThirdRoot W)
  have h := IsTopologicallyNilpotent.map (φ := MvPowerSeries.aeval (hasEval_pair h₁ h₂))
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂)) hnil
  simpa [formalThirdRootEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h
private theorem hasEval_aeval_formalThirdRoot {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    PowerSeries.HasEval (MvPowerSeries.aeval (hasEval_pair h₁ h₂) W.formalThirdRoot) := by
  simpa [formalThirdRootEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using
    W.hasEval_formalThirdRootEval h₁ h₂
theorem formalWEval_formalThirdRootEval {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalWEval (W.formalThirdRootEval t₁ t₂) =
      W.formalSlopeEval t₁ t₂ * W.formalThirdRootEval t₁ t₂ + W.formalInterceptEval t₁ t₂ := by
  have h := MvPowerSeries.aeval_subst W.hasSubst_formalThirdRoot
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂))
    (PowerSeries.hasEval (W.hasEval_aeval_formalThirdRoot h₁ h₂)) W.formalW
  rw [W.subst_formalThirdRoot_formalW, map_add, map_mul] at h
  simpa [W.formalWEval_def, formalSlopeEval, formalInterceptEval, ← W.formalThirdRootEval_def,
    MvPowerSeries.coe_aeval, PowerSeries.eval₂] using h.symm
theorem formalThirdRootEval_ne_zero {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂)
    (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁) :
    W.formalThirdRootEval t₁ t₂ ≠ 0 := by
  intro h
  have hT := W.hasEval_formalThirdRootEval h₁ h₂
  have honl := W.formalWEval_formalThirdRootEval h₁ h₂
  rw [h, mul_zero, zero_add, W.formalWEval_eq_pow_mul_formalUEval (h ▸ hT)] at honl
  rw [zero_pow (by norm_num), zero_mul] at honl
  refine hx ?_
  have hnu : W.formalInterceptEval t₁ t₂ * (t₂ - t₁) =
      t₂ * W.formalWEval t₁ - t₁ * W.formalWEval t₂ := by
    linear_combination t₂ * W.formalInterceptEval_eq h₁ h₂ -
      t₁ * W.formalInterceptEval_eq_inr h₁ h₂
  rw [← honl, zero_mul] at hnu
  linear_combination hnu
theorem formalAddEval_eq {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) :
    W.formalAddEval t₁ t₂ = W.formalInverseEval (W.formalThirdRootEval t₁ t₂) := by
  have h := MvPowerSeries.aeval_subst W.hasSubst_formalThirdRoot
    (MvPowerSeries.continuous_aeval (hasEval_pair h₁ h₂))
    (PowerSeries.hasEval (W.hasEval_aeval_formalThirdRoot h₁ h₂)) W.formalInverse
  rw [← W.formalAdd_def] at h
  simpa [formalAddEval, W.formalInverseEval_def, MvPowerSeries.coe_aeval, PowerSeries.eval₂,
    ← W.formalThirdRootEval_def] using h
@[simp]
theorem formalAddEval_formalInverseEval {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval t (W.formalInverseEval t) = 0 := by
  have hid : (algebraMap O O) = RingHom.id O := rfl
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        (Sum.elim MvPowerSeries.X (fun _ ↦ formalInverse W) s)) =
      Sum.elim (fun _ ↦ t) fun _ ↦ W.formalInverseEval t := by
    funext s
    rcases s with _ | _ <;> simp [W.formalInverseEval_def, PowerSeries.eval₂]
  have hpair : MvPowerSeries.HasEval
      (fun s : Unit ⊕ Unit ↦ MvPowerSeries.aeval (PowerSeries.hasEval ht)
        (Sum.elim MvPowerSeries.X (fun _ ↦ formalInverse W) s)) := by
    simp only [MvPowerSeries.coe_aeval, hid, hfam]
    exact hasEval_pair ht (W.hasEval_formalInverseEval ht)
  have h := MvPowerSeries.aeval_subst W.hasSubst_invPair
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hpair W.formalAdd
  rw [W.subst_invPair_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, hid, hfam, map_zero] using h.symm
theorem formalAddEval_sub_add_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) :
    W.formalAddEval t₁ t₂ - (t₁ + t₂) ∈ I ^ (2 * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h₁ : PowerSeries.HasEval t₁ := hasEval_of_mem_pow hI hk hk₁
  have h₂ : PowerSeries.HasEval t₂ := hasEval_of_mem_pow hI hk hk₂
  have heval : MvPowerSeries.eval₂ (RingHom.id O) (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
      (W.formalAdd - MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ())) =
      W.formalAddEval t₁ t₂ - (t₁ + t₂) := by
    rw [← coe_evalPair h₁ h₂, map_sub, map_sub]
    simp [coe_evalPair, formalAddEval, MvPowerSeries.eval₂_X, Sum.elim_inl, Sum.elim_inr, sub_sub]
  rw [← heval]
  exact MvPowerSeries.eval₂_mem_pow_mul (φ := RingHom.id O) continuous_ringHomId
    (hasEval_pair h₁ h₂) hI (pair_mem hk₁ hk₂) _
    (fun d hd ↦ W.coeff_formalAdd_sub_eq_zero_of_degree_lt hd)
theorem formalAddEval_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t₁ t₂ : O}
    (hk₁ : t₁ ∈ I ^ k) (hk₂ : t₂ ∈ I ^ k) : W.formalAddEval t₁ t₂ ∈ I ^ k := by
  have hle : I ^ (2 * k) ≤ I ^ k := Ideal.pow_le_pow_right (by omega)
  have := Ideal.add_mem _ (hle (W.formalAddEval_sub_add_mem hI hk₁ hk₂))
    (Ideal.add_mem _ hk₁ hk₂)
  simpa using this
theorem formalAddEval_comm {t₁ t₂ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) : W.formalAddEval t₁ t₂ = W.formalAddEval t₂ t₁ := by
  have h := congrArg (MvPowerSeries.aeval (hasEval_pair h₁ h₂)) (rename_swap_formalAdd W)
  rw [MvPowerSeries.aeval_rename Sum.swap
    (b := Sum.elim (fun _ ↦ t₂) (fun _ ↦ t₁)) (hasEval_pair h₁ h₂)
    (by rintro (_ | _) <;> rfl)] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self] using h.symm
theorem formalAddEval_assoc {t₁ t₂ t₃ : O} (h₁ : PowerSeries.HasEval t₁)
    (h₂ : PowerSeries.HasEval t₂) (h₃ : PowerSeries.HasEval t₃) :
    W.formalAddEval (W.formalAddEval t₁ t₂) t₃ =
      W.formalAddEval t₁ (W.formalAddEval t₂ t₃) := by
  have h₁₂ := W.hasEval_formalAddEval h₁ h₂
  have h₂₃ := W.hasEval_formalAddEval h₂ h₃
  have ht : MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) (Sum.elim (fun _ ↦ t₂) fun _ ↦ t₃) :
      Unit ⊕ Unit ⊕ Unit → O) :=
    MvPowerSeries.hasEval_of_finite_of_isTopologicallyNilpotent <| by
      rintro (_ | _ | _) <;> assumption
  set T := (Sum.elim (fun _ ↦ t₁) (Sum.elim (fun _ ↦ t₂) fun _ ↦ t₃) :
    Unit ⊕ Unit ⊕ Unit → O) with hT
  have hstep {q₁ q₂ : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O} {u v : O}
      (hq₁ : MvPowerSeries.constantCoeff q₁ = 0)
      (hq₂ : MvPowerSeries.constantCoeff q₂ = 0)
      (hu : MvPowerSeries.eval₂ (RingHom.id O) T q₁ = u)
      (hv : MvPowerSeries.eval₂ (RingHom.id O) T q₂ = v)
      (hu' : PowerSeries.HasEval u) (hv' : PowerSeries.HasEval v) :
      MvPowerSeries.eval₂ (RingHom.id O) T (MvPowerSeries.subst
        (pairSubstitution q₁ q₂) W.formalAdd) =
        W.formalAddEval u v := by
    have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) T
          ((pairSubstitution q₁ q₂) s)) =
        Sum.elim (fun _ ↦ u) fun _ ↦ v := by
      funext s
      rcases s with _ | _ <;> simp [hu, hv]
    have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦ MvPowerSeries.aeval ht
        ((pairSubstitution q₁ q₂) s) := by
      simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
      exact hasEval_pair hu' hv'
    have h := MvPowerSeries.aeval_subst (MvPowerSeries.hasSubst_pair hq₁ hq₂)
      (MvPowerSeries.continuous_aeval ht) hev W.formalAdd
    simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam] using h
  have hX (s : Unit ⊕ Unit ⊕ Unit) :
      MvPowerSeries.constantCoeff (MvPowerSeries.X s : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have hL := hstep (q₁ := MvPowerSeries.subst (Sum.elim
      (fun _ ↦ (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inl ()))) :
        Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) W.formalAdd)
    (q₂ := MvPowerSeries.X (Sum.inr (Sum.inr ())))
    (constantCoeff_subst_pair_formalAdd W (hX _) (hX _)) (hX _)
    (hstep (hX _) (hX _) (by simp [hT]) (by simp [hT]) h₁ h₂) (by simp [hT]) h₁₂ h₃
  have hR := hstep (q₁ := MvPowerSeries.X (Sum.inl ()))
    (q₂ := MvPowerSeries.subst (Sum.elim
      (fun _ ↦ (MvPowerSeries.X (Sum.inr (Sum.inl ())) : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))) :
        Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit ⊕ Unit) O) W.formalAdd)
    (hX _) (constantCoeff_subst_pair_formalAdd W (hX _) (hX _))
    (by simp [hT]) (hstep (hX _) (hX _) (by simp [hT]) (by simp [hT]) h₂ h₃) h₁ h₂₃
  rw [← hL, ← hR]
  exact congrArg _ (formalAdd_assoc W)
@[simp]
theorem formalAddEval_zero_right {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval t 0 = t := by
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit O) s)) =
      Sum.elim (fun _ ↦ t) fun _ ↦ (0 : O) := by
    funext s
    rcases s with _ | _
    · simp
    · simp
  have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦
      MvPowerSeries.aeval (PowerSeries.hasEval ht)
        ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) s) := by
    simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
    exact hasEval_pair ht IsTopologicallyNilpotent.zero
  have h := MvPowerSeries.aeval_subst
    (MvPowerSeries.hasSubst_pair (q₁ := MvPowerSeries.X ()) (q₂ := 0) (by simp) (by simp))
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hev W.formalAdd
  rw [W.subst_unitR_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam,
    PowerSeries.X, MvPowerSeries.eval₂_X] using h.symm
@[simp]
theorem formalAddEval_zero_left {t : O} (ht : PowerSeries.HasEval t) :
    W.formalAddEval 0 t = t := by
  have hfam : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.eval₂ (RingHom.id O) (fun _ : Unit ↦ t)
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X :
          Unit ⊕ Unit → MvPowerSeries Unit O) s)) =
      Sum.elim (fun _ ↦ (0 : O)) fun _ ↦ t := by
    funext s
    rcases s with _ | _
    · simp
    · simp
  have hev : MvPowerSeries.HasEval fun s : Unit ⊕ Unit ↦
      MvPowerSeries.aeval (PowerSeries.hasEval ht)
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O) s) := by
    simp only [MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam]
    exact hasEval_pair IsTopologicallyNilpotent.zero ht
  have h := MvPowerSeries.aeval_subst
    (MvPowerSeries.hasSubst_pair (q₁ := 0) (q₂ := MvPowerSeries.X ()) (by simp) (by simp))
    (MvPowerSeries.continuous_aeval (PowerSeries.hasEval ht)) hev W.formalAdd
  rw [W.subst_unitL_formalAdd] at h
  simpa [formalAddEval, MvPowerSeries.coe_aeval, Algebra.algebraMap_self, hfam,
    PowerSeries.X, MvPowerSeries.eval₂_X] using h.symm
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.AdicPoint
section
section
open PowerSeries
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
structure FormalGroupPoint (W : WeierstrassCurve O) (I : Ideal O) where
  val : O
  property : val ∈ I
namespace FormalGroupPoint
omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] [IsLinearTopology O O] in
theorem ext {W : WeierstrassCurve O} {I : Ideal O} {a b : FormalGroupPoint W I}
    (h : a.val = b.val) : a = b := by
  cases a with
  | mk x hx =>
    cases b with
    | mk y hy =>
      change x = y at h
      subst y
      rfl
variable {W : WeierstrassCurve O} {I : Ideal O}
instance : CoeOut (FormalGroupPoint W I) O := ⟨val⟩
omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] [IsLinearTopology O O] in
@[simp]
theorem coe_mk (t : O) (ht : t ∈ I) : ((⟨t, ht⟩ : FormalGroupPoint W I) : O) = t := rfl
omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] [IsLinearTopology O O] in
@[simp]
theorem coe_inj {P Q : FormalGroupPoint W I} : (P : O) = Q ↔ P = Q := by
  constructor
  · exact fun h ↦ FormalGroupPoint.ext h
  · exact fun h ↦ congrArg val h
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem hasEval [Fact (IsAdic I)] (P : FormalGroupPoint W I) : PowerSeries.HasEval (P : O) :=
  (Fact.out : IsAdic I).isTopologicallyNilpotent_of_mem P.property
instance : Zero (FormalGroupPoint W I) := ⟨⟨0, I.zero_mem⟩⟩
omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] [IsLinearTopology O O] in
@[simp]
theorem coe_zero : (((0 : FormalGroupPoint W I) : O)) = 0 := rfl
noncomputable instance [Fact (IsAdic I)] : Add (FormalGroupPoint W I) :=
  ⟨fun P Q ↦ ⟨W.formalAddEval P Q, by
    simpa using W.formalAddEval_mem (I := I) (Fact.out : IsAdic I) (k := 1)
      (by simpa using P.property) (by simpa using Q.property)⟩⟩
@[simp]
theorem coe_add [Fact (IsAdic I)] (P Q : FormalGroupPoint W I) :
    ((P + Q : FormalGroupPoint W I) : O) = W.formalAddEval P Q := (rfl)
noncomputable instance [Fact (IsAdic I)] : Neg (FormalGroupPoint W I) :=
  ⟨fun P ↦ ⟨W.formalInverseEval P, by
    simpa using W.formalInverseEval_mem (I := I) (k := 1) P.hasEval
      (by simpa using P.property)⟩⟩
@[simp]
theorem coe_neg [Fact (IsAdic I)] (P : FormalGroupPoint W I) :
    ((-P : FormalGroupPoint W I) : O) = W.formalInverseEval P := (rfl)
omit [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] [IsLinearTopology O O] in
private theorem eqOfCoe {P Q : FormalGroupPoint W I} (h : (P : O) = Q) : P = Q :=
  FormalGroupPoint.ext h
noncomputable instance instAddCommGroup [Fact (IsAdic I)] :
    AddCommGroup (FormalGroupPoint W I) :=
  { AddGroup.ofLeftAxioms (fun P Q S ↦ by
        apply eqOfCoe
        simpa only [coe_add] using W.formalAddEval_assoc P.hasEval Q.hasEval S.hasEval)
      (fun P ↦ by
        apply eqOfCoe
        simpa only [coe_add, coe_zero] using W.formalAddEval_zero_left P.hasEval)
      (fun P ↦ by
        apply eqOfCoe
        simp only [coe_add, coe_neg, coe_zero]
        exact (W.formalAddEval_comm (-P).hasEval P.hasEval).trans
          (W.formalAddEval_formalInverseEval P.hasEval)) with add_comm := fun P Q ↦ eqOfCoe (W.formalAddEval_comm P.hasEval Q.hasEval) }
end FormalGroupPoint
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Basic
section
section
open PowerSeries
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
  {K : Type*} [Field K] [Algebra O K]
variable (W : WeierstrassCurve O)
theorem equation_formalPoint {t : O} (ht : PowerSeries.HasEval t)
    (hw : algebraMap O K (W.formalWEval t) ≠ 0) : (W.baseChange K).toAffine.Equation
      (algebraMap O K t / algebraMap O K (W.formalWEval t))
      (-(algebraMap O K (W.formalWEval t))⁻¹) := by
  have hkey := congrArg (algebraMap O K) (W.formalWEval_wEquation ht)
  rw [wEquationRHS_def] at hkey
  simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at hkey
  rw [WeierstrassCurve.Affine.equation_iff']
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  field_simp
  linear_combination hkey
variable [(W.baseChange K).IsElliptic]
variable [FaithfulSMul O K]
open scoped Classical in
noncomputable def formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    (W.baseChange K).toAffine.Point :=
  if h0 : t = 0 then 0
  else
    have hT : algebraMap O K t ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0
    .mk (W.equation_formalPoint (K := K) (hI.isTopologicallyNilpotent_of_mem ht)
      (W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem ht) hT))
open scoped Classical in
@[simp]
theorem formalPoint_of_param_eq_zero {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I)
    (h0 : t = 0) :
    W.formalPoint (K := K) hI ht = 0 := by
  simp [formalPoint, h0]
open scoped Classical in
theorem formalPoint_of_param_ne_zero {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I)
    (h0 : t ≠ 0) :
    W.formalPoint (K := K) hI ht =
      .mk (W.equation_formalPoint (K := K) (hI.isTopologicallyNilpotent_of_mem ht)
        (W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem ht)
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0))) := by
  simp [formalPoint, h0]
open scoped Classical in
@[simp]
theorem xCoord_formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) (h0 : t ≠ 0) :
    (W.formalPoint (K := K) hI ht).xCoord =
      algebraMap O K t / algebraMap O K (W.formalWEval t) := by
  rw [W.formalPoint_of_param_ne_zero hI ht h0]
  exact Affine.Point.xCoord_some _
open scoped Classical in
@[simp]
theorem yCoord_formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) (h0 : t ≠ 0) :
    (W.formalPoint (K := K) hI ht).yCoord = -(algebraMap O K (W.formalWEval t))⁻¹ := by
  rw [W.formalPoint_of_param_ne_zero hI ht h0]
  exact Affine.Point.yCoord_some _
theorem xCoord_formalPoint_mul_eq_one {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I)
    (ht0 : t ≠ 0) :
    (W.formalPoint (K := K) hI ht).xCoord * algebraMap O K (t ^ 2 * W.formalUEval t) = 1 := by
  rw [W.xCoord_formalPoint hI ht ht0]
  have hinj := FaithfulSMul.algebraMap_injective O K
  have hT : algebraMap O K t ≠ 0 := (map_ne_zero_iff _ hinj).mpr ht0
  have hU : algebraMap O K (W.formalUEval t) ≠ 0 :=
    ((W.isUnit_formalUEval (hI.isTopologicallyNilpotent_of_mem ht)).map (algebraMap O K)).ne_zero
  rw [W.formalWEval_eq_pow_mul_formalUEval (hI.isTopologicallyNilpotent_of_mem ht)]
  push_cast [map_mul, map_pow]
  field_simp
theorem yCoord_formalPoint_mul_eq_neg_one {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I)
    (ht0 : t ≠ 0) :
    (W.formalPoint (K := K) hI ht).yCoord * algebraMap O K (t ^ 3 * W.formalUEval t) = -1 := by
  rw [W.yCoord_formalPoint hI ht ht0]
  have hinj := FaithfulSMul.algebraMap_injective O K
  have hT : algebraMap O K t ≠ 0 := (map_ne_zero_iff _ hinj).mpr ht0
  have hU : algebraMap O K (W.formalUEval t) ≠ 0 :=
    ((W.isUnit_formalUEval (hI.isTopologicallyNilpotent_of_mem ht)).map (algebraMap O K)).ne_zero
  rw [W.formalWEval_eq_pow_mul_formalUEval (hI.isTopologicallyNilpotent_of_mem ht)]
  push_cast [map_mul, map_pow]
  field_simp
open scoped Classical in
@[simp]
theorem neg_xCoord_div_yCoord_formalPoint {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    -(W.formalPoint (K := K) hI ht).xCoord / (W.formalPoint (K := K) hI ht).yCoord =
      algebraMap O K t := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · rw [W.xCoord_formalPoint hI ht h0, W.yCoord_formalPoint hI ht h0]
    have hw := W.algebraMap_formalWEval_ne_zero (S := K) (hI.isTopologicallyNilpotent_of_mem ht)
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0)
    field_simp
open scoped Classical in
@[simp]
theorem formalPoint_eq_zero_iff {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    W.formalPoint (K := K) hI ht = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, W.formalPoint_of_param_eq_zero hI ht⟩
  have hrec := W.neg_xCoord_div_yCoord_formalPoint (K := K) hI ht
  rw [h] at hrec
  simp at hrec
  exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mp hrec.symm
open scoped Classical in
theorem formalPoint_injective {I : Ideal O} (hI : IsAdic I) :
    Function.Injective fun t : I ↦ W.formalPoint (K := K) hI t.property := by
  intro t₁ t₂ h
  refine Subtype.ext (FaithfulSMul.algebraMap_injective O K ?_)
  rw [← W.neg_xCoord_div_yCoord_formalPoint (K := K) hI t₁.property,
    ← W.neg_xCoord_div_yCoord_formalPoint (K := K) hI t₂.property]
  exact congrArg (fun P ↦ -P.xCoord / P.yCoord) h
open scoped Classical in
theorem formalPoint_eq_some {I : Ideal O} (hI : IsAdic I) {t s : O} (ht : t ∈ I) (hs : s ∈ I)
    {x y : K} (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (hxt : algebraMap O K t * y = -x) (hys : algebraMap O K s * y = -1) :
    W.formalPoint (K := K) hI ht = .some x y hns := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hys
  have hT : algebraMap O K t = -(x / y) := by field_simp; linear_combination hxt
  have hS : algebraMap O K s = -y⁻¹ := by field_simp; linear_combination hys
  have hkey : s = W.formalWEval t := by
    refine W.eq_formalWEval_of_wEquation hI ht hs (FaithfulSMul.algebraMap_injective O K ?_)
    rw [W.algebraMap_wEquationRHS (B := K) t s, hT, hS]
    exact W.wEquation_of_equation hns.left hy
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [W.formalWEval_zero] at hkey
    rw [hkey] at hys
    simp at hys
  refine Affine.Point.eq_of_coords (fun h ↦ ht0 ((W.formalPoint_eq_zero_iff hI ht).mp h))
    (by simp) ?_ ?_
  · rw [W.xCoord_formalPoint hI ht ht0, ← hkey, hS, hT, Affine.Point.xCoord_some]
    field_simp
  · rw [W.yCoord_formalPoint hI ht ht0, ← hkey, hS, Affine.Point.yCoord_some]
    field_simp
open scoped Classical in
@[simp]
theorem formalPoint_formalInverseEval {I : Ideal O} (hI : IsAdic I) {t : O} (ht : t ∈ I) :
    W.formalPoint (K := K) hI (pow_one I ▸ W.formalInverseEval_mem
        (hI.isTopologicallyNilpotent_of_mem ht) (k := 1) ((pow_one I).symm ▸ ht)) =
      -W.formalPoint (K := K) hI ht := by
  have hE : PowerSeries.HasEval t := hI.isTopologicallyNilpotent_of_mem ht
  by_cases h0 : t = 0
  · subst h0
    rw [W.formalPoint_of_param_eq_zero hI ht rfl, neg_zero,
      W.formalPoint_of_param_eq_zero hI _ (by simp [W.formalInverseEval_eq hE])]
  have hV0 : W.formalInverseEval t ≠ 0 := W.formalInverseEval_ne_zero hE h0
  have hVmem : W.formalInverseEval t ∈ I := by
    simpa using W.formalInverseEval_mem (I := I) (k := 1) hE (by simpa using ht)
  have hWt : algebraMap O K (W.formalWEval t) ≠ 0 := W.algebraMap_formalWEval_ne_zero hE
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr h0)
  rw [W.formalPoint_of_param_ne_zero hI hVmem hV0,
    W.formalPoint_of_param_ne_zero hI ht h0]
  simp only [Affine.Point.mk, Affine.Point.neg_some, Affine.Point.some.injEq, Affine.negY]
  refine ⟨W.algebraMap_formalInverseEval_div_algebraMap_formalWEval_formalInverseEval hE, ?_⟩
  have hy := W.neg_one_div_algebraMap_formalWEval_formalInverseEval (K := K) hE
  rw [neg_div, one_div] at hy
  rw [hy]
  field_simp
@[simp]
theorem xRep_formalPoint_eq_iff (K : Type*) [Field K] [Algebra O K]
    [(W.baseChange K).IsElliptic] [FaithfulSMul O K] {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) :
    (W.formalPoint (K := K) hI h₂).xRep = (W.formalPoint (K := K) hI h₁).xRep ↔
      t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁ := by
  have hιmem : W.formalInverseEval t₁ ∈ I := by
    simpa using W.formalInverseEval_mem (I := I) (k := 1)
      (hI.isTopologicallyNilpotent_of_mem h₁) (by simpa using h₁)
  rw [Affine.Point.xRep_eq_xRep_iff]
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rcases hc with hc | hc
    · exact Or.inl (congrArg Subtype.val
        (W.formalPoint_injective (K := K) hI (a₁ := ⟨t₂, h₂⟩) (a₂ := ⟨t₁, h₁⟩) hc))
    · rw [← W.formalPoint_formalInverseEval hI h₁] at hc
      exact Or.inr (congrArg Subtype.val (W.formalPoint_injective (K := K) hI
        (a₁ := ⟨t₂, h₂⟩) (a₂ := ⟨W.formalInverseEval t₁, hιmem⟩) hc))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (W.formalPoint_formalInverseEval hI h₁)
theorem mul_formalWEval_eq_mul_formalWEval_iff (K : Type*) [Field K] [Algebra O K]
    [(W.baseChange K).IsElliptic] [FaithfulSMul O K] {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) :
    t₁ * W.formalWEval t₂ = t₂ * W.formalWEval t₁ ↔
      t₁ = 0 ∨ t₂ = 0 ∨ t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁ := by
  rcases eq_or_ne t₁ 0 with rfl | h₁0
  · simp [W.formalWEval_zero]
  rcases eq_or_ne t₂ 0 with rfl | h₂0
  · simp [W.formalWEval_zero]
  have hred : (t₁ = 0 ∨ t₂ = 0 ∨ t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁) ↔
      (t₂ = t₁ ∨ t₂ = W.formalInverseEval t₁) := by simp [h₁0, h₂0]
  have hnz : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  have hw₁ : algebraMap O K (W.formalWEval t₁) ≠ 0 :=
    W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem h₁) (hnz h₁0)
  have hw₂ : algebraMap O K (W.formalWEval t₂) ≠ 0 :=
    W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem h₂) (hnz h₂0)
  rw [hred, ← W.xRep_formalPoint_eq_iff K hI h₁ h₂,
    W.formalPoint_of_param_ne_zero hI h₂ h₂0, W.formalPoint_of_param_ne_zero hI h₁ h₁0]
  simp only [Affine.Point.mk, Affine.Point.xRep_some, Matrix.vecCons_inj, and_true]
  rw [div_eq_div_iff hw₂ hw₁, ← map_mul, ← map_mul,
    (FaithfulSMul.algebraMap_injective O K).eq_iff, eq_comm]
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Add
section
open Polynomial
section
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O] (W : WeierstrassCurve O)
variable {K : Type*} [Field K] [Algebra O K]
variable [(W.baseChange K).IsElliptic] [FaithfulSMul O K]
omit [FaithfulSMul O K] [(W.baseChange K).IsElliptic] in
private theorem some_formalThirdRootEval_eq_some_formalAddEval {I : Ideal O} (hI : IsAdic I)
    {t₁ t₂ : O} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (h₃ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalThirdRootEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂)))
      ((1 - (W.baseChange K).a₁ * algebraMap O K (W.formalThirdRootEval t₁ t₂) -
          (W.baseChange K).a₃ * algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂))) /
        algebraMap O K (W.formalWEval (W.formalThirdRootEval t₁ t₂))))
    (hnF : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalAddEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))
      (-1 / algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))) :
    Affine.Point.some _ _ h₃ = Affine.Point.some _ _ hnF := by
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  have hET : PowerSeries.HasEval (W.formalThirdRootEval t₁ t₂) :=
    W.hasEval_formalThirdRootEval hE₁ hE₂
  rw [Affine.Point.some.injEq, W.formalAddEval_eq hE₁ hE₂]
  exact ⟨(W.algebraMap_formalInverseEval_div_algebraMap_formalWEval_formalInverseEval hET).symm,
    (W.neg_one_div_algebraMap_formalWEval_formalInverseEval hET).symm⟩
omit [(W.baseChange K).IsElliptic] in
open scoped Classical in
private theorem some_add_some_formalAddEval_of_X_ne {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) (h₁0 : t₁ ≠ 0) (h₂0 : t₂ ≠ 0)
    (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁)
    (hn₁ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K t₁ / algebraMap O K (W.formalWEval t₁))
      (-1 / algebraMap O K (W.formalWEval t₁)))
    (hn₂ : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K t₂ / algebraMap O K (W.formalWEval t₂))
      (-1 / algebraMap O K (W.formalWEval t₂)))
    (hnF : (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K (W.formalAddEval t₁ t₂) /
        algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))
      (-1 / algebraMap O K (W.formalWEval (W.formalAddEval t₁ t₂)))) :
    Affine.Point.some _ _ hn₁ + Affine.Point.some _ _ hn₂ = Affine.Point.some _ _ hnF := by
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  have hne : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  have hwT0 := W.algebraMap_formalWEval_ne_zero (S := K)
    (W.hasEval_formalThirdRootEval hE₁ hE₂)
    (hne (W.formalThirdRootEval_ne_zero hE₁ hE₂ hx))
  have hq₁ := congrArg (algebraMap O K) (W.formalWEval_wEquation hE₁)
  have hq₂ := congrArg (algebraMap O K) (W.formalWEval_wEquation hE₂)
  have hslope := congrArg (algebraMap O K) (W.formalSlopeEval_mul_sub hE₁ hE₂)
  have hint := congrArg (algebraMap O K) (W.formalInterceptEval_eq hE₁ hE₂)
  have hrel := congrArg (algebraMap O K) (W.formalThirdRootEval_relation hE₁ hE₂)
  have hwT := congrArg (algebraMap O K) (W.formalWEval_formalThirdRootEval hE₁ hE₂)
  rw [wEquationRHS_def] at hq₁ hq₂
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one,
    map_ofNat] at hq₁ hq₂ hslope hint hrel hwT
  have : NonarchimedeanRing O := hI ▸ I.nonarchimedean
  have hA := ((W.isUnit_thirdRootDenom (hI.isTopologicallyNilpotent_of_mem (by
    simpa using W.formalSlopeEval_mem hI (k := 1) (by simpa using h₁)
      (by simpa using h₂)))).map (algebraMap O K)).ne_zero
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_one] at hA
  have hxK := hne (sub_ne_zero.2 hx)
  rw [map_sub, map_mul, map_mul] at hxK
  obtain ⟨h₃, hadd⟩ := chord_point_add (W.baseChange K) hq₁ hq₂ hslope hint hrel hwT hA
    (W.algebraMap_formalWEval_ne_zero hE₁ (hne h₁0))
    (W.algebraMap_formalWEval_ne_zero hE₂ (hne h₂0)) hwT0 hxK hn₁ hn₂
  exact hadd.trans (W.some_formalThirdRootEval_eq_some_formalAddEval hI h₁ h₂ h₃ hnF)
open scoped Classical in
@[simp]
theorem add_eq_formalPoint_formalAddEval_of_X_ne {I : Ideal O} (hI : IsAdic I) {t₁ t₂ : O}
    (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I) (hx : t₁ * W.formalWEval t₂ ≠ t₂ * W.formalWEval t₁) :
    W.formalPoint (K := K) hI h₁ + W.formalPoint (K := K) hI h₂ =
      W.formalPoint (K := K) hI (pow_one I ▸ W.formalAddEval_mem hI (k := 1)
        ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)) := by
  have h₁0 : t₁ ≠ 0 := by rintro rfl; simp at hx
  have h₂0 : t₂ ≠ 0 := by rintro rfl; simp at hx
  have hE₁ : PowerSeries.HasEval t₁ := hI.isTopologicallyNilpotent_of_mem h₁
  have hE₂ : PowerSeries.HasEval t₂ := hI.isTopologicallyNilpotent_of_mem h₂
  have hF0 : W.formalAddEval t₁ t₂ ≠ 0 :=
    (W.formalAddEval_eq hE₁ hE₂).trans_ne <| W.formalInverseEval_ne_zero
      (W.hasEval_formalThirdRootEval hE₁ hE₂) (W.formalThirdRootEval_ne_zero hE₁ hE₂ hx)
  have hF : W.formalAddEval t₁ t₂ ∈ I :=
    pow_one I ▸ W.formalAddEval_mem hI (k := 1) ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)
  have hne : ∀ {s : O}, s ≠ 0 → algebraMap O K s ≠ 0 := fun hs0 ↦ by simpa using hs0
  have hn : ∀ {s : O} (hs : s ∈ I), s ≠ 0 → (W.baseChange K).toAffine.Nonsingular
      (algebraMap O K s / algebraMap O K (W.formalWEval s))
      (-1 / algebraMap O K (W.formalWEval s)) := fun hs hs0 ↦ by
    simpa only [neg_div, one_div] using Affine.equation_iff_nonsingular.mp
      (W.equation_formalPoint (hI.isTopologicallyNilpotent_of_mem hs)
        (W.algebraMap_formalWEval_ne_zero (hI.isTopologicallyNilpotent_of_mem hs) (hne hs0)))
  rw [W.formalPoint_of_param_ne_zero hI h₁ h₁0, W.formalPoint_of_param_ne_zero hI h₂ h₂0,
    W.formalPoint_of_param_ne_zero hI _ hF0]
  simpa only [Affine.Point.mk, neg_div, one_div] using
    W.some_add_some_formalAddEval_of_X_ne hI h₁ h₂ h₁0 h₂0 hx (hn h₁ h₁0) (hn h₂ h₂0) (hn hF hF0)
open scoped Classical in
@[simp]
theorem add_eq_formalPoint_formalAddEval_of_ne_of_ne_formalInverseEval {I : Ideal O}
    (hI : IsAdic I) {t₁ t₂ : O} (h₁ : t₁ ∈ I) (h₂ : t₂ ∈ I)
    (hne : t₁ ≠ 0 → t₂ ≠ 0 → t₂ ≠ t₁)
    (hnι : t₁ ≠ 0 → t₂ ≠ 0 → t₂ ≠ W.formalInverseEval t₁) :
    W.formalPoint (K := K) hI h₁ + W.formalPoint (K := K) hI h₂ =
      W.formalPoint (K := K) hI (pow_one I ▸ W.formalAddEval_mem hI (k := 1)
        ((pow_one I).symm ▸ h₁) ((pow_one I).symm ▸ h₂)) := by
  rcases eq_or_ne t₁ 0 with rfl | h₁0
  · rw [W.formalPoint_of_param_eq_zero hI h₁ rfl, zero_add]
    congr 1
    exact (W.formalAddEval_zero_left (hI.isTopologicallyNilpotent_of_mem h₂)).symm
  rcases eq_or_ne t₂ 0 with rfl | h₂0
  · rw [W.formalPoint_of_param_eq_zero hI h₂ rfl, add_zero]
    congr 1
    exact (W.formalAddEval_zero_right (hI.isTopologicallyNilpotent_of_mem h₁)).symm
  exact W.add_eq_formalPoint_formalAddEval_of_X_ne hI h₁ h₂ fun hx ↦
    ((((W.mul_formalWEval_eq_mul_formalWEval_iff K hI h₁ h₂).mp hx).resolve_left h₁0).resolve_left
      h₂0).elim (hne h₁0 h₂0) (hnι h₁0 h₂0)
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom
section
section
namespace WeierstrassCurve
section PointMap
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
  {S : Type*} [Field S] [Algebra O S] [FaithfulSMul O S]
  (I : Ideal O) [Fact (IsAdic I)] (E : WeierstrassCurve O) [(E.baseChange S).IsElliptic]
private noncomputable def formalPointMap (P : FormalGroupPoint E I) :
    (E.baseChange S).toAffine.Point :=
  E.formalPoint (K := S) (Fact.out : IsAdic I) P.property
private theorem formalPointMap_injective :
    Function.Injective (formalPointMap (S := S) I E) := by
  intro P Q hPQ
  have hPQ' : E.formalPoint (K := S) (Fact.out : IsAdic I) P.property =
      E.formalPoint (K := S) (Fact.out : IsAdic I) Q.property := by
    simpa only [formalPointMap] using hPQ
  have hinj := E.formalPoint_injective (K := S) (Fact.out : IsAdic I)
  have heq := hinj (a₁ := (⟨P.val, P.property⟩ : I))
    (a₂ := (⟨Q.val, Q.property⟩ : I)) hPQ'
  exact FormalGroupPoint.ext (congrArg Subtype.val heq)
private theorem formalPointMap_neg (P : FormalGroupPoint E I) :
    formalPointMap (S := S) I E (-P) = -formalPointMap (S := S) I E P := by
  simp only [formalPointMap, FormalGroupPoint.coe_neg]
  exact E.formalPoint_formalInverseEval (Fact.out : IsAdic I) P.property
open Classical in
private theorem formalPointMap_add_of_ne (P Q : FormalGroupPoint E I)
    (hne : Q ≠ P) (hnneg : Q ≠ -P) :
    formalPointMap (S := S) I E (P + Q) =
      formalPointMap (S := S) I E P + formalPointMap (S := S) I E Q := by
  exact (E.add_eq_formalPoint_formalAddEval_of_ne_of_ne_formalInverseEval
    (K := S) (Fact.out : IsAdic I) P.property Q.property
    (fun _ _ h ↦ hne (FormalGroupPoint.ext h))
    (fun _ _ h ↦ hnneg (FormalGroupPoint.ext (by simpa using h)))).symm
open Classical in
private theorem formalPointMap_add_self (P : FormalGroupPoint E I) (hself : P ≠ -P)
    (haux : ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U) :
    formalPointMap (S := S) I E (P + P) =
      formalPointMap (S := S) I E P + formalPointMap (S := S) I E P := by
  obtain ⟨U, hUP, hUnP, hUnegn⟩ := haux
  have hnUP : -U ≠ P := fun h ↦ hUnP (by simpa using congrArg Neg.neg h)
  have hnUnP : -U ≠ -P := fun h ↦ hUP (neg_injective h)
  have c1 := formalPointMap_add_of_ne (S := S) I E P U hUP hUnP
  have c2 := formalPointMap_add_of_ne (S := S) I E P (-U) hnUP hnUnP
  have hne : P + -U ≠ P + U := by
    intro h
    have h' := congrArg (formalPointMap (S := S) I E) h
    rw [c1, c2] at h'
    exact hUnegn (formalPointMap_injective (S := S) I E (add_left_cancel h').symm)
  have hnneg : P + -U ≠ -(P + U) := by
    intro h
    have h' := congrArg (formalPointMap (S := S) I E) h
    rw [c2, formalPointMap_neg (S := S) I E, formalPointMap_neg (S := S) I E,
      c1, neg_add] at h'
    have h'' := add_right_cancel h'
    rw [← formalPointMap_neg (S := S) I E] at h''
    exact hself (formalPointMap_injective (S := S) I E h'')
  have c3 := formalPointMap_add_of_ne (S := S) I E (P + U) (P + -U) hne hnneg
  have hkey : (P + U) + (P + -U) = P + P := by abel
  rw [← hkey, c3, c1, c2, formalPointMap_neg (S := S) I E]
  abel
open Classical in
theorem formalPoint_add
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (P Q : FormalGroupPoint E I) :
    E.formalPoint (K := S) (Fact.out : IsAdic I) (P + Q).property =
      E.formalPoint (K := S) (Fact.out : IsAdic I) P.property +
        E.formalPoint (K := S) (Fact.out : IsAdic I) Q.property := by
  suffices h : formalPointMap (S := S) I E (P + Q) =
      formalPointMap (S := S) I E P + formalPointMap (S := S) I E Q by
    simpa only [formalPointMap] using h
  rcases eq_or_ne P 0 with rfl | _
  · simp [formalPointMap]
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp [formalPointMap]
  rcases eq_or_ne Q (-P) with rfl | hQneg
  · rw [add_neg_cancel, formalPointMap_neg (S := S) I E]
    simp [formalPointMap]
  rcases eq_or_ne Q P with hQP | hQP
  · subst Q
    exact formalPointMap_add_self (S := S) I E P hQneg (haux P hQneg)
  · exact formalPointMap_add_of_ne (S := S) I E P Q hQP hQneg
open Classical in
noncomputable def formalPointHom
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U) :
    FormalGroupPoint E I →+ (E.baseChange S).toAffine.Point where
  toFun := formalPointMap (S := S) I E
  map_zero' := by simp [formalPointMap]
  map_add' := formalPoint_add I E haux
open Classical in
@[simp]
theorem formalPointHom_apply
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U)
    (P : FormalGroupPoint E I) :
    E.formalPointHom I haux P =
      E.formalPoint (K := S) (Fact.out : IsAdic I) P.property :=
  (rfl)
open Classical in
theorem formalPointHom_injective
    (haux : ∀ P : FormalGroupPoint E I, P ≠ -P →
      ∃ U : FormalGroupPoint E I, U ≠ P ∧ U ≠ -P ∧ U ≠ -U) :
    Function.Injective (E.formalPointHom (S := S) I haux) :=
  formalPointMap_injective (S := S) I E
end PointMap
end WeierstrassCurve
end
end
