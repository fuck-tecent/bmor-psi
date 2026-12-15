import Conjectures.Goldbach.FnsTwistsAtTwo.NodalDivision
import Conjectures.Goldbach.FnsTwistsAtTwo.PointChange
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionCount
import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionReduction
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators Classical

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [IsAlgClosed K]

/-- For a polynomial with unit leading coefficient, each residue root lifts to an integral root. -/
theorem exists_lift_residue_root (v : Valuation K Γ₀) {P : v.valuationSubring[X]}
    (hP : IsUnit P.leadingCoeff) {r : IsLocalRing.ResidueField v.valuationSubring}
    (hr : (P.map (IsLocalRing.residue v.valuationSubring)).IsRoot r) :
    ∃ x : v.valuationSubring, P.IsRoot x ∧ IsLocalRing.residue v.valuationSubring x = r := by
  let A := v.valuationSubring
  let ρ := IsLocalRing.residue A
  let Q : A[X] := hP.unit⁻¹ • P
  have hQ : Q.Monic := monic_of_isUnit_leadingCoeff_inv_smul hP
  have hQform : Q = C (↑hP.unit⁻¹ : A) * P := by
    change hP.unit⁻¹ • P = _
    rw [Units.smul_def, Polynomial.smul_eq_C_mul]
  have hQr : (Q.map ρ).IsRoot r := by
    rw [IsRoot.def, hQform, Polynomial.map_mul, map_C, eval_mul, eval_C, hr.eq_zero, mul_zero]
  have hsplit : Q.Splits := by
    refine (IsAlgClosed.splits (Q.map A.subtype)).of_splits_map_of_injective A.subtype_injective ?_
    intro a ha
    have har := (mem_roots (hQ.map A.subtype).ne_zero).mp ha
    have haInt : IsIntegral A a := by
      refine ⟨Q, hQ, ?_⟩
      change Q.eval₂ A.subtype a = 0
      rw [← eval_map]
      exact har
    have haVal := (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp haInt
    exact ⟨⟨a, haVal⟩, rfl⟩
  have hmapped : Q.map ρ ≠ 0 := (hQ.map ρ).ne_zero
  have hrmap : r ∈ Q.roots.map ρ := by
    rw [← hsplit.roots_map_of_ne_zero hmapped, mem_roots hmapped]
    exact hQr
  obtain ⟨x, hx, hρx⟩ := Multiset.mem_map.mp hrmap
  rw [mem_roots hQ.ne_zero, IsRoot.def, hQform, eval_mul, eval_C] at hx
  exact ⟨x, (mul_eq_zero.mp hx).resolve_left (Units.ne_zero _), hρx⟩

variable [CharZero K]

/-- If the order is prime and invertible in the residue field, a primitive root reduces
to a nontrivial root of unity. -/
private theorem exists_residue_prime_root (v : Valuation K Γ₀) {p : ℕ} (hp : p.Prime)
    (hpk : (p : IsLocalRing.ResidueField v.valuationSubring) ≠ 0) :
    ∃ w : (IsLocalRing.ResidueField v.valuationSubring)ˣ,
      (w : IsLocalRing.ResidueField v.valuationSubring) ≠ 1 ∧
        (w : IsLocalRing.ResidueField v.valuationSubring) ^ p = 1 := by
  let A := v.valuationSubring
  let ρ := IsLocalRing.residue A
  have : NeZero (p : K) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  have hvζ : v ζ ≤ 1 := by
    by_contra! hgt
    have hh := pow_lt_pow_left₀ hgt zero_le hp.ne_zero
    rw [one_pow, ← map_pow, hζ.pow_eq_one, map_one] at hh
    exact (lt_irrefl _) hh
  let z : A := ⟨ζ, hvζ⟩
  have hzpow : z ^ p = 1 := by
    apply A.subtype_injective
    simpa only [map_pow, map_one, ValuationSubring.coe_subtype, z] using hζ.pow_eq_one
  have hzsum : ∑ i ∈ Finset.range p, z ^ i = 0 := by
    apply A.subtype_injective
    simpa only [map_sum, map_pow, map_zero, ValuationSubring.coe_subtype, z] using
      hζ.geom_sum_eq_zero hp.one_lt
  have hρpow : (ρ z) ^ p = 1 := by
    simpa only [map_pow, map_one] using congrArg ρ hzpow
  have hρne : ρ z ≠ 1 := by
    intro h
    apply hpk
    simpa [map_sum, h] using congrArg ρ hzsum
  have hρ₀ : ρ z ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hρpow
    exact zero_ne_one hρpow
  exact ⟨Units.mk0 _ hρ₀, hρne, hρpow⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem preΨ_change_one (W : WeierstrassCurve K) (s t : K) (n : ℤ) :
    ((⟨1, 0, s, t⟩ : VariableChange K) • W).preΨ n = W.preΨ n := by
  simp [WeierstrassCurve.preΨ, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Ψ₃, WeierstrassCurve.preΨ₄,
    variableChange_b₂, variableChange_b₄, variableChange_b₆, variableChange_b₈]

/-- An odd prime torsion point lifts from the smooth affine locus of the nodal reduction. -/
theorem exists_nodal_prime_torsion (v : Valuation K Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (hpodd : Odd p) {a₂ a₄ a₆ : K}
    (hΔ : (⟨1, a₂, 0, a₄, a₆⟩ : WeierstrassCurve K).Δ ≠ 0)
    (ha₂ : v a₂ ≤ 1) (ha₄ : v a₄ < 1) (ha₆ : v a₆ < 1) :
    let W : WeierstrassCurve K := ⟨1, a₂, 0, a₄, a₆⟩
    ∃ (x y : K) (h : W.toAffine.Nonsingular x y),
      p • Point.some x y h = 0 ∧ v x = 1 ∧ v y ≤ 1 := by
  let W : WeierstrassCurve K := ⟨1, a₂, 0, a₄, a₆⟩
  let A := v.valuationSubring
  let k := IsLocalRing.ResidueField A
  let ρ := IsLocalRing.residue A
  have hk₂ : (2 : k) = 0 := by
    have hmem : (2 : A) ∈ IsLocalRing.maximalIdeal A := v.mem_maximalIdeal_iff.mpr h2
    simpa only [map_ofNat] using (IsLocalRing.residue_eq_zero_iff (2 : A)).mpr hmem
  have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero hk₂
  have hpbar : (p : k) = 1 := by
    rw [CharTwo.natCast_eq_ite, ite_eq_right (Nat.not_even_iff_odd.mpr hpodd)]
  have hpbar₀ : (p : k) ≠ 0 := by rw [hpbar]; exact one_ne_zero
  obtain ⟨w, hw, hpow⟩ := exists_residue_prime_root v hp hpbar₀
  let r : k := (((w : k) - (w : k)⁻¹) ^ 2)⁻¹
  have hr_ne : r ≠ 0 := by
    apply inv_ne_zero (pow_ne_zero 2 ?_)
    intro h
    have heq := sub_eq_zero.mp h
    apply hw
    apply CharTwo.mul_self_inj.mp
    calc
      (w : k) * (w : k) = (w : k) * (w : k)⁻¹ := congrArg ((w : k) * ·) heq
      _ = 1 * 1 := by rw [mul_inv_cancel₀ (Units.ne_zero w), one_mul]
  let A₂ : A := ⟨a₂, ha₂⟩
  let A₄ : A := ⟨a₄, ha₄.le⟩
  let A₆ : A := ⟨a₆, ha₆.le⟩
  let WA : WeierstrassCurve A := ⟨1, A₂, 0, A₄, A₆⟩
  have hWA : WA.map A.subtype = W := by
    ext <;> simp [WA, W, A₂, A₄, A₆, WeierstrassCurve.map]
  have hbar₄ : ρ A₄ = 0 := (IsLocalRing.residue_eq_zero_iff A₄).mpr (v.mem_maximalIdeal_iff.mpr ha₄)
  have hbar₆ : ρ A₆ = 0 := (IsLocalRing.residue_eq_zero_iff A₆).mpr (v.mem_maximalIdeal_iff.mpr ha₆)
  have hbar : WA.map ρ = (⟨1, ρ A₂, 0, 0, 0⟩ : WeierstrassCurve k) := by
    ext <;> simp [WA, WeierstrassCurve.map, hbar₄, hbar₆]
  have hpA : ((p : ℤ) : A) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpoddZ : ¬Even (p : ℤ) := by
    simpa only [Int.even_natCast] using Nat.not_even_iff_odd.mpr hpodd
  have hlead : IsUnit (WA.preΨ p).leadingCoeff := by
    rw [WA.leadingCoeff_preΨ hpA, ite_eq_right hpoddZ, Int.cast_natCast]
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (p : A) ≠ 0
    rw [map_natCast]
    exact hpbar₀
  have hr : ((WA.preΨ p).map ρ).IsRoot r := by
    rw [← map_preΨ, hbar, IsRoot.def]
    exact nodal_preΨ_eval_eq_zero (ρ A₂) w hw hpodd hpow
  obtain ⟨x, hx, hρx⟩ := exists_lift_residue_root v hlead hr
  have hx_val : v (x : K) = 1 := by
    refine le_antisymm x.property (le_of_not_gt ?_)
    intro hlt
    have hzero := (IsLocalRing.residue_eq_zero_iff x).mpr (v.mem_maximalIdeal_iff.mpr hlt)
    exact hr_ne (hρx.symm.trans hzero)
  have hx_poly : (W.preΨ p).eval (x : K) = 0 := by
    rw [← hWA, map_preΨ]
    exact (hx.map A.subtype).eq_zero
  have : W.IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero]
    exact hΔ
  let D : VariableChange K := ⟨1, 0, -1 / 2, 0⟩
  let V := D • W
  have hV₁ : V.toAffine.a₁ = 0 := by
    change V.a₁ = 0
    norm_num [V, D, W, variableChange_a₁]
  have hV₃ : V.toAffine.a₃ = 0 := by
    change V.a₃ = 0
    norm_num [V, D, W, variableChange_a₃]
  have hxV : (V.preΨ p).eval (x : K) = 0 := by
    simpa only [V, D, preΨ_change_one] using hx_poly
  have hxV' : (V.ΨSq p).eval (x : K) = 0 := by
    rw [WeierstrassCurve.ΨSq, ite_eq_right hpoddZ, mul_one, eval_pow, hxV, zero_pow two_ne_zero]
  obtain ⟨Y, hY⟩ := TorsionCount.exists_point hV₁ hV₃ (x : K)
  have hT : p • Point.some (x : K) Y hY = 0 :=
    (TorsionCount.smul_eq_zero_iff_ΨSq hV₁ hV₃ hY p).mpr hxV'
  let y := Y - (x : K) / 2
  have hXchange : changeX D (x : K) = (x : K) := by simp [changeX, D]
  have hYchange : changeY D (x : K) y = Y := by simp [changeY, D, y]; ring
  have hxy : W.toAffine.Nonsingular (x : K) y := by
    apply (changePointNonsingular D W (x : K) y).mpr
    rwa [hXchange, hYchange]
  have hPt : changePointEquiv D W (Point.some (x : K) y hxy) =
      Point.some (x : K) Y hY := by
    rw [changePointEquiv_some, Point.some.injEq]
    exact ⟨hXchange, hYchange⟩
  have hTor : p • Point.some (x : K) y hxy = 0 := by
    apply (changePointEquiv D W).injective
    rw [map_nsmul, hPt, hT, map_zero]
  refine ⟨(x : K), y, hxy, hTor, hx_val, ?_⟩
  exact integral_y_of_integral_x v hxy.1 hx_val.le (by simp [W]) ha₂ (by simp [W]) ha₄.le ha₆.le

end Conjectures.Goldbach.FnsTwistsAtTwoAux
