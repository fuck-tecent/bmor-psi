import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.UniformSpace.Uniformizable

section
open scoped BigOperators Classical ComplexConjugate
namespace Erdos821.P4Rat
open Blueprint.Analytic
def RationalFourierTask: Prop :=
  ∀ (r : ℕ) (u : ℤ), 1 ≤ r →
    ∃ c : DirichletCharacter ℂ r → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (r.totient : ℝ) ∧
      ∀ n : ℕ, Nat.Coprime n r →
        e ((u : ℝ) * n / r) = ∑ ψ, c ψ * ψ (n : ZMod r)
lemma rf_e_norm (t: ℝ): ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _
lemma rf_e_add_int (t: ℝ) (k: ℤ): e (t + (k: ℝ)) = e t := by
  have hcast : (((t + (k : ℝ)) : ℝ) : ℂ) = ((t : ℝ) : ℂ) + ((k : ℤ) : ℂ) := by
    push_cast
    ring
  have harg : (2 * (Real.pi : ℂ) * (((t + (k : ℝ)) : ℝ) : ℂ) * Complex.I : ℂ)
      = 2 * (Real.pi : ℂ) * ((t : ℝ) : ℂ) * Complex.I
        + ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hcast]
    ring
  have h1 : Complex.exp (((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I k
  unfold e
  rw [harg, Complex.exp_add, h1, mul_one]
lemma rf_e_nat_mod (r: ℕ) (hr: 0 < r) (u: ℤ) (n: ℕ) :
    e ((u : ℝ) * (n : ℝ) / (r : ℝ)) = e ((u : ℝ) * ((n % r : ℕ) : ℝ) / (r : ℝ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hdivmod : n / r * r + n % r = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n r
  have hcast : (n : ℝ) = ((n / r : ℕ) : ℝ) * (r : ℝ) + ((n % r : ℕ) : ℝ) := by
    exact_mod_cast hdivmod.symm
  have hk : (((u * ((n / r : ℕ) : ℤ) : ℤ)) : ℝ) = (u : ℝ) * ((n / r : ℕ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast]
  have hsplit : (u : ℝ) * (n : ℝ) / (r : ℝ)
      = (u : ℝ) * ((n % r : ℕ) : ℝ) / (r : ℝ) + ((u * ((n / r : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [hk, hcast]
    field_simp
    ring
  rw [hsplit]
  exact rf_e_add_int _ _
noncomputable def rf_unitPhase (r : ℕ) (u : ℤ) (v : (ZMod r)ˣ) : ℂ :=
  e ((u : ℝ) * ((v.val.val : ℕ) : ℝ) / (r : ℝ))
lemma rf_unitPhase_norm (r: ℕ) (u: ℤ) (v: (ZMod r)ˣ): ‖rf_unitPhase r u v‖ = 1 :=
  rf_e_norm _
noncomputable def rf_coeff (r : ℕ) [NeZero r] (u : ℤ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ((r.totient : ℂ))⁻¹ * ∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))
lemma rf_star_eq (r: ℕ) [NeZero r] (ψ: DirichletCharacter ℂ r) (v: (ZMod r)ˣ) :
    star (ψ (v.val : ZMod r)) = ψ ((v.val : ZMod r)⁻¹) := by
  simpa [RCLike.star_def] using OAI.LargePrimeGaps.conj_character_unit (q := r) ψ v
theorem RationalFourierTask_proof: RationalFourierTask := by
  intro r u hr
  have hr_pos : 0 < r := by omega
  have hNe : NeZero r := ⟨by omega⟩
  have hphi_pos : 0 < r.totient := Nat.totient_pos.mpr hr_pos
  have hphi_posR : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast hphi_pos
  have hphi_nonnegR : (0 : ℝ) ≤ (r.totient : ℝ) := le_of_lt hphi_posR
  have hphi_neC : ((r.totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hphi_pos
  have hexp_ne : Monoid.exponent ((ZMod r)ˣ) ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hNeExp : NeZero ((Monoid.exponent ((ZMod r)ˣ) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr hexp_ne⟩
  refine ⟨rf_coeff r u, ?_, ?_⟩
  ·
    have hnorm_c : ∀ ψ, ‖rf_coeff r u ψ‖
        = (r.totient : ℝ)⁻¹ * ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ := by
      intro ψ
      unfold rf_coeff
      rw [norm_mul]
      have hnorm_inv : ‖((r.totient : ℂ))⁻¹‖ = (r.totient : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      rw [hnorm_inv]
    have hsum_f : (∑ v : (ZMod r)ˣ, ‖rf_unitPhase r u v‖ ^ 2) = (r.totient : ℝ) := by
      have h1 : ∀ v : (ZMod r)ˣ, ‖rf_unitPhase r u v‖ ^ 2 = (1 : ℝ) := by
        intro v
        rw [rf_unitPhase_norm, one_pow]
      simp [h1, ZMod.card_units_eq_totient]
    have hbound := OAI.LargePrimeGaps.character_transform_bound
      (q := r) (fun v => rf_unitPhase r u v)
    rw [hsum_f] at hbound
    have hstar_inv : ∀ (ψ : DirichletCharacter ℂ r) (v : (ZMod r)ˣ),
        rf_unitPhase r u v * star (ψ (v.val : ZMod r))
          = rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r) := by
      intro ψ v
      rw [MulChar.star_apply']
    have hS_eq : (∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2)
        = ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro ψ _
      have hInner : (∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r)))
          = ∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r) :=
        Finset.sum_congr rfl (fun v _ => hstar_inv ψ v)
      rw [hInner]
    have hBij : (∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ⁻¹ (v.val : ZMod r)‖ ^ 2)
        = ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * ψ (v.val : ZMod r)‖ ^ 2 :=
      Fintype.sum_bijective (fun ψ : DirichletCharacter ℂ r => ψ⁻¹)
        inv_involutive.bijective _ _ (fun _ => rfl)
    have hS_le : (∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2)
        ≤ (r.totient : ℝ) * (r.totient : ℝ) := by
      rw [hS_eq, hBij]
      exact hbound
    have hcard : Fintype.card (DirichletCharacter ℂ r) = r.totient := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
    have hCS : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖) ^ 2
        ≤ (Fintype.card (DirichletCharacter ℂ r) : ℝ)
          * ∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hcard] at hCS
    have hsum_c_sq : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ ^ 2)
        = ((r.totient : ℝ))⁻¹ ^ 2 * ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [hnorm_c ψ, mul_pow]
    have hsum_c_le1 : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ ^ 2) ≤ 1 := by
      rw [hsum_c_sq]
      have hle : ((r.totient : ℝ))⁻¹ ^ 2 * ∑ ψ : DirichletCharacter ℂ r,
          ‖∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2
          ≤ ((r.totient : ℝ))⁻¹ ^ 2 * ((r.totient : ℝ) * (r.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_le (sq_nonneg _)
      have heq : ((r.totient : ℝ))⁻¹ ^ 2 * ((r.totient : ℝ) * (r.totient : ℝ)) = 1 := by
        field_simp
      rw [heq] at hle
      exact hle
    have hSq_le : (∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖) ^ 2 ≤ (r.totient : ℝ) := by
      calc (∑ ψ, ‖rf_coeff r u ψ‖) ^ 2
          ≤ (r.totient : ℝ) * ∑ ψ, ‖rf_coeff r u ψ‖ ^ 2 := hCS
        _ ≤ (r.totient : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hsum_c_le1 hphi_nonnegR
        _ = (r.totient : ℝ) := mul_one _
    have hnn : 0 ≤ ∑ ψ : DirichletCharacter ℂ r, ‖rf_coeff r u ψ‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    exact (Real.le_sqrt hnn hphi_nonnegR).mpr hSq_le
  ·
    intro n hn
    have hUnit : IsUnit ((n : ℕ) : ZMod r) := (ZMod.isUnit_iff_coprime n r).mpr hn
    let un : (ZMod r)ˣ := hUnit.unit
    have hun : ((un.val : ZMod r)) = ((n : ℕ) : ZMod r) := IsUnit.unit_spec _
    have hInner : ∀ v : (ZMod r)ˣ,
        (∑ ψ : DirichletCharacter ℂ r, star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r))
          = if v.val = un.val then ((r.totient : ℕ) : ℂ) else 0 := by
      intro v
      have h1 : ∀ ψ : DirichletCharacter ℂ r,
          star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r)
            = ψ ((v.val : ZMod r)⁻¹) * ψ (un.val : ZMod r) := by
        intro ψ
        rw [rf_star_eq r ψ v]
      simp_rw [h1]
      exact DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
        (a := (v.val : ZMod r)) v.isUnit (un.val : ZMod r)
    have hf_un : rf_unitPhase r u un = e ((u : ℝ) * (n : ℝ) / (r : ℝ)) := by
      unfold rf_unitPhase
      have hval : ((un.val.val : ℕ)) = n % r := by
        rw [hun]
        exact ZMod.val_natCast r n
      rw [hval]
      exact (rf_e_nat_mod r hr_pos u n).symm
    have hRHS : (∑ ψ : DirichletCharacter ℂ r, rf_coeff r u ψ * ψ ((n : ℕ) : ZMod r))
        = ∑ ψ : DirichletCharacter ℂ r, rf_coeff r u ψ * ψ (un.val : ZMod r) := by
      apply Finset.sum_congr rfl
      intro ψ _
      rw [← hun]
    rw [hRHS]
    have hswap : (∑ ψ : DirichletCharacter ℂ r, rf_coeff r u ψ * ψ (un.val : ZMod r))
        = ((r.totient : ℕ) : ℂ)⁻¹ * ∑ v : (ZMod r)ˣ, rf_unitPhase r u v *
          (∑ ψ : DirichletCharacter ℂ r, star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r)) := by
      have h1 : ∀ ψ : DirichletCharacter ℂ r,
          rf_coeff r u ψ * ψ (un.val : ZMod r)
            = ((r.totient : ℕ) : ℂ)⁻¹
              * ((∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r)))
                * ψ (un.val : ZMod r)) := by
        intro ψ
        unfold rf_coeff
        ring
      simp_rw [h1, ← Finset.mul_sum]
      have h2 : ∀ ψ : DirichletCharacter ℂ r,
          (∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r))) * ψ (un.val : ZMod r)
            = ∑ v : (ZMod r)ˣ, rf_unitPhase r u v * star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r) := by
        intro ψ
        exact Finset.sum_mul _ _ _
      simp_rw [h2]
      rw [Finset.sum_comm]
      apply congrArg
      apply Finset.sum_congr rfl
      intro v _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    rw [hswap]
    simp_rw [hInner]
    have hcollapse : (∑ v : (ZMod r)ˣ,
          rf_unitPhase r u v * (if v.val = un.val then ((r.totient : ℕ) : ℂ) else 0))
        = rf_unitPhase r u un * ((r.totient : ℕ) : ℂ) := by
      have h1 : ∀ v : (ZMod r)ˣ, v ≠ un →
          rf_unitPhase r u v * (if v.val = un.val then ((r.totient : ℕ) : ℂ) else 0) = 0 := by
        intro v hv
        have hne : ¬ (v.val = un.val) := fun heq => hv (Units.ext heq)
        rw [ite_eq_right hne, mul_zero]
      have h2 : rf_unitPhase r u un * (if un.val = un.val then ((r.totient : ℕ) : ℂ) else 0)
          = rf_unitPhase r u un * ((r.totient : ℕ) : ℂ) := by
        rw [ite_eq_left rfl]
      have hEq := Finset.sum_eq_single un (fun v _ hv => h1 v hv) (fun hmem => absurd (Finset.mem_univ un) hmem)
      rw [h2] at hEq
      exact hEq
    have hfin : ((r.totient : ℕ) : ℂ)⁻¹ * (rf_unitPhase r u un * ((r.totient : ℕ) : ℂ))
        = rf_unitPhase r u un := by
      have h : ((r.totient : ℕ) : ℂ)⁻¹ * ((r.totient : ℕ) : ℂ) = 1 :=
        inv_mul_cancel₀ hphi_neC
      calc ((r.totient : ℕ) : ℂ)⁻¹ * (rf_unitPhase r u un * ((r.totient : ℕ) : ℂ))
          = rf_unitPhase r u un * (((r.totient : ℕ) : ℂ)⁻¹ * ((r.totient : ℕ) : ℂ)) := by ring
        _ = rf_unitPhase r u un * 1 := by rw [h]
        _ = rf_unitPhase r u un := mul_one _
    rw [hcollapse, hfin]
    exact hf_un.symm
example : RationalFourierTask := RationalFourierTask_proof
end Erdos821.P4Rat
end

section
open scoped BigOperators Classical
namespace Erdos821.P4Rat
open Blueprint.Analytic
def PrimitiveInductionTask: Prop :=
  ∀ (Q r : ℕ), 1 ≤ r → r ≤ Q → ∀ ψ : DirichletCharacter ℂ r,
    ∃ χ ∈ primitiveCharacters Q, ∀ n : ℕ, Nat.Coprime n r →
      charValue χ n = ψ (n : ZMod r)
lemma ind_conductor_cast_helper {m n: ℕ} (h: m = n) (χ: DirichletCharacter ℂ n) :
    (h ▸ χ).conductor = χ.conductor := by
  cases h
  rfl
lemma ind_apply_cast_nat_helper {m n: ℕ} (h: m = n) (χ: DirichletCharacter ℂ n)
    (k : ℕ) : (h ▸ χ) ((k : ZMod m)) = χ ((k : ZMod n)) := by
  cases h
  rfl
theorem PrimitiveInductionTask_proof: PrimitiveInductionTask := by
  intro Q r hr hQr ψ
  have hr_pos : 0 < r := by omega
  have : NeZero r := ⟨by omega⟩
  have hc_pos : 0 < ψ.conductor := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  have hc_dvd : ψ.conductor ∣ r := ψ.conductor_dvd_level
  have hc_le : ψ.conductor ≤ r := Nat.le_of_dvd hr_pos hc_dvd
  have hc_leQ : ψ.conductor ≤ Q := le_trans hc_le hQr
  let qFin : Fin Q := ⟨ψ.conductor - 1, by omega⟩
  have h_eq : qFin.val + 1 = ψ.conductor := by
    show ψ.conductor - 1 + 1 = ψ.conductor
    exact Nat.sub_add_cancel hc_pos
  let χ₂ : DirichletCharacter ℂ (qFin.val + 1) :=
    h_eq ▸ ψ.primitiveCharacter
  have hPrim0 : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hPrim : χ₂.IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive at hPrim0 ⊢
    rw [ind_conductor_cast_helper h_eq ψ.primitiveCharacter, hPrim0]
    exact h_eq.symm
  let χ : CharacterIndex Q := ⟨qFin, χ₂⟩
  have hmem : χ ∈ primitiveCharacters Q := by
    simp only [primitiveCharacters, Finset.mem_filter, Finset.mem_univ, true_and]
    show χ₂.IsPrimitive
    exact hPrim
  refine ⟨χ, hmem, fun n hn => ?_⟩
  show χ₂ ((n : ZMod (qFin.val + 1))) = ψ ((n : ZMod r))
  have hcast : χ₂ ((n : ZMod (qFin.val + 1))) =
      ψ.primitiveCharacter ((n : ZMod ψ.conductor)) :=
    ind_apply_cast_nat_helper h_eq ψ.primitiveCharacter n
  rw [hcast]
  have hInt : ψ.primitiveCharacter (((n : ℤ)) : ZMod ψ.conductor) =
      ψ ((((n : ℤ))) : ZMod r) :=
    ψ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hNat : ψ.primitiveCharacter ((n : ZMod ψ.conductor)) = ψ ((n : ZMod r)) := by
    have h1 : ((((n : ℕ) : ℤ)) : ZMod ψ.conductor) = ((n : ZMod ψ.conductor)) := by
      rw [Int.cast_natCast]
    have h2 : ((((n : ℕ) : ℤ)) : ZMod r) = ((n : ZMod r)) := by
      rw [Int.cast_natCast]
    rw [← h1, ← h2]
    exact hInt
  exact hNat
example : PrimitiveInductionTask := PrimitiveInductionTask_proof
end Erdos821.P4Rat
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
open Blueprint.Analytic
def RationalFourierTask: Prop :=
  ∀ (r : ℕ) (u : ℤ), 1 ≤ r →
    ∃ c : DirichletCharacter ℂ r → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (r.totient : ℝ) ∧
      ∀ n : ℕ, Nat.Coprime n r →
        e ((u : ℝ) * n / r) = ∑ ψ, c ψ * ψ (n : ZMod r)
def PrimitiveInductionTask: Prop :=
  ∀ (Q r : ℕ), 1 ≤ r → r ≤ Q → ∀ ψ : DirichletCharacter ℂ r,
    ∃ χ ∈ primitiveCharacters Q, ∀ n : ℕ, Nat.Coprime n r →
      charValue χ n = ψ (n : ZMod r)
end Erdos821.S34Core
end

section
namespace Erdos821.S34Core
theorem rationalFourierTask_proof: RationalFourierTask :=
  Erdos821.P4Rat.RationalFourierTask_proof
theorem primitiveInductionTask_proof: PrimitiveInductionTask :=
  Erdos821.P4Rat.PrimitiveInductionTask_proof
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem occupied_cell_count {α: Type*} [Fintype α] (n: α → ℕ)
    (h H : ℝ) (hh : 0 < h) (hH : 0 ≤ H)
    (hn : ∀ x, Real.log (n x) ≤ H) :
    ((Finset.univ.image (fun x => cell h (n x))).card : ℝ) ≤ H / h + 1 := by
  have hfloor : 0 ≤ ⌊H / h⌋ := Int.floor_nonneg.mpr (div_nonneg hH hh.le)
  have hs : Finset.univ.image (fun x => cell h (n x)) ⊆ Finset.Icc 0 ⌊H / h⌋ := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.floor_nonneg.mpr (div_nonneg (Real.log_natCast_nonneg _) hh.le)
    · exact Int.floor_mono (div_le_div_of_nonneg_right (hn x) hh.le)
  have hc : ((Finset.Icc (0 : ℤ) ⌊H / h⌋).card : ℝ) = (⌊H / h⌋ : ℝ) + 1 := by
    have ht := Int.card_Icc_of_le (a := (0 : ℤ)) (b := ⌊H / h⌋) (by omega)
    simp only [sub_zero] at ht
    exact_mod_cast ht
  calc
    _ ≤ ((Finset.Icc (0 : ℤ) ⌊H / h⌋).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ = _ := hc
    _ ≤ _ := by linarith [Int.floor_le (H / h)]
theorem product_cell_count (P: Geometry) (x: ℝ) (G: PrimeGroups)
    (hL : 0 ≤ L x) (hT : 0 ≤ T x) (hG : Admissible P x G)
    (k : Fin G.size → ℕ) (m : ℕ) (hk : bigSlots G k m)
    (h : ℝ) (hh : 0 < h) :
    ((Finset.univ.image (fun z : Tuple G k => cell h (product G k z))).card : ℝ) ≤
      ((m : ℝ) * P.C₀ * T x * L x ^ P.d) / h + 1 := by
  apply occupied_cell_count (fun z => product G k z) h _ hh
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
      P.positive.2.1.le) hT) (Real.rpow_nonneg hL _)
  · exact fun z => (log_product_bounds P x G hL hG k m hk z).2
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open Filter
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def dyadIndex (n: ℕ): ℤ := cell (Real.log 2) n
def dyadScale (j: ℤ): ℝ := Real.exp (Real.log 2 * j)
theorem dyadScale_pos (j: ℤ): 0 < dyadScale j := Real.exp_pos _
theorem product_in_dyad (n: ℕ) (hn: 0 < n) :
    dyadScale (dyadIndex n) ≤ n ∧ (n : ℝ) < 2 * dyadScale (dyadIndex n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow := Int.floor_le (Real.log n / Real.log 2)
  have hhigh := Int.lt_floor_add_one (Real.log n / Real.log 2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : Real.log 2 * (dyadIndex n : ℝ) ≤ Real.log n := by
    change Real.log 2 * (⌊Real.log n / Real.log 2⌋ : ℝ) ≤ _
    have h := (le_div_iff₀ hlog2).mp hlow
    nlinarith
  have hhi : Real.log n < Real.log 2 * (dyadIndex n : ℝ) + Real.log 2 := by
    change Real.log n < Real.log 2 * (⌊Real.log n / Real.log 2⌋ : ℝ) + Real.log 2
    have h := (div_lt_iff₀ hlog2).mp hhigh
    nlinarith
  constructor
  · simpa only [dyadScale, Real.exp_log hnR] using Real.exp_le_exp.mpr hlo
  · have ht := Real.exp_lt_exp.mpr hhi
    simpa only [Real.exp_add, Real.exp_log hnR, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      dyadScale, mul_comm] using ht
theorem eventually_product_cell_count (P: Geometry) (m: ℕ) (hexp: ℝ) (hh: 0 < hexp) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ((Finset.univ.image (fun z : Tuple G k => cell (L x ^ (-hexp)) (product G k z))).card : ℝ) ≤
        L x ^ (P.d + 1 + hexp) := by
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound ((m : ℝ) * P.C₀) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLpos : 0 < L x := by linarith
  have hT : 0 ≤ T x := Real.log_nonneg hL1
  have hp : 1 ≤ L x ^ (P.d + hexp) := Real.one_le_rpow hL1 (by linarith)
  intro G hG k hk
  have hcount := product_cell_count P x G hLpos.le hT hG k m hk
    (L x ^ (-hexp)) (Real.rpow_pos_of_pos hLpos _)
  apply hcount.trans
  calc
    _ = ((m : ℝ) * P.C₀ * T x) * L x ^ (P.d + hexp) + 1 := by
      rw [Real.rpow_neg hLpos.le, div_inv_eq_mul, Real.rpow_add hLpos]
      ring
    _ ≤ ((m : ℝ) * P.C₀ * T x + 1) * L x ^ (P.d + hexp) := by nlinarith
    _ ≤ L x * L x ^ (P.d + hexp) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLpos.le _)
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ (P.d + hexp) := by rw [Real.rpow_one]
        _ = L x ^ (1 + (P.d + hexp)) := (Real.rpow_add hLpos _ _).symm
        _ = _ := by congr 1; ring
theorem eventually_product_dyad_count (P: Geometry) (m: ℕ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ((Finset.univ.image (fun z : Tuple G k => dyadIndex (product G k z))).card : ℝ) ≤
        L x ^ (P.d + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound ((m : ℝ) * P.C₀ / Real.log 2) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLpos : 0 < L x := by linarith
  have hT : 0 ≤ T x := Real.log_nonneg hL1
  intro G hG k hk
  have hcount := product_cell_count P x G hLpos.le hT hG k m hk (Real.log 2) hlog2
  change ((Finset.univ.image (fun z : Tuple G k => dyadIndex (product G k z))).card : ℝ) ≤ _ at hcount
  apply hcount.trans
  have hp : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 hd.le
  calc
    _ = ((m : ℝ) * P.C₀ / Real.log 2 * T x) * L x ^ P.d + 1 := by ring
    _ ≤ ((m : ℝ) * P.C₀ / Real.log 2 * T x + 1) * L x ^ P.d := by nlinarith
    _ ≤ L x * L x ^ P.d := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLpos.le _)
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ P.d := by rw [Real.rpow_one]
        _ = L x ^ (1 + P.d) := (Real.rpow_add hLpos _ _).symm
        _ = _ := by congr 1; ring
theorem eventually_product_dyad_scale (P: Geometry) (m: ℕ) (A: ℝ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ z : Tuple G k, L x ^ A ≤ dyadScale (dyadIndex (product G k z)) := by
  have hc : 0 < P.c := by have h := P.ordered; linarith [h.1, h.2.1, h.2.2.1]
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_power_le_label_scale A P.c (1 / 2) hc (by norm_num),
    hL.eventually_ge_atTop 0] with x hx hLx
  intro G hG k hk z
  have hn := tuple_product_pos G k z
  have hp := (log_product_bounds P x G hLx hG k m hk z).1
  have hpR : (0 : ℝ) < product G k z := by exact_mod_cast hn
  have he : Real.exp (L x ^ P.c) ≤ (product G k z : ℝ) := by
    simpa only [Real.exp_log hpR] using Real.exp_le_exp.mpr hp
  have hd := (product_in_dyad _ hn).2
  linarith
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open Filter
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def atomExponent (P: Geometry) (m: ℕ): ℝ :=
  P.C₀ * (Real.log (Nat.factorial m) + m * Real.log (max 1 P.vmin⁻¹))
theorem atomExponent_nonneg (P: Geometry) (m: ℕ): 0 ≤ atomExponent P m := by
  have hfac : (1 : ℝ) ≤ Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have hf := Real.log_nonneg hfac
  have hm := Real.log_nonneg (le_max_left (1 : ℝ) P.vmin⁻¹)
  exact mul_nonneg P.positive.2.1.le (add_nonneg hf (mul_nonneg (Nat.cast_nonneg m) hm))
theorem eventually_cell_width (hexp: ℝ) (hh: 0 < hexp) :
    ∀ᶠ x in atTop, 0 < L x ^ (-hexp) ∧ L x ^ (-hexp) ≤ Real.log 2 := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have ht := (tendsto_rpow_neg_atTop hh).comp hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [ht.eventually (eventually_lt_nhds hlog2), hL.eventually_gt_atTop 0] with x hx hLx
  exact ⟨Real.rpow_pos_of_pos hLx _, hx.le⟩
theorem eventually_big_prime_power (P: Geometry) (q: ℝ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ g ∈ G.big, ∀ p ∈ G.primes g, L x ^ q < (p : ℝ) := by
  have hc : 0 < P.c := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  filter_upwards [eventually_power_le_label_scale q P.c (1 / 2) hc (by norm_num)] with x hx
  intro G hG g hg p hp
  have hs : g ∉ G.small := (Finset.mem_sdiff.mp hg).2
  have hbound := hG.2.2.2.1 g p hp
  rw [ite_eq_right hs] at hbound
  have he := Real.exp_pos (L x ^ P.c)
  linarith [hbound.1]
theorem eventually_dyad_denominator_log (P: Geometry) (m: ℕ) :
    ∀ᶠ x in atTop, ∀ G : PrimeGroups, Admissible P x G →
      ∀ a b, bigSlots G a m → bigSlots G b m →
      ∀ (X : Tuple G a) (Y : Tuple G b) (r : ℝ), 1 ≤ r →
        r ≤ dyadScale (dyadIndex (product G a X)) * dyadScale (dyadIndex (product G b Y)) →
        Real.log (2 * r) ≤ L x ^ (P.d + 1) := by
  have hC₀ : 0 < P.C₀ := P.positive.2.1
  have hd : 0 < P.d := by rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩; linarith
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_log_count_bound (2 * (m : ℝ) * P.C₀) (by positivity),
    hL.eventually_ge_atTop 1] with x hc hL1
  have hLp : 0 < L x := by linarith
  have hpow : 1 ≤ L x ^ P.d := Real.one_le_rpow hL1 hd.le
  intro G hG a b ha hb X Y r hr hrUV
  let U := dyadScale (dyadIndex (product G a X))
  let V := dyadScale (dyadIndex (product G b Y))
  have hU : 0 < U := dyadScale_pos _
  have hV : 0 < V := dyadScale_pos _
  have hlogU : Real.log U ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
    exact (Real.log_le_log hU (product_in_dyad _ (tuple_product_pos G a X)).1).trans
      (log_product_bounds P x G hLp.le hG a m ha X).2
  have hlogV : Real.log V ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
    exact (Real.log_le_log hV (product_in_dyad _ (tuple_product_pos G b Y)).1).trans
      (log_product_bounds P x G hLp.le hG b m hb Y).2
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hrp : 0 < r := by linarith
  have hlogr := Real.log_le_log hrp hrUV
  rw [Real.log_mul hU.ne' hV.ne'] at hlogr
  calc
    _ = Real.log 2 + Real.log r := Real.log_mul (by norm_num) hrp.ne'
    _ ≤ 1 + 2 * (m : ℝ) * P.C₀ * T x * L x ^ P.d := by linarith
    _ ≤ (2 * (m : ℝ) * P.C₀ * T x + 1) * L x ^ P.d := by nlinarith
    _ ≤ L x * L x ^ P.d := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hLp.le _)
    _ = _ := by
      calc
        _ = L x ^ (1 : ℝ) * L x ^ P.d := by rw [Real.rpow_one]
        _ = L x ^ (1 + P.d) := (Real.rpow_add hLp _ _).symm
        _ = _ := by congr 1; ring
end
end Erdos821.S34Core
end

section
namespace Erdos821.S34Core
noncomputable section
def bilinearDecay (U V r: ℝ): ℝ :=
  1 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V)
theorem bilinear_scale_sqrt_bound (U V r H: ℝ)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hH : 0 ≤ H) :
    Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) ≤
      4 * H * Real.sqrt (bilinearDecay U V r) := by
  let F := U + (1 + V / r) * (U + r * Real.log (2 * r))
  have hrpos : 0 < r := by linarith
  have hlog : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hUV : 0 < U * V := mul_pos hU hV
  have he : F / (U * V) = 2 / V + 1 / r + Real.log (2 * r) / U + r * Real.log (2 * r) / (U * V) := by
    dsimp [F]
    field_simp
    ring
  have hB : F / (U * V) ≤ 4 * bilinearDecay U V r := by
    rw [he]
    rw [show 2 / V = 2 * (1 / V) by ring]
    unfold bilinearDecay
    have h1 : 0 ≤ 1 / r := by positivity
    have h2 : 0 ≤ Real.log (2 * r) / U := div_nonneg hlog hU.le
    have h3 : 0 ≤ r * Real.log (2 * r) / (U * V) := by positivity
    have h4 : 0 ≤ 1 / V := by positivity
    linarith
  have heq : Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) * Real.sqrt F =
      2 * H * Real.sqrt (F / (U * V)) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * H / U),
      ← Real.sqrt_mul (by positivity : 0 ≤ (2 * H / U) * (2 * H / V))]
    have ha : (2 * H / U) * (2 * H / V) * F = (2 * H) ^ 2 * (F / (U * V)) := by ring
    rw [ha, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * H)]
  change Real.sqrt (2 * H / U) * Real.sqrt (2 * H / V) * Real.sqrt F ≤ _
  rw [heq]
  calc
    _ ≤ 2 * H * Real.sqrt (4 * bilinearDecay U V r) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num; ring
theorem bilinear_decay_minor_bound (U V r Q S Y: ℝ)
    (hU : 0 < U) (hV : 0 < V) (hr : 1 ≤ r) (hQ : 0 < Q) (hS : 0 < S)
    (hrQ : Q < r) (hrS : r ≤ U * V / S)
    (hlog : Real.log (2 * r) ≤ Y) :
    bilinearDecay U V r ≤ 1 / V + 1 / Q + Y / U + Y / S := by
  have hrpos : 0 < r := by linarith
  have hlog0 : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  unfold bilinearDecay
  apply add_le_add
  · exact add_le_add (add_le_add (le_refl _) (one_div_le_one_div_of_le hQ hrQ.le))
      (div_le_div_of_nonneg_right hlog hU.le)
  · have hnum := mul_le_mul hrS hlog hlog0 (by positivity : 0 ≤ U * V / S)
    calc
      _ ≤ (U * V / S) * Y / (U * V) := div_le_div_of_nonneg_right hnum (mul_pos hU hV).le
      _ = _ := by field_simp
end
end Erdos821.S34Core
end

section
namespace Erdos821.S34Core
noncomputable section
def comparisonPowerQ (B κ d: ℝ): ℝ := 2 * (B + κ + 10) + d + 3
def comparisonPowerH (B q C₄: ℝ): ℝ := 5 * q + C₄ + B + 20
def comparisonPowerXi (B d h: ℝ): ℝ := 2 * B + d + 1 + h + 20
def comparisonPowerD (B q ξ: ℝ): ℝ := B + ξ + 3 * q + 20
theorem rpow_nat_pow (L a: ℝ) (n: ℕ) (hL: 0 ≤ L) :
    (L ^ a) ^ n = L ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  congr 1
  ring
theorem sqrt_rpow (L a: ℝ) (hL: 0 ≤ L): Real.sqrt (L ^ a) = L ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL]
  congr 1
  ring
theorem rpow_cost_absorption (L C a b: ℝ) (hL: 1 ≤ L) (hC: C ≤ L) (hab: b + 1 ≤ a) :
    C * L ^ b ≤ L ^ a := by
  have hp : 0 < L := by linarith
  calc
    _ ≤ L * L ^ b := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hp.le _)
    _ = L ^ (b + 1) := by
      calc
        _ = L ^ b * L ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ = _ := (Real.rpow_add hp _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL hab
theorem floor_rpow_bounds (L q: ℝ) (hL: 0 < L) (hpow: 2 ≤ L ^ q) :
    0 < (⌊L ^ q⌋₊ : ℝ) ∧ L ^ q / 2 ≤ (⌊L ^ q⌋₊ : ℝ) ∧ (⌊L ^ q⌋₊ : ℝ) ≤ L ^ q := by
  have hfloor := Nat.lt_floor_add_one (L ^ q)
  have hnonneg : (0 : ℝ) ≤ (⌊L ^ q⌋₊ : ℝ) := Nat.cast_nonneg _
  have hlow : L ^ q / 2 ≤ (⌊L ^ q⌋₊ : ℝ) := by linarith
  refine ⟨?_, hlow, Nat.floor_le (Real.rpow_nonneg hL.le _)⟩
  linarith
theorem minor_power_precision (L K B κ d U V r: ℝ)
    (hL : 2 ≤ L) (hK : 0 < K) (hKL : 60 * K ≤ L)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (hU : L ^ comparisonPowerQ B κ d ≤ U) (hV : L ^ comparisonPowerQ B κ d ≤ V)
    (hr : 1 ≤ r) (hrQ : (⌊L ^ comparisonPowerQ B κ d⌋₊ : ℝ) < r)
    (hrS : r ≤ U * V / L ^ comparisonPowerQ B κ d)
    (hlog : Real.log (2 * r) ≤ L ^ (d + 1)) :
    20 * K * L ^ κ * Real.sqrt (bilinearDecay U V r) ≤ L ^ (-B - 2) := by
  let q := comparisonPowerQ B κ d
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hq : 1 ≤ q := by dsimp [q, comparisonPowerQ]; linarith
  have hp2 : 2 ≤ L ^ q := hL.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hq)
  have hpowp : 0 < L ^ q := Real.rpow_pos_of_pos hLp _
  obtain ⟨hQp, hQlo, hQhi⟩ := floor_rpow_bounds L q hLp hp2
  have hUp : 0 < U := hpowp.trans_le hU
  have hVp : 0 < V := hpowp.trans_le hV
  have hminor := bilinear_decay_minor_bound U V r ⌊L ^ q⌋₊ (L ^ q) (L ^ (d + 1))
    hUp hVp hr hQp hpowp hrQ hrS hlog
  have hVinv : 1 / V ≤ L ^ (-q) := by
    calc
      _ ≤ 1 / L ^ q := one_div_le_one_div_of_le hpowp hV
      _ = _ := by rw [Real.rpow_neg hLp.le, one_div]
  have hQinv : 1 / (⌊L ^ q⌋₊ : ℝ) ≤ 2 * L ^ (-q) := by
    calc
      _ ≤ 1 / (L ^ q / 2) := one_div_le_one_div_of_le (by positivity) hQlo
      _ = _ := by rw [Real.rpow_neg hLp.le]; ring
  have hUdiv : L ^ (d + 1) / U ≤ L ^ (d + 1 - q) := by
    rw [Real.rpow_sub hLp]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hLp.le _) hpowp hU
  have hcomp : L ^ (-q) ≤ L ^ (d + 1 - q) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hdec : bilinearDecay U V r ≤ 5 * L ^ (-2 * (B + κ + 11)) := by
    have hqeq : d + 1 - q = -2 * (B + κ + 11) := by dsimp [q, comparisonPowerQ]; ring
    rw [Real.rpow_sub hLp] at hUdiv
    have hsEq : L ^ (d + 1) / L ^ q = L ^ (-2 * (B + κ + 11)) := by rw [← Real.rpow_sub hLp, hqeq]
    rw [hsEq] at hminor hUdiv
    rw [hqeq] at hcomp
    linarith
  have hs5 : Real.sqrt 5 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hroot : Real.sqrt (bilinearDecay U V r) ≤ 3 * L ^ (-(B + κ + 11)) := by
    calc
      _ ≤ Real.sqrt (5 * L ^ (-2 * (B + κ + 11))) := Real.sqrt_le_sqrt hdec
      _ = Real.sqrt 5 * L ^ (-(B + κ + 11)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5), sqrt_rpow L _ hLp.le]
        congr 1
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs5 (Real.rpow_nonneg hLp.le _)
  calc
    _ ≤ 20 * K * L ^ κ * (3 * L ^ (-(B + κ + 11))) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = 60 * K * L ^ (-B - 11) := by
      have he : L ^ κ * L ^ (-(B + κ + 11)) = L ^ (-B - 11) := by
        rw [← Real.rpow_add hLp]
        congr 1
        ring
      calc
        _ = 60 * K * (L ^ κ * L ^ (-(B + κ + 11))) := by ring
        _ = _ := by rw [he]
    _ ≤ _ := rpow_cost_absorption L (60 * K) (-B - 2) (-B - 11) hL1 hKL (by linarith)
end
end Erdos821.S34Core
end

section
namespace Erdos821.S34Core
noncomputable section
theorem rpow_quot_product (L K a b c: ℝ) (hL: 0 < L) :
    L ^ a * (K * L ^ b) / L ^ c = K * L ^ (a + b - c) := by
  calc
    _ = K * (L ^ a * L ^ b / L ^ c) := by ring
    _ = _ := by rw [← Real.rpow_add hL, ← Real.rpow_sub hL]
set_option maxHeartbeats 800000 in
theorem major_power_precision (L K B q d C₄ hExp ξExp DExp ζ NA NB: ℝ) (Q: ℕ)
    (hL : 3 ≤ L) (hK : 0 < K) (hKL : 3 * K ≤ L)
    (hπL : 2 * (1 + 64 * Real.pi) ≤ L)
    (hB : 0 ≤ B) (hq : 0 ≤ q) (hC₄ : 0 ≤ C₄)
    (hhEq : hExp = comparisonPowerH B q C₄)
    (hξEq : ξExp = comparisonPowerXi B d hExp)
    (hDEq : DExp = comparisonPowerD B q ξExp)
    (hQ : (Q : ℝ) ≤ L ^ q) (hζ : |ζ| ≤ L ^ C₄)
    (hNA : NA ≤ L ^ (d + 1 + hExp)) (hNB : NB ≤ L ^ (d + 1 + hExp)) :
    (Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp) ≤ 1 ∧
    Real.sqrt ((NA + NB) * L ^ (-ξExp)) +
        (Q : ℝ) ^ 4 * (2 * L ^ (-hExp) * (|ζ| + 64 * Real.pi * L ^ q)) +
        3 * ((Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)) * Real.sqrt (Q : ℝ) ≤ L ^ (-B) := by
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hKle : K ≤ L := by linarith
  let ε := (Q : ℝ) ^ 2 * (K * L ^ (-DExp)) / L ^ (-ξExp)
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hQ2 : (Q : ℝ) ^ 2 ≤ L ^ (2 * q) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
    simpa only [rpow_nat_pow L q 2 hLp.le, Nat.cast_ofNat] using ht
  have hQ4 : (Q : ℝ) ^ 4 ≤ L ^ (4 * q) := by
    have ht := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 4
    simpa only [rpow_nat_pow L q 4 hLp.le, Nat.cast_ofNat] using ht
  have hε : ε ≤ K * L ^ (-B - q - 20) := by
    calc
      _ ≤ L ^ (2 * q) * (K * L ^ (-DExp)) / L ^ (-ξExp) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hQ2 (by positivity)) (by positivity)
      _ = _ := by
        rw [rpow_quot_product L K _ _ _ hLp]
        congr 1
        congr 1
        rw [hDEq]
        unfold comparisonPowerD
        ring
  have hε1 : ε ≤ 1 := by
    calc
      _ ≤ K * L ^ (-B - q - 20) := hε
      _ ≤ L ^ (0 : ℝ) := rpow_cost_absorption L K 0 (-B - q - 20) hL1 hKle (by linarith)
      _ = _ := Real.rpow_zero _
  have hdiscard : Real.sqrt ((NA + NB) * L ^ (-ξExp)) ≤ L ^ (-B - 2) := by
    have hm : (NA + NB) * L ^ (-ξExp) ≤ 2 * L ^ (-2 * B - 20) := by
      calc
        _ ≤ (2 * L ^ (d + 1 + hExp)) * L ^ (-ξExp) :=
          mul_le_mul_of_nonneg_right (by linarith [hNA, hNB]) (Real.rpow_nonneg hLp.le _)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hLp]
          congr 1
          congr 1
          rw [hξEq]
          unfold comparisonPowerXi
          ring
    have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc
      _ ≤ Real.sqrt (2 * L ^ (-2 * B - 20)) := Real.sqrt_le_sqrt hm
      _ = Real.sqrt 2 * L ^ (-B - 10) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_rpow L _ hLp.le]
        congr 1
        congr 1
        ring
      _ ≤ 2 * L ^ (-B - 10) := mul_le_mul_of_nonneg_right hs2 (Real.rpow_nonneg hLp.le _)
      _ ≤ _ := rpow_cost_absorption L 2 (-B - 2) (-B - 10) hL1 (by linarith) (by linarith)
  have hfreeze : (Q : ℝ) ^ 4 * (2 * L ^ (-hExp) * (|ζ| + 64 * Real.pi * L ^ q)) ≤ L ^ (-B - 2) := by
    have hC : |ζ| + 64 * Real.pi * L ^ q ≤ (1 + 64 * Real.pi) * L ^ (q + C₄) := by
      have hz : L ^ C₄ ≤ L ^ (q + C₄) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hq' : L ^ q ≤ L ^ (q + C₄) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have ht := mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 64 * Real.pi)
      nlinarith [hζ.trans hz]
    calc
      _ ≤ L ^ (4 * q) * (2 * L ^ (-hExp) * ((1 + 64 * Real.pi) * L ^ (q + C₄))) :=
        mul_le_mul hQ4 (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity) (by positivity)
      _ = (2 * (1 + 64 * Real.pi)) * L ^ (-B - 20) := by
        have he : L ^ (4 * q) * L ^ (-hExp) * L ^ (q + C₄) = L ^ (-B - 20) := by
          rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
          congr 1
          rw [hhEq]
          unfold comparisonPowerH
          ring
        calc
          _ = (2 * (1 + 64 * Real.pi)) * (L ^ (4 * q) * L ^ (-hExp) * L ^ (q + C₄)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := rpow_cost_absorption L _ (-B - 2) (-B - 20) hL1 hπL (by linarith)
  have hchar : 3 * ε * Real.sqrt (Q : ℝ) ≤ L ^ (-B - 2) := by
    have hrootQ : Real.sqrt (Q : ℝ) ≤ L ^ (q / 2) := by
      calc
        _ ≤ Real.sqrt (L ^ q) := Real.sqrt_le_sqrt hQ
        _ = _ := sqrt_rpow L q hLp.le
    calc
      _ ≤ 3 * (K * L ^ (-B - q - 20)) * L ^ (q / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hε (by norm_num)) hrootQ (Real.sqrt_nonneg _) (by positivity)
      _ = (3 * K) * L ^ (-B - q / 2 - 20) := by
        have he : L ^ (-B - q - 20) * L ^ (q / 2) = L ^ (-B - q / 2 - 20) := by
          rw [← Real.rpow_add hLp]
          congr 1
          ring
        calc
          _ = (3 * K) * (L ^ (-B - q - 20) * L ^ (q / 2)) := by ring
          _ = _ := by rw [he]
      _ ≤ _ := rpow_cost_absorption L (3 * K) (-B - 2) (-B - q / 2 - 20) hL1 hKL (by linarith)
  refine ⟨hε1, ?_⟩
  have hs := add_le_add (add_le_add hdiscard hfreeze) hchar
  have hlast := rpow_cost_absorption L 3 (-B) (-B - 2) hL1 hL (by linarith)
  exact hs.trans (by convert hlast using 1; ring)
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def integerBilinearConstant: ℝ :=
  Classical.choose (integer_bilinear_proof 4 (by norm_num))
theorem integerBilinearConstant_pos: 0 < integerBilinearConstant :=
  (Classical.choose_spec (integer_bilinear_proof 4 (by norm_num))).1
theorem sum_product_fibers {α β: Type} [Fintype α] [DecidableEq β]
    (P : α → β) (a : α → ℂ) (F : β → ℂ) :
    (∑ n ∈ Finset.univ.image P, (∑ x, if P x = n then a x else 0) * F n) =
      ∑ x, a x * F (P x) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hp : P x ∈ Finset.univ.image P := Finset.mem_image_of_mem P (Finset.mem_univ x)
  simp [ite_mul, hp]
theorem weighted_bilinear_reduction {α β: Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (P : α → ℤ) (R : β → ℤ) (f : α → ℂ) (g : β → ℂ)
    (U V N M θ η : ℝ) (u : ℤ) (r : ℕ) (H₁ H₂ : ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hθ : θ = (u : ℝ) / r + η) (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hP : ∀ x, N ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ N + 4 * U)
    (hR : ∀ y, M ≤ (R y : ℝ) ∧ (R y : ℝ) ≤ M + 4 * V)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hρ₁ : ∀ n ∈ Finset.univ.image P, (∑ x, if P x = n then w x else 0) ≤ H₁)
    (hρ₂ : ∀ n ∈ Finset.univ.image R, (∑ y, if R y = n then v y else 0) ≤ H₂) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)‖ ≤
        integerBilinearConstant * Real.sqrt H₁ * weightedFrameNorm w f *
          Real.sqrt H₂ * weightedFrameNorm v g *
          Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  let K := integerBilinearConstant
  have hK : 0 < K := integerBilinearConstant_pos
  have hbil := (Classical.choose_spec (integer_bilinear_proof 4 (by norm_num))).2
  let a : ℤ → ℂ := fun n => ∑ x, if P x = n then (w x : ℂ) * f x else 0
  let b : ℤ → ℂ := fun n => ∑ y, if R y = n then (v y : ℂ) * g y else 0
  have hcollapse₁ := Erdos821.S34.Proofs.finite_collapse_l2 w hw P f
    (Finset.univ.image P) H₁ hH₁ hρ₁
  have hcollapse₂ := Erdos821.S34.Proofs.finite_collapse_l2 v hv R g
    (Finset.univ.image R) H₂ hH₂ hρ₂
  have hnorm₁ : Real.sqrt (∑ n ∈ Finset.univ.image P, ‖a n‖ ^ 2) ≤
      Real.sqrt H₁ * weightedFrameNorm w f := by
    calc
      _ ≤ Real.sqrt (H₁ * ∑ x, w x * ‖f x‖ ^ 2) := Real.sqrt_le_sqrt hcollapse₁
      _ = _ := by rw [Real.sqrt_mul hH₁]; rfl
  have hnorm₂ : Real.sqrt (∑ n ∈ Finset.univ.image R, ‖b n‖ ^ 2) ≤
      Real.sqrt H₂ * weightedFrameNorm v g := by
    calc
      _ ≤ Real.sqrt (H₂ * ∑ y, v y * ‖g y‖ ^ 2) := Real.sqrt_le_sqrt hcollapse₂
      _ = _ := by rw [Real.sqrt_mul hH₂]; rfl
  have hsum : (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)) =
      ∑ n ∈ Finset.univ.image P, ∑ t ∈ Finset.univ.image R,
        a n * b t * e (θ * n * t) := by
    symm
    calc
      _ = ∑ n ∈ Finset.univ.image P, ∑ y,
          a n * ((v y : ℂ) * g y) * e (θ * n * R y) := by
        apply Finset.sum_congr rfl
        intro n _
        simp only [mul_assoc (a n)]
        rw [← Finset.mul_sum]
        have ht := sum_product_fibers R (fun y => (v y : ℂ) * g y)
          (fun t => e (θ * n * t))
        change a n * (∑ t ∈ Finset.univ.image R, b t * e (θ * n * t)) = _
        rw [show (∑ t ∈ Finset.univ.image R, b t * e (θ * n * t)) =
          ∑ y, (v y : ℂ) * g y * e (θ * n * R y) from ht]
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ y, ∑ x, ((w x : ℂ) * f x) *
          (((v y : ℂ) * g y) * e (θ * P x * R y)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        simpa only [a, mul_assoc] using sum_product_fibers P
          (fun x => (w x : ℂ) * f x)
          (fun n => ((v y : ℂ) * g y) * e (θ * n * R y))
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
  rw [hsum]
  have hp' : ∀ n ∈ Finset.univ.image P, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ N + 4 * U := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact hP x
  have hr' : ∀ n ∈ Finset.univ.image R, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ M + 4 * V := by
    intro n hn
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
    exact hR y
  have hb := hbil U V N M θ η u r (Finset.univ.image P) (Finset.univ.image R)
    a b hU hV hr hu hθ hη hp' hr'
  have hn : K * Real.sqrt (∑ n ∈ Finset.univ.image P, ‖a n‖ ^ 2) *
      Real.sqrt (∑ t ∈ Finset.univ.image R, ‖b t‖ ^ 2) ≤
      K * (Real.sqrt H₁ * weightedFrameNorm w f) *
        (Real.sqrt H₂ * weightedFrameNorm v g) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hnorm₁ hK.le) hnorm₂
      (Real.sqrt_nonneg _)
    exact mul_nonneg hK.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ht := hb.trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))
  convert ht using 1; ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem restricted_frame_norm_le {α: Type} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (f : α → ℂ) (s : Finset α) :
    weightedFrameNorm (fun x : ↥s => w x.val) (fun x => f x.val) ≤ weightedFrameNorm w f := by
  unfold weightedFrameNorm
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_coe_sort s (fun x => w x * ‖f x‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
    mul_nonneg (hw x) (sq_nonneg _)
theorem restricted_fiber_mass_le {α β: Type} [Fintype α] [DecidableEq β]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P : α → β) (s : Finset α) (n : β) :
    (∑ x : ↥s, if P x.val = n then w x.val else 0) ≤
      ∑ x, if P x = n then w x else 0 := by
  rw [Finset.sum_coe_sort s (fun x => if P x = n then w x else 0)]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro x _ _
  split_ifs
  · exact hw x
  · exact le_rfl
theorem bilinear_reduction_restricted {α β: Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (P : α → ℤ) (R : β → ℤ) (f : α → ℂ) (g : β → ℂ)
    (s : Finset α) (t : Finset β) (U V N M θ η : ℝ) (u : ℤ) (r : ℕ) (H₁ H₂ : ℝ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hr : 1 ≤ r) (hu : Nat.Coprime u.natAbs r)
    (hθ : θ = (u : ℝ) / r + η) (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hP : ∀ x ∈ s, N ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ N + 4 * U)
    (hR : ∀ y ∈ t, M ≤ (R y : ℝ) ∧ (R y : ℝ) ≤ M + 4 * V)
    (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hρ₁ : ∀ n ∈ s.image P, (∑ x, if P x = n then w x else 0) ≤ H₁)
    (hρ₂ : ∀ n ∈ t.image R, (∑ y, if R y = n then v y else 0) ≤ H₂) :
    ‖∑ x ∈ s, ∑ y ∈ t, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y)‖ ≤
      integerBilinearConstant * Real.sqrt H₁ * weightedFrameNorm w f *
        Real.sqrt H₂ * weightedFrameNorm v g *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  have hp (n : ℤ) (hn : n ∈ Finset.univ.image (fun x : ↥s => P x.val)) :
      (∑ x : ↥s, if P x.val = n then w x.val else 0) ≤ H₁ := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact (restricted_fiber_mass_le w hw P s (P x.val)).trans
      (hρ₁ _ (Finset.mem_image_of_mem P x.property))
  have hq (n : ℤ) (hn : n ∈ Finset.univ.image (fun y : ↥t => R y.val)) :
      (∑ y : ↥t, if R y.val = n then v y.val else 0) ≤ H₂ := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
    exact (restricted_fiber_mass_le v hv R t (R y.val)).trans
      (hρ₂ _ (Finset.mem_image_of_mem R y.property))
  have hb := weighted_bilinear_reduction
    (fun x : ↥s => w x.val) (fun y : ↥t => v y.val)
    (fun x => hw x.val) (fun y => hv y.val)
    (fun x => P x.val) (fun y => R y.val) (fun x => f x.val) (fun y => g y.val)
    U V N M θ η u r H₁ H₂ hU hV hr hu hθ hη
    (fun x => hP x.val x.property) (fun y => hR y.val y.property) hH₁ hH₂ hp hq
  have hs := restricted_frame_norm_le w hw f s
  have ht := restricted_frame_norm_le v hv g t
  have heq : (∑ x : ↥s, ∑ y : ↥t, (w x.val : ℂ) * (v y.val : ℂ) *
      f x.val * g y.val * e (θ * P x.val * R y.val)) =
      ∑ x ∈ s, ∑ y ∈ t, (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y) := by
    rw [Finset.sum_coe_sort s (fun x => ∑ y : ↥t, (w x : ℂ) * (v y.val : ℂ) *
      f x * g y.val * e (θ * P x * R y.val))]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_coe_sort t (fun y => (w x : ℂ) * (v y : ℂ) * f x * g y * e (θ * P x * R y))
  change ‖∑ x : ↥s, ∑ y : ↥t, (w x.val : ℂ) * (v y.val : ℂ) *
      f x.val * g y.val * e (θ * P x.val * R y.val)‖ ≤ _ at hb
  rw [heq] at hb
  apply hb.trans
  have hbase : 0 ≤ integerBilinearConstant * Real.sqrt H₁ :=
    mul_nonneg integerBilinearConstant_pos.le (Real.sqrt_nonneg _)
  have hleft := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hbase) (Real.sqrt_nonneg H₂)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hleft ht (Real.sqrt_nonneg _) (by
      exact mul_nonneg (mul_nonneg hbase (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    (Real.sqrt_nonneg _)
end
end Erdos821.S34Core
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P5Core
open Blueprint.Analytic
@[simp] theorem norm_mellin (n t : ℝ) : ‖mellin n t‖ = 1 := by
  simp [Blueprint.Analytic.mellin, Complex.norm_exp]
@[simp] theorem mellin_one (t : ℝ) : mellin 1 t = 1 := by
  simp [Blueprint.Analytic.mellin]
theorem mellin_mul (a b t: ℝ) (ha: 0 < a) (hb: 0 < b) :
    mellin (a * b) t = mellin a t * mellin b t := by
  simp [Blueprint.Analytic.mellin, Real.log_mul ha.ne' hb.ne', mul_add, Complex.exp_add]
theorem mellin_prod {ι: Type*} (s: Finset ι) (f: ι → ℝ) (t: ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : mellin (∏ i ∈ s, f i) t = ∏ i ∈ s, mellin (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      mellin_mul _ _ _ (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
theorem continuous_mellin (n: ℝ): Continuous (mellin n) := by
  unfold Blueprint.Analytic.mellin
  fun_prop
theorem continuous_dp (s: Finset ℕ) (c: ℕ → ℂ): Continuous (dp s c) := by
  unfold dp
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_mellin n))
end Erdos821.P5Core
end
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem atom_cap_on_range (G: PrimeGroups) (k: Fin G.size → ℕ)
    (s : Finset (Tuple G k)) (U H : ℝ) (hU : 0 < U) (hH : 0 ≤ H)
    (hlo : ∀ z ∈ s, U / 2 ≤ (product G k z : ℝ))
    (hρ : ∀ n : ℕ, 0 < n → rho G k n ≤ H / n) :
    ∀ n ∈ s.image (fun z => (product G k z : ℤ)),
      (∑ z, if (product G k z : ℤ) = n then tupleWeight G k z else 0) ≤ 2 * H / U := by
  intro n hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  have he : (∑ D, if (product G k D : ℤ) = (product G k z : ℤ) then tupleWeight G k D else 0) =
      rho G k (product G k z) := by
    simp only [rho, Int.natCast_inj]
  rw [he]
  calc
    _ ≤ H / product G k z := hρ _ (tuple_product_pos G k z)
    _ ≤ H / (U / 2) := div_le_div_of_nonneg_left hH (by linarith) (hlo z hz)
    _ = _ := by field_simp
theorem probability_bilinear_dyads (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (s : Finset (Tuple G a)) (t : Finset (Tuple G b))
    (f : Tuple G a → ℂ) (g : Tuple G b → ℂ) (U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hs : ∀ z ∈ s, U / 2 ≤ (product G a z : ℝ) ∧ (product G a z : ℝ) ≤ 4 * U)
    (ht : ∀ z ∈ t, V / 2 ≤ (product G b z : ℝ) ∧ (product G b z : ℝ) ≤ 4 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n) :
    ‖∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ *
        e (θ * product G a X * product G b Y)‖ ≤
      integerBilinearConstant * Real.sqrt (2 * H / U) * tupleNorm G a f *
        Real.sqrt (2 * H / V) * tupleNorm G b g *
        Real.sqrt (U + (1 + V / r) * (U + r * Real.log (2 * r))) := by
  have hUp : 0 < U := by linarith
  have hVp : 0 < V := by linarith
  let f' := fun X => f X * mellin (product G a X) ζ
  let g' := fun Y => g Y * mellin (product G b Y) ζ
  have hwa := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwb := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have hp (z : Tuple G a) (hz : z ∈ s) :
      U / 2 ≤ ((product G a z : ℤ) : ℝ) ∧ ((product G a z : ℤ) : ℝ) ≤ U / 2 + 4 * U := by
    norm_cast
    constructor
    · exact (hs z hz).1
    · linarith [(hs z hz).2]
  have hq (z : Tuple G b) (hz : z ∈ t) :
      V / 2 ≤ ((product G b z : ℤ) : ℝ) ∧ ((product G b z : ℤ) : ℝ) ≤ V / 2 + 4 * V := by
    norm_cast
    constructor
    · exact (ht z hz).1
    · linarith [(ht z hz).2]
  have hb := bilinear_reduction_restricted (tupleWeight G a) (tupleWeight G b) hwa hwb
    (fun X => (product G a X : ℤ)) (fun Y => (product G b Y : ℤ)) f' g' s t
    U V (U / 2) (V / 2) θ η u r (2 * H / U) (2 * H / V)
    hU hV hr hu hθ hη hp hq (by positivity) (by positivity)
    (atom_cap_on_range G a s U H hUp hH (fun z hz => (hs z hz).1) hρa)
    (atom_cap_on_range G b t V H hVp hH (fun z hz => (ht z hz).1) hρb)
  have heq : (∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
      f' X * g' Y * e (θ * (product G a X : ℤ) * (product G b Y : ℤ))) =
      ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ *
        e (θ * product G a X * product G b Y) := by
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    have hX : (0 : ℝ) < product G a X := by exact_mod_cast tuple_product_pos G a X
    have hY : (0 : ℝ) < product G b Y := by exact_mod_cast tuple_product_pos G b Y
    simp only [f', g', Erdos821.P5Core.mellin_mul _ _ ζ hX hY, Int.cast_natCast]
    ring
  rw [heq] at hb
  have hf : weightedFrameNorm (tupleWeight G a) f' = tupleNorm G a f := by
    simp only [weightedFrameNorm, tupleNorm, f', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]
  have hg : weightedFrameNorm (tupleWeight G b) g' = tupleNorm G b g := by
    simp only [weightedFrameNorm, tupleNorm, g', norm_mul, Erdos821.P5Core.norm_mellin, mul_one]
  rwa [hf, hg] at hb
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def tuplePhase (G: PrimeGroups) (a b: Fin G.size → ℕ) (θ ζ: ℝ)
    (X : Tuple G a) (Y : Tuple G b) : ℂ :=
  mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y)
theorem tuple_norm_nonneg (G: PrimeGroups) (k: Fin G.size → ℕ) (f: Tuple G k → ℂ) :
    0 ≤ tupleNorm G k f := Real.sqrt_nonneg _
theorem supported_tuple_bilinear (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (f : Tuple G a → ℂ) (g : Tuple G b → ℂ) (U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ))
    (hf : ∀ X, f X ≠ 0 → U / 2 ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 4 * U)
    (hg : ∀ Y, g Y ≠ 0 → V / 2 ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 4 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n) :
    ‖expect G a (fun X => expect G b (fun Y => f X * g Y * tuplePhase G a b θ ζ X Y))‖ ≤
      4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) *
        tupleNorm G a f * tupleNorm G b g := by
  let s := Finset.univ.filter (fun X => f X ≠ 0)
  let t := Finset.univ.filter (fun Y => g Y ≠ 0)
  have hs (X : Tuple G a) (hX : X ∈ s) := hf X (Finset.mem_filter.mp hX).2
  have ht (Y : Tuple G b) (hY : Y ∈ t) := hg Y (Finset.mem_filter.mp hY).2
  have hb := probability_bilinear_dyads G a b s t f g U V H θ η ζ u r
    hU hV hH hr hu hθ hη hs ht hρa hρb
  have heq : expect G a (fun X => expect G b (fun Y => f X * g Y * tuplePhase G a b θ ζ X Y)) =
      ∑ X ∈ s, ∑ Y ∈ t, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
        f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
    unfold expect tuplePhase
    simp only [Finset.mul_sum]
    symm
    calc
      _ = ∑ X ∈ s, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
          f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
        apply Finset.sum_congr rfl
        intro X _
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro Y _ hn
        have hy : g Y = 0 := by simpa [t] using hn
        simp [hy]
      _ = ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) *
          f X * g Y * mellin (product G a X * product G b Y) ζ * e (θ * product G a X * product G b Y) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro X _ hn
        have hx : f X = 0 := by simpa [s] using hn
        simp [hx]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro X _
        apply Finset.sum_congr rfl
        intro Y _
        ring
  rw [heq]
  apply hb.trans
  have hdec := bilinear_scale_sqrt_bound U V r H (by linarith) (by linarith)
    (by exact_mod_cast hr) hH
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdec integerBilinearConstant_pos.le) (tuple_norm_nonneg G a f))
        (tuple_norm_nonneg G b g)
  convert hm using 1 <;> ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem kernel_dyadic_localization (G: PrimeGroups) (k: Fin G.size → ℕ)
    (Q : ℕ) (h ξ U : ℝ) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (D X : ℕ) (hD : 0 < D) (hX : 0 < X)
    (hlo : U ≤ (X : ℝ)) (hhi : (X : ℝ) ≤ 2 * U)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    U / 2 ≤ (D : ℝ) ∧ (D : ℝ) ≤ 4 * U := by
  have hloc := abs_lt.mp (kernel_log_localization G k Q h ξ hh D X hne)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hl : Real.log X - Real.log 2 ≤ Real.log D := by linarith [hloc.1]
  have hu : Real.log D ≤ Real.log X + Real.log 2 := by linarith [hloc.2]
  have hel := Real.exp_le_exp.mpr hl
  have heu := Real.exp_le_exp.mpr hu
  rw [Real.exp_sub, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at hel
  rw [Real.exp_add, Real.exp_log hXR, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log hDR] at heu
  constructor <;> linarith
theorem transpose_apply_dyadic_support (G: PrimeGroups) (k: Fin G.size → ℕ)
    (Q : ℕ) (h ξ U : ℝ) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (f : Tuple G k → ℂ) (hf : ∀ X, f X ≠ 0 → U ≤ (product G k X : ℝ) ∧ (product G k X : ℝ) ≤ 2 * U)
    (D : Tuple G k) (hne : cellTransposeApply G k Q h ξ f D ≠ 0) :
    U / 2 ≤ (product G k D : ℝ) ∧ (product G k D : ℝ) ≤ 4 * U := by
  unfold cellTransposeApply expect at hne
  obtain ⟨X, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hK : cellKernel G k Q h ξ (product G k D) (product G k X) ≠ 0 := by
    intro hz
    simp only [hz, zero_mul, mul_zero] at ht
    exact ht rfl
  have hF : f X ≠ 0 := by
    intro hz
    simp only [hz, mul_zero] at ht
    exact ht rfl
  exact kernel_dyadic_localization G k Q h ξ U hh hh2 _ _
    (tuple_product_pos G k D) (tuple_product_pos G k X) (hf X hF).1 (hf X hF).2 hK
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem sum_quad_reorder {α β γ δ M: Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm
theorem transpose_kernel_pairing {α β: Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (K : α → α → ℂ) (H : β → β → ℂ)
    (f : β → ℂ) (g : α → ℂ) (phase : α → β → ℂ) :
    (∑ X, ∑ Y, (w X : ℂ) * (v Y : ℂ) * star (f Y) * g X *
      (∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) * K D X * H E Y * phase D E)) =
      ∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) *
        (∑ X, (w X : ℂ) * K D X * g X) *
        (∑ Y, (v Y : ℂ) * H E Y * star (f Y)) * phase D E := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_quad_reorder]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem dyadic_comparison_bilinear (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ U V H θ η ζ : ℝ) (u : ℤ) (r : ℕ)
    (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hH : 0 ≤ H) (hr : 1 ≤ r)
    (hu : Nat.Coprime u.natAbs r) (hθ : θ = (u : ℝ) / r + η)
    (hη : |η| ≤ (r : ℝ) ^ (-2 : ℤ)) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (hg : ∀ X, g X ≠ 0 → U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hf : ∀ Y, f Y ≠ 0 → V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hρa : ∀ n : ℕ, 0 < n → rho G a n ≤ H / n)
    (hρb : ∀ n : ℕ, 0 < n → rho G b n ≤ H / n)
    (hFrameA : ∀ F : Tuple G a → ℂ, tupleNorm G a (cellTransposeApply G a Q h ξ F) ≤ 2 * tupleNorm G a F)
    (hFrameB : ∀ F : Tuple G b → ℂ, tupleNorm G b (cellTransposeApply G b Q h ξ F) ≤ 2 * tupleNorm G b F) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      20 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) * tupleNorm G b f * tupleNorm G a g := by
  let phase := tuplePhase G a b θ ζ
  let R := expect G b (fun Y => expect G a (fun X => star (f Y) * g X * phase X Y))
  let C := expect G b (fun Y => expect G a (fun X => star (f Y) * g X *
    expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E))))
  let A := cellTransposeApply G a Q h ξ g
  let B := cellTransposeApply G b Q h ξ (fun Y => star (f Y))
  have hdecomp : comparisonError G a b Q h ξ θ ζ f g = R - C := by
    simp only [comparisonError, R, C, phase, tuplePhase, expect, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hR_eq : R = expect G a (fun X => expect G b (fun Y => g X * star (f Y) * phase X Y)) := by
    simp only [R, expect, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    ring
  have hC_eq : C = expect G a (fun D => expect G b (fun E => A D * B E * phase D E)) := by
    have ht := transpose_kernel_pairing (tupleWeight G a) (tupleWeight G b)
      (fun D X => cellKernel G a Q h ξ (product G a D) (product G a X))
      (fun E Y => cellKernel G b Q h ξ (product G b E) (product G b Y)) f g phase
    have hleft : C = (∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X *
        (∑ D, ∑ E, (tupleWeight G a D : ℂ) * (tupleWeight G b E : ℂ) *
          cellKernel G a Q h ξ (product G a D) (product G a X) *
          cellKernel G b Q h ξ (product G b E) (product G b Y) * phase D E)) := by
      simp only [C, expect, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X _
      apply Finset.sum_congr rfl
      intro Y _
      apply Finset.sum_congr rfl
      intro D _
      apply Finset.sum_congr rfl
      intro E _
      ring
    rw [hleft, ht]
    simp only [A, B, cellTransposeApply, expect, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro E _
    apply Finset.sum_congr rfl
    intro Y _
    apply Finset.sum_congr rfl
    intro X _
    ring
  have hg' (X : Tuple G a) (hX : g X ≠ 0) :
      U / 2 ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 4 * U := by
    have hx := hg X hX
    constructor <;> linarith
  have hf' (Y : Tuple G b) (hY : star (f Y) ≠ 0) :
      V / 2 ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 4 * V := by
    have hy := hf Y (by intro hz; simp [hz] at hY)
    constructor <;> linarith
  have hA (D : Tuple G a) (hD : A D ≠ 0) := transpose_apply_dyadic_support G a Q h ξ U hh hh2 g hg D hD
  have hB (E : Tuple G b) (hE : B E ≠ 0) :
      V / 2 ≤ (product G b E : ℝ) ∧ (product G b E : ℝ) ≤ 4 * V := by
    apply transpose_apply_dyadic_support G b Q h ξ V hh hh2 (fun Y => star (f Y)) _ E hE
    intro Y hY
    exact hf Y (by intro hz; simp [hz] at hY)
  have hrb := supported_tuple_bilinear G a b g (fun Y => star (f Y)) U V H θ η ζ u r
    hU hV hH hr hu hθ hη hg' hf' hρa hρb
  rw [← hR_eq, tupleNorm_star] at hrb
  have hcb := supported_tuple_bilinear G a b A B U V H θ η ζ u r
    hU hV hH hr hu hθ hη hA hB hρa hρb
  rw [← hC_eq] at hcb
  have hAn : tupleNorm G a A ≤ 2 * tupleNorm G a g := hFrameA g
  have hBn : tupleNorm G b B ≤ 2 * tupleNorm G b f := by
    simpa only [B, tupleNorm_star] using hFrameB (fun Y => star (f Y))
  have hk : 0 ≤ 4 * integerBilinearConstant * H * Real.sqrt (bilinearDecay U V r) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) integerBilinearConstant_pos.le) hH) (Real.sqrt_nonneg _)
  have hc_bound := hcb.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hAn hk) hBn (tuple_norm_nonneg G b B)
      (mul_nonneg hk (mul_nonneg (by norm_num) (tuple_norm_nonneg G a g))))
  rw [hdecomp]
  have hn := (norm_sub_le R C).trans (add_le_add hrb hc_bound)
  convert hn using 1; ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
theorem frame_apply_expansion {α κ γ: Type} [Fintype α] [Fintype γ]
    [DecidableEq κ] (w : α → ℝ) (c : α → κ) (χ : γ → α → ℂ)
    (ξ : ℝ) (X : α) (b : γ) (hret : ξ ≤ frameCellMass w c (c X)) :
    frameCellApply w c χ ξ (χ b) X =
      ∑ a, (frameCellMass w c (c X) : ℂ)⁻¹ * χ a X *
        (∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0) := by
  unfold frameCellApply
  calc
    _ = ∑ D, ∑ a, (frameCellMass w c (c X) : ℂ)⁻¹ * χ a X *
        (if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0) := by
      apply Finset.sum_congr rfl
      intro D _
      by_cases hD : c D = c X
      · simp only [frameCellKernel, hD, hret, and_self, ite_true,
          Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      · simp [frameCellKernel, hD]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
theorem frame_reproduction {α κ γ: Type} [Fintype α] [Fintype γ]
    [DecidableEq κ] (w : α → ℝ) (c : α → κ) (χ : γ → α → ℂ)
    (ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hχ : ∀ a x, ‖χ a x‖ ≤ 1) (X : α) (b : γ)
    (hret : ξ ≤ frameCellMass w c (c X))
    (hdiag : (∑ D, if c D = c X then
      (w D : ℂ) * star (χ b D) * χ b D else 0) = (frameCellMass w c (c X) : ℂ))
    (hgram : ∀ a : γ, a ≠ b →
      ‖∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0‖ ≤ δ) :
    ‖frameCellApply w c χ ξ (χ b) X - χ b X‖ ≤ (Fintype.card γ : ℝ) * δ / ξ := by
  let ν := frameCellMass w c (c X)
  let F := fun a : γ => (ν : ℂ)⁻¹ * χ a X *
    (∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0)
  have hν : 0 < ν := hξ.trans_le hret
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hb : F b = χ b X := by
    change (ν : ℂ)⁻¹ * χ b X *
      (∑ D, if c D = c X then (w D : ℂ) * star (χ b D) * χ b D else 0) = χ b X
    rw [hdiag]
    change (ν : ℂ)⁻¹ * χ b X * (ν : ℂ) = χ b X
    field_simp
  have heq : frameCellApply w c χ ξ (χ b) X - χ b X = ∑ a ∈ Finset.univ.erase b, F a := by
    rw [frame_apply_expansion w c χ ξ X b hret]
    change (∑ a, F a) - χ b X = _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), hb, add_sub_cancel_right]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ Finset.univ.erase b, ‖F a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.univ.erase b, δ / ξ := by
      apply Finset.sum_le_sum
      intro a ha
      have hab := (Finset.mem_erase.mp ha).1
      dsimp [F]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
      calc
        _ ≤ ν⁻¹ * 1 * δ := mul_le_mul
          (mul_le_mul_of_nonneg_left (hχ a X) (inv_nonneg.mpr hν.le)) (hgram a hab)
          (norm_nonneg _) (by positivity)
        _ ≤ ξ⁻¹ * δ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by
            simpa only [one_div] using one_div_le_one_div_of_le hξ hret) hδ
        _ = _ := by ring
    _ ≤ (Fintype.card γ : ℝ) * δ / ξ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.erase b).card : ℝ) ≤ (Fintype.card γ : ℝ) := by
        exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := b))
      calc
        _ ≤ (Fintype.card γ : ℝ) * (δ / ξ) := mul_le_mul_of_nonneg_right hc (div_nonneg hδ hξ.le)
        _ = _ := by ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem tuple_product_coprime (G: PrimeGroups) (k: Fin G.size → ℕ)
    (r : ℕ) (hr : 0 < r)
    (hp : ∀ g, 0 < k g → ∀ p ∈ G.primes g, r < p) (z : Tuple G k) :
    Nat.Coprime (product G k z) r := by
  unfold product
  apply Nat.coprime_prod_left_iff.mpr
  intro g _
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  exact Nat.coprime_of_lt_prime hr.ne' (hp g (by have hj := j.isLt; omega) (z g j).val (z g j).property)
    (G.prime g (z g j).val (z g j).property)
theorem charValue_norm_of_coprime {Q: ℕ} (χ: CharacterIndex Q) (n: ℕ)
    (hn : Nat.Coprime n (χ.1.val + 1)) : ‖charValue χ n‖ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime n (χ.1.val + 1)).mpr hn
  simpa only [charValue, IsUnit.unit_spec] using χ.2.unit_norm_eq_one hu.unit
theorem cell_character_reproduction (G: PrimeGroups) (k: Fin G.size → ℕ)
    (Q : ℕ) (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q)
    (hunit : ∀ z : Tuple G k, Nat.Coprime (product G k z) (χ.1.val + 1))
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ ψ ∈ primitiveCharacters Q, ψ ≠ χ →
      ‖expect G k (fun z => if cell h (product G k z) = j then
        star (charValue ψ (product G k z)) * charValue χ (product G k z) else 0)‖ ≤ δ)
    (X : Tuple G k) (hret : ξ ≤ cellMass G k h (cell h (product G k X))) :
    ‖cellApply G k Q h ξ (fun z => charValue χ (product G k z)) X -
        charValue χ (product G k X)‖ ≤ (Q : ℝ) ^ 2 * δ / ξ := by
  let w := tupleWeight G k
  let c := fun z : Tuple G k => cell h (product G k z)
  let chars := fun a : ↥(primitiveCharacters Q) => fun z : Tuple G k =>
    charValue a.val (product G k z)
  let b : ↥(primitiveCharacters Q) := ⟨χ, hχ⟩
  have hdiag : (∑ D, if c D = c X then
      (w D : ℂ) * star (chars b D) * chars b D else 0) = (frameCellMass w c (c X) : ℂ) := by
    simp only [frameCellMass, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro D _
    have hn := charValue_norm_of_coprime χ (product G k D) (hunit D)
    have hs : star (chars b D) * chars b D = 1 := by
      change star (charValue χ (product G k D)) * charValue χ (product G k D) = 1
      simp only [Complex.star_def, Complex.conj_mul', hn]
      norm_num
    split_ifs
    · rw [mul_assoc, hs, mul_one]
    · simp
  have hg (a : ↥(primitiveCharacters Q)) (hab : a ≠ b) :
      ‖∑ D, if c D = c X then (w D : ℂ) * star (chars a D) * chars b D else 0‖ ≤ δ := by
    have ha : a.val ≠ χ := fun he => hab (Subtype.ext he)
    simpa only [expect, w, c, chars, b, mul_ite, mul_zero, mul_assoc] using
      hgram (c X) hret a.val a.property ha
  have ht := frame_reproduction w c chars ξ δ hξ hδ
    (fun a D => primitiveCharacterTask_proof.2 Q a.val (product G k D)) X b hret hdiag hg
  have hk (D : Tuple G k) : frameCellKernel w c chars ξ D X =
      cellKernel G k Q h ξ (product G k D) (product G k X) := by
    unfold frameCellKernel
    change (if c D = c X ∧ ξ ≤ cellMass G k h (c X) then
      (cellMass G k h (c X) : ℂ)⁻¹ *
        ∑ a : ↥(primitiveCharacters Q), star (charValue a.val (product G k D)) *
          charValue a.val (product G k X) else 0) = _
    unfold cellKernel
    change (if cell h (product G k D) = cell h (product G k X) ∧ ξ ≤ cellMass G k h (cell h (product G k X)) then _ else _) = _
    split_ifs
    · congr 1
      exact Finset.sum_coe_sort (primitiveCharacters Q)
        (fun a => star (charValue a (product G k D)) * charValue a (product G k X))
    · rfl
  have he : frameCellApply w c chars ξ (chars b) X =
      cellApply G k Q h ξ (fun z => charValue χ (product G k z)) X := by
    simp only [frameCellApply, cellApply, expect, hk, w, chars, b, mul_assoc]
  rw [he] at ht
  change ‖cellApply G k Q h ξ (fun z => charValue χ (product G k z)) X -
    charValue χ (product G k X)‖ ≤ _ at ht
  apply ht.trans
  have hc : (Fintype.card ↥(primitiveCharacters Q) : ℝ) ≤ (Q : ℝ) ^ 2 := by
    simpa only [Fintype.card_coe] using (show ((primitiveCharacters Q).card : ℝ) ≤ (Q : ℝ) ^ 2 by
      exact_mod_cast primitiveCharacterTask_proof.1 Q)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hδ) hξ.le
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
theorem weighted_l1_le_l2 {α: Type*} [Fintype α] (w: α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hprob : ∑ x, w x = 1) (f : α → ℂ) :
    (∑ x, w x * ‖f x‖) ≤ Real.sqrt (∑ x, w x * ‖f x‖ ^ 2) := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * ‖f x‖) (f := w) (g := fun x => w x * ‖f x‖ ^ 2)
    (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  rw [hprob, one_mul] at hc
  have hn : 0 ≤ ∑ x, w x * ‖f x‖ := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (norm_nonneg _)
  have he : 0 ≤ ∑ x, w x * ‖f x‖ ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hs := Real.sq_sqrt he
  nlinarith [Real.sqrt_nonneg (∑ x, w x * ‖f x‖ ^ 2)]
theorem independent_pairing_bound {α β: Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (f : β → ℂ) (g : α → ℂ) (R : α → β → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hR : ∀ x y, ‖R x y‖ ≤ E) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ ≤
      E * Real.sqrt (∑ x, w x * ‖g x‖ ^ 2) * Real.sqrt (∑ y, v y * ‖f y‖ ^ 2) := by
  have hlw := weighted_l1_le_l2 w hw hwprob g
  have hlv := weighted_l1_le_l2 v hv hvprob f
  calc
    _ ≤ ∑ x, ∑ y, ‖(w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ∑ x, ∑ y, E * (w x * ‖g x‖) * (v y * ‖f y‖) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw x), abs_of_nonneg (hv y)]
      have h := mul_le_mul_of_nonneg_left (hR x y)
        (mul_nonneg (mul_nonneg (mul_nonneg (hw x) (hv y)) (norm_nonneg (f y))) (norm_nonneg (g x)))
      convert h using 1; ring
    _ = E * (∑ x, w x * ‖g x‖) * (∑ y, v y * ‖f y‖) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlw hE) hlv
        (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) (norm_nonneg _)) (by positivity)
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
theorem product_reproduction_error (a b A B: ℂ) (ε: ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hA : ‖A - a‖ ≤ ε) (hB : ‖B - b‖ ≤ ε) : ‖A * B - a * b‖ ≤ 3 * ε := by
  have hnA : ‖A‖ ≤ 1 + ε := by
    have hn : ‖A‖ ≤ ‖A - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (A - a) a
    linarith
  have he : A * B - a * b = (A - a) * b + A * (B - b) := by ring
  rw [he]
  calc
    _ ≤ ‖(A - a) * b‖ + ‖A * (B - b)‖ := norm_add_le _ _
    _ = ‖A - a‖ * ‖b‖ + ‖A‖ * ‖B - b‖ := by simp only [norm_mul]
    _ ≤ ε * 1 + (1 + ε) * ε := add_le_add
      (mul_le_mul hA hb (norm_nonneg _) hε)
      (mul_le_mul hnA hB (norm_nonneg _) (by linarith))
    _ ≤ _ := by nlinarith
theorem finite_character_reproduction_error {γ: Type} [Fintype γ]
    (coeff a b A B : γ → ℂ) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ha : ∀ c, ‖a c‖ ≤ 1) (hb : ∀ c, ‖b c‖ ≤ 1)
    (hA : ∀ c, ‖A c - a c‖ ≤ ε) (hB : ∀ c, ‖B c - b c‖ ≤ ε) :
    ‖(∑ c, coeff c * A c * B c) - ∑ c, coeff c * a c * b c‖ ≤
      3 * ε * (∑ c, ‖coeff c‖) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, ‖coeff c * A c * B c - coeff c * a c * b c‖ := norm_sum_le _ _
    _ ≤ ∑ c, 3 * ε * ‖coeff c‖ := by
      apply Finset.sum_le_sum
      intro c _
      have he : coeff c * A c * B c - coeff c * a c * b c =
          coeff c * (A c * B c - a c * b c) := by ring
      rw [he, norm_mul]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (product_reproduction_error _ _ _ _ ε hε hε1 (ha c) (hb c) (hA c) (hB c)) (norm_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm
theorem kernel_multiplier_freeze {α β: Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (K : α → ℂ) (H : β → ℂ) (M phase : α → β → ℂ) (M₀ : ℂ)
    (E CA CB : ℝ) (hE : 0 ≤ E) (hCA : 0 ≤ CA)
    (hK : (∑ x, w x * ‖K x‖) ≤ CA) (hH : (∑ y, v y * ‖H y‖) ≤ CB)
    (hphase : ∀ x y, ‖phase x y‖ ≤ 1)
    (hM : ∀ x y, K x ≠ 0 → H y ≠ 0 → ‖M x y - M₀‖ ≤ E) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * K x * H y *
        (M x y - M₀) * phase x y‖ ≤ E * CA * CB := by
  calc
    _ ≤ ∑ x, ∑ y, ‖(w x : ℂ) * (v y : ℂ) * K x * H y * (M x y - M₀) * phase x y‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
    _ ≤ ∑ x, ∑ y, E * (w x * ‖K x‖) * (v y * ‖H y‖) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases hk : K x = 0
      · simp [hk]
      by_cases hh : H y = 0
      · simp [hh]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw x), abs_of_nonneg (hv y)]
      have hn : 0 ≤ w x * v y * ‖K x‖ * ‖H y‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw x) (hv y)) (norm_nonneg _)) (norm_nonneg _)
      have ht := mul_le_mul
        (mul_le_mul_of_nonneg_left (hM x y hk hh) hn) (hphase x y)
        (norm_nonneg _) (mul_nonneg hn hE)
      convert ht using 1; ring
    _ = E * (∑ x, w x * ‖K x‖) * (∑ y, v y * ‖H y‖) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hK hE) hH
      (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) (norm_nonneg _)) (mul_nonneg hE hCA)
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem sum_triple_reorder {α β γ M: Type*} [Fintype α] [Fintype β]
    [Fintype γ] [AddCommMonoid M] (F : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
theorem finite_character_kernel_integral {α β γ: Type} [Fintype α] [Fintype β] [Fintype γ]
    (w : α → ℝ) (v : β → ℝ) (K : α → ℂ) (H : β → ℂ)
    (coeff : γ → ℂ) (χ : γ → α → ℂ) (ψ : γ → β → ℂ) :
    (∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) * K D * H E *
      (∑ c, coeff c * χ c D * ψ c E)) =
      ∑ c, coeff c * (∑ D, (w D : ℂ) * K D * χ c D) *
        (∑ E, (v E : ℂ) * H E * ψ c E) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_triple_reorder]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro D _
  ring
theorem rational_kernel_reproduction (hfourier: RationalFourierTask)
    (hind : PrimitiveInductionTask) (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q r : ℕ) (u : ℤ) (h ξ ε : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : Tuple G a) (Y : Tuple G b)
    (hcopA : ∀ D : Tuple G a, Nat.Coprime (product G a D) r)
    (hcopB : ∀ E : Tuple G b, Nat.Coprime (product G b E) r)
    (hrepA : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G a Q h ξ (fun D => charValue χ (product G a D)) X - charValue χ (product G a X)‖ ≤ ε)
    (hrepB : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G b Q h ξ (fun E => charValue χ (product G b E)) Y - charValue χ (product G b Y)‖ ≤ ε) :
    ‖expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
        e ((u : ℝ) * (product G a D * product G b E) / r))) -
      e ((u : ℝ) * (product G a X * product G b Y) / r)‖ ≤
        3 * ε * Real.sqrt (r.totient : ℝ) := by
  obtain ⟨coeff, hcoeff, hexp⟩ := hfourier r u hr
  let A := fun ψ : DirichletCharacter ℂ r =>
    expect G a (fun D => cellKernel G a Q h ξ (product G a D) (product G a X) * ψ (product G a D : ZMod r))
  let B := fun ψ : DirichletCharacter ℂ r =>
    expect G b (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y) * ψ (product G b E : ZMod r))
  let vA := fun ψ : DirichletCharacter ℂ r => ψ (product G a X : ZMod r)
  let vB := fun ψ : DirichletCharacter ℂ r => ψ (product G b Y : ZMod r)
  have ha (ψ : DirichletCharacter ℂ r) : ‖A ψ - vA ψ‖ ≤ ε := by
    obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
    have he (D : Tuple G a) : charValue χ (product G a D) = ψ (product G a D : ZMod r) := hψ _ (hcopA D)
    have ht := hrepA χ hχ
    simpa only [cellApply, A, vA, he] using ht
  have hb (ψ : DirichletCharacter ℂ r) : ‖B ψ - vB ψ‖ ≤ ε := by
    obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
    have he (E : Tuple G b) : charValue χ (product G b E) = ψ (product G b E : ZMod r) := hψ _ (hcopB E)
    have ht := hrepB χ hχ
    simpa only [cellApply, B, vB, he] using ht
  have hphase (D : Tuple G a) (E : Tuple G b) :
      e ((u : ℝ) * (product G a D * product G b E) / r) =
        ∑ ψ, coeff ψ * ψ (product G a D : ZMod r) * ψ (product G b E : ZMod r) := by
    have ht := hexp (product G a D * product G b E) ((hcopA D).mul_left (hcopB E))
    simpa only [Nat.cast_mul, map_mul, mul_assoc] using ht
  have hraw : e ((u : ℝ) * (product G a X * product G b Y) / r) = ∑ ψ, coeff ψ * vA ψ * vB ψ := hphase X Y
  have hintegral : expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
      e ((u : ℝ) * (product G a D * product G b E) / r))) = ∑ ψ, coeff ψ * A ψ * B ψ := by
    simp only [hphase, expect, Finset.mul_sum]
    have ht := finite_character_kernel_integral (tupleWeight G a) (tupleWeight G b)
      (fun D => cellKernel G a Q h ξ (product G a D) (product G a X))
      (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y))
      coeff (fun ψ D => ψ (product G a D : ZMod r)) (fun ψ E => ψ (product G b E : ZMod r))
    simpa only [A, B, expect, Finset.mul_sum, mul_assoc] using ht
  rw [hintegral, hraw]
  exact (finite_character_reproduction_error coeff vA vB A B ε hε hε1
    (fun ψ => ψ.norm_le_one _) (fun ψ => ψ.norm_le_one _) ha hb).trans
      (mul_le_mul_of_nonneg_left hcoeff (by positivity))
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def unitPhase (t: ℝ): ℂ := Complex.exp (Complex.I * t)
theorem norm_unitPhase (t: ℝ): ‖unitPhase t‖ = 1 := by
  simp [unitPhase, Complex.norm_exp]
theorem unitPhase_add (s t: ℝ): unitPhase (s + t) = unitPhase s * unitPhase t := by
  simp only [unitPhase, Complex.ofReal_add, mul_add, Complex.exp_add]
theorem norm_unitPhase_sub (s t: ℝ): ‖unitPhase s - unitPhase t‖ ≤ |s - t| := by
  have he : unitPhase s - unitPhase t = unitPhase t * (unitPhase (s - t) - 1) := by
    rw [mul_sub, ← unitPhase_add]
    congr 1
    · congr 1
      ring
    · ring
  rw [he, norm_mul, norm_unitPhase, one_mul]
  simpa only [unitPhase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))
def logMultiplier (ζ β v: ℝ): ℂ := unitPhase (ζ * v + 2 * Real.pi * β * Real.exp v)
theorem norm_logMultiplier (ζ β v: ℝ): ‖logMultiplier ζ β v‖ = 1 := norm_unitPhase _
theorem exp_difference_bound (u v H: ℝ) (hu: u ≤ H) (hv: v ≤ H) :
    |Real.exp v - Real.exp u| ≤ Real.exp H * |v - u| := by
  have hb : ∀ t ∈ Set.Iic H, ‖deriv Real.exp t‖ ≤ Real.exp H := by
    intro t ht
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact Real.exp_le_exp.mpr ht
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t (_ht : t ∈ Set.Iic H) => Real.differentiableAt_exp) hb
      (convex_Iic H) hu hv)
theorem logMultiplier_difference (ζ β u v H: ℝ) (hu: u ≤ H) (hv: v ≤ H) :
    ‖logMultiplier ζ β v - logMultiplier ζ β u‖ ≤
      (|ζ| + 2 * Real.pi * |β| * Real.exp H) * |v - u| := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hβ : 0 ≤ 2 * Real.pi * |β| := by positivity
  calc
    _ ≤ |(ζ * v + 2 * Real.pi * β * Real.exp v) -
          (ζ * u + 2 * Real.pi * β * Real.exp u)| := norm_unitPhase_sub _ _
    _ = |ζ * (v - u) + (2 * Real.pi * β) * (Real.exp v - Real.exp u)| := by congr 1; ring
    _ ≤ |ζ * (v - u)| + |(2 * Real.pi * β) * (Real.exp v - Real.exp u)| := abs_add_le _ _
    _ = |ζ| * |v - u| + (2 * Real.pi * |β|) * |Real.exp v - Real.exp u| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hπ]
    _ ≤ |ζ| * |v - u| + (2 * Real.pi * |β|) * (Real.exp H * |v - u|) := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (exp_difference_bound u v H hu hv) hβ)
    _ = _ := by ring
end
end Erdos821.S34Core
end

section
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem norm_e (t: ℝ): ‖e t‖ = 1 := by simp [e, Complex.norm_exp]
theorem rational_phase_split (n θ β ζ: ℝ) (u: ℤ) (r: ℕ)
    (hn : 0 < n) (hθ : θ = (u : ℝ) / r + β) :
    mellin n ζ * e (θ * n) = logMultiplier ζ β (Real.log n) * e ((u : ℝ) * n / r) := by
  unfold Blueprint.Analytic.mellin e logMultiplier unitPhase
  rw [Real.exp_log hn, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hθ]
  push_cast
  ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
theorem dyadic_log_multiplier_error (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ U V S β ζ : ℝ) (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S) (hβ : |β| * (U * V) ≤ 2 * S)
    (X D : Tuple G a) (Y E : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hK : cellKernel G a Q h ξ (product G a D) (product G a X) ≠ 0)
    (hH : cellKernel G b Q h ξ (product G b E) (product G b Y) ≠ 0) :
    ‖logMultiplier ζ β (Real.log (product G a D * product G b E)) -
        logMultiplier ζ β (Real.log (product G a X * product G b Y))‖ ≤
      2 * h * (|ζ| + 64 * Real.pi * S) := by
  have hD := kernel_dyadic_localization G a Q h ξ U hh hh2 _ _
    (tuple_product_pos G a D) (tuple_product_pos G a X) hX.1 hX.2 hK
  have hE := kernel_dyadic_localization G b Q h ξ V hh hh2 _ _
    (tuple_product_pos G b E) (tuple_product_pos G b Y) hY.1 hY.2 hH
  have ppos (k : Fin G.size → ℕ) (z : Tuple G k) : (0 : ℝ) < product G k z := by
    exact_mod_cast tuple_product_pos G k z
  have hprodD : (product G a D : ℝ) * product G b E ≤ 16 * (U * V) := by
    have ht := mul_le_mul hD.2 hE.2 (ppos b E).le (by positivity : 0 ≤ 4 * U)
    nlinarith
  have hprodX : (product G a X : ℝ) * product G b Y ≤ 16 * (U * V) := by
    have ht := mul_le_mul hX.2 hY.2 (ppos b Y).le (by positivity : 0 ≤ 2 * U)
    nlinarith
  have htop : 0 < 16 * (U * V) := by positivity
  have hlogD : Real.log (product G a D * product G b E) ≤ Real.log (16 * (U * V)) :=
    Real.log_le_log (mul_pos (ppos a D) (ppos b E)) hprodD
  have hlogX : Real.log (product G a X * product G b Y) ≤ Real.log (16 * (U * V)) :=
    Real.log_le_log (mul_pos (ppos a X) (ppos b Y)) hprodX
  have hlogdist : |Real.log (product G a D * product G b E) -
      Real.log (product G a X * product G b Y)| ≤ 2 * h := by
    rw [Real.log_mul (ppos a D).ne' (ppos b E).ne', Real.log_mul (ppos a X).ne' (ppos b Y).ne']
    have hlA := (kernel_log_localization G a Q h ξ hh _ _ hK).le
    have hlB := (kernel_log_localization G b Q h ξ hh _ _ hH).le
    calc
      _ = |(Real.log (product G a D) - Real.log (product G a X)) +
        (Real.log (product G b E) - Real.log (product G b Y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * h := by linarith
  have hcoeff : |ζ| + 2 * Real.pi * |β| * Real.exp (Real.log (16 * (U * V))) ≤
      |ζ| + 64 * Real.pi * S := by
    rw [Real.exp_log htop]
    have ht := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 32 * Real.pi)
    nlinarith
  have ht := logMultiplier_difference ζ β _ _ (Real.log (16 * (U * V))) hlogX hlogD
  have he := mul_le_mul hcoeff hlogdist (abs_nonneg _) (by positivity : 0 ≤ |ζ| + 64 * Real.pi * S)
  exact ht.trans (by convert he using 1; ring)
set_option maxHeartbeats 800000 in
theorem dyadic_multiplier_freeze (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ U V S β ζ : ℝ) (u : ℤ) (r : ℕ)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S) (hβ : |β| * (U * V) ≤ 2 * S)
    (X : Tuple G a) (Y : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V) :
    ‖expect G a (fun D => expect G b (fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
      (logMultiplier ζ β (Real.log (product G a D * product G b E)) -
        logMultiplier ζ β (Real.log (product G a X * product G b Y))) *
      e ((u : ℝ) * (product G a D * product G b E) / r)))‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) := by
  have hwa := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwb := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have ht := kernel_multiplier_freeze (tupleWeight G a) (tupleWeight G b) hwa hwb
    (fun D => cellKernel G a Q h ξ (product G a D) (product G a X))
    (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y))
    (fun D E => logMultiplier ζ β (Real.log (product G a D * product G b E)))
    (fun D E => e ((u : ℝ) * (product G a D * product G b E) / r))
    (logMultiplier ζ β (Real.log (product G a X * product G b Y)))
    (2 * h * (|ζ| + 64 * Real.pi * S)) ((Q : ℝ) ^ 2) ((Q : ℝ) ^ 2)
    (by positivity) (sq_nonneg _)
    (kernel_l1_bound G a Q h ξ hξ _) (kernel_l1_bound G b Q h ξ hξ _)
    (fun D E => (norm_e _).le)
    (fun D E hK hH => dyadic_log_multiplier_error G a b Q h ξ U V S β ζ hh hh2 hU hV hS hβ X D Y E hX hY hK hH)
  convert ht using 1
  · simp only [expect, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro E _
    ring
  · ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def comparisonScalar (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (X : Tuple G a) (Y : Tuple G b) : ℂ :=
  expect G a (fun D => expect G b (fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * tuplePhase G a b θ ζ D E))
theorem major_retained_comparison (hfourier: RationalFourierTask) (hind: PrimitiveInductionTask)
    (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q r : ℕ) (u : ℤ)
    (h ξ U V S θ β ζ ε : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S)
    (hθ : θ = (u : ℝ) / r + β) (hβ : |β| * (U * V) ≤ 2 * S)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : Tuple G a) (Y : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hcopA : ∀ D : Tuple G a, Nat.Coprime (product G a D) r)
    (hcopB : ∀ E : Tuple G b, Nat.Coprime (product G b E) r)
    (hrepA : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G a Q h ξ (fun D => charValue χ (product G a D)) X - charValue χ (product G a X)‖ ≤ ε)
    (hrepB : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G b Q h ξ (fun E => charValue χ (product G b E)) Y - charValue χ (product G b Y)‖ ≤ ε) :
    ‖tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) + 3 * ε * Real.sqrt (r.totient : ℝ) := by
  let rational := fun D : Tuple G a => fun E : Tuple G b =>
    e ((u : ℝ) * (product G a D * product G b E) / r)
  let M := fun D : Tuple G a => fun E : Tuple G b =>
    logMultiplier ζ β (Real.log (product G a D * product G b E))
  let I := expect G a (fun D => expect G b (fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * rational D E))
  have hsplit (D : Tuple G a) (E : Tuple G b) : tuplePhase G a b θ ζ D E = M D E * rational D E := by
    have hD : (0 : ℝ) < product G a D := by exact_mod_cast tuple_product_pos G a D
    have hE : (0 : ℝ) < product G b E := by exact_mod_cast tuple_product_pos G b E
    simpa only [tuplePhase, M, rational, mul_assoc] using
      rational_phase_split ((product G a D : ℝ) * product G b E) θ β ζ u r (mul_pos hD hE) hθ
  have hfreeze_eq : comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I =
      expect G a (fun D => expect G b (fun E =>
        cellKernel G a Q h ξ (product G a D) (product G a X) *
        cellKernel G b Q h ξ (product G b E) (product G b Y) *
        (M D E - M X Y) * rational D E)) := by
    simp only [comparisonScalar, I, expect, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro E _
    rw [hsplit]
    ring
  have hfreeze : ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) := by
    rw [hfreeze_eq]
    exact dyadic_multiplier_freeze G a b Q h ξ U V S β ζ u r hh hh2 hξ hU hV hS hβ X Y hX hY
  have hrepro : ‖I - rational X Y‖ ≤ 3 * ε * Real.sqrt (r.totient : ℝ) :=
    rational_kernel_reproduction hfourier hind G a b Q r u h ξ ε hr hrQ hε hε1 X Y hcopA hcopB hrepA hrepB
  have heq : tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y =
      M X Y * (rational X Y - I) - (comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I) := by
    rw [hsplit]
    ring
  rw [heq]
  have hnM : ‖M X Y‖ = 1 := norm_logMultiplier _ _ _
  calc
    _ ≤ ‖M X Y * (rational X Y - I)‖ + ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ := norm_sub_le _ _
    _ = ‖I - rational X Y‖ + ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ := by
      rw [norm_mul, hnM, one_mul, norm_sub_rev]
    _ ≤ _ := by linarith [hrepro, hfreeze]
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open scoped Classical
namespace Erdos821.S34Core
noncomputable section
theorem weighted_event_pairing {α: Type} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (event : α → Prop) (F : α → ℂ) :
    ‖∑ x, if event x then (w x : ℂ) * F x else 0‖ ≤
      Real.sqrt (∑ x, if event x then w x else 0) * weightedFrameNorm w F := by
  let v := fun x => if event x then w x else 0
  have hv (x : α) : 0 ≤ v x := by dsimp [v]; split_ifs <;> first | exact hw x | exact le_rfl
  have hc := Erdos821.S34.Proofs.norm_weighted_sum_sq v hv F
  have he : (∑ x, v x * ‖F x‖ ^ 2) ≤ ∑ x, w x * ‖F x‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    dsimp [v]
    split_ifs
    · rfl
    · simpa only [zero_mul] using mul_nonneg (hw x) (sq_nonneg ‖F x‖)
  have hm : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hv x
  have he0 : 0 ≤ ∑ x, w x * ‖F x‖ ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hsq := hc.trans (mul_le_mul_of_nonneg_left he hm)
  have hn : ‖∑ x, (v x : ℂ) * F x‖ ≤ Real.sqrt ((∑ x, v x) * (∑ x, w x * ‖F x‖ ^ 2)) := by
    have hs := Real.sq_sqrt (mul_nonneg hm he0)
    nlinarith [Real.sqrt_nonneg ((∑ x, v x) * (∑ x, w x * ‖F x‖ ^ 2))]
  rw [Real.sqrt_mul hm] at hn
  simpa only [v, apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, weightedFrameNorm] using hn
theorem independent_event_pairing {α β: Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (EA : α → Prop) (EB : β → Prop) (f : β → ℂ) (g : α → ℂ)
    (R : α → β → ℂ) (hR : ∀ x y, ‖R x y‖ ≤ 1) :
    ‖∑ x, ∑ y, if EA x ∨ EB y then
      (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0‖ ≤
      Real.sqrt ((∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0)) *
        weightedFrameNorm w g * weightedFrameNorm v f := by
  let W := fun p : α × β => w p.1 * v p.2
  let F := fun p : α × β => star (f p.2) * g p.1 * R p.1 p.2
  have hW (p : α × β) : 0 ≤ W p := mul_nonneg (hw p.1) (hv p.2)
  have hmass : (∑ p : α × β, if EA p.1 ∨ EB p.2 then W p else 0) ≤
      (∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0) := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x, ∑ y, ((if EA x then w x else 0) * v y + w x * (if EB y then v y else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        dsimp [W]
        by_cases ha : EA x <;> by_cases hb : EB y <;>
          simp [ha, hb, mul_nonneg (hw x) (hv y)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hwprob, hvprob]
        ring
  have henergy : (∑ p : α × β, W p * ‖F p‖ ^ 2) ≤
      (∑ x, w x * ‖g x‖ ^ 2) * (∑ y, v y * ‖f y‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    change w x * v y * ‖star (f y) * g x * R x y‖ ^ 2 ≤
      w x * ‖g x‖ ^ 2 * (v y * ‖f y‖ ^ 2)
    rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow]
    have hs : ‖R x y‖ ^ 2 ≤ 1 := by nlinarith [hR x y, norm_nonneg (R x y)]
    have hm := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (mul_nonneg (hw x) (hv y)) (mul_nonneg (sq_nonneg ‖f y‖) (sq_nonneg ‖g x‖)))
    convert hm using 1 <;> ring
  have ht := weighted_event_pairing W hW (fun p => EA p.1 ∨ EB p.2) F
  have hmask : (∑ p : α × β, @ite ℝ (EA p.1 ∨ EB p.2)
      (Classical.propDecidable _) (W p) 0) =
      ∑ p : α × β, if EA p.1 ∨ EB p.2 then W p else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : EA p.1 ∨ EB p.2 <;> simp [hp]
  rw [hmask] at ht
  have hnorm : weightedFrameNorm W F ≤ weightedFrameNorm w g * weightedFrameNorm v f := by
    unfold weightedFrameNorm
    calc
      _ ≤ Real.sqrt ((∑ x, w x * ‖g x‖ ^ 2) * (∑ y, v y * ‖f y‖ ^ 2)) := Real.sqrt_le_sqrt henergy
      _ = _ := Real.sqrt_mul (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)) _
  have hb := ht.trans (mul_le_mul (Real.sqrt_le_sqrt hmass) hnorm
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simp only [Fintype.sum_prod_type, W, F, Complex.ofReal_mul] at hb
  convert hb using 1 <;>
    simp only [mul_assoc]
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open scoped Classical
namespace Erdos821.S34Core
noncomputable section
theorem finite_comparison_of_pointwise {α β: Type} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1)
    (EA : α → Prop) (EB : β → Prop) (raw comparison : α → β → ℂ)
    (E : ℝ) (hE : 0 ≤ E) (hraw : ∀ x y, ‖raw x y‖ ≤ 1)
    (hzero : ∀ x y, EA x ∨ EB y → comparison x y = 0)
    (hpoint : ∀ x y, ¬ EA x → ¬ EB y → ‖raw x y - comparison x y‖ ≤ E)
    (f : β → ℂ) (g : α → ℂ) :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x *
        (raw x y - comparison x y)‖ ≤
      (Real.sqrt ((∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0)) + E) *
        weightedFrameNorm w g * weightedFrameNorm v f := by
  let R := fun x y => if EA x ∨ EB y then 0 else raw x y - comparison x y
  have hR (x : α) (y : β) : ‖R x y‖ ≤ E := by
    dsimp [R]
    split_ifs with he
    · simpa only [norm_zero] using hE
    · exact hpoint x y (fun hx => he (Or.inl hx)) (fun hy => he (Or.inr hy))
  have hbad := independent_event_pairing w v hw hv hwprob hvprob EA EB f g raw hraw
  have hgood := independent_pairing_bound w v hw hv hwprob hvprob f g R E hE hR
  change ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ ≤
    E * weightedFrameNorm w g * weightedFrameNorm v f at hgood
  have heq : (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * (raw x y - comparison x y)) =
      (∑ x, ∑ y, if EA x ∨ EB y then
        (w x : ℂ) * (v y : ℂ) * star (f y) * g x * raw x y else 0) +
      (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : EA x ∨ EB y
    · simp [R, he, hzero x y he]
    · simp [R, he]
  rw [heq]
  have hn := (norm_add_le _ _).trans (add_le_add hbad hgood)
  convert hn using 1; ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
namespace Erdos821.S34Core
theorem discarded_cell_mass {α κ: Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (ξ : ℝ) (hξ : 0 ≤ ξ) :
    (∑ x, if frameCellMass w cell (cell x) < ξ then w x else 0) ≤
      ((Finset.univ.image cell).card : ℝ) * ξ := by
  rw [Erdos821.S34.Proofs.sum_filter_partition Finset.univ cell]
  calc
    _ ≤ ∑ _ ∈ Finset.univ.image cell, ξ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : frameCellMass w cell j < ξ
      · calc
          _ = ∑ x ∈ Finset.univ.filter (fun x => cell x = j), w x := by
            apply Finset.sum_congr rfl
            intro x hx
            have heq := (Finset.mem_filter.mp hx).2
            simp [heq, hj]
          _ = frameCellMass w cell j := by rw [Finset.sum_filter]; rfl
          _ ≤ ξ := hj.le
      · have hz : (∑ x ∈ Finset.univ.filter (fun x => cell x = j),
            if frameCellMass w cell (cell x) < ξ then w x else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have heq := (Finset.mem_filter.mp hx).2
          simp [heq, hj]
        rw [hz]
        exact hξ
    _ = _ := by simp
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open scoped Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def occupiedProductCells (G: PrimeGroups) (k: Fin G.size → ℕ) (h: ℝ): ℕ :=
  (Finset.univ.image (fun z : Tuple G k => cell h (product G k z))).card
theorem discarded_tuple_mass_bound (G: PrimeGroups) (k: Fin G.size → ℕ)
    (h ξ : ℝ) (hξ : 0 ≤ ξ) :
    (∑ z, if cellMass G k h (cell h (product G k z)) < ξ then tupleWeight G k z else 0) ≤
      (occupiedProductCells G k h : ℝ) * ξ := by
  exact discarded_cell_mass (tupleWeight G k) (fun z => cell h (product G k z)) ξ hξ
theorem comparisonScalar_zero_discarded (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (X : Tuple G a) (Y : Tuple G b)
    (hdisc : cellMass G a h (cell h (product G a X)) < ξ ∨
      cellMass G b h (cell h (product G b Y)) < ξ) :
    comparisonScalar G a b Q h ξ θ ζ X Y = 0 := by
  rcases hdisc with ha | hb
  · have hnot := not_le_of_gt ha
    simp [comparisonScalar, cellKernel, expect, hnot]
  · have hnot := not_le_of_gt hb
    simp [comparisonScalar, cellKernel, expect, hnot]
theorem comparison_error_scalar_pairing (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ) :
    comparisonError G a b Q h ξ θ ζ f g =
      ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X *
        (tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y) := by
  simp only [comparisonError, comparisonScalar, tuplePhase, expect, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring
theorem dyadic_major_comparison (hfourier: RationalFourierTask) (hind: PrimitiveInductionTask)
    (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q r : ℕ) (u : ℤ)
    (h ξ U V S θ β ζ δ : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hS : 0 ≤ S)
    (hθ : θ = (u : ℝ) / r + β) (hβ : |β| * (U * V) ≤ 2 * S)
    (hδ : 0 ≤ δ) (hε1 : (Q : ℝ) ^ 2 * δ / ξ ≤ 1)
    (hMass : ∀ g, 0 < mass G g)
    (hPrimeA : ∀ g, 0 < a g → ∀ p ∈ G.primes g, Q < p)
    (hPrimeB : ∀ g, 0 < b g → ∀ p ∈ G.primes g, Q < p)
    (hGramA : ∀ j χ ψ, χ ∈ primitiveCharacters Q → ψ ∈ primitiveCharacters Q → χ ≠ ψ →
      ‖expect G a (fun z => if cell h (product G a z) = j then
        star (charValue χ (product G a z)) * charValue ψ (product G a z) else 0)‖ ≤ δ)
    (hGramB : ∀ j χ ψ, χ ∈ primitiveCharacters Q → ψ ∈ primitiveCharacters Q → χ ≠ ψ →
      ‖expect G b (fun z => if cell h (product G b z) = j then
        star (charValue χ (product G b z)) * charValue ψ (product G b z) else 0)‖ ≤ δ)
    (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hg : ∀ X, g X ≠ 0 → U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hf : ∀ Y, f Y ≠ 0 → V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      (Real.sqrt (((occupiedProductCells G a h : ℝ) + occupiedProductCells G b h) * ξ) +
        (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) +
        3 * ((Q : ℝ) ^ 2 * δ / ξ) * Real.sqrt (Q : ℝ)) * tupleNorm G b f * tupleNorm G a g := by
  let EA := fun X : Tuple G a => cellMass G a h (cell h (product G a X)) < ξ
  let EB := fun Y : Tuple G b => cellMass G b h (cell h (product G b Y)) < ξ
  let valid := fun X : Tuple G a => fun Y : Tuple G b =>
    (U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U) ∧
    (V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
  let raw := fun X Y => if valid X Y then tuplePhase G a b θ ζ X Y else 0
  let comp := fun X Y => if valid X Y then comparisonScalar G a b Q h ξ θ ζ X Y else 0
  let ε := (Q : ℝ) ^ 2 * δ / ξ
  let E := (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) + 3 * ε * Real.sqrt (Q : ℝ)
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg (sq_nonneg _) hδ) hξ.le
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have cop (k : Fin G.size → ℕ) (hp : ∀ g, 0 < k g → ∀ p ∈ G.primes g, Q < p)
      (s : ℕ) (hs : 1 ≤ s) (hsQ : s ≤ Q) (z : Tuple G k) : Nat.Coprime (product G k z) s := by
    apply tuple_product_coprime G k s (by omega) _ z
    intro g hg p hpg
    exact lt_of_le_of_lt hsQ (hp g hg p hpg)
  have repA (X : Tuple G a) (hX : ¬ EA X) (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q) :
      ‖cellApply G a Q h ξ (fun D => charValue χ (product G a D)) X - charValue χ (product G a X)‖ ≤ ε := by
    apply cell_character_reproduction G a Q h ξ δ hξ hδ χ hχ
    · intro D
      have hl := χ.1.isLt
      exact cop a hPrimeA (χ.1.val + 1) (by omega) (by omega) D
    · intro j _ ψ hψ hne
      exact hGramA j ψ χ hψ hχ hne
    · exact le_of_not_gt hX
  have repB (Y : Tuple G b) (hY : ¬ EB Y) (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q) :
      ‖cellApply G b Q h ξ (fun D => charValue χ (product G b D)) Y - charValue χ (product G b Y)‖ ≤ ε := by
    apply cell_character_reproduction G b Q h ξ δ hξ hδ χ hχ
    · intro D
      have hl := χ.1.isLt
      exact cop b hPrimeB (χ.1.val + 1) (by omega) (by omega) D
    · intro j _ ψ hψ hne
      exact hGramB j ψ χ hψ hχ hne
    · exact le_of_not_gt hY
  have hraw (X : Tuple G a) (Y : Tuple G b) : ‖raw X Y‖ ≤ 1 := by
    dsimp [raw]
    split_ifs
    · simp only [tuplePhase, norm_mul, Erdos821.P5Core.norm_mellin, norm_e, one_mul, le_refl]
    · simp
  have hzero (X : Tuple G a) (Y : Tuple G b) (hd : EA X ∨ EB Y) : comp X Y = 0 := by
    dsimp [comp]
    split_ifs
    · exact comparisonScalar_zero_discarded G a b Q h ξ θ ζ X Y hd
    · rfl
  have hpoint (X : Tuple G a) (Y : Tuple G b) (hX : ¬ EA X) (hY : ¬ EB Y) : ‖raw X Y - comp X Y‖ ≤ E := by
    by_cases hv : valid X Y
    · simp only [raw, comp, ite_eq_left hv]
      have ht := major_retained_comparison hfourier hind G a b Q r u h ξ U V S θ β ζ ε hr hrQ
        hh hh2 hξ (by linarith) (by linarith) hS hθ hβ hε hε1 X Y hv.1 hv.2
        (cop a hPrimeA r hr hrQ) (cop b hPrimeB r hr hrQ) (repA X hX) (repB Y hY)
      apply ht.trans
      have htot : (r.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.totient_le r).trans hrQ
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot) (by positivity))
    · simp only [raw, comp, ite_eq_right hv, sub_self, norm_zero]
      exact hE
  have hprobA : (∑ X, tupleWeight G a X) = 1 := tuple_law_sum (coreGroups G) a hMass
  have hprobB : (∑ Y, tupleWeight G b Y) = 1 := tuple_law_sum (coreGroups G) b hMass
  have hwA := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwB := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have ht := finite_comparison_of_pointwise (tupleWeight G a) (tupleWeight G b) hwA hwB hprobA hprobB
    EA EB raw comp E hE hraw hzero hpoint f g
  have heq : comparisonError G a b Q h ξ θ ζ f g =
      ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X * (raw X Y - comp X Y) := by
    rw [comparison_error_scalar_pairing]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hx : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U
    · by_cases hy : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V
      · simp [raw, comp, valid, hx, hy]
      · have hz : f Y = 0 := by by_contra hn; exact hy (hf Y hn)
        simp [hz]
    · have hz : g X = 0 := by by_contra hn; exact hx (hg X hn)
      simp [hz]
  rw [← heq] at ht
  change ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
    (Real.sqrt ((∑ X, if EA X then tupleWeight G a X else 0) + (∑ Y, if EB Y then tupleWeight G b Y else 0)) + E) *
      tupleNorm G a g * tupleNorm G b f at ht
  have hmass := add_le_add (discarded_tuple_mass_bound G a h ξ hξ.le) (discarded_tuple_mass_bound G b h ξ hξ.le)
  have hmass' : ((∑ X, if EA X then tupleWeight G a X else 0) + (∑ Y, if EB Y then tupleWeight G b Y else 0)) ≤
      ((occupiedProductCells G a h : ℝ) + occupiedProductCells G b h) * ξ := by
    convert hmass using 1; ring
  have hn := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (Real.sqrt_le_sqrt hmass') (le_refl E)) (tuple_norm_nonneg G a g))
    (tuple_norm_nonneg G b f))
  convert hn using 1; dsimp [E, ε]; ring
end
end Erdos821.S34Core
end

section
open scoped BigOperators Classical
open scoped Classical
namespace Erdos821.S34Core
noncomputable section
open Blueprint.Analytic
def occupiedDyads (G: PrimeGroups) (k: Fin G.size → ℕ): Finset ℤ :=
  Finset.univ.image (fun z : Tuple G k => dyadIndex (product G k z))
def dyadRestriction (G: PrimeGroups) (k: Fin G.size → ℕ) (j: ℤ)
    (f : Tuple G k → ℂ) (z : Tuple G k) : ℂ :=
  if dyadIndex (product G k z) = j then f z else 0
theorem dyadRestriction_norm_le (G: PrimeGroups) (k: Fin G.size → ℕ)
    (j : ℤ) (f : Tuple G k → ℂ) :
    tupleNorm G k (dyadRestriction G k j f) ≤ tupleNorm G k f := by
  unfold tupleNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro z _
  unfold dyadRestriction
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    exact mul_nonneg (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z) (sq_nonneg _)
theorem dyadRestriction_support (G: PrimeGroups) (k: Fin G.size → ℕ)
    (j : ℤ) (f : Tuple G k → ℂ) (z : Tuple G k) (hne : dyadRestriction G k j f z ≠ 0) :
    dyadScale j ≤ (product G k z : ℝ) ∧ (product G k z : ℝ) ≤ 2 * dyadScale j := by
  have heq : dyadIndex (product G k z) = j := by
    by_contra hn
    simp [dyadRestriction, hn] at hne
  have hs := product_in_dyad _ (tuple_product_pos G k z)
  rw [heq] at hs
  exact ⟨hs.1, hs.2.le⟩
theorem sum_quad_finset_reorder {α β γ δ M: Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ) (F : α → β → γ → δ → M) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d := by
  calc
    _ = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ v, F a b c d :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, ∑ d ∈ v, F a b c d := Finset.sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, F a b c d :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm
theorem scalar_pairing_partition {α β κ η: Type} [Fintype α] [Fintype β]
    [DecidableEq κ] [DecidableEq η] (w : α → ℝ) (v : β → ℝ)
    (c : α → κ) (d : β → η) (f : β → ℂ) (g : α → ℂ) (R : α → β → ℂ) :
    (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y) =
      ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d,
        ∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (if d y = k then f y else 0) *
          (if c x = j then g x else 0) * R x y := by
  symm
  calc
    _ = ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d, ∑ x, ∑ y,
        if c x = j ∧ d y = k then (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hc : c x = j <;> by_cases hd : d y = k <;> simp [hc, hd]
    _ = ∑ x, ∑ y, ∑ j ∈ Finset.univ.image c, ∑ k ∈ Finset.univ.image d,
        if c x = j ∧ d y = k then (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0 :=
      sum_quad_finset_reorder _ _ _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hc := Finset.mem_image_of_mem c (Finset.mem_univ x)
      have hd := Finset.mem_image_of_mem d (Finset.mem_univ y)
      simp [ite_and, hc, hd]
theorem comparison_dyadic_partition (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ) :
    comparisonError G a b Q h ξ θ ζ f g =
      ∑ j ∈ occupiedDyads G a, ∑ k ∈ occupiedDyads G b,
        comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g) := by
  simp only [comparison_error_scalar_pairing, occupiedDyads, dyadRestriction]
  exact scalar_pairing_partition (tupleWeight G a) (tupleWeight G b)
    (fun X => dyadIndex (product G a X)) (fun Y => dyadIndex (product G b Y)) f g
    (fun X Y => tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y)
theorem comparison_bound_from_dyads (G: PrimeGroups) (a b: Fin G.size → ℕ)
    (Q : ℕ) (h ξ θ ζ E : ℝ) (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hE : 0 ≤ E)
    (hdyad : ∀ j ∈ occupiedDyads G a, ∀ k ∈ occupiedDyads G b,
      ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g)‖ ≤
        E * tupleNorm G b (dyadRestriction G b k f) * tupleNorm G a (dyadRestriction G a j g)) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      ((occupiedDyads G a).card : ℝ) * (occupiedDyads G b).card * E * tupleNorm G b f * tupleNorm G a g := by
  rw [comparison_dyadic_partition]
  calc
    _ ≤ ∑ j ∈ occupiedDyads G a, ∑ k ∈ occupiedDyads G b,
        ‖comparisonError G a b Q h ξ θ ζ (dyadRestriction G b k f) (dyadRestriction G a j g)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j ∈ occupiedDyads G a, ∑ _k ∈ occupiedDyads G b, E * tupleNorm G b f * tupleNorm G a g := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      apply (hdyad j hj k hk).trans
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (dyadRestriction_norm_le G b k f) hE)
        (dyadRestriction_norm_le G a j g) (tuple_norm_nonneg G a (dyadRestriction G a j g))
        (mul_nonneg hE (tuple_norm_nonneg G b f))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
end
end Erdos821.S34Core
end

section
namespace Erdos821.S34Core
theorem scaled_dirichlet_approximation (α Z S: ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (hZS : 1 ≤ Z / S) :
    ∃ (u : ℤ) (r : ℕ) (β : ℝ),
      1 ≤ r ∧ Nat.Coprime u.natAbs r ∧ (r : ℝ) ≤ Z / S ∧
      α = (u : ℝ) / r + β ∧ |β| ≤ (r : ℝ) ^ (-2 : ℤ) ∧ |β| * Z ≤ 2 * S / r := by
  let N := ⌊Z / S⌋₊
  have hN : 0 < N := by
    have hn : 1 ≤ N := Nat.le_floor (by simpa using hZS)
    omega
  obtain ⟨q, hq, hqr⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  have hr : 0 < (q.den : ℝ) := by exact_mod_cast Rat.pos q
  have hNle : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqr
  have hNfloor : (N : ℝ) ≤ Z / S := Nat.floor_le (by positivity)
  have hNnext : Z / S < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcast : (q : ℝ) = (q.num : ℝ) / q.den := by exact Rat.cast_def q
  refine ⟨q.num, q.den, α - q, by exact_mod_cast Rat.pos q,
    q.reduced, hNle.trans hNfloor, ?_, ?_, ?_⟩
  · rw [← hcast]
    ring
  · calc
      _ ≤ 1 / (((N : ℝ) + 1) * q.den) := hq
      _ ≤ 1 / (q.den : ℝ) ^ 2 := by
        apply one_div_le_one_div_of_le (sq_pos_of_pos hr)
        nlinarith
      _ = _ := by simp [zpow_neg, one_div]
  · have hmul : Z ≤ ((N : ℝ) + 1) * S := ((div_lt_iff₀ hS).mp hNnext).le
    have hden : 0 < ((N : ℝ) + 1) * q.den := by positivity
    calc
      _ ≤ (1 / (((N : ℝ) + 1) * q.den)) * Z := mul_le_mul_of_nonneg_right hq hZ.le
      _ = Z / (((N : ℝ) + 1) * q.den) := by ring
      _ ≤ S / q.den := by
        apply (div_le_iff₀ hden).mpr
        field_simp
        nlinarith
      _ ≤ 2 * S / q.den := by
        apply div_le_div_of_nonneg_right _ hr.le
        linarith
end Erdos821.S34Core
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset
variable {K: ℕ}
theorem bijective_reduce {P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime) {S: ℕ} [NeZero S]
    (hS : ∏ p ∈ P, p = S) : Function.Bijective (reduce hS) := by
  have : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(hP p p.2).ne_zero⟩
  have hinj : Function.Injective (reduce hS) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hdvd : ∏ p ∈ P, p ∣ x.val := by
      refine prod_primes_dvd _ (fun p hp => (hP p hp).prime) fun p hp => ?_
      have := congrFun hx ⟨p, hp⟩
      rwa [reduce_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at this
    rw [hS] at hdvd
    exact (ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  rw [Fintype.card_pi, ZMod.card, ← hS, ← prod_coe_sort]
  exact prod_congr rfl fun p _ => (ZMod.card _).symm
open scoped Classical in
theorem card_rows_eq {P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime) {S: ℕ} [NeZero S]
    (hS : ∏ p ∈ P, p = S) {m : ℕ → ℕ} (hm : ∀ p ∈ P, m p ≤ p) :
    #{r : ZMod S × ZMod S | IsCoprime r.1 r.2 ∧
        ∀ p ∈ P, localLine p ((r.1.val : ZMod p), (r.2.val : ZMod p)) = m p} =
      ∏ p ∈ P, (p - 1) := by
  have : ∀ p : P, NeZero (p : ℕ) := fun p => ⟨(hP p p.2).ne_zero⟩
  have hψ := bijective_reduce hP hS
  set ψ := reduce hS
  set B : ∀ p : P, Finset (ZMod p × ZMod p) := fun p => {z | z ≠ 0 ∧ localLine p z = m p}
  have hco : ∀ u c : ZMod S, IsCoprime u c ↔ ∀ p : P, (ψ u p, ψ c p) ≠ 0 := by
    intro u c
    constructor
    · rintro ⟨a, b, hab⟩ p h
      have := Fact.mk (hP p p.2)
      have h' := congrFun (congrArg ψ hab) p
      simp only [map_add, map_mul, map_one, Pi.add_apply, Pi.mul_apply, Pi.one_apply,
        Prod.mk_eq_zero.1 h, mul_zero, add_zero] at h'
      exact zero_ne_one h'
    · intro h
      have hp : ∀ p : P, IsCoprime (ψ u p) (ψ c p) := by
        intro p
        have := Fact.mk (hP p p.2)
        by_cases hu : ψ u p = 0
        · have hc : ψ c p ≠ 0 := fun hc => h p (by rw [hu, hc]; rfl)
          exact ⟨0, (ψ c p)⁻¹, by simp [hc]⟩
        · exact ⟨(ψ u p)⁻¹, 0, by simp [hu]⟩
      choose a b hab using hp
      obtain ⟨a', ha'⟩ := hψ.2 a
      obtain ⟨b', hb'⟩ := hψ.2 b
      refine ⟨a', b', hψ.1 ?_⟩
      rw [map_add, map_mul, map_mul, map_one, ha', hb']
      exact funext hab
  have hmem : ∀ r : ZMod S × ZMod S, (IsCoprime r.1 r.2 ∧
      ∀ p ∈ P, localLine p ((r.1.val : ZMod p), (r.2.val : ZMod p)) = m p) ↔
        (fun p => (ψ r.1 p, ψ r.2 p)) ∈ Fintype.piFinset B := by
    intro r
    simp only [hco, Fintype.mem_piFinset, B, mem_filter, mem_univ, true_and, ψ, reduce_apply,
      Subtype.forall, forall_and]
  rw [← prod_coe_sort, ← prod_congr rfl fun (p : P) _ => card_localLine_eq (hP p p.2) (hm p p.2),
    ← Fintype.card_piFinset]
  refine card_nbij (fun r p => (ψ r.1 p, ψ r.2 p)) (fun r hr => ?_) (fun r _ r' _ h => ?_)
    (fun x hx => ?_)
  · exact (hmem r).1 (mem_filter.1 hr).2
  · exact Prod.ext (hψ.1 (funext fun p => congrArg Prod.fst (congrFun h p)))
      (hψ.1 (funext fun p => congrArg Prod.snd (congrFun h p)))
  · obtain ⟨u, hu⟩ := hψ.2 fun p => (x p).1
    obtain ⟨c, hc⟩ := hψ.2 fun p => (x p).2
    have hx' : (fun p => (ψ (u, c).1 p, ψ (u, c).2 p)) = x := by
      funext p
      simp only [hu, hc]
    refine ⟨(u, c), mem_filter.2 ⟨mem_univ _, (hmem _).2 ?_⟩, hx'⟩
    rw [hx']
    exact hx
theorem card_matLine_eq {P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime) {S: ℕ} [NeZero S]
    (hS : ∏ p ∈ P, p = S) {m : ℕ → ℕ} (hm : ∀ p ∈ P, m p ≤ p) :
    #{g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) | ∀ p ∈ P, matLine p g.1 = m p} =
      S * ∏ p ∈ P, (p - 1) := by
  classical
  rw [← card_rows_eq hP hS hm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine (card_eq_sum_card_fiberwise (f := fun g => (g 0 0, g 0 1)) fun g hg => ?_).trans
    (sum_congr rfl fun r hr => ?_)
  · exact mem_filter.2 ⟨mem_univ _, isCoprime_row g, fun p hp => by
      rw [← matLine_eq]; exact (mem_filter.1 hg).2 p hp⟩
  rw [filter_filter]
  refine ((congrArg card (filter_congr fun g _ => ?_)).trans
    (card_filter_row_eq (mem_filter.1 hr).2.1)).trans (ZMod.card S)
  constructor
  · rintro ⟨-, h⟩
    rw [← h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun p hp => ?_, Prod.ext h₁ h₂⟩
    rw [matLine_eq, h₁, h₂]
    exact (mem_filter.1 hr).2.2 p hp
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
