import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.RootsOfUnity.Complex

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
open ModularGroup
open scoped MatrixGroups
namespace SIC
theorem det_fin_two_cast_eq_one {R : Type*} [Ring R] (M : SL(2, ℤ)) :
    (M 0 0 : R) * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := congrArg (Int.cast : ℤ → R) M.2
  rw [Matrix.det_fin_two] at h
  push_cast at h
  exact h
theorem gl_det_eq_one_or_neg_one (M : GL (Fin 2) ℤ) :
    (M : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 ∨
      (M : (Matrix (Fin 2) (Fin 2) ℤ)).det = -1 :=
  Int.isUnit_iff.mp (Matrix.GeneralLinearGroup.det M).isUnit
theorem eq_T_zpow_of_lowerLeft_eq_zero (M : SL(2, ℤ)) (h0 : M 1 0 = 0) (ha : 0 < M 0 0) :
    M = T ^ (M 0 1) := by
  have hdet : (M : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := M.2
  rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hdet
  have h1 : M 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
    · exact h
    · omega
  have h11 : M 1 1 = 1 := by rw [h1] at hdet; linarith
  ext i j
  simp only [coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp_all
private theorem mul_inv_bottom_row_of_row_one_eq {M N : SL(2, ℤ)} (h : M 1 = N 1) :
    (M * N⁻¹) 1 0 = 0 ∧ (M * N⁻¹) 1 1 = 1 := by
  have h10 : M 1 0 = N 1 0 := congrFun h 0
  have h11 : M 1 1 = N 1 1 := congrFun h 1
  have hinv00 : (N⁻¹) 0 0 = N 1 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rfl
  have hinv10 : (N⁻¹) 1 0 = -N 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rfl
  have hinv01 : (N⁻¹) 0 1 = -N 0 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rfl
  have hinv11 : (N⁻¹) 1 1 = N 0 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rfl
  constructor
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hinv00, hinv10, h10, h11]
    ring
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hinv01, hinv11, h10, h11]
    have hdet := Matrix.SpecialLinearGroup.det_coe N
    rw [Matrix.det_fin_two] at hdet
    nlinarith
theorem exists_T_zpow_mul_eq_of_row_one_eq {M N : SL(2, ℤ)} (h : M 1 = N 1) :
    ∃ k : ℤ, M = T ^ k * N := by
  obtain ⟨hP10, hP11⟩ := mul_inv_bottom_row_of_row_one_eq h
  have hP00 : (M * N⁻¹) 0 0 = 1 := by
    have hdet := Matrix.SpecialLinearGroup.det_coe (M * N⁻¹)
    rw [Matrix.det_fin_two, hP10, hP11] at hdet
    simpa using hdet
  let k : ℤ := (M * N⁻¹) 0 1
  have hP : M * N⁻¹ = T ^ k :=
    eq_T_zpow_of_lowerLeft_eq_zero (M * N⁻¹) hP10 (by rw [hP00]; decide)
  exact ⟨k, eq_mul_of_mul_inv_eq hP⟩
namespace SL2Z
lemma gamma_mem_iff_modEq {d : ℕ} {M : SL(2, ℤ)} :
    M ∈ CongruenceSubgroup.Gamma d ↔
      ∀ i j, M i j ≡ (1 : (Matrix (Fin 2) (Fin 2) ℤ)) i j [ZMOD (d : ℤ)] := by
  rw [CongruenceSubgroup.Gamma_mem', Matrix.SpecialLinearGroup.ext_iff]
  constructor
  · intro h i j
    apply (ZMod.intCast_eq_intCast_iff (M i j)
      ((1 : (Matrix (Fin 2) (Fin 2) ℤ)) i j) d).mp
    simpa [SL_reduction_mod_hom_val, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply] using h i j
  · intro h i j
    have hij := (ZMod.intCast_eq_intCast_iff (M i j)
      ((1 : (Matrix (Fin 2) (Fin 2) ℤ)) i j) d).mpr (h i j)
    simpa [SL_reduction_mod_hom_val, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply] using hij
@[simp]
lemma lowerLeft_inv (M : SL(2, ℤ)) :
    (M⁻¹) 1 0 = -M 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl
lemma sq_eq_trace_smul_sub_one (M : SL(2, ℤ)) :
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) ^ 2 =
      Matrix.trace (M : (Matrix (Fin 2) (Fin 2) ℤ)) • (M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1 := by
  have h := Matrix.aeval_self_charpoly (M : (Matrix (Fin 2) (Fin 2) ℤ))
  rw [Matrix.charpoly_fin_two, M.2] at h
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, one_smul] at h
  rw [sub_add_eq_add_sub, sub_eq_zero] at h
  exact eq_sub_of_add_eq h
lemma inv_eq_trace_smul_sub (M : SL(2, ℤ)) :
    ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) =
      Matrix.trace (M : (Matrix (Fin 2) (Fin 2) ℤ)) • (1 : (Matrix (Fin 2) (Fin 2) ℤ)) - (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  change (M : (Matrix (Fin 2) (Fin 2) ℤ)).adjugate = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.intCast_apply,
      Matrix.sub_apply]
lemma pow_succ_eq_smul_sub_smul (M : SL(2, ℤ)) {r : ℕ → ℤ} (h0 : r 0 = 0) (h1 : r 1 = 1)
    (hrec : ∀ n, r (n + 2) =
      Matrix.trace (M : (Matrix (Fin 2) (Fin 2) ℤ)) * r (n + 1) - r n) (n : ℕ) :
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) ^ (n + 1) =
      r (n + 1) • (M : (Matrix (Fin 2) (Fin 2) ℤ)) - r n • 1 := by
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
      rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, ← pow_two,
        sq_eq_trace_smul_sub_one, hrec n]
      module
end SL2Z
end SIC
end

section
noncomputable section
namespace SIC
def dbar (d : ℕ) : ℕ := if d % 2 = 1 then d else 2 * d
lemma dvd_dbar (d : ℕ) : d ∣ dbar d := by
  rw [dbar]
  split_ifs <;> simp
lemma dbar_dvd_two_mul (d : ℕ) : dbar d ∣ 2 * d := by
  rw [dbar]
  split_ifs
  · exact Dvd.intro 2 (Nat.mul_comm d 2)
  · exact dvd_rfl
lemma dbar_of_odd {d : ℕ} (hd : Odd d) : dbar d = d := by
  rw [dbar, ite_eq_left (Nat.odd_iff.mp hd)]
lemma dbar_of_even {d : ℕ} (hd : Even d) : dbar d = 2 * d := by
  rw [dbar, ite_eq_right (by simp [Nat.even_iff.mp hd])]
lemma dbar_ne_zero (d : ℕ) [NeZero d] : dbar d ≠ 0 := by
  have hd := NeZero.ne d
  unfold dbar
  split <;> omega
instance instNeZeroDbar (d : ℕ) [NeZero d] : NeZero (dbar d) := ⟨dbar_ne_zero d⟩
def standardRoot (d : ℕ) [_hd : NeZero d] : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
def displacementPhase (d : ℕ) [_hd : NeZero d] : ℂ :=
  -(Complex.exp (Real.pi * Complex.I / (d : ℂ)))
lemma standardRoot_isPrimitiveRoot (d : ℕ) [NeZero d] : IsPrimitiveRoot (standardRoot d) d := by
  rw [standardRoot]
  exact Complex.isPrimitiveRoot_exp d (NeZero.ne d)
lemma standardRoot_pow_d (d : ℕ) [NeZero d] : standardRoot d ^ d = 1 :=
  (standardRoot_isPrimitiveRoot d).pow_eq_one
lemma standardRoot_pow_mod (d : ℕ) [NeZero d] (n : ℕ) :
    standardRoot d ^ (n % d) = standardRoot d ^ n :=
  pow_eq_pow_of_modEq (Nat.mod_modEq n d) (standardRoot_pow_d d)
@[simp] lemma displacementPhase_sq (d : ℕ) [NeZero d] :
    displacementPhase d ^ 2 = standardRoot d := by
  simp only [displacementPhase, standardRoot, neg_sq, ← Complex.exp_nat_mul]
  congr 1
  ring
lemma displacementPhase_pow_d (d : ℕ) [NeZero d] :
    displacementPhase d ^ d = (-1 : ℂ) ^ (d + 1) := by
  rw [displacementPhase, neg_pow, ← Complex.exp_nat_mul]
  rw [show (d : ℂ) * (Real.pi * Complex.I / (d : ℂ)) = Real.pi * Complex.I by
    field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]]
  rw [Complex.exp_pi_mul_I, pow_succ]
lemma displacementPhase_eq_exp (d : ℕ) [NeZero d] :
    displacementPhase d = Complex.exp (Real.pi * Complex.I + Real.pi * Complex.I / d) := by
  rw [displacementPhase, neg_eq_neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
lemma displacementPhase_zpow_d_mul (d : ℕ) [NeZero d] (k : ℤ) :
    displacementPhase d ^ ((d : ℤ) * k) = (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * k) := by
  rw [zpow_mul, zpow_natCast, displacementPhase_pow_d, ← zpow_natCast, zpow_mul]
lemma displacementPhase_zpow_d_sq_mul (d : ℕ) [NeZero d] (k : ℤ) :
    displacementPhase d ^ ((d : ℤ) * ((d : ℤ) * k)) = 1 := by
  rw [show (d : ℤ) * ((d : ℤ) * k) = (d : ℤ) * ((d : ℤ) * k) from rfl, displacementPhase_zpow_d_mul]
  refine Even.neg_one_zpow ?_
  have hd : Even ((d : ℤ) * ((d : ℤ) + 1)) := Int.even_mul_succ_self _
  obtain ⟨m, hm⟩ := hd
  refine ⟨m * k, ?_⟩
  push_cast
  linear_combination k * hm
lemma displacementPhase_pow_two_d (d : ℕ) [NeZero d] : displacementPhase d ^ (2 * d) = 1 := by
  rw [pow_mul, displacementPhase_sq, standardRoot_pow_d]
lemma displacementPhase_pow_dbar (d : ℕ) [NeZero d] : displacementPhase d ^ dbar d = 1 := by
  rw [dbar]
  split_ifs with hd
  · rw [displacementPhase_pow_d]
    exact (Nat.odd_iff.mpr hd).add_one.neg_one_pow
  · exact displacementPhase_pow_two_d d
lemma displacementPhase_isPrimitiveRoot (d : ℕ) [NeZero d] :
    IsPrimitiveRoot (displacementPhase d) (dbar d) := by
  rcases Nat.even_or_odd d with hd | hd
  · rw [dbar_of_even hd]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hcop : Nat.Coprime (d + 1) (2 * d) := by
      have h1 : Nat.gcd (d + 1) (2 * d) ∣ d + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (d + 1) (2 * d) ∣ 2 * d := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (d + 1) (2 * d) ∣ 2 := by
        have h := Nat.dvd_sub (h1.mul_left 2) h2
        rwa [show 2 * (d + 1) - 2 * d = 2 by omega] at h
      obtain ⟨k, hk⟩ := hd
      rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h | h
      · exact h
      · exfalso; rw [h] at h1; omega
    have hxi : displacementPhase d =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 * d : ℕ) : ℂ)) ^ (d + 1) := by
      rw [← Complex.exp_nat_mul, displacementPhase,
        show ((d + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / ((2 * d : ℕ) : ℂ)) =
          (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I / (d : ℂ) by
          push_cast; field_simp,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hxi]
    exact (Complex.isPrimitiveRoot_exp (2 * d) (by simpa using NeZero.ne d)).pow_of_coprime _ hcop
  · rw [dbar_of_odd hd]
    obtain ⟨m, hm⟩ := hd
    have hxi : displacementPhase d = standardRoot d ^ (m + 1) := by
      rw [← displacementPhase_sq, ← pow_mul, show 2 * (m + 1) = d + 1 by omega,
        pow_succ, displacementPhase_pow_d,
        (by exact ⟨m + 1, by omega⟩ : Even (d + 1)).neg_one_pow, one_mul]
    have hcop : Nat.Coprime (m + 1) d := by
      refine Nat.dvd_one.mp ?_
      have h2 := Nat.dvd_sub ((Nat.gcd_dvd_left (m + 1) d).mul_left 2)
        (Nat.gcd_dvd_right (m + 1) d)
      rwa [show 2 * (m + 1) - d = 1 by omega] at h2
    rw [hxi]
    exact (standardRoot_isPrimitiveRoot d).pow_of_coprime _ hcop
@[simp] lemma norm_standardRoot (d : ℕ) [NeZero d] : ‖standardRoot d‖ = 1 :=
  (standardRoot_isPrimitiveRoot d).norm'_eq_one (NeZero.ne d)
@[simp] lemma norm_displacementPhase (d : ℕ) [NeZero d] : ‖displacementPhase d‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (displacementPhase_pow_two_d d)
    (mul_ne_zero (by norm_num) (NeZero.ne d))
lemma displacementPhase_ne_zero (d : ℕ) [NeZero d] : displacementPhase d ≠ 0 := by
  simp [displacementPhase]
lemma standardRoot_ne_zero (d : ℕ) [NeZero d] : standardRoot d ≠ 0 := by
  rw [standardRoot]
  exact Complex.exp_ne_zero _
lemma standardRoot_zpow_eq_of_dvd_sub {d : ℕ} [NeZero d] {a b : ℤ}
    (h : (d : ℤ) ∣ a - b) : standardRoot d ^ a = standardRoot d ^ b := by
  obtain ⟨t, ht⟩ := h
  have hab : a = b + (d : ℤ) * t := by linarith
  rw [hab, zpow_add₀ (standardRoot_ne_zero d), zpow_mul, zpow_natCast, standardRoot_pow_d,
    one_zpow, mul_one]
lemma displacementPhase_zpow_eq_one_of_dbar_dvd {d : ℕ} [NeZero d]
    {a : ℤ} (ha : (dbar d : ℤ) ∣ a) : displacementPhase d ^ a = 1 := by
  obtain ⟨k, rfl⟩ := ha
  rw [zpow_mul, zpow_natCast, displacementPhase_pow_dbar, one_zpow]
lemma displacementPhase_zpow_eq_of_dbar_dvd_sub {d : ℕ} [NeZero d] {a b : ℤ}
    (h : (dbar d : ℤ) ∣ a - b) : displacementPhase d ^ a = displacementPhase d ^ b := by
  obtain ⟨t, ht⟩ := h
  have hab : a = b + (dbar d : ℤ) * t := by linarith
  rw [hab, zpow_add₀ (displacementPhase_ne_zero d), zpow_mul, zpow_natCast,
    displacementPhase_pow_dbar,
    one_zpow, mul_one]
lemma neg_one_zpow_mul_displacementPhase_zpow_eq (d : ℕ) [NeZero d] (sL sR aL aR c u : ℤ)
    (hs : sL = sR - (d + 1 : ℕ) * c)
    (ha : aL = aR + (d : ℕ) * u)
    (he : Even (((d + 1 : ℕ) : ℤ) * (u - c))) :
    (-1 : ℂ) ^ sL * displacementPhase d ^ aL =
      (-1 : ℂ) ^ sR * displacementPhase d ^ aR := by
  rw [hs, show sR - ((d + 1 : ℕ) : ℤ) * c =
      sR + (-((d + 1 : ℕ) : ℤ) * c) by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ha,
    zpow_add₀ (displacementPhase_ne_zero d), displacementPhase_zpow_d_mul]
  calc
    _ = (-1 : ℂ) ^ sR * displacementPhase d ^ aR *
        ((-1 : ℂ) ^ (-((d + 1 : ℕ) : ℤ) * c) *
          (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * u)) := by ring
    _ = (-1 : ℂ) ^ sR * displacementPhase d ^ aR *
        (-1 : ℂ) ^ (((d + 1 : ℕ) : ℤ) * (u - c)) := by
      rw [show ((d + 1 : ℕ) : ℤ) * (u - c) =
        -((d + 1 : ℕ) : ℤ) * c + ((d + 1 : ℕ) : ℤ) * u by ring,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    _ = _ := by rw [he.neg_one_zpow, mul_one]
def omegaFin (d : ℕ) [NeZero d] (x : Fin d) : ℂ :=
  standardRoot d ^ x.val
lemma standardRoot_pow_injective (d : ℕ) [NeZero d] :
    Function.Injective (fun i : Fin d => standardRoot d ^ i.val) := by
  intro i j h
  exact Fin.ext ((standardRoot_isPrimitiveRoot d).pow_inj i.isLt j.isLt h)
lemma omegaFin_add (d : ℕ) [NeZero d] (x y : Fin d) :
    omegaFin d (x + y) = omegaFin d x * omegaFin d y := by
  unfold omegaFin
  rw [Fin.val_add, standardRoot_pow_mod, pow_add]
lemma omega_pow_mul_eq_omegaFin (d : ℕ) [NeZero d] (x y : Fin d) :
    standardRoot d ^ (x.val * y.val) = omegaFin d (x * y) := by
  unfold omegaFin
  rw [Fin.val_mul, standardRoot_pow_mod]
lemma omegaFin_neg (d : ℕ) [NeZero d] (x : Fin d) :
    omegaFin d (-x) = (omegaFin d x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← omegaFin_add, add_neg_cancel]
  simp [omegaFin]
lemma omega_geom_sum (d : ℕ) [NeZero d] (n : Fin d) :
    ∑ j : Fin d, standardRoot d ^ (j.val * n.val) =
      if n = 0 then (d : ℂ) else 0 := by
  split_ifs with h
  · subst n; simp
  · simp_rw [mul_comm _ n.val, pow_mul]
    rw [Fin.sum_univ_eq_sum_range,
      geom_sum_eq (by simpa using (standardRoot_pow_injective d).ne h),
      ← pow_mul, mul_comm n.val d, pow_mul, standardRoot_pow_d,
      one_pow, sub_self, zero_div]
lemma sum_omegaFin_mul (d : ℕ) [NeZero d] (x : Fin d) :
    ∑ y : Fin d, omegaFin d (y * x) = if x = 0 then (d : ℂ) else 0 := by
  simpa only [← omega_pow_mul_eq_omegaFin] using omega_geom_sum d x
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
abbrev IntPhaseSpace := Fin 2 → ℤ
abbrev PhaseSpaceMod (n : ℕ) := Fin 2 → ZMod n
def intPhaseSpaceMod (n : ℕ) (p : IntPhaseSpace) : PhaseSpaceMod n :=
  fun i => (p i : ZMod n)
lemma intPhaseSpaceMod_neg (d : ℕ) (p : IntPhaseSpace) :
    intPhaseSpaceMod d (-p) = -(intPhaseSpaceMod d p) := by
  funext i
  simp [intPhaseSpaceMod]
lemma intPhaseSpaceMod_eq_zero_iff_dvd (d : ℕ) (p : IntPhaseSpace) :
    intPhaseSpaceMod d p = 0 ↔ (d : ℤ) ∣ p 0 ∧ (d : ℤ) ∣ p 1 := by
  constructor
  · intro h
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
      simpa only [intPhaseSpaceMod, Pi.zero_apply] using congrFun h 0
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
      simpa only [intPhaseSpaceMod, Pi.zero_apply] using congrFun h 1
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h0
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h1
lemma exists_eq_add_smul_of_intPhaseSpaceMod_eq (d : ℕ) {p p' : IntPhaseSpace}
    (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    ∃ a : IntPhaseSpace, p' = p + (d : ℤ) • a := by
  have hdvd : ∀ i, (d : ℤ) ∣ p' i - p i := fun i =>
    Int.ModEq.dvd ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h i)).symm
  refine ⟨fun i => (p' i - p i) / (d : ℤ), ?_⟩
  funext i
  have hcancel := Int.mul_ediv_cancel' (hdvd i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith
def canonicalIntPhaseSpaceRep (d : ℕ) (p : IntPhaseSpace) : IntPhaseSpace :=
  fun i => p i % (d : ℤ)
lemma canonicalIntPhaseSpaceRep_nonneg {d : ℕ} (hd : 0 < d) (p : IntPhaseSpace) (i : Fin 2) :
    0 ≤ canonicalIntPhaseSpaceRep d p i :=
  Int.emod_nonneg _ (by exact_mod_cast hd.ne')
lemma canonicalIntPhaseSpaceRep_lt {d : ℕ} (hd : 0 < d) (p : IntPhaseSpace) (i : Fin 2) :
    canonicalIntPhaseSpaceRep d p i < (d : ℤ) :=
  Int.emod_lt_of_pos _ (by exact_mod_cast hd)
lemma canonicalIntPhaseSpaceRep_emod (d : ℕ) (p : IntPhaseSpace) (i : Fin 2) :
    canonicalIntPhaseSpaceRep d p i % (d : ℤ) = p i % (d : ℤ) :=
  Int.emod_emod_of_dvd _ dvd_rfl
lemma intPhaseSpaceMod_canonicalIntPhaseSpaceRep (d : ℕ) (p : IntPhaseSpace) :
    intPhaseSpaceMod d (canonicalIntPhaseSpaceRep d p) = intPhaseSpaceMod d p := by
  funext i
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (canonicalIntPhaseSpaceRep_emod d p i)
lemma canonicalIntPhaseSpaceRep_eq_of_mod_eq (d : ℕ) {p p' : IntPhaseSpace}
    (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    canonicalIntPhaseSpaceRep d p' = canonicalIntPhaseSpaceRep d p := by
  funext i
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrFun h i)
@[simp]
lemma canonicalIntPhaseSpaceRep_idem (d : ℕ) (p : IntPhaseSpace) :
    canonicalIntPhaseSpaceRep d (canonicalIntPhaseSpaceRep d p) =
      canonicalIntPhaseSpaceRep d p := by
  funext i
  exact canonicalIntPhaseSpaceRep_emod d p i
structure PhaseSpaceTransversal (d : ℕ) where
  repr : PhaseSpaceMod d → IntPhaseSpace
  residue_repr : ∀ q, intPhaseSpaceMod d (repr q) = q
noncomputable def canonicalPhaseSpaceTransversal (d : ℕ) [NeZero d] :
    PhaseSpaceTransversal d where
  repr q i := (q i).val
  residue_repr q := by
    funext i
    simp [intPhaseSpaceMod]
@[simp]
lemma canonicalPhaseSpaceTransversal_repr_zero (d : ℕ) [NeZero d] :
    (canonicalPhaseSpaceTransversal d).repr 0 = 0 := by
  funext i
  simp [canonicalPhaseSpaceTransversal]
lemma canonicalPhaseSpaceTransversal_repr_mod (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    (canonicalPhaseSpaceTransversal d).repr (intPhaseSpaceMod d p) =
      canonicalIntPhaseSpaceRep d p := by
  funext i
  change ((((p i : ZMod d)).val : ℕ) : ℤ) = p i % (d : ℤ)
  rw [ZMod.val_intCast]
def intToFin (d : ℕ) [NeZero d] (a : ℤ) : Fin d :=
  (ZMod.finEquiv d).symm (a : ZMod d)
@[simp]
lemma intToFin_finVal (d : ℕ) [NeZero d] (a : Fin d) :
    intToFin d (a.val : ℤ) = a := by
  apply (ZMod.finEquiv d).injective
  unfold intToFin
  rw [RingEquiv.apply_symm_apply, Int.cast_natCast]
  rw [← ZMod.natCast_zmod_val ((ZMod.finEquiv d) a)]
  congr
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d => rfl
lemma intToFin_eq_zero_iff (d : ℕ) [NeZero d] (a : ℤ) :
    intToFin d a = 0 ↔ (a : ZMod d) = 0 := by
  constructor
  · intro h
    have := congrArg (ZMod.finEquiv d) h
    simpa only [intToFin, RingEquiv.apply_symm_apply, map_zero] using this
  · intro h
    apply (ZMod.finEquiv d).injective
    simpa only [intToFin, RingEquiv.apply_symm_apply, map_zero]
@[simp]
lemma intToFin_cast (d : ℕ) [NeZero d] (a : ℤ) :
    ((intToFin d a).val : ZMod d) = (a : ZMod d) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      change (((a : ZMod (n + 1)).val : ℕ) : ZMod (n + 1)) =
        (a : ZMod (n + 1))
      exact ZMod.natCast_zmod_val (a : ZMod (n + 1))
def intPhaseSpaceToFin (d : ℕ) [NeZero d] (p : IntPhaseSpace) : Fin d × Fin d :=
  (intToFin d (p 0), intToFin d (p 1))
def finPhaseSpaceToInt {d : ℕ} (p : Fin d × Fin d) : IntPhaseSpace :=
  ![(p.1.val : ℤ), (p.2.val : ℤ)]
@[simp]
lemma intPhaseSpaceToFin_finPhaseSpaceToInt (d : ℕ) [NeZero d]
    (p : Fin d × Fin d) :
    intPhaseSpaceToFin d (finPhaseSpaceToInt p) = p := by
  ext <;> simp [intPhaseSpaceToFin, finPhaseSpaceToInt]
lemma intToFin_neg (d : ℕ) [NeZero d] (a : ℤ) :
    intToFin d (-a) = -(intToFin d a) := by
  unfold intToFin
  rw [Int.cast_neg, map_neg]
lemma intPhaseSpaceToFin_neg (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    intPhaseSpaceToFin d (-p) =
      (-(intPhaseSpaceToFin d p).1, -(intPhaseSpaceToFin d p).2) := by
  simp [intPhaseSpaceToFin, intToFin_neg]
lemma intPhaseSpaceToFin_eq_zero_iff (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    intPhaseSpaceToFin d p = 0 ↔ intPhaseSpaceMod d p = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · have h₀ := congrArg Prod.fst h
      exact (intToFin_eq_zero_iff d (p 0)).mp (by
        simpa only [intPhaseSpaceToFin, Prod.fst_zero] using h₀)
    · have h₁ := congrArg Prod.snd h
      exact (intToFin_eq_zero_iff d (p 1)).mp (by
        simpa only [intPhaseSpaceToFin, Prod.snd_zero] using h₁)
  · intro h
    apply Prod.ext
    · apply (intToFin_eq_zero_iff d (p 0)).mpr
      have h₀ := congrFun h 0
      simpa only [intPhaseSpaceMod, Pi.zero_apply] using h₀
    · apply (intToFin_eq_zero_iff d (p 1)).mpr
      have h₁ := congrFun h 1
      simpa only [intPhaseSpaceMod, Pi.zero_apply] using h₁
lemma intPhaseSpaceMod_eq_of_intPhaseSpaceToFin_eq {d : ℕ} [NeZero d]
    {r : IntPhaseSpace} {p : Fin d × Fin d} (h : intPhaseSpaceToFin d r = p) :
    intPhaseSpaceMod d r = intPhaseSpaceMod d (finPhaseSpaceToInt p) := by
  subst h
  funext i
  fin_cases i <;>
    simp [intPhaseSpaceMod, finPhaseSpaceToInt, intPhaseSpaceToFin]
lemma intPhaseSpaceToFin_eq_of_mod_eq {d : ℕ} [NeZero d]
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    intPhaseSpaceToFin d p' = intPhaseSpaceToFin d p := by
  apply Prod.ext
  · apply (ZMod.finEquiv d).injective
    simpa only [intPhaseSpaceToFin, intToFin, RingEquiv.apply_symm_apply,
      intPhaseSpaceMod] using congrFun h 0
  · apply (ZMod.finEquiv d).injective
    simpa only [intPhaseSpaceToFin, intToFin, RingEquiv.apply_symm_apply,
      intPhaseSpaceMod] using congrFun h 1
def negRes (d : ℕ) (x : ℤ) : ℤ := (-x) % (d : ℤ)
lemma negRes_zero (d : ℕ) : negRes d 0 = 0 := by simp [negRes]
lemma negRes_eq_sub {d : ℕ} (x : ℤ) (hx0 : 0 < x) (hxd : x < (d : ℤ)) :
    negRes d x = (d : ℤ) - x := by
  unfold negRes
  rw [Int.neg_emod]
  have hnd : ¬ (d : ℤ) ∣ x := fun h ↦ absurd (Int.le_of_dvd hx0 h) (by omega)
  rw [ite_eq_right hnd, Int.emod_eq_of_lt hx0.le hxd]
  simp
def intSymplecticForm (p q : IntPhaseSpace) : ℤ :=
  p 1 * q 0 - p 0 * q 1
theorem intSymplecticForm_matrix_mulVec
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (p q : IntPhaseSpace) :
    intSymplecticForm (Matrix.mulVec G p) (Matrix.mulVec G q) =
      G.det * intSymplecticForm p q := by
  simp only [intSymplecticForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring
lemma intPhaseSpaceMod_matrix_mulVec (d : ℕ) (G : (Matrix (Fin 2) (Fin 2) ℤ))
    (p : IntPhaseSpace) :
    intPhaseSpaceMod d (Matrix.mulVec G p) =
      Matrix.mulVec (G.map (Int.castRingHom (ZMod d))) (intPhaseSpaceMod d p) := by
  funext i
  exact (Int.castRingHom (ZMod d)).map_mulVec G p i
theorem intPhaseSpaceMod_eq_of_dbar_eq {d : ℕ} {p p' : IntPhaseSpace}
    (h : intPhaseSpaceMod (dbar d) p' = intPhaseSpaceMod (dbar d) p) :
    intPhaseSpaceMod d p' = intPhaseSpaceMod d p := by
  funext i
  rw [← sub_eq_zero]
  change (p' i : ZMod d) - (p i : ZMod d) = 0
  rw [← Int.cast_sub]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).2
  have hdvd : (d : ℤ) ∣ (dbar d : ℤ) := by
    exact_mod_cast dvd_dbar d
  apply dvd_trans hdvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (dbar d)).1
  rw [Int.cast_sub]
  have hi := congrFun h i
  simpa only [intPhaseSpaceMod, sub_eq_zero] using hi
theorem intPhaseSpaceMod_matrix_mulVec_eq {d : ℕ}
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) {p p' : IntPhaseSpace}
    (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    intPhaseSpaceMod d (Matrix.mulVec G p') =
      intPhaseSpaceMod d (Matrix.mulVec G p) := by
  rw [intPhaseSpaceMod_matrix_mulVec, intPhaseSpaceMod_matrix_mulVec, h]
theorem mulVec_map_intCast_injective {d : ℕ} {G : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hG : IsCoprime G.det (d : ℤ)) :
    Function.Injective (G.map (Int.castRingHom (ZMod d))).mulVec := by
  have hdet : IsUnit (G.map (Int.castRingHom (ZMod d))).det := by
    change IsUnit ((Int.castRingHom (ZMod d)).mapMatrix G).det
    rw [← (Int.castRingHom (ZMod d)).map_det]
    exact (ZMod.coe_int_isUnit_iff_isCoprime G.det d).mpr hG.symm
  exact Matrix.mulVec_injective_of_isUnit
    ((G.map (Int.castRingHom (ZMod d))).isUnit_iff_isUnit_det.mpr hdet)
theorem isCoprime_of_isCoprime_dbar {d : ℕ} {a : ℤ} (h : IsCoprime a (dbar d : ℤ)) :
    IsCoprime a (d : ℤ) :=
  h.of_isCoprime_of_dvd_right (by exact_mod_cast dvd_dbar d)
theorem intPhaseSpaceMod_matrix_mulVec_ne_zero {d : ℕ}
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (dbar d : ℤ))
    {p : IntPhaseSpace} (hp : intPhaseSpaceMod d p ≠ 0) :
    intPhaseSpaceMod d (Matrix.mulVec G p) ≠ 0 := by
  intro hzero
  apply hp
  apply mulVec_map_intCast_injective (isCoprime_of_isCoprime_dbar hG)
  rw [Matrix.mulVec_zero, ← intPhaseSpaceMod_matrix_mulVec]
  exact hzero
noncomputable def phaseSpaceModMulVecEquiv {d : ℕ} [NeZero d] (G : (Matrix (Fin 2) (Fin 2) ℤ))
    (hG : IsCoprime G.det (d : ℤ)) : PhaseSpaceMod d ≃ PhaseSpaceMod d :=
  Equiv.ofBijective (G.map (Int.castRingHom (ZMod d))).mulVec
    (Finite.injective_iff_bijective.mp (mulVec_map_intCast_injective hG))
lemma phaseSpaceModMulVecEquiv_apply {d : ℕ} [NeZero d] (G : (Matrix (Fin 2) (Fin 2) ℤ))
    (hG : IsCoprime G.det (d : ℤ)) (q : PhaseSpaceMod d) :
    phaseSpaceModMulVecEquiv G hG q = (G.map (Int.castRingHom (ZMod d))).mulVec q :=
  rfl
lemma intPhaseSpaceMod_mulVec_eq_mulVecEquiv {d : ℕ} [NeZero d]
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (d : ℤ)) (p : IntPhaseSpace) :
    intPhaseSpaceMod d (Matrix.mulVec G p) =
      phaseSpaceModMulVecEquiv G hG (intPhaseSpaceMod d p) :=
  intPhaseSpaceMod_matrix_mulVec d G p
@[simp]
lemma phaseSpaceModMulVecEquiv_eq_zero_iff {d : ℕ} [NeZero d] (G : (Matrix (Fin 2) (Fin 2) ℤ))
    (hG : IsCoprime G.det (d : ℤ)) {q : PhaseSpaceMod d} :
    phaseSpaceModMulVecEquiv G hG q = 0 ↔ q = 0 := by
  have h0 : phaseSpaceModMulVecEquiv G hG 0 = 0 := by
    rw [phaseSpaceModMulVecEquiv_apply, Matrix.mulVec_zero]
  exact ⟨fun h => (phaseSpaceModMulVecEquiv G hG).injective (h.trans h0.symm),
    fun h => h ▸ h0⟩
noncomputable def PhaseSpaceTransversal.map {d : ℕ} [NeZero d] (I : PhaseSpaceTransversal d)
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (d : ℤ)) : PhaseSpaceTransversal d where
  repr q := Matrix.mulVec G (I.repr ((phaseSpaceModMulVecEquiv G hG).symm q))
  residue_repr q := by
    rw [intPhaseSpaceMod_mulVec_eq_mulVecEquiv G hG, I.residue_repr,
      Equiv.apply_symm_apply]
lemma PhaseSpaceTransversal.map_repr_apply {d : ℕ} [NeZero d] (I : PhaseSpaceTransversal d)
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (d : ℤ)) (q : PhaseSpaceMod d) :
    (I.map G hG).repr (phaseSpaceModMulVecEquiv G hG q) = Matrix.mulVec G (I.repr q) := by
  simp only [PhaseSpaceTransversal.map, Equiv.symm_apply_apply]
lemma PhaseSpaceTransversal.map_repr_zero {d : ℕ} [NeZero d] (I : PhaseSpaceTransversal d)
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (d : ℤ)) (hI0 : I.repr 0 = 0) :
    (I.map G hG).repr 0 = 0 := by
  have h := I.map_repr_apply G hG 0
  rw [phaseSpaceModMulVecEquiv_apply G hG 0, Matrix.mulVec_zero, hI0, Matrix.mulVec_zero] at h
  exact h
theorem PhaseSpaceTransversal.sum_ite_map_repr {A : Type*} [AddCommMonoid A] {d : ℕ} [NeZero d]
    (I : PhaseSpaceTransversal d) (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (d : ℤ))
    (F : IntPhaseSpace → A) (p : PhaseSpaceMod d) :
    (∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else F (Matrix.mulVec G (I.repr q))) =
      ∑ q : PhaseSpaceMod d, if q = 0 ∨ q = phaseSpaceModMulVecEquiv G hG p then 0 else
        F ((I.map G hG).repr q) := by
  conv_rhs => rw [← Equiv.sum_comp (phaseSpaceModMulVecEquiv G hG)]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [phaseSpaceModMulVecEquiv_eq_zero_iff,
    (phaseSpaceModMulVecEquiv G hG).injective.eq_iff, PhaseSpaceTransversal.map_repr_apply]
lemma dvd_intSymplecticForm_of_mod_eq {d : ℕ}
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    (d : ℤ) ∣ intSymplecticForm p' p := by
  obtain ⟨q, rfl⟩ := exists_eq_add_smul_of_intPhaseSpaceMod_eq d h
  refine ⟨q 1 * p 0 - q 0 * p 1, ?_⟩
  simp only [intSymplecticForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
end SIC
end
end

section
noncomputable section
namespace SIC
def whCharacter (d : ℕ) [NeZero d]
    (p q : Fin d × Fin d) : ℂ :=
  omegaFin d (p.2 * q.1 - p.1 * q.2)
@[simp]
lemma whCharacter_zero_left (d : ℕ) [NeZero d] (q : Fin d × Fin d) :
    whCharacter d 0 q = 1 := by
  simp [whCharacter, omegaFin]
@[simp]
lemma whCharacter_zero_right (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    whCharacter d p 0 = 1 := by
  simp [whCharacter, omegaFin]
lemma whCharacter_add_left (d : ℕ) [NeZero d]
    (p q r : Fin d × Fin d) :
    whCharacter d (p + q) r =
      whCharacter d p r * whCharacter d q r := by
  rw [whCharacter, whCharacter, whCharacter, ← omegaFin_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  apply (ZMod.finEquiv d).injective
  simp
  ring
lemma whCharacter_add_right (d : ℕ) [NeZero d]
    (p q r : Fin d × Fin d) :
    whCharacter d p (q + r) =
      whCharacter d p q * whCharacter d p r := by
  rw [whCharacter, whCharacter, whCharacter, ← omegaFin_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  apply (ZMod.finEquiv d).injective
  simp
  ring
theorem sum_whCharacter (d : ℕ) [NeZero d] (q : Fin d × Fin d) :
    ∑ p : Fin d × Fin d, whCharacter d p q =
      if q = 0 then (d : ℂ) ^ 2 else 0 := by
  rcases q with ⟨q₁, q₂⟩
  rw [Fintype.sum_prod_type]
  simp_rw [whCharacter, sub_eq_add_neg, omegaFin_add, ← mul_neg]
  calc
    (∑ p₁ : Fin d, ∑ p₂ : Fin d,
        omegaFin d (p₂ * q₁) * omegaFin d (p₁ * -q₂)) =
        (∑ p₂ : Fin d, omegaFin d (p₂ * q₁)) *
          ∑ p₁ : Fin d, omegaFin d (p₁ * -q₂) := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.mul_sum]
    _ = (if q₁ = 0 then (d : ℂ) else 0) *
          (if -q₂ = 0 then (d : ℂ) else 0) := by
      rw [sum_omegaFin_mul, sum_omegaFin_mul]
    _ = if (q₁, q₂) = 0 then (d : ℂ) ^ 2 else 0 := by
      by_cases hq₁ : q₁ = 0 <;> by_cases hq₂ : q₂ = 0 <;>
        simp [hq₁, hq₂, pow_two]
theorem sum_whCharacter_sub (d : ℕ) [NeZero d]
    (q r : Fin d × Fin d) :
    ∑ p : Fin d × Fin d, whCharacter d p (q - r) =
      if q = r then (d : ℂ) ^ 2 else 0 := by
  rw [sum_whCharacter]
  simp [sub_eq_zero]
lemma whCharacter_neg_left (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    whCharacter d (-p) q = (whCharacter d p q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← whCharacter_add_left, add_neg_cancel, whCharacter_zero_left]
lemma whCharacter_neg_right (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    whCharacter d p (-q) = (whCharacter d p q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← whCharacter_add_right, add_neg_cancel, whCharacter_zero_right]
lemma whCharacter_neg_swap (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    whCharacter d (-q) p = whCharacter d p q := by
  simp only [whCharacter, Prod.fst_neg, Prod.snd_neg]
  congr 1
  apply (ZMod.finEquiv d).injective
  simp
  ring
theorem sum_whCharacter_right (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    ∑ k : Fin d × Fin d, whCharacter d p k =
      if p = 0 then (d : ℂ) ^ 2 else 0 := by
  calc
    (∑ k : Fin d × Fin d, whCharacter d p k) =
        ∑ k : Fin d × Fin d, whCharacter d (-k) p := by
      apply Finset.sum_congr rfl
      intro k _
      exact (whCharacter_neg_swap d p k).symm
    _ = ∑ k : Fin d × Fin d, whCharacter d k p := by
      simpa using (Equiv.Perm.sum_comp (Equiv.neg (Fin d × Fin d)) Finset.univ
        (fun k => whCharacter d k p) (by simp))
    _ = if p = 0 then (d : ℂ) ^ 2 else 0 := sum_whCharacter d p
theorem sum_mul_whCharacter (d : ℕ) [NeZero d] (q r : Fin d × Fin d) :
    ∑ p : Fin d × Fin d, whCharacter d p q * whCharacter d (-p) r =
      if q = r then (d : ℂ) ^ 2 else 0 := by
  simp_rw [whCharacter_neg_left, ← whCharacter_neg_right,
    ← whCharacter_add_right]
  simpa only [sub_eq_add_neg] using sum_whCharacter_sub d q r
def whFourierTransform (d : ℕ) [NeZero d]
    (f : Fin d × Fin d → ℂ) (p : Fin d × Fin d) : ℂ :=
  ∑ k : Fin d × Fin d, f k * whCharacter d p k
theorem whFourierTransform_inversion (d : ℕ) [NeZero d]
    (f : Fin d × Fin d → ℂ) (q : Fin d × Fin d) :
    ∑ p : Fin d × Fin d,
        whFourierTransform d f p * whCharacter d (-p) q =
      (d : ℂ) ^ 2 * f q := by
  simp only [whFourierTransform]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [sum_mul_whCharacter]
  simp [eq_comm, mul_comm]
theorem whFourierTransform_injective (d : ℕ) [NeZero d] :
    Function.Injective (whFourierTransform d) := by
  intro f g hfg
  funext q
  have hf := whFourierTransform_inversion d f q
  have hg := whFourierTransform_inversion d g q
  rw [hfg] at hf
  have hscalar : (d : ℂ) ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne d)
  exact (mul_left_cancel₀ hscalar) (hf.symm.trans hg)
theorem whFourierTransform_ite_zero (d : ℕ) [NeZero d]
    (a b : ℂ) (p : Fin d × Fin d) :
    whFourierTransform d (fun k => if k = 0 then a else b) p =
      if p = 0 then a + ((d : ℂ) ^ 2 - 1) * b else a - b := by
  classical
  unfold whFourierTransform
  calc
    (∑ k : Fin d × Fin d, (if k = 0 then a else b) * whCharacter d p k) =
        ∑ k : Fin d × Fin d,
          ((if k = 0 then a - b else 0) + b) * whCharacter d p k := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = 0 <;> simp [hk]
    _ = (a - b) + b * ∑ k : Fin d × Fin d, whCharacter d p k := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        whCharacter_zero_right, mul_one, add_right_inj]
      rw [Finset.mul_sum]
    _ = if p = 0 then a + ((d : ℂ) ^ 2 - 1) * b else a - b := by
      rw [sum_whCharacter_right]
      by_cases hp : p = 0 <;> simp [hp]
      ring
end SIC
end
end

section
noncomputable section
open Matrix
open scoped MatrixGroups
namespace SIC
def shiftOperator (d : ℕ) [NeZero d] : (Matrix (Fin d) (Fin d) ℂ) :=
  fun i j => if i = j + 1 then 1 else 0
def phaseOperator (d : ℕ) [NeZero d] : (Matrix (Fin d) (Fin d) ℂ) :=
  Matrix.diagonal (fun j => standardRoot d ^ (j : ℕ))
def displacementOperator (d : ℕ) [NeZero d] (p : Fin d × Fin d) : (Matrix (Fin d) (Fin d) ℂ) :=
  displacementPhase d ^ (p.1.val * p.2.val) •
    ((shiftOperator d) ^ p.1.val * (phaseOperator d) ^ p.2.val)
def parityOperator (d : ℕ) : (Matrix (Fin d) (Fin d) ℂ) :=
  fun i j => if j = -i then 1 else 0
private lemma shiftOperator_pow_apply (d : ℕ) [NeZero d] (a : ℕ) (i j : Fin d) :
    (shiftOperator d ^ a) i j = if i.val = (j.val + a) % d then 1 else 0 := by
  induction a generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
    congr 1
    exact propext Fin.ext_iff
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [shiftOperator]
    simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ih]
    congr 1
    have : (j + 1 : Fin d).val = (j.val + 1) % d := by simp [Fin.val_add]
    rw [this, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 n]
private lemma shiftOperator_pow_apply_fin (d : ℕ) [NeZero d] (a i j : Fin d) :
    (shiftOperator d ^ a.val) i j = if i = j + a then 1 else 0 := by
  simpa [Fin.ext_iff, Fin.val_add] using shiftOperator_pow_apply d a.val i j
lemma shiftOperator_pow_d (d : ℕ) [NeZero d] : shiftOperator d ^ d = 1 := by
  ext i j
  simp [shiftOperator_pow_apply, Matrix.one_apply, Nat.mod_eq_of_lt j.isLt,
    Fin.ext_iff]
private lemma phaseOperator_pow_eq_diagonal (d : ℕ) [NeZero d] (a : ℕ) :
    phaseOperator d ^ a = Matrix.diagonal (fun i => standardRoot d ^ (i.val * a)) := by
  simp [phaseOperator, Matrix.diagonal_pow, ← pow_mul]
lemma phaseOperator_pow_d (d : ℕ) [NeZero d] : phaseOperator d ^ d = 1 := by
  ext i j
  simp [phaseOperator_pow_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply, mul_comm,
    pow_mul, standardRoot_pow_d]
lemma star_mul_self_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  simpa [Complex.star_def, hz] using Complex.conj_mul' z
@[simp] lemma displacementOperator_zero (d : ℕ) [NeZero d] :
    displacementOperator d ((0 : Fin d), (0 : Fin d)) = 1 := by
  simp [displacementOperator, phaseOperator]
@[simp] lemma displacementOperator_one_zero (d : ℕ) [NeZero d] :
    displacementOperator d ((1 : Fin d), (0 : Fin d)) = shiftOperator d := by
  simp only [displacementOperator, Fin.val_zero, mul_zero, pow_zero, one_smul, Matrix.mul_one,
    Fin.val_one']
  simpa using (pow_eq_pow_mod 1 (shiftOperator_pow_d d)).symm
@[simp] lemma displacementOperator_zero_one (d : ℕ) [NeZero d] :
    displacementOperator d ((0 : Fin d), (1 : Fin d)) = phaseOperator d := by
  simp only [displacementOperator, Fin.val_zero, zero_mul, pow_zero, one_smul, Matrix.one_mul,
    Fin.val_one']
  simpa using (pow_eq_pow_mod 1 (phaseOperator_pow_d d)).symm
lemma displacementOperator_apply_fin (d : ℕ) [NeZero d] (p : Fin d × Fin d) (i j : Fin d) :
    displacementOperator d p i j =
      if i = j + p.1
      then displacementPhase d ^ (p.1.val * p.2.val) * standardRoot d ^ (j.val * p.2.val)
      else 0 := by
  simp [displacementOperator, Matrix.mul_apply, phaseOperator_pow_eq_diagonal,
    shiftOperator_pow_apply_fin, Matrix.diagonal_apply, eq_comm]
lemma displacementOperator_mul_conjTranspose (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    displacementOperator d p * (displacementOperator d p).conjTranspose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, displacementOperator_apply_fin]
  have hshift (a x : Fin d) : a = x + p.1 ↔ x = a - p.1 := by
    constructor
    · exact fun h => eq_sub_iff_add_eq.mpr h.symm
    · exact fun h => (eq_sub_iff_add_eq.mp h).symm
  simp_rw [hshift]
  by_cases h : i = j
  · subst j
    simpa [mul_comm] using star_mul_self_of_norm_eq_one
      (displacementPhase d ^ (p.1.val * p.2.val) *
        standardRoot d ^ ((i - p.1).val * p.2.val)) (by simp)
  · simp [h]
lemma conjTranspose_mul_displacementOperator (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    (displacementOperator d p).conjTranspose * displacementOperator d p = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq (Fin d) (Fin d) ℂ rfl).mpr
    (displacementOperator_mul_conjTranspose d p)
def displacementMulPhase (d : ℕ) [NeZero d] (p q : Fin d × Fin d) : ℂ :=
  displacementPhase d ^ (p.1.val * p.2.val) *
    displacementPhase d ^ (q.1.val * q.2.val) *
    standardRoot d ^ ((p.2 * q.1 : Fin d).val) *
    (displacementPhase d ^ ((p.1 + q.1).val * (p.2 + q.2).val))⁻¹
private lemma displacementMulPhase_comm (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    displacementMulPhase d p q = whCharacter d p q * displacementMulPhase d q p := by
  simp only [displacementMulPhase]
  change
    displacementPhase d ^ (p.1.val * p.2.val) * displacementPhase d ^ (q.1.val * q.2.val) *
          omegaFin d (p.2 * q.1) *
          (displacementPhase d ^ ((p.1 + q.1).val * (p.2 + q.2).val))⁻¹ =
      whCharacter d p q *
        (displacementPhase d ^ (q.1.val * q.2.val) * displacementPhase d ^ (p.1.val * p.2.val) *
          omegaFin d (q.2 * p.1) *
          (displacementPhase d ^ ((q.1 + p.1).val * (q.2 + p.2).val))⁻¹)
  simp only [whCharacter, sub_eq_add_neg,
    omegaFin_add, omegaFin_neg]
  have hω : omegaFin d (p.1 * q.2) ≠ 0 := by
    simp [omegaFin, standardRoot]
  rw [mul_comm q.2 p.1, add_comm q.1 p.1, add_comm q.2 p.2]
  field_simp
lemma displacementOperator_mul_displacementOperator (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    displacementOperator d p * displacementOperator d q =
      displacementMulPhase d p q • displacementOperator d (p.1 + q.1, p.2 + q.2) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, displacementOperator_apply_fin,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single (j + q.1)]
  · have hindex : j + q.1 + p.1 = j + (p.1 + q.1) := by abel
    rw [hindex]
    by_cases h : i = j + (p.1 + q.1)
    · rw [ite_eq_left h, ite_eq_left h]
      have hphase :
          displacementPhase d ^ (p.1.val * p.2.val) *
              (displacementPhase d ^ (q.1.val * q.2.val) *
                omegaFin d (j * p.2 + (j * q.2 + q.1 * p.2))) =
            standardRoot d ^ (q.1 * p.2 : Fin d).val *
              (displacementPhase d ^ (p.1.val * p.2.val) *
                (displacementPhase d ^ (q.1.val * q.2.val) * omegaFin d (j * p.2 + j * q.2))) := by
        rw [show standardRoot d ^ (q.1 * p.2 : Fin d).val =
          omegaFin d (q.1 * p.2) from rfl]
        simp only [omegaFin_add]
        ring
      simpa [displacementMulPhase, omega_pow_mul_eq_omegaFin, displacementPhase_ne_zero,
        mul_assoc, mul_left_comm, mul_comm, omegaFin_add, mul_add, add_left_comm, add_comm] using hphase
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · intro b _ hb
    simp [hb]
  · simp
lemma displacementOperator_commutation (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    displacementOperator d p * displacementOperator d q =
      whCharacter d p q • (displacementOperator d q * displacementOperator d p) := by
  rw [displacementOperator_mul_displacementOperator,
    displacementOperator_mul_displacementOperator, displacementMulPhase_comm]
  simp [smul_smul, add_comm]
@[simp] lemma norm_displacementMulPhase (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    ‖displacementMulPhase d p q‖ = 1 := by
  simp [displacementMulPhase]
@[simp] lemma displacementMulPhase_ne_zero (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    displacementMulPhase d p q ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)
lemma displacementOperator_conjugation_comp (d : ℕ) [NeZero d]
    (p q : Fin d × Fin d) (M : (Matrix (Fin d) (Fin d) ℂ)) :
    displacementOperator d p *
        (displacementOperator d q * M * (displacementOperator d q).conjTranspose) *
        (displacementOperator d p).conjTranspose =
      displacementOperator d (p + q) * M * (displacementOperator d (p + q)).conjTranspose := by
  simp only [Matrix.mul_assoc]
  rw [← conjTranspose_mul (displacementOperator d p) (displacementOperator d q),
    ← Matrix.mul_assoc (displacementOperator d p) (displacementOperator d q),
    displacementOperator_mul_displacementOperator]
  simp only [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, star_mul_self_of_norm_eq_one _ (norm_displacementMulPhase d p q),
    one_smul]
  rfl
lemma conjTranspose_displacementOperator (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    (displacementOperator d p).conjTranspose =
      (displacementMulPhase d (-p) p)⁻¹ • displacementOperator d (-p) := by
  refine (left_inv_eq_right_inv ?_ (displacementOperator_mul_conjTranspose d p)).symm
  simp [displacementOperator_mul_displacementOperator, smul_smul]
theorem displacementOperator_conj_displacementOperator (d : ℕ) [NeZero d]
    (p k : Fin d × Fin d) :
    displacementOperator d p * displacementOperator d k *
        (displacementOperator d p).conjTranspose =
      whCharacter d p k • displacementOperator d k := by
  rw [displacementOperator_commutation]
  simp only [smul_mul_assoc, Matrix.mul_assoc, displacementOperator_mul_conjTranspose,
    Matrix.mul_one]
private lemma parityOperator_conj_apply (d : ℕ)
    (M : (Matrix (Fin d) (Fin d) ℂ)) (i j : Fin d) :
    (parityOperator d * M * (parityOperator d).conjTranspose) i j = M (-i) (-j) := by
  simp [parityOperator, Matrix.mul_apply, Matrix.conjTranspose_apply]
def displacementParityPhase (d : ℕ) [NeZero d] (p : Fin d × Fin d) : ℂ :=
  displacementPhase d ^ (p.1.val * p.2.val) *
    (displacementPhase d ^ ((-p.1).val * (-p.2).val))⁻¹
lemma parityOperator_conjugates_displacementOperator (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    parityOperator d * displacementOperator d p * (parityOperator d).conjTranspose =
      displacementParityPhase d p • displacementOperator d (-p.1, -p.2) := by
  ext i j
  simp [parityOperator_conj_apply, displacementOperator_apply_fin, displacementParityPhase,
    neg_eq_iff_eq_neg, neg_add_rev, add_comm, omega_pow_mul_eq_omegaFin, neg_mul, mul_neg,
    mul_assoc, displacementPhase_ne_zero]
end SIC
end
end

section
noncomputable section
open Matrix Module
open scoped MatrixGroups
namespace SIC
lemma trace_displacementOperator (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    (displacementOperator d p).trace = if p = 0 then (d : ℂ) else 0 := by
  rcases p with ⟨p₁, p₂⟩
  by_cases hp₁ : p₁ = 0 <;>
    simp [Matrix.trace, Matrix.diag, displacementOperator_apply_fin, hp₁, omega_geom_sum]
lemma displacementOperator_HS_orthogonal (d : ℕ) [NeZero d] (p q : Fin d × Fin d) :
    ((displacementOperator d p).conjTranspose * displacementOperator d q).trace =
      if p = q then (d : ℂ) else 0 := by
  rw [conjTranspose_displacementOperator, Matrix.smul_mul,
    displacementOperator_mul_displacementOperator, smul_smul, Matrix.trace_smul,
    trace_displacementOperator]
  rw [show (((-p).1 + q.1, (-p).2 + q.2) : Fin d × Fin d) = -p + q from rfl]
  by_cases hpq : p = q <;> simp [hpq, neg_add_eq_zero]
theorem displacementOperator_linearIndependent (d : ℕ) [NeZero d] :
    LinearIndependent ℂ (displacementOperator d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hp := congrArg (fun M : (Matrix (Fin d) (Fin d) ℂ) =>
    ((displacementOperator d p).conjTranspose * M).trace) hc
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    displacementOperator_HS_orthogonal, mul_zero, Matrix.trace_zero] at hp
  have hp' : c p * (d : ℂ) = 0 := by
    simpa [eq_comm] using hp
  exact (mul_eq_zero.mp hp').resolve_right
    (show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d)
noncomputable def displacementBasis (d : ℕ) [NeZero d] :
    Basis (Fin d × Fin d) ℂ ((Matrix (Fin d) (Fin d) ℂ)) :=
  basisOfLinearIndependentOfCardEqFinrank' (displacementOperator d)
    (displacementOperator_linearIndependent d) (by simp [Module.finrank_matrix])
@[simp]
lemma displacementBasis_apply (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    displacementBasis d p = displacementOperator d p := by
  simp [displacementBasis]
lemma displacementBasis_repr (d : ℕ) [NeZero d]
    (M : (Matrix (Fin d) (Fin d) ℂ)) (p : Fin d × Fin d) :
    (displacementBasis d).repr M p =
      (d : ℂ)⁻¹ * ((displacementOperator d p).conjTranspose * M).trace := by
  have hsum := congrArg (fun N : (Matrix (Fin d) (Fin d) ℂ) =>
    ((displacementOperator d p).conjTranspose * N).trace) ((displacementBasis d).sum_repr M)
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    displacementBasis_apply, displacementOperator_HS_orthogonal] at hsum
  have hp : (displacementBasis d).repr M p * (d : ℂ) =
      ((displacementOperator d p).conjTranspose * M).trace := by
    simpa [eq_comm] using hsum
  rw [← hp]
  field_simp [show (d : ℂ) ≠ 0 by exact_mod_cast NeZero.ne d]
theorem displacementOperator_reconstruction (d : ℕ) [NeZero d]
    (M : (Matrix (Fin d) (Fin d) ℂ)) :
    M = ∑ p : Fin d × Fin d,
      ((d : ℂ)⁻¹ * ((displacementOperator d p).conjTranspose * M).trace) •
        displacementOperator d p := by
  calc
    M = ∑ p : Fin d × Fin d, (displacementBasis d).repr M p • displacementOperator d p := by
      simpa using ((displacementBasis d).sum_repr M).symm
    _ = ∑ p : Fin d × Fin d,
        ((d : ℂ)⁻¹ * ((displacementOperator d p).conjTranspose * M).trace) •
          displacementOperator d p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [displacementBasis_repr]
theorem displacementOperator_expansion (d : ℕ) [NeZero d]
    (M : (Matrix (Fin d) (Fin d) ℂ)) :
    M = ∑ p : Fin d × Fin d,
      ((d : ℂ)⁻¹ * (M * (displacementOperator d p).conjTranspose).trace) •
        displacementOperator d p := by
  calc
    M = ∑ p : Fin d × Fin d,
        ((d : ℂ)⁻¹ * ((displacementOperator d p).conjTranspose * M).trace) •
          displacementOperator d p :=
      displacementOperator_reconstruction d M
    _ = ∑ p : Fin d × Fin d,
        ((d : ℂ)⁻¹ * (M * (displacementOperator d p).conjTranspose).trace) •
          displacementOperator d p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.trace_mul_comm]
theorem displacementOperator_conjugation_expansion (d : ℕ) [NeZero d]
    (M : (Matrix (Fin d) (Fin d) ℂ)) (p : Fin d × Fin d) :
    displacementOperator d p * M * (displacementOperator d p).conjTranspose =
      ∑ k : Fin d × Fin d,
        ((d : ℂ)⁻¹ * (M * (displacementOperator d k).conjTranspose).trace *
          whCharacter d p k) • displacementOperator d k := by
  calc
    displacementOperator d p * M * (displacementOperator d p).conjTranspose =
        displacementOperator d p *
          (∑ k : Fin d × Fin d,
            ((d : ℂ)⁻¹ * (M * (displacementOperator d k).conjTranspose).trace) •
              displacementOperator d k) *
          (displacementOperator d p).conjTranspose := by
      rw [← displacementOperator_expansion d M]
    _ = ∑ k : Fin d × Fin d,
        ((d : ℂ)⁻¹ * (M * (displacementOperator d k).conjTranspose).trace *
          whCharacter d p k) • displacementOperator d k := by
      simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, smul_mul_assoc,
        displacementOperator_conj_displacementOperator, smul_smul]
private lemma trace_displacementOperator_mul_of_isHermitian (d : ℕ) [NeZero d]
    {M : (Matrix (Fin d) (Fin d) ℂ)} (hM : M.IsHermitian) (k : Fin d × Fin d) :
    (displacementOperator d k * M).trace =
      star (M * (displacementOperator d k).conjTranspose).trace := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hM.eq] using
    Matrix.trace_conjTranspose (M * (displacementOperator d k).conjTranspose)
theorem displacementOperator_conjugation_correlation (d : ℕ) [NeZero d]
    {M : (Matrix (Fin d) (Fin d) ℂ)} (hM : M.IsHermitian) (p : Fin d × Fin d) :
    ((displacementOperator d p * M * (displacementOperator d p).conjTranspose) * M).trace =
      (d : ℂ)⁻¹ * ∑ k : Fin d × Fin d,
        whCharacter d p k *
          (Complex.normSq (M * (displacementOperator d k).conjTranspose).trace : ℂ) := by
  rw [displacementOperator_conjugation_expansion]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [trace_displacementOperator_mul_of_isHermitian d hM]
  change
    ((d : ℂ)⁻¹ * (M * (displacementOperator d k).conjTranspose).trace * whCharacter d p k) *
        star (M * (displacementOperator d k).conjTranspose).trace =
      (d : ℂ)⁻¹ *
        (whCharacter d p k *
          (Complex.normSq (M * (displacementOperator d k).conjTranspose).trace : ℂ))
  have hnorm :
      star (M * (displacementOperator d k).conjTranspose).trace *
          (M * (displacementOperator d k).conjTranspose).trace =
        (Complex.normSq (M * (displacementOperator d k).conjTranspose).trace : ℂ) := by
    simpa only [Complex.star_def] using
      (Complex.normSq_eq_conj_mul_self
        (z := (M * (displacementOperator d k).conjTranspose).trace)).symm
  calc
    (d : ℂ)⁻¹ * (M * (displacementOperator d k).conjTranspose).trace * whCharacter d p k *
        star (M * (displacementOperator d k).conjTranspose).trace =
      (d : ℂ)⁻¹ * (whCharacter d p k *
        (star (M * (displacementOperator d k).conjTranspose).trace *
          (M * (displacementOperator d k).conjTranspose).trace)) := by ring
    _ = (d : ℂ)⁻¹ * (whCharacter d p k *
        (Complex.normSq (M * (displacementOperator d k).conjTranspose).trace : ℂ)) := by
      rw [hnorm]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {d : ℕ}
structure IsHProjector (P : (Matrix (Fin d) (Fin d) ℂ)) : Prop where
  hermitian : P.IsHermitian
  idempotent : P ^ 2 = P
structure IsRankRHProjector (r : ℕ) (P : (Matrix (Fin d) (Fin d) ℂ)) : Prop where
  isHProjector : IsHProjector P
  rank_eq : P.rank = r
def IsPHermitian (M : (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  M.conjTranspose = parityOperator d * M * (parityOperator d).conjTranspose
lemma trace_eq_rank_of_idempotent (P : (Matrix (Fin d) (Fin d) ℂ)) (hP : P ^ 2 = P) :
    P.trace = (P.rank : ℂ) := by
  have hP' : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, ← sq, hP]
  have hproj : LinearMap.IsProj (LinearMap.range P.toLin') P.toLin' :=
    LinearMap.IsIdempotentElem.isProj_range P.toLin' hP'
  rw [← Matrix.trace_toLin'_eq P, hproj.trace]
  have hrank :=
    P.rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
  rw [Matrix.toLin_eq_toLin'] at hrank
  exact_mod_cast hrank.symm
lemma IsRankRHProjector.trace_eq {r : ℕ} {P : (Matrix (Fin d) (Fin d) ℂ)}
    (hP : IsRankRHProjector r P) : P.trace = (r : ℂ) := by
  rw [trace_eq_rank_of_idempotent P hP.isHProjector.idempotent, hP.rank_eq]
lemma IsPHermitian.smul {M : (Matrix (Fin d) (Fin d) ℂ)}
    (hM : IsPHermitian M) {c : ℂ} (hc : IsSelfAdjoint c) :
    IsPHermitian (c • M) := by
  unfold IsPHermitian at hM ⊢
  rw [Matrix.conjTranspose_smul, hc.star_eq, hM,
    Matrix.mul_smul, Matrix.smul_mul]
lemma matrix_fin_one_eq_trace_smul_one (A : (Matrix (Fin 1) (Fin 1) ℂ)) :
    A = A.trace • (1 : (Matrix (Fin 1) (Fin 1) ℂ)) := by
  ext i j
  simp [Matrix.trace_fin_one, Subsingleton.elim i 0, Subsingleton.elim j 0]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
noncomputable def integerDisplacement (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    (Matrix (Fin d) (Fin d) ℂ) :=
  let q := intPhaseSpaceToFin d p
  (displacementPhase d) ^ (p 0 * p 1 - (q.1.val : ℤ) * q.2.val) • displacementOperator d q
lemma integerDisplacement_eq_smul (d : ℕ) [NeZero d] (p : IntPhaseSpace) (a b : ℕ)
    (ha : ((a : ℕ) : ZMod d) = ((p 0 : ℤ) : ZMod d))
    (hb : ((b : ℕ) : ZMod d) = ((p 1 : ℤ) : ZMod d)) :
    integerDisplacement d p =
      displacementPhase d ^ (p 0 * p 1) • (shiftOperator d ^ a * phaseOperator d ^ b) := by
  have hxi : displacementPhase d ≠ 0 := by simp [displacementPhase]
  have hX : shiftOperator d ^ (intToFin d (p 0)).val = shiftOperator d ^ a :=
    pow_eq_pow_of_modEq
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [intToFin_cast, ← ha])) (shiftOperator_pow_d d)
  have hZ : phaseOperator d ^ (intToFin d (p 1)).val = phaseOperator d ^ b :=
    pow_eq_pow_of_modEq
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [intToFin_cast, ← hb])) (phaseOperator_pow_d d)
  simp only [integerDisplacement, intPhaseSpaceToFin, displacementOperator]
  rw [hX, hZ, smul_smul, ← zpow_natCast (displacementPhase d) _, ← zpow_add₀ hxi]
  congr 2
  push_cast
  ring
@[simp]
lemma integerDisplacement_finPhaseSpaceToInt (d : ℕ) [NeZero d]
    (p : Fin d × Fin d) :
    integerDisplacement d (finPhaseSpaceToInt p) = displacementOperator d p := by
  simp only [integerDisplacement]
  rw [intPhaseSpaceToFin_finPhaseSpaceToInt]
  simp [finPhaseSpaceToInt]
@[simp]
lemma integerDisplacement_zero (d : ℕ) [NeZero d] :
    integerDisplacement d 0 = (1 : (Matrix (Fin d) (Fin d) ℂ)) := by
  simp [integerDisplacement, intPhaseSpaceToFin, intToFin]
lemma trace_integerDisplacement_of_mod_ne_zero (d : ℕ) [NeZero d]
    (p : IntPhaseSpace) (hp : intPhaseSpaceMod d p ≠ 0) :
    (integerDisplacement d p).trace = 0 := by
  simp only [integerDisplacement, Matrix.trace_smul]
  rw [trace_displacementOperator]
  rw [ite_eq_right]
  · simp
  · rwa [intPhaseSpaceToFin_eq_zero_iff]
private lemma D_adjoint_phase_eq_parity_phase (d : ℕ) [NeZero d]
    (p : Fin d × Fin d) :
    (displacementMulPhase d (-p) p)⁻¹ = displacementParityPhase d p := by
  have hneg :
      (standardRoot d ^ ((-p.2) * p.1 : Fin d).val)⁻¹ =
        standardRoot d ^ (p.1.val * p.2.val) := by
    rw [show (-p.2) * p.1 = -(p.1 * p.2) by simp [mul_comm]]
    change (omegaFin d (-(p.1 * p.2)))⁻¹ = _
    rw [omegaFin_neg, inv_inv, ← omega_pow_mul_eq_omegaFin]
  have hxi :
      standardRoot d ^ (p.1.val * p.2.val) =
        displacementPhase d ^ (p.1.val * p.2.val) * displacementPhase d ^ (p.1.val * p.2.val) := by
    rw [← mul_pow, ← pow_two, displacementPhase_sq]
  simp only [displacementMulPhase, displacementParityPhase, Prod.fst_neg, Prod.snd_neg,
    neg_add_cancel, Fin.val_zero, zero_mul, pow_zero, inv_one, mul_one, mul_inv_rev]
  rw [hneg, hxi]
  have hx : displacementPhase d ^ (p.1.val * p.2.val) ≠ 0 := pow_ne_zero _ (by
    simpa only [ne_eq, displacementPhase] using neg_ne_zero.mpr (Complex.exp_ne_zero _))
  field_simp
private lemma displacementOperator_isPHermitian (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    IsPHermitian (displacementOperator d p) := by
  unfold IsPHermitian
  rw [conjTranspose_displacementOperator, parityOperator_conjugates_displacementOperator,
    D_adjoint_phase_eq_parity_phase]
  rfl
private lemma integerDisplacement_phase_dvd {d : ℕ} [NeZero d]
    (p : IntPhaseSpace) :
    (d : ℤ) ∣ p 0 * p 1 -
      ((intPhaseSpaceToFin d p).1.val : ℤ) *
        (intPhaseSpaceToFin d p).2.val := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
  simp only [Int.cast_natCast]
  change (p 0 : ZMod d) * (p 1 : ZMod d) -
    ((intToFin d (p 0)).val : ZMod d) *
      ((intToFin d (p 1)).val : ZMod d) = 0
  rw [intToFin_cast, intToFin_cast]
  ring
private lemma displacementPhase_pow_d_isSelfAdjoint (d : ℕ) [NeZero d] :
    IsSelfAdjoint (displacementPhase d ^ d) := by
  have hsq : (displacementPhase d ^ d) ^ 2 = 1 := by
    rw [← pow_mul, show d * 2 = 2 * d by omega, displacementPhase_pow_two_d]
  rcases sq_eq_one_iff.mp hsq with h | h
  · rw [h]
    exact IsSelfAdjoint.one ℂ
  · rw [h]
    exact (IsSelfAdjoint.one ℂ).neg
private lemma integerDisplacement_phase_isSelfAdjoint {d : ℕ} [NeZero d]
    (p : IntPhaseSpace) :
    IsSelfAdjoint
      ((displacementPhase d) ^ (p 0 * p 1 -
        ((intPhaseSpaceToFin d p).1.val : ℤ) *
          (intPhaseSpaceToFin d p).2.val)) := by
  rcases integerDisplacement_phase_dvd (d := d) p with ⟨k, hk⟩
  rw [hk, zpow_mul, zpow_natCast]
  exact (displacementPhase_pow_d_isSelfAdjoint d).zpow₀ k
lemma integerDisplacement_isPHermitian (d : ℕ) [NeZero d]
    (p : IntPhaseSpace) : IsPHermitian (integerDisplacement d p) := by
  unfold integerDisplacement
  exact (displacementOperator_isPHermitian d (intPhaseSpaceToFin d p)).smul
    (integerDisplacement_phase_isSelfAdjoint p)
theorem conjTranspose_integerDisplacement (d : ℕ) [NeZero d] (p : IntPhaseSpace) :
    (integerDisplacement d p).conjTranspose = integerDisplacement d (-p) := by
  have hxi : displacementPhase d ≠ 0 := by simp [displacementPhase]
  have h : (integerDisplacement d p).conjTranspose =
      parityOperator d * integerDisplacement d p * (parityOperator d).conjTranspose :=
    integerDisplacement_isPHermitian d p
  rw [h, integerDisplacement, Matrix.mul_smul, Matrix.smul_mul,
    parityOperator_conjugates_displacementOperator,
    integerDisplacement, intPhaseSpaceToFin_neg, smul_smul]
  congr 1
  simp only [displacementParityPhase]
  rw [← zpow_natCast (displacementPhase d)
      ((intPhaseSpaceToFin d p).1.val * (intPhaseSpaceToFin d p).2.val),
    ← zpow_natCast (displacementPhase d)
      ((-(intPhaseSpaceToFin d p).1).val * (-(intPhaseSpaceToFin d p).2).val),
    ← zpow_neg, ← zpow_add₀ hxi, ← zpow_add₀ hxi]
  congr 1
  simp only [Pi.neg_apply]
  push_cast
  ring
lemma integerDisplacement_mul (d : ℕ) [NeZero d] (p q : IntPhaseSpace) :
    integerDisplacement d p * integerDisplacement d q =
      (displacementPhase d) ^ intSymplecticForm p q • integerDisplacement d (p + q) := by
  let P := intPhaseSpaceToFin d p
  let Q := intPhaseSpaceToFin d q
  have hfin : intPhaseSpaceToFin d (p + q) = (P.1 + Q.1, P.2 + Q.2) := by
    apply Prod.ext
    · apply (ZMod.finEquiv d).injective
      simp [P, Q, intPhaseSpaceToFin, intToFin]
    · apply (ZMod.finEquiv d).injective
      simp [P, Q, intPhaseSpaceToFin, intToFin]
  have hD : displacementMulPhase d P Q =
      displacementPhase d ^ ((P.1.val : ℤ) * P.2.val + (Q.1.val : ℤ) * Q.2.val +
        2 * ((P.2 * Q.1 : Fin d).val : ℤ) -
        ((P.1 + Q.1).val : ℤ) * (P.2 + Q.2).val) := by
    rw [displacementMulPhase, ← displacementPhase_sq]
    change displacementPhase d ^ ((P.1.val * P.2.val : ℕ) : ℤ) *
        displacementPhase d ^ ((Q.1.val * Q.2.val : ℕ) : ℤ) *
        (displacementPhase d ^ (2 : ℤ)) ^ (((P.2 * Q.1 : Fin d).val : ℕ) : ℤ) *
        (displacementPhase d ^ (((P.1 + Q.1).val * (P.2 + Q.2).val : ℕ) : ℤ))⁻¹ = _
    rw [← zpow_mul, ← zpow_neg, ← zpow_add₀ (displacementPhase_ne_zero d),
      ← zpow_add₀ (displacementPhase_ne_zero d), ← zpow_add₀ (displacementPhase_ne_zero d)]
    congr 1
  simp only [integerDisplacement, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    displacementOperator_mul_displacementOperator]
  rw [show intPhaseSpaceToFin d p = P from rfl,
    show intPhaseSpaceToFin d q = Q from rfl, hfin, hD]
  simp only [Pi.add_apply,
    ← zpow_add₀ (displacementPhase_ne_zero d)]
  congr 1
  apply displacementPhase_zpow_eq_of_dbar_dvd_sub
  have hdvd : (d : ℤ) ∣ ((P.2 * Q.1 : Fin d).val : ℤ) - p 1 * q 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    rw [Int.cast_sub]
    push_cast
    change (((P.2 * Q.1 : Fin d).val : ZMod d) -
      (p 1 : ZMod d) * (q 0 : ZMod d)) = 0
    have hval : (((P.2 * Q.1 : Fin d).val : ZMod d)) =
        (P.2 : ZMod d) * (Q.1 : ZMod d) := by
      rw [Fin.val_mul, ZMod.natCast_mod, Nat.cast_mul]
    rw [hval]
    change ((P.2.val : ZMod d) * (Q.1.val : ZMod d) -
      (p 1 : ZMod d) * (q 0 : ZMod d)) = 0
    simp [P, Q, intPhaseSpaceToFin]
  obtain ⟨k, hk⟩ := hdvd
  have hdbar : (dbar d : ℤ) ∣ 2 * (d : ℤ) := by
    exact_mod_cast dbar_dvd_two_mul d
  obtain ⟨m, hm⟩ := hdbar
  refine ⟨m * k, ?_⟩
  simp only [intSymplecticForm]
  calc
    _ = 2 * (((P.2 * Q.1 : Fin d).val : ℤ) - p 1 * q 0) := by ring
    _ = 2 * ((d : ℤ) * k) := by rw [hk]
    _ = (2 * (d : ℤ)) * k := by ring
    _ = (dbar d : ℤ) * (m * k) := by rw [hm]; ring
theorem integerDisplacement_ne_zero {d : ℕ} [NeZero d] (p : IntPhaseSpace) :
    integerDisplacement d p ≠ 0 := by
  apply left_ne_zero_of_mul_eq_one (b := integerDisplacement d (-p))
  simpa [intSymplecticForm, mul_comm] using integerDisplacement_mul d p (-p)
private lemma integerDisplacement_eq_phase_smul {d : ℕ} [NeZero d]
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    integerDisplacement d p' =
      (displacementPhase d) ^ (p' 0 * p' 1 - p 0 * p 1) • integerDisplacement d p := by
  have hq := intPhaseSpaceToFin_eq_of_mod_eq h
  simp only [integerDisplacement]
  rw [hq, smul_smul]
  congr 1
  rw [← zpow_add₀ (by simp [displacementPhase])]
  congr 1
  ring
private lemma dbar_dvd_representativeChangeExponent {d : ℕ}
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    (dbar d : ℤ) ∣
      (p' 0 * p' 1 - p 0 * p 1) + intSymplecticForm p' p := by
  obtain ⟨q, rfl⟩ := exists_eq_add_smul_of_intPhaseSpaceMod_eq d h
  by_cases hd : d % 2 = 1
  · rw [dbar, ite_eq_left hd]
    refine ⟨q 1 * (2 * p 0 + (d : ℤ) * q 0), ?_⟩
    simp only [intSymplecticForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hd₀ : d % 2 = 0 := by omega
    obtain ⟨k, hk⟩ := (Nat.dvd_iff_mod_eq_zero.mpr hd₀ : 2 ∣ d)
    rw [dbar, ite_eq_right hd]
    refine ⟨q 1 * (p 0 + (k : ℤ) * q 0), ?_⟩
    simp only [intSymplecticForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast [hk]
    ring
theorem integerDisplacement_change_representative {d : ℕ} [NeZero d]
    {p p' : IntPhaseSpace} (h : intPhaseSpaceMod d p' = intPhaseSpaceMod d p) :
    integerDisplacement d p' =
      (displacementPhase d) ^ (-intSymplecticForm p' p) • integerDisplacement d p := by
  rw [integerDisplacement_eq_phase_smul h]
  congr 1
  obtain ⟨k, hk⟩ := dbar_dvd_representativeChangeExponent h
  have hexp : p' 0 * p' 1 - p 0 * p 1 =
      -intSymplecticForm p' p + (dbar d : ℤ) * k := by
    linear_combination hk
  rw [hexp, zpow_add₀ (by simp [displacementPhase]), zpow_mul, zpow_natCast,
    displacementPhase_pow_dbar, one_zpow, mul_one]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
noncomputable def dedekindSawtooth (x : ℚ) : ℚ := if x.den = 1 then 0 else x - ⌊x⌋ - 1/2
@[simp]
lemma dedekindSawtooth_of_den_eq_one {x : ℚ} (h : x.den = 1) : dedekindSawtooth x = 0 := by
  unfold dedekindSawtooth
  simp [h]
lemma den_eq_one_iff_fract_eq_zero (x : ℚ) : x.den = 1 ↔ Int.fract x = 0 := by
  rw [Int.fract_eq_zero_iff]
  constructor
  · intro h
    exact ⟨x.num, (Rat.den_eq_one_iff x).mp h⟩
  · rintro ⟨z, hz⟩
    rw [← hz]
    simp
lemma dedekindSawtooth_of_fract_ne_zero {x : ℚ} (h : Int.fract x ≠ 0) :
    dedekindSawtooth x = Int.fract x - 1 / 2 := by
  have hden : x.den ≠ 1 := fun hc => h ((den_eq_one_iff_fract_eq_zero x).mp hc)
  unfold dedekindSawtooth
  rw [ite_eq_right hden, Int.fract]
lemma dedekindSawtooth_neg (x : ℚ) : dedekindSawtooth (-x) = -dedekindSawtooth x := by
  rcases eq_or_ne (Int.fract x) 0 with h | h
  · have hx : x.den = 1 := (den_eq_one_iff_fract_eq_zero x).mpr h
    have hnx : (-x).den = 1 :=
      (den_eq_one_iff_fract_eq_zero (-x)).mpr (Int.fract_neg_eq_zero.mpr h)
    simp [dedekindSawtooth_of_den_eq_one hx, dedekindSawtooth_of_den_eq_one hnx]
  · have hnx : Int.fract (-x) ≠ 0 := Int.fract_neg_eq_zero.not.mpr h
    rw [dedekindSawtooth_of_fract_ne_zero h, dedekindSawtooth_of_fract_ne_zero hnx,
      Int.fract_neg h]
    ring
lemma dedekindSawtooth_add_intCast (x : ℚ) (k : ℤ) :
    dedekindSawtooth (x + (k : ℚ)) = dedekindSawtooth x := by
  rcases eq_or_ne (Int.fract x) 0 with h | h
  · have hx' : Int.fract (x + (k : ℚ)) = 0 := by rw [Int.fract_add_intCast]; exact h
    have hx : x.den = 1 := (den_eq_one_iff_fract_eq_zero x).mpr h
    have hx'' : (x + (k : ℚ)).den = 1 := (den_eq_one_iff_fract_eq_zero _).mpr hx'
    simp [dedekindSawtooth_of_den_eq_one hx, dedekindSawtooth_of_den_eq_one hx'']
  · have hx' : Int.fract (x + (k : ℚ)) ≠ 0 := by rw [Int.fract_add_intCast]; exact h
    rw [dedekindSawtooth_of_fract_ne_zero h, dedekindSawtooth_of_fract_ne_zero hx',
      Int.fract_add_intCast]
noncomputable def dedekindSum (a b : ℤ) : ℚ :=
  ∑ n ∈ Finset.range (b.natAbs - 1),
    let nn := (n + 1 : ℤ)
    dedekindSawtooth (nn / b) * dedekindSawtooth (nn * a / b)
@[simp]
lemma dedekindSum_of_snd_eq_zero (a : ℤ) : dedekindSum a 0 = 0 := by
  simp [dedekindSum]
lemma dedekindSum_neg_left (a b : ℤ) :
    dedekindSum (-a) b = -dedekindSum a b := by
  unfold dedekindSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  push_cast
  have key : ((n : ℚ) + 1) * (-(a : ℚ)) / (b : ℚ) = -(((n : ℚ) + 1) * (a : ℚ) / (b : ℚ)) := by
    ring
  rw [key, dedekindSawtooth_neg]
  ring
lemma dedekindSum_neg_right (a b : ℤ) :
    dedekindSum a (-b) = dedekindSum a b := by
  unfold dedekindSum
  simp only [Int.natAbs_neg]
  apply Finset.sum_congr rfl
  intro n _
  rw [show ((n + 1 : ℤ) : ℚ) / ((-b : ℤ) : ℚ) =
      -(((n + 1 : ℤ) : ℚ) / (b : ℚ)) by push_cast; ring,
    show ((n + 1 : ℤ) : ℚ) * (a : ℚ) / ((-b : ℤ) : ℚ) =
      -(((n + 1 : ℤ) : ℚ) * (a : ℚ) / (b : ℚ)) by push_cast; ring,
    dedekindSawtooth_neg, dedekindSawtooth_neg]
  ring
lemma dedekindSum_add_mul_right (a b k : ℤ) :
    dedekindSum (a + k * b) b = dedekindSum a b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [dedekindSum_of_snd_eq_zero]
  unfold dedekindSum
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  push_cast
  have key : ((n : ℚ) + 1) * ((a : ℚ) + (k : ℚ) * (b : ℚ)) / (b : ℚ) =
      ((n : ℚ) + 1) * (a : ℚ) / (b : ℚ) + ((((n : ℤ) + 1) * k : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [key, dedekindSawtooth_add_intCast]
lemma dedekindSawtooth_natCast_div_of_bounds {a b j : ℕ} (hb : 0 < b)
    (hlo : j * b ≤ a) (hhi : a < (j + 1) * b) (hne : a ≠ j * b) :
    dedekindSawtooth ((a : ℚ) / (b : ℚ)) = (a : ℚ) / (b : ℚ) - (j : ℚ) - 1 / 2 := by
  have hdiv : a / b = j := Nat.div_eq_of_lt_le hlo hhi
  have hfloor : ⌊(a : ℚ) / (b : ℚ)⌋ = (j : ℤ) := by
    rw [Rat.floor_natCast_div_natCast]
    exact_mod_cast hdiv
  have hfract : Int.fract ((a : ℚ) / (b : ℚ)) ≠ 0 := by
    rw [Int.fract, hfloor]
    have hb' : (b : ℚ) ≠ 0 := by positivity
    intro hcontra
    rw [sub_eq_zero, div_eq_iff hb'] at hcontra
    exact hne (by exact_mod_cast hcontra)
  rw [dedekindSawtooth_of_fract_ne_zero hfract, Int.fract, hfloor]
  push_cast
  ring
lemma dedekindSum_eq_sum_Ico (a : ℤ) (γ : ℕ) :
    dedekindSum a (γ : ℤ) =
      ∑ r ∈ Finset.Ico 1 γ,
        dedekindSawtooth ((r : ℚ) / (γ : ℚ)) * dedekindSawtooth ((r : ℚ) * (a : ℚ) / (γ : ℚ)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  unfold dedekindSum
  simp only [Int.natAbs_natCast]
  apply Finset.sum_congr rfl
  intro k _
  congr 2 <;> push_cast <;> ring
private lemma dedekindSawtooth_div_eq_of_modEq {x y k : ℤ} (hk : k ≠ 0)
    (hxy : x ≡ y [ZMOD k]) :
    dedekindSawtooth ((x : ℚ) / (k : ℚ)) =
      dedekindSawtooth ((y : ℚ) / (k : ℚ)) := by
  rw [Int.modEq_iff_dvd] at hxy
  obtain ⟨q, hq⟩ := hxy
  have hrat : (y : ℚ) / (k : ℚ) = (x : ℚ) / (k : ℚ) + (q : ℚ) := by
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hqQ : (y : ℚ) - (x : ℚ) = (k : ℚ) * (q : ℚ) := by exact_mod_cast hq
    field_simp [hkQ]
    linear_combination hqQ
  rw [hrat, dedekindSawtooth_add_intCast]
private lemma dedekindSawtooth_val_mul {k : ℕ} [NeZero k] (a : ℤ) (x : ZMod k) :
    dedekindSawtooth ((((a : ZMod k) * x).val : ℕ) / (k : ℚ)) =
      dedekindSawtooth ((a : ℚ) * (x.val : ℚ) / (k : ℚ)) := by
  have hmod : (((a : ZMod k) * x).val : ℤ) ≡ a * (x.val : ℤ) [ZMOD (k : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ k).mp
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have h := dedekindSawtooth_div_eq_of_modEq
    (x := (((a : ZMod k) * x).val : ℤ)) (y := a * (x.val : ℤ)) (k := (k : ℤ))
    (by exact_mod_cast (NeZero.ne k)) hmod
  simpa only [Int.cast_natCast, Int.cast_mul] using h
lemma dedekindSum_eq_sum_range (a : ℤ) (k : ℕ) (hk : 0 < k) :
    dedekindSum a (k : ℤ) =
      ∑ r ∈ Finset.range k, dedekindSawtooth ((r : ℚ) / (k : ℚ)) *
        dedekindSawtooth ((r : ℚ) * (a : ℚ) / (k : ℚ)) := by
  rw [dedekindSum_eq_sum_Ico, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]
  simp [dedekindSawtooth]
private lemma val_finEquiv {k : ℕ} [NeZero k] (i : Fin k) :
    (ZMod.finEquiv k i).val = i.val := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl
private lemma dedekindSum_eq_sum_zmod (a : ℤ) (k : ℕ) [NeZero k] (hk : 0 < k) :
    dedekindSum a (k : ℤ) =
      ∑ x : ZMod k,
        dedekindSawtooth ((x.val : ℚ) / (k : ℚ)) *
          dedekindSawtooth ((((a : ZMod k) * x).val : ℕ) / (k : ℚ)) := by
  rw [dedekindSum_eq_sum_range a k hk, ← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv k).toEquiv
  intro i
  have hval : ((ZMod.finEquiv k).toEquiv i).val = i.val := val_finEquiv i
  rw [hval, dedekindSawtooth_val_mul]
  congr 2
  rw [hval]
  ring
private lemma dedekindSum_eq_of_mul_modEq_one_of_pos {a b c : ℤ} (hc : 0 < c)
    (hab : a * b ≡ 1 [ZMOD c]) :
    dedekindSum a c = dedekindSum b c := by
  let k := c.toNat
  have hk : 0 < k := by simpa [k] using hc
  have hkc : (k : ℤ) = c := by simp [k, hc.le]
  let _ : NeZero k := ⟨hk.ne'⟩
  have habZ : (a : ZMod k) * (b : ZMod k) = 1 := by
    rw [← Int.cast_mul, ← Int.cast_one, ZMod.intCast_eq_intCast_iff]
    simpa only [hkc] using hab
  let u : (ZMod k)ˣ := Units.mkOfMulEqOne (a : ZMod k) (b : ZMod k) habZ
  rw [← hkc, dedekindSum_eq_sum_zmod a k hk, dedekindSum_eq_sum_zmod b k hk]
  calc
    (∑ x : ZMod k,
        dedekindSawtooth ((x.val : ℚ) / (k : ℚ)) *
          dedekindSawtooth ((((a : ZMod k) * x).val : ℕ) / (k : ℚ))) =
        ∑ x : ZMod k,
          dedekindSawtooth ((((a : ZMod k) * x).val : ℕ) / (k : ℚ)) *
            dedekindSawtooth ((x.val : ℚ) / (k : ℚ)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : ZMod k,
        dedekindSawtooth ((x.val : ℚ) / (k : ℚ)) *
          dedekindSawtooth ((((b : ZMod k) * x).val : ℕ) / (k : ℚ)) := by
      apply Fintype.sum_equiv u.mulLeft
      intro x
      simp only [u, Units.mulLeft_apply, Units.val_mkOfMulEqOne]
      rw [show (b : ZMod k) * ((a : ZMod k) * x) = x by
        rw [← mul_assoc, mul_comm (b : ZMod k) a, habZ, one_mul]]
lemma dedekindSum_eq_of_mul_modEq_one {a b c : ℤ} (hc : c ≠ 0)
    (hab : a * b ≡ 1 [ZMOD c]) :
    dedekindSum a c = dedekindSum b c := by
  rcases lt_or_gt_of_ne hc with hcneg | hcpos
  · have hab' : a * b ≡ 1 [ZMOD -c] := by
      rw [Int.modEq_iff_dvd] at hab ⊢
      exact neg_dvd.mpr hab
    calc
      dedekindSum a c = dedekindSum a (-c) := (dedekindSum_neg_right a c).symm
      _ = dedekindSum b (-c) := dedekindSum_eq_of_mul_modEq_one_of_pos (by omega) hab'
      _ = dedekindSum b c := dedekindSum_neg_right b c
  · exact dedekindSum_eq_of_mul_modEq_one_of_pos hcpos hab
noncomputable def rademacherInvariant (M : SL(2, ℤ)) : ℚ :=
  let α := M 0 0
  let β := M 0 1
  let γ := M 1 0
  let δ := M 1 1
  let tr := α + δ
  if γ ≠ 0 then
    tr / γ - 3 * Int.sign (γ * tr) - 12 * Int.sign γ * dedekindSum α γ
  else
    β / δ
lemma rademacherInvariant_of_lowerLeft_ne_zero (M : SL(2, ℤ)) (hγ : M 1 0 ≠ 0) :
    rademacherInvariant M =
      ((M 0 0 + M 1 1 : ℤ) : ℚ) / ((M 1 0 : ℤ) : ℚ) -
        3 * (Int.sign (M 1 0 * (M 0 0 + M 1 1)) : ℚ) -
        12 * (Int.sign (M 1 0) : ℚ) * dedekindSum (M 0 0) (M 1 0) := by
  unfold rademacherInvariant
  rw [ite_eq_left hγ]
@[simp]
theorem rademacherInvariant_inv (M : SL(2, ℤ)) :
    rademacherInvariant M⁻¹ = -rademacherInvariant M := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    exact h
  rcases eq_or_ne (M 1 0) 0 with hc | hc
  · have hdiag : M 0 0 = M 1 1 := by
      rw [hc, mul_zero, sub_zero] at hdet
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;> omega
    unfold rademacherInvariant
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [hc, hdiag]
    ring
  · have hinv : M⁻¹ 1 0 ≠ 0 := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      change -M 1 0 ≠ 0
      exact neg_ne_zero.mpr hc
    have hmod : M 0 0 * M 1 1 ≡ 1 [ZMOD M 1 0] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-M 0 1, ?_⟩
      linear_combination -hdet
    have hded : dedekindSum (M 1 1) (-M 1 0) = dedekindSum (M 0 0) (M 1 0) := by
      rw [dedekindSum_neg_right]
      exact (dedekindSum_eq_of_mul_modEq_one hc hmod).symm
    rw [rademacherInvariant_of_lowerLeft_ne_zero M⁻¹ hinv,
      rademacherInvariant_of_lowerLeft_ne_zero M hc,
      Matrix.SpecialLinearGroup.SL2_inv_expl]
    change ((M 1 1 + M 0 0 : ℤ) : ℚ) / ((-M 1 0 : ℤ) : ℚ) -
      3 * (Int.sign (-M 1 0 * (M 1 1 + M 0 0)) : ℚ) -
      12 * (Int.sign (-M 1 0) : ℚ) * dedekindSum (M 1 1) (-M 1 0) = _
    rw [hded, show -M 1 0 * (M 1 1 + M 0 0) =
      -(M 1 0 * (M 0 0 + M 1 1)) by ring, Int.sign_neg]
    rw [Int.sign_neg]
    push_cast
    ring
end SIC
end
end
