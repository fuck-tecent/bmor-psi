import Mathlib

open scoped BigOperators FourierTransform
open Complex

namespace KloostermanQuaternary

noncomputable def poissonPhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * I * t)

private lemma poissonPhase_add (t u : ℝ) :
    poissonPhase (t + u) = poissonPhase t * poissonPhase u := by
  simp [poissonPhase, mul_add, Complex.exp_add]

private lemma poissonPhase_int (k : ℤ) : poissonPhase k = 1 := by
  unfold poissonPhase
  rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

private lemma norm_poissonPhase (t : ℝ) : ‖poissonPhase t‖ = 1 := by
  have h : (2 : ℂ) * Real.pi * I * t = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [poissonPhase, h, Complex.norm_exp]
  simp

private lemma gaussianDecay {A : ℂ} (hA : 0 < A.re) :
    (fun x : ℝ => Complex.exp (-Real.pi * A * (x : ℂ) ^ 2)) =O[Filter.cocompact ℝ]
      (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  rw [neg_mul]
  exact (isLittleO_exp_neg_mul_sq_cocompact
    (show 0 < ((Real.pi : ℂ) * A).re by
      rw [Complex.re_ofReal_mul]
      exact mul_pos Real.pi_pos hA) (-2)).isBigO

theorem gaussianIntSummable {A : ℂ} (hA : 0 < A.re) :
    Summable (fun n : ℤ => Complex.exp (-Real.pi * A * (n : ℂ) ^ 2)) := by
  have hdec := (gaussianDecay hA).comp_tendsto Int.tendsto_coe_cofinite
  have hs := summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num)) hdec
  change Summable (fun n : ℤ => Complex.exp (-Real.pi * A * (((n : ℝ) : ℂ)) ^ 2)) at hs
  simpa only [Complex.ofReal_intCast] using hs

private lemma summable_mul_poissonPhase {f : ℤ → ℂ} (hf : Summable f) (g : ℤ → ℝ) :
    Summable (fun n => f n * poissonPhase (g n)) :=
  hf.norm.of_norm_bounded (fun n => by simp [norm_poissonPhase])

theorem gaussianInvRe {A : ℂ} (hA : 0 < A.re) : 0 < A⁻¹.re := by
  have hne : A ≠ 0 := by
    intro h
    simp [h] at hA
  rw [Complex.inv_re]
  exact div_pos hA (Complex.normSq_pos.mpr hne)

theorem shiftedGaussianPoisson {A : ℂ} (hA : 0 < A.re) (t : ℝ) :
    (∑' n : ℤ, Complex.exp (-Real.pi * A * ((n : ℂ) + (t : ℂ)) ^ 2)) =
      (1 / A ^ (1 / 2 : ℂ)) *
        ∑' m : ℤ, Complex.exp (-Real.pi / A * (m : ℂ) ^ 2) * poissonPhase (t * m) := by
  let f : ℝ → ℂ := fun x => Complex.exp (-Real.pi * A * (x : ℂ) ^ 2)
  have hFdec : (𝓕 f) =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    rw [show 𝓕 f = _ from fourier_gaussian_pi hA]
    simpa only [div_eq_mul_inv] using
      (gaussianDecay (gaussianInvRe hA)).const_mul_left (1 / A ^ (1 / 2 : ℂ))
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (f := f) (by dsimp [f]; fun_prop) (show 1 < (2 : ℝ) by norm_num) (gaussianDecay hA) hFdec t
  rw [show 𝓕 f = _ from fourier_gaussian_pi hA] at hp
  simp only [f, Complex.ofReal_add, Complex.ofReal_intCast, fourier_coe_apply] at hp
  have hphase (m : ℤ) :
      Complex.exp (2 * Real.pi * I * (m : ℂ) * t / (1 : ℝ)) = poissonPhase (t * m) := by
    unfold poissonPhase
    congr 1
    push_cast
    simp only [div_one]
    ring
  simpa only [hphase, ← mul_assoc, ← tsum_mul_left, add_comm (t : ℂ)] using hp

private def intResidueEquiv (q : ℕ) [NeZero q] : ℤ ≃ ZMod q × ℤ where
  toFun n := ((n : ZMod q), n / (q : ℤ))
  invFun r := (r.1.val : ℤ) + (q : ℤ) * r.2
  left_inv n := by
    change ((n : ZMod q).val : ℤ) + (q : ℤ) * (n / (q : ℤ)) = n
    rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
  right_inv r := by
    have hr0 : (0 : ℤ) ≤ r.1.val := by positivity
    have hrq : (r.1.val : ℤ) < q := by exact_mod_cast r.1.val_lt
    ext
    · simp
    · exact (Int.ediv_emod_unique (by omega : (0 : ℤ) < q)).2
        ⟨by ring, hr0, hrq⟩ |>.1

private theorem intTsumResidues (q : ℕ) [NeZero q] {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ r : ZMod q, ∑' n : ℤ, f ((r.val : ℤ) + (q : ℤ) * n) := by
  have hs : Summable (fun p => f ((intResidueEquiv q).symm p)) :=
    hf.comp_injective (intResidueEquiv q).symm.injective
  rw [← (intResidueEquiv q).symm.tsum_eq f, hs.tsum_prod, tsum_fintype]
  rfl

noncomputable def poissonGaussSum (q : ℕ) [NeZero q] (a m : ℤ) : ℂ :=
  ∑ r : ZMod q, poissonPhase (((a : ℝ) * (r.val : ℝ) ^ 2 + m * r.val) / q)

theorem poissonPhase_div_int (q : ℕ) [NeZero q] (k : ℤ) :
    poissonPhase ((k : ℝ) / q) = ZMod.stdAddChar (k : ZMod q) := by
  rw [ZMod.stdAddChar_coe, poissonPhase]
  push_cast
  rw [mul_div_assoc]

theorem poissonGaussSum_eq_stdAddChar (q : ℕ) [NeZero q] (a m : ℤ) :
    poissonGaussSum q a m =
      ∑ r : ZMod q, ZMod.stdAddChar ((a : ZMod q) * r ^ 2 + (m : ZMod q) * r) := by
  unfold poissonGaussSum
  apply Finset.sum_congr rfl
  intro r _
  have h : (a : ℝ) * (r.val : ℝ) ^ 2 + m * r.val =
      ((a * (r.val : ℤ) ^ 2 + m * r.val : ℤ) : ℝ) := by push_cast; rfl
  rw [h, poissonPhase_div_int]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- Squaring the norm and summing over the difference of the two variables. -/
theorem zmodQuadraticGauss_normSq (q : ℕ) [NeZero q] (A B : ZMod q) :
    ((‖∑ x : ZMod q, ZMod.stdAddChar (A * x ^ 2 + B * x)‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod q => (2 * A) * x = 0),
        ZMod.stdAddChar (A * x ^ 2 + B * x) := by
  classical
  let ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  let f : ZMod q → ZMod q := fun x => A * x ^ 2 + B * x
  let S := ∑ x, ψ (f x)
  change ((‖S‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) * ∑ x ∈ Finset.univ.filter _, ψ (f x)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  calc
    _ = ∑ x : ZMod q, ∑ y : ZMod q, ψ (f x - f y) := by
      simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      exact Finset.sum_comm
    _ = ∑ y : ZMod q, ∑ x : ZMod q, ψ (f (x + y) - f y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x => ψ (f x - f y))).symm
    _ = ∑ x : ZMod q, ψ (f x) * ∑ y : ZMod q, ψ (((2 * A) * x) * y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      dsimp only [f]
      ring
    _ = _ := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : (2 * A) * x = 0
      · simp only [hx, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ite_true]
        exact mul_comm _ _
      · have hzero : ∑ y : ZMod q, ψ (((2 * A) * x) * y) = 0 :=
          AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hx)
        simp [hzero, hx]

private theorem zmodQuadraticGauss_norm_le_card (q : ℕ) [NeZero q] (A B : ZMod q) :
    ‖∑ x : ZMod q, ZMod.stdAddChar (A * x ^ 2 + B * x)‖ ≤
      Real.sqrt ((q : ℝ) *
        ((Finset.univ.filter (fun x : ZMod q => (2 * A) * x = 0)).card : ℝ)) := by
  classical
  let S := ∑ x : ZMod q, ZMod.stdAddChar (A * x ^ 2 + B * x)
  let T := Finset.univ.filter (fun x : ZMod q => (2 * A) * x = 0)
  change ‖S‖ ≤ Real.sqrt ((q : ℝ) * T.card)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  have h : ‖((‖S‖ ^ 2 : ℝ) : ℂ)‖ ≤ (q : ℝ) * T.card := by
    rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) * ∑ x ∈ T, ZMod.stdAddChar (A * x ^ 2 + B * x) from zmodQuadraticGauss_normSq q A B]
    rw [norm_mul, Complex.norm_natCast]
    gcongr
    calc
      _ ≤ ∑ x ∈ T, ‖ZMod.stdAddChar (A * x ^ 2 + B * x)‖ := norm_sum_le _ _
      _ = (T.card : ℝ) := by simp [AddChar.norm_apply]
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖S‖)] using h

private theorem zmodNatMulZero_card (q : ℕ) [NeZero q] (d : ℕ) :
    (Finset.univ.filter (fun x : ZMod q => (d : ZMod q) * x = 0)).card = q.gcd d := by
  let e : {x // x ∈ Finset.univ.filter (fun x : ZMod q => (d : ZMod q) * x = 0)} ≃
      (nsmulAddMonoidHom (α := ZMod q) d).ker :=
    Equiv.subtypeEquivRight fun x => by simp [nsmul_eq_mul]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    IsAddCyclic.card_nsmulAddMonoidHom_ker]
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem zmodQuadraticGauss_norm_le_gcd (q : ℕ) [NeZero q] (A B : ZMod q) :
    ‖∑ x : ZMod q, ZMod.stdAddChar (A * x ^ 2 + B * x)‖ ≤
      Real.sqrt ((q : ℝ) * (q.gcd (2 * A).val : ℝ)) := by
  have hcard : (Finset.univ.filter (fun x : ZMod q => (2 * A) * x = 0)).card =
      q.gcd (2 * A).val := by
    simpa only [ZMod.natCast_zmod_val] using zmodNatMulZero_card q (2 * A).val
  simpa only [hcard] using zmodQuadraticGauss_norm_le_card q A B

theorem zmodQuadraticGauss_norm_le_of_isUnit (q a : ℕ) [NeZero q] (h B : ZMod q) (hh : IsUnit h) :
    ‖∑ x : ZMod q, ZMod.stdAddChar ((h * (a : ZMod q)) * x ^ 2 + B * x)‖ ≤
      Real.sqrt ((q : ℝ) * (q.gcd (2 * a) : ℝ)) := by
  have hk (x : ZMod q) : (2 * (h * (a : ZMod q))) * x = 0 ↔ ((2 * a : ℕ) : ZMod q) * x = 0 := by
    rw [show 2 * (h * (a : ZMod q)) * x = h * (((2 * a : ℕ) : ZMod q) * x) by push_cast; ring]
    exact IsUnit.mul_right_eq_zero hh
  simpa only [hk, zmodNatMulZero_card] using
    zmodQuadraticGauss_norm_le_card q (h * (a : ZMod q)) B

theorem zmodQuadraticGauss_norm_le_two_mul (q a : ℕ) [NeZero q] (ha : 0 < a)
    (h B : ZMod q) (hh : IsUnit h) :
    ‖∑ x : ZMod q, ZMod.stdAddChar ((h * (a : ZMod q)) * x ^ 2 + B * x)‖ ≤
      Real.sqrt ((q : ℝ) * (2 * (a : ℝ))) := by
  apply (zmodQuadraticGauss_norm_le_of_isUnit q a h B hh).trans
  apply Real.sqrt_le_sqrt
  gcongr
  exact_mod_cast Nat.le_of_dvd (by omega : 0 < 2 * a) (Nat.gcd_dvd_right q (2 * a))

theorem zmodQuadraticGauss_norm_eq_of_isUnit (q : ℕ) [NeZero q] (A B : ZMod q)
    (hA : IsUnit (2 * A)) :
    ‖∑ x : ZMod q, ZMod.stdAddChar (A * x ^ 2 + B * x)‖ = Real.sqrt (q : ℝ) := by
  have hk (x : ZMod q) : (2 * A) * x = 0 ↔ x = 0 := IsUnit.mul_right_eq_zero hA
  have h := zmodQuadraticGauss_normSq q A B
  have hT : Finset.univ.filter (fun x : ZMod q => (2 * A) * x = 0) = {0} := by
    ext x
    simp [hk]
  rw [hT] at h
  simp at h
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg q)]
  exact_mod_cast h

theorem zmodQuadraticGauss_norm_eq_of_coprime (q a : ℕ) [NeZero q]
    (h B : ZMod q) (hh : IsUnit h) (ha : (2 * a).Coprime q) :
    ‖∑ x : ZMod q, ZMod.stdAddChar ((h * (a : ZMod q)) * x ^ 2 + B * x)‖ =
      Real.sqrt (q : ℝ) := by
  apply zmodQuadraticGauss_norm_eq_of_isUnit
  have hunit : IsUnit ((2 * a : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).2 ha
  convert hh.mul hunit using 1
  push_cast
  ring

set_option maxHeartbeats 2000000 in
theorem quadraticGaussianPoisson (q : ℕ) [NeZero q] (a : ℤ) {A : ℂ} (hA : 0 < A.re) :
    (∑' n : ℤ, Complex.exp (-Real.pi * A * ((n : ℂ) / q) ^ 2) *
      poissonPhase ((a : ℝ) * (n : ℝ) ^ 2 / q)) =
      (1 / A ^ (1 / 2 : ℂ)) *
        ∑' m : ℤ, Complex.exp (-Real.pi / A * (m : ℂ) ^ 2) * poissonGaussSum q a m := by
  let f : ℤ → ℂ := fun n => Complex.exp (-Real.pi * A * ((n : ℂ) / q) ^ 2) *
    poissonPhase ((a : ℝ) * (n : ℝ) ^ 2 / q)
  let g : ℤ → ℂ := fun m => Complex.exp (-Real.pi / A * (m : ℂ) ^ 2)
  let w : ZMod q → ℝ := fun r => (a : ℝ) * (r.val : ℝ) ^ 2 / q
  let t : ZMod q → ℝ := fun r => (r.val : ℝ) / q
  let B : ℂ := ((((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * A
  have hqRpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hB : 0 < B.re := by
    dsimp only [B]
    rw [Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos hqRpos)) hA
  have hgauss (n : ℤ) :
      -Real.pi * A * ((n : ℂ) / q) ^ 2 = -Real.pi * B * (n : ℂ) ^ 2 := by
    dsimp [B]
    push_cast
    rw [div_pow, div_eq_mul_inv]
    ring
  have hf : Summable f := by
    apply summable_mul_poissonPhase (g := fun n => (a : ℝ) * (n : ℝ) ^ 2 / q)
    simp_rw [hgauss]
    exact gaussianIntSummable hB
  have hg : Summable g := by
    simpa only [g, div_eq_mul_inv] using gaussianIntSummable (gaussianInvRe hA)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hres (r : ZMod q) (n : ℤ) :
      f ((r.val : ℤ) + (q : ℤ) * n) =
        Complex.exp (-Real.pi * A * ((n : ℂ) + (t r : ℂ)) ^ 2) * poissonPhase (w r) := by
    have hgaussian : ((((r.val : ℤ) + (q : ℤ) * n : ℤ) : ℂ) / q) =
        (n : ℂ) + (t r : ℂ) := by
      dsimp [t]
      push_cast
      field_simp
      ring
    have harg : (a : ℝ) * (((r.val : ℤ) + (q : ℤ) * n : ℤ) : ℝ) ^ 2 / q =
        w r + ((a * (2 * (r.val : ℤ) * n + (q : ℤ) * n ^ 2) : ℤ) : ℝ) := by
      dsimp [w]
      push_cast
      field_simp
      ring
    dsimp only [f]
    rw [hgaussian, harg, poissonPhase_add, poissonPhase_int, mul_one]
  change (∑' n, f n) = _
  rw [intTsumResidues q hf]
  simp_rw [hres, tsum_mul_right, shiftedGaussianPoisson hA, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← tsum_mul_right, mul_assoc, ← poissonPhase_add]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) (fun r _ =>
    summable_mul_poissonPhase hg (fun m => t r * m + w r))]
  apply tsum_congr
  intro m
  rw [← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply congrArg poissonPhase
  dsimp [t, w]
  field_simp
  ring

/-- The Gaussian parameter before splitting the integer sum into residue classes. -/
theorem quadraticGaussianPoisson_scaled (q : ℕ) [NeZero q] (a : ℤ) {A : ℂ}
    (hA : 0 < A.re) :
    (∑' n : ℤ, Complex.exp (-Real.pi * A * (n : ℂ) ^ 2) *
      poissonPhase ((a : ℝ) * (n : ℝ) ^ 2 / q)) =
      (1 / (q * A ^ (1 / 2 : ℂ))) *
        ∑' m : ℤ, Complex.exp (-Real.pi / ((q : ℂ) ^ 2 * A) * (m : ℂ) ^ 2) *
          poissonGaussSum q a m := by
  let B := (q : ℂ) ^ 2 * A
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqpow : (q : ℂ) ^ 2 = (((q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hB : 0 < B.re := by
    dsimp only [B]
    rw [hqpow, Complex.re_ofReal_mul]
    exact mul_pos (sq_pos_of_pos hqpos) hA
  have hqarg : ((q : ℂ) ^ 2).arg = 0 := by
    rw [hqpow]
    exact Complex.arg_ofReal_of_nonneg (sq_nonneg _)
  have hBpow : B ^ (1 / 2 : ℂ) = q * A ^ (1 / 2 : ℂ) := by
    dsimp only [B]
    rw [Complex.mul_cpow (by simpa only [hqarg, zero_add] using
      (show A.arg ∈ Set.Ioc (-Real.pi) Real.pi from ⟨neg_pi_lt_arg A, arg_le_pi A⟩))]
    have hhalf : ((q : ℂ) ^ 2) ^ (1 / 2 : ℂ) = q := by
      simpa only [one_div] using
        Complex.sq_cpow_two_inv (x := (q : ℂ)) (by simpa only [Complex.natCast_re] using hqpos)
    rw [hhalf]
  have hgauss (n : ℤ) :
      -Real.pi * B * ((n : ℂ) / q) ^ 2 = -Real.pi * A * (n : ℂ) ^ 2 := by
    dsimp only [B]
    field_simp [hqC]
  simpa only [hgauss, hBpow, B] using quadraticGaussianPoisson q a hB

/-- The theta expansion at a reduced or unreduced rational center and a real displacement. -/
theorem jacobiTheta₂_gaussianPoisson (q c : ℕ) [NeZero q] (hc : 0 < c) (h : ℤ) (s u : ℝ)
    (hs : 0 < s) :
    let A : ℂ := (c : ℂ) * ((s : ℂ) - 2 * I * u)
    jacobiTheta₂ 0 ((c : ℂ) * (2 * ((h : ℂ) / q + u) + (s : ℂ) * I)) =
      (1 / (q * A ^ (1 / 2 : ℂ))) *
        ∑' m : ℤ, Complex.exp (-Real.pi / ((q : ℂ) ^ 2 * A) * (m : ℂ) ^ 2) *
          poissonGaussSum q ((c : ℤ) * h) m := by
  let A : ℂ := (c : ℂ) * ((s : ℂ) - 2 * I * u)
  have hA : 0 < A.re := by
    dsimp only [A]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    have hre : ((s : ℂ) - 2 * I * u).re = s := by simp [Complex.mul_re]
    rw [hre]
    exact mul_pos (by exact_mod_cast hc) hs
  have hterm (n : ℤ) :
      jacobiTheta₂_term n 0 ((c : ℂ) * (2 * ((h : ℂ) / q + u) + (s : ℂ) * I)) =
        Complex.exp (-Real.pi * A * (n : ℂ) ^ 2) *
          poissonPhase ((((c : ℤ) * h : ℤ) : ℝ) * (n : ℝ) ^ 2 / q) := by
    unfold jacobiTheta₂_term poissonPhase
    rw [← Complex.exp_add]
    congr 1
    dsimp only [A]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  unfold jacobiTheta₂
  simp_rw [hterm]
  exact quadraticGaussianPoisson_scaled q ((c : ℤ) * h) hA

private theorem realGaussianIntSummable {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun n : ℤ => Real.exp (-μ * (n : ℝ) ^ 2)) := by
  let b : ℂ := ((μ / Real.pi : ℝ) : ℂ)
  have hb : 0 < b.re := div_pos hμ Real.pi_pos
  have hterm (n : ℤ) :
      Complex.exp (-Real.pi * b * (n : ℂ) ^ 2) =
        (Real.exp (-μ * (n : ℝ) ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    dsimp only [b]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have h := (gaussianIntSummable hb).norm
  simpa only [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h

theorem realGaussianLatticeSummable (n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun v : Fin n → ℤ => Real.exp (-μ * ∑ i, (v i : ℝ) ^ 2)) := by
  let g : ℤ → ℝ := fun k => Real.exp (-μ * (k : ℝ) ^ 2)
  have hg : Summable g := realGaussianIntSummable hμ
  have hprod (k : ℕ) : Summable (fun v : Fin k → ℤ => ∏ i, g (v i)) := by
    induction k with
    | zero => exact Summable.of_finite
    | succ k ih =>
      apply (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).summable_iff.mp
      simpa only [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk,
        Fin.cons_zero, Fin.cons_succ] using
        hg.mul_of_nonneg ih (fun v => le_of_lt (Real.exp_pos _))
          (fun v => Finset.prod_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
  simpa only [g, Finset.mul_sum, Real.exp_sum] using hprod n

/-- On the complement of the zero vector the Gaussian sum decays at least inversely
in its real parameter, uniformly above a positive starting parameter. -/
theorem realGaussianLattice_nonzero_bound (n : ℕ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      (∑' v : Fin n → ℤ, if v = 0 then 0 else Real.exp (-lam * ∑ i, (v i : ℝ) ^ 2)) ≤
        C / lam := by
  let H : (Fin n → ℤ) → ℝ := fun v => ∑ i, (v i : ℝ) ^ 2
  let F : (Fin n → ℤ) → ℝ := fun v => Real.exp (-(lam₀ / 2) * H v)
  have hF : Summable F := realGaussianLatticeSummable n (by positivity)
  have hFnonneg (v : Fin n → ℤ) : 0 ≤ F v := (Real.exp_pos _).le
  have hFsum : 0 ≤ (∑' v, F v) := tsum_nonneg hFnonneg
  refine ⟨1 + ∑' v, F v, by linarith, ?_⟩
  intro lam hlam
  have hlampos : 0 < lam := hlam₀.trans_le hlam
  let G : (Fin n → ℤ) → ℝ := fun v => if v = 0 then 0 else Real.exp (-lam * H v)
  have hGnonneg (v : Fin n → ℤ) : 0 ≤ G v := by
    dsimp only [G]
    split_ifs <;> positivity
  have hdom (v : Fin n → ℤ) : G v ≤ (1 / lam) * F v := by
    by_cases hv : v = 0
    · simp only [G, hv, ite_true]
      positivity
    have hH : 1 ≤ H v := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! hv'
        exact hv (funext hv')
      have hiabsInt : 0 < |v i| := abs_pos.mpr hi
      have hiabs : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast (show (1 : ℤ) ≤ |v i| by omega)
      have hi2 : 1 ≤ (v i : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
      exact hi2.trans (Finset.single_le_sum (fun j _ => sq_nonneg (v j : ℝ)) (Finset.mem_univ i))
    have hs : lam ≤ Real.exp ((lam / 2) * H v) := by
      have := Real.two_mul_le_exp (x := (lam / 2) * H v)
      nlinarith
    have he : Real.exp (-(lam / 2) * H v) ≤ 1 / lam := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) hlampos).2 hs
    have hf : Real.exp (-(lam / 2) * H v) ≤ F v := by
      apply Real.exp_le_exp.mpr
      have hHnonneg : 0 ≤ H v := zero_le_one.trans hH
      gcongr
    calc
      G v = Real.exp (-(lam / 2) * H v) * Real.exp (-(lam / 2) * H v) := by
        simp only [G, hv, ↓reduceIte, ← Real.exp_add]
        congr 1
        ring
      _ ≤ (1 / lam) * F v := mul_le_mul he hf (Real.exp_nonneg _) (by positivity)
  have hmajor := hF.mul_left (1 / lam)
  have hG := hmajor.of_nonneg_of_le hGnonneg hdom
  change (∑' v, G v) ≤ _
  calc
    _ ≤ ∑' v, (1 / lam) * F v := hG.tsum_le_tsum hdom hmajor
    _ = (∑' v, F v) / lam := by
      simp only [tsum_mul_left, div_eq_mul_inv, one_mul]
      exact mul_comm _ _
    _ ≤ (1 + ∑' v, F v) / lam := by
      apply div_le_div_of_nonneg_right _ hlampos.le
      linarith

theorem gaussianArc_normSq (s u : ℝ) :
    Complex.normSq ((s : ℂ) - 2 * I * u) = s ^ 2 + 4 * u ^ 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem gaussianArc_inv_sq_norm (s u : ℝ) :
    ‖(((s : ℂ) - 2 * I * u) ^ 2)⁻¹‖ = 1 / (s ^ 2 + 4 * u ^ 2) := by
  rw [norm_inv, norm_pow, ← Complex.normSq_eq_norm_sq, gaussianArc_normSq, one_div]

private theorem gaussianDual_norm (q a : ℕ) (hq : 0 < q) (ha : 0 < a)
    (s u : ℝ) (hs : 0 < s) (k : ℤ) :
    ‖Complex.exp (-Real.pi / ((q : ℂ) ^ 2 * ((a : ℂ) * ((s : ℂ) - 2 * I * u))) *
      (k : ℂ) ^ 2)‖ =
      Real.exp (-(Real.pi * s / ((q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2) * (a : ℝ))) *
        (k : ℝ) ^ 2) := by
  let V : ℂ := (s : ℂ) - 2 * I * u
  let D := s ^ 2 + 4 * u ^ 2
  let r := (q : ℝ) ^ 2 * (a : ℝ)
  let B := (q : ℂ) ^ 2 * ((a : ℂ) * V)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hr : 0 < r := mul_pos (sq_pos_of_pos hqR) haR
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (by positivity)
  have hB : B = (r : ℂ) * V := by
    dsimp only [B, r]
    push_cast
    rw [mul_assoc]
  have hVre : V.re = s := by simp [V, Complex.mul_re]
  have hVnorm : Complex.normSq V = D := gaussianArc_normSq s u
  have hBre : B.re = r * s := by rw [hB, Complex.re_ofReal_mul, hVre]
  have hBnorm : Complex.normSq B = r ^ 2 * D := by
    rw [hB, map_mul, hVnorm]
    simp [Complex.normSq_ofReal, pow_two]
  have hBi : B⁻¹.re = s / (D * r) := by
    rw [Complex.inv_re, hBre, hBnorm]
    field_simp [hr.ne', hD.ne']
  have hk : (k : ℂ) ^ 2 = (((k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  change ‖Complex.exp (-Real.pi / B * (k : ℂ) ^ 2)‖ = _
  rw [Complex.norm_exp, hk, mul_comm, Complex.re_ofReal_mul, div_eq_mul_inv,
    ← Complex.ofReal_neg, Complex.re_ofReal_mul, hBi]
  congr 1
  dsimp only [D, r]
  ring

set_option maxHeartbeats 2000000 in
/-- The contribution of the nonzero dual vectors, with the Gaussian parameter
chosen from the coefficients and the denominator of the arc. -/
theorem gaussianDualProduct_nonzero_bound {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 0 < a i)
    {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q → ∀ (s u : ℝ), 0 < s →
      (q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2) ≤ K * s →
      (∑' v : Fin n → ℤ, if v = 0 then 0 else
        ‖∏ i, Complex.exp (-Real.pi /
          ((q : ℂ) ^ 2 * ((a i : ℂ) * ((s : ℂ) - 2 * I * u))) * (v i : ℂ) ^ 2)‖) ≤
        C * ((q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2)) / s := by
  let M := 1 + ∑ i, (a i : ℝ)
  have hM : 0 < M := by
    dsimp only [M]
    positivity
  have hMa (i : Fin n) : (a i : ℝ) ≤ M := by
    have hi := Finset.single_le_sum (fun j _ => Nat.cast_nonneg (α := ℝ) (a j))
      (Finset.mem_univ i)
    dsimp only [M]
    linarith
  obtain ⟨C, hC, hLat⟩ := realGaussianLattice_nonzero_bound n
    (lam₀ := Real.pi / (K * M)) (by positivity)
  refine ⟨C * M / Real.pi, by positivity, ?_⟩
  intro q hq s u hs hsize
  let D := (q : ℝ) ^ 2 * (s ^ 2 + 4 * u ^ 2)
  have hD : 0 < D := by
    dsimp only [D]
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    exact mul_pos (sq_pos_of_pos hqR) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (by positivity))
  let lam := Real.pi * s / (D * M)
  have hlam : 0 < lam := by
    dsimp only [lam]
    positivity
  have hlamBound : Real.pi / (K * M) ≤ lam := by
    apply (le_div_iff₀ (mul_pos hD hM)).2
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hK hM)]
    calc
      Real.pi * (D * M) ≤ Real.pi * ((K * s) * M) := by
        gcongr
      _ = _ := by ring
  let F : (Fin n → ℤ) → ℝ := fun v =>
    if v = 0 then 0 else Real.exp (-lam * ∑ i, (v i : ℝ) ^ 2)
  let G : (Fin n → ℤ) → ℝ := fun v =>
    if v = 0 then 0 else ‖∏ i, Complex.exp (-Real.pi /
      ((q : ℂ) ^ 2 * ((a i : ℂ) * ((s : ℂ) - 2 * I * u))) * (v i : ℂ) ^ 2)‖
  have hF : Summable F := (realGaussianLatticeSummable n hlam).of_nonneg_of_le
    (fun v => by dsimp only [F]; split_ifs <;> positivity)
    (fun v => by
      dsimp only [F]
      split_ifs
      · exact Real.exp_nonneg _
      · rfl)
  have hGnonneg (v : Fin n → ℤ) : 0 ≤ G v := by
    dsimp only [G]
    split_ifs <;> positivity
  have hdom (v : Fin n → ℤ) : G v ≤ F v := by
    by_cases hv : v = 0
    · simp [F, G, hv]
    simp only [F, G, hv, ↓reduceIte, norm_prod, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    rw [gaussianDual_norm q (a i) hq (ha i) s u hs]
    apply Real.exp_le_exp.mpr
    have hai : (0 : ℝ) < a i := by exact_mod_cast ha i
    have hc : lam ≤ Real.pi * s / (D * (a i : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hD hai)
        (mul_le_mul_of_nonneg_left (hMa i) hD.le)
    change -(Real.pi * s / (D * (a i : ℝ))) * (v i : ℝ) ^ 2 ≤ -lam * (v i : ℝ) ^ 2
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg _)
  change (∑' v, G v) ≤ C * M / Real.pi * D / s
  calc
    _ ≤ ∑' v, F v := (hF.of_nonneg_of_le hGnonneg hdom).tsum_le_tsum hdom hF
    _ ≤ C / lam := hLat lam hlamBound
    _ = _ := by
      dsimp only [lam]
      field_simp [hs.ne', hD.ne', hM.ne', Real.pi_ne_zero]

open MeasureTheory Set

theorem gaussianArc_integrable_inv_sq_norm {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : ℝ => ‖(((s : ℂ) - 2 * I * u) ^ 2)⁻¹‖) := by
  have hscale : 2 / s ≠ 0 := by positivity
  have h := (integrable_inv_one_add_sq.comp_mul_left' hscale).const_mul ((s ^ 2)⁻¹)
  apply h.congr
  filter_upwards with u
  rw [gaussianArc_inv_sq_norm, one_div]
  change (s ^ 2)⁻¹ * (1 + ((2 / s) * u) ^ 2)⁻¹ = (s ^ 2 + 4 * u ^ 2)⁻¹
  have h₁ : 0 < 1 + ((2 / s) * u) ^ 2 := by positivity
  have h₂ : 0 < s ^ 2 + 4 * u ^ 2 := by positivity
  field_simp [hs.ne', h₁.ne', h₂.ne'] <;> ring

theorem gaussianArc_right_tail {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    (∫ u in Ici L, ‖(((s : ℂ) - 2 * I * u) ^ 2)⁻¹‖) ≤ 1 / (4 * L) := by
  rw [integral_Ici_eq_integral_Ioi]
  let g : ℝ → ℝ := fun u => (1 / 4 : ℝ) * u ^ (-2 : ℝ)
  have hg : IntegrableOn g (Ioi L) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hL).const_mul _
  calc
    _ ≤ ∫ u in Ioi L, g u := by
      apply setIntegral_mono_on (gaussianArc_integrable_inv_sq_norm hs).integrableOn hg measurableSet_Ioi
      intro u hu
      have hu0 : 0 < u := hL.trans hu
      rw [gaussianArc_inv_sq_norm, one_div]
      calc
        _ ≤ (4 * u ^ 2)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg s))
        _ = g u := by
          dsimp only [g]
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
          field_simp [hu0.ne']
    _ = _ := by
      dsimp only [g]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hL]
      norm_num [Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

theorem gaussianArc_left_tail {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    (∫ u in Iic (-L), ‖(((s : ℂ) - 2 * I * u) ^ 2)⁻¹‖) ≤ 1 / (4 * L) := by
  rw [← integral_comp_neg_Ioi L, ← integral_Ici_eq_integral_Ioi]
  simpa only [gaussianArc_inv_sq_norm, neg_sq] using gaussianArc_right_tail hs hL

theorem gaussianArc_two_sided_tail {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    (∫ u in {u : ℝ | L ≤ |u|}, ‖(((s : ℂ) - 2 * I * u) ^ 2)⁻¹‖) ≤ 1 / (2 * L) := by
  have he : {u : ℝ | L ≤ |u|} = Iic (-L) ∪ Ici L := by
    ext u
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, abs_eq_max_neg, le_max_iff, le_neg]
    exact or_comm
  have hd : Disjoint (Iic (-L)) (Ici L) := by
    apply disjoint_left.2
    intro u hu huv
    have h₁ : u ≤ -L := hu
    have h₂ : L ≤ u := huv
    linarith
  have hf := gaussianArc_integrable_inv_sq_norm hs
  rw [he, setIntegral_union hd measurableSet_Ici hf.integrableOn hf.integrableOn]
  calc
    _ ≤ 1 / (4 * L) + 1 / (4 * L) := by
      linarith only [gaussianArc_left_tail hs hL, gaussianArc_right_tail hs hL]
    _ = _ := by field_simp [hL.ne']; ring

theorem gaussianArc_farey_scale {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (hqQ : q ≤ N.sqrt)
    {u : ℝ} (hu : |u| ≤ 1 / ((q : ℝ) * ((N.sqrt : ℝ) + 1))) :
    (q : ℝ) ^ 2 * ((2 / (N : ℝ)) ^ 2 + 4 * u ^ 2) ≤ 4 * (2 / (N : ℝ)) := by
  let T := (N.sqrt : ℝ) + 1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hT : 0 < T := by dsimp only [T]; positivity
  have hq2 : (q : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp hqQ
  have hT2 : (N : ℝ) ≤ T ^ 2 := by
    dsimp only [T]
    exact_mod_cast (Nat.lt_succ_sqrt' N).le
  have hs1 : (q : ℝ) ^ 2 * (2 / (N : ℝ)) ^ 2 ≤ 4 / (N : ℝ) := by
    calc
      _ ≤ (N : ℝ) * (2 / (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
      _ = _ := by field_simp [hN0.ne']; ring
  have hu2 : u ^ 2 ≤ (1 / ((q : ℝ) * T)) ^ 2 := by
    rw [← sq_abs u]
    gcongr
  have hs2 : (q : ℝ) ^ 2 * (4 * u ^ 2) ≤ 4 / (N : ℝ) := by
    calc
      _ ≤ (q : ℝ) ^ 2 * (4 * (1 / ((q : ℝ) * T)) ^ 2) := by gcongr
      _ = 4 / T ^ 2 := by field_simp [hq0.ne', hT.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hN0 hT2
  rw [mul_add]
  calc
    _ ≤ 4 / (N : ℝ) + 4 / (N : ℝ) := by linarith only [hs1, hs2]
    _ = _ := by ring

end KloostermanQuaternary
