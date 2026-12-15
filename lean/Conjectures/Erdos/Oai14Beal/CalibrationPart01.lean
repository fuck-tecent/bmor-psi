import Conjectures.Erdos.Oai14Beal.JetsPart01
import Conjectures.Erdos.Oai14Beal.PrimeEstimatePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.TranscendencePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Calibration/LatticeApproximation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ArchApprox
open NumberField Module Filter
open scoped ComplexConjugate Topology

variable {K : Type*} [Field K] [NumberField K]

lemma exists_coeff (v : (K →+* ℂ) → ℂ) :
    ∃ a : Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ, ∀ σ : K →+* ℂ,
      ∑ i, a i * σ (RingOfIntegers.basis K i) = (v σ + conj (v (star σ))) / 2 := by
  let z := (canonicalEmbedding.latticeBasis K).repr v
  have hv (σ : K →+* ℂ) :
      ∑ i, z i * σ (RingOfIntegers.basis K i) = v σ := by
    have h := congrFun ((canonicalEmbedding.latticeBasis K).sum_repr v) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      canonicalEmbedding.latticeBasis_apply, integralBasis_apply] at h
    exact h
  refine ⟨fun i => (z i).re, fun σ => ?_⟩
  rw [← hv σ, ← hv (star σ), map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_eq_add_conj, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    map_mul, add_div]
  simp

lemma rounding :
    ∃ C : ℝ, ∀ v : (K →+* ℂ) → ℂ, (∀ σ, v (star σ) = conj (v σ)) →
      ∃ x : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ x - v σ‖ ≤ C := by
  refine ⟨∑ σ : K →+* ℂ, ∑ i, ‖σ (RingOfIntegers.basis K i)‖, fun v hv => ?_⟩
  obtain ⟨a, ha⟩ := exists_coeff v
  simp only [hv, starRingEnd_self_apply, add_self_div_two] at ha
  refine ⟨∑ i, ⌊a i⌋ • RingOfIntegers.basis K i, fun σ => ?_⟩
  apply le_trans _ (Finset.single_le_sum
    (f := fun σ : K →+* ℂ => ∑ i, ‖σ (RingOfIntegers.basis K i)‖)
    (fun _ _ => by positivity) (Finset.mem_univ σ))
  let f := σ.comp (algebraMap (𝓞 K) K)
  change ‖f _ - v σ‖ ≤ _
  rw [map_sum, ← ha, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖f _ - _ * f (RingOfIntegers.basis K i)‖ ≤ _
  rw [map_zsmul, zsmul_eq_mul, ← sub_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (a i)],
    by linarith [Int.floor_le (a i)]⟩

lemma approximate (v : (K →+* ℂ) → ℂ) (hv : ∀ σ, v (star σ) = conj (v σ)) :
    ∃ x : ℕ → 𝓞 K, ∀ σ : K →+* ℂ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ (x n)) atTop (𝓝 (v σ)) := by
  obtain ⟨C, h⟩ := rounding (K := K)
  choose x hx using fun n : ℕ => h (fun σ => n * v σ) (by simp [hv])
  refine ⟨x, fun σ => tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_const_nhds.div_atTop (a := C) tendsto_natCast_atTop_atTop))⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀' (by positivity), ← Complex.norm_natCast, ← norm_mul, mul_sub,
    mul_inv_cancel_left₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  exact hx n σ

end OAI.NumberTheory.Beal.ArchApprox

end
end
end

/- OAI/NumberTheory/Beal/Spectral.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix Classical BigOperators

structure Flag where
  mat : Matrix (Fin 2) (Fin 2) ℤ
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {K : Type} [Field K] [NumberField K]

namespace Flag
variable (F : Flag)

abbrev α := F.mat 0
abbrev β := F.mat 1

def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  F.α 0 * z 1 - F.α 1 * z 0

def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * F.β 1 - z 1 * F.β 0

def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z

def FitsLocal {p : ℕ} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)

def Fits (v : FinPlace K) (z : Fin 2 → K) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding (F.slope z))
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)

def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)

def fee (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ a‖ / 2

def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0

end Flag

def Stable (band : Band) (flag : FinPlace K → Flag) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)

def delta (v : FinPlace K) (z : Fin 2 → K) : ℝ :=
  -log (max (v.abv (z 0)) (v.abv (z 1)))

def theta (band : Band) : ℝ :=
  let q := band.hi / band.lo
  (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 -
    log (2 * π * exp 1) / 2

structure Input (K : Type) [Field K] [NumberField K] where
  band : Band
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v (fun i ↦ x i)
  stable : Stable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)
  slot : Gal(K/ℚ) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0

namespace Input

variable (s : Input K)

abbrev Rows := Fin s.m ⊕ Fin 2

def Xi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x ↦ σ x
  1 + Tᴴ * T

def j : ℝ :=
  𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2

def S (v : FinPlace K) : ℝ :=
  𝔼 σ : K →+* ℂ, (s.flag v).fee (s.Xi σ)

def δ (v : FinPlace K) : ℝ :=
  delta v (fun i ↦ s.x i)

def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)

end Input

def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound

end OAI.NumberTheory.Beal.Spectral

end
end
end

/- OAI/NumberTheory/Beal/NeutralSubstitution/Denominators.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

def denominators (I D : Band) : Finset Nat.Primes :=
  PrimeEstimate.primes (log (D.lo / I.lo)) \ PrimeEstimate.primes (log (D.hi / I.hi))

def denLog (I D : Band) : ℝ :=
  ∑ p ∈ denominators I D, log p.val

variable {I D : Band} {p : Nat.Primes}

lemma prime_one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt

lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (prime_one_lt p)

lemma prime_log_pos (p : Nat.Primes) : 0 < log p.val := log_pos (prime_one_lt p)

lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff (prime_pos _) (div_pos D.pos I.pos),
    log_le_log_iff (prime_pos _) (div_pos D.hi_pos I.hi_pos),
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]

lemma denominators_band (hp : p ∈ denominators I D) : D ≤ I.scale _ (prime_pos p) :=
  Band.le_iff.mpr ⟨(mem_denominators.mp hp).1, (mem_denominators.mp hp).2.le⟩

lemma denominators_anti (I : Band) : Antitone (denominators I) := by
  intro D D' h p hp
  exact mem_denominators.mpr
    ⟨(mem_denominators.mp hp).1.trans (Band.le_iff.mp h).1,
      (Band.le_iff.mp h).2.trans_lt (mem_denominators.mp hp).2⟩

lemma denominators_large (I : Band) (A : ℝ) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ p ∈ denominators I D, A ≤ (p.val : ℝ) :=
  ⟨A * I.hi, fun D h _p hp => le_of_mul_le_mul_right
    (h.trans (D.lt.trans (mem_denominators.mp hp).2).le) I.hi_pos⟩

variable (h : PrimeEstimate.Result)
include h

private lemma theta_limit :
    Tendsto (fun x => (∑ p ∈ PrimeEstimate.primes (log x), log p.val) / x) atTop (𝓝 1) := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (fun x => exp (-(c * √(log x)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rw [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm, ← div_eq_mul_inv]
  exact h'

omit h in

def logBand {g : ℝ} (hg : 0 < g) (t : ℝ) : Band :=
  ⟨exp t, exp g * exp t, exp_pos _, lt_mul_of_one_lt_left (exp_pos _) (one_lt_exp_iff.mpr hg)⟩

omit h in
@[simp] lemma logBand_lo {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).lo = exp t := rfl

omit h in
@[simp] lemma logBand_hi {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).hi = exp g * exp t := rfl

private lemma scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ PrimeEstimate.primes (log (a * exp t)), log p.val) / exp t)
      atTop (𝓝 a) := by
  have hh := ((theta_limit h).comp (Tendsto.const_mul_atTop ha tendsto_exp_atTop)).mul_const a
  rw [one_mul] at hh
  refine Tendsto.congr' (.of_forall fun t => ?_) hh
  simp only [Function.comp_apply]
  field_simp

lemma denLog_limit (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog I (logBand hg t) / exp t)
      atTop (𝓝 (1 / I.lo - exp g / I.hi)) := by
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((scale_limit h (one_div_pos.mpr I.pos)).sub
      (scale_limit h (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  dsimp only
  rw [denLog, denominators, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))

lemma denominators_sum_bound (I : Band) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      (∑ p ∈ denominators I D, log p.val / p.val) ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((theta_limit h).eventually_le_const one_lt_two)
  have hlo := I.pos
  have hhi := I.hi_pos
  refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, ?_⟩
  intro D hD
  have h' := (div_le_iff₀ (div_pos D.pos I.pos)).mp (hB _ ((le_div_iff₀ I.pos).mpr hD))
  apply le_of_mul_le_mul_right _ (div_pos D.pos I.hi_pos)
  calc
    _ ≤ ∑ p ∈ denominators I D, log p.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (prime_pos p)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ I.hi_pos).mpr (D.lt.trans (mem_denominators.mp hp).2).le)
        (prime_log_pos p).le
    _ ≤ 2 * (D.lo / I.lo) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p _ _ => (prime_log_pos p).le)).trans h'
    _ = _ := by field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution

end
end
end

/- OAI/NumberTheory/Beal/Calibration/Move.lean -/
section
section
noncomputable section

open Matrix NumberField Real
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration

abbrev XCoord (m : ℕ) := Fin m ⊕ Fin 2
abbrev Coord (m : ℕ) := XCoord m ⊕ Fin 2
abbrev Letter (m : ℕ) := Coord m ⊕ Coord m

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

structure Act (K : Type) [Field K] (m : ℕ) where
  mat : Matrix (Letter m) (Letter m) (𝓞 K)
  h : Letter m → ℝ

namespace Act

def logScale (w : ℝ) : Letter m → ℝ := Sum.elim (fun _ => 0) (fun _ => w)

structure Vol (a : Act K m) (w : ℝ) where
  len : (K →+* ℂ) → Letter m → ℝ
  lo : (K →+* ℂ) → Matrix (Letter m) (Letter m) ℂ
  rank : Letter m → ℕ
  diag : ∀ σ i, lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : ∀ σ i,
    ∑ j, ‖(lo σ * a.mat.map (fun x => σ x)) i j‖^2 * exp (2 * logScale w j)
      ≤ exp (2 * len σ i)
  total : ∀ σ, ∑ i, len σ i = ∑ j : Letter m, logScale w j

def Vol.pred {a : Act K m} {w : ℝ} (v : a.Vol w) : ℝ :=
  ∑ i, a.h i * ∑ σ, v.len σ i

def idle : Act K m where
  mat := 1
  h _ := 0

def xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K)) (h : Coord m → ℝ) : Act K m where
  mat := .fromBlocks M 0 0 1
  h := Sum.elim h (fun _ => 0)

end Act

open Spectral OAI.NumberTheory.Transcendence.Arith

variable (s : Input K)

def cipher : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 1

def cipherFlag (v : FinPlace K) : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 ((s.flag v).mat.map fun z => (z : 𝓞 K))

def pureH (U t : ℝ) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) (fun _ => t)

def flagH (U t : ℝ) (v : FinPlace K) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) ![t + (s.flag v).w / 2, t - (s.flag v).w / 2]

def Act.pure (U t : ℝ) : Act K s.m :=
  .xOnly (cipher s) (pureH s U t)

def Act.mix (U t : ℝ) (v : FinPlace K) : Act K s.m where
  mat := .fromBlocks (cipherFlag s v) (cipherFlag s v) 0 1
  h := Sum.elim (flagH s U t v) (fun _ => 0)

end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TaperAuxPlace.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

theorem radical_of_unramified {p : ℕ} (hp : p.Prime)
    (hu : ¬(p : ℤ) ∣ discr K) : IsRadical (p : 𝓞 K) := by
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp hp)).mp hu
  intro n x h
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  suffices ht : IsIntegral ℤ ((x : K) / p) by
    exact ⟨⟨_,ht⟩, RingOfIntegers.ext (by exact (mul_div_cancel₀ _ hp0).symm)⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_div₀, div_le_one (w.abv.pos hp0)]
  by_cases hw : w.resPrime.val = p
  · subst p
    have he : w.e = 1 := hun.ramificationIdx_eq_one ⟨w.under_int.symm⟩
    have hs : w.step = w.resPrime.val := by simpa only [he, pow_one] using w.step_pow_e
    have hx : x ∈ w.asIdeal := by
      apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
      obtain ⟨y, hy⟩ := h
      rw [hy]
      exact Ideal.mul_mem_right _ _ w.resPrime_mem
    rw [w.abv_resPrime]
    simpa [hs] using (w.mem_pow_iff x 1).mp (by simpa)
  · have : w.abv p = 1 := by
      simpa using (w.abv_eq_one_iff (p : 𝓞 K)).mpr (by rwa [w.prime_mem_iff p hp])
    rw [this]
    exact w.abv_le_one x

structure Aux (s : Input K) (v : FinPlace K) (y : Fin 2) : Prop where
  unram : v.abv (discr K) = 1
  simple : s.band.hi ≤ v.resPrime.val * s.band.lo
  large : s.band.hi ≤ Real.log v.resPrime.val
  unit : v.abv (s.x y) = 1

theorem Aux.radical {s : Input K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y) :
    IsRadical (v.resPrime.val : 𝓞 K) := by
  apply radical_of_unramified v.resPrime.property
  rw [← v.intCast_mem, ← v.abv_eq_one_iff]
  simpa using h.unram

theorem Aux.unit_slot {s : Input K} {v : FinPlace K} {y : Fin 2} (h : Aux s v y)
    (τ : Gal(K/ℚ)) : v.abv (τ⁻¹ ((s.L (s.slot τ) y) : K)) = 1 := by
  rw [s.slot_eq]
  simpa using h.unit

theorem exists_aux (s : Input K) : ∃ v y, Aux s v y := by
  obtain ⟨y,hy⟩ : ∃ y, s.x y ≠ 0 := by
    by_contra! h; exact s.x_ne_zero (funext h)

  have ex (p : Nat.Primes) : ∃ v : FinPlace K, v.resPrime.val = p.val := by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact ⟨_,(Classical.ofNonempty : PPlace K p.val).property⟩
  choose v hv using ex
  have inj : Function.Injective v := fun p q e => Subtype.ext (by rw [← hv p, ← hv q, e])
  have good (x : K) (hx : x ≠ 0) : ∀ᶠ p in cofinite, (v p).abv x = 1 :=
    inj.tendsto_cofinite.eventually (Place.eventually_iff_fin.mp (Place.eventually_one hx))
  have large : Tendsto (fun p : Nat.Primes => (p.val : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (by
      rw [← Nat.cofinite_eq_atTop]
      exact Subtype.val_injective.tendsto_cofinite)
  have discr_ne : (discr K : K) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero K)
  have x_ne : (s.x y : K) ≠ 0 := by exact_mod_cast hy
  suffices h : ∀ᶠ p in cofinite, Aux s (v p) y by
    obtain ⟨p,hp⟩ := h.exists
    exact ⟨_,_,hp⟩
  filter_upwards [good _ discr_ne, good _ x_ne,
    large.eventually (eventually_ge_atTop (s.band.hi / s.band.lo)),
    (Real.tendsto_log_atTop.comp large).eventually (eventually_ge_atTop s.band.hi)]
    with p hu hx hp he
  exact ⟨hu, by rw [hv]; exact (div_le_iff₀ s.band.pos).mp hp, by rw [hv]; exact he, hx⟩

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Spectral/Basic.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Function
open scoped Matrix

variable {K : Type} [Field K] [NumberField K]

namespace Flag

variable (F : Flag)

section Map
variable {R S : Type*}

theorem map_pivot [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.pivot z) = F.pivot (fun i ↦ f (z i)) := by simp [pivot]

theorem map_cross [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.cross z) = F.cross (fun i ↦ f (z i)) := by simp [cross]

theorem map_slope [Field R] [Field S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.slope z) = F.slope (fun i ↦ f (z i)) := by
  rw [slope, map_div₀, map_cross, map_pivot, slope]

end Map

section Coords

variable {R : Type*} [CommRing R] (a b : R)

theorem det_cast :
    (F.α 0 : R) * F.β 1 - F.α 1 * F.β 0 = 1 := by
  have h := F.det
  rw [Matrix.det_fin_two] at h
  simpa using congrArg (fun z : ℤ ↦ (z : R)) h

theorem α_ne_zero [Nontrivial R] : (fun i ↦ (F.α i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.α i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd

theorem β_ne_zero [Nontrivial R] : (fun i ↦ (F.β i : R)) ≠ 0 := by
  intro h
  have hc : ∀ i, (F.β i : R) = 0 := congrFun h
  have hd := F.det_cast (R := R)
  simp [hc] at hd

theorem coords (z : Fin 2 → R) (i : Fin 2) :
    z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [pivot, cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · linear_combination -z 0 * F.det_cast (R := R)
  · linear_combination -z 1 * F.det_cast (R := R)

theorem pivot_coords :
    F.pivot (fun i ↦ a * F.α i + b * F.β i) = a := by
  rw [pivot]
  linear_combination a * F.det_cast (R := R)

theorem cross_coords :
    F.cross (fun i ↦ a * F.α i + b * F.β i) = b := by
  rw [cross]
  linear_combination b * F.det_cast (R := R)

theorem pivot_smul (z : Fin 2 → R) : F.pivot (a • z) = a * F.pivot z := by
  simp [pivot, mul_assoc, mul_sub]

theorem cross_smul (z : Fin 2 → R) : F.cross (a • z) = a * F.cross z := by
  simp only [cross, Pi.smul_apply, smul_eq_mul]
  ring

end Coords

theorem slope_coords {E : Type*} [Field E] {z : Fin 2 → E} (hp : F.pivot z ≠ 0)
    (i : Fin 2) : z i = F.pivot z * (F.α i + F.slope z * F.β i) := by
  rw [mul_add, slope, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ hp]
  exact F.coords _ _

theorem slope_smul {E : Type*} [Field E] (z : Fin 2 → E) {a : E} (ha : a ≠ 0) :
    F.slope (a • z) = F.slope z := by
  rw [slope, pivot_smul, cross_smul, mul_div_mul_left _ _ ha, slope]

theorem fits_iff (v : FinPlace K) (z : Fin 2 → K) :
    F.Fits v z ↔ F.FitsLocal (fun i ↦ v.embedding (z i)) := by
  rw [FitsLocal, ← map_pivot, map_ne_zero_iff _ v.embedding.injective,
    ← map_slope, Fits]

theorem Fits.smul {v : FinPlace K} {z : Fin 2 → K} {F : Flag}
    (h : F.Fits v z) {a : K} (ha : a ≠ 0) :
    F.Fits v (a • z) := by
  rw [Fits, pivot_smul, slope_smul _ _ ha]
  exact ⟨mul_ne_zero ha h.1, h.2⟩

theorem Null.psi_eq_zero {F : Flag} (h : F.Null) (band : Band) :
    F.psi band = 0 := by simp [psi, h.1, h.2.1, h.2.2]

end Flag

theorem max_abv_pos (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    0 < max (v.abv (z 0)) (v.abv (z 1)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact (v.abv.pos hi).trans_le (le_max_left _ _)
  · exact (v.abv.pos hi).trans_le (le_max_right _ _)

theorem exp_neg_delta (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) :
    exp (-delta v z) = max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [delta, neg_neg, exp_log (max_abv_pos v hz)]

theorem delta_smul (v : FinPlace K) {z : Fin 2 → K} (hz : z ≠ 0) {a : K} (ha : a ≠ 0) :
    delta v (a • z) = -log (v.abv a) + delta v z := by
  simp only [delta, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← mul_max_of_nonneg _ _ (v.abv.nonneg _),
    log_mul (v.abv.pos ha).ne' (max_abv_pos v hz).ne']
  ring

theorem eventually_delta (z : Fin 2 → K) : ∀ᶠ v in cofinite, delta v z = 0 := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_log (z 0)),
    Place.eventually_iff_fin.mp (Place.eventually_log (z 1))] with v h₀ h₁
  rw [delta, neg_eq_zero]
  rcases max_choice (v.abv (z 0)) (v.abv (z 1)) with h | h
  · rw [h]; exact h₀
  · rw [h]; exact h₁

theorem finite_delta (z : Fin 2 → K) : HasFiniteSupport (fun v ↦ delta v z) :=
  eventually_cofinite.mp (eventually_delta z)

namespace Flag

private theorem abv_int_mul_le (v : FinPlace K) (x : K) (i : ℤ) :
    v.abv (x * i) ≤ v.abv x := by
  rw [map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv) v.abv.map_neg)

theorem abv_pivot_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.pivot z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [pivot, sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)

theorem abv_cross_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.cross z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [cross, sub_eq_add_neg, max_comm]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg, mul_comm _ (z 0), mul_comm _ (z 1)]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)

theorem max_abv_eq (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    max (v.abv (z 0)) (v.abv (z 1)) = max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
  have h (i : Fin 2) : v.abv (z i) ≤ max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
    rw [F.coords z i]
    exact (v.isNonarchimedean _ _).trans (max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..))
  exact le_antisymm (max_le (h 0) (h 1)) (max_le (F.abv_pivot_le ..) (F.abv_cross_le ..))

variable {F : Flag} {v : FinPlace K} {z : Fin 2 → K}

private theorem vBound_iff {p : Nat.Primes} {E : Type*} [Norm E] {x : E} {e : ℝ} :
    VBound p.val x (e / log p.val) ↔ ‖x‖ ≤ exp (-e) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  rw [VBound, Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_neg,
    mul_div_cancel₀ _ (log_pos hp).ne']

theorem Fits.abv_slope (h : F.Fits v z) : v.abv (F.slope z) ≤ exp (-F.c) := by
  rw [← v.norm_embedding]
  exact (vBound_iff (p := v.resPrime)).mp h.2.val

theorem Fits.der_slope (h : F.Fits v z) (j : Jet v.resPrime.val) :
    ‖j.D (v.embedding (F.slope z))‖ ≤ exp (-F.d) :=
  (vBound_iff (p := v.resPrime)).mp (h.2.der _)

theorem Fits.abv_cross (h : F.Fits v z) :
    v.abv (F.cross z) ≤ exp (-F.c) * v.abv (F.pivot z) :=
  (div_le_iff₀ (v.abv.pos h.1)).mp (by simpa [slope] using h.abv_slope)

theorem Fits.delta_eq (h : F.Fits v z) : delta v z = -log (v.abv (F.pivot z)) := by
  rw [delta, F.max_abv_eq, max_eq_left]
  exact h.abv_cross.trans (mul_le_of_le_one_left (v.abv.nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr F.c_nonneg)))

end Flag

namespace Input

variable (s : Input K)

theorem x_coe_ne_zero : (fun i ↦ (s.x i : K)) ≠ 0 :=
  fun h ↦ s.x_ne_zero (funext fun i ↦ RingOfIntegers.ext (congrFun h i))

theorem slot_ne_zero (τ : Gal(K/ℚ)) : s.L (s.slot τ) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp s.x_coe_ne_zero
  intro he
  refine (map_ne_zero τ).mpr hi ?_
  rw [← s.slot_eq, he]
  rfl

theorem δ_nonneg (v : FinPlace K) : 0 ≤ s.δ v :=
  neg_nonneg.mpr <| log_nonpos (max_abv_pos v s.x_coe_ne_zero).le
    (max_le (v.abv_le_one _) (v.abv_le_one _))

def pivot (v : FinPlace K) : 𝓞 K := (s.flag v).pivot s.x

theorem coe_pivot (v : FinPlace K) :
    (s.pivot v : K) = (s.flag v).pivot (fun i ↦ (s.x i : K)) :=
  (s.flag v).map_pivot (algebraMap (𝓞 K) K) _

theorem log_pivot (v : FinPlace K) :
    -log (v.abv (s.pivot v)) = s.δ v := by rw [coe_pivot, δ, (s.fits v).delta_eq]

theorem finite_δ : HasFiniteSupport s.δ := finite_delta _

theorem finite_w : HasFiniteSupport (fun v ↦ (s.flag v).w) :=
  s.finite.subset fun _ hv hn ↦ hv hn.1

theorem finite_psi : HasFiniteSupport (fun v ↦ (s.flag v).psi s.band) :=
  s.finite.subset fun _ hv hn ↦ hv (hn.psi_eq_zero s.band)

theorem exists_bound_w : ∃ t, ∀ v, (s.flag v).w ≤ t := by
  obtain ⟨t, ht⟩ := ((s.finite.image (fun v ↦ (s.flag v).w)).insert 0).bddAbove
  refine ⟨t, fun v ↦ ht ?_⟩
  by_cases hv : (s.flag v).Null
  · exact Or.inl hv.1
  · exact Or.inr ⟨v, hv, rfl⟩

end Input
end OAI.NumberTheory.Beal.Spectral

end
end
end

/- OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

private def Close (δ L x y : ℝ) : Prop :=
  ∃ n : ℤ, |x - y - n * L| ≤ δ

private lemma add_period (hpnt : PrimeEstimate.Result) {δ : ℝ} (hδ : 0 < δ)
    {ι : Type} [Fintype ι] (L : ι → ℝ) (hL : ∀ i, 0 < L i) (d R : ℝ) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧ ∀ i, Close δ (L i) (log p.val) d := by
  obtain ⟨c, hc, hc'⟩ := hpnt.exists_prime
  have herr : ∀ᶠ x : ℝ in atTop, exp (-c * √x) ≤ δ / 2 := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const (half_pos hδ)
  have hfact (i) : Fact (0 < L i) := ⟨hL i⟩
  let a (i) : AddCircle (L i) := (1 : ℝ)
  have hrec := (mapClusterPt_zero_atTop_nsmul a).frequently
    (p := fun x => ‖x‖ < δ / 2)
    (continuous_norm.continuousAt.eventually (gt_mem_nhds <| by simpa using half_pos hδ))
  obtain ⟨n, hn, ⟨p, hp, hp'⟩, he, hR⟩ := (hrec.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds (g := fun _ => d)).eventually
      (hc'.and <| herr.and (eventually_ge_atTop R)))).exists
  refine ⟨p, hR.trans hp.le, fun i => ?_⟩
  have hi := (norm_le_pi_norm _ i).trans hn.le
  simp only [Pi.smul_apply, a, ← AddCircle.coe_nsmul] at hi
  rw [AddCircle.norm_eq, nsmul_eq_mul, mul_one] at hi
  exact ⟨round ((L i)⁻¹ * n), abs_le.mpr (by constructor <;> linarith [(abs_le.mp hi).1,
    (abs_le.mp hi).2])⟩

private lemma mesh {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ n : ℕ, (n : ℝ) ≤ x/d ∧ |n*d - x| ≤ d := by
  have hlo := Nat.floor_le (div_nonneg hx hd.le)
  have hhi := Nat.lt_floor_add_one (x/d)
  exact ⟨_, hlo, abs_le.mpr (by
    constructor
    · linarith [(div_lt_iff₀ hd).mp hhi]
    · linarith [(le_div_iff₀ hd).mp hlo])⟩

private lemma tune {d δ L y t x D : ℝ} {n : ℕ}
    (hx : Close d L x (y - t)) (hD : Close δ L D d)
    (hδ : n * δ ≤ d) (hn : |n*d - x| ≤ d) :
    Close (3*d) L (t + n*D) y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := hD
  refine ⟨k + n * m, ?_⟩
  push_cast
  calc
    _ = |(x - (y-t) - k*L) + n * (D - d - m*L) + (n*d - x)| := by congr 1; ring
    _ ≤ |x - (y-t) - k*L| + |(n:ℝ) * (D - d - m*L)| + |n*d - x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)]

private lemma approx_crt (hpnt : PrimeEstimate.Result) (R : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Fin N → Nat.Primes, (∀ i, R ≤ log (P i).val) ∧
      ∃ T ≥ (0 : ℝ), ∀ y : Fin N → ℝ, ∃ x ∈ Set.Icc 0 T,
        ∀ i, Close ε (log (P i).val) x (y i) := by
  induction N generalizing ε with
  | zero =>
      exact ⟨Fin.elim0, (fun i => Fin.elim0 i), 0, le_rfl, fun _ =>
        ⟨0, Set.left_mem_Icc.mpr le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ N ih =>
    let d := ε / 3
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨P, hP, T, hT, hc⟩ := ih hd
    let δ := d / (T/d + 1)
    obtain ⟨q, hq, hq'⟩ := add_period hpnt (δ := δ) (by unfold δ; positivity)
      (fun i => log (P i).val) (fun _ => prime_log_pos _) d R
    let D := log q.val
    have hD : 0 < D := prime_log_pos _
    refine ⟨Fin.cons q P, ?_, D + (T/d)*D, by positivity, ?_⟩
    · simpa [Fin.forall_fin_succ] using And.intro hq hP
    intro y
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hD (y 0) 0).exists
    rw [zsmul_eq_mul, zero_add] at hk
    let t := y 0 + k * D
    change t ∈ Set.Ico 0 D at hk
    obtain ⟨x, hx, hxy⟩ := hc (fun i => y i.succ - t)
    obtain ⟨n, hn, hn'⟩ := mesh hx.1 hd
    have hnT := hn.trans (div_le_div_of_nonneg_right hx.2 hd.le)
    have hδ : (n : ℝ) * δ ≤ d := by
      unfold δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ d]
      exact mul_le_mul_of_nonneg_left (hnT.trans (lt_add_one _).le) hd.le
    refine ⟨t + n * D, ⟨add_nonneg hk.1 (by positivity),
      (add_le_add) hk.2.le (mul_le_mul_of_nonneg_right hnT hD.le)⟩, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · refine ⟨k + n, ?_⟩
      dsimp [t, D]
      push_cast
      ring_nf
      simpa using hε.le
    · intro i
      rw [show ε = 3 * d by unfold d; ring]
      exact tune (hxy i) (hq' i) hδ hn'

private lemma dense_period (hpnt : PrimeEstimate.Result) (R : ℝ) {N : ℕ} (f : Fin N → ℝ)
    (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ B y : ℝ, ∃ t ≥ B, A t ∧ Close ε (log p.val) t y := by
  obtain ⟨P, hP, T, -, hc⟩ := approx_crt hpnt R N hε
  by_contra! hbad
  choose B y hy using (fun i => hbad _ (hP i))
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + f i := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (B i - f i)] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp (h.and ht)
  obtain ⟨x, hx, hxy⟩ := hc (fun i => y i - f i - t)
  obtain ⟨⟨i, hi⟩, hb⟩ := ht (t + x) (le_add_of_nonneg_right hx.1)
  apply hy i _ (hb i) hi
  obtain ⟨k, hk⟩ := hxy i
  exact ⟨k, by rw [show t+x+f i-y i = x - (y i - f i - t) by ring]; exact hk⟩

def Covers (p : Nat.Primes) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^n * u ∈ D i

lemma Covers.scale {p : Nat.Primes} {ι : Type} {D : ι → Band}
    (h : Covers p D) {c : ℝ} (hc : 0 < c) :
    Covers p (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i, n, hn⟩ := h (u / c) (div_pos hu hc)
  exact ⟨i, n, by simpa [Band.mem_scale, mul_div_assoc] using hn⟩

lemma covering (hpnt : PrimeEstimate.Result) {N : ℕ} (f : Fin N → ℝ)
    {g : ℝ} (hg : 0 < g) (A : ℝ → Prop) (h : ∀ᶠ t in atTop, ∃ i, A (t + f i)) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : Fin m → ℝ, (∀ i, B ≤ t i ∧ A (t i)) ∧
        Covers p (fun i => logBand hg (t i)) := by
  let d := g / 8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1/d + 1, by positivity, fun R => ?_⟩
  obtain ⟨p, hp, hc⟩ := dense_period hpnt (max R 1) f A h hd
  let L := log p.val
  have hL : 1 ≤ L := le_trans (le_max_right ..) hp
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let m := ⌊L / d⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, m, ?_, ?_⟩
  · rw [add_mul, one_div_mul_eq_div, one_mul]
    simpa [m] using add_le_add (Nat.floor_le (div_pos hL' hd).le) hL
  intro B
  choose t ht ha ht' using (fun i : Fin m => hc B ((i.val : ℝ) * d - g/2))
  refine ⟨t, fun i => ⟨ht i, ha i⟩, ?_⟩
  intro u hu
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hL' (log u) 0).exists
  rw [zsmul_eq_mul, zero_add] at hk
  obtain ⟨n, hn, hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n, Nat.lt_succ_iff.mpr (Nat.le_floor (hn.trans
    (div_le_div_of_nonneg_right hk.2.le hd.le)))⟩
  obtain ⟨j, hj⟩ := ht' i
  refine ⟨i, k + j, ?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos p) (k+j)) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow, Int.cast_add]
  rw [abs_le, show i.val = n from rfl] at hj
  rw [abs_le] at hn'
  dsimp [d, L] at hj hn'
  constructor <;> linarith

end OAI.NumberTheory.Beal.NeutralSubstitution

end
end
end

/- OAI/NumberTheory/Beal/NeutralSubstitution/Syntax.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

structure Signals (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    (J : Type) where
  cut : Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  t : J → ℝ

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : Spectral.Input K)

def Large : Prop :=
  (∀ j, s.band.width ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)

def arg (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0

def flagArg (F : Spectral.Flag) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, (F.mat i k : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, (F.mat i k : 𝓞 K) * v k)
  m := 0

variable [Fintype J]

def taps (d : ℝ) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

def flagTaps (F : Spectral.Flag) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]

lemma flag_only_taps (F : Spectral.Flag) : (Y.flagTaps F).Taps := by simp [Test.Taps, flagTaps]

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution

end
end
end

/- OAI/NumberTheory/Beal/Calibration/MoveBounds.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

structure Trans (s : Input K) where
  N : ℕ
  pos : 0 < N
  A : Matrix (Fin 2) (XCoord s.m) (𝓞 K)
  mat : Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  unit : IsUnit mat
  row : ∀ (i : Fin 2),
    mat (.inr i) = (N : 𝓞 K) • (cipher s) (.inr i)
      + ∑ j : XCoord s.m, A i j • (cipher s) (.inl j)

def Act.neg (s : Input K) (U t : ℝ) (T : Trans s) : Act K s.m :=
  .xOnly T.mat (pureH s (-U) (-t))

open Filter Module

structure MovesAPI (s : Input K) : Prop where
  pure : ∀ U t, 0 ≤ t → t ≤ U →
    ∀ w, ∃ V : (Act.pure s U t).Vol w, V.pred = (U-t) * finrank ℚ K * s.j
  mix : ∀ U t v ε,
    0 ≤ t - (s.flag v).w/2 → t + (s.flag v).w/2 ≤ U → 0 < ε →
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U-t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε
  neg : ∀ U t ε,
    0 ≤ t → t ≤ U → 0 < ε →
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε

variable (s : Input K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change ((Int.castRingHom (𝓞 K)).mapMatrix (s.flag v).mat).det = 1
  rw [← RingHom.map_det, (s.flag v).det, map_one]

lemma cipher_unit : IsUnit (cipher s) := by rw [isUnit_iff_isUnit_det, cipher_det]; exact isUnit_one

lemma cipherFlag_unit : IsUnit (cipherFlag s v) := by
  rw [isUnit_iff_isUnit_det, cipherFlag_det]
  exact isUnit_one

namespace Act

omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K m).mat := isUnit_one

omit [NumberField K] in
lemma xOnly_unit {M : Matrix (Coord m) (Coord m) (𝓞 K)} (hM : IsUnit M) (h : Coord m → ℝ) :
    IsUnit (xOnly M h).mat := by
  rw [isUnit_iff_isUnit_det]
  rw [xOnly]
  dsimp
  rw [det_fromBlocks_zero₂₁,det_one,mul_one,← isUnit_iff_isUnit_det]
  exact hM

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _

lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _

lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  rw [isUnit_iff_isUnit_det, mix]
  dsimp
  rw [det_fromBlocks_zero₂₁, det_one, cipherFlag_det,mul_one]
  exact isUnit_one

lemma pure_h_sum :
    ∑ i, (Act.pure s U t).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Act.pure, xOnly, pureH]

lemma mix_h_sum :
    ∑ i, (Act.mix s U t v).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Act.mix, flagH]
  ring

lemma neg_h (i : Letter s.m) :
    (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · exact (neg_zero).symm

lemma pure_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  rcases i with ((i|i)|i)
  · exact ⟨ht.trans htu, le_rfl⟩
  · exact ⟨ht, htu⟩
  · exact ⟨le_rfl, ht.trans htu⟩

lemma mix_h_mem {t U : ℝ} (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    (i : Letter s.m) :
    (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have hh : t - (s.flag v).w/2 ≤ t + (s.flag v).w/2 := by
    linarith only [(s.flag v).w_nonneg]
  have hu := ht.trans (hh.trans htu)
  rcases i with ((i|i)|i)
  · exact ⟨hu, le_rfl⟩
  · fin_cases i
    · exact ⟨ht.trans hh, htu⟩
    · exact ⟨ht, hh.trans htu⟩
  · exact ⟨le_rfl, hu⟩

lemma neg_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.neg s U t T).h i ∈ Set.Icc (-U) 0 := by
  rw [neg_h]
  have ⟨h,h'⟩ := pure_h_mem s ht htu i
  exact ⟨neg_le_neg h', neg_nonpos.mpr h⟩

def idleVol (w : ℝ) : (idle : Act K m).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl (by simpa [Matrix.one_apply] using h)
  norm_sq σ i := by
    rw [idle]
    dsimp
    rw [one_mul, Matrix.map_one _ (by simp) (by simp)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
  total _ := rfl

lemma idle_pred (w : ℝ) : (idleVol (K := K) (m := m) w).pred = 0 := by
  unfold Vol.pred
  change ∑ i : Letter m, 0 * _ = _
  simp

end Act

end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/MoveCosts.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real Module Filter
open Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology ComplexOrder BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

namespace GS

section Gram

variable {i j : Type*} [Fintype i] [Fintype j]

def gram (A : Matrix i j ℂ) : Matrix i i ℂ :=
  A * Aᴴ

def vol [DecidableEq i] (A : Matrix i j ℂ) : ℝ :=
  log ‖(gram A).det‖ / 2

omit [Fintype i] in
lemma norm_gram_apply (A : Matrix i j ℂ) (x : i) :
    ‖gram A x x‖ = ∑ y, ‖A x y‖ ^ 2 := by
  have : gram A x x = Complex.ofReal (∑ y, ‖A x y‖ ^ 2) := by
    simp [gram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  positivity

omit [Fintype i] in
lemma gram_rows (A : Matrix i j ℂ) {k : Type*} (f : k → i) :
    gram (A.submatrix f id) = (gram A).submatrix f f := rfl

lemma gram_mul {k : Type*} (L : Matrix k i ℂ) (A : Matrix i j ℂ) :
    gram (L * A) = L * gram A * Lᴴ := by
  simp [gram, Matrix.mul_assoc]

lemma gram_pos [DecidableEq i] {A : Matrix i i ℂ} (h : IsUnit A) :
    (gram A).PosDef := by
  simpa [gram] using PosDef.one.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit h)

lemma det_gram_mul {L : Matrix i i ℂ} [DecidableEq i] (h : L.det = 1)
    (A : Matrix i j ℂ) :
    (gram (L * A)).det = (gram A).det := by
  simp [gram_mul, h]

lemma vol_zero [DecidableEq i] {A : Matrix i i ℂ} (h : A.det = 1) :
    vol A = 0 := by
  simp [vol, gram, h]

structure Orth (r : i → ℕ) (A : Matrix i j ℂ) where
  inj : Function.Injective r
  pos : (gram A).PosDef
  L : Matrix i i ℂ
  diag (x : i) : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → gram (L * A) x y = 0

lemma orth_exists {r : i → ℕ} {A : Matrix i j ℂ} (hr : Function.Injective r)
    (ha : (gram A).PosDef) : Nonempty (Orth r A) := by
  let := LinearOrder.lift' r hr
  let : LocallyFiniteOrderBot i :=
    ⟨fun x => {y | y < x}, fun x => {y | y ≤ x}, by simp, by simp⟩
  let M := LDL.lowerInv ha
  have hd : (∏ x, M x x) ≠ 0 := by
    rw [← M.det_of_isLowerTriangular (fun _ _ h => LDL.isLowerTriangular_lowerInv ha h)]
    exact (isUnit_iff_isUnit_det M |>.mp (isUnit_of_invertible M)).ne_zero
  let D := diagonal fun x => (M x x)⁻¹
  refine ⟨hr, ha, D * M, ?_, ?_, ?_⟩
  · intro x
    rw [diagonal_mul, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mp hd x (Finset.mem_univ _))]
  · intro x y h
    rw [diagonal_mul, show M x y = 0 from LDL.isLowerTriangular_lowerInv ha h, mul_zero]
  · intro x y h
    rw [Matrix.mul_assoc, gram_mul, gram_mul, ← LDL.diag_eq_lowerInv_conj]
    simp [D, LDL.diag, h]

namespace Orth
variable {r : i → ℕ} {A : Matrix i j ℂ} (O : Orth r A)

def len (x : i) : ℝ :=
  log ‖gram (O.L * A) x x‖ / 2

lemma det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular _ (fun _ _ h => O.tri h)]
  simp [O.diag]

lemma nz (x : i) : 0 < ‖gram (O.L * A) x x‖ := by
  classical
  have u : IsUnit O.L := by
    rw [isUnit_iff_isUnit_det, O.det]
    exact isUnit_one
  rw [gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit u)).diag_pos.ne'

lemma norm (x : i) :
    ∑ y, ‖(O.L * A) x y‖ ^ 2 = exp (2 * O.len x) := by
  rw [len, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log (O.nz x), norm_gram_apply]

lemma total [DecidableEq i] :
    ∑ x, O.len x = vol A := by
  simp_rw [len]
  rw [← Finset.sum_div, vol, ← det_gram_mul O.det]
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular (gram (O.L * A)) (fun _ _ h => O.off (ne_of_lt h)), norm_prod,
    log_prod (fun x _ => (O.nz x).ne')]

lemma initial {k : Type*} [Fintype k] [DecidableEq k] (f : k → i)
    (hf : Function.Injective f)
    (h : ∀ x y, y ∉ Set.range f → r (f x) < r y) :
    ∑ x, O.len (f x) = vol (A.submatrix f id) := by
  have H : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id := by
    ext x z
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective _ hf _ _ ?_ (fun _ => rfl)
    intro y hy
    rw [O.tri (h x y hy), zero_mul]
  let W : Orth (r ∘ f) (A.submatrix f id) := {
    inj := O.inj.comp hf
    pos := O.pos.submatrix hf
    L := O.L.submatrix f f
    diag _ := O.diag _
    tri := O.tri
    off := by intro x y hxy; rw [H]; exact O.off (hf.ne hxy) }
  rw [← W.total]
  simp [len, W, H, gram_rows]

end Orth
end Gram

section MoveLift

variable {r : Coord m → ℕ} {A : Matrix (Coord m) (Coord m) ℂ}

section
variable (w c : ℝ)

def toll : ℝ :=
  log (1 + c ^ 2 * exp (2 * w)) / 2

@[simp] lemma toll_zero : toll w 0 = 0 := by simp [toll]

def corr : ℝ :=
  -(c * exp (2 * w)) / (1 + c ^ 2 * exp (2 * w))

lemma exp_toll : exp (2 * toll w c) = 1 + c ^ 2 * exp (2 * w) := by
  rw [toll, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log]
  positivity

lemma corr_norm :
    (corr w c) ^ 2 + (corr w c * c + 1) ^ 2 * exp (2 * w)
      = exp (2 * (w - toll w c)) := by
  rw [mul_sub, exp_sub, exp_toll, corr]
  field_simp
  ring

variable (O : Orth r A)

def liftedL : Matrix (Letter m) (Letter m) ℂ :=
  .fromBlocks O.L 0 (corr w c • A⁻¹) 1

lemma liftedL_mul (ha : A.det = 1) :
    liftedL w c O * fromBlocks A (c • A) 0 1 =
      fromBlocks (O.L * A) (c • (O.L * A)) (corr w c • 1) ((corr w c * c + 1) • 1) := by
  simp [liftedL, fromBlocks_multiply, nonsing_inv_mul _ (ha.symm ▸ isUnit_one),
    (add_smul), mul_smul]
  exact smul_comm _ _ _

def lengths : Letter m → ℝ :=
  Sum.elim (fun i => O.len i + toll w c) (fun _ => w - toll w c)

lemma norm_lifted (ha : A.det = 1) (i : Letter m) :
    ∑ j, ‖(liftedL w c O * (fromBlocks A (c • A) 0 1 : Matrix (Letter m) (Letter m) ℂ)) i j‖ ^ 2 *
      exp (2 * Act.logScale w j) = exp (2 * lengths w c O i) := by
  rw [liftedL_mul w c O ha, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp [Act.logScale, lengths, mul_pow, -Fintype.sum_sum_type]
    rw [← Finset.sum_mul, ← Finset.mul_sum, O.norm, mul_add, exp_add, exp_toll]
    ring
  | inr i =>
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa [Act.logScale, lengths, -Complex.ofReal_add, -Complex.ofReal_mul]
        using corr_norm w c
    all_goals intro j _ h; simp [Ne.symm h]

lemma total_lifted (ha : A.det = 1) :
    ∑ i, lengths w c O i = ∑ i : Letter m, Act.logScale w i := by
  rw [Fintype.sum_sum_type (f := Act.logScale w), Fintype.sum_sum_type]
  simp [Act.logScale, lengths, -Fintype.sum_sum_type, Finset.sum_add_distrib, O.total,
    vol_zero ha]

def liftedRank (r : Coord m → ℕ) : Letter m → ℕ :=
  Sum.elim r (fun _ => Finset.univ.sup r + 1)

lemma tri_lifted {h : Coord m → ℝ}
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (i j : Letter m) (hne : liftedL w c O i j ≠ 0) :
    i = j ∨ liftedRank r j < liftedRank r i ∧ Sum.elim h (fun _ => 0) i ≤
      Sum.elim h (fun _ => 0) j := by
  rcases i with i | i <;> rcases j with j | j
  · rcases lt_trichotomy (r j) (r i) with e | e | e
    · exact Or.inr ⟨e, hr i j e⟩
    · rw [O.inj e]; exact Or.inl rfl
    · exact (hne (O.tri e)).elim
  · exact (hne rfl).elim
  · right
    refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ j)), hc ?_ j⟩
    intro hz
    exact hne (by simp [liftedL, corr, hz])
  · left
    simpa [liftedL, Matrix.one_apply] using hne

end

lemma exists_lift (a : Act K m) (w c : ℝ) (h : Coord m → ℝ) (r : Coord m → ℕ)
    (M : (K →+* ℂ) → Matrix (Coord m) (Coord m) ℂ) (P : (K →+* ℂ) → ℝ)
    (hmat : ∀ σ : K →+* ℂ, a.mat.map (fun x => σ x) =
      fromBlocks (M σ) (c • M σ) 0 1)
    (hdet : ∀ σ, (M σ).det = 1)
    (hh : a.h = Sum.elim h (fun _ => 0))
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M σ)), ∑ i, h i * O.len i = P σ) :
    ∃ V : a.Vol w, V.pred = (∑ σ, P σ) + Module.finrank ℚ K * (∑ i, h i) * toll w c := by
  let O (σ) : Orth r (M σ) :=
    (orth_exists hi (gram_pos (by rw [isUnit_iff_isUnit_det, hdet]; exact isUnit_one))).some
  let V : a.Vol w := {
    len σ := lengths w c (O σ)
    lo σ := liftedL w c (O σ)
    rank := liftedRank r
    diag σ i := by cases i <;> simp [liftedL, (O σ).diag]
    tri σ i j hne := hh.symm ▸ tri_lifted w c (O σ) hr hc i j hne
    norm_sq σ i := by rw [hmat]; exact (norm_lifted w c (O σ) (hdet σ) i).le
    total σ := total_lifted w c (O σ) (hdet σ) }
  refine ⟨V, ?_⟩
  unfold Act.Vol.pred
  rw [Fintype.sum_sum_type, hh]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [V, lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]

def front : Coord m → ℕ :=
  Sum.elim (fun i => (Fintype.equivFin _ i).val)
    (fun i => Fintype.card (XCoord m) + i.val)

lemma front_lt (i : XCoord m) (j : Fin 2) : front (.inl i) < front (m := m) (.inr j) :=
  lt_of_lt_of_le (Fintype.equivFin _ i).isLt (Nat.le_add_right _ _)

lemma front_injective : Function.Injective (front (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext h))
  · exact (front_lt i j).ne h |>.elim
  · exact (front_lt j i).ne' h |>.elim
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel h))

def back : Coord m → ℕ :=
  Sum.elim (fun i => 2 + (Fintype.equivFin _ i).val) (fun i => i.val)

lemma back_lt (i : XCoord m) (j : Fin 2) : back (m := m) (.inr j) < back (.inl i) :=
  lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)

lemma back_injective : Function.Injective (back (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h)))
  · exact (back_lt i j).ne' h |>.elim
  · exact (back_lt j i).ne h |>.elim
  · exact congrArg _ (Fin.ext h)

def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ :=
  σ.comp (algebraMap (𝓞 K) K)

omit [NumberField K] in
lemma det_map (M : Matrix (Coord m) (Coord m) (𝓞 K)) (hd : M.det = 1) (σ : K →+* ℂ) :
    (M.map (emb σ)).det = 1 :=
  ((emb σ).map_det M).symm.trans (hd ▸ map_one (emb σ))

lemma lift_xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K))
    (h : Coord m → ℝ) (w : ℝ) (r : Coord m → ℕ) (P : (K →+* ℂ) → ℝ)
    (hdet : M.det = 1) (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M.map (emb σ))), ∑ i, h i * O.len i = P σ) :
    ∃ V : (Act.xOnly M h).Vol w, V.pred = ∑ σ, P σ := by
  have hmat (σ : K →+* ℂ) : (Act.xOnly M h).mat.map (emb σ) =
      fromBlocks (M.map (emb σ)) ((0 : ℝ) • M.map (emb σ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [Act.xOnly, Matrix.one_apply, apply_ite (emb σ)]
  simpa using exists_lift (Act.xOnly M h) w 0 h r (fun σ => M.map (emb σ)) P
    hmat (det_map M hdet) rfl (by simp) hi hr hpred

end MoveLift

section MoveGraph

variable (s : Input K) (σ : K →+* ℂ)

def linear : Matrix (XCoord s.m) (Fin 2) ℂ := s.L.map (emb σ)

def localJ : ℝ := log ‖(s.Xi σ).det‖ / 2

lemma sum_localJ :
    ∑ σ, localJ s σ = Module.finrank ℚ K * s.j := by
  rw [← Fintype.card_mul_expect, Embeddings.card]; rfl

lemma xi_eq : s.Xi σ = 1 + (linear s σ)ᴴ * linear s σ := rfl

lemma xi_pos : (s.Xi σ).PosDef :=
  .add_posSemidef .one (posSemidef_conjTranspose_mul_self (linear s σ))

lemma xi_ne : (s.Xi σ).det ≠ 0 := (xi_pos s σ).det_pos.ne'

def C : Matrix (XCoord s.m) (Coord s.m) ℂ := fromCols 1 (-(linear s σ))

def Y : Matrix (Fin 2) (Coord s.m) ℂ := fromCols 0 1

def H : Matrix (Fin 2) (XCoord s.m) ℂ := (s.Xi σ)⁻¹ * (linear s σ)ᴴ

def proj : Matrix (Fin 2) (Coord s.m) ℂ := Y s + H s σ * C s σ

lemma det_gram_C : (gram (C s σ)).det = (s.Xi σ).det := by
  simp [C, gram, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  exact det_one_add_mul_comm _ _

lemma vol_C : vol (C s σ) = localJ s σ := by rw [vol, det_gram_C]; rfl

lemma rows_cipher :
    (cipher s).map (emb σ) = fromRows (C s σ) (Y s) := by
  ext (i | i) (j | j) <;> simp [cipher, C, Y, linear, Matrix.one_apply, apply_ite (emb σ)]

lemma proj_eq :
    proj s σ = fromCols (H s σ) (s.Xi σ)⁻¹ := by
  have d : 1 - H s σ * linear s σ = (s.Xi σ)⁻¹ := by
    rw [H, Matrix.mul_assoc, sub_eq_iff_eq_add, ← mul_one_add,
      ← xi_eq, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ))]
  rw [← d]
  ext i (j | j) <;> simp [proj, Y, C, sub_eq_add_neg]

lemma orth_proj : proj s σ * (C s σ)ᴴ = 0 := by
  simp [proj_eq, C, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, H]

lemma gram_proj : gram (proj s σ) = (s.Xi σ)⁻¹ := by
  rw [gram]
  nth_rw 2 [proj]
  rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, ← Matrix.mul_assoc _ (C s σ)ᴴ,
    orth_proj]
  simp [proj_eq, Y, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma vol_proj : vol (proj s σ) = -localJ s σ := by
  simp [vol, gram_proj, localJ, neg_div]

lemma det_gram_rows {i : Type*} [Fintype i] [DecidableEq i] (F : Matrix i (Fin 2) ℂ) :
    (gram (fromRows (C s σ) (F * Y s))).det =
      (s.Xi σ).det * (F * (s.Xi σ)⁻¹ * Fᴴ).det := by
  let L : Matrix (XCoord s.m ⊕ i) (XCoord s.m ⊕ i) ℂ :=
    fromBlocks 1 0 (F * H s σ) 1
  have hd : L.det = 1 := by simp [L]
  have he : L * fromRows (C s σ) (F * Y s) = fromRows (C s σ) (F * proj s σ) := by
    simp [L, fromBlocks_mul_fromRows, proj, Matrix.mul_add, Matrix.mul_assoc, add_comm]
  rw [← det_gram_mul hd, he, gram, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, show F * proj s σ * (C s σ)ᴴ = 0 by
      rw [Matrix.mul_assoc, orth_proj, Matrix.mul_zero],
    det_fromBlocks_zero₂₁, ← gram, det_gram_C, ← gram, gram_mul, gram_proj]

end MoveGraph

section MoveForward

variable (s : Input K)

lemma head_len (σ : K →+* ℂ) {A : Matrix (Coord s.m) (Coord s.m) ℂ}
    (O : Orth front A) (h : A.submatrix Sum.inl id = C s σ) :
    ∑ i, O.len (.inl i) = localJ s σ := by
  rw [O.initial Sum.inl Sum.inl_injective, h, vol_C]
  rintro i (j | j) hj
  · exact (hj ⟨_, rfl⟩).elim
  exact front_lt i j

lemma exists_pure (U t : ℝ) (htu : t ≤ U) (w : ℝ) :
    ∃ V : (Act.pure s U t).Vol w, V.pred = (U - t) * finrank ℚ K * s.j := by
  rw [mul_assoc, ← sum_localJ, Finset.mul_sum]
  refine lift_xOnly _ _ w front _ (cipher_det s) front_injective ?_ ?_
  · rintro (i | i) (j | j) h
    · exact le_rfl
    · exact (front_lt i j).not_gt h |>.elim
    · exact htu
    · exact le_rfl
  · intro σ O
    have h := O.total
    rw [vol_zero (det_map _ (cipher_det s) σ), Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type]
    simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      ← head_len s σ O (by rw [rows_cipher]; rfl)]
    linear_combination t * h

variable (v : FinPlace K) (σ : K →+* ℂ)

def basisA : Matrix (Coord s.m) (Coord s.m) ℂ := (cipherFlag s v).map (emb σ)

lemma basisA_det : (basisA s v σ).det = 1 := det_map _ (cipherFlag_det s v) σ

lemma basisA_head : (basisA s v σ).submatrix Sum.inl id = C s σ := by
  ext i (j | j) <;> simp [basisA, cipherFlag, C, linear, Matrix.one_apply, apply_ite (emb σ)]

def seg : XCoord m ⊕ Unit → Coord m := Sum.map id (fun _ => 0)

theorem seg_injective : Function.Injective (@seg m) :=
  Function.injective_id.sumMap (Function.injective_of_subsingleton _)

theorem seg_lt (i : XCoord m ⊕ Unit) (j : Coord m) (h : j ∉ Set.range seg) :
    front (seg i) < front j := by
  obtain j | j := j
  · exact (h ⟨.inl j, rfl⟩).elim
  obtain i | i := i
  · exact front_lt i j
  fin_cases j
  · exact (h ⟨.inr (), rfl⟩).elim
  exact Nat.lt_succ_self _

def α : Fin 2 → ℂ := fun i => (s.flag v).α i

def flg : Matrix Unit (Fin 2) ℂ := .of (fun _ => α s v)

lemma seg_rows : (basisA s v σ).submatrix seg id =
    fromRows (C s σ) (flg s v * Y s) := by
  ext (i | _) j
  · exact congrFun (congrFun (basisA_head s v σ) i) j
  · obtain j | j := j <;>
      simp [basisA, cipherFlag, seg, Y, flg, α]

lemma seg_det :
    (gram ((basisA s v σ).submatrix seg id)).det =
      (s.Xi σ).det * ((α s v ᵥ* (s.Xi σ)⁻¹) ⬝ᵥ α s v) := by
  rw [seg_rows, det_gram_rows, det_unique (n := Unit)]
  simp only [flg, α, Matrix.mul_apply, vecMul, dotProduct, of_apply, conjTranspose_apply,
    star_intCast]

lemma seg_len (O : Orth front (basisA s v σ)) :
    (∑ i, O.len (.inl i)) + O.len (.inr 0) =
      localJ s σ / 2 + (s.flag v).fee (s.Xi σ) := by
  have hlen := O.initial seg seg_injective seg_lt
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun i : Unit => _), vol, seg_det] at hlen
  have ne : (gram ((basisA s v σ).submatrix seg id)).det ≠ 0 :=
    (O.pos.submatrix seg_injective).det_pos.ne'
  rw [seg_det, mul_ne_zero_iff] at ne
  refine hlen.trans ?_
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr ne.1) (norm_ne_zero_iff.mpr ne.2), localJ]
  unfold α
  simp only [Flag.fee]
  ring

lemma pred_flag (U t : ℝ) (O : Orth front (basisA s v σ)) :
    ∑ i, flagH s U t v i * O.len i =
      (U - t) * localJ s σ + (s.flag v).w * (s.flag v).fee (s.Xi σ) := by
  have h := O.total
  rw [vol_zero (basisA_det s v σ), Fintype.sum_sum_type, Fin.sum_univ_two] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flagH, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one, ← Finset.mul_sum]
  linear_combination
    (t - (s.flag v).w / 2) * h +
    (U - t - (s.flag v).w / 2) * head_len s σ O (basisA_head s v σ) +
    (s.flag v).w * seg_len s v σ O

lemma flagH_front {U t : ℝ} (h : t + (s.flag v).w / 2 ≤ U)
    (i j : Coord s.m) (hij : front j < front i) :
    flagH s U t v i ≤ flagH s U t v j := by
  have hh : t - (s.flag v).w / 2 ≤ t + (s.flag v).w / 2 := by
    linarith only [(s.flag v).w_nonneg]
  rcases i with i | i <;> rcases j with j | j
  · exact le_rfl
  · exact (front_lt i j).not_gt hij |>.elim
  · fin_cases i
    · exact h
    · exact hh.trans h
  · have : j < i := Nat.lt_of_add_lt_add_left hij
    have hi : i = 1 := by omega
    have hj : j = 0 := by omega
    rw [hi, hj]
    exact hh

lemma exists_mix (U t : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (w : ℝ) :
    ∃ V : (Act.mix s U t v).Vol w,
      V.pred = (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v +
        finrank ℚ K * (∑ i, flagH s U t v i) * toll w 1 := by
  have hS : ∑ σ, (s.flag v).fee (s.Xi σ) = finrank ℚ K * s.S v := by
    rw [← Fintype.card_mul_expect, Embeddings.card]; rfl
  rw [mul_assoc (U - t), mul_comm _ (s.flag v).w, mul_assoc (s.flag v).w, ← hS,
    ← sum_localJ, Finset.mul_sum, Finset.mul_sum (a := (s.flag v).w),
    ← Finset.sum_add_distrib]
  refine exists_lift _ w 1 _ front (basisA s v) _ ?_ (basisA_det s v) rfl ?_ front_injective
    (flagH_front s v hu) (fun σ => pred_flag s v σ U t)
  · intro σ
    change (Act.mix s U t v).mat.map (emb σ) = _
    ext (i | i) (j | j) <;> simp [Act.mix, basisA, Matrix.one_apply, apply_ite (emb σ)]
  · exact fun _ i => (Act.mix_h_mem s v ht hu (.inl i)).1

lemma tendsto_toll : Tendsto (fun D : ℕ => toll (-2 * log D) 1) atTop (𝓝 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num)
  have h'' := tendsto_exp_atBot.comp (h'.const_mul_atBot (show (0 : ℝ) < 2 by norm_num))
  simpa [toll, Function.comp_def] using ((h''.const_add 1).log (by simp)).div_const 2

lemma eventually_mix (U t ε : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε := by
  filter_upwards [(tendsto_toll.const_mul
      (finrank ℚ K * ∑ i, flagH s U t v i)).eventually
        (ge_mem_nhds (a := ε) (by simpa using he))] with D hD
  obtain ⟨V, hV⟩ := exists_mix s v U t ht hu (-2 * log D)
  exact ⟨V, hV.trans_le (by gcongr)⟩

end MoveForward

section MoveBackward

variable (s : Input K)

def shearCol (n : ℕ) : Matrix (XCoord s.m) (Fin 2) (𝓞 K) :=
  fromRows 0 ((n - 1 : 𝓞 K) • 1)

variable (n : ℕ) (B : Matrix (Fin 2) (Fin s.m) (𝓞 K))

def backward : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) * cipher s

lemma backward_det : (backward s n B).det = 1 := by
  let R := Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  have h : (fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) : R) =
      (fromBlocks 1 0 (fromCols B 1) 1 : R) * fromBlocks 1 (shearCol s n) 0 1 := by
    simp [fromBlocks_multiply, shearCol, fromCols_mul_fromRows, sub_smul]
  simp [backward, h, cipher_det]

def negativeMove (hn : 0 < n) : Trans s where
  N := n
  pos := hn
  A := fromCols B 1
  mat := backward s n B
  unit := by rw [isUnit_iff_isUnit_det, backward_det]; exact isUnit_one
  row i := by
    funext j
    rw [backward, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
    simp [Matrix.one_apply, -Fintype.sum_sum_type, -Fin.sum_univ_two]

variable (σ : K →+* ℂ)

def sent : Matrix (Fin 2) (Coord s.m) ℂ :=
  ((backward s n B).map (emb σ)).submatrix Sum.inr id

lemma sent_eq :
    sent s n B σ = (n : ℂ) • Y s + fromCols (B.map (emb σ)) 1 * C s σ := by
  rw [sent, backward, Matrix.map_mul, rows_cipher]
  rw [fromBlocks_map, fromBlocks_mul_fromRows, fromCols_map,
    Matrix.map_smulₛₗ _ (emb σ) _ (by simp), map_natCast,
    Matrix.map_one (n := Fin 2) _ (by simp) (by simp), Matrix.smul_mul, Matrix.one_mul]
  exact (add_comm _ _)

lemma sent_pos : (gram (sent s n B σ)).PosDef := by
  rw [sent, gram_rows]
  apply PosDef.submatrix _ Sum.inr_injective
  apply gram_pos
  rw [isUnit_iff_isUnit_det, det_map _ (backward_det s n B)]
  exact isUnit_one

lemma pred_negative (U t : ℝ) (O : Orth back ((backward s n B).map (emb σ))) :
    ∑ i, pureH s (-U) (-t) i * O.len i = (U - t) * vol (sent s n B σ) := by
  have h := O.total
  rw [vol_zero (det_map _ (backward_det s n B) σ), Fintype.sum_sum_type] at h
  rw [sent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
  · simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    linear_combination -U * h
  · rintro i (j | j) hj
    · exact back_lt j i
    · exact (hj ⟨j, rfl⟩).elim

lemma H_star :
    H s (star σ) = (H s σ).map conj := by
  have hL : linear s (star σ) = (linear s σ).map conj := rfl
  have hX : s.Xi (star σ) = (s.Xi σ).map conj := by
    rw [xi_eq, xi_eq, hL, Matrix.map_add _ (by simp),
      Matrix.map_one _ (by simp) (by simp), Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]
  have hI : (s.Xi (star σ))⁻¹ = ((s.Xi σ)⁻¹).map conj := by
    apply Matrix.inv_eq_left_inv
    rw [hX, ← Matrix.map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ)),
      Matrix.map_one _ (by simp) (by simp)]
  rw [H, H, hL, hI, Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]

lemma H_dummy (i j : Fin 2) : H s σ i (.inr j) = 0 := by
  simp [H, Matrix.mul_apply, linear, s.Ldummy]

lemma approx_sent :
    ∃ b : ℕ → Matrix (Fin 2) (Fin s.m) (𝓞 K), ∀ σ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • sent s n (b n) σ) atTop (𝓝 (proj s σ)) := by
  choose x hx using fun i j =>
    ArchApprox.approximate (fun σ => H s σ i (.inl j)) (fun σ => by rw [H_star]; rfl)
  let b (n : ℕ) := Matrix.of (fun i j => x i j n)
  refine ⟨b, fun σ => ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • fromCols ((b n).map (emb σ)) 1)
      atTop (𝓝 (H s σ)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr ?_)
    rintro (j | j)
    · exact hx i j σ
    · simp only [H_dummy, Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]
      have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
      simpa only [zero_mul] using ht.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hc : Continuous (fun M : Matrix _ _ ℂ => Y s + M * C s σ) :=
    continuous_const.add (continuous_id.matrix_mul continuous_const)
  refine ((hc.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, sent_eq, smul_add]
  rw [inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  exact congrArg (Y s + ·) (Matrix.smul_mul ..)

lemma continuousAt_vol {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) : ContinuousAt vol A := by
  have hc : Continuous (fun M : Matrix i j ℂ => ‖(gram M).det‖) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det.norm
  exact (hc.continuousAt.log (norm_ne_zero_iff.mpr h)).div_const _

lemma vol_smul {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    vol (z • A) = vol A + Fintype.card i * log ‖z‖ := by
  rw [vol, gram, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    det_smul, ← gram, norm_mul, norm_pow, norm_mul, norm_star, ← sq,
    log_mul (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))
      (norm_ne_zero_iff.mpr h), log_pow, log_pow, vol]
  push_cast
  ring

lemma exists_sent_le (u ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ B,
      ∑ σ, u * vol (sent s n B σ) ≤
        u * finrank ℚ K * (2 * log n - s.j) + ε := by
  obtain ⟨b, hb⟩ := approx_sent s
  have ht (σ) : Tendsto (fun n : ℕ => vol (sent s n (b n) σ) - 2 * log n)
      atTop (𝓝 (-localJ s σ)) := by
    rw [← vol_proj]
    have hne : (gram (proj s σ)).det ≠ 0 := by
      rw [gram_proj, det_nonsing_inv]
      simp [xi_ne]
    refine ((continuousAt_vol hne).tendsto.comp (hb σ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,
      vol_smul (sent_pos s n (b n) σ).det_pos.ne' _
        (inv_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0))]
    simp [sub_eq_add_neg]
  have hsum := (tendsto_finsetSum Finset.univ (fun σ _ => ht σ)).const_mul u
  obtain ⟨n, hn, hk⟩ := ((eventually_gt_atTop 0).and
    (hsum.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))).exists
  refine ⟨n, hn, b n, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_localJ, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul] at hk
  rw [← Finset.mul_sum]
  linear_combination hk

lemma exists_neg (U t ε : ℝ) (htu : t ≤ U) (he : 0 < ε) :
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U - t) * finrank ℚ K * (2 * log T.N - s.j) + ε := by
  obtain ⟨n, hn, B, hB⟩ := exists_sent_le s (U - t) ε he
  refine ⟨negativeMove s n B hn, fun w => ?_⟩
  have hr (i j) (h : back j < back i) : pureH s (-U) (-t) i ≤ pureH s (-U) (-t) j := by
    rcases i with i | i <;> rcases j with j | j
    · exact le_rfl
    · exact neg_le_neg htu
    · exact (back_lt j i).not_gt h |>.elim
    · exact le_rfl
  obtain ⟨V, hV⟩ := lift_xOnly _ _ w _ _ (backward_det s n B) back_injective hr
    (fun σ => pred_negative s n B σ U t)
  exact ⟨V, hV.trans_le hB⟩

end MoveBackward

end GS

theorem movesAPI (s : Input K) : MovesAPI s where
  pure U t _ := GS.exists_pure s U t
  mix U t v := GS.eventually_mix s v U t
  neg U t ε _ := GS.exists_neg s U t ε

end OAI.NumberTheory.Beal.Calibration

end
end
