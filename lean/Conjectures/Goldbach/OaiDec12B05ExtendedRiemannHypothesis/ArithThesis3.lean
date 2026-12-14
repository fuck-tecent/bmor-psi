import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Ramification
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SharedWave
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.HolomorphicIntegral
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.DedekindZeta
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithCFT2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPrime

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Arith/Thesis/Standard.lean -/
section

/- # Standard test tensors and gamma factors

See also `Shared.Wave` for the wave computations. -/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Place.Infinity

variable {w : InfinitePlace K}

/- Pullback of a real Hermite wave to the local field. -/
def wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x : (inf w).Completion) : ℂ :=
  Wave.G k y (equivReal hw x)

lemma test_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) :
    (inf w).Test (wave hw k y) := by
  obtain ⟨g,hg⟩ := Wave.G_schwartz k y
  exact (test_iff_real hw _).mpr ⟨g,funext fun _ => (hg _).symm⟩

lemma fourier_wave (hw : w.IsReal) (k : ℕ) (y : ℝ) (x) :
    (inf w).fourier (wave hw k y) x =
      ((y : ℂ) - Complex.I * equivReal hw x)^k *
        ((Wave.gaussian (equivReal hw x) : ℂ) * (Wave.gaussian y : ℂ)) := by
  rw [show wave hw k y = (fun z => (Wave.G k y (equivReal hw z) : ℂ)) by rfl,
    fourier_real hw (fun z => (Wave.G k y z : ℂ))]
  dsimp only
  rw [Real.fourier_real_eq_integral_exp_smul, ← Wave.G_fourier]
  congr 1
  funext t
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast; ring

lemma fourier_wave_small (hw : w.IsReal) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    (inf w).fourier (wave hw k 0) = fun x => (-Complex.I)^k * wave hw k 0 x := by
  funext x
  rw [fourier_wave]
  rcases hk with rfl|rfl
  · simp [wave,Wave.G,Wave.H_zero]
  · simp [wave,Wave.G,Wave.H_one,mul_assoc]

end Place.Infinity

namespace CFT.Hecke
open Thesis Place Infinity

variable (ψ : Hecke K)

lemma localZeta_wave {w : InfinitePlace K} (hw : w.IsReal) (k : ℕ)
    (hk : ψ.parity w = (-1)^k) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (wave hw k 0) s = Wave.J k s :=
  (ψ.localZeta_real hw k hk (fun x => Wave.G k 0 x) s).trans (Wave.G_mellin k hs).2

/- 0 or 1 at each infinite place. -/
def parityBit (w : InfinitePlace K) : ℕ :=
  if ψ.parity w = 1 then 0 else 1

lemma parityBit_small (w : InfinitePlace K) :
    ψ.parityBit w = 0 ∨ ψ.parityBit w = 1 := by
  unfold parityBit; split <;> simp

lemma parity_eq_bit (w : InfinitePlace K) : ψ.parity w = (-1)^(ψ.parityBit w) := by
  unfold parityBit; split
  · simpa
  · next h => simpa using (ψ.parity_eq_or w).resolve_left h

lemma parityBit_inv (w : InfinitePlace K) : ψ⁻¹.parityBit w = ψ.parityBit w := by
  simp [parityBit, parity]
  rfl

lemma parityBit_one (w : InfinitePlace K) : (1 : Hecke K).parityBit w = 0 := by
  simp [parityBit, parity]

/- Standard test giving L. -/
def standard : Tests K
  | .inf w =>
    if h : w.IsReal then wave h (ψ.parityBit w) 0
    else fun x => Real.exp (-(2*Real.pi) * ‖x‖^2)
  | .fin w =>
    if ψ.Unramified w then (fin w).basic
    else CFT.Char.unitTest (fin w) ((ψ.component (fin w))⁻¹)

lemma standard_real {w : InfinitePlace K} (hw : w.IsReal) :
    ψ.standard (inf w) = wave hw (ψ.parityBit w) 0 := by
  rw [standard,dite_eq_left hw]

lemma standard_complex {w : InfinitePlace K} (hw : w.IsComplex) :
    ψ.standard (inf w) =
      fun x => (Real.exp (-(2*Real.pi) * ‖equivComplex hw x‖^2) : ℂ) := by
  rw [standard,dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr hw)]
  simp

lemma test_standard : Thesis.Test ψ.standard where
  each v := by
    cases v with
    | inf w =>
      rcases w.isReal_or_isComplex with hw|hw
      · rw [standard_real _ hw]; exact test_wave ..
      · rw [standard_complex _ hw,test_iff_complex hw]
        exact ⟨Wave.schwartz ℂ (show 0 < 2*Real.pi by positivity),rfl⟩
    | fin w =>
      rw [standard]
      split
      · exact test_basic _
      · exact CFT.Char.test_unitTest ..
  basic := eventually_iff_fin.mpr (ψ.eventually_unramified.mono fun w h => by rw [standard,ite_eq_left h])

lemma localZeta_standard_fin (w : FinPlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (fin w) (ψ.standard (fin w)) s = (ψ.eulerDen w s)⁻¹ := by
  rw [standard]
  split
  · next h => exact ψ.localZeta_basic w h hs
  · next h => simp [localZeta_unitTest,eulerDen,euler,h]

/- Gamma factor, with constant from our complex multiplicative measure. -/
def gammaFactor (w : InfinitePlace K) (s : ℂ) : ℂ :=
  if w.IsReal then Complex.Gammaℝ (s + ψ.parityBit w)
  else Real.pi * Complex.Gammaℂ s

lemma localZeta_standard_inf (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta (inf w) (ψ.standard (inf w)) s = ψ.gammaFactor w s := by
  rw [gammaFactor]
  split
  · next hw =>
    rw [standard_real _ hw,localZeta_wave _ hw _ (ψ.parity_eq_bit w) hs]
    rcases ψ.parityBit_small w with h|h <;> simp [h,Wave.J_zero,Wave.J_one]
  · next hw =>
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [standard_complex _ hc]
    exact (ψ.localZeta_complex hc (fun z => Real.exp (-(2*Real.pi) * ‖z‖^2)) s).trans
      (Wave.complex_mellin hs)

lemma gammaFactor_ne (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ψ.gammaFactor w s ≠ 0 := by
  unfold gammaFactor
  split
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re,Complex.natCast_re]; positivity)
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs)
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)))

lemma differentiable_gammaFactor_inv (w : InfinitePlace K) :
    Differentiable ℂ (fun s => (ψ.gammaFactor w s)⁻¹) := by
  have h := Complex.differentiable_Gammaℝ_inv
  unfold gammaFactor
  split
  · exact h.comp (differentiable_id.add_const _)
  · simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    exact (differentiable_const _).mul (h.mul (h.comp (differentiable_id.add_const _)))

/- Reciprocal archimedean factor. -/
def invArch (s : ℂ) : ℂ :=
  ∏ w, (ψ.gammaFactor w s)⁻¹

lemma analyticAt_invArch (s : ℂ) : AnalyticAt ℂ ψ.invArch s :=
  (Differentiable.fun_finsetProd (fun w _ => ψ.differentiable_gammaFactor_inv w)).analyticAt _

lemma invArch_ne {s : ℂ} (hs : 0 < s.re) : ψ.invArch s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero (ψ.gammaFactor_ne w hs)

lemma invArch_one_zero : (1 : Hecke K).invArch 0 = 0 := by
  have h : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0,by simp⟩
  let w := Classical.arbitrary (InfinitePlace K)
  unfold invArch
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  unfold gammaFactor
  split
  · simp [parityBit_one,h]
  · simp [← Complex.Gammaℝ_mul_Gammaℝ_add_one,h]

lemma invArch_ne_int [IsTotallyReal K] (n : ℤ)
    (h : ∀ w, ψ.parity w = (-1)^(1-n)) : ψ.invArch n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  rw [gammaFactor, ite_eq_left (IsTotallyReal.isReal w)]
  intro he
  obtain ⟨m,hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  have hm' : n + ψ.parityBit w = -(2*m : ℤ) := by exact_mod_cast hm
  specialize h w
  rw [ψ.parity_eq_bit w,
    show 1-n = 1 + (ψ.parityBit w : ℤ) + 2*m by omega,
    zpow_add₀ (by simp), zpow_mul, zpow_ofNat, neg_one_sq,
    one_zpow, mul_one, zpow_add₀ (by simp), zpow_one,zpow_natCast] at h
  exact (show (-1 : qbar) ≠ 1 by norm_num) ((mul_eq_right₀ (by simp)).mp h.symm)

lemma standard_product {s L Z : ℂ} (hs : 0 < s.re)
    (hL : HasProd (fun w => (ψ.eulerDen w s)⁻¹) L)
    (hZ : HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z) :
    ψ.invArch s * Z = L := by
  have hf : HasProd (fun w => ψ.localZeta (fin w) (ψ.standard (fin w)) s) L := by
    simpa only [localZeta_standard_fin _ _ hs]
  rw [hZ.unique (hasProd_places _ hf), ← mul_assoc, invArch]
  simp_rw [localZeta_standard_inf _ _ hs, ← Finset.prod_mul_distrib,
    inv_mul_cancel₀ (ψ.gammaFactor_ne _ hs)]
  simp

private lemma hat_ratio [IsTotallyReal K] (v : Place K) :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ s : ℂ, 0 < s.re →
        ψ.localZeta v (hat ψ⁻¹.standard v) s =
          ψ.localZeta v (ψ.standard v) s * F s := by
  cases v with
  | fin w =>
    obtain ⟨F,ha,h⟩ := ψ.exists_localZeta_num (ψ⁻¹.test_standard.hat.each (fin w))
    refine ⟨F,ha,fun s hs => ?_⟩
    rw [localZeta_standard_fin _ _ hs,h s hs,mul_comm]
  | inf w =>
    refine ⟨fun _ => (-Complex.I)^(ψ.parityBit w), fun _ => analyticAt_const, fun s _ => ?_⟩
    have hw := IsTotallyReal.isReal w
    rw [hat, standard_real _ hw, standard_real _ hw, parityBit_inv,
      fourier_wave_small hw (ψ.parityBit_small w), localZeta_mul, mul_comm]

/- The right half-plane product for the dual test is that for the standard test
times an entire function. -/
lemma dual_product [IsTotallyReal K] :
    ∃ F : ℂ → ℂ, (∀ s, AnalyticAt ℂ F s) ∧
      ∀ (s Z Z' : ℂ), 0 < s.re →
        HasProd (fun v => ψ.localZeta v (ψ.standard v) s) Z →
        HasProd (fun v => ψ.localZeta v (hat ψ⁻¹.standard v) s) Z' →
        Z' = Z * F s := by
  choose F ha h using ψ.hat_ratio
  have he : ∀ᶠ v in cofinite, hat ψ⁻¹.standard v = ψ.standard v := by
    filter_upwards [ψ⁻¹.test_standard.hat.basic, ψ.test_standard.basic] with v hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S,hS⟩ := outside_finset he
  refine ⟨fun s => ∏ v ∈ S, F v s, ?_, fun s Z Z' hs hZ hZ' => ?_⟩
  · intro s
    exact Finset.analyticAt_fun_prod _ (fun v _ => ha v s)
  have hP : HasProd (fun v => if v ∈ S then F v s else 1) (∏ v ∈ S, F v s) := by
    have eq : (∏ v ∈ S, if v ∈ S then F v s else 1) = ∏ v ∈ S, F v s :=
      Finset.prod_congr rfl fun _ hv => ite_eq_left hv
    rw [← eq]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => ite_eq_right hv)
  apply hZ'.unique
  convert! hZ.mul hP using 1
  funext v
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, h v s hs]
  · rw [ite_eq_right hv, mul_one, hS v hv]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Thesis/Growth.lean -/
section

/- # Adelic growth and summability -/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

lemma Thesis.multipliable_of_bound (a : Place K → ℝ) {s : ℝ} (hs : 1 < s)
    (h : ∀ᶠ v : FinPlace K in cofinite, 1 ≤ a (.fin v) ∧
      a (.fin v) ≤ (1 - (v.asIdeal.absNorm : ℝ) ^ (-s))⁻¹) :
    Multipliable a := by
  have ha : Summable (fun v => a (.fin v) - 1) := by
    have hh := FinPlace.summable_absNorm K hs
    refine (hh.mul_left 2).of_norm_bounded_eventually ?_
    filter_upwards [h, hh.tendsto_cofinite_zero.eventually
      (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with v ⟨hv,hv'⟩ hx
    let x := (v.asIdeal.absNorm : ℝ) ^ (-s)
    have hx0 : 0 ≤ x := by unfold x; positivity
    change x ≤ 1/2 at hx
    have hi : (1-x)⁻¹ ≤ 1+2*x := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv)]
    exact sub_le_iff_le_add.mpr (hv'.trans (hi.trans (add_comm _ _).le))
  have hm : Multipliable (fun v => a (.fin v)) := by
    simpa only [add_sub_cancel, add_sub_cancel_right] using Real.multipliable_one_add_of_summable ha
  exact (Thesis.hasProd_places a hm.hasProd).multipliable

namespace Adele

open Place

def decay (x : Adele K) : ℝ := (x.height ^ 3)⁻¹

lemma decay_nonneg (x : Adele K) : 0 ≤ x.decay :=
  inv_nonneg.mpr (pow_nonneg x.height_pos.le _)

lemma tensor_invCube (x : Adele K) :
    ∏ᶠ v : Place K, v.invCube (x v) = x.decay := by
  simp_rw [invCube]
  rw [finprod_inv_distrib, ← finprod_pow x.finite_height]
  rfl

lemma integrable_decay : Integrable decay (dx K) := by
  rw [show decay = _ from funext (fun x : Adele K => (tensor_invCube x).symm)]
  refine ((projective K).integral _ integrable_invCube ?_ ?_).1
  · filter_upwards [eventually_not_isInf] with v hv x hx
    exact v.invCube_small _ ((v.mem_subring _).mp hx hv)
  have hm v x := Real.norm_of_nonneg (invCube_nonneg (K := K) v x)
  simp_rw [hm]
  refine Thesis.multipliable_of_bound _ (show (1:ℝ) < 2 by norm_num) ?_
  filter_upwards [eventually_iff_fin.mp eventually_dx_subring] with w hw
  refine ⟨?_, invCube_bound_fin w hw⟩
  let v := Place.fin w
  have hi : (∫ x in (v.subring : Set _), v.invCube x ∂v.dx) =
      ∫ _ in (v.subring : Set _), (1:ℝ) ∂v.dx :=
    setIntegral_congr_fun v.isOpen_subring.measurableSet (fun _ hx => v.invCube_small _ hx)
  rw [setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, one_smul] at hi
  exact hi.ge.trans (setIntegral_le_integral v.integrable_invCube (.of_forall v.invCube_nonneg))

lemma height_mul (x y : Adele K) : (x*y).height ≤ x.height * y.height := by
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine finprod_le_finprod₀ (x*y).finite_height (by intro; positivity)
    (x.finite_height.mul y.finite_height) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..)
  · change v.moduleCharacter (x v * y v) ≤ _
    rw [map_mul]
    exact mul_le_mul (le_max_right ..) (le_max_right ..) (v.moduleCharacter_nonneg _) (by positivity)

lemma height_neg (x : Adele K) : (-x).height = x.height := by
  simp [height, moduleCharacter_def]

variable (K) in
lemma height_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).height ≤ C * (x.height * y.height) := by
  let c (v : Place K) := if v.IsInf then (2:ℝ) else 1
  let d (v : Place K) := c v ^ v.deg
  have hc v : 1 ≤ c v := by unfold c; split <;> norm_num
  have hd v : 1 ≤ d v := one_le_pow₀ (hc v)
  have he : Function.HasFiniteMulSupport d := show ∀ᶠ v in cofinite, d v = 1 by
    filter_upwards [eventually_not_isInf] with v hv
    simp [d, c, hv]
  refine ⟨_, finprod_nonneg (fun v => zero_le_one.trans (hd v)), fun x y => ?_⟩
  unfold height
  rw [← finprod_mul_distrib x.finite_height y.finite_height]
  refine le_trans ?_ (finprod_mul_distrib he (x.finite_height.mul y.finite_height)).le
  refine finprod_le_finprod₀ (x+y).finite_height (by intro; positivity)
    (he.mul (x.finite_height.mul y.finite_height)) fun v => max_le ?_ ?_
  · exact one_le_mul_of_one_le_of_one_le (hd v)
      (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
  have h : ‖x v + y v‖ ≤ c v * max ‖x v‖ ‖y v‖ := by
    unfold c
    split
    · rw [two_mul]
      exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
    · rename_i hv
      rw [one_mul]
      have := v.isUltrametricDist hv
      exact IsUltrametricDist.norm_add_le_max _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h v.deg).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hd v))
  rcases max_choice ‖x v‖ ‖y v‖ with h'|h' <;> rw [h']
  · exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  · exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))

variable (K) in
lemma decay_add_bound : ∃ C ≥ 0, ∀ x y : Adele K,
    (x+y).decay ≤ (C * y.height)^3 * x.decay := by
  obtain ⟨C, hC, h⟩ := height_add_bound K
  refine ⟨C, hC, fun x y => ?_⟩
  have hh := h (-y) (x+y)
  rw [show -y+(x+y) = x by abel, height_neg, ← mul_assoc] at hh
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (pow_pos (x+y).height_pos _) (pow_pos x.height_pos _), one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ x.height_pos.le hh _

variable (K) in
lemma summable_decay :
    Summable (fun x : K => decay (algebraMap K (Adele K) x)) := by
  obtain ⟨s, hs, -⟩ := exists_domain K
  have : NeZero ((dx K).restrict s) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact hs.measure_ne_zero (NeZero.ne _)⟩
  obtain ⟨y, hy⟩ := (Thesis.unfold_periodize_add hs (principalEquiv K) integrable_decay).2.2.2.exists
  obtain ⟨C, -, h⟩ := decay_add_bound K
  refine .of_nonneg_of_le (fun _ => decay_nonneg _) ?_
    (hy.of_norm.mul_left ((C * (-y).height)^3))
  intro x
  have hh := h (algebraMap K (Adele K) x + y) (-y)
  rw [add_neg_cancel_right] at hh
  exact hh

end Adele
namespace Thesis

variable {f : Tests K}

lemma Test.height_bound (hf : Test f) (n : ℕ) :
    ∃ C ≥ 0, ∀ x : Adele K, x.height^n * ‖tensor f x‖ ≤ C := by
  choose C hc hb using fun v => (hf.each v).decay n
  let D (v : Place K) := if f v = v.basic then 1 else C v
  have hd v : 0 ≤ D v := by unfold D; split; exact zero_le_one; exact (hc v).le
  have he : Function.HasFiniteMulSupport D :=
    show ∀ᶠ v in cofinite, D v = 1 from hf.basic.mono fun v hv => ite_eq_left hv
  refine ⟨_, finprod_nonneg hd, fun x => ?_⟩
  have hn : Function.HasFiniteMulSupport (fun v => ‖f v (x v)‖) := by
    have hh : ∀ᶠ v in cofinite, f v (x v) = 1 := hf.finite x
    exact show ∀ᶠ v in cofinite, ‖f v (x v)‖ = 1 from hh.mono fun _ h => by rw [h, norm_one]
  rw [Adele.height, finprod_pow x.finite_height,
    show ‖tensor f x‖ = _ from map_finprod normHom (hf.finite x)]
  refine (finprod_mul_distrib (x.finite_height.pow n) hn).symm.le.trans ?_
  refine finprod_le_finprod₀ ((x.finite_height.pow n).mul hn)
    (by intro; simp only [Pi.pow_apply]; positivity) he (fun v => ?_)
  simp only [Pi.pow_apply, D]
  split
  · next h => rw [h]; apply Place.basic_decay
  exact hb _ _

lemma Test.decay (hf : Test f) :
    ∃ C ≥ 0, ∀ x : Adele K, ‖tensor f x‖ ≤ C * x.decay := by
  obtain ⟨C, hc, h⟩ := hf.height_bound 3
  refine ⟨C, hc, fun x => ?_⟩
  rw [Adele.decay, ← div_eq_mul_inv, le_div_iff₀' (pow_pos x.height_pos _)]
  exact h x

lemma Test.summable (hf : Test f) :
    Summable (fun x : K => tensor f (algebraMap K (Adele K) x)) := by
  obtain ⟨C, -, h⟩ := hf.decay
  exact ((Adele.summable_decay K).mul_left C).of_norm_bounded fun x => h _

lemma Test.period_continuous (hf : Test f) :
    Continuous (fun y : Adele K => ∑' x : K, tensor f (algebraMap K (Adele K) x + y)) := by
  obtain ⟨C, hc, h⟩ := hf.decay
  obtain ⟨D, hd, ha⟩ := Adele.decay_add_bound K
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨M, hm⟩ := exists_gt y.height
  refine (continuousOn_tsum
    (fun x => (hf.continuous.comp (continuous_const.add continuous_id)).continuousOn)
    (((Adele.summable_decay K).mul_left ((D * M)^3)).mul_left C)
    ?_).continuousAt (Adele.continuous_height.continuousAt.preimage_mem_nhds (ge_mem_nhds hm))
  intro x z hz
  refine (h _).trans (mul_le_mul_of_nonneg_left ((ha _ _).trans ?_) hc)
  gcongr
  · exact Adele.decay_nonneg _
  · exact mul_nonneg hd z.height_pos.le
  · exact hz

end Thesis
end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Thesis/Poisson.lean -/
section

/- # Adelic Poisson summation -/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Thesis

lemma global_fourier {f : Tests K} (hf : Test f) (x : Adele K) :
    Integrable (fun y => tensor f y * Adele.psi (-(x*y))) (Adele.dx K) ∧
    (∫ y, tensor f y * Adele.psi (-(x*y)) ∂Adele.dx K) = tensor (hat f) x := by
  let g : Tests K := fun v y => f v y * v.psi (-(x v * y))
  have he : (fun y => tensor f y * Adele.psi (-(x*y))) = tensor g := by
    funext y
    exact (finprod_mul_distrib (hf.finite y) (Adele.finite_psi (-(x*y)))).symm
  have hi v : Integrable (g v) v.dx := by
    refine (hf.each v).integrable.mono ?_ ?_
    · exact ((hf.each v).continuous.mul
        (v.continuous_psi.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    · simp [g]
  obtain ⟨h,h',-⟩ := (Adele.projective K).integral_basic g hi (by
    filter_upwards [Place.eventually_dx_subring, hf.basic, x.eventually_mem,
      Place.eventually_not_isInf, Adele.eventually_psi] with v hv hb hx hv' hp
    refine ⟨v.isOpen_subring.measurableSet, hv, ?_⟩
    funext y
    by_cases hy : y ∈ v.subring
    · rw [indicator_of_mem hy]
      unfold g
      rw [hb, v.basic_eq_one _ ((v.mem_subring _).mp hy hv'),
        hp _ (neg_mem (mul_mem hx hy)), one_mul]
    have : ¬ ‖y‖ ≤ 1 := fun h => hy ((v.mem_subring _).mpr fun _ => h)
    simp [g, hb, Place.basic, this, indicator_of_notMem hy])
  rw [he]
  exact ⟨h, h'⟩

lemma psi_nondegenerate (a : K) (ha : a ≠ 0) :
    ∃ x, Adele.psi (algebraMap K (Adele K) a * x) ≠ 1 := by
  by_contra! h
  let v : InfinitePlace K := Classical.ofNonempty
  let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
  let x := Adele.single (.inf v) 1
  obtain ⟨z, hz⟩ := Adele.psi_separates x (by
    intro b
    simpa only [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul] using
      h (algebraMap K (Adele K) a⁻¹ * x * algebraMap K (Adele K) b))
  have hv := congrArg (fun y : Adele K => y (.inf v)) hz
  have hw := congrArg (fun y : Adele K => y (.fin w)) hz
  simp [x, Adele.single_ne] at hw
  simp [x, hw] at hv

def traceSum (f : Tests K) : ℂ := ∑' x : K, tensor f (algebraMap K (Adele K) x)

lemma traceSum_hat {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (Adele.principal K) s (Adele.dx K))
    (hvol : Adele.dx K s ≠ ⊤) {f : Tests K} (hf : Test f) :
    traceSum (hat f) = ((Adele.dx K).real s : ℂ) * traceSum f := by
  let D := algebraMap K (Adele K)
  let χ (i : K) : AddChar (Adele K) ℂ :=
    { toFun := fun x => Adele.psi (D i * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [mul_add, AddChar.map_add_eq_mul] }
  let P (y : Adele K) := ∑' x : K, tensor f (D x + y)
  have hp : P 0 = traceSum f := by simp [P, D, traceSum]
  rw [← hp]
  have := Adele.compact_quotient K
  have hχ (i : K) (x : Adele.principal K) : χ i x = 1 := by
    obtain ⟨_, a, rfl⟩ := x
    change Adele.psi (D i * D a) = _
    rw [← map_mul]
    exact Adele.psi_diag _
  refine quotient_series hs hvol χ (fun _ => Adele.continuous_psi.comp
    (continuous_const.mul continuous_id)) ?_ ?_ (fun _ _ => Adele.norm_psi _) hχ ?_
    psi_nondegenerate P hf.period_continuous ?_ _ hf.hat.summable ?_
  · intro x
    change Adele.psi (D 0 * x) = _
    simp
  · intro i j x
    change Adele.psi (D (i+j) * x) = _
    rw [map_add, add_mul, AddChar.map_add_eq_mul]; rfl
  · exact fun x hx => Adele.psi_separates x fun a => by rw [mul_comm]; exact hx a
  · rintro ⟨_, x, rfl⟩ y
    change P (D x + y) = _
    simp_rw [P, ← add_assoc, ← map_add]
    exact (Equiv.addRight x).tsum_eq (fun t => tensor f (D t + y))
  intro i
  let g (y) := tensor f y * χ (-i) y
  have he : g = (fun y => tensor f y * Adele.psi (-(D i * y))) := by
    funext y
    change _ * Adele.psi (D (-i) * y) = _
    rw [map_neg, neg_mul]
  have hi : Integrable g (Adele.dx K) := he.symm ▸ (global_fourier hf (D i)).1
  have eq : (fun y => P y * χ (-i) y) =
      fun y => ∑' x : K, g (Adele.principalEquiv K x +ᵥ y) := by
    funext y
    unfold P
    rw [← tsum_mul_right]
    refine tsum_congr fun x => ?_
    change _ = tensor f (D x + y) * χ (-i) ((Adele.principalEquiv K x).val + y)
    rw [AddChar.map_add_eq_mul, hχ, one_mul]
  rw [eq, (unfold_periodize_add hs (Adele.principalEquiv K) hi).2.1, he]
  exact (global_fourier hf _).2

lemma traceSum_double_hat {f : Tests K} (hf : Test f) :
    traceSum (hat (hat f)) = traceSum f := by
  unfold traceSum
  simp_rw [tensor_hat_hat hf, ← map_neg]
  exact (Equiv.neg K).tsum_eq (fun x => tensor f (algebraMap _ _ x))

lemma poisson {f : Tests K} (hf : Test f) : traceSum f = traceSum (hat f) := by
  obtain ⟨s, hs, hv⟩ := Adele.exists_domain K
  have h2 := traceSum_hat hs hv hf.hat
  rw [traceSum_double_hat hf] at h2
  have r : 1 + ((Adele.dx K).real s : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + (Adele.dx K).real s by positivity).ne'
  apply mul_left_cancel₀ r
  rw [add_mul, add_mul, one_mul, one_mul, ← h2, ← traceSum_hat hs hv hf, add_comm]

lemma poisson_theta {f : Tests K} (hf : Test f) (t : Idele K) :
    theta f t = (Idele.moduleCharacter t : ℂ)⁻¹ * theta (hat f) t⁻¹ := by
  change traceSum (dilate f t) = _
  rw [poisson (hf.dilate t)]
  simp_rw [traceSum, tensor_hat_dilate hf, tsum_mul_left, theta]

end Thesis
end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Thesis/Zeta.lean -/
section

/- # Tate zeta for pure tensors -/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

open CFT Idele

/- Theta omitting the zero term. -/
def thetaStar (f : Tests K) : Idele K → ℂ :=
  periodize (fun t => tensor f (toAdele t))

lemma periodic_thetaStar (f : Tests K) : Periodic (thetaStar f) := by
  intro t x
  unfold thetaStar periodize
  simp_rw [mul_assoc, ← map_mul]
  exact (Equiv.mulLeft x).tsum_eq (fun y => tensor f (toAdele (t * diag y)))

variable {f : Tests K}

lemma Test.thetaStar_add (hf : Test f) (t : Idele K) :
    thetaStar f t + tensor f 0 = theta f t := by
  have hs : Summable (fun x : K => tensor f (toAdele t * algebraMap K (Adele K) x)) :=
    (hf.dilate t).summable
  rw [theta, hs.tsum_eq_add_tsum_ite 0, ← Units.val_injective.tsum_eq,
    map_zero, mul_zero, add_comm]
  · simp [thetaStar, periodize]
  intro x hx
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx (ite_eq_left rfl)
  exact ⟨Units.mk0 x hx', rfl⟩

lemma Test.thetaStar_pair (hf : Test f) :
    Tate.Pair (thetaStar f) (thetaStar (Thesis.hat f)) (tensor f 0) (tensor (Thesis.hat f) 0) := by
  intro t
  rw [hf.thetaStar_add, hf.hat.thetaStar_add]
  exact poisson_theta hf t

variable (ψ : Hecke K)

lemma Test.unfolded (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    Integrable (Tate.twist (thetaStar f) ψ s) (classSlice K) ∧
    HasProd (fun v => ψ.localZeta v (f v) s) (Tate.zeta (thetaStar f) ψ s) := by
  let g (v : Place K) (x : v.Completionˣ) := f v x * ψ.localTwist v s x
  have he : Tate.twist (thetaStar f) ψ s = periodize (tensorMul g) := by
    have eq (t) : tensorMul g t = tensor f (toAdele t) * ψ.zetaTwist s t := by
      rw [ψ.prod_localTwist]
      exact finprod_mul_distrib (hf.finite (toAdele t)) (ψ.finite_localTwist ..)
    funext t
    unfold Tate.twist thetaStar periodize
    simp_rw [eq, map_mul (ψ.zetaTwist s), Hecke.zetaTwist_diag, mul_one, tsum_mul_right]
  have hc : ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subgroup, g v x = 1 := by
    filter_upwards [hf.eventually_one, ψ.eventually_localTwist] with v hv hu x hx
    unfold g
    rw [hu x hx, mul_one]
    exact hv x ((v.mem_subgroup_subring x).mp hx).1
  have hs' := zero_lt_one.trans hs
  have hm : Multipliable (fun v => ∫ x, ‖g v x‖ ∂v.dmul) := by
    apply multipliable_of_bound _ hs
    filter_upwards [Place.eventually_iff_fin.mp hf.basic] with w hw
    simp only [g, hw, ψ.integral_norm_basic w hs']
    have hq : 1 < (w.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
    exact ⟨(one_le_inv_iff₀.mpr ⟨sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs')),
      sub_le_self _ (by positivity)⟩), le_rfl⟩
  obtain ⟨hi, hp, -⟩ := (projective K).integral g
    (fun v => ψ.localZeta_integrable (hf.each v) hs') hc hm
  obtain ⟨hi', he', -⟩ := periodize_unfold (f := tensorMul g) hi
  rw [Tate.zeta, he, he']
  exact ⟨hi', hp⟩

lemma Test.regular (hf : Test f) : Tate.Regular (thetaStar f) :=
  ⟨periodic_thetaStar _, fun _ _ hs => (hf.unfolded _ hs).1⟩

lemma Test.zetaPair (hf : Test f) : Tate.ZetaPair (thetaStar f) (thetaStar (Thesis.hat f)) :=
  ⟨hf.regular, hf.hat.regular, _, _, hf.thetaStar_pair⟩

lemma thetaZeta_hasProd (hf : Test f) (h₀ : tensor f 0 = 0)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (ψ.thetaZeta f s) := by
  simp_rw [Hecke.thetaZeta, ← hf.thetaStar_add, h₀, add_zero]
  exact (hf.unfolded ψ hs).2

lemma thetaZeta_centered (hf : Test f) (h₀ : tensor f 0 = 0) (h₁ : tensor (hat f) 0 = 0) (s) :
    Integrable (fun t => theta f t * ψ.zetaTwist s t) (Idele.classSlice K) ∧
    AnalyticAt ℂ (ψ.thetaZeta f) s := by
  have hp := hf.thetaStar_pair
  rw [h₀, h₁] at hp
  unfold Hecke.thetaZeta
  simp_rw [← hf.thetaStar_add, h₀, add_zero]
  exact ⟨hp.center_integrable ψ hf.regular hf.hat.regular s,
    hp.center_analytic ψ hf.regular hf.hat.regular s⟩

/- The meromorphic zeta integral. -/
def Z (f : Tests K) (ψ : Hecke K) : ℂ → ℂ :=
  Tate.completed (thetaStar f) ψ

lemma Z_nf (f : Tests K) (ψ : Hecke K) : MeromorphicNFOn (Z f ψ) univ :=
  Tate.completed_nf ..

lemma Test.Z_analytic (hf : Test f) (s : ℂ) (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (Z f ψ) s :=
  hf.zetaPair.completed_analytic ψ s hs

lemma Test.Z_order (hf : Test f) {s : ℂ} (hs : s = 0 ∨ s = 1) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (Z f 1) s :=
  hf.zetaPair.completed_order hs

lemma Test.Z_hasProd (hf : Test f) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => ψ.localZeta v (f v) s) (Z f ψ s) := by
  rw [Z, hf.zetaPair.completed_eq ψ hs]
  exact (hf.unfolded ψ hs).2

lemma Test.Z_fe (hf : Test f) (s : ℂ) :
    Z f ψ s = Z (Thesis.hat f) ψ⁻¹ (1-s) :=
  hf.zetaPair.completed_fe ψ s

end OAI.NumberTheory.Transcendence.Arith.Thesis

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Thesis/Continuation.lean -/
section

/- # Continuation of Hecke L-functions -/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis

variable (ψ : Hecke K)

private lemma euler_exists {s : ℂ} (hs : 1 < s.re) :
    ∃ l : ℂ, l ≠ 0 ∧ HasProd (fun w => (ψ.eulerDen w s)⁻¹) l := by
  let f (w : FinPlace K) := -((ψ.euler w : ℂ) * (w.asIdeal.absNorm : ℂ) ^ (-s))
  have hf : Summable (fun w => ‖f w‖) :=
    (FinPlace.summable_absNorm K hs).of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => by
      rw [show ‖f w‖ = _ from norm_neg _]
      apply norm_euler_term_le)
  have hm := multipliable_one_add_of_summable hf
  have hn := tprod_one_add_ne_zero_of_summable (fun w => ψ.den_ne w (by linarith : s.re ≠ 0)) hf
  refine ⟨_, inv_ne_zero hn, ?_⟩
  unfold HasProd
  simp_rw [Finset.prod_inv_distrib]
  exact Tendsto.inv₀ hm.hasProd hn

lemma IsL.canonical {ψ : Hecke K} {S} {f} (hf : ψ.IsL S f) : ψ.L S = f := by
  have he : ∃ g, ψ.IsL S g := ⟨f,hf⟩
  rw [L, dite_eq_left he]
  refine meroNF_ext (x := 2) he.choose_spec.nf hf.nf ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
  exact (he.choose_spec.euler s hs).unique (hf.euler s hs)

private lemma isL_empty_and_eq :
    ψ.IsL ∅ (ψ.L ∅) ∧
    ∀ s, ψ.L ∅ =ᶠ[𝓝[≠] s] ψ.invArch * Z ψ.standard ψ := by
  let f := ψ.invArch * Z ψ.standard ψ
  let g := toMeromorphicNFOn f univ
  have hf : MeromorphicOn f univ :=
    fun s hs => (ψ.analyticAt_invArch s).meromorphicAt.mul
      ((Z_nf ..) hs).meromorphicAt
  have hg : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn ..
  have he (s) : g =ᶠ[𝓝[≠] s] f :=
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ _)
  have hL : ψ.IsL ∅ g := by
    refine ⟨hg,fun s hs => ?_⟩
    have hs' := zero_lt_one.trans hs
    have hf' : MeromorphicNFAt f s := (meromorphicNFAt_mul_iff_right
      (ψ.analyticAt_invArch s) (ψ.invArch_ne hs')).mpr (Z_nf _ ψ (mem_univ s))
    obtain ⟨l,-,hl⟩ := ψ.euler_exists hs
    have e : f s = l := ψ.standard_product hs' hl (ψ.test_standard.Z_hasProd ψ hs)
    rw [mero_eval (hg (mem_univ s)) hf' (he s), e]
    simpa using hl
  rw [hL.canonical]
  exact ⟨hL,he⟩

lemma L_empty_order (s) :
    meromorphicOrderAt (ψ.L ∅) s =
      meromorphicOrderAt ψ.invArch s + meromorphicOrderAt (Z ψ.standard ψ) s :=
  (meromorphicOrderAt_congr (ψ.isL_empty_and_eq.2 s)).trans
    (meromorphicOrderAt_mul (ψ.analyticAt_invArch s).meromorphicAt
      (Z_nf _ ψ (mem_univ s)).meromorphicAt)

lemma L_eq_arch_mul_Z {s} (h : ψ.invArch s ≠ 0) :
    ψ.L ∅ s = ψ.invArch s * Z ψ.standard ψ s :=
  mero_eval (ψ.isL_empty_and_eq.1.nf (mem_univ s))
    ((meromorphicNFAt_mul_iff_right (ψ.analyticAt_invArch s) h).mpr
      (Z_nf _ ψ (mem_univ s))) (ψ.isL_empty_and_eq.2 s)

lemma wtInt_step {k : ℤ} {a : WithTop ℤ} (h : k < a) : ((k + 1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a
  · exact le_top
  · exact WithTop.coe_le_coe.mpr (Int.add_one_le_iff.mpr (WithTop.coe_lt_coe.mp h))

private lemma L_empty_analytic (s : ℂ) (h : ψ = 1 → s ≠ 1) :
    AnalyticAt ℂ (ψ.L ∅) s := by
  apply (ψ.isL_empty_and_eq.1.nf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [L_empty_order]
  have ha := ψ.analyticAt_invArch s
  by_cases he : ψ = 1 ∧ s = 0
  · obtain ⟨rfl,rfl⟩ := he
    have hn := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.not.mpr
      (not_not.mpr invArch_one_zero)
    have hpos := wtInt_step (k := 0) (ha.meromorphicOrderAt_nonneg.lt_of_ne (Ne.symm hn))
    exact le_trans (by norm_num) (add_le_add hpos ((1 : Hecke K).test_standard.Z_order (.inl rfl)))
  exact add_nonneg ha.meromorphicOrderAt_nonneg (ψ.test_standard.Z_analytic ψ s
    (by grind)).meromorphicOrderAt_nonneg

variable (S : Finset (FinPlace K))

private def cut : ℂ → ℂ :=
  fun s => ∏ v ∈ S, ψ.eulerDen v s

private lemma cut_analytic (s) : AnalyticAt ℂ (ψ.cut S) s :=
  Finset.analyticAt_fun_prod _ (fun v _ => ψ.analyticAt_eulerDen v s)

private lemma cut_ne {s : ℂ} (hs : s.re ≠ 0) : ψ.cut S s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => ψ.den_ne v hs

private lemma isL_cut : ψ.IsL S (ψ.L ∅ * ψ.cut S) where
  nf := by
    intro s hs
    by_cases h : s = 1
    · exact (meromorphicNFAt_mul_iff_left (ψ.cut_analytic S s)
        (ψ.cut_ne S (by simp [h]))).mpr (ψ.isL_empty_and_eq.1.nf hs)
    exact ((ψ.L_empty_analytic s (fun _ => h)).mul (ψ.cut_analytic S s)).meromorphicNFAt
  euler s hs := by
    have hc : HasProd (fun v => if v ∈ S then ψ.eulerDen v s else 1) (ψ.cut S s) := by
      have e : ψ.cut S s = ∏ v ∈ S, if v ∈ S then ψ.eulerDen v s else 1 :=
        Finset.prod_congr rfl (fun v hv => (ite_eq_left hv).symm)
      rw [e]
      exact hasProd_prod_of_ne_finset_one (fun v hv => ite_eq_right hv)
    convert! (ψ.isL_empty_and_eq.1.euler s hs).mul hc using 1
    funext v
    simp only [Finset.notMem_empty, ↓reduceIte]
    split
    · exact (inv_mul_cancel₀ (ψ.den_ne v (by linarith))).symm
    · rw [mul_one]

lemma isL_proof : ψ.IsL S (ψ.L S) :=
  (ψ.isL_cut S).canonical.symm ▸ ψ.isL_cut S

lemma L_excise_proof (s : ℂ) :
    ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  congrFun (ψ.isL_cut S).canonical s

lemma L_analytic_proof (s : ℂ) (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s := by
  rw [(ψ.isL_cut S).canonical]
  exact (ψ.L_empty_analytic s h).mul (ψ.cut_analytic S s)

lemma L_ne_proof (s : ℂ) (hs : 1 < s.re) : ψ.L S s ≠ 0 := by
  obtain ⟨l,hn,hl⟩ := ψ.euler_exists hs
  have he := (ψ.isL_empty_and_eq.1.euler s hs).unique (by simpa using hl)
  rw [L_excise_proof, he]
  exact mul_ne_zero hn (ψ.cut_ne S (by linarith))

lemma L_ord_one_eq_empty :
    meromorphicOrderAt (ψ.L S) 1 = meromorphicOrderAt (ψ.L ∅) 1 := by
  have ha := ψ.cut_analytic S 1
  rw [(ψ.isL_cut S).canonical, meromorphicOrderAt_mul
    ((ψ.isL_proof ∅).nf (mem_univ 1)).meromorphicAt ha.meromorphicAt,
    ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (ψ.cut_ne S (by simp)), add_zero]

lemma L_ord_one_lower :
    (if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0) ≤ meromorphicOrderAt (ψ.L S) 1 := by
  split
  · next h =>
    rw [L_ord_one_eq_empty,L_empty_order,h]
    exact le_add_of_nonneg_of_le ((1 : Hecke K).analyticAt_invArch 1).meromorphicOrderAt_nonneg
      ((1 : Hecke K).test_standard.Z_order (.inr rfl))
  · next h => exact (ψ.L_analytic_proof S 1 (by simp [h])).meromorphicOrderAt_nonneg

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Thesis/Nonvanishing.lean -/
section

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

variable {K : Type*} [Field K] [NumberField K]

open Thesis Landau
open scoped ComplexOrder

open Polynomial in
private lemma prod_root {z : ℂ} (hz : 0 < orderOf z) (m : ℕ) (y : ℂ) :
    ∏ i ∈ Finset.range (orderOf z * m), (1 - z ^ i * y) = (1 - y ^ orderOf z) ^ m := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod (α := y) (IsPrimitiveRoot.orderOf z) hz rfl)
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,one_pow] at h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    simp_rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [← h]

private lemma cone_prod_roots {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    {f : Ray → ℂ} (hf : f ∈ ringCone) (h : ∀ x, ‖f x‖ < 1) :
    (fun x => ∏ i ∈ Finset.range n, (1 - z ^ i * f x)⁻¹) ∈ ringCone := by
  obtain ⟨m,rfl⟩ := orderOf_dvd_of_pow_eq_one hz
  have hd := Nat.pos_of_mul_pos_right hn
  simp_rw [Finset.prod_inv_distrib, prod_root hd, ← inv_pow]
  exact ringCone.pow_mem (Landau.geometric (ringCone.pow_mem hf _) (fun x => by
    rw [Pi.pow_apply, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (h x) hd.ne')) m

variable (ψ : Hecke K) (S : Finset (FinPlace K))

private lemma local_cone {v} (hv : ψ.Unramified v) :
    (fun x : Ray => ∏ i ∈ Finset.range (orderOf ψ), ((ψ ^ i).eulerDen v x)⁻¹) ∈ ringCone := by
  have hz : (ψ.euler v : ℂ) ^ orderOf ψ = 1 := by
    have h := hv.euler_pow (orderOf ψ)
    rw [pow_orderOf_eq_one, euler_one] at h
    exact_mod_cast h.symm
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  simp_rw [eulerDen, hv.euler_pow, IntermediateField.coe_pow]
  refine cone_prod_roots ψ.orderOf_pos hz (f := fun x => _ ^ (-(x:ℂ))) ?_ ?_
  · change _ ∈ cone
    convert term_mem zero_le_one hq.le using 1
    funext x
    rw [term, one_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  · intro x
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos (zero_lt_one.trans x.2))

private def cycleL : ℂ → ℂ :=
  ∏ i ∈ Finset.range (orderOf ψ), (ψ ^ i).L S

private lemma cycle_cone (hS : ∀ v ∉ S, ψ.Unramified v) :
    (fun x : Ray => ψ.cycleL S x) ∈ ringCone := by
  let f (v : FinPlace K) (x : Ray) :=
    ∏ i ∈ Finset.range (orderOf ψ), if v ∈ S then 1 else ((ψ ^ i).eulerDen v x)⁻¹
  refine Landau.limit (l := atTop) (F := fun T => ∏ v ∈ T, f v) ?_ ?_
  · intro x
    simp only [Finset.prod_apply, f, cycleL]
    simp_rw [Finset.prod_comm (t := Finset.range (orderOf ψ))]
    exact tendsto_finsetProd _ (fun i _ =>
      ((ψ ^ i).isL_proof S).euler x (by simpa using (show 1 < (x:ℝ) from x.2)))
  · refine Eventually.of_forall fun T => ringCone.prod_mem fun v _ => ?_
    unfold f
    by_cases hv : v ∈ S
    · simpa only [ite_eq_left hv, Finset.prod_const_one] using! ringCone.one_mem
    · simp only [ite_eq_right hv]
      exact ψ.local_cone (hS v hv)

private lemma cycle_order (hS : ∀ v ∉ S, ψ.Unramified v) (hne : S.Nonempty) :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  have hm (s) : ∀ i ∈ Finset.range (orderOf ψ), MeromorphicAt ((ψ ^ i).L S) s :=
    fun i _ => (((ψ ^ i).isL_proof S).nf (mem_univ s)).meromorphicAt
  rw [← meromorphicOrderAt_prod (hm 1)]
  change meromorphicOrderAt (ψ.cycleL S) 1 < 0
  by_contra! h
  have ha {s} (hs : s ≠ 1) : AnalyticAt ℂ (ψ.cycleL S) s :=
    Finset.analyticAt_prod _ (fun _ _ => L_analytic_proof _ _ _ (fun _ => hs))
  let F := toMeromorphicNFOn (ψ.cycleL S) univ
  have hn : MeromorphicNFOn F univ := meromorphicNFOn_toMeromorphicNFOn ..
  have hg (s) : F =ᶠ[𝓝[≠] s] ψ.cycleL S :=
    MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (fun t _ => MeromorphicAt.prod (hm t)) (mem_univ _)
  have he {s} (hs : s ≠ 1) : F s = ψ.cycleL S s :=
    mero_eval (hn (mem_univ s)) (ha hs).meromorphicNFAt (hg s)
  have hd : Differentiable ℂ F := by
    intro s
    apply AnalyticAt.differentiableAt
    apply (hn (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_congr (hg s)]
    by_cases hs : s = 1
    · rwa [hs]
    exact (ha hs).meromorphicOrderAt_nonneg
  have hc : (fun x : Ray => F x) ∈ ringCone := by
    convert ψ.cycle_cone S hS using 1
    funext x
    exact he (by exact_mod_cast (show 1 < (x:ℝ) from x.2).ne')
  have h2 : F 2 ≠ 0 := by
    rw [he (by norm_num), cycleL, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => L_ne_proof _ _ _ (by norm_num)
  apply Landau.zero_ne hc hd h2
  rw [he zero_ne_one, cycleL, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr ψ.orderOf_pos)
  rw [pow_zero, L_excise_proof]
  obtain ⟨v,hv⟩ := hne
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp [eulerDen_zero]))

private lemma cycle_neg :
    (∑ i ∈ Finset.range (orderOf ψ), meromorphicOrderAt ((ψ ^ i).L S) 1) < 0 := by
  obtain ⟨T,hT⟩ := outside_finset ψ.eventually_unramified
  let v := (Classical.arbitrary (PPlace K 2)).val
  have h := ψ.cycle_order (insert v T) (fun w hw => hT w
    (fun hw' => hw (Finset.mem_insert_of_mem hw'))) ⟨v,Finset.mem_insert_self ..⟩
  simp_rw [L_ord_one_eq_empty _ (insert v T)] at h
  simp_rw [L_ord_one_eq_empty _ S]
  exact h

lemma L_order_proof :
    meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 := by
  refine (L_ord_one_lower ψ S).eq_of_not_lt' ?_
  have h := ψ.cycle_neg S
  split
  · next he =>
    subst ψ
    simp at h
    intro hn
    exact h.not_ge (by simpa using wtInt_step hn)
  · next he =>
    intro hn
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr ψ.orderOf_pos),pow_zero] at h
    have hm : 1 < orderOf ψ := lt_of_le_of_ne ψ.orderOf_pos (Ne.symm
      (orderOf_eq_one_iff.not.mpr he))
    refine h.not_ge (le_trans ?_ (add_le_add (L_ord_one_lower 1 S)
      (Finset.single_le_sum ?_ (Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_range.mpr hm⟩))))
    · rw [ite_eq_left rfl,pow_one]
      exact le_trans (by norm_num) (add_le_add le_rfl (wtInt_step (k := 0) hn))
    · intro i hi
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      have hpow := pow_ne_one_of_lt_orderOf hne (Finset.mem_range.mp hmem)
      simpa only [ite_eq_right hpow] using L_ord_one_lower (ψ ^ i) S

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

end
end

end

/- OAI/NumberTheory/Transcendence/Arith/Thesis/LTheory.lean -/
section

/- # Hecke L-functions at nonpositive integers; LTheory -/

section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace CFT.Hecke
open Thesis

variable (ψ : Hecke K) [IsTotallyReal K]

private lemma dual_eq_zero {s : ℂ} (hs : ψ = 1 → s ≠ 0 ∧ s ≠ 1)
    (hz : Z ψ.standard ψ s = 0) : Z ψ⁻¹.standard ψ⁻¹ (1-s) = 0 := by
  obtain ⟨F,ha,h⟩ := ψ.dual_product
  let f := hat ψ⁻¹.standard
  have hf := ψ⁻¹.test_standard.hat
  have hloc : Z f ψ =ᶠ[𝓝[≠] (2:ℂ)] Z ψ.standard ψ * F := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2:ℂ).re by norm_num)] with z hx
    exact h z _ _ (zero_lt_one.trans hx) (ψ.test_standard.Z_hasProd ψ hx) (hf.Z_hasProd ψ hx)
  have he := mero_eq (Z_nf f ψ).meromorphicOn
    ((Z_nf _ ψ).meromorphicOn.mul (fun z _ => (ha z).meromorphicAt)) hloc s
  have he' := mero_eval (Z_nf f ψ (mem_univ s))
    (((ψ.test_standard.Z_analytic ψ s hs).mul (ha s)).meromorphicNFAt) he
  rw [ψ⁻¹.test_standard.Z_fe, inv_inv, sub_sub_cancel]
  exact he'.trans (by rw [Pi.mul_apply,hz,zero_mul])

private lemma special_ne (n : ℤ) (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 := by
  have ha := ψ.invArch_ne_int n h
  have hs : ψ = 1 → (n:ℂ) ≠ 0 ∧ (n:ℂ) ≠ 1 := by
    rintro rfl
    exact ⟨fun he => ha (by rw [he,invArch_one_zero]),
      by exact_mod_cast (hn.trans_lt zero_lt_one).ne⟩
  rw [L_eq_arch_mul_Z _ ha]
  refine mul_ne_zero ha ?_
  intro hz
  have hd : (ψ⁻¹).L ∅ (1-n) = 0 := by
    have ha' := (ψ⁻¹).invArch_ne (s := 1-n)
      (by simpa using (show (n:ℝ) < 1 by exact_mod_cast hn.trans_lt zero_lt_one))
    rw [L_eq_arch_mul_Z _ ha', ψ.dual_eq_zero hs hz, mul_zero]
  rcases hn.lt_or_eq with hlt | rfl
  · exact L_ne_proof _ _ _ (by simp; exact_mod_cast (show 1 < 1 - n by omega)) hd
  · have he : ψ⁻¹ ≠ 1 := fun he => (hs (by simpa using he)).1 (by simp)
    have hord := L_order_proof (ψ⁻¹) ∅
    rw [ite_eq_right he] at hord
    exact ((isL_proof _ _).nf (mem_univ _)).meromorphicOrderAt_eq_zero_iff.mp hord
      (by simpa using hd)

end CFT.Hecke

theorem Thesis.assemblyStepLTheory : Thesis.LTheory where
  properties ψ := {
    isL := ψ.isL_proof
    excise := ψ.L_excise_proof
    analytic := ψ.L_analytic_proof
    ne := ψ.L_ne_proof
    order := ψ.L_order_proof
    ne_special := ψ.special_ne
    den_ne := fun v _ h => ψ.den_ne v h
  }

end OAI.NumberTheory.Transcendence.Arith

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/ClassFieldTheory.lean -/
section

/- # Class field theory input

We use the Hecke/Galois character correspondence for subfields of
ℂ, including compatibility at finite primes. We combine the existence
and reciprocity theorems with the bounds on norm indices. -/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT

/- Reciprocity and existence for Hecke and Galois characters. -/
theorem OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory : CFT.Full := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CycloAux.assemblyStep
  have := Descent.Counts.assemblyStep NormBound.assemblyStep UpperNorm.assemblyStep
  have := Reciprocity.assemblyStep
  have := Existence.assemblyStep WeakExistence.assemblyStep
  exact CFT.Full.assemblyStep

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Symmetry.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- Strip zero reflection symmetry (consequence of the functional equation). -/
def ReflectsZeros (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → g (1 - s) = 0

/- Continuation and reflection input for the critical-line theorem. -/
def ExistsContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g, IsContinuation K g ∧ ReflectsZeros g

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Uniqueness.lean -/
section

/- # Meaning and uniqueness of the continuation

For `hg : IsContinuation K g`, we prove `g` is uniquely determined and that
`meromorphicZeta g` is the meromorphic continuation of the ideal-counting series, with
a simple pole at 1 and no other poles. Its zeros are precisely the zeros of `g`. -/

section

open Filter Topology NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace IsContinuation

variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg

/- Any meromorphic function agreeing on the right half-plane has the same
punctured germs as this continuation everywhere, hence also the same orders. -/
theorem meromorphic_unique (hf : MeromorphicOn f Set.univ)
    (hf' : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z) (s : ℂ) :
    meromorphicZeta g =ᶠ[𝓝[≠] s] f := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eq hg.meromorphicOn hf (x := 2)
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.meromorphicZeta_eq hz, hf' z hz]

end IsContinuation
end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Trivial.lean -/
section

/- # Trivial Hecke character

We specialize Hecke L-function theory to Dedekind zeta via equality of
Euler factors. We use the Hecke theory interface
`OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory` (discharged in `Continuation`).

For conventions see `OAI.NumberTheory.Transcendence.Arith.Thesis.L`: meromorphic continuation in
`MeromorphicNFOn` normal form; in particular both sides of
`IsContinuation.meromorphicZeta_eq_L` use value zero at the pole. -/

section

open NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable [Thesis.LTheory.{0}] (K : Type) [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Artin in
/- Right of the pole, the trivial Hecke L-function equals the ideal-counting series. -/
theorem trivialL_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (1 : Hecke K).L ∅ s = dedekindZeta K s := by
  refine ((1 : Hecke K).L_empty_hasProd hs).unique ?_
  simpa [Hecke.eulerDen, Dedekind.weight] using Dedekind.euler K hs

/- Existence of the entire pole-removed continuation. -/
theorem exists_of_trivialL : ∃ g, IsContinuation K g := by
  let ψ : Hecke K := 1
  let f := (· - 1) * ψ.L ∅
  let g := toMeromorphicNFOn f Set.univ
  have ha (s : ℂ) : AnalyticAt ℂ (· - 1) s := by fun_prop
  have hf : MeromorphicOn f Set.univ :=
    fun s _ => (ha s).meromorphicAt.mul (ψ.L_meromorphicAt ∅ s)
  have hf' (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ f s :=
    (ha s).mul (ψ.L_analyticAt ∅ (fun _ => hs))
  have hg (s : ℂ) : MeromorphicNFAt g s :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ s)
  have ho : meromorphicOrderAt g 1 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
      meromorphicOrderAt_mul (ha 1).meromorphicAt (ψ.L_meromorphicAt ∅ 1),
      meromorphicOrderAt_id_sub_const, ψ.L_order_one, ite_eq_left (show ψ = 1 from rfl)]
    norm_num
  refine ⟨g, ?_, (hg 1).meromorphicOrderAt_eq_zero_iff.mp ho, ?_⟩
  · intro s
    refine ((hg s).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
    by_cases hs : s = 1
    · rw [hs, ho]
    · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ s)]
      exact (hf' s hs).meromorphicOrderAt_nonneg
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    rw [← trivialL_eq_dedekindZeta K hs]
    change toMeromorphicNFOn f Set.univ s = f s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (hf' s ne).meromorphicNFAt]

variable {K}

/- The meromorphic zeta in normal form equals the trivial-character L-function. -/
theorem IsContinuation.meromorphicZeta_eq_L {g : ℂ → ℂ} (hg : IsContinuation K g) :
    meromorphicZeta g = (1 : Hecke K).L ∅ := by
  let ψ : Hecke K := 1
  funext s
  exact Thesis.mero_eval (hg.meromorphicNFAt s) (ψ.L_meromorphicNFAt ∅ s)
    (hg.meromorphic_unique (ψ.L_meromorphicOn ∅)
      (fun _ hs => trivialL_eq_dedekindZeta K hs) s)

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Reflection.lean -/
section

/- # Reflection of strip zeros

We use the Tate zeta-integral functional equation
`OAI.NumberTheory.Transcendence.Arith.Thesis.Test.Z_fe`. To go from this to reflection
of L-function zeros we show that a strip zero of the standard zeta integral
is a zero (at the same point) of the zeta integral with *any* test.
Indeed, the latter differs by multiplication by finitely many local
ratios holomorphic in `0 < re s`. This avoids any need to evaluate the
proportionality factor between the zeta integrals for the standard and
(dual-character) Fourier-transformed standard tests, and works for
arbitrary signature.

We adapt the totally real case from `Transcendence.Arith.Thesis.LTheory`
using `HolomorphicIntegral.differentiableAt_integral`. -/

noncomputable section

open Filter MeasureTheory Set
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT OAI.NumberTheory.Transcendence.Arith.Thesis
open scoped Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

/- Every local zeta integral is holomorphic on `0 < re s`. -/
private lemma analytic_localZeta {v : Place K} {f : v.Completion → ℂ} (hf : v.Test f)
    {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (ψ.localZeta v f) s := by
  refine DifferentiableOn.analyticAt ?_
    (Complex.continuous_re.continuousAt (Ioi_mem_nhds hs))
  intro t (ht : 0 < t.re)
  obtain ⟨a, ha, hat⟩ := exists_between ht
  obtain ⟨b, htb⟩ := exists_gt t.re
  let F (s : ℂ) (x : v.Completionˣ) := f x * ψ.localTwist v s x
  have hi (s : ℂ) (hs : 0 < s.re) : Integrable (F s) v.dmul := ψ.localZeta_integrable hf hs
  refine (HolomorphicIntegral.differentiableAt_integral (Complex.continuous_re.continuousAt (Ioo_mem_nhds hat htb))
    (fun z hz => (hi z (ha.trans hz.1)).aestronglyMeasurable)
    ((hi a ha).norm.add (hi b (ht.trans htb)).norm)
    (.of_forall fun x z hz => ⟨?_, ?_⟩)).differentiableWithinAt
  · have mx : (v.moduleCharacter x : ℂ) ≠ 0 := by exact_mod_cast (v.moduleCharacter_pos x).ne'
    simp_rw [F, ψ.localTwist_apply, Complex.cpow_def_of_ne_zero mx]
    fun_prop
  · change ‖F z x‖ ≤ ‖F a x‖ + ‖F b x‖
    rcases le_total (v.moduleCharacter x) 1 with h | h
    · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
      simp only [F, norm_mul, ψ.norm_localTwist, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (v.moduleCharacter_pos x) h hz.1.le)
        (norm_nonneg _)
    · apply le_add_of_nonneg_of_le (norm_nonneg _)
      simp only [F, norm_mul, ψ.norm_localTwist, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hz.2.le) (norm_nonneg _)

/- Nonvanishing of every standard local zeta integral on `0 < re s`. -/
private lemma standard_ne (v : Place K) {s : ℂ} (hs : 0 < s.re) :
    ψ.localZeta v (ψ.standard v) s ≠ 0 := by
  cases v with
  | fin w =>
    rw [ψ.localZeta_standard_fin w hs]
    exact inv_ne_zero (ψ.den_ne w hs.ne')
  | inf w =>
    rw [ψ.localZeta_standard_inf w hs]
    exact ψ.gammaFactor_ne w hs

/- A strip zero of the standard zeta integral is a zero of every zeta integral. -/
private lemma zero_of_standard {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    (hz : Z ψ.standard ψ s = 0) {f : Tests K} (hf : Test f) : Z f ψ s = 0 := by
  have he : ∀ᶠ v in cofinite, f v = ψ.standard v := by
    filter_upwards [hf.basic, ψ.test_standard.basic] with _ hv hv'
    exact hv.trans hv'.symm
  obtain ⟨S, hS⟩ := outside_finset he
  let R (t : ℂ) (v : Place K) := ψ.localZeta v (f v) t / ψ.localZeta v (ψ.standard v) t
  let F (t : ℂ) := ∏ v ∈ S, R t v
  have ha (t : ℂ) (ht : 0 < t.re) : AnalyticAt ℂ F t :=
    Finset.analyticAt_fun_prod _ (fun v _ =>
      (analytic_localZeta ψ (hf.each v) ht).div
        (analytic_localZeta ψ (ψ.test_standard.each v) ht) (standard_ne ψ v ht))
  -- Z_f = F ⋅ Z_standard. First in the region of Euler product convergence ...
  have eq : Z f ψ =ᶠ[𝓝[≠] 2] F * Z ψ.standard ψ := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2 : ℂ).re by norm_num)] with t ht
    have ht' := zero_lt_one.trans ht
    have hp : HasProd (R t) (F t) := by
      apply hasProd_prod_of_ne_finset_one
      intro v hv
      simp only [R, hS v hv, div_self (standard_ne ψ v ht')]
    apply (hf.Z_hasProd ψ ht).unique
    convert! hp.mul (ψ.test_standard.Z_hasProd ψ ht) using 1
    exact funext fun v => (div_mul_cancel₀ _ (standard_ne ψ v ht')).symm
  -- ... then by meromorphic continuation in 0 < re t.
  have hm (g : Tests K) : MeromorphicOn (Z g ψ) {t | 0 < t.re} :=
    fun t _ => (Z_nf g ψ (mem_univ t)).meromorphicAt
  have hmF : MeromorphicOn F {t | 0 < t.re} := fun t ht => (ha t ht).meromorphicAt
  have heq := mero_eq_on (convex_halfSpace_re_gt 0).isPreconnected
    (hm f) (hmF.mul (hm ψ.standard)) (show 0 < (2 : ℂ).re by norm_num) eq (y := s) hs
  have haz := ψ.test_standard.Z_analytic ψ s
    (fun _ => ⟨by rintro rfl; simp at hs, by rintro rfl; simp at hs1⟩)
  rw [mero_eval (Z_nf f ψ (mem_univ s)) ((ha s hs).mul haz).meromorphicNFAt heq,
    Pi.mul_apply, hz, mul_zero]

/- If the primitive Hecke L-function has a zero `s` in the open strip,
then the inverse character has a zero `1 - s`. -/
theorem hecke_reflect {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1)
    (hz : ψ.L ∅ s = 0) : ψ⁻¹.L ∅ (1 - s) = 0 := by
  have hpos : 0 < (1 - s).re := by simpa using hs1
  rw [ψ.L_eq_arch_mul_Z (ψ.invArch_ne hs)] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (ψ.invArch_ne hs)
  rw [ψ⁻¹.L_eq_arch_mul_Z (ψ⁻¹.invArch_ne hpos), ψ⁻¹.test_standard.Z_fe,
    inv_inv, sub_sub_cancel, zero_of_standard ψ hs hs1 hz' ψ⁻¹.test_standard.hat, mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Continuation.lean -/
section

/- # Dedekind zeta continuation and reflection of strip zeros

Assembly of the trivial-character case from Hecke L-function theory. -/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- For every number field, the entire pole-removed continuation
exists and its strip zeros are symmetric about the point `1/2`. -/
theorem existsContinuation : ExistsContinuation := by
  let := Thesis.assemblyStepLTheory.{0}
  intro K _ _
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  refine ⟨g, hg, ?_⟩
  intro s hs hs' hz
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  have h1' : 1 - s ≠ 1 := by simpa using h0
  rw [← meromorphicZeta_zero_iff h1, hg.meromorphicZeta_eq_L] at hz
  rw [← meromorphicZeta_zero_iff h1', hg.meromorphicZeta_eq_L]
  simpa only [inv_one] using hecke_reflect (1 : Hecke K) hs hs' hz

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/RiemannReal.lean -/
section

noncomputable section

open Complex Filter Set Asymptotics Topology MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {s : ℂ}

private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * (t - ⌊t⌋₊)

private def remainder (s : ℂ) := ∫ t in Ioi 1, integrand s t

private theorem regularity (hs : 0 < s.re) :
    IntegrableOn (integrand s) (Ioi 1) ∧ DifferentiableAt ℂ remainder s := by
  -- Mellin transform of the fractional part, cut off to t > 1.
  let f := (Ioi (1 : ℝ)).indicator (fun t ↦ (t : ℂ) - ⌊t⌋₊)
  have bound (t : ℝ) : ‖f t‖ ≤ 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · have h : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans ht.le))
      unfold f
      rw [indicator_of_mem ht, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_of_nonneg h]
      linarith [Nat.lt_floor_add_one t]
    · simp [f, ht]
  have hloc : LocallyIntegrableOn f (Ioi 0) volume := by
    have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
    exact ((locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa using bound t)).locallyIntegrableOn _
  have htop : f =O[atTop] fun t ↦ t ^ (-(0 : ℝ)) :=
    .of_bound 1 (Eventually.of_forall fun t ↦ by simpa using bound t)
  obtain ⟨b, hb⟩ := exists_lt (-s).re
  have hbot : f =O[𝓝[>] 0] fun t ↦ t ^ (-b) := by
    apply IsBigO.of_bound 0
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with t ht
    simp [f, ht.not_gt]
  have hi (z : ℂ) : (fun t : ℝ ↦ (t : ℂ) ^ (-z - 1) • f t) =
      (Ioi (1 : ℝ)).indicator (integrand z) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [f, integrand, ht]
  constructor
  · have := mellinConvergent_of_isBigO_rpow hloc htop (by simpa) hbot hb
    rw [MellinConvergent, hi, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet] at this
    simpa using this
  · have heq : remainder = fun z ↦ mellin f (-z) := by
      funext z
      rw [mellin, hi, setIntegral_indicator measurableSet_Ioi]
      simp [remainder]
    rw [heq]
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop
      (by simpa) hbot hb).comp s differentiableAt_id.neg

private theorem formula_right (hs : 1 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have h : (-s).re < -1 := by simpa
  have hsum : riemannZeta s =
      s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) - integrand s t := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs]
    · refine congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have ht'' : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
        rw [cpow_sub _ _ ht', cpow_one, div_mul_cancel₀ _ ht']
      rw [ht'', integrand, mul_sub, sub_sub_cancel, neg_add']
      simp [mul_comm]
    · simpa using isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt h zero_lt_one)
    (regularity (zero_lt_one.trans hs)).1, integral_Ioi_cpow_of_lt h zero_lt_one,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq,
    riemannZeta_eq_inv_sub_mul hs', inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hs')] at hsum
  rw [hsum, remainder]
  field_simp
  ring

private theorem formula (hs : 0 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ z * (1 + (1 - z) * remainder z)) {z | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
      (isOpen_lt continuous_const continuous_re)
    have := (regularity hz).2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ differentiable_riemannZeta₁.analyticAt z) ha
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num)
    (eventually_one_lt_re.mono fun _ ↦ formula_right) hs

/- Nonvanishing on the real interval (0,1). -/
theorem riemannZeta_real_ne_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta x ≠ 0 := by
  let I := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * (t - ⌊t⌋₊)
  have hI : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    exact mul_nonneg (Real.rpow_nonneg ht' _) (sub_nonneg.mpr (Nat.floor_le ht'))
  have heq : (I : ℂ) = remainder x := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [integrand, ofReal_cpow (zero_le_one.trans ht.le)]
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  rw [riemannZeta_eq_inv_sub_mul h1, formula hx, ← heq]
  apply mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1))
  have hpos : 0 < x * (1 + (1 - x) * I) :=
    mul_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hx'.le) hI))
  exact_mod_cast hpos.ne'

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/PrincipalDefs.lean -/
section

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open IsDedekindDomain NumberField

/- There are principal primes of absolute local degree one over arbitrarily large
rational primes, in any number field. (In the Galois case these rational primes
split completely.) This supplies the digit prime in the regular data in
Chapter 2. -/
def HasPrincipalPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.IsPrincipal ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      Nat.Prime v.asIdeal.absNorm ∧ n < v.asIdeal.absNorm

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Zeta/Principal.lean -/
section

/- # Principal primes

Here we source the principal degree-one primes used in Chapter 2. Rather than
using the Hilbert class field, we use character orthogonality and the analytic
theory of Hecke L-functions via `OAI.NumberTheory.Transcendence.Arith.PrimeDensity` directly.

Application to an annihilator modeled on
`OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assemblyStep` in
`Transcendence.Arith.Prime.Chebotarev`. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter OAI.NumberTheory.Transcendence.Arith PrimeDensity CFT

variable {K : Type} [Field K] [NumberField K]

/- In the idèle group, every open subgroup containing the principal idèles
also contains uniformizers for infinitely many degree-one primes. -/
private lemma frequently_varpi_mem (U : Subgroup (Idele K)) (hu : IsOpen (U : Set (Idele K)))
    (hd : Idele.diag.range ≤ U) :
    ∃ᶠ v : FinPlace K in cofinite, v.deg = 1 ∧ varpi v ∈ U := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have : U.FiniteIndex := Idele.finiteIndex hu hd
  let A := Hecke.ann U
  have hpos : 0 < Nat.card A := by
    have hc : Nat.card A = U.index := Hecke.card_ann hu hd
    rw [hc]
    exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : Finite A := (Nat.card_pos_iff.mp hpos).2
  have hm := orthogonality A.subtype A.subtype_injective 1
  have hne : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ((hm.degreeOne (by intro; split <;> simp)).frequently (inv_ne_zero hne)).mono ?_
  intro v hv
  simp only [ite_ne_right_iff] at hv
  refine ⟨hv.1, ?_⟩
  by_contra h
  obtain ⟨ψ, hψ, hne⟩ := Hecke.separates hu hd h
  exact hne (hv.2.1 ⟨ψ, Hecke.mem_ann.mpr hψ⟩)

theorem hasPrincipalPrimes : HasPrincipalPrimes := by
  intro K _ _ n
  have h := frequently_varpi_mem (K := K) Idele.classMap.ker
    (by rw [Idele.ker_classMap]; exact Subgroup.isOpen_mono le_sup_left (Idele.isOpen_level ∅))
    (by rw [Idele.ker_classMap]; exact le_sup_right)
  have ht : Tendsto (fun v : FinPlace K => v.resPrime.val) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun p _ => FinPlace.finite_resPrime K p
  rw [Nat.cofinite_eq_atTop] at ht
  obtain ⟨v, ⟨hd, hv⟩, hn⟩ := (h.and_eventually (ht.eventually (eventually_gt_atTop n))).exists
  have hdeg : v.e = 1 ∧ v.f = 1 := mul_eq_one.mp hd
  refine ⟨v, ?_, hdeg.1, ?_⟩
  · rw [MonoidHom.mem_ker, varpi, Idele.classMap_single,
      v.ord_uniformizer, zpow_one, ClassGroup.mk0_eq_one_iff] at hv
    exact hv
  · rw [v.absNorm_eq, hdeg.2, pow_one]
    exact ⟨v.resPrime.property, hn⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
