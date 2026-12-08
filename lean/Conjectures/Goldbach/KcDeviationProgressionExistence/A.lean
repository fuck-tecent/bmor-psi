import Mathlib
import Main
import Conjectures.Goldbach.VinogradovPolylogMinorSaving
import Conjectures.Goldbach.GrhWindowsWindow
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.CombL2

/-!
Skeleton for KcDeviationProgressionExistence (K-C Prop 3AB(iii)); GRH is a theorem here
(LFunction_eq_zero_re from Main, which is SingleN2sSelberg.GRHProp).

Route (two-scale circle method, d = 1 with a polylog rate, then a trivial reduction to progressions).
M = floor N, H = floor (N ^ theta), X = 3 (M + 1), Q = Qpar Bv H = (Nat.log 2 (H + 2)) ^ Bv polylog.
SH = short prime sum of length H, P = tent-weighted von Mangoldt sum of length X (library).
The n-th Fourier coefficient of SH * P (resp. conj SH * P) is rhoM n (resp. rhoP n), a tent-weighted
version of Rm n (resp. Rp n) up to prime powers. The model Fmod lives on the major arcs of level Q
around a/q with radius Q/(qH) and equals (mu q / phi q)^2 TH(+-beta) vSum(beta) there; its n-th
coefficient is sQ Q n * J n up to 2 Q H^2 / X, with sQ the truncated singular series and J >= H/3.
Bessel: sum over n of |rho n - coeff Fmod n|^2 <= int |G - Fmod|^2, which is small by
Vinogradov (minor arcs, short sum), GRH for the short sum on major arcs (Abel summation from
GrhWindowsWindow) and the comb L2 bound (CombL2) for P on major arcs.
-/

open scoped BigOperators

namespace KcPE

-- @@ defs

/-- Prime weight: log p on primes, zero elsewhere. -/
noncomputable def wP (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- Twin-prime local factor. -/
noncomputable def twinF (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1

/-- Twin-prime constant (as in the statement). -/
noncomputable def C2 : ℝ := ∏' p : ℕ, twinF p

/-- Singular series (as in the statement). -/
noncomputable def sing (n : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)

/-- Short Goldbach sum, minus sign. -/
noncomputable def Rm (H n : ℕ) : ℝ := ∑ t ∈ Finset.Icc 1 H, wP t * wP (n - t)

/-- Short Goldbach sum, plus sign. -/
noncomputable def Rp (H n : ℕ) : ℝ := ∑ t ∈ Finset.Icc 1 H, wP t * wP (n + t)

/-- Tent-weighted von Mangoldt version of Rm (Fourier coefficient of SH * P). -/
noncomputable def rhoM (X H n : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 H, wP t * (SingleN2sMain.tentW (((n - t : ℕ) : ℝ) / (X : ℝ)) *
    ArithmeticFunction.vonMangoldt (n - t))

/-- Tent-weighted von Mangoldt version of Rp (Fourier coefficient of conj SH * P). -/
noncomputable def rhoP (X H n : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 H, wP t * (SingleN2sMain.tentW (((n + t : ℕ) : ℝ) / (X : ℝ)) *
    ArithmeticFunction.vonMangoldt (n + t))

/-- Signed selector for rho. -/
noncomputable def rho (sgn : Bool) (X H n : ℕ) : ℝ := if sgn then rhoP X H n else rhoM X H n

/-- Prime-power part, minus sign. -/
noncomputable def ppM (H n : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 H, wP t * (ArithmeticFunction.vonMangoldt (n - t) - wP (n - t))

/-- Prime-power part, plus sign. -/
noncomputable def ppP (H n : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 H, wP t * (ArithmeticFunction.vonMangoldt (n + t) - wP (n + t))

/-- Short prime exponential sum of length H. -/
noncomputable def SH (H : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 H, ((wP k : ℝ) : ℂ) * SingleN2sMain.e ((k : ℝ) * t)

/-- Unweighted exponential sum of length H. -/
noncomputable def TH (H : ℕ) (β : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 H, SingleN2sMain.e ((k : ℝ) * β)

/-- Major arc indices (q, a): 1 <= q <= Q, a <= q, gcd(a, q) = 1 (so 0/1 and 1/1 both occur). -/
def arcIdx (Q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Q ×ˢ Finset.range (Q + 1)).filter (fun x => x.2 ≤ x.1 ∧ Nat.Coprime x.2 x.1)

/-- Arc radius Q/(qH). -/
noncomputable def arcRad (Q H q : ℕ) : ℝ := (Q : ℝ) / ((q : ℝ) * (H : ℝ))

/-- (mu q / phi q)^2. -/
noncomputable def mu2phi (q : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2

/-- Model of SH * P (sgn = false) or conj SH * P (sgn = true) at a/q + β. -/
noncomputable def arcModel (sgn : Bool) (X H q : ℕ) (β : ℝ) : ℂ :=
  ((mu2phi q : ℝ) : ℂ) * TH H (if sgn then -β else β) * SingleN2sMain.vSum X β

/-- Major-arc model on the real line (used on [0,1]). -/
noncomputable def Fmod (sgn : Bool) (X H Q : ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ arcIdx Q, Set.indicator {s : ℝ | |s - (x.2 : ℝ) / (x.1 : ℝ)| ≤ arcRad Q H x.1}
    (fun s => arcModel sgn X H x.1 (s - (x.2 : ℝ) / (x.1 : ℝ))) t

/-- The generating function SH * P (sgn = false) or conj SH * P (sgn = true). -/
noncomputable def Gfun (sgn : Bool) (X H : ℕ) (t : ℝ) : ℂ :=
  (if sgn then starRingEnd ℂ (SH H t) else SH H t) * SingleN2sMain.P X t

/-- Ramanujan sum value mu(q/(q,n)) phi((q,n)) (correct for squarefree q). -/
noncomputable def cq (q n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℝ) * (Nat.totient (Nat.gcd q n) : ℝ)

/-- Truncated singular series. -/
noncomputable def sQ (Q n : ℕ) : ℝ := ∑ q ∈ Finset.Icc 1 Q, mu2phi q * cq q n

/-- Main-term kernel, minus sign. -/
noncomputable def Jm (X H n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 H, SingleN2sMain.tentW (((n : ℝ) - (k : ℝ)) / (X : ℝ))

/-- Main-term kernel, plus sign. -/
noncomputable def Jp (X H n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 H, SingleN2sMain.tentW (((n : ℝ) + (k : ℝ)) / (X : ℝ))

/-- Signed selector for J. -/
noncomputable def Js (sgn : Bool) (X H n : ℕ) : ℝ := if sgn then Jp X H n else Jm X H n

/-- Polylog arc level, exactly the Qpow of VinogradovPolylogMinorSaving. -/
def Qpar (Bv H : ℕ) : ℕ := (Nat.log 2 (H + 2)) ^ Bv

/-- The d = 1 statement with a polylog rate and the universal constant 1/120. -/
def CoreProp : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ B : ℝ, 0 < B → ∃ C0 : ℝ, 0 < C0 ∧ ∃ M0 : ℕ, ∀ M H : ℕ,
    M0 ≤ M → (M : ℝ) ^ θ ≤ 2 * (H : ℝ) → (H : ℝ) ≤ 2 * (M : ℝ) ^ θ →
    (((Finset.Icc (M + 1) (2 * M + 2)).filter (fun n => Even n ∧
      (Rm H n < (1/120) * (H : ℝ) * sing n ∨ Rp H n < (1/120) * (H : ℝ) * sing n))).card : ℝ) ≤
      C0 * (M : ℝ) / (Real.log (M : ℝ)) ^ B

-- @@ fourier

theorem fourier_wzero (X a : ℕ) (h : a ∉ Finset.Icc 1 X) :
    SingleN2sMain.tentW ((a : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt a = 0 := by
  rw [Finset.mem_Icc, not_and_or] at h
  rcases h with h | h
  · have : a = 0 := by omega
    subst this; simp
  · rcases Nat.eq_zero_or_pos X with hX | hX
    · subst hX; norm_num [SingleN2sMain.tentW]
    · rw [SingleN2sMain.tentW_eq_zero_of_ge, zero_mul]
      have hXr : (0:ℝ) < X := by exact_mod_cast hX
      have : (X:ℝ) + 1 ≤ a := by exact_mod_cast (by omega : X + 1 ≤ a)
      rw [le_div_iff₀ hXr]; linarith

theorem fourier_wsum (X : ℕ) (j : ℤ) :
    ∑ m ∈ Finset.Icc 1 X, ((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
        ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * (if j = (m : ℤ) then 1 else 0) =
      ((SingleN2sMain.tentW ((j.toNat : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt j.toNat : ℝ) : ℂ) := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simp_rw [Int.natCast_inj, Int.toNat_natCast]
    rw [Finset.sum_ite_eq]
    split_ifs with ha
    · rfl
    · rw [fourier_wzero X a ha]; simp
  · have h0 : j.toNat = 0 := by omega
    rw [h0, Finset.sum_eq_zero]
    · simp
    · intro m _
      rw [if_neg (by omega)]

theorem fourier_e_mul (a b c : ℝ) :
    SingleN2sMain.e a * SingleN2sMain.e b * SingleN2sMain.e c = SingleN2sMain.e (a + b + c) := by
  rw [SingleN2sMain.e_add, SingleN2sMain.e_add]

theorem fourier_cont_e (c : ℂ) (j : ℤ) :
    IntervalIntegrable (fun t : ℝ => c * SingleN2sMain.e ((j : ℝ) * t)) MeasureTheory.volume 0 1 :=
  (continuous_const.mul (SingleN2sMain.continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem fourier_int_e (c : ℂ) (j : ℤ) :
    ∫ t in (0:ℝ)..1, c * SingleN2sMain.e ((j : ℝ) * t) = c * (if j = 0 then 1 else 0) := by
  rw [intervalIntegral.integral_const_mul, SingleN2sMain.integral_e_int]

theorem fourier_dsum {ι κ : Type*} (s : Finset ι) (u : Finset κ) (c : ι → κ → ℂ) (j : ι → κ → ℤ) :
    ∫ t in (0:ℝ)..1, ∑ i ∈ s, ∑ k ∈ u, c i k * SingleN2sMain.e ((j i k : ℝ) * t) =
      ∑ i ∈ s, ∑ k ∈ u, c i k * (if j i k = 0 then 1 else 0) := by
  rw [SingleN2sMain.intervalIntegral_sum_finset _ _ _ _ (fun i _ =>
    SingleN2sMain.intervalIntegrable_sum_finset _ _ _ _ (fun k _ => fourier_cont_e (c i k) (j i k)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SingleN2sMain.intervalIntegral_sum_finset _ _ _ _ (fun k _ => fourier_cont_e (c i k) (j i k))]
  exact Finset.sum_congr rfl fun k _ => fourier_int_e _ _

theorem fourier_ii (f : ℝ → ℂ) (hf : Measurable f) (K : ℝ) (hK : ∀ t, ‖f t‖ ≤ K) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact MeasureTheory.Measure.integrableOn_of_bounded (M := K) (by simp) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hK)

theorem fourier_conj_int (h : ℝ → ℂ) :
    ∫ t in (0:ℝ)..1, starRingEnd ℂ (h t) = starRingEnd ℂ (∫ t in (0:ℝ)..1, h t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_conj]

theorem fourier_nsq (z : ℂ) : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem fourier_econt (a : ℝ) : Continuous (fun t : ℝ => SingleN2sMain.e (a * t)) :=
  SingleN2sMain.continuous_e.comp (continuous_const.mul continuous_id)

theorem fourier_nsum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (φ : ι → ℝ) :
    ‖∑ i ∈ s, a i * SingleN2sMain.e (φ i)‖ ≤ ∑ i ∈ s, ‖a i‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [norm_mul, SingleN2sMain.norm_e, mul_one]

theorem fourier_SH_cont (H : ℕ) : Continuous (SH H) :=
  SingleN2sMain.continuous_sum_finset _ _ fun _ _ => continuous_const.mul (fourier_econt _)

theorem fourier_TH_cont (H : ℕ) : Continuous (TH H) :=
  SingleN2sMain.continuous_sum_finset _ _ fun _ _ => fourier_econt _

theorem fourier_TH_le (H : ℕ) (β : ℝ) : ‖TH H β‖ ≤ (H : ℝ) := by
  have h := fourier_nsum (Finset.Icc 1 H) (fun _ => (1 : ℂ)) (fun k => (k : ℝ) * β)
  simp only [one_mul, norm_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h
  simpa [TH] using h

theorem fourier_G_cont (sgn : Bool) (X H : ℕ) : Continuous (Gfun sgn X H) := by
  cases sgn
  · have : Gfun false X H = fun t => SH H t * SingleN2sMain.P X t := by
      funext t; simp [Gfun]
    rw [this]; exact (fourier_SH_cont H).mul (SingleN2sMain.continuous_P X)
  · have : Gfun true X H = fun t => starRingEnd ℂ (SH H t) * SingleN2sMain.P X t := by
      funext t; simp [Gfun]
    rw [this]
    exact (Complex.continuous_conj.comp (fourier_SH_cont H)).mul (SingleN2sMain.continuous_P X)

theorem fourier_G_le (sgn : Bool) (X H : ℕ) (t : ℝ) :
    ‖Gfun sgn X H t‖ ≤ (∑ k ∈ Finset.Icc 1 H, ‖((wP k : ℝ) : ℂ)‖) *
      ∑ m ∈ Finset.Icc 1 X, ‖((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
        ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ := by
  have h1 : ‖SH H t‖ ≤ ∑ k ∈ Finset.Icc 1 H, ‖((wP k : ℝ) : ℂ)‖ := fourier_nsum _ _ _
  have h2 := fourier_nsum (Finset.Icc 1 X) (fun m => ((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
        ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun m => (m : ℝ) * t)
  have h3 : ‖(if sgn = true then starRingEnd ℂ (SH H t) else SH H t)‖ ≤
      ∑ k ∈ Finset.Icc 1 H, ‖((wP k : ℝ) : ℂ)‖ := by
    split_ifs
    · rw [Complex.norm_conj]; exact h1
    · exact h1
  rw [Gfun, norm_mul]
  exact mul_le_mul h3 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem fourier_arcModel_cont (sgn : Bool) (X H q : ℕ) : Continuous (arcModel sgn X H q) := by
  cases sgn
  · have : arcModel false X H q = fun β => ((mu2phi q : ℝ) : ℂ) * TH H β * SingleN2sMain.vSum X β := by
      funext β; simp [arcModel]
    rw [this]
    exact (continuous_const.mul (fourier_TH_cont H)).mul (SingleN2sMain.continuous_vSum X)
  · have : arcModel true X H q = fun β => ((mu2phi q : ℝ) : ℂ) * TH H (-β) * SingleN2sMain.vSum X β := by
      funext β; simp [arcModel]
    rw [this]
    exact (continuous_const.mul ((fourier_TH_cont H).comp continuous_neg)).mul
      (SingleN2sMain.continuous_vSum X)

theorem fourier_arcModel_le (sgn : Bool) (X H q : ℕ) (β : ℝ) :
    ‖arcModel sgn X H q β‖ ≤ ‖((mu2phi q : ℝ) : ℂ)‖ * (H : ℝ) * (X : ℝ) := by
  rw [arcModel, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (fourier_TH_le H _) (norm_nonneg _))
    (SingleN2sMain.norm_vSum_le_X X β) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))

theorem fourier_Fmod_meas (sgn : Bool) (X H Q : ℕ) : Measurable (Fmod sgn X H Q) := by
  unfold Fmod
  refine Finset.measurable_sum _ fun x _ => ?_
  refine Measurable.indicator ?_ ?_
  · exact ((fourier_arcModel_cont sgn X H x.1).comp (continuous_id.sub continuous_const)).measurable
  · exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet

theorem fourier_Fmod_le (sgn : Bool) (X H Q : ℕ) (t : ℝ) :
    ‖Fmod sgn X H Q t‖ ≤ ∑ x ∈ arcIdx Q, ‖((mu2phi x.1 : ℝ) : ℂ)‖ * (H : ℝ) * (X : ℝ) := by
  unfold Fmod
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  exact (norm_indicator_le_norm_self _ _).trans (fourier_arcModel_le _ _ _ _ _)

/-- Fourier coefficients of Gfun on [0,1] (orthogonality of e). -/
theorem fourier_G (sgn : Bool) (X H n : ℕ) :
    (∫ t in (0:ℝ)..1, Gfun sgn X H t * SingleN2sMain.e (-((n : ℝ) * t))) =
      ((rho sgn X H n : ℝ) : ℂ) := by
  cases sgn
  · have hpt : ∀ t : ℝ, Gfun false X H t * SingleN2sMain.e (-((n : ℝ) * t)) =
        ∑ k ∈ Finset.Icc 1 H, ∑ m ∈ Finset.Icc 1 X,
          (((wP k : ℝ) : ℂ) * ((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) *
            SingleN2sMain.e ((((k : ℤ) + (m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      intro t
      simp only [Gfun, SH, SingleN2sMain.P, Bool.false_eq_true, ite_false, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have he : SingleN2sMain.e ((((k : ℤ) + (m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) =
          SingleN2sMain.e ((k : ℝ) * t) * SingleN2sMain.e ((m : ℝ) * t) *
            SingleN2sMain.e (-((n : ℝ) * t)) := by
        rw [fourier_e_mul]; congr 1; push_cast; ring
      rw [he]; ring
    simp_rw [hpt]
    rw [fourier_dsum]
    simp only [rho, Bool.false_eq_true, ite_false, rhoM]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : ∀ m : ℕ, (((wP k : ℝ) : ℂ) * ((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) *
          (if (k : ℤ) + (m : ℤ) - (n : ℤ) = 0 then 1 else 0) =
        ((wP k : ℝ) : ℂ) * (((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          (if (n : ℤ) - (k : ℤ) = (m : ℤ) then 1 else 0)) := by
      intro m
      split_ifs <;> first | (exfalso; omega) | ring
    simp only [Complex.ofReal_mul] at hs
    rw [Finset.sum_congr rfl fun m _ => hs m, ← Finset.mul_sum]
    have hw := fourier_wsum X ((n : ℤ) - (k : ℤ))
    rw [show ((n : ℤ) - (k : ℤ)).toNat = n - k by omega] at hw
    push_cast at hw
    rw [hw]
  · have hpt : ∀ t : ℝ, Gfun true X H t * SingleN2sMain.e (-((n : ℝ) * t)) =
        ∑ k ∈ Finset.Icc 1 H, ∑ m ∈ Finset.Icc 1 X,
          (((wP k : ℝ) : ℂ) * ((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) *
            SingleN2sMain.e (((-(k : ℤ) + (m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      intro t
      simp only [Gfun, SH, SingleN2sMain.P, ite_true, map_sum, map_mul, Complex.conj_ofReal,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have he : SingleN2sMain.e (((-(k : ℤ) + (m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) =
          SingleN2sMain.e (-((k : ℝ) * t)) * SingleN2sMain.e ((m : ℝ) * t) *
            SingleN2sMain.e (-((n : ℝ) * t)) := by
        rw [fourier_e_mul]; congr 1; push_cast; ring
      rw [he, SingleN2sMain.e_neg ((k : ℝ) * t)]; ring
    simp_rw [hpt]
    rw [fourier_dsum]
    simp only [rho, ite_true, rhoP]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : ∀ m : ℕ, (((wP k : ℝ) : ℂ) * ((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) *
          (if -(k : ℤ) + (m : ℤ) - (n : ℤ) = 0 then 1 else 0) =
        ((wP k : ℝ) : ℂ) * (((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
            ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
          (if (n : ℤ) + (k : ℤ) = (m : ℤ) then 1 else 0)) := by
      intro m
      split_ifs <;> first | (exfalso; omega) | ring
    simp only [Complex.ofReal_mul] at hs
    rw [Finset.sum_congr rfl fun m _ => hs m, ← Finset.mul_sum]
    have hw := fourier_wsum X ((n : ℤ) + (k : ℤ))
    rw [show ((n : ℤ) + (k : ℤ)).toNat = n + k by omega] at hw
    push_cast at hw
    rw [hw]

/-- Bessel inequality on [0,1] for bounded measurable functions. -/
theorem bessel (f : ℝ → ℂ) (hf : Measurable f) (K : ℝ) (hK : ∀ t, ‖f t‖ ≤ K) (T : Finset ℕ) :
    ∑ n ∈ T, ‖∫ t in (0:ℝ)..1, f t * SingleN2sMain.e (-((n : ℝ) * t))‖ ^ 2 ≤
      ∫ t in (0:ℝ)..1, ‖f t‖ ^ 2 := by
  classical
  set c : ℕ → ℂ := fun n => ∫ t in (0:ℝ)..1, f t * SingleN2sMain.e (-((n : ℝ) * t)) with hc
  set g : ℝ → ℂ := fun t => ∑ n ∈ T, c n * SingleN2sMain.e ((n : ℝ) * t) with hg
  set S : ℝ := ∑ n ∈ T, ‖c n‖ ^ 2 with hS
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 1 := fourier_ii f hf K hK
  have hgc : Continuous g := SingleN2sMain.continuous_sum_finset _ _ fun n _ => continuous_const.mul (fourier_econt _)
  have hconjg : ∀ t, starRingEnd ℂ (g t) =
      ∑ n ∈ T, starRingEnd ℂ (c n) * SingleN2sMain.e (-((n : ℝ) * t)) := by
    intro t; simp only [hg, map_sum, map_mul, SingleN2sMain.e_neg]
  have hcgc : Continuous (fun t => starRingEnd ℂ (g t)) := Complex.continuous_conj.comp hgc
  have hcfm : Measurable (fun t => starRingEnd ℂ (f t)) := Complex.continuous_conj.measurable.comp hf
  have hcfi : IntervalIntegrable (fun t => starRingEnd ℂ (f t)) MeasureTheory.volume 0 1 :=
    fourier_ii _ hcfm K (fun t => by rw [Complex.norm_conj]; exact hK t)
  have hffi : IntervalIntegrable (fun t => f t * starRingEnd ℂ (f t)) MeasureTheory.volume 0 1 :=
    fourier_ii _ (hf.mul hcfm) (K * K) (fun t => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hK t) (hK t) (norm_nonneg _) ((norm_nonneg _).trans (hK t)))
  have hSC : ((S : ℝ) : ℂ) = ∑ n ∈ T, c n * starRingEnd ℂ (c n) := by
    rw [hS]; push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← fourier_nsq]; push_cast; ring
  have hA : ∫ t in (0:ℝ)..1, f t * starRingEnd ℂ (g t) = ((S : ℝ) : ℂ) := by
    have h1 : ∀ t, f t * starRingEnd ℂ (g t) =
        ∑ n ∈ T, starRingEnd ℂ (c n) * (f t * SingleN2sMain.e (-((n : ℝ) * t))) := by
      intro t; rw [hconjg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp_rw [h1]
    rw [SingleN2sMain.intervalIntegral_sum_finset, hSC]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_comm]
    · intro n _
      have hc2 : Continuous (fun t : ℝ => SingleN2sMain.e (-((n : ℝ) * t))) :=
        SingleN2sMain.continuous_e.comp (by fun_prop)
      exact (hfi.mul_continuousOn hc2.continuousOn).const_mul _
  have hB : ∫ t in (0:ℝ)..1, g t * starRingEnd ℂ (f t) = ((S : ℝ) : ℂ) := by
    have h1 : ∀ t, g t * starRingEnd ℂ (f t) = starRingEnd ℂ (f t * starRingEnd ℂ (g t)) := by
      intro t; simp [mul_comm]
    simp_rw [h1]
    rw [fourier_conj_int, hA, Complex.conj_ofReal]
  have hC : ∫ t in (0:ℝ)..1, g t * starRingEnd ℂ (g t) = ((S : ℝ) : ℂ) := by
    have h1 : ∀ t, g t * starRingEnd ℂ (g t) = ∑ n ∈ T, ∑ m ∈ T,
        (c n * starRingEnd ℂ (c m)) * SingleN2sMain.e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
      intro t; rw [hconjg, hg]; simp only []
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have he : SingleN2sMain.e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) =
          SingleN2sMain.e ((n : ℝ) * t) * SingleN2sMain.e (-((m : ℝ) * t)) := by
        rw [← SingleN2sMain.e_add]; congr 1; push_cast; ring
      rw [he]; ring
    simp_rw [h1]
    rw [fourier_dsum, hSC]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd hn h
  have key : (((∫ t in (0:ℝ)..1, ‖f t - g t‖ ^ 2 : ℝ)) : ℂ) =
      (((∫ t in (0:ℝ)..1, ‖f t‖ ^ 2 : ℝ)) : ℂ) - ((S : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal]
    simp_rw [fourier_nsq]
    have h1 : ∀ t, (f t - g t) * starRingEnd ℂ (f t - g t) =
        f t * starRingEnd ℂ (f t) - f t * starRingEnd ℂ (g t) - g t * starRingEnd ℂ (f t) +
          g t * starRingEnd ℂ (g t) := by
      intro t; rw [map_sub]; ring
    simp_rw [h1]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      hA, hB, hC]
    · ring
    · exact hffi
    · exact hfi.mul_continuousOn hcgc.continuousOn
    · exact hffi.sub (hfi.mul_continuousOn hcgc.continuousOn)
    · exact hcfi.continuousOn_mul hgc.continuousOn
    · exact (hffi.sub (hfi.mul_continuousOn hcgc.continuousOn)).sub
        (hcfi.continuousOn_mul hgc.continuousOn)
    · exact (hgc.mul hcgc).intervalIntegrable _ _
  have key' : (∫ t in (0:ℝ)..1, ‖f t - g t‖ ^ 2) = (∫ t in (0:ℝ)..1, ‖f t‖ ^ 2) - S := by
    exact_mod_cast key
  have hnn : 0 ≤ ∫ t in (0:ℝ)..1, ‖f t - g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => by positivity)
  linarith

/-- Bessel applied to Gfun - Fmod. -/
theorem coeff_sq_sum (sgn : Bool) (X H Q : ℕ) (T : Finset ℕ) :
    ∑ n ∈ T, ‖((rho sgn X H n : ℝ) : ℂ) -
        ∫ t in (0:ℝ)..1, Fmod sgn X H Q t * SingleN2sMain.e (-((n : ℝ) * t))‖ ^ 2 ≤
      ∫ t in (0:ℝ)..1, ‖Gfun sgn X H t - Fmod sgn X H Q t‖ ^ 2 := by
  set KG : ℝ := (∑ k ∈ Finset.Icc 1 H, ‖((wP k : ℝ) : ℂ)‖) *
      ∑ m ∈ Finset.Icc 1 X, ‖((SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) *
        ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)‖ with hKG
  set KF : ℝ := ∑ x ∈ arcIdx Q, ‖((mu2phi x.1 : ℝ) : ℂ)‖ * (H : ℝ) * (X : ℝ) with hKF
  have hGm : Measurable (Gfun sgn X H) := (fourier_G_cont sgn X H).measurable
  have hFm := fourier_Fmod_meas sgn X H Q
  have hb := bessel (fun t => Gfun sgn X H t - Fmod sgn X H Q t) (hGm.sub hFm) (KG + KF)
    (fun t => (norm_sub_le _ _).trans (add_le_add (fourier_G_le sgn X H t) (fourier_Fmod_le sgn X H Q t))) T
  refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ => ?_) hb
  have hcn : Continuous (fun t : ℝ => SingleN2sMain.e (-((n : ℝ) * t))) :=
    SingleN2sMain.continuous_e.comp (by fun_prop)
  have hGi : IntervalIntegrable (fun t => Gfun sgn X H t * SingleN2sMain.e (-((n : ℝ) * t)))
      MeasureTheory.volume 0 1 :=
    ((fourier_G_cont sgn X H).mul hcn).intervalIntegrable _ _
  have hFi : IntervalIntegrable (fun t => Fmod sgn X H Q t * SingleN2sMain.e (-((n : ℝ) * t)))
      MeasureTheory.volume 0 1 :=
    (fourier_ii _ hFm KF (fourier_Fmod_le sgn X H Q)).mul_continuousOn hcn.continuousOn
  congr 2
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hGi hFi, fourier_G]

-- @@ model

theorem model_iisum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem model_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (model_iisum s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem model_TH_cont (H : ℕ) : Continuous (TH H) := by
  unfold TH SingleN2sMain.e; fun_prop

theorem model_THs_cont (sgn : Bool) (H : ℕ) :
    Continuous (fun β : ℝ => TH H (if sgn then -β else β)) := by
  cases sgn
  · simpa using model_TH_cont H
  · exact ((model_TH_cont H).comp continuous_neg).congr (fun β => by simp)

theorem model_arcModel_cont (sgn : Bool) (X H q : ℕ) : Continuous (arcModel sgn X H q) := by
  unfold arcModel
  exact (continuous_const.mul (model_THs_cont sgn H)).mul (SingleN2sMain.continuous_vSum X)

/-- The kernel TH(+-β) vSum(β) e(-nβ). -/
noncomputable def model_h (sgn : Bool) (X H n : ℕ) (β : ℝ) : ℂ :=
  TH H (if sgn then -β else β) * SingleN2sMain.vSum X β * SingleN2sMain.e (-((n : ℝ) * β))

theorem model_h_cont (sgn : Bool) (X H n : ℕ) : Continuous (model_h sgn X H n) := by
  have he : Continuous (fun β : ℝ => SingleN2sMain.e (-((n : ℝ) * β))) :=
    SingleN2sMain.continuous_e.comp (by fun_prop)
  exact ((model_THs_cont sgn H).mul (SingleN2sMain.continuous_vSum X)).mul he

theorem model_arcModel_h (sgn : Bool) (X H q n : ℕ) (β : ℝ) :
    arcModel sgn X H q β * SingleN2sMain.e (-((n : ℝ) * β)) =
      ((mu2phi q : ℝ) : ℂ) * model_h sgn X H n β := by
  unfold arcModel model_h; ring

theorem model_TH_tele (H : ℕ) (γ : ℝ) :
    (1 - SingleN2sMain.e γ) * TH H γ = SingleN2sMain.e γ - SingleN2sMain.e (((H : ℝ) + 1) * γ) := by
  induction H with
  | zero => simp [TH]
  | succ H ih =>
    have hs : TH (H + 1) γ = TH H γ + SingleN2sMain.e (((H + 1 : ℕ) : ℝ) * γ) := by
      unfold TH; rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : (((H + 1 : ℕ) : ℝ) + 1) * γ = ((H : ℝ) + 1) * γ + γ := by push_cast; ring
    have h3 : ((H + 1 : ℕ) : ℝ) * γ = ((H : ℝ) + 1) * γ := by push_cast; ring
    rw [hs, h2, h3, SingleN2sMain.e_add, mul_add, ih]; ring

theorem model_TH_le (H : ℕ) (γ : ℝ) (hs : Real.sin (Real.pi * γ) ≠ 0) :
    ‖TH H γ‖ ≤ 1 / |Real.sin (Real.pi * γ)| := by
  have h1 := congrArg norm (model_TH_tele H γ)
  rw [norm_mul, SingleN2sMain.norm_one_sub_e] at h1
  have h2 : ‖SingleN2sMain.e γ - SingleN2sMain.e (((H : ℝ) + 1) * γ)‖ ≤ 2 := by
    calc _ ≤ ‖SingleN2sMain.e γ‖ + ‖SingleN2sMain.e (((H : ℝ) + 1) * γ)‖ := norm_sub_le _ _
      _ = 2 := by rw [SingleN2sMain.norm_e, SingleN2sMain.norm_e]; norm_num
  have hpos : 0 < |Real.sin (Real.pi * γ)| := abs_pos.mpr hs
  rw [le_div_iff₀ hpos]
  nlinarith [norm_nonneg (TH H γ)]

theorem model_sin_lower (β : ℝ) (h1 : |β| ≤ 1 / 2) : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ Real.sin (Real.pi * x) := by
    intro x hx0 hx1
    have hpi := Real.pi_pos
    have := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith)
    calc 2 * x = 2 / Real.pi * (Real.pi * x) := by field_simp
      _ ≤ _ := this
  rcases le_or_gt 0 β with hb | hb
  · rw [abs_of_nonneg hb] at h1 ⊢
    exact (key β hb h1).trans (le_abs_self _)
  · rw [abs_of_neg hb] at h1 ⊢
    have := key (-β) (by linarith) h1
    rw [show Real.pi * -β = -(Real.pi * β) by ring, Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

theorem model_h_le (sgn : Bool) (X H n : ℕ) (hX : 100 ≤ X) (β : ℝ) (h0 : 0 < |β|)
    (h1 : |β| ≤ 1 / 2) : ‖model_h sgn X H n β‖ ≤ 5 / (4 * (X : ℝ) * |β| ^ 3) := by
  have hs : 2 * |β| ≤ |Real.sin (Real.pi * β)| := model_sin_lower β h1
  have hspos : 0 < |Real.sin (Real.pi * β)| := by linarith
  have hsne : Real.sin (Real.pi * β) ≠ 0 := abs_pos.mp hspos
  have hT : ‖TH H (if sgn then -β else β)‖ ≤ 1 / |Real.sin (Real.pi * β)| := by
    cases sgn
    · simpa using model_TH_le H β hsne
    · have hsne' : Real.sin (Real.pi * -β) ≠ 0 := by
        rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.mpr hsne
      have := model_TH_le H (-β) hsne'
      rw [mul_neg, Real.sin_neg, abs_neg] at this
      simpa using this
  have hV := SingleN2sMain.norm_vSum_le_inv_sin_sq hX hsne
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  unfold model_h
  rw [norm_mul, norm_mul, SingleN2sMain.norm_e, mul_one]
  calc _ ≤ (1 / |Real.sin (Real.pi * β)|) * (10 / ((X : ℝ) * |Real.sin (Real.pi * β)| ^ 2)) :=
        mul_le_mul hT hV (norm_nonneg _) (by positivity)
    _ = 10 / ((X : ℝ) * |Real.sin (Real.pi * β)| ^ 3) := by field_simp
    _ ≤ 10 / ((X : ℝ) * (2 * |β|) ^ 3) := by gcongr
    _ = 5 / (4 * (X : ℝ) * |β| ^ 3) := by field_simp; ring

theorem model_int_e (j : ℤ) :
    ∫ β in (-1/2 : ℝ)..(1/2), SingleN2sMain.e ((j : ℝ) * β) = if j = 0 then 1 else 0 := by
  have h := intervalIntegral.integral_comp_sub_right
    (fun β : ℝ => SingleN2sMain.e ((j : ℝ) * β)) (1/2 : ℝ) (a := 0) (b := 1)
  have hl : (0:ℝ) - 1/2 = -1/2 := by norm_num
  have hr : (1:ℝ) - 1/2 = 1/2 := by norm_num
  rw [hl, hr] at h
  rw [← h]
  have : ∀ x : ℝ, SingleN2sMain.e ((j:ℝ) * (x - 1/2)) =
      SingleN2sMain.e ((j:ℝ) * x) * SingleN2sMain.e (-((j:ℝ)/2)) := by
    intro x; rw [← SingleN2sMain.e_add]; congr 1; ring
  simp only [this]
  rw [intervalIntegral.integral_mul_const, SingleN2sMain.integral_e_int]
  split_ifs with hj
  · subst hj; simp [SingleN2sMain.e_zero]
  · simp

theorem model_delta (X : ℕ) (hX : 1 ≤ X) (c : ℤ) :
    ∑ m ∈ Finset.Icc 1 X, (SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) : ℂ) *
      (if (m : ℤ) - c = 0 then (1:ℂ) else 0) = (SingleN2sMain.tentW ((c : ℝ) / (X : ℝ)) : ℂ) := by
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX
  by_cases hc : 1 ≤ c ∧ c ≤ X
  · obtain ⟨m0, rfl⟩ : ∃ m0 : ℕ, c = m0 := ⟨c.toNat, by omega⟩
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m _ hm; rw [if_neg (by omega)]; simp
    · intro hm; exfalso; apply hm; simp only [Finset.mem_Icc]; omega
  · rw [Finset.sum_eq_zero]
    · have : SingleN2sMain.tentW ((c:ℝ)/X) = 0 := by
        rcases not_and_or.mp hc with h | h
        · apply SingleN2sMain.tentW_eq_zero_of_le
          have h' : (c:ℝ) ≤ 0 := by exact_mod_cast (by omega : c ≤ 0)
          have : (c:ℝ)/X ≤ 0 := div_nonpos_of_nonpos_of_nonneg h' hXpos.le
          linarith
        · apply SingleN2sMain.tentW_eq_zero_of_ge
          have h' : (X:ℝ) ≤ c := by exact_mod_cast (by omega : (X:ℤ) ≤ c)
          rw [le_div_iff₀ hXpos]; linarith
      rw [this]; simp
    · intro m hm; simp only [Finset.mem_Icc] at hm; rw [if_neg (by omega)]; simp

theorem model_J_gen (σ : ℤ) (X H n : ℕ) (hX : 1 ≤ X) :
    ∫ β in (-1/2 : ℝ)..(1/2), TH H ((σ : ℝ) * β) * SingleN2sMain.vSum X β *
        SingleN2sMain.e (-((n : ℝ) * β)) =
      ∑ k ∈ Finset.Icc 1 H,
        (SingleN2sMain.tentW ((((n : ℤ) - σ * (k : ℤ) : ℤ) : ℝ) / (X : ℝ)) : ℂ) := by
  have hexp : ∀ β : ℝ, TH H ((σ : ℝ) * β) * SingleN2sMain.vSum X β *
      SingleN2sMain.e (-((n : ℝ) * β)) =
      ∑ k ∈ Finset.Icc 1 H, ∑ m ∈ Finset.Icc 1 X, (SingleN2sMain.tentW ((m : ℝ) / (X : ℝ)) : ℂ) *
        SingleN2sMain.e ((((m : ℤ) - ((n : ℤ) - σ * (k : ℤ)) : ℤ) : ℝ) * β) := by
    intro β
    unfold TH SingleN2sMain.vSum
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have : ((((m : ℤ) - ((n : ℤ) - σ * (k : ℤ)) : ℤ) : ℝ) * β) =
        (k : ℝ) * ((σ : ℝ) * β) + ((m : ℝ) * β + -((n : ℝ) * β)) := by push_cast; ring
    rw [this, SingleN2sMain.e_add, SingleN2sMain.e_add]; ring
  simp only [hexp]
  have hci : ∀ j : ℤ, Continuous (fun β : ℝ => SingleN2sMain.e ((j : ℝ) * β)) := fun j =>
    SingleN2sMain.continuous_e.comp (continuous_const.mul continuous_id)
  rw [model_int_sum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [model_int_sum]
    · simp only [intervalIntegral.integral_const_mul, model_int_e]
      exact model_delta X hX _
    · intro m _; exact (continuous_const.mul (hci _)).intervalIntegrable _ _
  · intro k _
    exact model_iisum _ _ _ _ (fun m _ => (continuous_const.mul (hci _)).intervalIntegrable _ _)

theorem model_J (sgn : Bool) (X H n : ℕ) (hX : 1 ≤ X) :
    ∫ β in (-1/2 : ℝ)..(1/2), model_h sgn X H n β = ((Js sgn X H n : ℝ) : ℂ) := by
  cases sgn
  · have h1 : ∀ β : ℝ, model_h false X H n β = TH H (((1:ℤ):ℝ) * β) * SingleN2sMain.vSum X β *
        SingleN2sMain.e (-((n : ℝ) * β)) := by intro β; simp [model_h]
    simp only [h1, model_J_gen 1 X H n hX, Js, Jm, Bool.false_eq_true, if_false]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1; congr 1; push_cast; ring
  · have h1 : ∀ β : ℝ, model_h true X H n β = TH H (((-1:ℤ):ℝ) * β) * SingleN2sMain.vSum X β *
        SingleN2sMain.e (-((n : ℝ) * β)) := by intro β; simp [model_h]
    simp only [h1, model_J_gen (-1) X H n hX, Js, Jp, if_true]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1; congr 1; push_cast; ring

theorem model_tail (sgn : Bool) (X H n : ℕ) (hX : 100 ≤ X) (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1/2) :
    ‖(∫ β in (-r)..r, model_h sgn X H n β) - ((Js sgn X H n : ℝ) : ℂ)‖ ≤
      5 / (4 * (X:ℝ) * r ^ 2) := by
  have hc := model_h_cont sgn X H n
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hJ := model_J sgn X H n (by omega)
  have hsplit : (∫ β in (-1/2:ℝ)..(1/2), model_h sgn X H n β) =
      (∫ β in (-1/2:ℝ)..(-r), model_h sgn X H n β) + (∫ β in (-r)..r, model_h sgn X H n β) +
        ∫ β in r..(1/2), model_h sgn X H n β := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hnot : (0:ℝ) ∉ Set.uIcc r (1/2) := by
    rw [Set.uIcc_of_le hr]; intro h; linarith [h.1]
  have hgint : IntervalIntegrable (fun t : ℝ => 5 / (4 * (X:ℝ)) * t ^ (-3 : ℤ))
      MeasureTheory.volume r (1/2) :=
    (intervalIntegral.intervalIntegrable_zpow (Or.inr hnot)).const_mul _
  have hgval : ∫ t in r..(1/2), 5 / (4 * (X:ℝ)) * t ^ (-3 : ℤ) ≤ 5 / (8 * (X:ℝ) * r ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hnot⟩)]
    have e1 : (-3:ℤ) + 1 = -2 := by norm_num
    rw [e1, zpow_neg, zpow_neg, zpow_two, zpow_two]
    have : 5 / (4 * (X:ℝ)) * (((1/2:ℝ) * (1/2))⁻¹ - (r * r)⁻¹) / (((-2:ℤ):ℝ)) =
        5 / (8 * (X:ℝ) * r ^ 2) - 5 / (2 * X) := by
      push_cast; field_simp; ring
    have hp : 0 < 5 / (2 * (X:ℝ)) := by positivity
    rw [mul_div_assoc] at this
    linarith
  have hpt : ∀ t ∈ Set.Ioc r (1/2), ∀ γ : ℝ, |γ| = t →
      ‖model_h sgn X H n γ‖ ≤ 5 / (4 * (X:ℝ)) * t ^ (-3 : ℤ) := by
    intro t ht γ hγ
    have ht0 : 0 < t := by linarith [ht.1]
    have := model_h_le sgn X H n hX γ (by rw [hγ]; exact ht0) (by rw [hγ]; exact ht.2)
    rw [hγ] at this
    rw [zpow_neg, zpow_ofNat]
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have hB : ‖∫ β in r..(1/2), model_h sgn X H n β‖ ≤ 5 / (8 * (X:ℝ) * r ^ 2) := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le hr
      (Filter.Eventually.of_forall (fun t ht => hpt t ht t ?_)) hgint) hgval
    exact abs_of_pos (by linarith [ht.1])
  have hA' : (∫ β in (-1/2:ℝ)..(-r), model_h sgn X H n β) =
      ∫ β in r..(1/2), model_h sgn X H n (-β) := by
    have : (-1/2:ℝ) = -(1/2) := by norm_num
    rw [this]
    exact (intervalIntegral.integral_comp_neg (a := r) (b := 1/2)
      (fun β => model_h sgn X H n β)).symm
  have hA : ‖∫ β in (-1/2:ℝ)..(-r), model_h sgn X H n β‖ ≤ 5 / (8 * (X:ℝ) * r ^ 2) := by
    rw [hA']
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le hr
      (Filter.Eventually.of_forall (fun t ht => hpt t ht (-t) ?_)) hgint) hgval
    rw [abs_neg]; exact abs_of_pos (by linarith [ht.1])
  rw [← hJ, hsplit]
  have : (∫ β in (-r)..r, model_h sgn X H n β) - ((∫ β in (-1/2:ℝ)..(-r), model_h sgn X H n β) +
      (∫ β in (-r)..r, model_h sgn X H n β) + ∫ β in r..(1/2), model_h sgn X H n β) =
      -((∫ β in (-1/2:ℝ)..(-r), model_h sgn X H n β) + ∫ β in r..(1/2), model_h sgn X H n β) := by
    ring
  rw [this, norm_neg]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 5 / (8 * (X:ℝ) * r ^ 2) + 5 / (8 * (X:ℝ) * r ^ 2) := add_le_add hA hB
    _ = _ := by field_simp; ring

theorem model_ind_eq (F : ℝ → ℂ) (c r : ℝ) (n : ℕ) (t : ℝ) :
    Set.indicator {s : ℝ | |s - c| ≤ r} (fun s => F (s - c)) t * SingleN2sMain.e (-((n : ℝ) * t)) =
      Set.indicator (Set.Icc (c - r) (c + r))
        (fun s => F (s - c) * SingleN2sMain.e (-((n : ℝ) * s))) t := by
  have hS : {s : ℝ | |s - c| ≤ r} = Set.Icc (c - r) (c + r) := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hS]; unfold Set.indicator; split_ifs <;> simp

theorem model_ind_int (F : ℝ → ℂ) (hF : Continuous F) (c r : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t => Set.indicator {s : ℝ | |s - c| ≤ r} (fun s => F (s - c)) t *
      SingleN2sMain.e (-((n : ℝ) * t))) MeasureTheory.volume 0 1 := by
  simp only [model_ind_eq F c r n]
  have hG : Continuous (fun s => F (s - c) * SingleN2sMain.e (-((n : ℝ) * s))) :=
    (hF.comp (continuous_id.sub continuous_const)).mul
      (SingleN2sMain.continuous_e.comp (by fun_prop))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((hG.intervalIntegrable 0 1).1).indicator measurableSet_Icc

theorem model_ind_integral (F : ℝ → ℂ) (c r lo hi : ℝ) (n : ℕ) (hlh : lo ≤ hi)
    (hset : (Set.Ioc (0:ℝ) 1 ∩ Set.Icc (c - r) (c + r)) =ᵐ[MeasureTheory.volume] Set.Ioc lo hi) :
    ∫ t in (0:ℝ)..1, Set.indicator {s : ℝ | |s - c| ≤ r} (fun s => F (s - c)) t *
        SingleN2sMain.e (-((n : ℝ) * t)) =
      ∫ β in (lo - c)..(hi - c), F β * SingleN2sMain.e (-((n : ℝ) * (β + c))) := by
  simp only [model_ind_eq F c r n]
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_congr_set hset, ← intervalIntegral.integral_of_le hlh]
  have h := intervalIntegral.integral_comp_sub_right
    (fun β => F β * SingleN2sMain.e (-((n : ℝ) * (β + c)))) c (a := lo) (b := hi)
  rw [← h]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [sub_add_cancel]

/-- One arc term of the Fourier coefficient of Fmod. -/
noncomputable def model_T (sgn : Bool) (X H Q n q a : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, Set.indicator {s : ℝ | |s - (a : ℝ) / (q : ℝ)| ≤ arcRad Q H q}
    (fun s => arcModel sgn X H q (s - (a : ℝ) / (q : ℝ))) t * SingleN2sMain.e (-((n : ℝ) * t))

theorem model_Fmod_sum (sgn : Bool) (X H Q n : ℕ) :
    (∫ t in (0:ℝ)..1, Fmod sgn X H Q t * SingleN2sMain.e (-((n : ℝ) * t))) =
      ∑ x ∈ arcIdx Q, model_T sgn X H Q n x.1 x.2 := by
  unfold Fmod
  simp only [Finset.sum_mul]
  rw [model_int_sum]
  · rfl
  · intro x _
    exact model_ind_int _ (model_arcModel_cont sgn X H x.1) _ _ n

theorem model_arc_ge2 (sgn : Bool) (X H Q n q a : ℕ) (ha1 : 1 ≤ a) (haq : a + 1 ≤ q)
    (hQH : Q < H) :
    model_T sgn X H Q n q a = ((mu2phi q : ℝ) : ℂ) *
      SingleN2sMain.e (-((n : ℝ) * ((a : ℝ) / (q : ℝ)))) *
      ∫ β in (-arcRad Q H q)..(arcRad Q H q), model_h sgn X H n β := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hQH' : (Q:ℝ) < H := by exact_mod_cast hQH
  have ha1' : (1:ℝ) ≤ a := by exact_mod_cast ha1
  have haq' : (a:ℝ) + 1 ≤ q := by exact_mod_cast haq
  have hr0 : 0 ≤ arcRad Q H q := by unfold arcRad; positivity
  have hlo : 0 < (a : ℝ) / (q : ℝ) - arcRad Q H q := by
    unfold arcRad
    rw [show (a : ℝ) / (q : ℝ) - (Q : ℝ) / ((q : ℝ) * (H : ℝ)) = ((a : ℝ) * H - Q) / (q * H) by
      field_simp]
    apply div_pos _ (by positivity)
    nlinarith
  have hhi : (a : ℝ) / (q : ℝ) + arcRad Q H q < 1 := by
    unfold arcRad
    rw [show (a : ℝ) / (q : ℝ) + (Q : ℝ) / ((q : ℝ) * (H : ℝ)) = ((a : ℝ) * H + Q) / (q * H) by
      field_simp, div_lt_one (by positivity)]
    nlinarith
  have hset : Set.Ioc (0:ℝ) 1 ∩ Set.Icc ((a : ℝ) / (q : ℝ) - arcRad Q H q)
      ((a : ℝ) / (q : ℝ) + arcRad Q H q) =
      Set.Icc ((a : ℝ) / (q : ℝ) - arcRad Q H q) ((a : ℝ) / (q : ℝ) + arcRad Q H q) := by
    apply Set.inter_eq_right.mpr
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold model_T
  rw [model_ind_integral _ _ _ ((a : ℝ) / (q : ℝ) - arcRad Q H q) ((a : ℝ) / (q : ℝ) + arcRad Q H q)
    n (by linarith) (by rw [hset]; exact MeasureTheory.Ioc_ae_eq_Icc.symm)]
  rw [show (a : ℝ) / (q : ℝ) - arcRad Q H q - (a : ℝ) / (q : ℝ) = -arcRad Q H q by ring,
    show (a : ℝ) / (q : ℝ) + arcRad Q H q - (a : ℝ) / (q : ℝ) = arcRad Q H q by ring]
  have : ∀ β : ℝ, arcModel sgn X H q β * SingleN2sMain.e (-((n : ℝ) * (β + (a : ℝ) / (q : ℝ)))) =
      (((mu2phi q : ℝ) : ℂ) * SingleN2sMain.e (-((n : ℝ) * ((a : ℝ) / (q : ℝ))))) *
        model_h sgn X H n β := by
    intro β
    rw [show -((n : ℝ) * (β + (a : ℝ) / (q : ℝ))) = -((n : ℝ) * β) + -((n : ℝ) * ((a : ℝ) / (q : ℝ)))
      by ring, SingleN2sMain.e_add]
    unfold arcModel model_h; ring
  simp only [this, intervalIntegral.integral_const_mul]

theorem model_T_zero (sgn : Bool) (X H Q n : ℕ) (hr0 : 0 ≤ arcRad Q H 1) (hr1 : arcRad Q H 1 < 1) :
    model_T sgn X H Q n 1 0 =
      ∫ β in (0:ℝ)..(arcRad Q H 1), arcModel sgn X H 1 β * SingleN2sMain.e (-((n : ℝ) * β)) := by
  unfold model_T
  have hc : ((0:ℕ):ℝ) / ((1:ℕ):ℝ) = 0 := by simp
  rw [model_ind_integral _ _ _ 0 (arcRad Q H 1) n hr0 ?_]
  · rw [hc]; simp only [sub_zero, add_zero]
  · rw [hc]
    have : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (0 - arcRad Q H 1) (0 + arcRad Q H 1) = Set.Ioc 0 (arcRad Q H 1) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, _, h4⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
    rw [this]

theorem model_T_one (sgn : Bool) (X H Q n : ℕ) (hr0 : 0 ≤ arcRad Q H 1) (hr1 : arcRad Q H 1 < 1) :
    model_T sgn X H Q n 1 1 =
      ∫ β in (-arcRad Q H 1)..0, arcModel sgn X H 1 β * SingleN2sMain.e (-((n : ℝ) * β)) := by
  unfold model_T
  have hc : ((1:ℕ):ℝ) / ((1:ℕ):ℝ) = 1 := by simp
  rw [model_ind_integral _ _ _ (1 - arcRad Q H 1) 1 n (by linarith) ?_]
  · rw [hc, show (1:ℝ) - arcRad Q H 1 - 1 = -arcRad Q H 1 by ring, sub_self]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    congr 1
    rw [show -((n : ℝ) * (t + 1)) = -((n : ℝ) * t) + (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring,
      SingleN2sMain.e_periodic]
  · rw [hc]
    have : Set.Ioc (0:ℝ) 1 ∩ Set.Icc (1 - arcRad Q H 1) (1 + arcRad Q H 1) =
        Set.Icc (1 - arcRad Q H 1) 1 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩
    rw [this]; exact MeasureTheory.Ioc_ae_eq_Icc.symm

theorem model_ram (Q q n : ℕ) (hq : 2 ≤ q) (hqQ : q ≤ Q) (hsq : Squarefree q) :
    ∑ a ∈ Finset.range (Q + 1), (if a ≤ q ∧ Nat.Coprime a q then
      SingleN2sMain.e (-((n : ℝ) * ((a : ℝ) / (q : ℝ)))) else 0) = ((cq q n : ℝ) : ℂ) := by
  rw [← Finset.sum_filter]
  have hset : (Finset.range (Q + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q) =
      (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨_, h2, h3⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      rcases Nat.eq_zero_or_pos a with rfl | h
      · rw [Nat.coprime_zero_left] at h3; omega
      · exact h
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h2, h3⟩
  rw [hset]
  have hR := SingleN2sMain.ramanujanSum_squarefree hsq n
  unfold SingleN2sMain.ramanujanSum at hR
  have hc : ∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
      SingleN2sMain.e (-((n : ℝ) * ((b : ℝ) / (q : ℝ)))) =
      starRingEnd ℂ (∑ b ∈ (Finset.Icc 1 q).filter (fun b => Nat.Coprime b q),
        SingleN2sMain.e (((b * n : ℕ) : ℝ) / (q : ℝ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← SingleN2sMain.e_neg]; congr 1; push_cast; ring
  rw [hc, hR]
  simp only [map_mul, Complex.conj_ofReal]
  unfold cq
  push_cast
  ring

theorem model_q (sgn : Bool) (X H Q n q : ℕ) (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hQH : Q < H) :
    ∑ a ∈ Finset.range (Q + 1), (if a ≤ q ∧ Nat.Coprime a q then model_T sgn X H Q n q a else 0) =
      ((mu2phi q * cq q n : ℝ) : ℂ) *
        ∫ β in (-arcRad Q H q)..(arcRad Q H q), model_h sgn X H n β := by
  have hr0 : 0 ≤ arcRad Q H q := by unfold arcRad; positivity
  rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | hq2
  · have hr1 : arcRad Q H 1 < 1 := by
      have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
      have hQH' : (Q:ℝ) < H := by exact_mod_cast hQH
      unfold arcRad; rw [div_lt_one (by positivity)]; push_cast; linarith
    rw [← Finset.sum_filter]
    have hf : (Finset.range (Q + 1)).filter (fun a => a ≤ 1 ∧ Nat.Coprime a 1) = {0, 1} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, Nat.coprime_one_right_eq_true, and_true]; omega
    have hc : Continuous (fun β : ℝ => arcModel sgn X H 1 β * SingleN2sMain.e (-((n : ℝ) * β))) :=
      (model_arcModel_cont sgn X H 1).mul
        (SingleN2sMain.continuous_e.comp (show Continuous (fun β : ℝ => -((n : ℝ) * β)) by fun_prop))
    rw [hf, Finset.sum_pair (by norm_num), model_T_zero sgn X H Q n hr0 hr1,
      model_T_one sgn X H Q n hr0 hr1, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
    have h1 : mu2phi 1 * cq 1 n = 1 := by simp [mu2phi, cq]
    have h2 : mu2phi 1 = 1 := by simp [mu2phi]
    simp only [model_arcModel_h, intervalIntegral.integral_const_mul]
    rw [h1, h2]
  · have hterm : ∀ a ∈ Finset.range (Q + 1),
        (if a ≤ q ∧ Nat.Coprime a q then model_T sgn X H Q n q a else 0) =
        (((mu2phi q : ℝ) : ℂ) * ∫ β in (-arcRad Q H q)..(arcRad Q H q), model_h sgn X H n β) *
          (if a ≤ q ∧ Nat.Coprime a q then
            SingleN2sMain.e (-((n : ℝ) * ((a : ℝ) / (q : ℝ)))) else 0) := by
      intro a _
      split_ifs with h
      · have ha1 : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · have := h.2; rw [Nat.coprime_zero_left] at this; omega
          · exact ha
        have ha2 : a + 1 ≤ q := by
          by_contra hc
          have hqa : a = q := by omega
          have := h.2; rw [hqa, Nat.coprime_self] at this; omega
        rw [model_arc_ge2 sgn X H Q n q a ha1 ha2 hQH]; ring
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    by_cases hsq : Squarefree q
    · rw [model_ram Q q n hq2 hqQ hsq]; push_cast; ring
    · have h0 : mu2phi q = 0 := by
        simp [mu2phi, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp [h0]

theorem model_W_le (q n : ℕ) (hq : 1 ≤ q) : |mu2phi q * cq q n| ≤ 1 := by
  unfold mu2phi cq
  have hg : Nat.gcd q n ∣ q := Nat.gcd_dvd_left q n
  have hφq : (1:ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφg : (Nat.totient (Nat.gcd q n) : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hg)
  have hμ1 : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hμ2 : |((ArithmeticFunction.moebius (q / Nat.gcd q n) : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hA0 : 0 ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 := sq_nonneg _
  have hA1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact hμ1
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hA0 (by positivity)),
    abs_of_nonneg (show (0:ℝ) ≤ (Nat.totient (Nat.gcd q n) : ℝ) from Nat.cast_nonneg _)]
  calc _ ≤ 1 / (Nat.totient q : ℝ) ^ 2 * (1 * (Nat.totient q : ℝ)) := by gcongr
    _ = 1 / (Nat.totient q : ℝ) := by field_simp
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hφq


/-- Fourier coefficient of the major-arc model: truncated singular series times J. -/
theorem Fmod_coeff (sgn : Bool) (X H Q n : ℕ) (hQ : 1 ≤ Q) (hX : 100 ≤ X) (hH : 2 * Q ≤ H) :
    ‖(∫ t in (0:ℝ)..1, Fmod sgn X H Q t * SingleN2sMain.e (-((n : ℝ) * t))) -
        ((sQ Q n * Js sgn X H n : ℝ) : ℂ)‖ ≤ 2 * (Q : ℝ) * (H : ℝ) ^ 2 / (X : ℝ) := by
  have hQH : Q < H := by omega
  have hXpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hHr : 2 * (Q:ℝ) ≤ H := by exact_mod_cast hH
  rw [model_Fmod_sum]
  unfold arcIdx
  rw [Finset.sum_filter, Finset.sum_product]
  rw [Finset.sum_congr rfl (fun q hq => model_q sgn X H Q n q (Finset.mem_Icc.mp hq).1
    (Finset.mem_Icc.mp hq).2 hQH)]
  have hJ : ((sQ Q n * Js sgn X H n : ℝ) : ℂ) =
      ∑ q ∈ Finset.Icc 1 Q, ((mu2phi q * cq q n : ℝ) : ℂ) * ((Js sgn X H n : ℝ) : ℂ) := by
    unfold sQ; push_cast; rw [Finset.sum_mul]
  rw [hJ, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, ‖(((mu2phi q * cq q n : ℝ) : ℂ) *
        ∫ β in (-arcRad Q H q)..(arcRad Q H q), model_h sgn X H n β) -
        ((mu2phi q * cq q n : ℝ) : ℂ) * ((Js sgn X H n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, 5 * (H : ℝ) ^ 2 / (4 * X) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hqQ := (Finset.mem_Icc.mp hq).2
      have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hqQ' : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
      have hr0 : 0 < arcRad Q H q := by unfold arcRad; positivity
      have hq1r : (1:ℝ) ≤ q := by exact_mod_cast hq1
      have hHq : (H:ℝ) ≤ q * H := by nlinarith
      have hr1 : arcRad Q H q ≤ 1 / 2 := by
        unfold arcRad; rw [div_le_iff₀ (by positivity)]; nlinarith
      have hr2 : 1 / (H : ℝ) ≤ arcRad Q H q := by
        unfold arcRad; rw [div_le_div_iff₀ hH0 (by positivity)]; nlinarith
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ 1 * (5 / (4 * (X:ℝ) * arcRad Q H q ^ 2)) :=
            mul_le_mul (model_W_le q n hq1) (model_tail sgn X H n hX _ hr0 hr1) (norm_nonneg _)
              zero_le_one
        _ ≤ 1 * (5 / (4 * (X:ℝ) * (1 / (H:ℝ)) ^ 2)) := by gcongr
        _ = 5 * (H : ℝ) ^ 2 / (4 * X) := by field_simp
    _ = (Q : ℝ) * (5 * (H : ℝ) ^ 2 / (4 * X)) := by simp
    _ ≤ 2 * (Q : ℝ) * (H : ℝ) ^ 2 / (X : ℝ) := by
      rw [show (Q : ℝ) * (5 * (H : ℝ) ^ 2 / (4 * X)) = (5 / 8) * (2 * (Q : ℝ) * (H : ℝ) ^ 2 / (X : ℝ))
        by field_simp; ring]
      have : 0 ≤ 2 * (Q : ℝ) * (H : ℝ) ^ 2 / (X : ℝ) := by positivity
      linarith

/-- Lower bound for the main-term kernels in the middle third. -/
theorem J_lower (X H n : ℕ) (hX : 1 ≤ X) (h50 : 50 * H ≤ X) (h1 : X ≤ 3 * n) (h2 : 3 * n ≤ 2 * X) :
    (H : ℝ) / 3 ≤ Jm X H n ∧ (H : ℝ) / 3 ≤ Jp X H n := by
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX
  have hXr : (50:ℝ) * H ≤ X := by exact_mod_cast h50
  have h1r : (X:ℝ) ≤ 3 * n := by exact_mod_cast h1
  have h2r : 3 * (n:ℝ) ≤ 2 * X := by exact_mod_cast h2
  have key : ∀ y : ℝ, |y - (n:ℝ)| ≤ H → 1/3 ≤ SingleN2sMain.tentW (y / X) := by
    intro y hy
    unfold SingleN2sMain.tentW
    apply le_max_of_le_right
    have hy' := abs_le.mp hy
    have hyx : (y / X - 1/2) * X = y - X / 2 := by field_simp
    have hb : |y / X - 1/2| ≤ 1/6 + 1/50 := by
      rw [abs_le]
      constructor
      · have : (-(1/6 + 1/50)) * (X:ℝ) ≤ (y / X - 1/2) * X := by rw [hyx]; linarith
        exact le_of_mul_le_mul_right this hXpos
      · have : (y / X - 1/2) * X ≤ (1/6 + 1/50) * (X:ℝ) := by rw [hyx]; linarith
        exact le_of_mul_le_mul_right this hXpos
    linarith
  have hk : ∀ k ∈ Finset.Icc 1 H, |(k:ℝ)| ≤ H := by
    intro k hk
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hsum : (H : ℝ) / 3 = ∑ k ∈ Finset.Icc 1 H, (1/3 : ℝ) := by simp; ring
  constructor
  · unfold Jm; rw [hsum]
    refine Finset.sum_le_sum (fun k hk' => key _ ?_)
    rw [show (n:ℝ) - k - n = -k by ring, abs_neg]; exact hk k hk'
  · unfold Jp; rw [hsum]
    refine Finset.sum_le_sum (fun k hk' => key _ ?_)
    rw [show (n:ℝ) + k - n = k by ring]; exact hk k hk'


-- @@ singular

/-- Truncated twin product through P. -/
noncomputable def singular_C2P (P : ℕ) : ℝ := ∏ p ∈ Finset.range (P+1), twinF p

theorem singular_twin_factor_bounds (p : ℕ) (hp : 3 ≤ p) :
    0 < 1 - 1/((p : ℝ)-1)^2 ∧ 1 - 1/((p : ℝ)-1)^2 ≤ 1 := by
  have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have h4 : (4:ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith
  constructor
  · have h5 : 1/((p : ℝ)-1)^2 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · have h5 : 0 ≤ 1/((p : ℝ)-1)^2 := by positivity
    linarith

theorem singular_twin_pos_le (p : ℕ) : 0 < twinF p ∧ twinF p ≤ 1 := by
  unfold twinF
  split_ifs with h
  · exact singular_twin_factor_bounds p h.2
  · exact ⟨one_pos, le_refl _⟩

theorem singular_twin_ge_factor (N : ℕ) : 1 - 1/((N:ℝ)-1)^2 ≤ twinF N := by
  unfold twinF
  split_ifs with h
  · exact le_refl _
  · have h5 : 0 ≤ 1/((N:ℝ)-1)^2 := by positivity
    linarith

theorem singular_twin_defect_le (p : ℕ) : 1 - twinF p ≤ 4 * (1 / (p:ℝ)^2) := by
  unfold twinF
  split_ifs with h
  · have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h.2
    have hp0 : (0:ℝ) < (p:ℝ)^2 := by positivity
    have hq0 : (0:ℝ) < ((p:ℝ)-1)^2 := by nlinarith
    have h5 : 1 / ((p:ℝ)-1)^2 ≤ 4 * (1/(p:ℝ)^2) := by
      rw [div_le_iff₀ hq0, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hp0]
      nlinarith
    linarith
  · have h5 : (0:ℝ) ≤ 4 * (1 / (p:ℝ)^2) := by positivity
    linarith

theorem singular_twin_multipliable : Multipliable twinF := by
  have hs : Summable (fun p : ℕ => ‖(1 - twinF p)‖) := by
    have hmaj : Summable (fun n : ℕ => 4 * (1 / (n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) hmaj
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(singular_twin_pos_le p).2])]
    exact singular_twin_defect_le p
  have h := multipliable_one_sub_of_summable hs
  have he : (fun p : ℕ => 1 - (1 - twinF p)) = twinF := by
    funext p; ring
  rw [he] at h
  exact h

theorem singular_twin_prod_antitone : Antitone (fun n : ℕ => ∏ i ∈ Finset.range n, twinF i) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Finset.prod_range_succ]
  have hpos : 0 ≤ ∏ i ∈ Finset.range n, twinF i :=
    Finset.prod_nonneg (fun i _ => (singular_twin_pos_le i).1.le)
  exact mul_le_of_le_one_right hpos (singular_twin_pos_le n).2

theorem singular_twin_tendsto : Filter.Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n, twinF i)
    Filter.atTop (nhds C2) :=
  singular_twin_multipliable.hasProd.tendsto_prod_nat

theorem singular_twin_tail (P : ℕ) (hP : 2 ≤ P) (N : ℕ) (hN : P + 1 ≤ N) :
    ((P:ℝ)-1)/P * (((N:ℝ)-1)/((N:ℝ)-2)) ≤ ∏ i ∈ Finset.Ico (P+1) N, twinF i := by
  have hP2 : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.prod_empty]
    push_cast
    have h1 : (P:ℝ) + 1 - 1 = P := by ring
    have h2 : (P:ℝ) + 1 - 2 = P - 1 := by ring
    rw [h1, h2]
    have hne : (P:ℝ) ≠ 0 := by linarith
    have hne2 : (P:ℝ) - 1 ≠ 0 := by linarith
    apply le_of_eq
    field_simp
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN]
    have hN3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hk := singular_twin_ge_factor N
    have hprod : 0 ≤ ∏ i ∈ Finset.Ico (P+1) N, twinF i :=
      Finset.prod_nonneg (fun i _ => (singular_twin_pos_le i).1.le)
    have hfac : 0 ≤ 1 - 1/((N:ℝ)-1)^2 := (singular_twin_factor_bounds N (by omega)).1.le
    have hne1 : (N:ℝ) - 1 ≠ 0 := by linarith
    have hne2 : (N:ℝ) - 2 ≠ 0 := by linarith
    have hne : (P:ℝ) ≠ 0 := by linarith
    calc ((P:ℝ)-1)/P * ((((N+1:ℕ):ℝ)-1)/(((N+1:ℕ):ℝ)-2))
        = (((P:ℝ)-1)/P * (((N:ℝ)-1)/((N:ℝ)-2))) * (1 - 1/((N:ℝ)-1)^2) := by
          push_cast
          have h1 : (N:ℝ) + 1 - 1 = N := by ring
          have h2 : (N:ℝ) + 1 - 2 = N - 1 := by ring
          rw [h1, h2]
          field_simp
          ring
      _ ≤ (∏ i ∈ Finset.Ico (P+1) N, twinF i) * twinF N := mul_le_mul ih hk hfac hprod

theorem singular_C2P_pos (P : ℕ) : 0 < singular_C2P P :=
  Finset.prod_pos (fun p _ => (singular_twin_pos_le p).1)

theorem singular_C2_le_C2P (P : ℕ) : C2 ≤ singular_C2P P := by
  exact singular_twin_prod_antitone.le_of_tendsto singular_twin_tendsto (P + 1)

theorem singular_C2P_mul_le_C2 (P : ℕ) (hP : 2 ≤ P) : singular_C2P P * (1 - 2 / (P:ℝ)) ≤ C2 := by
  refine ge_of_tendsto singular_twin_tendsto (Filter.eventually_atTop.mpr ⟨P + 1, fun N hN => ?_⟩)
  have hP2 : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hN3 : (P:ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hsplit := Finset.prod_range_mul_prod_Ico twinF hN
  rw [← hsplit]
  change singular_C2P P * (1 - 2 / (P:ℝ)) ≤ singular_C2P P * ∏ i ∈ Finset.Ico (P+1) N, twinF i
  refine mul_le_mul_of_nonneg_left ?_ (singular_C2P_pos P).le
  refine le_trans ?_ (singular_twin_tail P hP N hN)
  have hP0 : (0:ℝ) < (P:ℝ) := by linarith
  have h1 : 1 - 2 / (P:ℝ) ≤ ((P:ℝ)-1)/P := by
    rw [sub_div, div_self hP0.ne']
    have h2 : 1 / (P:ℝ) ≤ 2 / (P:ℝ) := div_le_div_of_nonneg_right (by norm_num) hP0.le
    linarith
  have h3 : (1:ℝ) ≤ ((N:ℝ)-1)/((N:ℝ)-2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h4 : (0:ℝ) ≤ ((P:ℝ)-1)/P := div_nonneg (by linarith) hP0.le
  calc 1 - 2 / (P:ℝ) ≤ ((P:ℝ)-1)/P := h1
    _ = ((P:ℝ)-1)/P * 1 := (mul_one _).symm
    _ ≤ ((P:ℝ)-1)/P * (((N:ℝ)-1)/((N:ℝ)-2)) := mul_le_mul_of_nonneg_left h3 h4

/-- C2 is larger than 1/2. -/
theorem singular_C2_gt_half : 1/2 < C2 := by
  have h1 := singular_C2P_mul_le_C2 10 (by norm_num)
  have h2 : singular_C2P 10 = (3/4) * (15/16) * (35/36) := by
    simp only [singular_C2P, Finset.prod_range_succ, Finset.prod_range_zero, twinF]
    norm_num
  rw [h2] at h1
  norm_num at h1
  linarith

/-- Value of the local term at a prime. -/
theorem singular_prime_val (p n : ℕ) (hp : p.Prime) :
    mu2phi p * cq p n = if p ∣ n then 1/((p:ℝ)-1) else -(1/((p:ℝ)-1)^2) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  have hphi : (Nat.totient p : ℝ) = (p:ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    simp
  have hmu : ((ArithmeticFunction.moebius p : ℤ) : ℝ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hp]
    simp
  unfold mu2phi cq
  split_ifs with hd
  · rw [Nat.gcd_eq_left hd, Nat.div_self hp.pos, hphi, hmu]
    simp
    field_simp
  · have hc : Nat.gcd p n = 1 := Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd)
    rw [hc, Nat.div_one, hphi, hmu]
    simp

/-- Multiplicativity of mu2phi * cq on coprime arguments. -/
theorem singular_mult (a r n : ℕ) (h : Nat.Coprime a r) :
    mu2phi (a * r) * cq (a * r) n = (mu2phi a * cq a n) * (mu2phi r * cq r n) := by
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  have g1 : Nat.gcd (a * r) n = Nat.gcd a n * Nat.gcd r n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n h, Nat.gcd_comm n a, Nat.gcd_comm n r]
  have hd1 : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  have hd2 : Nat.gcd r n ∣ r := Nat.gcd_dvd_left r n
  have g2 : (a * r) / (Nat.gcd a n * Nat.gcd r n) = (a / Nat.gcd a n) * (r / Nat.gcd r n) :=
    (Nat.div_mul_div_comm hd1 hd2).symm
  have hc1 : Nat.Coprime (a / Nat.gcd a n) (r / Nat.gcd r n) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hd2) h)
  have hc2 : Nat.Coprime (Nat.gcd a n) (Nat.gcd r n) :=
    Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right hd2 h)
  have hmu2 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc1
  unfold mu2phi cq
  rw [g1, g2, hmu, hmu2, Nat.totient_mul h, Nat.totient_mul hc2]
  push_cast
  ring

/-- Multiplicativity over a set of primes. -/
theorem singular_prod_mult (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    mu2phi (∏ p ∈ S, p) * cq (∏ p ∈ S, p) n = ∏ p ∈ S, (mu2phi p * cq p n) := by
  induction S using Finset.induction_on with
  | empty => simp [mu2phi, cq]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hc : Nat.Coprime a (∏ p ∈ S, p) := Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes hpa (hS' p hp)).mpr (fun h => ha (h ▸ hp)))
    rw [singular_mult a _ n hc, ih hS']

/-- The truncated singular series as a sum over sets of primes. -/
theorem singular_sQ_eq (Q n : ℕ) :
    sQ Q n = ∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
      (fun S => ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (mu2phi p * cq p n) := by
  unfold sQ
  symm
  have hpr : ∀ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
      (fun S => ∏ p ∈ S, p ≤ Q), ∀ p ∈ S, p.Prime := by
    intro S hS p hp
    have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    exact (Finset.mem_filter.mp (h1 hp)).2
  apply Finset.sum_bij_ne_zero (fun S _ _ => ∏ p ∈ S, p)
  · intro S hS _
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hpr S hS p hp).pos)
    exact Finset.mem_Icc.mpr ⟨hpos, (Finset.mem_filter.mp hS).2⟩
  · intro S1 h1 _ S2 h2 _ heq
    rw [← Nat.primeFactors_prod (hpr S1 h1), ← Nat.primeFactors_prod (hpr S2 h2)]
    exact congrArg Nat.primeFactors heq
  · intro q hq hne
    have hmu : ArithmeticFunction.moebius q ≠ 0 := by
      intro h
      apply hne
      simp [mu2phi, h]
    have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
    have hqe := Nat.prod_primeFactors_of_squarefree hsq
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    refine ⟨q.primeFactors, ?_, ?_, hqe⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by rw [hqe]; exact hqQ⟩
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp'.1⟩
      have := Nat.le_of_dvd (by omega) hp'.2.1
      omega
    · rw [← singular_prod_mult _ (fun p hp => (Nat.mem_primeFactors.mp hp).1), hqe]
      exact hne
  · intro S hS _
    exact (singular_prod_mult S (hpr S hS) n).symm

/-- Euler product = truncated series + tail. -/
theorem singular_E_eq (Q n : ℕ) :
    ∏ p ∈ (Finset.range (Q+1)).filter Nat.Prime, (1 + mu2phi p * cq p n) =
      sQ Q n + ∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
        (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (mu2phi p * cq p n) := by
  rw [Finset.prod_one_add, singular_sQ_eq, Finset.sum_filter_add_sum_filter_not]

/-- Local step of the finite Euler product identity. -/
theorem singular_local_step (n q : ℕ) (hn : 0 < n) (hq : 3 ≤ q) :
    (if q.Prime then 1 + mu2phi q * cq q n else 1) =
      twinF q * (if q ∈ n.primeFactors.filter (fun p => 2 < p) then
        ((q : ℝ)-1)/((q : ℝ)-2) else 1) := by
  have hq' : (3:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have h2 : (q:ℝ) - 2 ≠ 0 := by linarith
  have h2q : 2 < q := by omega
  by_cases hp : q.Prime
  · rw [singular_prime_val q n hp]
    by_cases hd : q ∣ n
    · have hmem : q ∈ n.primeFactors.filter (fun p => 2 < p) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩, h2q⟩
      simp only [twinF, hp, hd, hmem, h2q, and_self, ite_true]
      field_simp
      ring
    · have hmem : q ∉ n.primeFactors.filter (fun p => 2 < p) := fun h =>
        hd (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).2.1
      simp only [twinF, hp, hd, hmem, h2q, and_self, ite_true, ite_false]
      ring
  · have hmem : q ∉ n.primeFactors.filter (fun p => 2 < p) := fun h =>
      hp (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1
    simp only [twinF, hp, hmem, false_and, ite_false]
    ring

theorem singular_range_identity (n P : ℕ) (hn : 0 < n) (he : Even n) (hP : 2 ≤ P) :
    ∏ p ∈ Finset.range (P+1), (if p.Prime then 1 + mu2phi p * cq p n else 1) =
      2 * singular_C2P P * ∏ p ∈ Finset.range (P+1),
        (if p ∈ n.primeFactors.filter (fun p => 2 < p) then ((p : ℝ)-1)/((p : ℝ)-2) else 1) := by
  induction P, hP using Nat.le_induction with
  | base =>
    have he' : 2 ∣ n := even_iff_two_dvd.mp he
    have h2v : mu2phi 2 * cq 2 n = 1 := by
      rw [singular_prime_val 2 n Nat.prime_two]
      simp only [he', ite_true]
      norm_num
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, h2v, singular_C2P, twinF]
    norm_num [Finset.mem_filter]
  | succ k hk ih =>
    have hstep := singular_local_step n (k+1) hn (by omega)
    have hC : singular_C2P (k+1) = singular_C2P k * twinF (k+1) := by
      unfold singular_C2P
      rw [Finset.prod_range_succ]
    rw [Finset.prod_range_succ, ih, hstep, hC, Finset.prod_range_succ _ (k+1)]
    ring

theorem singular_finite_identity (n P : ℕ) (hn : 0 < n) (he : Even n) (hP : 2 ≤ P) :
    ∏ p ∈ (Finset.range (P+1)).filter Nat.Prime, (1 + mu2phi p * cq p n) =
      2 * singular_C2P P *
        ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P),
          ((p : ℝ)-1)/((p : ℝ)-2) := by
  have h1 : ∏ p ∈ (Finset.range (P+1)).filter Nat.Prime, (1 + mu2phi p * cq p n) =
      ∏ p ∈ Finset.range (P+1), (if p.Prime then 1 + mu2phi p * cq p n else 1) := by
    rw [Finset.prod_filter]
  have h2 : (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ P) =
      (Finset.range (P+1)).filter (fun p => p ∈ n.primeFactors.filter (fun p => 2 < p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨by omega, h⟩
    · rintro ⟨hp, h⟩
      exact ⟨h, by omega⟩
  rw [h1, h2, Finset.prod_filter]
  exact singular_range_identity n P hn he hP

theorem singular_factor_bounds (p P : ℕ) (hP : 2 ≤ P) (hp : P < p) :
    1 ≤ ((p:ℝ)-1)/((p:ℝ)-2) ∧ ((p:ℝ)-1)/((p:ℝ)-2) ≤ 1 + 1/((P:ℝ)-1) := by
  have hP' : (2:ℝ) ≤ (P:ℝ) := by exact_mod_cast hP
  have hp' : (P:ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have h1 : (0:ℝ) < (P:ℝ) - 1 := by linarith
  have h2 : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have he : ((p:ℝ)-1)/((p:ℝ)-2) = 1 + 1/((p:ℝ)-2) := by
    field_simp
    ring
  rw [he]
  constructor
  · have h3 : (0:ℝ) < 1/((p:ℝ)-2) := one_div_pos.mpr h2
    linarith
  · have h3 : 1/((p:ℝ)-2) ≤ 1/((P:ℝ)-1) := one_div_le_one_div_of_le h1 (by linarith)
    linarith

/-- The tail product over prime factors above Q is at most 8. -/
theorem singular_tail_le (M Q n : ℕ) (hQ : 2 ≤ Q)
    (hL : (Real.log ((2 * M + 3 : ℕ) : ℝ)) ^ 2 ≤ (Q : ℝ)) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * M + 2) :
    ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ Q),
        ((p : ℝ)-1)/((p : ℝ)-2) ≤ 8 := by
  set F := (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ Q) with hF
  have hQ' : (2:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hmem : ∀ p ∈ F, Q < p := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    omega
  have hsub : F ⊆ n.primeFactors := fun p hp =>
    Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp)
  -- (Q+1)^k <= n
  have hk1 : (Q+1) ^ F.card ≤ ∏ p ∈ F, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    have h := hmem p hp
    omega
  have hk2 : ∏ p ∈ F, p ≤ n :=
    Nat.le_of_dvd (by omega) ((Finset.prod_dvd_prod_of_subset _ n.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd n))
  have hk3 : ((Q:ℝ)+1) ^ F.card ≤ ((2 * M + 3 : ℕ) : ℝ) := by
    have : (Q+1) ^ F.card ≤ 2 * M + 3 := by omega
    exact_mod_cast this
  have hlogQ : 1 ≤ Real.log ((Q:ℝ)+1) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLnn : 0 ≤ Real.log ((2 * M + 3 : ℕ) : ℝ) := Real.log_nonneg (by
    have : (1:ℝ) ≤ ((2 * M + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M + 3)
    exact this)
  have hk4 : (F.card : ℝ) * Real.log ((Q:ℝ)+1) ≤ Real.log ((2 * M + 3 : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hk3
  have hsq : Real.log ((2 * M + 3 : ℕ) : ℝ) ≤ Real.sqrt (Q:ℝ) :=
    (Real.le_sqrt hLnn (by linarith)).mpr hL
  have hk5 : (F.card : ℝ) ≤ Real.sqrt (Q:ℝ) := by
    have h0 : (0:ℝ) ≤ (F.card : ℝ) := by positivity
    nlinarith
  have hs0 := Real.sqrt_nonneg (Q:ℝ)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ (Q:ℝ) by linarith)
  have hk6 : (F.card : ℝ) * (1/((Q:ℝ)-1)) ≤ 2 := by
    have hq1 : (0:ℝ) < (Q:ℝ) - 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hq1]
    nlinarith
  have hx0 : (0:ℝ) ≤ 1/((Q:ℝ)-1) := by
    have hq1 : (0:ℝ) < (Q:ℝ) - 1 := by linarith
    positivity
  have h := Finset.prod_le_prod₀ (s := F)
    (f := fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2)) (g := fun _ => 1 + 1/((Q:ℝ)-1))
    (fun p hp => le_trans zero_le_one (singular_factor_bounds p Q hQ (hmem p hp)).1)
    (fun p hp => (singular_factor_bounds p Q hQ (hmem p hp)).2)
  rw [Finset.prod_const] at h
  have he1 : (1 + 1/((Q:ℝ)-1)) ^ F.card ≤ Real.exp (1/((Q:ℝ)-1)) ^ F.card := by
    apply pow_le_pow_left₀ (by linarith)
    have := Real.add_one_le_exp (1/((Q:ℝ)-1))
    linarith
  rw [← Real.exp_nat_mul] at he1
  have he2 : Real.exp ((F.card : ℝ) * (1/((Q:ℝ)-1))) ≤ Real.exp 2 := Real.exp_le_exp.mpr hk6
  have he3 : Real.exp 2 ≤ 8 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    rw [h2]
    nlinarith
  linarith

/-- The Euler product controls the singular series. -/
theorem singular_E_lower (M Q n : ℕ) (hQ : 2 ≤ Q)
    (hL : (Real.log ((2 * M + 3 : ℕ) : ℝ)) ^ 2 ≤ (Q : ℝ))
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * M + 2) (he : Even n) :
    sing n ≤ 8 * ∏ p ∈ (Finset.range (Q+1)).filter Nat.Prime, (1 + mu2phi p * cq p n) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (n.primeFactors.filter (fun p => 2 < p)) (fun p => p ≤ Q)
    (fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2))
  have hτ := singular_tail_le M Q n hQ hL hn1 hn2
  have hτ0 : 0 ≤ ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ Q),
      ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.prod_nonneg
    intro p hp
    have h2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h2
    apply div_nonneg <;> linarith
  have hA : 0 ≤ ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ Q),
      ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.prod_nonneg
    intro p hp
    have h2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h2
    apply div_nonneg <;> linarith
  rw [singular_finite_identity n Q (by omega) he hQ]
  unfold sing
  rw [← hsplit]
  have hC := singular_C2_le_C2P Q
  have hC0 := singular_C2_gt_half
  generalize ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ≤ Q),
      ((p : ℝ)-1)/((p : ℝ)-2) = A at hA ⊢
  generalize ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ p ≤ Q),
      ((p : ℝ)-1)/((p : ℝ)-2) = τ at hτ hτ0 ⊢
  have h1 : C2 * (A * τ) ≤ singular_C2P Q * (A * τ) :=
    mul_le_mul_of_nonneg_right hC (mul_nonneg hA hτ0)
  have h2 : singular_C2P Q * A * τ ≤ singular_C2P Q * A * 8 :=
    mul_le_mul_of_nonneg_left hτ (mul_nonneg (singular_C2P_pos Q).le hA)
  nlinarith

/-- Bound for the absolute value of the local term at a prime. -/
theorem singular_abs_le (p n : ℕ) (hp : p.Prime) :
    |mu2phi p * cq p n| ≤ (if p ∣ n then 1/((p:ℝ)-1) else 0) + 1/((p:ℝ)-1)^2 := by
  have hp1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have ha : (0:ℝ) ≤ 1/((p:ℝ)-1) := by positivity
  have hb : (0:ℝ) ≤ 1/((p:ℝ)-1)^2 := by positivity
  rw [singular_prime_val p n hp]
  split_ifs with hd
  · rw [abs_of_nonneg ha]
    linarith
  · rw [abs_neg, abs_of_nonneg hb]
    linarith

/-- Multiples of d in Icc (M+1) (2M+2). -/
theorem singular_count_dvd (M d : ℕ) (hd : 1 ≤ d) :
    (((Finset.Icc (M+1) (2*M+2)).filter (fun n => d ∣ n)).card : ℝ) ≤ 3 * ((M:ℝ) + 2) / d := by
  set c := ((Finset.Icc (M+1) (2*M+2)).filter (fun n => d ∣ n)).card with hc
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hdisj : Disjoint ((Finset.Ioc 0 M).filter (fun n => d ∣ n))
      ((Finset.Icc (M+1) (2*M+2)).filter (fun n => d ∣ n)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    omega
  have hsub : (Finset.Ioc 0 M).filter (fun n => d ∣ n) ∪
      (Finset.Icc (M+1) (2*M+2)).filter (fun n => d ∣ n) ⊆
      (Finset.Ioc 0 (2*M+2)).filter (fun n => d ∣ n) := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · have h1 := Finset.mem_filter.mp h
      have h2 := Finset.mem_Ioc.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2.1, by omega⟩, h1.2⟩
    · have h1 := Finset.mem_filter.mp h
      have h2 := Finset.mem_Icc.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2.2⟩, h1.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have hr1 : (c : ℝ) + ((M / d : ℕ) : ℝ) ≤ (((2*M+2) / d : ℕ) : ℝ) := by
    have h7 : M / d + c ≤ (2*M+2) / d := by
      rw [hc]
      exact hcard
    exact_mod_cast (by omega : c + M / d ≤ (2*M+2) / d)
  have hr2 : (((2*M+2) / d : ℕ) : ℝ) ≤ ((2*M+2 : ℕ) : ℝ) / d := Nat.cast_div_le
  have hr3 : (M : ℝ) < ((M / d : ℕ) : ℝ) * d + d := by
    exact_mod_cast Nat.lt_div_mul_add (a := M) hd
  have hr4 : (M : ℝ) / d - 1 < ((M / d : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd']
    linarith
  have hr5 : (c : ℝ) ≤ ((M:ℝ) + 2) / d + 1 := by
    have e : ((2*M+2 : ℕ) : ℝ) / d = (M : ℝ) / d + ((M:ℝ) + 2) / d := by
      push_cast
      ring
    linarith
  by_cases h0 : c = 0
  · rw [h0]
    simp only [Nat.cast_zero]
    positivity
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have h1 := Finset.mem_filter.mp ha
    have h2 := Finset.mem_Icc.mp h1.1
    have hda : d ≤ a := Nat.le_of_dvd (by omega) h1.2
    have hdM : (d : ℝ) ≤ 2 * (M:ℝ) + 2 := by exact_mod_cast (by omega : d ≤ 2 * M + 2)
    have h6 : (1:ℝ) ≤ (2 * ((M:ℝ) + 2)) / d := by
      rw [le_div_iff₀ hd']
      linarith
    have e : 3 * ((M:ℝ) + 2) / d = ((M:ℝ) + 2) / d + (2 * ((M:ℝ) + 2)) / d := by ring
    linarith

/-- Partial products of rpow. -/
theorem singular_prod_rpow (S : Finset ℕ) (r : ℝ) :
    ∏ p ∈ S, ((p:ℝ) ^ r) = (∏ p ∈ S, (p:ℝ)) ^ r := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
      Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg i))]

/-- Markov input: the sum over n of the local majorant. -/
theorem singular_S_sum (M : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ n ∈ Finset.Icc (M+1) (2*M+2),
        ∏ p ∈ S, ((if p ∣ n then 1/((p:ℝ)-1) else 0) + 1/((p:ℝ)-1)^2) ≤
      3 * ((M:ℝ) + 2) * ∏ p ∈ S, (2 / ((p:ℝ)-1)^2) := by
  classical
  have hp2 : ∀ p ∈ S, (2:ℝ) ≤ p := fun p hp => by exact_mod_cast (hS p hp).two_le
  simp_rw [Finset.prod_add]
  rw [Finset.sum_comm]
  have key : ∀ t ∈ S.powerset, ∑ n ∈ Finset.Icc (M+1) (2*M+2),
      (∏ p ∈ t, (if p ∣ n then 1/((p:ℝ)-1) else 0)) * ∏ p ∈ S \ t, 1/((p:ℝ)-1)^2 ≤
      3 * ((M:ℝ) + 2) * ((∏ p ∈ t, (1/((p:ℝ)-1)) / (p:ℝ)) * ∏ p ∈ S \ t, 1/((p:ℝ)-1)^2) := by
    intro t ht
    have htS := Finset.mem_powerset.mp ht
    have hb : 0 ≤ ∏ p ∈ S \ t, 1/((p:ℝ)-1)^2 := Finset.prod_nonneg (fun p _ => by positivity)
    rw [← Finset.sum_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hb
    simp_rw [Finset.prod_ite_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (((Finset.Icc (M+1) (2*M+2)).filter (fun n => ∀ p ∈ t, p ∣ n)).card : ℝ) ≤
        3 * ((M:ℝ)+2) / ((∏ p ∈ t, p : ℕ) : ℝ) := by
      refine le_trans ?_ (singular_count_dvd M (∏ p ∈ t, p) ?_)
      · exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _
          (fun n _ h => Finset.prod_primes_dvd n (fun a ha => (hS a (htS ha)).prime) h))
      · exact Finset.prod_pos (fun p hp => (hS p (htS hp)).pos)
    have hpos : 0 ≤ ∏ p ∈ t, 1/((p:ℝ)-1) := Finset.prod_nonneg (fun p hp => by
      have := hp2 p (htS hp)
      exact div_nonneg zero_le_one (by linarith))
    calc _ ≤ 3 * ((M:ℝ)+2) / ((∏ p ∈ t, p : ℕ) : ℝ) * ∏ p ∈ t, 1/((p:ℝ)-1) :=
          mul_le_mul_of_nonneg_right hcnt hpos
      _ = _ := by
          rw [Finset.prod_div_distrib (f := fun p : ℕ => 1/((p:ℝ)-1)) (g := fun p : ℕ => (p:ℝ)),
            Nat.cast_prod]
          generalize ∏ p ∈ t, 1/((p:ℝ)-1) = A
          generalize ∏ p ∈ t, (p:ℝ) = B
          ring
  calc _ ≤ ∑ t ∈ S.powerset, 3 * ((M:ℝ) + 2) *
        ((∏ p ∈ t, (1/((p:ℝ)-1)) / (p:ℝ)) * ∏ p ∈ S \ t, 1/((p:ℝ)-1)^2) := Finset.sum_le_sum key
    _ = 3 * ((M:ℝ) + 2) * ∏ p ∈ S, ((1/((p:ℝ)-1)) / (p:ℝ) + 1/((p:ℝ)-1)^2) := by
        rw [← Finset.mul_sum, Finset.prod_add]
    _ ≤ 3 * ((M:ℝ) + 2) * ∏ p ∈ S, (2 / ((p:ℝ)-1)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.prod_le_prod₀
        · intro p hp
          have h2 := hp2 p hp
          have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
          exact add_nonneg (div_nonneg (div_nonneg zero_le_one h1.le) (by linarith)) (by positivity)
        · intro p hp
          have h2 := hp2 p hp
          have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
          have h3 : (1/((p:ℝ)-1)) / (p:ℝ) ≤ 1/((p:ℝ)-1)^2 := by
            rw [div_div, one_div_le_one_div (by nlinarith) (by positivity)]
            nlinarith
          have h4 : 2 / ((p:ℝ)-1)^2 = 1/((p:ℝ)-1)^2 + 1/((p:ℝ)-1)^2 := by ring
          linarith

/-- Rankin trick for sets of primes with large product. -/
theorem singular_rankin (Q : ℕ) (hQ : 1 ≤ Q) (S : Finset ℕ) (hbig : ¬ ∏ p ∈ S, p ≤ Q) :
    ∏ p ∈ S, (2 / ((p:ℝ)-1)^2) ≤
      (∏ p ∈ S, (2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2)) / (Q:ℝ) ^ ((1:ℝ)/3) := by
  have hQ0 : (0:ℝ) < (Q:ℝ) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos (by exact_mod_cast hQ) _
  have e : ∏ p ∈ S, (2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2) =
      (∏ p ∈ S, (2 / ((p:ℝ)-1)^2)) * (∏ p ∈ S, (p:ℝ)) ^ ((1:ℝ)/3) := by
    rw [← singular_prod_rpow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    ring
  rw [e, le_div_iff₀ hQ0]
  have hA : 0 ≤ ∏ p ∈ S, (2 / ((p:ℝ)-1)^2) := Finset.prod_nonneg (fun p _ => by positivity)
  have hle : (Q:ℝ) ^ ((1:ℝ)/3) ≤ (∏ p ∈ S, (p:ℝ)) ^ ((1:ℝ)/3) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have h0 : Q ≤ ∏ p ∈ S, p := by omega
    have h := (Nat.cast_le (α := ℝ)).mpr h0
    rw [Nat.cast_prod] at h
    exact h
  exact mul_le_mul_of_nonneg_left hle hA

/-- The constant of the Euler product bound. -/
noncomputable def singular_K0 : ℝ := ∑' n : ℕ, 8 * ((n:ℝ) ^ ((5:ℝ)/3))⁻¹

theorem singular_h_le (p : ℕ) (hp : 2 ≤ p) :
    2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2 ≤ 8 * ((p:ℝ) ^ ((5:ℝ)/3))⁻¹ := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have e : (p:ℝ) ^ ((1:ℝ)/3) * (p:ℝ) ^ ((5:ℝ)/3) = (p:ℝ)^2 := by
    rw [← Real.rpow_add hp0]
    norm_num
  have hu : 0 < (p:ℝ) ^ ((5:ℝ)/3) := Real.rpow_pos_of_pos hp0 _
  have hv : 0 < (p:ℝ) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos hp0 _
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith) hu]
  nlinarith

theorem singular_euler (Q : ℕ) :
    ∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset,
      ∏ p ∈ S, (2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2) ≤ Real.exp singular_K0 := by
  rw [← Finset.prod_one_add]
  have hsum : Summable (fun n : ℕ => 8 * ((n:ℝ) ^ ((5:ℝ)/3))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 8
  calc _ ≤ ∏ p ∈ (Finset.range (Q+1)).filter Nat.Prime,
        Real.exp (2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2) := by
        apply Finset.prod_le_prod₀
        · intro p _
          have : (0:ℝ) ≤ 2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2 := by positivity
          linarith
        · intro p _
          have := Real.add_one_le_exp (2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2)
          linarith
    _ = Real.exp (∑ p ∈ (Finset.range (Q+1)).filter Nat.Prime,
        2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp singular_K0 := by
        apply Real.exp_le_exp.mpr
        refine le_trans (Finset.sum_le_sum (fun p hp =>
          singular_h_le p (Finset.mem_filter.mp hp).2.two_le)) ?_
        exact hsum.sum_le_tsum _ (fun n _ => by positivity)


/-- The singular series is at least 1 (2 C2 > 1.3 and every factor is at least 1). -/
theorem sing_ge_one (n : ℕ) : 1 ≤ sing n := by
  have hC := singular_C2_gt_half
  have hA : 1 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold sing
  nlinarith

/-- The truncated singular series is at least sing n / 10 for all but few n. -/
theorem sQ_count : ∃ C : ℝ, 0 < C ∧ ∀ M Q : ℕ, 2 ≤ Q →
    (Real.log ((2 * M + 3 : ℕ) : ℝ)) ^ 2 ≤ (Q : ℝ) →
    (((Finset.Icc (M + 1) (2 * M + 2)).filter (fun n => Even n ∧ sQ Q n < sing n / 10)).card : ℝ) ≤
      C * ((M : ℝ) + 1) / (Q : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨240 * Real.exp singular_K0, by positivity, ?_⟩
  intro M Q hQ hL
  have hprS : ∀ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
      (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∀ p ∈ S, p.Prime := by
    intro S hS p hp
    have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    exact (Finset.mem_filter.mp (h1 hp)).2
  have hbad : ∀ n ∈ (Finset.Icc (M + 1) (2 * M + 2)).filter (fun n => Even n ∧ sQ Q n < sing n / 10),
      1 ≤ 40 * |∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
        (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (mu2phi p * cq p n)| := by
    intro n hn
    obtain ⟨hnI, he, hlt⟩ := Finset.mem_filter.mp hn
    have hnI' := Finset.mem_Icc.mp hnI
    have h1 := singular_E_lower M Q n hQ hL (by omega) hnI'.2 he
    rw [singular_E_eq] at h1
    have h2 := sing_ge_one n
    have h3 := le_abs_self (∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
        (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (mu2phi p * cq p n))
    linarith
  have hstep2 : (((Finset.Icc (M + 1) (2 * M + 2)).filter
      (fun n => Even n ∧ sQ Q n < sing n / 10)).card : ℝ) ≤
      ∑ n ∈ Finset.Icc (M + 1) (2 * M + 2), 40 * |∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
        (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (mu2phi p * cq p n)| := by
    calc (((Finset.Icc (M + 1) (2 * M + 2)).filter
          (fun n => Even n ∧ sQ Q n < sing n / 10)).card : ℝ) =
          ∑ n ∈ (Finset.Icc (M + 1) (2 * M + 2)).filter
            (fun n => Even n ∧ sQ Q n < sing n / 10), (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum hbad
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
  have hstep3 : ∀ n, |∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
        (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (mu2phi p * cq p n)| ≤
      ∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
        (fun S => ¬ ∏ p ∈ S, p ≤ Q),
        ∏ p ∈ S, ((if p ∣ n then 1/((p:ℝ)-1) else 0) + 1/((p:ℝ)-1)^2) := by
    intro n
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun S hS => ?_))
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun p _ => abs_nonneg _)
      (fun p hp => singular_abs_le p n (hprS S hS p hp))
  have hq0 : (0:ℝ) < (Q:ℝ) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos (by
    have : (2:ℝ) ≤ (Q:ℝ) := by exact_mod_cast hQ
    linarith) _
  have hstep4 : ∑ n ∈ Finset.Icc (M + 1) (2 * M + 2), ∑ S ∈ ((Finset.range (Q+1)).filter
        Nat.Prime).powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Q),
        ∏ p ∈ S, ((if p ∣ n then 1/((p:ℝ)-1) else 0) + 1/((p:ℝ)-1)^2) ≤
      3 * ((M:ℝ)+2) * (Real.exp singular_K0 / (Q:ℝ) ^ ((1:ℝ)/3)) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
          (fun S => ¬ ∏ p ∈ S, p ≤ Q), 3 * ((M:ℝ)+2) * ∏ p ∈ S, (2 / ((p:ℝ)-1)^2) :=
          Finset.sum_le_sum (fun S hS => singular_S_sum M S (hprS S hS))
      _ ≤ ∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
          (fun S => ¬ ∏ p ∈ S, p ≤ Q), 3 * ((M:ℝ)+2) *
            ((∏ p ∈ S, (2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2)) / (Q:ℝ) ^ ((1:ℝ)/3)) :=
          Finset.sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left
            (singular_rankin Q (by omega) S (Finset.mem_filter.mp hS).2) (by positivity))
      _ = 3 * ((M:ℝ)+2) * ((∑ S ∈ ((Finset.range (Q+1)).filter Nat.Prime).powerset.filter
          (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (2 * (p:ℝ) ^ ((1:ℝ)/3) / ((p:ℝ)-1)^2)) /
            (Q:ℝ) ^ ((1:ℝ)/3)) := by
          rw [Finset.sum_div, Finset.mul_sum]
      _ ≤ 3 * ((M:ℝ)+2) * (Real.exp singular_K0 / (Q:ℝ) ^ ((1:ℝ)/3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ hq0.le
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun S _ _ => Finset.prod_nonneg (fun p _ => by positivity))) (singular_euler Q)
  have hsum3 : ∑ n ∈ Finset.Icc (M + 1) (2 * M + 2), 40 * |∑ S ∈ ((Finset.range (Q+1)).filter
      Nat.Prime).powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Q), ∏ p ∈ S, (mu2phi p * cq p n)| ≤
      40 * ∑ n ∈ Finset.Icc (M + 1) (2 * M + 2), ∑ S ∈ ((Finset.range (Q+1)).filter
        Nat.Prime).powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Q),
        ∏ p ∈ S, ((if p ∣ n then 1/((p:ℝ)-1) else 0) + 1/((p:ℝ)-1)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hstep3 n) (by norm_num))
  have hx : 0 ≤ Real.exp singular_K0 / (Q:ℝ) ^ ((1:ℝ)/3) := by positivity
  have hfin : 40 * (3 * ((M:ℝ)+2) * (Real.exp singular_K0 / (Q:ℝ) ^ ((1:ℝ)/3))) ≤
      240 * Real.exp singular_K0 * ((M : ℝ) + 1) / (Q : ℝ) ^ ((1 : ℝ) / 3) := by
    have e : 240 * Real.exp singular_K0 * ((M : ℝ) + 1) / (Q : ℝ) ^ ((1 : ℝ) / 3) =
        240 * ((M:ℝ) + 1) * (Real.exp singular_K0 / (Q:ℝ) ^ ((1:ℝ)/3)) := by ring
    rw [e]
    have hM : (0:ℝ) ≤ (M:ℝ) := Nat.cast_nonneg M
    nlinarith
  linarith

end KcPE
