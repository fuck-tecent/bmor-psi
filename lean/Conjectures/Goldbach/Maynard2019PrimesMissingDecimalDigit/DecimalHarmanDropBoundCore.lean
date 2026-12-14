import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanSieve
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropCertU6b
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Core for Base-10 Harman Dropped-Mass Bound

Provides:
1. Rational upper bounds matching `DropCert` fixed-point functions (`log_div_le_rat`,
   `cdiv_ge_div`, `logUbN_ge`, `invDiffN_ge`, `mulV_ge`).
2. Exact Abel-summation prime-sum bound `sum_primeIco_inv_mul_log_div_abel_le` with
   antiderivative `g(x) = log (log x) - log (log Y - log x)`.
3. Uniform Buchstab upper bound `eventually_siftSum_oneWeight_le_omegaMax` on `y <= z^16`
   together with the prime-range and near-`u = 2` bounds.
4. Uniform prime-sum bounds over exponent-grid intervals `[natPowX X a0, natPowX X a1]`
   and the `lastFacN` upper bound.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Finset Filter

section FixedPointBounds

/-- Elementary log inequality: for `0 < x <= y`,
`log (y / x) <= (y - x) * (y + x) / (2 * x * y)`. -/
lemma log_div_le_rat {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y / x) ≤ (y - x) * (y + x) / (2 * x * y) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  let t : ℝ := y / x
  have ht1 : 1 ≤ t := (one_le_div hx).mpr hxy
  have haux : Real.log t ≤ (t - 1 / t) / 2 := by
    let f : ℝ → ℝ := fun u => (u - 1 / u) / 2 - Real.log u
    have hcont : ContinuousOn f (Set.Ici (1 : ℝ)) := by
      intro u hu
      have hu0 : u ≠ 0 := by
        have : (1 : ℝ) ≤ u := hu
        linarith
      exact (((continuousAt_id.sub (continuousAt_const.div continuousAt_id hu0)).div_const 2).sub
        (Real.continuousAt_log hu0)).continuousWithinAt
    have hderiv : ∀ u ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv f u := by
      intro u hu
      rw [interior_Ici] at hu
      have hu0 : u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have hd1 : HasDerivAt (fun v : ℝ => (v - 1 / v) / 2) ((1 + 1 / u ^ 2) / 2) u := by
        have hinv : HasDerivAt (fun v : ℝ => (1 : ℝ) / v) (-(1 / u ^ 2)) u := by
          simpa [one_div] using hasDerivAt_inv hu0
        have hsub := (hasDerivAt_id u).sub hinv
        simpa [sub_neg_eq_add] using hsub.div_const (2 : ℝ)
      have hd2 : HasDerivAt Real.log (1 / u) u := by
        simpa [one_div] using Real.hasDerivAt_log hu0
      have hdf : HasDerivAt f ((1 + 1 / u ^ 2) / 2 - 1 / u) u := hd1.sub hd2
      rw [hdf.deriv]
      have hsq : (1 + 1 / u ^ 2) / 2 - 1 / u = (1 - 1 / u) ^ 2 / 2 := by
        field_simp [hu0]; ring
      rw [hsq]
      positivity
    have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
        (fun u hu => by
          rw [interior_Ici] at hu
          have hu0 : u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
          have hd1 : HasDerivAt (fun v : ℝ => (v - 1 / v) / 2) ((1 + 1 / u ^ 2) / 2) u := by
            have hinv : HasDerivAt (fun v : ℝ => (1 : ℝ) / v) (-(1 / u ^ 2)) u := by
              simpa [one_div] using hasDerivAt_inv hu0
            simpa [sub_neg_eq_add] using ((hasDerivAt_id u).sub hinv).div_const (2 : ℝ)
          have hd2 : HasDerivAt Real.log (1 / u) u := by
            simpa [one_div] using Real.hasDerivAt_log hu0
          exact (hd1.sub hd2).differentiableAt.differentiableWithinAt)
        hderiv
    have h0 : f 1 ≤ f t := hmono Set.self_mem_Ici ht1 ht1
    have hf1 : f 1 = 0 := by dsimp [f]; norm_num
    rw [hf1] at h0
    dsimp [f] at h0
    linarith
  have heq : (t - 1 / t) / 2 = (y - x) * (y + x) / (2 * x * y) := by
    dsimp [t]
    field_simp [hx.ne', hy.ne']
    ring
  linarith

/-- Ceiling division in `ℕ` upper-bounds real division `a / b`. -/
lemma cdiv_ge_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (DropCert.cdiv a b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb_pos]
  have hnat : a ≤ DropCert.cdiv a b * b := by
    unfold DropCert.cdiv
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := mul_comm _ _
    omega
  exact_mod_cast hnat

/-- `DropCert.logUbN a0 a1 / V` upper-bounds `log (a1 / a0)` for `0 < a0 < a1`. -/
lemma logUbN_ge {a0 a1 : ℕ} (h0 : 0 < a0) (h : a0 < a1) :
    Real.log ((a1 : ℝ) / (a0 : ℝ)) ≤ (DropCert.logUbN a0 a1 : ℝ) / (DropCert.V : ℝ) := by
  have h0r : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast h0
  have h1r : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast (lt_trans h0 h)
  have hVr : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hlog := log_div_le_rat h0r (by exact_mod_cast h.le : (a0 : ℝ) ≤ (a1 : ℝ))
  have hc := cdiv_ge_div (a := (a1 - a0) * (a1 + a0) * DropCert.V) (b := 2 * a0 * a1)
    (Nat.mul_pos (Nat.mul_pos (by omega) h0) (lt_trans h0 h))
  have hdef : DropCert.logUbN a0 a1 =
      DropCert.cdiv ((a1 - a0) * (a1 + a0) * DropCert.V) (2 * a0 * a1) := by
    unfold DropCert.logUbN; simp [h]
  rw [hdef]
  have hsub : ((a1 - a0 : ℕ) : ℝ) = (a1 : ℝ) - (a0 : ℝ) := Nat.cast_sub h.le
  have hcast :
      (((a1 - a0) * (a1 + a0) * DropCert.V : ℕ) : ℝ) / ((2 * a0 * a1 : ℕ) : ℝ) =
        ((a1 : ℝ) - (a0 : ℝ)) * ((a1 : ℝ) + (a0 : ℝ)) / (2 * (a0 : ℝ) * (a1 : ℝ)) *
          (DropCert.V : ℝ) := by
    push_cast [hsub]
    ring
  rw [hcast] at hc
  have hdiv : ((a1 : ℝ) - (a0 : ℝ)) * ((a1 : ℝ) + (a0 : ℝ)) / (2 * (a0 : ℝ) * (a1 : ℝ)) ≤
      (DropCert.cdiv ((a1 - a0) * (a1 + a0) * DropCert.V) (2 * a0 * a1) : ℝ) / (DropCert.V : ℝ) := by
    rw [le_div_iff₀ hVr]; exact hc
  linarith

/-- `DropCert.invDiffN a0 a1 / V` upper-bounds `C / a0 - C / a1` for `0 < a0 < a1`. -/
lemma invDiffN_ge {a0 a1 : ℕ} (h0 : 0 < a0) (h : a0 < a1) :
    (DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ) ≤
      (DropCert.invDiffN a0 a1 : ℝ) / (DropCert.V : ℝ) := by
  have h0r : (0 : ℝ) < (a0 : ℝ) := by exact_mod_cast h0
  have h1r : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast (lt_trans h0 h)
  have hVr : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hc := cdiv_ge_div (a := (a1 - a0) * DropCert.C * DropCert.V) (b := a0 * a1)
    (Nat.mul_pos h0 (lt_trans h0 h))
  have hdef : DropCert.invDiffN a0 a1 =
      DropCert.cdiv ((a1 - a0) * DropCert.C * DropCert.V) (a0 * a1) := by
    unfold DropCert.invDiffN; simp [h]
  rw [hdef, le_div_iff₀ hVr]
  have hsub : ((a1 - a0 : ℕ) : ℝ) = (a1 : ℝ) - (a0 : ℝ) := Nat.cast_sub h.le
  have hcast :
      (((a1 - a0) * DropCert.C * DropCert.V : ℕ) : ℝ) / ((a0 * a1 : ℕ) : ℝ) =
        ((DropCert.C : ℝ) / (a0 : ℝ) - (DropCert.C : ℝ) / (a1 : ℝ)) * (DropCert.V : ℝ) := by
    push_cast [hsub]
    field_simp [h0r.ne', h1r.ne']
  linarith

/-- `DropCert.mulV x y / V` upper-bounds `(x / V) * (y / V)`. -/
lemma mulV_ge (x y : ℕ) :
    ((x : ℝ) / (DropCert.V : ℝ)) * ((y : ℝ) / (DropCert.V : ℝ)) ≤
      (DropCert.mulV x y : ℝ) / (DropCert.V : ℝ) := by
  have hVr : (0 : ℝ) < (DropCert.V : ℝ) := by unfold DropCert.V; norm_num
  have hc := cdiv_ge_div (a := x * y) (b := DropCert.V) (by unfold DropCert.V; omega)
  unfold DropCert.mulV
  have hcast : ((x * y : ℕ) : ℝ) / (DropCert.V : ℝ) = (x : ℝ) * (y : ℝ) / (DropCert.V : ℝ) := by
    push_cast; rfl
  rw [hcast] at hc
  have hdiv : (x : ℝ) * (y : ℝ) / (DropCert.V : ℝ) / (DropCert.V : ℝ) ≤
      (DropCert.cdiv (x * y) DropCert.V : ℝ) / (DropCert.V : ℝ) :=
    div_le_div_of_nonneg_right hc hVr.le
  have hlhs : ((x : ℝ) / (DropCert.V : ℝ)) * ((y : ℝ) / (DropCert.V : ℝ)) =
      (x : ℝ) * (y : ℝ) / (DropCert.V : ℝ) / (DropCert.V : ℝ) := by ring
  linarith

end FixedPointBounds

section ExactAbelAndBuchstab

/-- Exact prime-range bound for `siftSum oneWeight y p p` when `y <= p^3`:
since `p * n < y <= p^3` implies `n < p^2` and `n <= y / p`, every `n > 1` in `siftSet y p p`
is a prime `<= y / p`. -/
lemma siftSum_oneWeight_mul_le_pi_of_cube {y p : ℕ} (hp : 1 ≤ p) (hy : y ≤ p * p * p) :
    siftSum oneWeight y p p ≤ 1 + piReal ((y / p : ℕ) : ℝ) := by
  rw [siftSum_oneWeight]
  have hsub : (siftSet y p p).erase 1 ⊆ (Finset.range (y / p + 1)).filter Nat.Prime := by
    intro n hn
    have hne : n ≠ 1 := (Finset.mem_erase.mp hn).1
    have hmem := mem_siftSet.mp (Finset.mem_erase.mp hn).2
    have hn2 : 2 ≤ n := by omega
    have hlt : n * p < y := by rw [mul_comm]; exact hmem.2.2.1
    have hle_div : n ≤ y / p := (Nat.le_div_iff_mul_le hp).mpr (Nat.le_of_lt hlt)
    have hlt_sq : n < p * p := by
      have : n * p < p * p * p := lt_of_lt_of_le hlt hy
      have : n * p < (p * p) * p := this
      exact Nat.lt_of_mul_lt_mul_right this
    have hprime : n.Prime := by
      by_contra hnp
      have hfac : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hge : p ≤ n.minFac := (isRough_iff_le_minFac hn2).mp hmem.2.2.2
      have hsq : p * p ≤ n.minFac * n.minFac := Nat.mul_le_mul hge hge
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  have hcard1 : (siftSet y p p).card ≤ 1 + ((siftSet y p p).erase 1).card := by
    by_cases h1 : 1 ∈ siftSet y p p
    · have := Finset.card_erase_add_one h1; omega
    · rw [Finset.erase_eq_of_notMem h1]; omega
  have hcard2 : ((siftSet y p p).erase 1).card ≤ Nat.primeCounting (y / p) := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    exact Finset.card_le_card hsub
  have hpi : piReal ((y / p : ℕ) : ℝ) = (Nat.primeCounting (y / p) : ℝ) := by
    unfold piReal; rw [Nat.floor_natCast]
  rw [hpi]
  exact_mod_cast le_trans hcard1 (Nat.add_le_add_left hcard2 1)

/-- Exact Abel-summation prime-sum upper bound for `sum_{p in primeIco A B} 1 / (p * log (Y / p))`
using the elementary antiderivative `g(n) = log (log n) - log (log (Y / n))`. -/
theorem sum_primeIco_inv_mul_log_div_abel_le {A B Y : ℕ} {C_pi : ℝ}
    (hA : 3 ≤ A) (hAB : A < B) (hBY : 3 * B ≤ Y) (hC : 0 ≤ C_pi)
    (hpi : ∀ n : ℕ, A ≤ n → n < B →
      (Nat.primeCounting n : ℝ) ≤ C_pi * (n : ℝ) / Real.log (n : ℝ)) :
    ∑ p ∈ primeIco A B, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) ≤
      C_pi * (1 / (Real.log ((B - 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ))) +
        (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) / Real.log (Y : ℝ) *
          ((Real.log (Real.log ((B - 1 : ℕ) : ℝ)) -
              Real.log (Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ)))) -
            (Real.log (Real.log (A : ℝ)) - Real.log (Real.log ((Y : ℝ) / (A : ℝ)))))) := by
  rw [sum_primeIco_abel (by omega) hAB (fun n => (1 : ℝ) / ((n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))))]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogYA_pos : 0 < Real.log ((Y : ℝ) / (A : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div hA_pos]
    exact_mod_cast (by omega : A < Y)
  have hpiA_nn : 0 ≤ (Nat.primeCounting (A - 1) : ℝ) *
      ((1 : ℝ) / ((A : ℝ) * Real.log ((Y : ℝ) / (A : ℝ)))) := by positivity
  have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < B - 1))
  have hlogYB1_pos : 0 < Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div hB1_pos]
    exact_mod_cast (by omega : B - 1 < Y)
  have htop :
      (Nat.primeCounting (B - 1) : ℝ) *
          ((1 : ℝ) / (((B - 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ)))) ≤
        C_pi * (1 / (Real.log ((B - 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ)))) := by
    have h1 := hpi (B - 1) (by omega) (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ 1 / (((B - 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ))))
    have heq :
        C_pi * ((B - 1 : ℕ) : ℝ) / Real.log ((B - 1 : ℕ) : ℝ) *
            (1 / (((B - 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ)))) =
          C_pi * (1 / (Real.log ((B - 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((B - 1 : ℕ) : ℝ)))) := by
      field_simp [hB1_pos.ne', hlogB1_pos.ne', hlogYB1_pos.ne']
    linarith
  let g : ℕ → ℝ := fun n => Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((Y : ℝ) / (n : ℝ)))
  let K : ℝ := C_pi * ((Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) / Real.log (Y : ℝ))
  have hlogA1_nn : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hK_nn : 0 ≤ K := by positivity
  have hsum_le :
      ∑ n ∈ Finset.Ico A (B - 1),
          (Nat.primeCounting n : ℝ) *
            ((1 : ℝ) / ((n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))) -
              1 / (((n + 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((n + 1 : ℕ) : ℝ)))) ≤
        K * (g (B - 1) - g A) := by
    calc
      ∑ n ∈ Finset.Ico A (B - 1),
          (Nat.primeCounting n : ℝ) *
            ((1 : ℝ) / ((n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))) -
              1 / (((n + 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((n + 1 : ℕ) : ℝ))))
          ≤ ∑ n ∈ Finset.Ico A (B - 1), K * (g (n + 1) - g n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := Finset.mem_Ico.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hln1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
        have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
        have hYn_gt1 : (1 : ℝ) < (Y : ℝ) / (n : ℝ) := by
          rw [one_lt_div hn_pos]; exact_mod_cast (by omega : n < Y)
        have hYn1_gt1 : (1 : ℝ) < (Y : ℝ) / ((n : ℝ) + 1) := by
          rw [one_lt_div hn1_pos]; exact_mod_cast (by omega : n + 1 < Y)
        have hlYn_pos : 0 < Real.log ((Y : ℝ) / (n : ℝ)) := Real.log_pos hYn_gt1
        have hlYn1_pos : 0 < Real.log ((Y : ℝ) / ((n : ℝ) + 1)) := Real.log_pos hYn1_gt1
        have hlYn_eq : Real.log ((Y : ℝ) / (n : ℝ)) = Real.log (Y : ℝ) - Real.log (n : ℝ) :=
          Real.log_div hY_pos.ne' hn_pos.ne'
        have hlYn1_eq : Real.log ((Y : ℝ) / ((n : ℝ) + 1)) =
            Real.log (Y : ℝ) - Real.log ((n : ℝ) + 1) :=
          Real.log_div hY_pos.ne' hn1_pos.ne'
        have hlog_inc : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_le_log hn_pos (by linarith)
        have hdiff_le :
            (1 : ℝ) / ((n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))) -
              1 / (((n : ℝ) + 1) * Real.log ((Y : ℝ) / ((n : ℝ) + 1))) ≤
            1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) := by
          have h1 :
              (1 : ℝ) / ((n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))) -
                1 / (((n : ℝ) + 1) * Real.log ((Y : ℝ) / ((n : ℝ) + 1))) =
              (((n : ℝ) + 1) * Real.log ((Y : ℝ) / ((n : ℝ) + 1)) -
                (n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))) /
                ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)) *
                  Real.log ((Y : ℝ) / ((n : ℝ) + 1))) := by
            field_simp [hn_pos.ne', hn1_pos.ne', hlYn_pos.ne', hlYn1_pos.ne']
          rw [h1]
          have hnum :
              ((n : ℝ) + 1) * Real.log ((Y : ℝ) / ((n : ℝ) + 1)) -
                (n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ)) ≤
              Real.log ((Y : ℝ) / ((n : ℝ) + 1)) := by
            rw [hlYn_eq, hlYn1_eq]
            nlinarith
          calc
            (((n : ℝ) + 1) * Real.log ((Y : ℝ) / ((n : ℝ) + 1)) -
                (n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))) /
                ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)) *
                  Real.log ((Y : ℝ) / ((n : ℝ) + 1)))
                ≤ Real.log ((Y : ℝ) / ((n : ℝ) + 1)) /
                  ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)) *
                    Real.log ((Y : ℝ) / ((n : ℝ) + 1))) :=
              div_le_div_of_nonneg_right hnum (by positivity)
            _ = 1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) := by
              field_simp [hn_pos.ne', hn1_pos.ne', hlYn_pos.ne', hlYn1_pos.ne']
        have hstep_g :
            1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) ≤
              (g (n + 1) - g n) / Real.log (Y : ℝ) := by
          have hg1 : 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
              Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) :=
            inv_mul_log_le_log_log_sub (by omega : 3 ≤ n)
          have hg2 : 1 / (((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) ≤
              Real.log (Real.log ((Y : ℝ) / (n : ℝ))) -
                Real.log (Real.log ((Y : ℝ) / ((n : ℝ) + 1))) := by
            have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hlYn1_pos hlYn_pos)
            rw [Real.log_div hlYn1_pos.ne' hlYn_pos.ne'] at hlog_sub
            have h1 : (Real.log ((Y : ℝ) / (n : ℝ)) - Real.log ((Y : ℝ) / ((n : ℝ) + 1))) /
                Real.log ((Y : ℝ) / (n : ℝ)) ≤
                Real.log (Real.log ((Y : ℝ) / (n : ℝ))) -
                  Real.log (Real.log ((Y : ℝ) / ((n : ℝ) + 1))) := by
              have heq : 1 - Real.log ((Y : ℝ) / ((n : ℝ) + 1)) / Real.log ((Y : ℝ) / (n : ℝ)) =
                  (Real.log ((Y : ℝ) / (n : ℝ)) - Real.log ((Y : ℝ) / ((n : ℝ) + 1))) /
                    Real.log ((Y : ℝ) / (n : ℝ)) := by
                field_simp [hlYn_pos.ne']
              linarith
            have h2 : Real.log ((Y : ℝ) / (n : ℝ)) - Real.log ((Y : ℝ) / ((n : ℝ) + 1)) =
                Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
              rw [hlYn_eq, hlYn1_eq]; ring
            have h3 := inv_succ_le_log_sub (by omega : 1 ≤ n)
            have h4 : 1 / (((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) ≤
                (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((Y : ℝ) / (n : ℝ)) := by
              rw [← div_div]
              exact div_le_div_of_nonneg_right h3 hlYn_pos.le
            rw [h2] at h1
            linarith
          have hg_eq : g (n + 1) - g n =
              (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) +
              (Real.log (Real.log ((Y : ℝ) / (n : ℝ))) -
                Real.log (Real.log ((Y : ℝ) / ((n : ℝ) + 1)))) := by
            dsimp [g]; rw [hcast]; ring
          have hsum_ge :
              Real.log (Y : ℝ) /
                  (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) ≤
                g (n + 1) - g n := by
            have hsum_id :
                1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) +
                  1 / (((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) =
                (Real.log ((n : ℝ) + 1) + Real.log ((Y : ℝ) / (n : ℝ))) /
                  (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) := by
              field_simp [hn1_pos.ne', hln1_pos.ne', hlYn_pos.ne']
              ring
            have hnum_ge : Real.log (Y : ℝ) ≤
                Real.log ((n : ℝ) + 1) + Real.log ((Y : ℝ) / (n : ℝ)) := by
              rw [hlYn_eq]; linarith
            have hdiv_le :
                Real.log (Y : ℝ) /
                    (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) ≤
                  (Real.log ((n : ℝ) + 1) + Real.log ((Y : ℝ) / (n : ℝ))) /
                    (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
            linarith
          rw [le_div_iff₀ hlogY_pos]
          have hmul :
              1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) *
                  Real.log (Y : ℝ) =
                Real.log (Y : ℝ) /
                  (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ))) := by
            ring
          linarith
        have hpi_n := hpi n hn'.1 (by omega)
        have hstep1 :
            (Nat.primeCounting n : ℝ) *
                ((1 : ℝ) / ((n : ℝ) * Real.log ((Y : ℝ) / (n : ℝ))) -
                  1 / (((n + 1 : ℕ) : ℝ) * Real.log ((Y : ℝ) / ((n + 1 : ℕ) : ℝ)))) ≤
              (Nat.primeCounting n : ℝ) *
                (1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) := by
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        have hstep2 :
            (Nat.primeCounting n : ℝ) *
                (1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) ≤
              (C_pi * (n : ℝ) / Real.log (n : ℝ)) *
                (1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right hpi_n (by positivity)
        have hstep3 :
            (C_pi * (n : ℝ) / Real.log (n : ℝ)) *
                (1 / ((n : ℝ) * ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) =
              C_pi * (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) *
                (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) := by
          field_simp [hn_pos.ne', hn1_pos.ne', hln_pos.ne', hln1_pos.ne', hlYn_pos.ne']
        have hstep4 :
            C_pi * (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) *
                (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) ≤
              C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
                (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_succ_div_log_anti hA hn'.1) hC) (by positivity)
        have hstep5 :
            C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
                (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) * Real.log ((Y : ℝ) / (n : ℝ)))) ≤
              K * (g (n + 1) - g n) := by
          have hm := mul_le_mul_of_nonneg_left hstep_g
            (by positivity : 0 ≤ C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)))
          have heq :
              C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
                  ((g (n + 1) - g n) / Real.log (Y : ℝ)) = K * (g (n + 1) - g n) := by
            dsimp [K]; ring
          linarith
        linarith
      _ = K * ∑ n ∈ Finset.Ico A (B - 1), (g (n + 1) - g n) := by
        rw [← Finset.mul_sum]
      _ = K * (g (B - 1) - g A) := by
        rw [sum_Ico_sub_eq (by omega : A ≤ B - 1) g]
  dsimp [K, g] at hsum_le
  linarith

/-- Uniform Buchstab upper bound on `y <= z^16` plus the prime-range and near-`u = 2` bounds. -/
private lemma buchstab_upper_sum_le {η : ℝ} {Z₀ : ℕ}
    (hη : 0 < η) (hη_small : η ≤ 1 / 200000) (hZ₀_10000 : 10000 ≤ Z₀)
    (hZ₀_pi : ∀ n : ℕ, Z₀ ≤ n → (Nat.primeCounting n : ℝ) ≤ (1 + η) * (n : ℝ) / Real.log (n : ℝ))
    (hlog_ge : ∀ n : ℕ, Z₀ ≤ n → 400 / η ≤ Real.log (n : ℝ))
    (hinv_log_le : ∀ n : ℕ, Z₀ ≤ n → 1 / Real.log (n : ℝ) ≤ η / 400)
    (hlog_succ_ratio : ∀ n : ℕ, Z₀ ≤ n → Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) ≤ 1 + η)
    (hpi_plus_one : ∀ m : ℕ, Z₀ ≤ m → 1 + piReal (m : ℝ) ≤ (1 + 2 * η) * (m : ℝ) / Real.log (m : ℝ))
    (y A : ℕ) (hAZ : Z₀ ≤ A) (hAsq : A ≤ Nat.sqrt y + 1)
    (hyA3 : (y : ℝ) ≤ (A : ℝ) ^ (3 : ℕ)) (hyZ2 : Z₀ * Z₀ < y) :
    ∑ p ∈ primeIco A (Nat.sqrt y + 1), siftSum oneWeight y p p ≤
      (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
        (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge A hAZ)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hZy : Z₀ ≤ y := by nlinarith
  have hlogy_pos : 0 < Real.log (y : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge y hZy)
  by_cases hlt : A < Nat.sqrt y + 1
  · have hsq_ge : Z₀ ≤ Nat.sqrt y := Nat.le_sqrt.mpr (by omega)
    have h3B : 3 * (Nat.sqrt y + 1) ≤ y := by
      have h2 : Nat.sqrt y * Nat.sqrt y ≤ y := Nat.sqrt_le y; nlinarith
    have hterm : ∀ p ∈ primeIco A (Nat.sqrt y + 1),
        siftSum oneWeight y p p ≤
          (1 + 2 * η) * (1 + 2 * η) * (y : ℝ) *
            ((1 : ℝ) / ((p : ℝ) * Real.log ((y : ℝ) / (p : ℝ)))) := by
      intro p hp
      have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
      have hp_geA : A ≤ p := hp_ico.1
      have hp_le_sq : p ≤ Nat.sqrt y := by omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hdiv_ge : Z₀ ≤ y / p := by
        have h1 : p * p ≤ y := by have := Nat.sqrt_le y; nlinarith
        have h2 : p ≤ y / p := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        omega
      have hy_le_p3 : y ≤ p * p * p := by
        have h1 : (A : ℝ) ^ (3 : ℕ) ≤ (p : ℝ) ^ (3 : ℕ) :=
          pow_le_pow_left₀ hA_pos.le (by exact_mod_cast hp_geA) 3
        have h2 : (y : ℝ) ≤ (p : ℝ) ^ (3 : ℕ) := le_trans hyA3 h1
        have h3' : (p : ℝ) ^ (3 : ℕ) = ((p * p * p : ℕ) : ℝ) := by push_cast; ring
        rw [h3'] at h2; exact_mod_cast h2
      have h1 := le_trans (siftSum_oneWeight_mul_le_pi_of_cube (by omega) hy_le_p3)
        (hpi_plus_one (y / p) hdiv_ge)
      have hyp_pos : (0 : ℝ) < (y : ℝ) / (p : ℝ) := div_pos hy_pos hp_pos
      have hdiv_le : ((y / p : ℕ) : ℝ) ≤ (y : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self y p
      have hdiv_pos : (0 : ℝ) < ((y / p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < y / p)
      have hlog_div_pos : 0 < Real.log ((y / p : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) (hlog_ge (y / p) hdiv_ge)
      have hlog_ratio : Real.log ((y : ℝ) / (p : ℝ)) ≤ (1 + 2 * η) * Real.log ((y / p : ℕ) : ℝ) := by
        have hlt' : (y : ℝ) / (p : ℝ) ≤ ((y / p : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hp_pos]
          have hnat : y ≤ (y / p + 1) * p := by
            have := Nat.div_add_mod y p
            have := Nat.mod_lt y (by omega : 0 < p)
            nlinarith
          have hr : (y : ℝ) ≤ ((y / p + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hnat
          push_cast at hr; linarith
        have hl1 : Real.log ((y : ℝ) / (p : ℝ)) ≤ Real.log (((y / p : ℕ) : ℝ) + 1) :=
          Real.log_le_log hyp_pos hlt'
        have hl2 := (div_le_iff₀ hlog_div_pos).mp (hlog_succ_ratio (y / p) hdiv_ge)
        nlinarith
      have hlog_yp_pos : 0 < Real.log ((y : ℝ) / (p : ℝ)) :=
        lt_of_lt_of_le hlog_div_pos (Real.log_le_log hdiv_pos hdiv_le)
      have hinv_log : 1 / Real.log ((y / p : ℕ) : ℝ) ≤ (1 + 2 * η) / Real.log ((y : ℝ) / (p : ℝ)) := by
        rw [div_le_div_iff₀ hlog_div_pos hlog_yp_pos]; linarith
      have hstep : ((y / p : ℕ) : ℝ) / Real.log ((y / p : ℕ) : ℝ) ≤
          (1 + 2 * η) * ((y : ℝ) / (p : ℝ)) / Real.log ((y : ℝ) / (p : ℝ)) := by
        have hm := mul_le_mul hdiv_le hinv_log (by positivity) hyp_pos.le
        have h1' : ((y / p : ℕ) : ℝ) * (1 / Real.log ((y / p : ℕ) : ℝ)) =
            ((y / p : ℕ) : ℝ) / Real.log ((y / p : ℕ) : ℝ) := by ring
        have h2' : (y : ℝ) / (p : ℝ) * ((1 + 2 * η) / Real.log ((y : ℝ) / (p : ℝ))) =
            (1 + 2 * η) * ((y : ℝ) / (p : ℝ)) / Real.log ((y : ℝ) / (p : ℝ)) := by ring
        linarith
      calc siftSum oneWeight y p p
          ≤ (1 + 2 * η) * ((y / p : ℕ) : ℝ) / Real.log ((y / p : ℕ) : ℝ) := h1
        _ = (1 + 2 * η) * (((y / p : ℕ) : ℝ) / Real.log ((y / p : ℕ) : ℝ)) := by ring
        _ ≤ (1 + 2 * η) * ((1 + 2 * η) * ((y : ℝ) / (p : ℝ)) / Real.log ((y : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (1 + 2 * η) * (1 + 2 * η) * (y : ℝ) *
              ((1 : ℝ) / ((p : ℝ) * Real.log ((y : ℝ) / (p : ℝ)))) := by
            field_simp [hp_pos.ne', hlog_yp_pos.ne']
    have hsum1 :
        ∑ p ∈ primeIco A (Nat.sqrt y + 1), siftSum oneWeight y p p ≤
          (1 + 2 * η) * (1 + 2 * η) * (y : ℝ) *
            ∑ p ∈ primeIco A (Nat.sqrt y + 1),
              (1 : ℝ) / ((p : ℝ) * Real.log ((y : ℝ) / (p : ℝ))) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have habel := sum_primeIco_inv_mul_log_div_abel_le (A := A) (B := Nat.sqrt y + 1) (Y := y)
      (C_pi := 1 + η) (by omega) hlt h3B (by positivity) (fun n hn _ => hZ₀_pi n (le_trans hAZ hn))
    have hB1_eq : Nat.sqrt y + 1 - 1 = Nat.sqrt y := by omega
    rw [hB1_eq] at habel
    have hsq_pos : (0 : ℝ) < (Nat.sqrt y : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt y)
    have hsq_le : (Nat.sqrt y : ℝ) ≤ (y : ℝ) / (Nat.sqrt y : ℝ) := by
      rw [le_div_iff₀ hsq_pos]; exact_mod_cast Nat.sqrt_le y
    have hg_top_le :
        Real.log (Real.log (Nat.sqrt y : ℝ)) -
          Real.log (Real.log ((y : ℝ) / (Nat.sqrt y : ℝ))) ≤ 0 := by
      have h1 : Real.log (Nat.sqrt y : ℝ) ≤ Real.log ((y : ℝ) / (Nat.sqrt y : ℝ)) :=
        Real.log_le_log hsq_pos hsq_le
      have h2 : Real.log (Real.log (Nat.sqrt y : ℝ)) ≤
          Real.log (Real.log ((y : ℝ) / (Nat.sqrt y : ℝ))) :=
        Real.log_le_log (lt_of_lt_of_le (by positivity) (hlog_ge (Nat.sqrt y) hsq_ge)) h1
      linarith
    have hlogYA_eq : Real.log ((y : ℝ) / (A : ℝ)) = Real.log (y : ℝ) - Real.log (A : ℝ) :=
      Real.log_div hy_pos.ne' hA_pos.ne'
    have hlogYA_pos : 0 < Real.log (y : ℝ) - Real.log (A : ℝ) := by
      have hA_lt_y : (A : ℝ) < (y : ℝ) := by
        have : A ≤ Nat.sqrt y := by omega
        have := Nat.sqrt_le y
        exact_mod_cast (by nlinarith : A < y)
      linarith [Real.log_lt_log hA_pos hA_lt_y]
    have hg_bot_eq :
        -(Real.log (Real.log (A : ℝ)) - Real.log (Real.log ((y : ℝ) / (A : ℝ)))) =
          Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) := by
      rw [hlogYA_eq]
      have hdiv : Real.log (y : ℝ) / Real.log (A : ℝ) - 1 =
          (Real.log (y : ℝ) - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
        field_simp [hlogA_pos.ne']
      rw [hdiv, Real.log_div hlogYA_pos.ne' hlogA_pos.ne']
      ring
    have hlog_sq_ge : Real.log (y : ℝ) / 3 ≤ Real.log (Nat.sqrt y : ℝ) := by
      have h1 : (y : ℝ) ≤ ((Nat.sqrt y : ℝ) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt y
        have hcast : ((Nat.sqrt y + 1) * (Nat.sqrt y + 1) : ℕ) = (Nat.sqrt y + 1) ^ 2 := by ring
        rw [hcast] at this; exact_mod_cast this.le
      have h2 : Real.log (y : ℝ) ≤ 2 * Real.log ((Nat.sqrt y : ℝ) + 1) := by
        have := Real.log_le_log hy_pos h1
        rw [Real.log_pow] at this; push_cast at this; linarith
      have hlsq_pos : 0 < Real.log (Nat.sqrt y : ℝ) :=
        lt_of_lt_of_le (by positivity) (hlog_ge (Nat.sqrt y) hsq_ge)
      have h4 := (div_le_iff₀ hlsq_pos).mp (hlog_succ_ratio (Nat.sqrt y) hsq_ge)
      nlinarith
    have htop_le :
        1 / (Real.log (Nat.sqrt y : ℝ) * Real.log ((y : ℝ) / (Nat.sqrt y : ℝ))) ≤
          η / Real.log (y : ℝ) := by
      have hlsq_pos : 0 < Real.log (Nat.sqrt y : ℝ) :=
        lt_of_lt_of_le (by positivity) (hlog_ge (Nat.sqrt y) hsq_ge)
      have hl2_ge : Real.log (Nat.sqrt y : ℝ) ≤ Real.log ((y : ℝ) / (Nat.sqrt y : ℝ)) :=
        Real.log_le_log hsq_pos hsq_le
      have hinv := hinv_log_le (Nat.sqrt y) hsq_ge
      have hprod : Real.log (y : ℝ) / 3 * Real.log (Nat.sqrt y : ℝ) ≤
          Real.log (Nat.sqrt y : ℝ) * Real.log ((y : ℝ) / (Nat.sqrt y : ℝ)) :=
        mul_le_mul hlog_sq_ge hl2_ge hlsq_pos.le (by positivity)
      have h1 : 1 / (Real.log (Nat.sqrt y : ℝ) * Real.log ((y : ℝ) / (Nat.sqrt y : ℝ))) ≤
          3 / (Real.log (y : ℝ) * Real.log (Nat.sqrt y : ℝ)) := by
        have := one_div_le_one_div_of_le (by positivity) hprod
        have heq : 1 / (Real.log (y : ℝ) / 3 * Real.log (Nat.sqrt y : ℝ)) =
            3 / (Real.log (y : ℝ) * Real.log (Nat.sqrt y : ℝ)) := by
          field_simp [hlogy_pos.ne', hlsq_pos.ne']
        linarith
      have h2 : 3 / (Real.log (y : ℝ) * Real.log (Nat.sqrt y : ℝ)) =
          (3 * (1 / Real.log (Nat.sqrt y : ℝ))) / Real.log (y : ℝ) := by
        field_simp [hlogy_pos.ne', hlsq_pos.ne']
      have h3 : 3 * (1 / Real.log (Nat.sqrt y : ℝ)) ≤ η := by linarith
      have h4 := div_le_div_of_nonneg_right h3 hlogy_pos.le
      linarith
    have hratA := hlog_succ_ratio A hAZ
    have hlog_u1_nn : 0 ≤ Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) := by
      apply Real.log_nonneg
      have hA2_le_y : (A : ℝ) ^ (2 : ℕ) ≤ (y : ℝ) := by
        have : A ≤ Nat.sqrt y := by omega
        have := Nat.sqrt_le y
        exact_mod_cast (by nlinarith : A ^ 2 ≤ y)
      have h2l : 2 * Real.log (A : ℝ) ≤ Real.log (y : ℝ) := by
        have := Real.log_le_log (by positivity) hA2_le_y
        rw [Real.log_pow] at this; push_cast at this; linarith
      have : 2 ≤ Real.log (y : ℝ) / Real.log (A : ℝ) := (le_div_iff₀ hlogA_pos).mpr h2l
      linarith
    have habel_le :
        ∑ p ∈ primeIco A (Nat.sqrt y + 1), (1 : ℝ) / ((p : ℝ) * Real.log ((y : ℝ) / (p : ℝ))) ≤
          (1 + η) * (1 + η) * (1 / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η) := by
      have hg_le :
          (Real.log (Real.log (Nat.sqrt y : ℝ)) -
            Real.log (Real.log ((y : ℝ) / (Nat.sqrt y : ℝ)))) -
          (Real.log (Real.log (A : ℝ)) - Real.log (Real.log ((y : ℝ) / (A : ℝ)))) ≤
            Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) := by
        linarith
      have h2 :
          (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) / Real.log (y : ℝ) *
            ((Real.log (Real.log (Nat.sqrt y : ℝ)) -
              Real.log (Real.log ((y : ℝ) / (Nat.sqrt y : ℝ)))) -
            (Real.log (Real.log (A : ℝ)) - Real.log (Real.log ((y : ℝ) / (A : ℝ))))) ≤
          (1 + η) / Real.log (y : ℝ) *
            Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) := by
        have hlogA1_nn : 0 ≤ Real.log ((A : ℝ) + 1) := Real.log_nonneg (by linarith)
        have h1 := mul_le_mul_of_nonneg_left hg_le (by positivity :
          0 ≤ (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) / Real.log (y : ℝ))
        have h2' := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hratA hlogy_pos.le) hlog_u1_nn
        linarith
      have h3 : η / Real.log (y : ℝ) ≤ (1 + η) / Real.log (y : ℝ) * (4 * η) := by
        have hle : η ≤ (1 + η) * (4 * η) := by nlinarith only [hη]
        have hdiv := div_le_div_of_nonneg_right hle hlogy_pos.le
        have heq : (1 + η) * (4 * η) / Real.log (y : ℝ) = (1 + η) / Real.log (y : ℝ) * (4 * η) := by ring
        linarith
      have h4 :
          1 / (Real.log (Nat.sqrt y : ℝ) * Real.log ((y : ℝ) / (Nat.sqrt y : ℝ))) +
            (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) / Real.log (y : ℝ) *
              ((Real.log (Real.log (Nat.sqrt y : ℝ)) -
                Real.log (Real.log ((y : ℝ) / (Nat.sqrt y : ℝ)))) -
              (Real.log (Real.log (A : ℝ)) - Real.log (Real.log ((y : ℝ) / (A : ℝ))))) ≤
          (1 + η) * (1 / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η) := by
        have heq : (1 + η) * (1 / Real.log (y : ℝ)) *
              (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η) =
            (1 + η) / Real.log (y : ℝ) * Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) +
            (1 + η) / Real.log (y : ℝ) * (4 * η) := by ring
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1 + η)
      have heq2 : (1 + η) * ((1 + η) * (1 / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η)) =
          (1 + η) * (1 + η) * (1 / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η) := by ring
      linarith
    have hcoef : (1 + 2 * η) * (1 + η) * (1 + η) ≤ 1 + 10 * η := by
      have h1 : (1 + η) * (1 + η) ≤ 1 + 3 * η := by nlinarith only [hη, hη_small]
      have h2 : (1 + 2 * η) * ((1 + η) * (1 + η)) ≤ (1 + 2 * η) * (1 + 3 * η) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (1 + 2 * η) * (1 + 3 * η) ≤ 1 + 10 * η := by nlinarith only [hη, hη_small]
      have h4 : (1 + 2 * η) * (1 + η) * (1 + η) = (1 + 2 * η) * ((1 + η) * (1 + η)) := by ring
      linarith
    have hmul_sum := mul_le_mul_of_nonneg_left habel_le
      (by positivity : 0 ≤ (1 + 2 * η) * (1 + 2 * η) * (y : ℝ))
    have hcomb :
        (1 + 2 * η) * (1 + 2 * η) * (y : ℝ) *
          ((1 + η) * (1 + η) * (1 / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η)) ≤
        (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
          (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η) := by
      have hfac : (1 + 2 * η) * (1 + 2 * η) * (y : ℝ) *
            ((1 + η) * (1 + η) * (1 / Real.log (y : ℝ)) *
              (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η)) =
          ((1 + 2 * η) * (1 + η) * (1 + η)) *
            ((1 + 2 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
              (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η)) := by ring
      have hrhs : (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η) =
          (1 + 10 * η) *
            ((1 + 2 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
              (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η)) := by ring
      rw [hfac, hrhs]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith
  · have hemp : primeIco A (Nat.sqrt y + 1) = ∅ := by
      ext p; simp only [primeIco, Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty,
        iff_false, not_and]; omega
    rw [hemp, Finset.sum_empty]
    have hA_eq : A = Nat.sqrt y + 1 := by omega
    have h2 : (Nat.sqrt y : ℝ) ^ (2 : ℕ) ≤ (y : ℝ) := by
      have := Nat.sqrt_le y; exact_mod_cast (by nlinarith : (Nat.sqrt y) ^ 2 ≤ y)
    have hsq_ge : Z₀ ≤ Nat.sqrt y := Nat.le_sqrt.mpr (by omega)
    have hlsq_pos : 0 < Real.log (Nat.sqrt y : ℝ) :=
      lt_of_lt_of_le (by positivity) (hlog_ge (Nat.sqrt y) hsq_ge)
    have hlogA_le : Real.log (A : ℝ) ≤ (1 + η) * Real.log (Nat.sqrt y : ℝ) := by
      rw [hA_eq]; push_cast; exact (div_le_iff₀ hlsq_pos).mp (hlog_succ_ratio (Nat.sqrt y) hsq_ge)
    have hlogy_ge : 2 * Real.log (Nat.sqrt y : ℝ) ≤ Real.log (y : ℝ) := by
      have hsq_pos : (0 : ℝ) < (Nat.sqrt y : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt y)
      have := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hu_ge : 2 / (1 + η) ≤ Real.log (y : ℝ) / Real.log (A : ℝ) := by
      rw [le_div_iff₀ hlogA_pos]
      have hmul1 : 2 / (1 + η) * ((1 + η) * Real.log (Nat.sqrt y : ℝ)) =
          2 * Real.log (Nat.sqrt y : ℝ) := by field_simp [(by positivity : (1 : ℝ) + η ≠ 0)]
      have hmul2 := mul_le_mul_of_nonneg_left hlogA_le (by positivity : (0 : ℝ) ≤ 2 / (1 + η))
      linarith
    have hlog_ge_neg : -(4 * η) ≤ Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) := by
      have hsub : 1 - 2 * η ≤ Real.log (y : ℝ) / Real.log (A : ℝ) - 1 := by
        have : 1 - 2 * η ≤ 2 / (1 + η) - 1 := by
          rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + η)]
          nlinarith
        linarith
      have hpos : 0 < 1 - 2 * η := by linarith
      have h1' : Real.log (1 - 2 * η) ≤ Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) :=
        Real.log_le_log hpos hsub
      have h2' : -(4 * η) ≤ Real.log (1 - 2 * η) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (1 - 2 * η))
        rw [Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub] at h
        have heq : 1 / (1 - 2 * η) - 1 = 2 * η / (1 - 2 * η) := by field_simp [hpos.ne']; ring
        have hle : 2 * η / (1 - 2 * η) ≤ 4 * η := by
          rw [div_le_iff₀ hpos]; nlinarith
        linarith
      linarith
    have hnn : 0 ≤ Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η := by linarith
    positivity

private lemma buchstab_low_prime_sum_le {η : ℝ} {Z₀ : ℕ}
    (hη : 0 < η) (hη_small : η ≤ 1 / 200000)
    (hZ₀_10000 : 10000 ≤ Z₀)
    (hZ₀_pi : ∀ n : ℕ, Z₀ ≤ n → (Nat.primeCounting n : ℝ) ≤ (1 + η) * (n : ℝ) / Real.log (n : ℝ))
    (hlog_ge : ∀ n : ℕ, Z₀ ≤ n → 400 / η ≤ Real.log (n : ℝ))
    (hinv_log_le : ∀ n : ℕ, Z₀ ≤ n → 1 / Real.log (n : ℝ) ≤ η / 400)
    (hlog_succ_ratio : ∀ n : ℕ, Z₀ ≤ n → Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) ≤ 1 + η)
    (y z M : ℕ) (hzZ : Z₀ ≤ z) (hz_lt_M : z < M) (hM_eq : M = ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1)
    (hy_pos : (0 : ℝ) < (y : ℝ)) (hlogy_pos : 0 < Real.log (y : ℝ))
    (hz_pos : (0 : ℝ) < (z : ℝ)) (hlogz_pos : 0 < Real.log (z : ℝ)) :
    ∑ p ∈ primeIco z M, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
      (1 + 7 * η) * (1 / Real.log (z : ℝ)) - 3 / Real.log (y : ℝ) := by
  have hlow_abel := sum_primeIco_inv_mul_log_le (A := z) (B := M) (C_pi := 1 + η)
    (by omega) hz_lt_M (by positivity) (fun n hn _ => hZ₀_pi n (le_trans hzZ hn))
  have hM1_ge_z : z ≤ M - 1 := by omega
  have hM1_le_y3 : ((M - 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) := by
    have : M - 1 = ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by omega
    rw [this]; exact Nat.floor_le (by positivity)
  have hlogM1_pos : 0 < Real.log ((M - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) (hlog_ge (M - 1) (le_trans hzZ hM1_ge_z))
  have hlogM1_le : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (y : ℝ) / 3 := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < M - 1)) hM1_le_y3
    rw [Real.log_rpow hy_pos] at h1; linarith
  have hinvM1_ge : 3 / Real.log (y : ℝ) ≤ 1 / Real.log ((M - 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hlogy_pos hlogM1_pos]; linarith
  have hinvM1_sq : 1 / (Real.log ((M - 1 : ℕ) : ℝ)) ^ 2 ≤ η / Real.log (z : ℝ) := by
    have h1 : Real.log (z : ℝ) ≤ Real.log ((M - 1 : ℕ) : ℝ) :=
      Real.log_le_log hz_pos (by exact_mod_cast hM1_ge_z)
    have hinv := hinv_log_le z hzZ
    have h2 : (Real.log (z : ℝ)) ^ 2 ≤ (Real.log ((M - 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogz_pos.le h1 2
    have h3 : 1 / (Real.log ((M - 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (Real.log (z : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / (Real.log (z : ℝ)) ^ 2 = (1 / Real.log (z : ℝ)) / Real.log (z : ℝ) := by
      field_simp [hlogz_pos.ne']
    have h5 : (1 / Real.log (z : ℝ)) / Real.log (z : ℝ) ≤ η / Real.log (z : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlogz_pos.le
    linarith
  have hrat_z := hlog_succ_ratio z hzZ
  have hinv_z := hinv_log_le z hzZ
  have hfac_z : (1 + 1 / Real.log (z : ℝ)) * (Real.log ((z : ℝ) + 1) / Real.log (z : ℝ)) ^ 2 ≤
      1 + 4 * η := by
    have hlogz1_nn : 0 ≤ Real.log ((z : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hsq : (Real.log ((z : ℝ) + 1) / Real.log (z : ℝ)) ^ 2 ≤ (1 + η) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrat_z 2
    have h1 : (1 + 1 / Real.log (z : ℝ)) * (Real.log ((z : ℝ) + 1) / Real.log (z : ℝ)) ^ 2 ≤
        (1 + η / 400) * (1 + η) ^ 2 :=
      mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
    have ha : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith only [hη, hη_small]
    have hb : (1 + η / 400) * (1 + η) ^ 2 ≤ (1 + η / 400) * (1 + 3 * η) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have hc : (1 + η / 400) * (1 + 3 * η) ≤ 1 + 4 * η := by nlinarith only [hη, hη_small]
    linarith
  have hdiff_nn : 0 ≤ 1 / Real.log (z : ℝ) - 1 / Real.log ((M - 1 : ℕ) : ℝ) := by
    have h1 : Real.log (z : ℝ) ≤ Real.log ((M - 1 : ℕ) : ℝ) :=
      Real.log_le_log hz_pos (by exact_mod_cast hM1_ge_z)
    have := one_div_le_one_div_of_le hlogz_pos h1; linarith
  have hlow_prime_le :
      ∑ p ∈ primeIco z M, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
        (1 + 7 * η) * (1 / Real.log (z : ℝ)) - 3 / Real.log (y : ℝ) := by
    have h1 : (1 + 1 / Real.log (z : ℝ)) * (Real.log ((z : ℝ) + 1) / Real.log (z : ℝ)) ^ 2 *
          (1 / Real.log (z : ℝ) - 1 / Real.log ((M - 1 : ℕ) : ℝ)) ≤
        (1 + 4 * η) * (1 / Real.log (z : ℝ) - 3 / Real.log (y : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_right hfac_z hdiff_nn
      have hb' := mul_le_mul_of_nonneg_left (by linarith :
        1 / Real.log (z : ℝ) - 1 / Real.log ((M - 1 : ℕ) : ℝ) ≤
          1 / Real.log (z : ℝ) - 3 / Real.log (y : ℝ)) (by positivity : (0 : ℝ) ≤ 1 + 4 * η)
      linarith
    have h2 : (1 + η) * (η / Real.log (z : ℝ) +
          (1 + 4 * η) * (1 / Real.log (z : ℝ) - 3 / Real.log (y : ℝ))) ≤
        (1 + 7 * η) * (1 / Real.log (z : ℝ)) - 3 / Real.log (y : ℝ) := by
      have h1z : 0 ≤ 1 / Real.log (z : ℝ) := by positivity
      have h1y : 0 ≤ 3 / Real.log (y : ℝ) := by positivity
      have hcoeff : (1 + η) * (η + (1 + 4 * η)) ≤ 1 + 7 * η := by nlinarith only [hη, hη_small]
      have hcoeff2 : (1 : ℝ) ≤ (1 + η) * (1 + 4 * η) := by nlinarith only [hη]
      have hmul1 : (1 + η) * (η + (1 + 4 * η)) * (1 / Real.log (z : ℝ)) ≤
          (1 + 7 * η) * (1 / Real.log (z : ℝ)) := mul_le_mul_of_nonneg_right hcoeff h1z
      have hmul2 : 1 * (3 / Real.log (y : ℝ)) ≤ (1 + η) * (1 + 4 * η) * (3 / Real.log (y : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff2 h1y
      have heq : (1 + η) * (η / Real.log (z : ℝ) +
            (1 + 4 * η) * (1 / Real.log (z : ℝ) - 3 / Real.log (y : ℝ))) =
          (1 + η) * (η + (1 + 4 * η)) * (1 / Real.log (z : ℝ)) -
            (1 + η) * (1 + 4 * η) * (3 / Real.log (y : ℝ)) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left (by linarith :
      1 / (Real.log ((M - 1 : ℕ) : ℝ)) ^ 2 +
        (1 + 1 / Real.log (z : ℝ)) * (Real.log ((z : ℝ) + 1) / Real.log (z : ℝ)) ^ 2 *
          (1 / Real.log (z : ℝ) - 1 / Real.log ((M - 1 : ℕ) : ℝ)) ≤
      η / Real.log (z : ℝ) + (1 + 4 * η) * (1 / Real.log (z : ℝ) - 3 / Real.log (y : ℝ)))
      (by positivity : (0 : ℝ) ≤ 1 + η)
    linarith
  exact hlow_prime_le

private lemma buchstab_part2_le {δ' η : ℝ} {Z₀ : ℕ}
    (hδ' : 0 < δ') (hη : 0 < η) (hη_le_d : η ≤ δ' / 128) (hη_small : η ≤ 1 / 200000)
    (hZ₀_10000 : 10000 ≤ Z₀)
    (hZ₀_pi : ∀ n : ℕ, Z₀ ≤ n → (Nat.primeCounting n : ℝ) ≤ (1 + η) * (n : ℝ) / Real.log (n : ℝ))
    (hlog_ge : ∀ n : ℕ, Z₀ ≤ n → 400 / η ≤ Real.log (n : ℝ))
    (hinv_log_le : ∀ n : ℕ, Z₀ ≤ n → 1 / Real.log (n : ℝ) ≤ η / 400)
    (hlog_succ_ratio : ∀ n : ℕ, Z₀ ≤ n → Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) ≤ 1 + η)
    (hinv_n_le : ∀ n : ℕ, Z₀ ≤ n → (1 : ℝ) / (n : ℝ) ≤ η / 400)
    (hpart1_tight : ∀ y z : ℕ, Z₀ ≤ y → y ≤ z * z →
      siftSum oneWeight y 1 z ≤ (1 + 2 * η) * (y : ℝ) / Real.log (y : ℝ))
    (hupper_sum : ∀ y A : ℕ, Z₀ ≤ A → A ≤ Nat.sqrt y + 1 → (y : ℝ) ≤ (A : ℝ) ^ (3 : ℕ) →
      Z₀ * Z₀ < y →
      ∑ p ∈ primeIco A (Nat.sqrt y + 1), siftSum oneWeight y p p ≤
        (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
          (Real.log (Real.log (y : ℝ) / Real.log (A : ℝ) - 1) + 4 * η)) :
    ∀ y z : ℕ, Z₀ ≤ z → z * z < y → (y : ℝ) ≤ (z : ℝ) ^ (16 : ℕ) →
      siftSum oneWeight y 1 z ≤ (1 + δ') * omegaMax * (y : ℝ) / Real.log (z : ℝ) := by
  intro y
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro z hzZ hzy hy16
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge z hzZ)
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hZy : Z₀ ≤ y := by nlinarith
    have hlogy_pos : 0 < Real.log (y : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge y hZy)
    have hZ2y : Z₀ * Z₀ < y := lt_of_le_of_lt (Nat.mul_le_mul hzZ hzZ) hzy
    have hzy_sq : z ≤ Nat.sqrt y + 1 := by
      have : z * z ≤ y := by omega
      have := Nat.le_sqrt.mpr this; omega
    have hb := buchstab_identity oneWeight y 1 z (Nat.sqrt y + 1) (le_refl 1) hzy_sq
    simp only [one_mul] at hb
    have hsq_y : y ≤ (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := by
      have := Nat.lt_succ_sqrt y; nlinarith
    have hmain := hpart1_tight y (Nat.sqrt y + 1) hZy hsq_y
    have hdeq : siftSum oneWeight y 1 z =
        siftSum oneWeight y 1 (Nat.sqrt y + 1) +
          ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight y p p := by
      change siftSum oneWeight y 1 (Nat.sqrt y + 1) =
        siftSum oneWeight y 1 z - ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight y p p at hb
      linarith
    rw [hdeq]
    let u : ℝ := Real.log (y : ℝ) / Real.log (z : ℝ)
    have hu_gt2 : 2 < u := by
      dsimp [u]; rw [lt_div_iff₀ hlogz_pos]
      have hlt : (z : ℝ) ^ (2 : ℕ) < (y : ℝ) := by exact_mod_cast (by nlinarith : z ^ 2 < y)
      have := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hu_le16 : u ≤ 16 := by
      dsimp [u]; rw [div_le_iff₀ hlogz_pos]
      have := Real.log_le_log hy_pos hy16
      rw [Real.log_pow] at this; push_cast at this; linarith
    by_cases hyz3 : (y : ℝ) ≤ (z : ℝ) ^ (3 : ℕ)
    · -- Case u <= 3: apply hupper_sum directly at A = z
      have hup := hupper_sum y z hzZ hzy_sq hyz3 hZ2y
      have hlu_nn : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
      have hcomb :
          (1 + 2 * η) * (y : ℝ) / Real.log (y : ℝ) +
            (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
              (Real.log (u - 1) + 4 * η) ≤
          (1 + δ') * ((y : ℝ) / Real.log (y : ℝ)) * (1 + Real.log (u - 1)) := by
        have h1 : (1 + 2 * η) * (y : ℝ) / Real.log (y : ℝ) +
            (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
              (Real.log (u - 1) + 4 * η) =
            ((y : ℝ) / Real.log (y : ℝ)) *
              ((1 + 2 * η) * (1 + (1 + 10 * η) * (Real.log (u - 1) + 4 * η))) := by ring
        rw [h1]
        have hfac : (1 + 2 * η) * (1 + (1 + 10 * η) * (Real.log (u - 1) + 4 * η)) ≤
            (1 + δ') * (1 + Real.log (u - 1)) := by
          have h1' : (1 + 2 * η) * (1 + 10 * η) ≤ 1 + δ' := by nlinarith only [hη, hη_le_d, hη_small]
          have h2' : (1 + 2 * η) * (1 + (1 + 10 * η) * (4 * η)) ≤ 1 + δ' := by
            have ha : (1 + 10 * η) * (4 * η) ≤ 5 * η := by nlinarith only [hη, hη_small]
            nlinarith only [hη, hη_le_d, hη_small, ha]
          have hlog_u1_nn : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
          nlinarith only [h1', h2', hlog_u1_nn]
        have hrhs : (1 + δ') * ((y : ℝ) / Real.log (y : ℝ)) * (1 + Real.log (u - 1)) =
            ((y : ℝ) / Real.log (y : ℝ)) * ((1 + δ') * (1 + Real.log (u - 1))) := by ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
      have hom := one_add_log_div_le_omegaMax (by linarith : 1 < u)
      have hrew : ((y : ℝ) / Real.log (y : ℝ)) * (1 + Real.log (u - 1)) =
          ((1 + Real.log (u - 1)) / u) * ((y : ℝ) / Real.log (z : ℝ)) := by
        dsimp [u]; field_simp [hlogy_pos.ne', hlogz_pos.ne']
      have hfin : (1 + δ') * ((y : ℝ) / Real.log (y : ℝ)) * (1 + Real.log (u - 1)) ≤
          (1 + δ') * omegaMax * (y : ℝ) / Real.log (z : ℝ) := by
        calc (1 + δ') * ((y : ℝ) / Real.log (y : ℝ)) * (1 + Real.log (u - 1))
            = (1 + δ') * (((1 + Real.log (u - 1)) / u) * ((y : ℝ) / Real.log (z : ℝ))) := by
              rw [← hrew]; ring
          _ ≤ (1 + δ') * (omegaMax * ((y : ℝ) / Real.log (z : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hom (by positivity)) (by positivity)
          _ = (1 + δ') * omegaMax * (y : ℝ) / Real.log (z : ℝ) := by ring
      linarith
    · -- Case u > 3: split at M = floor(y^(1/3)) + 1
      push Not at hyz3
      let M : ℕ := ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ + 1
      have hz_lt_M : z < M := by
        have hz_le_fl : z ≤ ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by
          apply Nat.le_floor
          have h1 : ((z : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < (y : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow (by positivity) hyz3 (by norm_num)
          have h2 : ((z : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (z : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
          linarith
        omega
      have hM_le_sq : M ≤ Nat.sqrt y + 1 := by
        have hfl : ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ≤ Nat.sqrt y := by
          apply Nat.le_sqrt.mpr
          have h1 : (⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) :=
            Nat.floor_le (by positivity)
          have h2 : (⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ^ (2 : ℕ) ≤ (y : ℝ) := by
            calc (⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ^ (2 : ℕ)
                ≤ ((y : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) h1 2
              _ = (y : ℝ) ^ ((2 : ℝ) / 3) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
              _ ≤ (y : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ y)) (by norm_num)
              _ = (y : ℝ) := Real.rpow_one _
          have hcast : ((⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ * ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) =
              (⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ^ (2 : ℕ) := by push_cast; ring
          rw [← hcast] at h2; exact_mod_cast h2
        omega
      have hy_le_M3 : (y : ℝ) ≤ (M : ℝ) ^ (3 : ℕ) := by
        have hlt : (y : ℝ) ^ ((1 : ℝ) / 3) < (M : ℝ) := by
          dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
        have h3 := pow_lt_pow_left₀ hlt (by positivity) (by omega : 3 ≠ 0)
        have heq : ((y : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (y : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
        linarith
      -- Split primeIco z (sqrt y + 1) = primeIco z M union primeIco M (sqrt y + 1)
      have hsplit_sum :
          ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight y p p =
            ∑ p ∈ primeIco z M, siftSum oneWeight y p p +
            ∑ p ∈ primeIco M (Nat.sqrt y + 1), siftSum oneWeight y p p := by
        unfold primeIco
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
        exact (Finset.sum_Ico_consecutive _ (le_of_lt hz_lt_M) hM_le_sq).symm
      rw [hsplit_sum]
      -- Upper part [M, sqrt y + 1)
      have hup0 := hupper_sum y M (le_trans hzZ (le_of_lt hz_lt_M)) hM_le_sq hy_le_M3 hZ2y
      have hlogM_pos : 0 < Real.log (M : ℝ) :=
        lt_of_lt_of_le (by positivity) (hlog_ge M (le_trans hzZ (le_of_lt hz_lt_M)))
      have huM_le3 : Real.log (y : ℝ) / Real.log (M : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hlogM_pos]
        have := Real.log_le_log hy_pos hy_le_M3
        rw [Real.log_pow] at this; push_cast at this; linarith
      have hlogM_sub : Real.log (Real.log (y : ℝ) / Real.log (M : ℝ) - 1) ≤ Real.log 2 := by
        have hM2_le_y : (M : ℝ) ^ (2 : ℕ) ≤ (y : ℝ) := by
          have hfl : ((M - 1 : ℕ) : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) := by
            have : M - 1 = ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := by omega
            rw [this]; exact Nat.floor_le (by positivity)
          have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := Nat.cast_sub (by omega)
          have hy3 : (100 : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) := by
            have hZ3 : (100 : ℝ) ^ (3 : ℕ) ≤ (y : ℝ) := by
              have : (10000 : ℝ) * 10000 ≤ (y : ℝ) := by
                exact_mod_cast (by nlinarith : 10000 * 10000 ≤ y)
              linarith
            have h1 := Real.rpow_le_rpow (by positivity) hZ3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
            have heq : ((100 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 100 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            linarith
          have h1 : (M : ℝ) ≤ 2 * (y : ℝ) ^ ((1 : ℝ) / 3) := by linarith
          have h2 : (M : ℝ) ^ (2 : ℕ) ≤ (2 * (y : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : (2 * (y : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) = 4 * (y : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [mul_pow, ← Real.rpow_natCast ((y : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hy_pos.le]
            norm_num
          have h4 : 4 * (y : ℝ) ^ ((2 : ℝ) / 3) ≤ (y : ℝ) := by
            have h41 : (4 : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) := by linarith
            have hm := mul_le_mul_of_nonneg_right h41 (by positivity : 0 ≤ (y : ℝ) ^ ((2 : ℝ) / 3))
            have heq : (y : ℝ) ^ ((1 : ℝ) / 3) * (y : ℝ) ^ ((2 : ℝ) / 3) = (y : ℝ) := by
              rw [← Real.rpow_add hy_pos]; norm_num
            linarith
          linarith
        have h2l : 2 * Real.log (M : ℝ) ≤ Real.log (y : ℝ) := by
          have := Real.log_le_log (by positivity) hM2_le_y
          rw [Real.log_pow] at this; push_cast at this; linarith
        have hu_ge2 : 2 ≤ Real.log (y : ℝ) / Real.log (M : ℝ) := (le_div_iff₀ hlogM_pos).mpr h2l
        exact Real.log_le_log (by linarith) (by linarith)
      have hup_le :
          siftSum oneWeight y 1 (Nat.sqrt y + 1) +
            ∑ p ∈ primeIco M (Nat.sqrt y + 1), siftSum oneWeight y p p ≤
          (1 + 20 * η) * (1 + Real.log 2) * ((y : ℝ) / Real.log (y : ℝ)) := by
        have h1 : (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
              (Real.log (Real.log (y : ℝ) / Real.log (M : ℝ) - 1) + 4 * η) ≤
            (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
              (Real.log 2 + 4 * η) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hp : (1 + 2 * η) * (1 + 10 * η) ≤ 1 + 13 * η := by nlinarith only [hη, hη_small]
        have hm : (1 + 2 * η) * (1 + 10 * η) * (Real.log 2 + 4 * η) ≤
            (1 + 13 * η) * (Real.log 2 + 4 * η) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        have h2 : (1 + 2 * η) + (1 + 2 * η) * (1 + 10 * η) * (Real.log 2 + 4 * η) ≤
            (1 + 20 * η) * (1 + Real.log 2) := by
          nlinarith only [hη, hη_small, hlog2_nn, hm]
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (y : ℝ) / Real.log (y : ℝ))
        have hmain_eq : (1 + 2 * η) * (y : ℝ) / Real.log (y : ℝ) =
            (1 + 2 * η) * ((y : ℝ) / Real.log (y : ℝ)) := by ring
        have hprod_eq : (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) * (Real.log 2 + 4 * η) =
            ((1 + 2 * η) * (1 + 10 * η) * (Real.log 2 + 4 * η)) * ((y : ℝ) / Real.log (y : ℝ)) := by ring
        linarith
      -- Lower part [z, M): apply IH to (y / p + 1, p)
      have hlow_term : ∀ p ∈ primeIco z M,
          siftSum oneWeight y p p ≤
            (1 + δ') * (1 + 2 * η) * omegaMax * (y : ℝ) *
              ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by
        intro p hp
        have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have hp_ge_z : z ≤ p := hp_ico.1
        have hp_lt_M : p < M := hp_ico.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hlogp_pos : 0 < Real.log (p : ℝ) :=
          lt_of_lt_of_le (by positivity) (hlog_ge p (le_trans hzZ hp_ge_z))
        have hp3_le_y : p * p * p ≤ y := by
          have h1 : (p : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) :=
            le_trans (by exact_mod_cast (by omega : p ≤ ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊))
              (Nat.floor_le (by positivity))
          have h2 := pow_le_pow_left₀ hp_pos.le h1 3
          have heq : ((y : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (y : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
          have hcast : ((p * p * p : ℕ) : ℝ) = (p : ℝ) ^ (3 : ℕ) := by push_cast; ring
          rw [← hcast, heq] at h2; exact_mod_cast h2
        have hp2_lt : p * p < y / p + 1 := by
          have : p * p ≤ y / p := (Nat.le_div_iff_mul_le (by omega)).mpr hp3_le_y
          omega
        have hlt_y : y / p + 1 < y := by
          have h1 : y / p ≤ y / 2 := Nat.div_le_div_left (by omega : 2 ≤ p) (by omega)
          omega
        have h16_sub : ((y / p + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (16 : ℕ) := by
          have hdiv : ((y / p : ℕ) : ℝ) ≤ (y : ℝ) / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self y p
          have hle1 : (y : ℝ) / (p : ℝ) ≤ (p : ℝ) ^ (15 : ℕ) := by
            rw [div_le_iff₀ hp_pos]
            have hzp : (z : ℝ) ^ (16 : ℕ) ≤ (p : ℝ) ^ (16 : ℕ) :=
              pow_le_pow_left₀ hz_pos.le (by exact_mod_cast hp_ge_z) 16
            have hp16 : (p : ℝ) ^ (15 : ℕ) * (p : ℝ) = (p : ℝ) ^ (16 : ℕ) := by ring
            linarith
          have hp15_ge : (1 : ℝ) ≤ (p : ℝ) ^ (15 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
          have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
          have h2 : (p : ℝ) ^ (15 : ℕ) + 1 ≤ (p : ℝ) ^ (16 : ℕ) := by
            have hp16 : (p : ℝ) ^ (16 : ℕ) = (p : ℝ) ^ (15 : ℕ) * (p : ℝ) := by ring
            nlinarith only [hp15_ge, hp_ge2, hp16]
          push_cast; linarith
        have hih := ih (y / p + 1) hlt_y p (le_trans hzZ hp_ge_z) hp2_lt h16_sub
        have hsh := siftSum_oneWeight_mul_le (y := y) (p := p) (z := p) (by omega)
        have hnum_le : ((y / p + 1 : ℕ) : ℝ) ≤ (1 + 2 * η) * ((y : ℝ) / (p : ℝ)) := by
          have hdiv_le : ((y / p : ℕ) : ℝ) ≤ (y : ℝ) / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self y p
          have hyp_ge : (Z₀ : ℝ) ≤ (y : ℝ) / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            have : Z₀ * p ≤ p * p * p := by
              have hzp' : Z₀ ≤ p := le_trans hzZ hp_ge_z
              have hp1 : 1 ≤ p := by omega
              nlinarith only [hzp', hp1]
            exact_mod_cast le_trans this hp3_le_y
          have hinv := hinv_n_le Z₀ (le_refl Z₀)
          have hZ_pos : (0 : ℝ) < (Z₀ : ℝ) := by exact_mod_cast (by omega : 0 < Z₀)
          have h400 : (400 : ℝ) ≤ η * (Z₀ : ℝ) := by
            have h1 := (div_le_iff₀ hZ_pos).mp hinv
            linarith
          push_cast; nlinarith only [hdiv_le, hyp_ge, h400, hη]
        have hom_pos : 0 < omegaMax := by unfold omegaMax; norm_num
        have hstep := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hlogp_pos.le)
          (by positivity : 0 ≤ (1 + δ') * omegaMax)
        have heq1 : (1 + δ') * omegaMax * ((y / p + 1 : ℕ) : ℝ) / Real.log (p : ℝ) =
            (1 + δ') * omegaMax * (((y / p + 1 : ℕ) : ℝ) / Real.log (p : ℝ)) := by ring
        have heq2 : (1 + δ') * omegaMax * ((1 + 2 * η) * ((y : ℝ) / (p : ℝ)) / Real.log (p : ℝ)) =
            (1 + δ') * (1 + 2 * η) * omegaMax * (y : ℝ) *
              ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))) := by
          field_simp [hp_pos.ne', hlogp_pos.ne']
        linarith
      have hlow_sum1 :
          ∑ p ∈ primeIco z M, siftSum oneWeight y p p ≤
            (1 + δ') * (1 + 2 * η) * omegaMax * (y : ℝ) *
              ∑ p ∈ primeIco z M, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hlow_term
      have hlow_prime_le := buchstab_low_prime_sum_le hη hη_small hZ₀_10000 hZ₀_pi hlog_ge
        hinv_log_le hlog_succ_ratio y z M hzZ hz_lt_M rfl hy_pos hlogy_pos hz_pos hlogz_pos
      -- Combine lower + upper + main!
      have hom_pos : 0 < omegaMax := by unfold omegaMax; norm_num
      have hlow_comb :
          ∑ p ∈ primeIco z M, siftSum oneWeight y p p ≤
            (1 + δ') * omegaMax * (y : ℝ) *
              ((1 + 10 * η) / Real.log (z : ℝ) - 3 / Real.log (y : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hlow_prime_le
          (by positivity : 0 ≤ (1 + δ') * (1 + 2 * η) * omegaMax * (y : ℝ))
        have h2 : (1 + 2 * η) * ((1 + 7 * η) * (1 / Real.log (z : ℝ)) - 3 / Real.log (y : ℝ)) ≤
            (1 + 10 * η) / Real.log (z : ℝ) - 3 / Real.log (y : ℝ) := by
          have h1z : 0 ≤ 1 / Real.log (z : ℝ) := by positivity
          have h1y : 0 ≤ 3 / Real.log (y : ℝ) := by positivity
          have hc1 : (1 + 2 * η) * (1 + 7 * η) ≤ 1 + 10 * η := by nlinarith only [hη, hη_small]
          rw [div_eq_mul_one_div (1 + 10 * η)]
          nlinarith only [hc1, h1z, h1y, hη]
        have hm2 := mul_le_mul_of_nonneg_left h2
          (by positivity : 0 ≤ (1 + δ') * omegaMax * (y : ℝ))
        have heq : (1 + δ') * (1 + 2 * η) * omegaMax * (y : ℝ) *
              ((1 + 7 * η) * (1 / Real.log (z : ℝ)) - 3 / Real.log (y : ℝ)) =
            (1 + δ') * omegaMax * (y : ℝ) *
              ((1 + 2 * η) * ((1 + 7 * η) * (1 / Real.log (z : ℝ)) - 3 / Real.log (y : ℝ))) := by ring
        linarith
      -- Key numerical margin: (1 + 20 η) (1 + log 2) + 10 η * 16 * omegaMax <= 3 * omegaMax
      have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have hmargin :
          (1 + 20 * η) * (1 + Real.log 2) + (1 + δ') * omegaMax * (10 * η * u) ≤
            (1 + δ') * omegaMax * 3 := by
        have h1 : (1 + 20 * η) * (1 + Real.log 2) ≤ (1 + δ') * ((1 + 20 * η) * (1 + Real.log 2)) := by
          have hnn : 0 ≤ (1 + 20 * η) * (1 + Real.log 2) := by positivity
          nlinarith only [hδ', hnn]
        have h2 : (1 + 20 * η) * (1 + Real.log 2) + omegaMax * (10 * η * u) ≤ omegaMax * 3 := by
          have h16 : 10 * η * u ≤ 160 * η := by nlinarith only [hη, hu_le16]
          unfold omegaMax at *
          nlinarith only [hη, hη_small, hlog2_lt, h16]
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 + δ')
        linarith
      have hmargin_div :
          (1 + 20 * η) * (1 + Real.log 2) * ((y : ℝ) / Real.log (y : ℝ)) +
            (1 + δ') * omegaMax * (y : ℝ) *
              ((1 + 10 * η) / Real.log (z : ℝ) - 3 / Real.log (y : ℝ)) ≤
          (1 + δ') * omegaMax * (y : ℝ) / Real.log (z : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hmargin
          (by positivity : 0 ≤ (y : ℝ) / Real.log (y : ℝ))
        have hu_eq : u * ((y : ℝ) / Real.log (y : ℝ)) = (y : ℝ) / Real.log (z : ℝ) := by
          dsimp [u]; field_simp [hlogy_pos.ne', hlogz_pos.ne']
        have hrew :
            ((1 + 20 * η) * (1 + Real.log 2) + (1 + δ') * omegaMax * (10 * η * u)) *
                ((y : ℝ) / Real.log (y : ℝ)) =
              (1 + 20 * η) * (1 + Real.log 2) * ((y : ℝ) / Real.log (y : ℝ)) +
                (1 + δ') * omegaMax * (10 * η) * ((y : ℝ) / Real.log (z : ℝ)) := by
          calc _ = (1 + 20 * η) * (1 + Real.log 2) * ((y : ℝ) / Real.log (y : ℝ)) +
                (1 + δ') * omegaMax * (10 * η) * (u * ((y : ℝ) / Real.log (y : ℝ))) := by ring
            _ = _ := by rw [hu_eq]
        have hrew2 :
            (1 + δ') * omegaMax * 3 * ((y : ℝ) / Real.log (y : ℝ)) =
              (1 + δ') * omegaMax * (y : ℝ) * (3 / Real.log (y : ℝ)) := by ring
        have hrew3 :
            (1 + δ') * omegaMax * (y : ℝ) *
              ((1 + 10 * η) / Real.log (z : ℝ) - 3 / Real.log (y : ℝ)) =
            (1 + δ') * omegaMax * (y : ℝ) / Real.log (z : ℝ) +
              (1 + δ') * omegaMax * (10 * η) * ((y : ℝ) / Real.log (z : ℝ)) -
              (1 + δ') * omegaMax * (y : ℝ) * (3 / Real.log (y : ℝ)) := by ring
        linarith
      linarith

theorem eventually_siftSum_oneWeight_le_omegaMax {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z₀ : ℕ, 100 ≤ Z₀ ∧
      (∀ y z : ℕ, Z₀ ≤ y → y ≤ z * z →
        siftSum oneWeight y 1 z ≤ (1 + δ) * (y : ℝ) / Real.log (y : ℝ)) ∧
      (∀ y z : ℕ, Z₀ ≤ z → z * z < y → (y : ℝ) ≤ (z : ℝ) ^ (16 : ℕ) →
        siftSum oneWeight y 1 z ≤ (1 + δ) * omegaMax * (y : ℝ) / Real.log (z : ℝ)) ∧
      (∀ y z : ℕ, Z₀ ≤ z → z * z < y →
        Real.log (y : ℝ) ≤ (2 + min δ 1 / 4) * Real.log (z : ℝ) →
        siftSum oneWeight y 1 z ≤ (1 + δ) * (y : ℝ) / Real.log (y : ℝ)) := by
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  let η : ℝ := min (δ' / 128) (1 / 200000)
  have hη : 0 < η := by positivity
  have hη_le_d : η ≤ δ' / 128 := min_le_left _ _
  have hη_small : η ≤ 1 / 200000 := min_le_right _ _
  rcases eventually_atTop.mp (eventually_pi_bounds hη) with ⟨X_pi, hX_pi⟩
  let Z₀ : ℕ := max 10000 (max (Nat.ceil X_pi + 10) (Nat.ceil (Real.exp (400 / η)) + 10))
  have hZ₀_100 : 100 ≤ Z₀ := by omega
  have hZ₀_10000 : 10000 ≤ Z₀ := le_max_left _ _
  have hZ₀_pi : ∀ n : ℕ, Z₀ ≤ n →
      (Nat.primeCounting n : ℝ) ≤ (1 + η) * (n : ℝ) / Real.log (n : ℝ) := by
    intro n hn
    have hxn : X_pi ≤ (n : ℝ) := by
      have h1 : Nat.ceil X_pi ≤ Z₀ :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 : X_pi ≤ (Nat.ceil X_pi : ℝ) := Nat.le_ceil X_pi
      have h3 : (Nat.ceil X_pi : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans h1 hn
      linarith
    have h := (hX_pi (n : ℝ) hxn).2
    unfold piReal at h
    rw [Nat.floor_natCast] at h
    exact h
  have hlogZ₀ : 400 / η ≤ Real.log (Z₀ : ℝ) := by
    have h1 : Real.exp (400 / η) ≤ (Z₀ : ℝ) := by
      have hce : Nat.ceil (Real.exp (400 / η)) ≤ Z₀ :=
        le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hce)
    rw [← Real.log_exp (400 / η)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlog_ge : ∀ n : ℕ, Z₀ ≤ n → 400 / η ≤ Real.log (n : ℝ) := fun n hn =>
    le_trans hlogZ₀ (Real.log_le_log (by exact_mod_cast (by omega : 0 < Z₀)) (by exact_mod_cast hn))
  have hinv_log_le : ∀ n : ℕ, Z₀ ≤ n → 1 / Real.log (n : ℝ) ≤ η / 400 := fun n hn => by
    have hl := hlog_ge n hn
    have hl_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hl
    rw [div_le_iff₀ hl_pos]
    have h1 : (400 : ℝ) ≤ Real.log (n : ℝ) * η := (div_le_iff₀ hη).mp hl
    linarith
  have hlog_succ_ratio : ∀ n : ℕ, Z₀ ≤ n →
      Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) ≤ 1 + η := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge n hn)
    have h1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ))
      rw [Real.log_div (by positivity) hn_pos.ne'] at h
      have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      linarith
    have h2 : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
    have h3 : (1 : ℝ) / Real.log (n : ℝ) ≤ η := le_trans (hinv_log_le n hn) (by linarith)
    rw [div_le_iff₀ hln_pos]
    have h4 : (1 : ℝ) ≤ η * Real.log (n : ℝ) := (div_le_iff₀ hln_pos).mp h3
    linarith
  have hinv_n_le : ∀ n : ℕ, Z₀ ≤ n → (1 : ℝ) / (n : ℝ) ≤ η / 400 := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hn_pos) (by linarith)
    exact le_trans (one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) (hlog_ge n hn)) hlog_le_n)
      (hinv_log_le n hn)
  -- Helper: `1 + piReal m <= (1 + 2 * η) * m / log m` for `Z₀ <= m`.
  have hpi_plus_one : ∀ m : ℕ, Z₀ ≤ m →
      1 + piReal (m : ℝ) ≤ (1 + 2 * η) * (m : ℝ) / Real.log (m : ℝ) := by
    intro m hm
    have hpi := hZ₀_pi m hm
    unfold piReal
    rw [Nat.floor_natCast]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge m hm)
    have h1_le : (1 : ℝ) ≤ η * (m : ℝ) / Real.log (m : ℝ) := by
      rw [le_div_iff₀ hlm_pos]
      have hlog_le : Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 2))
        rw [Real.log_rpow hm_pos] at h; linarith
      have hm_ge : (2 / η) ^ 2 ≤ (m : ℝ) := by
        have hl := hlog_ge m hm
        have hexp : Real.exp (400 / η) ≤ (m : ℝ) := by
          rw [← Real.exp_log hm_pos]; exact Real.exp_le_exp.mpr hl
        have hpoly : (2 / η) ^ 2 ≤ Real.exp (400 / η) := by
          have h0 : 0 ≤ 400 / η := by positivity
          have hs := Real.sum_le_exp_of_nonneg h0 3
          simp [Finset.sum_range_succ, Nat.factorial] at hs
          have hsq : (2 / η) ^ 2 ≤ (400 / η) ^ 2 / 2 := by
            have h1' : (2 / η) ^ 2 = 4 / η ^ 2 := by ring
            have h2' : (400 / η) ^ 2 / 2 = 80000 / η ^ 2 := by ring
            rw [h1', h2']
            exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)
          linarith
        linarith
      have hrt : 2 / η ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hm_pos.le]; exact hm_ge
      have hinv : (1 : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 2) ≤ η / 2 := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
        have : (2 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) * η := (div_le_iff₀ hη).mp hrt
        linarith
      have hmul := mul_le_mul_of_nonneg_right hinv hm_pos.le
      have heq : (1 : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsp : (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        have hne : (m : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        calc (1 : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ)
            = (1 : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 2) *
                ((m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2)) := by rw [← hsp]
          _ = (m : ℝ) ^ ((1 : ℝ) / 2) := by field_simp [hne]
      linarith
    have hsplit : (1 + 2 * η) * (m : ℝ) / Real.log (m : ℝ) =
        η * (m : ℝ) / Real.log (m : ℝ) + (1 + η) * (m : ℝ) / Real.log (m : ℝ) := by ring
    linarith
  have hpart1_tight : ∀ y z : ℕ, Z₀ ≤ y → y ≤ z * z →
      siftSum oneWeight y 1 z ≤ (1 + 2 * η) * (y : ℝ) / Real.log (y : ℝ) :=
    fun y z hy hyz => le_trans (siftSum_oneWeight_le_pi_of_sq hyz) (hpi_plus_one y hy)
  -- Helper: upper-range prime sum `sum_{p in primeIco A (sqrt y + 1)} siftSum oneWeight y p p`
  have hupper_sum := buchstab_upper_sum_le hη hη_small hZ₀_10000 hZ₀_pi hlog_ge hinv_log_le hlog_succ_ratio hpi_plus_one
  have hpart2 := buchstab_part2_le hδ' hη hη_le_d hη_small hZ₀_10000 hZ₀_pi hlog_ge
    hinv_log_le hlog_succ_ratio hinv_n_le hpart1_tight hupper_sum
  -- Assemble all 3 parts
  refine ⟨Z₀, hZ₀_100, ?_, ?_, ?_⟩
  · intro y z hy hyz
    have h1 := hpart1_tight y z hy hyz
    have hly : 0 < Real.log (y : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge y hy)
    have hmul : (1 + 2 * η) * (y : ℝ) ≤ (1 + δ) * (y : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact le_trans h1 (div_le_div_of_nonneg_right hmul hly.le)
  · intro y z hz hzy hy16
    have h1 := hpart2 y z hz hzy hy16
    have hom_pos : 0 < omegaMax := by unfold omegaMax; norm_num
    have hlz : 0 < Real.log (z : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge z hz)
    have hmul : (1 + δ') * omegaMax * (y : ℝ) ≤ (1 + δ) * omegaMax * (y : ℝ) := by
      have : (1 + δ') * omegaMax ≤ (1 + δ) * omegaMax :=
        mul_le_mul_of_nonneg_right (by linarith) hom_pos.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact le_trans h1 (div_le_div_of_nonneg_right hmul hlz.le)
  · intro y z hz hzy hlog_u
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge z hz)
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hZy : Z₀ ≤ y := by nlinarith
    have hlogy_pos : 0 < Real.log (y : ℝ) := lt_of_lt_of_le (by positivity) (hlog_ge y hZy)
    have hZ2y : Z₀ * Z₀ < y := lt_of_le_of_lt (Nat.mul_le_mul hz hz) hzy
    have hzy_sq : z ≤ Nat.sqrt y + 1 := by
      have : z * z ≤ y := by omega
      have := Nat.le_sqrt.mpr this; omega
    have hyz3 : (y : ℝ) ≤ (z : ℝ) ^ (3 : ℕ) := by
      rw [← Real.log_le_log_iff hy_pos (by positivity), Real.log_pow]
      push_cast; nlinarith
    have hb := buchstab_identity oneWeight y 1 z (Nat.sqrt y + 1) (le_refl 1) hzy_sq
    simp only [one_mul] at hb
    have hsq_y : y ≤ (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := by
      have := Nat.lt_succ_sqrt y; nlinarith
    have hmain := hpart1_tight y (Nat.sqrt y + 1) hZy hsq_y
    have hup := hupper_sum y z hz hzy_sq hyz3 hZ2y
    have hdeq : siftSum oneWeight y 1 z =
        siftSum oneWeight y 1 (Nat.sqrt y + 1) +
          ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight y p p := by
      change siftSum oneWeight y 1 (Nat.sqrt y + 1) =
        siftSum oneWeight y 1 z - ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight y p p at hb
      linarith
    rw [hdeq]
    have hu_le : Real.log (y : ℝ) / Real.log (z : ℝ) ≤ 2 + δ' / 4 :=
      (div_le_iff₀ hlogz_pos).mpr (by linarith)
    have hu_gt2 : 2 < Real.log (y : ℝ) / Real.log (z : ℝ) := by
      rw [lt_div_iff₀ hlogz_pos]
      have hlt : (z : ℝ) ^ (2 : ℕ) < (y : ℝ) := by exact_mod_cast (by nlinarith : z ^ 2 < y)
      have := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hlog_sub : Real.log (Real.log (y : ℝ) / Real.log (z : ℝ) - 1) ≤ δ' / 4 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (y : ℝ) / Real.log (z : ℝ) - 1)
      linarith
    have hup2 :
        (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ) / Real.log (z : ℝ) - 1) + 4 * η) ≤
          (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) * (δ' / 4 + 4 * η) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfac : (1 + 2 * η) + (1 + 2 * η) * (1 + 10 * η) * (δ' / 4 + 4 * η) ≤ 1 + δ := by
      have hprod : (1 + 2 * η) * (1 + 10 * η) ≤ 2 := by nlinarith only [hη, hη_small]
      have hmul' : (1 + 2 * η) * (1 + 10 * η) * (δ' / 4 + 4 * η) ≤ 2 * (δ' / 4 + 4 * η) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ (y : ℝ) / Real.log (y : ℝ))
    have h1 : (1 + δ) * ((y : ℝ) / Real.log (y : ℝ)) = (1 + δ) * (y : ℝ) / Real.log (y : ℝ) := by ring
    have h2 : (1 + 2 * η) * (y : ℝ) / Real.log (y : ℝ) +
        (1 + 2 * η) * (1 + 10 * η) * ((y : ℝ) / Real.log (y : ℝ)) * (δ' / 4 + 4 * η) =
        ((1 + 2 * η) + (1 + 2 * η) * (1 + 10 * η) * (δ' / 4 + 4 * η)) *
          ((y : ℝ) / Real.log (y : ℝ)) := by ring
    linarith

end ExactAbelAndBuchstab

end Maynard2019PrimesMissingDecimalDigit
