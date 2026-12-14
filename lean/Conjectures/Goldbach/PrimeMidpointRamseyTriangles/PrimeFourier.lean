import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.PrimeFourierCore
import Conjectures.Goldbach.Dirichlet1842PigeonholeDiophantineApproximation
import Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.ModelFourier
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.MajorFourier
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Exponents

/-!
# Uniform approximation by the truncated Ramanujan model

Choose a Dirichlet fraction a / q. For q ≤ R both Fourier sums have the
same principal term. For q > R use the Helfgott bound for the Mangoldt
sum and subtract the higher prime powers.
-/

noncomputable section
namespace PrimeMid

open Filter Finset Arc

private theorem find_fraction {Y : ℕ} {α : ℝ} (hα : 0 ≤ α) (hY : 1 ≤ Y) :
    ∃ (a q : ℕ) (β : ℝ), 1 ≤ q ∧ q ≤ Y ∧ a.Coprime q ∧
      |β| ≤ 1 / ((q : ℝ) * Y) ∧ α = (a : ℝ) / q + β := by
  obtain ⟨a, q, hq, hqY, hc, hd⟩ :=
    Conjectures.Goldbach.Dirichlet1842PigeonholeDiophantineApproximation α Y hY
  have ha := numerator_nonneg hα hq hqY hd
  have hap : (a.natAbs : ℝ) = (a : ℝ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg ha]
  refine ⟨a.natAbs, q, α - (a : ℝ) / q, hq, hqY, ?_, hd.le, by rw [hap]; ring⟩
  change Nat.gcd a.natAbs (Int.natAbs (q : ℤ)) = 1 at hc
  simpa only [Int.natAbs_natCast, Nat.Coprime] using hc

/-- On the minor arcs the denominator bounds control the two terms
involving q in the estimate for the Mangoldt sum. -/
private theorem minor_fourier :
    ∃ J : ℝ, 0 < J ∧ ∀ (X R Y a q : ℕ) (β : ℝ),
      1 ≤ X → 1 ≤ R → R ≤ q → q ≤ Y → a.Coprime q →
      |β| ≤ 1 / ((q : ℝ) * Y) →
      ‖ft X w ((a : ℝ) / q + β)‖ ≤ J * cost X R Y * Real.log (6 * (X : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hmin⟩ := Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum.1
  refine ⟨6 + 3 * C, by positivity, ?_⟩
  intro X R Y a q β hX hR hRq hqY ha hβ
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hrq : (R : ℝ) ≤ q := by exact_mod_cast hRq
  have hqy : (q : ℝ) ≤ Y := by exact_mod_cast hqY
  have hp : 0 < (q : ℝ) := by linarith
  let α := (a : ℝ) / q + β
  have hα : |α - ((a : ℤ) : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    simp only [α, Int.cast_natCast, add_sub_cancel_left]
    exact hβ.trans (one_div_le_one_div_of_le (by positivity) (by rw [sq]; gcongr))
  have hh := hmin (3 * (X : ℝ)) α (a : ℤ) q (by linarith) (hR.trans hRq)
    (by simpa only [Int.natAbs_natCast]) hα
  have hf : ⌊3 * (X : ℝ)⌋₊ = 3 * X := by
    rw [show 3 * (X : ℝ) = ((3 * X : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  rw [hf] at hh
  calc
    ‖ft X w α‖ ≤ ‖ft X w α - lambdaSum X α‖ + ‖lambdaSum X α‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := (add_le_add (prime_powers_fourier hX α) hh).trans
      (minor_cost hx hr hrq hqy hC.le)

private theorem two_arcs (grh : GRH) :
    ∃ J : ℝ, 0 < J ∧ ∀ (X R Y a q : ℕ) (β : ℝ),
      1 ≤ X → 1 ≤ R → R ≤ Y → Y ≤ X → 1 ≤ q → q ≤ Y → a.Coprime q →
      |β| ≤ 1 / ((q : ℝ) * Y) →
      ‖ft X w ((a : ℝ) / q + β) - (if q ≤ R then resonance X q β else 0)‖ ≤
        J * cost X R Y * Real.log (6 * (X : ℝ)) ^ 4 := by
  obtain ⟨A, hA, hmajor⟩ := major_fourier grh
  obtain ⟨J, hJ, hminor⟩ := minor_fourier
  refine ⟨A + J, by positivity, ?_⟩
  intro X R Y a q β hX hR hRY hYX hq hqY ha hβ
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hr : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ (Y : ℝ) := Nat.cast_nonneg _
  have hc := cost_nonneg (show 0 ≤ (X : ℝ) by positivity) hr hy
  have hlog : 0 ≤ Real.log (6 * (X : ℝ)) ^ 4 := by positivity
  by_cases h : q ≤ R
  · rw [ite_eq_left h]
    apply (hmajor X R Y a q β hX hq h hRY hYX ha hβ).trans
    exact (major_cost hx hr hy hA.le).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ.le) hc) hlog)
  · rw [ite_eq_right h, sub_zero]
    exact (hminor X R Y a q β hX hR (le_of_not_ge h) hqY ha hβ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hc) hlog)

/-- The same rational frequency serves for the prime sum and the model.
Their principal terms therefore cancel before taking a norm. -/
theorem prime_model_fourier (grh : GRH) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖ft X (fun n => w n - model (radius X) n) α‖ ≤ (X : ℝ) ^ (39 / 40 : ℝ) := by
  obtain ⟨J, hJ, hprime⟩ := two_arcs grh
  filter_upwards [eventually_fourier_params, eventually_fourier_error J hJ] with X hp herr
  obtain ⟨hR, hRY, hYX⟩ := hp
  have hY : 1 ≤ height X := by omega
  intro α hα
  obtain ⟨a, q, β, hq, hqY, ha, hβ, rfl⟩ := find_fraction hα.1 hY
  let R := radius X
  let Y := height X
  let t := (a : ℝ) / q + β
  let m := if q ≤ R then resonance X q β else 0
  have hmod := model_fourier (X:=X) hq hqY hRY ha hβ
  have hw := hprime X R Y a q β (hY.trans hYX) hR (by dsimp [R, Y]; omega) hYX hq hqY ha hβ
  rw [ft_sub]
  calc
    ‖ft X w t - ft X (model R) t‖ ≤ ‖ft X w t - m‖ + ‖m - ft X (model R) t‖ :=
      by simpa only [sub_add_sub_cancel] using norm_add_le (ft X w t - m) (m - ft X (model R) t)
    _ = ‖ft X (model R) t - m‖ + ‖ft X w t - m‖ := by rw [norm_sub_rev m, add_comm]
    _ ≤ _ := (add_le_add hmod hw).trans herr

end PrimeMid
