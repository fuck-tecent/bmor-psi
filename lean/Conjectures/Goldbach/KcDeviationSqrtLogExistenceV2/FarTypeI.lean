import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Weyl
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ArchiveVaughan

namespace KcSqrtLogFar

open Finset KcSqrtLogWeyl
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

def offBoxes (θ Q η : ℝ) : Prop :=
  ∀ s : ℕ, 0 < s → (s : ℝ) ≤ Q → ∀ j : ℤ, η < |(s : ℝ) * θ - j|

theorem scaled_approx {θ Q η : ℝ} {R v : ℕ}
    (hv : 0 < v) (hR : 0 < R) (hbox : offBoxes θ Q η)
    (hη : 1 / ((R : ℝ) + 1) ≤ η) :
    ∃ t : ℚ, t.den ≤ R ∧ Q < (v : ℝ) * t.den ∧
      |θ * v - (t : ℝ)| ≤ 1 / (t.den : ℝ)^2 := by
  obtain ⟨t, ht, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le (θ * v) hR
  have hq : 0 < (t.den : ℝ) := Nat.cast_pos.mpr t.pos
  have he : (t.den : ℝ) * (θ * v - (t : ℝ)) = ((v * t.den : ℕ) : ℝ) * θ - t.num := by
    rw [Rat.cast_def, Nat.cast_mul]
    field_simp
  have hnear : |((v * t.den : ℕ) : ℝ) * θ - t.num| ≤ η := by
    rw [← he, abs_mul, abs_of_pos hq]
    calc
      _ ≤ (t.den : ℝ) * (1 / (((R : ℝ) + 1) * t.den)) :=
        mul_le_mul_of_nonneg_left ht hq.le
      _ = 1 / ((R : ℝ) + 1) := by field_simp
      _ ≤ η := hη
  refine ⟨t, hden, ?_, ht.trans ?_⟩
  · by_contra! hvq
    exact (not_lt_of_ge hnear) (hbox (v * t.den) (Nat.mul_pos hv t.pos)
      (by simpa only [Nat.cast_mul] using hvq) t.num)
  · apply one_div_le_one_div_of_le (sq_pos_of_pos hq)
    rw [pow_two]
    have : (t.den : ℝ) ≤ R := by exact_mod_cast hden
    exact mul_le_mul_of_nonneg_right (by linarith) hq.le

noncomputable def rowBudget (d N T R S : ℕ) (Q : ℝ) : ℝ :=
  let f := d.factorial
  let b := f * N^(d-1)
  (2 : ℝ) ^ (2 ^ (d-1) : ℕ) * f * (T : ℝ)^(d-2) * (N : ℝ)^(2^(d-1) : ℕ) *
    (((d-1 : ℕ) : ℝ) / N + 2*(1 + Real.log b) * ((S : ℝ)^d / Q) +
      56 * Real.log (1+2*(R : ℝ)) / N +
      (2 + 28*Real.log (1+2*(R : ℝ))) * R / (f*(N : ℝ)^d))

private theorem budget_le {d N T q R S : ℕ} {Q : ℝ} (hN : 1 ≤ N) (hq : 0 < q)
    (hR : q ≤ R) (hQ : 0 < Q) (hscale : Q ≤ (S : ℝ)^d * q) :
    weylRealBudget d N T q ≤ rowBudget d N T R S Q := by
  unfold weylRealBudget rowBudget
  dsimp only
  have hqR : (q : ℝ) ≤ R := by exact_mod_cast hR
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hInv : (1 : ℝ)/q ≤ (S : ℝ)^d/Q := by
    apply (div_le_div_iff₀ hqr hQ).2
    simpa only [one_mul] using hscale
  have hlog : Real.log (1+2*(q : ℝ)) ≤ Real.log (1+2*(R : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hb : (1 : ℕ) ≤ d.factorial * N^(d-1) :=
    Nat.mul_pos (Nat.factorial_pos d) (pow_pos (by omega) _)
  have hlogb : 0 ≤ Real.log ((d.factorial * N^(d-1) : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hb)
  have hlogq : 0 ≤ Real.log (1+2*(q : ℝ)) := Real.log_nonneg (by linarith)
  have first : 2*(1+Real.log ((d.factorial * N^(d-1) : ℕ) : ℝ)) / q ≤
      2*(1+Real.log ((d.factorial * N^(d-1) : ℕ) : ℝ)) * ((S : ℝ)^d/Q) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hInv (by positivity :
      0 ≤ 2*(1+Real.log ((d.factorial * N^(d-1) : ℕ) : ℝ)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  gcongr
  linarith

theorem typeI_initial {d N T R S a k : ℕ} {θ Q η : ℝ}
    (hd : 2 ≤ d) (hN : 1 ≤ N) (hR : 0 < R) (ha : 0 < a) (haS : a ≤ S) (hk : k ≤ N)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ N^(d-1) → m.divisors.card ≤ T)
    (hQ : 0 < Q) (hη : 1 / ((R : ℝ)+1) ≤ η) (hbox : offBoxes θ Q η) :
    ‖∑ n ∈ Ioc 0 k, phase (θ * ((a * n : ℕ) : ℝ)^d)‖ ^ (2^(d-1) : ℕ) ≤
      rowBudget d N T R S Q := by
  obtain ⟨t, htR, htQ, ht⟩ := scaled_approx (pow_pos ha d) hR hbox hη
  have hset : Ioc 0 k = Icc 1 k := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  have hlen : (Icc 1 k).card ≤ N := by rw [Nat.card_Icc]; omega
  rw [Nat.cast_pow, Rat.cast_def] at ht
  have hw := norm_monomial_Icc hd hN hlen t.pos t.reduced ht hT hdiv
  have hscale : Q ≤ (S : ℝ)^d * t.den := by
    rw [Nat.cast_pow] at htQ
    exact htQ.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast haS) _) (Nat.cast_nonneg _))
  rw [hset]
  simpa only [Nat.cast_mul, mul_pow, mul_assoc] using
    hw.trans (budget_le hN t.pos htR hQ hscale)

open OAI.Problem337.Vaughan

theorem vaughan_typeI_far {d N T R S U V : ℕ} {θ Q η : ℝ}
    (hd : 2 ≤ d) (hN : 1 ≤ N) (hR : 0 < R) (hU : U ≤ S) (hUV : U * V ≤ S)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ N^(d-1) → m.divisors.card ≤ T)
    (hQ : 0 < Q) (hη : 1 / ((R : ℝ)+1) ≤ η) (hbox : offBoxes θ Q η) :
    let w := fun n : ℕ => phase (θ * (n : ℝ)^d)
    let B := (rowBudget d N T R S Q) ^ (((2^(d-1) : ℕ) : ℝ)⁻¹)
    ‖weightedSum (Ioc 0 N) w (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤
      2 * Real.log N * (min U N : ℕ) * B ∧
    ‖weightedSum (Ioc 0 N) w (typeICoefficient U V * ζ)‖ ≤
      Real.log N * (min (U*V) N : ℕ) * B := by
  dsimp only
  let B := (rowBudget d N T R S Q) ^ (((2^(d-1) : ℕ) : ℝ)⁻¹)
  have hrows (a k : ℕ) (ha : 0 < a) (has : a ≤ S) (hk : k ≤ N) :
      ‖∑ n ∈ Ioc 0 k, phase (θ * ((a*n : ℕ) : ℝ)^d)‖ ≤ B := by
    have h := typeI_initial hd hN hR ha has hk hT hdiv hQ hη hbox
    exact (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) ((pow_nonneg (norm_nonneg _) _).trans h)
      (by positivity)).2 (by simpa only [Real.rpow_natCast] using h)
  constructor
  · apply (first_typeI_bound _ N U (fun _ => B) ?_).trans
    · simp [B, mul_assoc]
    · intro a ha k hk
      exact hrows a k (mem_Ioc.mp ha).1 ((mem_Ioc.mp ha).2.trans ((min_le_left _ _).trans hU))
        (hk.trans (Nat.div_le_self _ _))
  · apply (second_typeI_bound _ N U V (fun _ => B) ?_).trans
    · simp [B, mul_assoc]
    · intro a ha
      exact hrows a (N/a) (mem_Ioc.mp ha).1 ((mem_Ioc.mp ha).2.trans ((min_le_left _ _).trans hUV))
        (Nat.div_le_self _ _)

end KcSqrtLogFar
