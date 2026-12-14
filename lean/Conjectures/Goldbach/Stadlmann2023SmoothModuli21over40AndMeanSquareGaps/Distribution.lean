import Mathlib
import Conjectures.Goldbach.Stadlmann2023SmoothModuli21over40AndMeanSquareGaps.Moduli

open Finset Filter Classical PrimeGap186

namespace StadlmannSmooth

lemma size {B Y : ℝ} {a : ℤ} {q : ℕ} (hq : q ∈ family B Y a) {Z : ℝ} (hZ : B ≤ Z) :
    q ∈ Icc 1 ⌊Z⌋₊ := by
  have hm := mem_Icc.mp (mem_filter.mp hq).1
  exact mem_Icc.mpr ⟨hm.1, hm.2.trans (Nat.floor_mono hZ)⟩

lemma halves (S : Finset ℕ) (b : ℕ) (T base rate : ℝ) (hT : 0 < T) (hr : 0 ≤ rate)
    (hsmall : ∀ N : ℕ, (N : ℝ) ≤ 2 * T → ∑ q ∈ S, discrepancy (Icc 1 N) q b ≤ base)
    (hlarge : ∀ N : ℕ, T ≤ (N : ℝ) / 2 →
      ∑ q ∈ S, discrepancy (Icc (N / 2 + 1) N) q b ≤ rate * ((N : ℝ) / 2)) (N : ℕ) :
    ∑ q ∈ S, discrepancy (Icc 1 N) q b ≤ base + rate * N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hn : (N : ℝ) ≤ 2 * T
    · exact (hsmall N hn).trans (le_add_of_nonneg_right (by positivity))
    have hpos : 0 < N := Nat.cast_pos.mp (show (0 : ℝ) < N by linarith)
    have hhalf : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self N 2
    refine (split_sum S b N).trans ((add_le_add (ih (N / 2) (by omega))
      (hlarge N (by linarith))).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hhalf hr]

theorem distribution (rank3 : RankThreeKloostermanBound186)
    (rank2 : RankTwoKloostermanCorrelationBound186) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (a : ℤ), 3 ≤ x →
      ∑ q ∈ family (x ^ (21 / 40 - ε)) (x ^ δ) a,
        |(((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ (p : ℤ) - a)).card : ℝ) -
         (((Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ Nat.Coprime p q)).card : ℝ) /
           (q.totient : ℝ)| ≤ C * x / Real.log x ^ A := by
  let c := min (ε / 2) (1 / 100)
  let t := 1 - c
  let θ := 21 / 40 - c
  let σ := c / 4
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 / 100 := min_le_right _ _
  have hce : c ≤ ε / 2 := min_le_left _ _
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hθ : 0 < θ := by unfold θ; linarith
  have hθ' : θ < 1 := by unfold θ; linarith
  have hs : 0 < σ := by unfold σ; positivity
  have hgap : 21 / 40 - ε ≤ t * θ := by unfold t θ; nlinarith [sq_nonneg c]
  refine ⟨t * σ, by positivity, fun A hA => ?_⟩
  obtain ⟨K, X, hK, hX, bound⟩ := intervals rank3 rank2 (1 / 80 - c / 4) (c / 2) θ σ A
    (by linarith) (by positivity) (by linarith) hθ (by unfold θ; linarith)
    hs (by unfold σ; linarith) hA
  obtain ⟨P, L, hL, crude⟩ := small_intervals θ hθ hθ'
  have grow : ∀ᶠ x : ℝ in atTop, Real.log x ^ ((P : ℝ) + A) ≤ x ^ (1 - t) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop ((P : ℝ) + A)
      (sub_pos.mpr ht')).def zero_lt_one, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg (Real.log_nonneg hx1) ((P : ℝ) + A)),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) (1 - t))] using hx
  obtain ⟨Z, hZ⟩ := eventually_atTop.1
    (grow.and ((tendsto_rpow_atTop ht).eventually_ge_atTop X))
  let U := max 3 Z
  have hU : 3 ≤ U := le_max_left _ _
  have hlu : 0 < Real.log U := Real.log_pos (by linarith)
  let D := L * Real.log U ^ ((P : ℝ) + A)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D + L + K / t ^ A, by positivity, fun x a hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  let B := x ^ (21 / 40 - ε)
  let Y := x ^ (t * σ)
  let S := family B Y a
  obtain ⟨I, b, hI, hb, hrep⟩ := representatives B Y a
  have hcop : ∀ q ∈ S, Nat.Coprime b q := fun q hq => (hrep q hq).2.1
  rw [sum_congr (s₂ := S) rfl (fun q hq => count_eq (Icc 1 ⌊x⌋₊) q b a (hrep q hq).2.2)]
  have hlog : Real.log x ^ ((P : ℝ) + A) = Real.log x ^ P * Real.log x ^ A := by
    rw [Real.rpow_add hl, Real.rpow_natCast]
  by_cases hxZ : x < Z
  · have hB : B ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx1
      (by unfold θ; linarith)
    have hbelow := crude x (le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) hx)
      S (fun _ hq => size hq hB) b hcop ⌊x⌋₊ (by linarith [Nat.floor_le hx0.le])
    refine hbelow.trans ?_
    have hpow : Real.log x ^ ((P : ℝ) + A) ≤ Real.log U ^ ((P : ℝ) + A) := by
      apply Real.rpow_le_rpow hl.le _ (by positivity)
      exact Real.log_le_log hx0 (hxZ.le.trans (le_max_right _ _))
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = L * Real.log x ^ ((P : ℝ) + A) * x := by rw [hlog]; ring
      _ ≤ D * x := by unfold D; gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right hL.le)
        (le_add_of_nonneg_right (by positivity))) hx0.le
  obtain ⟨hg, hscale⟩ := hZ x (le_of_not_gt hxZ)
  have hT : 0 < x ^ t := by positivity
  have hB : B ≤ (x ^ t) ^ θ := by
    rw [← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hgap
  let rate := K / t ^ A / Real.log x ^ A
  have hrate : 0 < rate := by unfold rate; positivity
  have hsmall (N : ℕ) (hn : (N : ℝ) ≤ 2 * x ^ t) :
      ∑ q ∈ S, discrepancy (Icc 1 N) q b ≤ L * x / Real.log x ^ A := by
    refine (crude _ (hX.trans hscale) S (fun _ hq => size hq hB) b hcop N hn).trans ?_
    have hlog' : Real.log (x ^ t) ≤ Real.log x := by
      rw [Real.log_rpow hx0]
      nlinarith
    have hlog0 := Real.log_nonneg (Real.one_le_rpow hx1 ht.le)
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ L * x ^ t * Real.log x ^ P * Real.log x ^ A := by gcongr
      _ = L * x ^ t * Real.log x ^ ((P : ℝ) + A) := by rw [hlog]; ring
      _ ≤ L * x ^ t * x ^ (1 - t) := by gcongr
      _ = L * x := by rw [mul_assoc, ← Real.rpow_add hx0, show t + (1 - t) = 1 by ring, Real.rpow_one]
  have hlarge (N : ℕ) (hn : x ^ t ≤ (N : ℝ) / 2) :
      ∑ q ∈ S, discrepancy (Icc (N / 2 + 1) N) q b ≤ rate * ((N : ℝ) / 2) := by
    let y := (N : ℝ) / 2
    have hy : 0 < y := hT.trans_le hn
    have hN : 0 < N := Nat.cast_pos.mp (show (0 : ℝ) < N by linarith)
    have hu : y ≤ ((N / 2 + 1 : ℕ) : ℝ) := by
      rw [show y = (N : ℝ) / 2 from rfl, div_le_iff₀ (by norm_num)]
      exact_mod_cast (show N ≤ (N / 2 + 1) * 2 by omega)
    have hv : ((N / 2 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (show N / 2 + 1 ≤ N by omega)
    have hint := bound y (hscale.trans hn) _ _ hu hv (by unfold y; linarith) I hI b hb
    rw [Nat.ceil_natCast, Nat.floor_natCast] at hint
    have hB' : B ≤ y ^ θ := hB.trans (Real.rpow_le_rpow hT.le hn hθ.le)
    have hY : Y ≤ y ^ σ := by
      unfold Y
      rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow hT.le hn hs.le
    have hlower : t * Real.log x ≤ Real.log y := by
      rw [← Real.log_rpow hx0]
      exact Real.log_le_log hT hn
    have hr : K * y / Real.log y ^ A ≤ rate * y := by
      calc
        _ ≤ K * y / (t * Real.log x) ^ A := by gcongr
        _ = rate * y := by unfold rate; rw [Real.mul_rpow ht.le hl.le]; ring
    refine le_trans ?_ (hint.trans hr)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro q hq
    exact mem_filter.mpr ⟨size hq hB', (hrep q hq).1, dense hq hY⟩
  refine (halves S b _ _ rate hT hrate.le hsmall hlarge ⌊x⌋₊).trans ?_
  calc
    _ ≤ L * x / Real.log x ^ A + rate * x := by gcongr; exact Nat.floor_le hx0.le
    _ = (L + K / t ^ A) * x / Real.log x ^ A := by unfold rate; ring
    _ ≤ _ := by gcongr; linarith

end StadlmannSmooth
