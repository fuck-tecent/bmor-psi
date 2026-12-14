import Conjectures.Goldbach.Ogp12DiagonalWeighted.DivisorSum
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Euler

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter Topology ArithmeticFunction Complex OAI.LargePrimeGaps
open scoped Classical FourierTransform
noncomputable section

lemma roots_one (a b : ℕ) : roots a b 1 = 1 := by
  unfold roots
  have h : ((range 1).filter fun v => form a b 1 v % 1 = 0) = {0} := by
    ext v
    simp [Nat.mod_one]
  rw [h, card_singleton]

lemma roots_prime_le_two {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hp : p.Prime) :
    roots a b p ≤ 2 := by
  have hr := roots_eq ha hb hab hp
  split_ifs at hr with hpb
  · exact_mod_cast (show (roots a b p : ℤ) ≤ 2 by omega)
  · rcases quadChar_values a b p with h | h | h <;> exact_mod_cast (show (roots a b p : ℤ) ≤ 2 by omega)

lemma roots_two_le_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    roots a b 2 ≤ 1 := by
  have hr := roots_eq ha hb hab Nat.prime_two
  have hq0 : quadChar a b 2 = 0 := quadChar_eq_zero_of_not_coprime (fun hc => by
    have h24 : 2 ∣ 4 * a * b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) a) b
    have := Nat.dvd_gcd (dvd_refl 2) h24
    rw [hc] at this
    omega)
  split_ifs at hr <;> exact_mod_cast (show (roots a b 2 : ℤ) ≤ 1 by omega)

theorem roots_mul {a b d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hc : d₁.Coprime d₂) :
    roots a b (d₁ * d₂) = roots a b d₁ * roots a b d₂ := by
  unfold roots
  rw [← card_product]
  have hmod (d v : ℕ) : form a b 1 (v % d) % d = form a b 1 v % d := by
    have hv : Nat.ModEq d (v % d) v := Nat.mod_mod v d
    exact (((Nat.ModEq.refl 1).pow 2).mul_left a).add ((hv.pow 2).mul_left b)
  refine card_bij (fun v _ => (v % d₁, v % d₂)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨_, hm⟩ := mem_filter.mp hv
    have hm' : Nat.ModEq (d₁ * d₂) (form a b 1 v) 0 := hm
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc] at hm'
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd₁), ?_⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd₂), ?_⟩⟩
    · rw [hmod]; exact hm'.1
    · rw [hmod]; exact hm'.2
  · intro v hv w hw he
    simp only [Prod.mk.injEq] at he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he.1, he.2⟩).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hv).1) (mem_range.mp (mem_filter.mp hw).1)
  · rintro ⟨u, w⟩ huw
    obtain ⟨hu, hw⟩ := mem_product.mp huw
    obtain ⟨hu_lt, hu_m⟩ := mem_filter.mp hu
    obtain ⟨hw_lt, hw_m⟩ := mem_filter.mp hw
    rw [mem_range] at hu_lt hw_lt
    let x := Nat.chineseRemainder hc u w
    have hx1 : x.val % d₁ = u := Eq.trans x.property.1 (Nat.mod_eq_of_lt hu_lt)
    have hx2 : x.val % d₂ = w := Eq.trans x.property.2 (Nat.mod_eq_of_lt hw_lt)
    refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc _ _ hd₁.ne' hd₂.ne'), ?_⟩,
      Prod.ext hx1 hx2⟩
    have hm1 : Nat.ModEq d₁ (form a b 1 x.val) 0 := by
      change form a b 1 x.val % d₁ = 0 % d₁
      rw [← hmod, hx1, hu_m, Nat.zero_mod]
    have hm2 : Nat.ModEq d₂ (form a b 1 x.val) 0 := by
      change form a b 1 x.val % d₂ = 0 % d₂
      rw [← hmod, hx2, hw_m, Nat.zero_mod]
    have hboth : Nat.ModEq (d₁ * d₂) (form a b 1 x.val) 0 :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (And.intro hm1 hm2)
    simpa [Nat.ModEq, Nat.zero_mod] using hboth

theorem roots_le_tau_of_squarefree {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hn : Squarefree n) : (roots a b n : ℝ) ≤ tau n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn.ne_zero rfl).elim
  | one =>
    rw [roots_one]
    exact one_le_tau one_pos
  | prime_pow p j hp hj =>
    have hj' := (hn.eq_zero_or_one_of_pow_of_not_isUnit hp.not_isUnit).resolve_left hj.ne'
    subst j
    rw [pow_one]
    unfold tau
    have hcard : p.divisors.card = 2 := by
      rw [hp.divisors, card_pair hp.ne_one.symm]
    rw [hcard]
    exact_mod_cast roots_prime_le_two ha hb hab hp
  | coprime m k hm hk hmk im ik =>
    rw [roots_mul hm.le hk.le hmk, Nat.cast_mul]
    have htau : tau (m * k) = tau m * tau k := by
      unfold tau
      rw [hmk.card_divisors_mul, Nat.cast_mul]
    rw [htau]
    exact mul_le_mul (im (hn.squarefree_of_dvd (dvd_mul_right _ _)))
      (ik (hn.squarefree_of_dvd (dvd_mul_left _ _))) (by positivity) (by unfold tau; positivity)

def rootMu (a b q n : ℕ) : ℝ := if n.Coprime q then (moebius n : ℝ) * roots a b n else 0

lemma rootMu_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (q n : ℕ) :
    |rootMu a b q n| ≤ tau n := by
  unfold rootMu
  split
  · by_cases hs : Squarefree n
    · rw [abs_mul, Nat.abs_cast]
      have hμ : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
      exact (mul_le_of_le_one_left (by positivity) hμ).trans (roots_le_tau_of_squarefree ha hb hab hs)
    · simp [moebius_eq_zero_of_not_squarefree hs]
      unfold tau; positivity
  · simp; unfold tau; positivity

/-! ### Analytic cancellation for twisted Möbius sums via OAI.LargePrimeGaps -/

private def invRiesz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ((if χ = 1 then s - 1 else 1) / poleRemovedL χ s) / (s * (s + 1))

private def invRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℝ) (t : ℝ) : ℂ :=
  invRiesz χ ((σ : ℂ) + 2 * Real.pi * t * I)

private def muCharCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (moebius n : ℂ) * χ (n : ZMod q)

private lemma muCharCoeff_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖muCharCoeff χ n‖ ≤ 1 := by
  unfold muCharCoeff
  rw [norm_mul, Complex.norm_intCast]
  have h1 : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := n)
  exact (mul_le_mul h1 (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma muCharCoeff_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (muCharCoeff χ) s := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) :=
    Real.summable_one_div_nat_rpow.mpr hs
  refine h1.of_norm_bounded fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [LSeries.term, Real.zero_rpow (by linarith : s.re ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn]
    exact div_le_div_of_nonneg_right (muCharCoeff_norm_le χ n) (by positivity)

private lemma invRiesz_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (muCharCoeff χ) s / (s * (s + 1)) = invRiesz χ s := by
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at hs; simp at hs
  have hL : LSeries (muCharCoeff χ) s = (DirichletCharacter.LFunction χ s)⁻¹ := by
    have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    have heq : LSeries (fun n => χ n) s = DirichletCharacter.LFunction χ s :=
      (DirichletCharacter.LFunction_eq_LSeries χ hs).symm
    have hterm : LSeries (muCharCoeff χ) s =
        LSeries (fun n => χ n * (moebius n : ℂ)) s := by
      congr 1; ext n; simp [muCharCoeff, mul_comm]
    rw [hterm]
    apply eq_inv_of_mul_eq_one_right
    rw [← heq]
    simpa [Pi.mul_def] using hmul
  rw [hL, invRiesz, poleRemovedL]
  split_ifs with hχ
  · subst hχ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
  · simp [one_div]

private lemma invRiesz_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 ≤ z.re) : AnalyticAt ℂ (invRiesz χ) z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; norm_num at hz
  have hz1 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hnum : AnalyticAt ℂ (fun s : ℂ => if χ = 1 then s - 1 else 1) z := by
    split_ifs
    · exact analyticAt_id.sub analyticAt_const
    · exact analyticAt_const
  exact (hnum.div ((poleRemovedL_differentiable χ).analyticAt z) (poleRemovedL_ne_zero χ hz)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hz0 hz1)

private lemma invRiesz_local {num f : ℂ → ℂ} {z : ℂ} {r m M N : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hm : 0 < m) (hM : 0 ≤ M) (hN : 0 ≤ N) (hz : 1 ≤ z.re)
    (hnum : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ num w)
    (hnb : ∀ w ∈ Metric.closedBall z r, ‖num w‖ ≤ N)
    (hf : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ f w)
    (hb : ∀ w ∈ Metric.closedBall z r, ‖deriv f w‖ ≤ M)
    (hl : m ≤ ‖f z‖) (hMr : M * r ≤ m / 2) :
    DiffContOnCl ℂ (fun s => (num s / f s) / (s * (s + 1))) (Metric.ball z r) ∧
      ∀ w ∈ Metric.closedBall z r, ‖(num w / f w) / (w * (w + 1))‖ ≤ (32 * N / m) / (|z.im| + 2) ^ 2 := by
  have hmem : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w ∈ Metric.closedBall z r) : m / 2 ≤ ‖f w‖ := by
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z - w‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (f z - f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w ∈ Metric.closedBall z r) : f w ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < m / 2).trans_le (hlo w hw))
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0, hw1, _⟩ := near_line_denominator hz hr1 hw
    exact (((hnum w hw).div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0, hw1, hden⟩ := near_line_denominator hz hr1 hw
    have hnorm : 0 < ‖w‖ * ‖w + 1‖ := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖num w‖ / ‖f w‖ ≤ 2 * N / m := by
      apply (div_le_div₀ hN (hnb w hw) (by positivity : 0 < m / 2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1 / (‖w‖ * ‖w + 1‖) ≤ 16 / (|z.im| + 2) ^ 2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [norm_div, norm_mul]
    calc
      _ = (‖num w‖ / ‖f w‖) * (1 / (‖w‖ * ‖w + 1‖)) := by ring
      _ ≤ (2 * N / m) * (16 / (|z.im| + 2) ^ 2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring

private lemma invRiesz_power_bound {num f : ℂ → ℂ} {z : ℂ} {P W c K d C : ℝ} (n : ℕ)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d) (hC : 0 < C)
    (hd1 : d ≤ 1 / 4) (hKd : K * d ≤ c / 2) (hz : 1 ≤ z.re)
    (hnum : ∀ w ∈ Metric.closedBall z (d / P ^ 2), AnalyticAt ℂ num w)
    (hnb : ∀ w ∈ Metric.closedBall z (d / P ^ 2), ‖num w‖ ≤ C * W)
    (hf : ∀ w ∈ Metric.closedBall z (d / P ^ 2), AnalyticAt ℂ f w)
    (hb : ∀ w ∈ Metric.closedBall z (d / P ^ 2), ‖deriv f w‖ ≤ K * W * P)
    (hl : c * W / P ≤ ‖f z‖) :
    ‖iteratedDeriv n (fun s => (num s / f s) / (s * (s + 1))) z‖ ≤
      ((n.factorial : ℝ) * (32 * C / c) / d ^ n) * P ^ (2 * n + 2) / (|z.im| + 2) ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hr1 : d / P ^ 2 ≤ 1 / 4 := (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K * W * P) * (d / P ^ 2) ≤ (c * W / P) / 2 := by
    calc
      _ = (K * d) * W / P := by field_simp
      _ ≤ (c / 2) * W / P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
      _ = _ := by ring
  have hloc := invRiesz_local (by positivity : 0 < d / P ^ 2) hr1
    (by positivity : 0 < c * W / P) (by positivity : 0 ≤ K * W * P) (by positivity : 0 ≤ C * W)
    hz hnum hnb hf hb hl hMr
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity : 0 < d / P ^ 2) hloc.1 (fun w hw => hloc.2 w (Metric.sphere_subset_closedBall hw))
  have hP_le : P ^ (2 * n + 1) ≤ P ^ (2 * n + 2) :=
    pow_le_pow_right₀ hP (by omega)
  refine hh.trans ?_
  have heq : (n.factorial : ℝ) * ((32 * (C * W) / (c * W / P)) / (|z.im| + 2) ^ 2) / (d / P ^ 2) ^ n =
      ((n.factorial : ℝ) * (32 * C / c) / d ^ n) * P ^ (2 * n + 1) / (|z.im| + 2) ^ 2 := by
    rw [div_pow, pow_add, pow_mul, pow_one]
    field_simp
  rw [heq]
  gcongr

private lemma nonprincipal_invRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (invRiesz χ) (σ + I * t)‖ ≤
          D * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * (n + 1 : ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4 * ((n + 1 : ℕ) : ℝ))).mpr
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c, hc, hl⟩ := nonprincipal_strip_lower hε hε1
  obtain ⟨K₀, hK₀, hb⟩ := LFunction_deriv_norm_small_power (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ 1 / 2)
  let K := K₀ * 3 ^ ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1 / 4) (ε / 4)) (c / (2 * K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K * d ≤ c / 2 := by
    have h := min_le_right (min (1 / 4) (ε / 4)) (c / (2 * K))
    change d ≤ c / (2 * K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K * (c / (2 * K)) = c / 2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial : ℝ) * (32 * 1 / c) / d ^ n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ := ((q : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [Nat.cast_nonneg (α := ℝ) q, abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c * 1 / P ≤ ‖χ.LFunction (σ + I * t)‖ := by
    have h := hl q χ hχp hχ σ t hσ hσ2
    change c * X ^ (-ε) ≤ _ at h
    simpa only [mul_one, Real.rpow_neg hX0.le, div_eq_mul_inv] using h
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (d / P ^ 2), ‖deriv χ.LFunction w‖ ≤ K * 1 * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2 * (ε / 2) = ε by ring] at h
    have hn : ((q : ℝ) + 2) * (‖w‖ + 2) ≤ 3 * X := by
      dsimp [X]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ q + 2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _ ≤ K₀ * ((q + 2) * (‖w‖ + 2)) ^ ε := h
      _ ≤ K₀ * (3 * X) ^ ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K * 1 * P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K, P]; ring
  have hfn : invRiesz χ = fun s => ((1 : ℂ) / χ.LFunction s) / (s * (s + 1)) := by
    ext s; simp [invRiesz, poleRemovedL, hχ]
  rw [hfn]
  have hh := invRiesz_power_bound (num := fun _ => (1 : ℂ)) (f := χ.LFunction) n
    hP zero_lt_one hc hK hd zero_lt_one hd1 hKd (by simpa using hσ)
    (fun _ _ => analyticAt_const) (fun _ _ => by simp)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε * (2 * n + 2 : ℕ) = 1 / 2 := by
    dsimp [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le, he]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (fun s => (1 / χ.LFunction s) / (s * (s + 1))) (σ + I * t)‖ ≤
    D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
  field_simp
  rw [← ht]

private lemma principal_invRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      ‖iteratedDeriv n (invRiesz (1 : DirichletCharacter ℂ 1)) (σ + I * t)‖ ≤
        D * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * (n + 1 : ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4 * ((n + 1 : ℕ) : ℝ))).mpr
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c, hc, hl⟩ := principal_strip_lower hε hε1
  obtain ⟨K₀, hK₀, hb⟩ := principal_deriv_growth hε hε1
  let K := 3 * K₀ * 3 ^ ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d := min (min (1 / 4) (ε / 4)) (c / (2 * K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hKd : K * d ≤ c / 2 := by
    have h := min_le_right (min (1 / 4) (ε / 4)) (c / (2 * K))
    change d ≤ c / (2 * K) at h
    have hh := mul_le_mul_of_nonneg_left h hK.le
    have he : K * (c / (2 * K)) = c / 2 := by field_simp
    rwa [he] at hh
  let D := (n.factorial : ℝ) * (32 * 3 / c) / d ^ n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro σ t hσ hσ2
  let X : ℝ := |t| + 2
  let P : ℝ := X ^ ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hX hε.le
  have hlow : c * (|t| + 2) / P ≤ ‖poleRemovedL (1 : DirichletCharacter ℂ 1) (σ + I * t)‖ :=
    hl σ t hσ hσ2
  have hbound : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (d / P ^ 2),
      ‖deriv (poleRemovedL (1 : DirichletCharacter ℂ 1)) w‖ ≤ K * (|t| + 2) * P := by
    intro w hw
    obtain ⟨hre, hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb w hre
    calc
      _ ≤ K₀ * (‖w‖ + 2) * (‖w‖ + 2) ^ ε := h
      _ ≤ K₀ * (3 * X) * (3 * X) ^ ε := by gcongr
      _ = K * (|t| + 2) * P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K, P, X]; ring
  have hnb : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) (d / P ^ 2), ‖w - 1‖ ≤ 3 * (|t| + 2) := by
    intro w hw
    obtain ⟨_, hnorm⟩ := near_strip_geometry hσ hσ2 hP hd.le hd1 hdε hw
    have : ‖w - 1‖ ≤ ‖w‖ + 1 := by simpa using norm_sub_le w 1
    linarith
  have hfn : invRiesz (1 : DirichletCharacter ℂ 1) =
      fun s => ((s - 1) / poleRemovedL (1 : DirichletCharacter ℂ 1) s) / (s * (s + 1)) := by
    ext s; simp [invRiesz]
  rw [hfn]
  have hh := invRiesz_power_bound (num := fun s : ℂ => s - 1)
    (f := poleRemovedL (1 : DirichletCharacter ℂ 1)) n
    hP (by positivity : 0 < |t| + 2) hc hK hd (by norm_num : (0 : ℝ) < 3) hd1 hKd (by simpa using hσ)
    (fun _ _ => analyticAt_id.sub analyticAt_const) hnb
    (fun w _ => (poleRemovedL_differentiable (1 : DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε * (2 * n + 2 : ℕ) = 1 / 2 := by
    dsimp [ε]; push_cast; field_simp; ring
  have hpow : P ^ (2 * n + 2) = X ^ (1 / 2 : ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le, he]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at hh
  change ‖iteratedDeriv n (fun s => ((s - 1) / poleRemovedL (1 : DirichletCharacter ℂ 1) s) / (s * (s + 1)))
    (σ + I * t)‖ ≤ D * P ^ (2 * n + 2) / (|t| + 2) ^ 2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t| + 2)]
  have ht : (|t| + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (3 / 2 : ℝ) = (|t| + 2) ^ 2 := by
    rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num]; norm_num
  field_simp
  rw [← ht]

private lemma primitive_invRiesz_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (invRiesz χ) (σ + I * t)‖ ≤
          D * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨D₁, hD₁, hb₁⟩ := nonprincipal_invRiesz_bound n
  obtain ⟨D₀, hD₀, hb₀⟩ := principal_invRiesz_bound n
  refine ⟨max D₁ D₀, lt_of_lt_of_le hD₁ (le_max_left _ _), ?_⟩
  intro q _ χ hp σ t hσ hσ2
  by_cases hχ : χ = 1
  · have hq : q = 1 := by
      have hc : χ.conductor = q := hp
      rw [hχ, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst hq
    subst hχ
    have hq1 : (1 : ℝ) ≤ ((1 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    calc
      ‖iteratedDeriv n (invRiesz (1 : DirichletCharacter ℂ 1)) (σ + I * t)‖
        ≤ D₀ * (|t| + 2) ^ (-(3 / 2 : ℝ)) := hb₀ σ t hσ hσ2
      _ ≤ max D₁ D₀ * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by gcongr; exact le_max_right _ _
      _ ≤ max D₁ D₀ * (((1 : ℕ) : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (le_trans hD₁.le (le_max_left _ _))
          exact le_mul_of_one_le_left (by positivity) hq1
  · exact (hb₁ q χ hp hχ σ t hσ hσ2).trans (by gcongr; exact le_max_left _ _)

private lemma invRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 ≤ σ) : ContDiff ℝ ⊤ (invRieszVertical χ σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (invRiesz χ) ((σ : ℂ) + ((2 : ℂ) * Real.pi * I) * (t : ℂ)) := by
    intro t
    exact invRiesz_analyticAt χ (by simpa using hσ)
  convert vertical_contDiff h using 1
  ext t
  dsimp [invRieszVertical]
  congr 1
  ring

private lemma invRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (invRieszVertical χ σ) t =
      (((2 : ℂ) * Real.pi * I) ^ n) * iteratedDeriv n (invRiesz χ) ((σ : ℂ) + I * (2 * Real.pi * t : ℝ)) := by
  have h : ∀ u : ℝ, AnalyticAt ℂ (invRiesz χ) ((σ : ℂ) + ((2 : ℂ) * Real.pi * I) * (u : ℂ)) := by
    intro u
    exact invRiesz_analyticAt χ (by simpa using hσ)
  have he : invRieszVertical χ σ = fun u : ℝ => invRiesz χ ((σ : ℂ) + ((2 : ℂ) * Real.pi * I) * (u : ℂ)) := by
    ext u
    dsimp [invRieszVertical]
    congr 1
    ring
  have harg : (σ : ℂ) + ((2 : ℂ) * Real.pi * I) * (t : ℂ) = (σ : ℂ) + I * (2 * Real.pi * t : ℝ) := by
    push_cast; ring
  rw [he, vertical_iteratedDeriv h]
  dsimp only
  rw [harg]

private lemma invRieszVertical_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ t : ℝ,
        ‖iteratedDeriv n (invRieszVertical χ σ) t‖ ≤
          D * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * decayMajorant t := by
  obtain ⟨D₀, hD₀, hb⟩ := primitive_invRiesz_bound n
  refine ⟨(2 * Real.pi) ^ n * D₀, by positivity, ?_⟩
  intro q _ χ hp σ hσ hσ2 t
  rw [invRieszVertical_iteratedDeriv χ hσ n t, norm_mul, norm_pow, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one]
  have h := hb q χ hp σ (2 * Real.pi * t) hσ hσ2
  have h1 : 1 + |t| ≤ |2 * Real.pi * t| + 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [abs_nonneg t]
  have hd : (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ decayMajorant t := by
    unfold decayMajorant
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
  calc
    (2 * Real.pi) ^ n * ‖iteratedDeriv n (invRiesz χ) (↑σ + I * ↑(2 * Real.pi * t))‖
      ≤ (2 * Real.pi) ^ n * (D₀ * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|2 * Real.pi * t| + 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (2 * Real.pi) ^ n * (D₀ * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * decayMajorant t) := by gcongr
    _ = _ := by ring

private lemma invRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ σ x : ℝ, 1 ≤ σ → σ ≤ 2 → 1 < x →
        ‖mellinInv σ (invRiesz χ) (1 / x)‖ ≤
          D * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by
  obtain ⟨D, hD, hb⟩ := invRieszVertical_bound n
  let J : ℝ := ∫ t, decayMajorant t
  refine ⟨D * (|J| + 1), by dsimp [J]; positivity, ?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hi (k : ℕ) : MeasureTheory.Integrable (iteratedDeriv k (invRieszVertical χ σ)) := by
    obtain ⟨Dk, _, hbk⟩ := invRieszVertical_bound k
    exact integrable_of_decay_bound ((invRieszVertical_contDiff χ hσ).continuous_iteratedDeriv k (by simp))
      (fun t => hbk q χ hp σ hσ hσ2 t)
  have hg := invRieszVertical_contDiff χ hσ
  have hb' : (∫ t, ‖iteratedDeriv n (invRieszVertical χ σ) t‖) ≤ D * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * J :=
    integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ hσ hσ2)
  have hf := fourierInv_decay hg hi n hb' (u := Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1 / x)) = Real.log x := by simp
  rw [he]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ (invRieszVertical χ σ) (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith [le_abs_self J]
  calc
    _ ≤ x ^ σ * (D * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * J / |Real.log x| ^ n) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (D * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|J| + 1) / (Real.log x) ^ n) := by
      rw [abs_of_pos hlog]; gcongr
    _ = _ := by ring

set_option maxHeartbeats 600000 in
private lemma moebius_weightedPrefix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 1 < x → 1 ≤ Real.log x →
      ‖weightedPrefix (muCharCoeff χ) x‖ ≤ D * x ^ 2 / (Real.log x) ^ n := by
  obtain ⟨D₀, hD₀, hb⟩ := invRiesz_mellinInv_bound n
  refine ⟨D₀ * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * Real.exp 1, by positivity, ?_⟩
  intro x hx hlog1
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := by linarith
  let σ : ℝ := 1 + 1 / Real.log x
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [one_div_pos.mpr hlog]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log x ≤ 1 := (div_le_one hlog).mpr hlog1
    linarith
  have hriesz : rieszSum (muCharCoeff χ) x = mellinInv σ (invRiesz χ) (1 / x) := by
    have hint : ∀ t : ℝ,
        LSeries (muCharCoeff χ) ((σ : ℂ) + (t : ℂ) * I) /
          (((σ : ℂ) + (t : ℂ) * I) * (((σ : ℂ) + (t : ℂ) * I) + 1)) =
        invRiesz χ ((σ : ℂ) + (t : ℂ) * I) := fun t =>
      invRiesz_eq_LSeries χ (by simpa using hσ1)
    rw [← rieszSum_mellinInv hσ1.le hx0 (muCharCoeff χ) (muCharCoeff_summable χ (by simpa using hσ1))]
    simp_rw [mellinInv, hint]
  rw [weightedPrefix_eq_mul_rieszSum (muCharCoeff χ) hx0, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx0, hriesz]
  have hbd := hb q χ hp σ x hσ1.le hσ2 hx
  have hpow : x ^ σ = Real.exp 1 * x := rpow_one_add_inv_log hx
  rw [hpow] at hbd
  calc
    x * ‖mellinInv σ (invRiesz χ) (1 / x)‖
      ≤ x * (D₀ * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (Real.exp 1 * x) / (Real.log x) ^ n) :=
        mul_le_mul_of_nonneg_left hbd hx0.le
    _ = _ := by ring

private lemma moebius_char_saving {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Ioc 0 ⌊x⌋₊, muCharCoeff χ n‖ ≤ C * x / (Real.log x) ^ J := by
  obtain ⟨D, hD, hb⟩ := moebius_weightedPrefix_bound χ hp (2 * J)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x0 : ℝ := max (Real.exp 1) (2 * (Real.log 2)⁻¹ + 2)
  have hev : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ J ≤ x :=
    by
      filter_upwards [eventually_log_rpow_le_rpow (J : ℝ) zero_lt_one, eventually_gt_atTop (1 : ℝ)]
        with x hx hx1
      simpa [Real.rpow_natCast, Real.rpow_one] using hx
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp hev
  let B : ℝ := max (max X1 (Real.exp 1)) 2
  have hB2 : 2 ≤ B := le_max_right _ _
  have hBlog : 0 < Real.log B := Real.log_pos (by linarith)
  let C1 : ℝ := (Real.log B) ^ J
  let C2 : ℝ := 5 * D + 2
  refine ⟨max C1 C2, lt_of_lt_of_le (by dsimp [C2]; positivity) (le_max_right _ _), ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  by_cases hsmall : x ≤ B
  · have htriv : ‖∑ n ∈ Ioc 0 ⌊x⌋₊, muCharCoeff χ n‖ ≤ x := by
      calc
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, muCharCoeff χ n‖
          ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, ‖muCharCoeff χ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Ioc 0 ⌊x⌋₊, (1 : ℝ) := sum_le_sum fun n _ => muCharCoeff_norm_le χ n
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le hx0.le
    have hlogle : (Real.log x) ^ J ≤ C1 :=
      pow_le_pow_left₀ hlog.le (Real.log_le_log hx0 hsmall) J
    calc
      ‖∑ n ∈ Ioc 0 ⌊x⌋₊, muCharCoeff χ n‖ ≤ x := htriv
      _ = x * (Real.log x) ^ J / (Real.log x) ^ J := by field_simp
      _ ≤ x * C1 / (Real.log x) ^ J := by gcongr
      _ ≤ max C1 C2 * x / (Real.log x) ^ J := by
          rw [mul_comm x C1]; gcongr; exact le_max_left _ _
  · push Not at hsmall
    have hgeX1 : X1 ≤ x := ((le_max_left X1 (Real.exp 1)).trans (le_max_left _ _)).trans hsmall.le
    have hgeE : Real.exp 1 ≤ x := ((le_max_right X1 (Real.exp 1)).trans (le_max_left _ _)).trans hsmall.le
    have hlog1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hgeE
    have hlogJ_le : (Real.log x) ^ J ≤ x := hX1 x hgeX1
    let h : ℝ := x / (Real.log x) ^ J
    have hh_pos : 0 < h := by dsimp [h]; positivity
    have hh1 : 1 ≤ h := by dsimp [h]; exact (one_le_div (by positivity)).mpr hlogJ_le
    have hh_le_x : h ≤ x := by
      dsimp [h]
      exact div_le_self hx0.le (one_le_pow₀ hlog1)
    have huns := prefix_unsmoothing hx0.le hh_pos zero_le_one (muCharCoeff χ) 0
      (fun n _ => muCharCoeff_norm_le χ n)
    simp only [zero_mul, sub_zero, norm_zero, zero_div, add_zero] at huns
    have hx_h_log : 1 ≤ Real.log (x + h) := hlog1.trans (Real.log_le_log hx0 (by linarith))
    have hbx := hb x hx1 hlog1
    have hbxh := hb (x + h) (by linarith) hx_h_log
    have hlog_mono : (Real.log x) ^ (2 * J) ≤ (Real.log (x + h)) ^ (2 * J) :=
      pow_le_pow_left₀ hlog.le (Real.log_le_log hx0 (by linarith)) (2 * J)
    have hbxh' : ‖weightedPrefix (muCharCoeff χ) (x + h)‖ ≤ 4 * D * x ^ 2 / (Real.log x) ^ (2 * J) := by
      refine hbxh.trans ?_
      have hsq : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      calc
        D * (x + h) ^ 2 / (Real.log (x + h)) ^ (2 * J)
          ≤ D * (4 * x ^ 2) / (Real.log x) ^ (2 * J) := by
            exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_mono
        _ = 4 * D * x ^ 2 / (Real.log x) ^ (2 * J) := by ring
    refine huns.trans ?_
    have hmain : (‖weightedPrefix (muCharCoeff χ) (x + h)‖ + ‖weightedPrefix (muCharCoeff χ) x‖) / h ≤
        5 * D * x / (Real.log x) ^ J := by
      calc
        (‖weightedPrefix (muCharCoeff χ) (x + h)‖ + ‖weightedPrefix (muCharCoeff χ) x‖) / h
          ≤ (4 * D * x ^ 2 / (Real.log x) ^ (2 * J) + D * x ^ 2 / (Real.log x) ^ (2 * J)) / h := by gcongr
        _ = 5 * D * x / (Real.log x) ^ J := by
            dsimp [h]; rw [two_mul, pow_add]; field_simp; ring
    have htail : (h + 1) * 1 ≤ 2 * x / (Real.log x) ^ J := by
      have h1 : (h + 1) * 1 ≤ 2 * h := by linarith
      exact h1.trans_eq (by dsimp [h]; ring)
    calc
      (‖weightedPrefix (muCharCoeff χ) (x + h)‖ + ‖weightedPrefix (muCharCoeff χ) x‖) / h + (h + 1) * 1
        ≤ 5 * D * x / (Real.log x) ^ J + 2 * x / (Real.log x) ^ J := add_le_add hmain htail
      _ = C2 * x / (Real.log x) ^ J := by dsimp [C2]; ring
      _ ≤ max C1 C2 * x / (Real.log x) ^ J := by gcongr; exact le_max_right _ _

/-! ### Lifting `quadChar a b` to a nonprincipal `DirichletCharacter` -/

private def quadDirChar (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : DirichletCharacter ℂ (4 * a * b) where
  toFun x := (quadChar a b x.val : ℂ)
  map_one' := by
    have hM : 1 < 4 * a * b := by nlinarith
    have h1 : (1 : ZMod (4 * a * b)).val = 1 := ZMod.val_one'' (by omega)
    rw [h1, quadChar, ite_eq_left (Nat.coprime_one_left _)]
    simp [jacobiSym.one_right]
  map_mul' x y := by
    have hM : 0 < 4 * a * b := by positivity
    have : NeZero (4 * a * b) := ⟨hM.ne'⟩
    have hmod : (x * y).val % (4 * a * b) = (x.val * y.val) % (4 * a * b) := by
      rw [ZMod.val_mul, Nat.mod_mod]
    rw [quadChar_periodic ha hb hmod, quadChar_mul, Int.cast_mul]
  map_nonunit' x hx := by
    have hM : 0 < 4 * a * b := by positivity
    have : NeZero (4 * a * b) := ⟨hM.ne'⟩
    have hnc : ¬ x.val.Coprime (4 * a * b) := by
      intro hc
      have hu : IsUnit (x.val : ZMod (4 * a * b)) := (ZMod.isUnit_iff_coprime x.val (4 * a * b)).mpr hc
      rw [ZMod.natCast_zmod_val] at hu
      exact hx hu
    simp [quadChar_eq_zero_of_not_coprime hnc]

private lemma quadDirChar_apply_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    quadDirChar a b ha hb (n : ZMod (4 * a * b)) = (quadChar a b n : ℂ) := by
  have hM : 0 < 4 * a * b := by positivity
  have : NeZero (4 * a * b) := ⟨hM.ne'⟩
  change (quadChar a b (n : ZMod (4 * a * b)).val : ℂ) = (quadChar a b n : ℂ)
  rw [ZMod.val_natCast, quadChar_periodic ha hb (Nat.mod_mod n (4 * a * b))]

private lemma quadDirChar_ne_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    quadDirChar a b ha hb ≠ 1 := by
  intro heq
  have hM : 0 < 4 * a * b := by positivity
  have : NeZero (4 * a * b) := ⟨hM.ne'⟩
  have hsum := quadChar_sum_eq_zero ha hb
  have h1 : ∀ r ∈ (range (4 * a * b)).filter (fun r => r.Coprime (4 * a * b)),
      (quadChar a b r : ℝ) = 1 := by
    intro r hr
    have hc : r.Coprime (4 * a * b) := (mem_filter.mp hr).2
    have hu : IsUnit (r : ZMod (4 * a * b)) := (ZMod.isUnit_iff_coprime r (4 * a * b)).mpr hc
    have hval := congrArg (fun χ : DirichletCharacter ℂ (4 * a * b) => χ (r : ZMod (4 * a * b))) heq
    rw [quadDirChar_apply_nat ha hb r, MulChar.one_apply hu] at hval
    have : (quadChar a b r : ℤ) = 1 := by exact_mod_cast hval
    exact_mod_cast this
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one] at hsum
  have hpos : 0 < ((range (4 * a * b)).filter (fun r => r.Coprime (4 * a * b))).card :=
    card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_range.mpr (by nlinarith), Nat.coprime_one_left _⟩⟩
  have : (0 : ℝ) < (((range (4 * a * b)).filter (fun r => r.Coprime (4 * a * b))).card : ℝ) :=
    Nat.cast_pos.mpr hpos
  linarith

/-! ### Dirichlet convolution decomposition and summability of the correction factor -/

private lemma tau_rpow_summable {s : ℝ} (hs : 1 < s) (k : ℕ) :
    Summable (fun n : ℕ => tau n ^ k / (n : ℝ) ^ s) := by
  induction k with
  | zero =>
    simpa [pow_zero, one_div] using Real.summable_one_div_nat_rpow.mpr hs
  | succ k ih =>
    let f := fun n : ℕ => tau n ^ k / (n : ℝ) ^ s
    have hnn (n : ℕ) : 0 ≤ f n := by unfold f tau; positivity
    have hsub (m n : ℕ) : f (m * n) ≤ f m * f n := by
      dsimp only [f]
      rw [div_mul_div_comm, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity) (tau_submul m n) k)
        (by positivity)
    apply summable_of_sum_range_le (c := (∑' n, f n) * (∑' n, f n))
      (fun _ => by unfold tau; positivity)
    intro N
    cases N with
    | zero => simp [mul_self_nonneg]
    | succ N =>
      have h0 : tau 0 ^ (k + 1) / (0 : ℝ) ^ s = 0 := by simp [tau]
      have hrange : ∀ M : ℕ, ∑ n ∈ range (M + 1), tau n ^ (k + 1) / (n : ℝ) ^ s =
          ∑ n ∈ Icc 1 M, tau n ^ (k + 1) / (n : ℝ) ^ s := by
        intro M
        induction M with
        | zero => simp [h0]
        | succ m ihm => rw [sum_range_succ, ihm, sum_Icc_succ_top (by omega)]
      rw [hrange N]
      let S := Icc 1 N
      have hcard (n : ℕ) (hn : n ∈ S) : tau n ^ (k + 1) / (n : ℝ) ^ s ≤
          ∑ p ∈ S ×ˢ S with p.1 * p.2 = n, f n := by
        have hmem {d : ℕ} (hd : d ∈ n.divisors) : d ∈ S := mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (mem_Icc.mp hn).1
            (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2⟩
        have hc : n.divisors.card ≤ ((S ×ˢ S).filter fun p => p.1 * p.2 = n).card := by
          refine card_le_card_of_injOn (fun d => (d, n / d)) (fun d hd => ?_)
            (fun _ _ _ _ he => congrArg Prod.fst he)
          have hd' := Nat.dvd_of_mem_divisors hd
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hmem hd, hmem (Nat.mem_divisors.mpr
            ⟨Nat.div_dvd_of_dvd hd', (Nat.mem_divisors.mp hd).2⟩)⟩, Nat.mul_div_cancel' hd'⟩
        rw [sum_const, nsmul_eq_mul, pow_succ', mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hnn n)
      calc
        ∑ n ∈ S, tau n ^ (k + 1) / (n : ℝ) ^ s
          ≤ ∑ n ∈ S, ∑ p ∈ S ×ˢ S with p.1 * p.2 = n, f n := sum_le_sum hcard
        _ = ∑ p ∈ S ×ˢ S with p.1 * p.2 ∈ S, f (p.1 * p.2) :=
            sum_fiberwise_eq_sum_filter' (S ×ˢ S) S (fun p => p.1 * p.2) f
        _ ≤ ∑ p ∈ S ×ˢ S, f p.1 * f p.2 := by
            refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hnn _)).trans ?_
            exact sum_le_sum fun p _ => hsub p.1 p.2
        _ = (∑ n ∈ S, f n) * (∑ n ∈ S, f n) := by rw [sum_product, sum_mul_sum]
        _ ≤ (∑' n, f n) * (∑' n, f n) := by
            have hle := ih.sum_le_tsum S (fun n _ => hnn n)
            exact mul_le_mul hle hle (sum_nonneg fun n _ => hnn n) (tsum_nonneg hnn)

private lemma smooth_tau_rpow_summable (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Summable (fun n : ℕ => if 0 < n ∧ n.primeFactors ⊆ P then tau n / (n : ℝ) ^ (3 / 4 : ℝ) else 0) := by
  induction P using Finset.induction_on with
  | empty =>
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    have hn1 : n ≠ 1 := by simpa using hn
    split_ifs with h
    · exfalso
      have hpf : n.primeFactors = ∅ := subset_empty.mp h.2
      exact hn1 ((Nat.primeFactors_eq_empty.mp hpf).resolve_left h.1.ne')
    · rfl
  | insert p s hps ih =>
    have hp : p.Prime := hP p (mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hP r (mem_insert_of_mem hr)
    have ihs := ih hs
    let F : ℕ → ℝ := fun n => if 0 < n ∧ n.primeFactors ⊆ s then tau n / (n : ℝ) ^ (3 / 4 : ℝ) else 0
    have hFnn (n : ℕ) : 0 ≤ F n := by unfold F tau; split_ifs <;> positivity
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    let r : ℝ := 1 / (p : ℝ) ^ (3 / 4 : ℝ)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := by
      dsimp [r]
      rw [div_lt_one (by positivity)]
      exact Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) (by norm_num)
    have hgeom : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
      have h1 : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
        simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
          (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
      have h2 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
      simpa [add_mul] using h1.add h2
    have hgnn (k : ℕ) : 0 ≤ ((k + 1 : ℕ) : ℝ) * r ^ k := by positivity
    apply summable_of_sum_range_le (c := (∑' k, ((k + 1 : ℕ) : ℝ) * r ^ k) * (∑' m, F m))
      (fun _ => by unfold tau; split_ifs <;> positivity)
    intro N
    let A := (range N).filter fun n => 0 < n ∧ n.primeFactors ⊆ insert p s
    have hsumA : ∑ n ∈ range N, (if 0 < n ∧ n.primeFactors ⊆ insert p s then tau n / (n : ℝ) ^ (3 / 4 : ℝ) else 0) =
        ∑ n ∈ A, tau n / (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [sum_filter]
    rw [hsumA]
    let splitFn (n : ℕ) : ℕ × ℕ := (n.factorization p, n / p ^ (n.factorization p))
    have hinj : Set.InjOn splitFn A := by
      intro x hx y hy he
      simp only [splitFn, Prod.mk.injEq] at he
      have hx_eq : p ^ x.factorization p * (x / p ^ x.factorization p) = x :=
        Nat.ordProj_mul_ordCompl_eq_self x p
      have hy_eq : p ^ y.factorization p * (y / p ^ y.factorization p) = y :=
        Nat.ordProj_mul_ordCompl_eq_self y p
      calc
        x = p ^ x.factorization p * (x / p ^ x.factorization p) := hx_eq.symm
        _ = p ^ y.factorization p * (y / p ^ y.factorization p) := by rw [he.2, he.1]
        _ = y := hy_eq
    have hmaps : ∀ n ∈ A, splitFn n ∈ range N ×ˢ range N := by
      intro n hn
      obtain ⟨hnN, hn0, _⟩ := mem_filter.mp hn
      rw [mem_range] at hnN
      refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩
      · have hle : n.factorization p < n := by
          have := Nat.lt_pow_self hp.one_lt (n := n.factorization p)
          have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
          exact lt_of_lt_of_le this (Nat.le_of_dvd hn0 hdvd)
        exact lt_trans hle hnN
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) hnN
    calc
      ∑ n ∈ A, tau n / (n : ℝ) ^ (3 / 4 : ℝ)
        ≤ ∑ n ∈ A, (((splitFn n).1 + 1 : ℕ) : ℝ) * r ^ (splitFn n).1 * F (splitFn n).2 := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨_, hn0, hsub⟩ := mem_filter.mp hn
          set k := n.factorization p
          set m := n / p ^ k
          have hm_eq : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
          have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm_eq.symm ▸ hn0)
          have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0.ne'
          have hmsub : m.primeFactors ⊆ s := by
            intro q hq
            have hq_n : q ∈ n.primeFactors := by
              have hdvd_n : m ∣ n := hm_eq ▸ dvd_mul_left m (p ^ k)
              exact Nat.primeFactors_mono hdvd_n hn0.ne' hq
            have hq_ne : q ≠ p := fun h => hpm (h ▸ Nat.dvd_of_mem_primeFactors hq)
            exact (mem_insert.mp (hsub hq_n)).resolve_left hq_ne
          have hF : F m = tau m / (m : ℝ) ^ (3 / 4 : ℝ) := ite_eq_left ⟨hm0, hmsub⟩
          have htau : tau n ≤ ((k + 1 : ℕ) : ℝ) * tau m := by
            rw [← hm_eq]
            refine (tau_submul (p ^ k) m).trans ?_
            have : tau (p ^ k) = (k + 1 : ℕ) := by
              unfold tau; rw [Nat.divisors_prime_pow hp, card_map, card_range]
            rw [this]
          have hpow : (n : ℝ) ^ (3 / 4 : ℝ) = ((p : ℝ) ^ (3 / 4 : ℝ)) ^ k * (m : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← hm_eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
              Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg p),
              mul_comm (k : ℝ), Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
          dsimp only [splitFn]
          rw [hF, hpow]
          calc
            tau n / (((p : ℝ) ^ (3 / 4 : ℝ)) ^ k * (m : ℝ) ^ (3 / 4 : ℝ))
              ≤ (((k + 1 : ℕ) : ℝ) * tau m) / (((p : ℝ) ^ (3 / 4 : ℝ)) ^ k * (m : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
            _ = ((k + 1 : ℕ) : ℝ) * r ^ k * (tau m / (m : ℝ) ^ (3 / 4 : ℝ)) := by
                have hm0' : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
                dsimp [r]; rw [one_div_pow]; field_simp
      _ = ∑ z ∈ A.image splitFn, (((z.1 + 1 : ℕ) : ℝ) * r ^ z.1) * F z.2 := by
          rw [sum_image hinj]
      _ ≤ ∑ z ∈ range N ×ˢ range N, (((z.1 + 1 : ℕ) : ℝ) * r ^ z.1) * F z.2 := by
          refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun z _ _ => ?_
          exact mul_nonneg (hgnn z.1) (hFnn z.2)
      _ = (∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) * r ^ k) * (∑ m ∈ range N, F m) := by
          rw [sum_product, sum_mul_sum]
      _ ≤ (∑' k, ((k + 1 : ℕ) : ℝ) * r ^ k) * (∑' m, F m) := by
          exact mul_le_mul (hgeom.sum_le_tsum _ fun k _ => hgnn k)
            (ihs.sum_le_tsum _ fun m _ => hFnn m)
            (sum_nonneg fun m _ => hFnn m) (tsum_nonneg hgnn)

private def isPowerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p

set_option maxHeartbeats 600000 in
private lemma powerful_tau_rpow_summable :
    Summable (fun m : ℕ => if isPowerful m then tau m / (m : ℝ) ^ (3 / 4 : ℝ) else 0) := by
  have hu := tau_rpow_summable (by norm_num : (1 : ℝ) < 3 / 2) 2
  have hv := tau_rpow_summable (by norm_num : (1 : ℝ) < 9 / 4) 3
  let Fu (u : ℕ) : ℝ := tau u ^ 2 / (u : ℝ) ^ (3 / 2 : ℝ)
  let Fv (v : ℕ) : ℝ := tau v ^ 3 / (v : ℝ) ^ (9 / 4 : ℝ)
  have hunn (u : ℕ) : 0 ≤ Fu u := by unfold Fu tau; positivity
  have hvnn (v : ℕ) : 0 ≤ Fv v := by unfold Fv tau; positivity
  apply summable_of_sum_range_le (c := (∑' u, Fu u) * (∑' v, Fv v))
    (fun _ => by unfold tau; split_ifs <;> positivity)
  intro N
  let A := (range N).filter isPowerful
  have hsumA : ∑ m ∈ range N, (if isPowerful m then tau m / (m : ℝ) ^ (3 / 4 : ℝ) else 0) =
      ∑ m ∈ A, tau m / (m : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp only [A]
    rw [sum_filter]
  rw [hsumA]
  let uOf (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p ^ ((m.factorization p - 3 * (m.factorization p % 2)) / 2)
  let vOf (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p % 2)
  have hfac (m : ℕ) (hm : m ∈ A) : uOf m ^ 2 * vOf m ^ 3 = m := by
    obtain ⟨hm0, hpow⟩ := (mem_filter.mp hm).2
    dsimp only [uOf, vOf]
    have hfn : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      have := Nat.prod_factorization_pow_eq_self hm0.ne'
      rwa [Finsupp.prod, Nat.support_factorization] at this
    rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
    refine (prod_congr rfl fun p hp => ?_).trans hfn
    rw [← pow_mul, ← pow_mul, ← pow_add]
    have h2 := hpow p hp
    congr 1
    omega
  have hinj : Set.InjOn (fun m => (uOf m, vOf m)) A := by
    intro x hx y hy he
    simp only [Prod.mk.injEq] at he
    rw [← hfac x hx, ← hfac y hy, he.1, he.2]
  have hmaps : ∀ m ∈ A, (uOf m, vOf m) ∈ range N ×ˢ range N := by
    intro m hm
    obtain ⟨hmN, hm0, _⟩ := mem_filter.mp hm
    rw [mem_range] at hmN
    have hu0 : 0 < uOf m := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hv0 : 0 < vOf m := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have heq := hfac m hm
    have hu_le : uOf m ≤ m := by
      have h1 : uOf m ≤ uOf m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      have h2 : uOf m ^ 2 ≤ uOf m ^ 2 * vOf m ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos hv0 3)
      omega
    have hv_le : vOf m ≤ m := by
      have h1 : vOf m ≤ vOf m ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
      have h2 : vOf m ^ 3 ≤ uOf m ^ 2 * vOf m ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos hu0 2)
      omega
    exact mem_product.mpr ⟨mem_range.mpr (lt_of_le_of_lt hu_le hmN), mem_range.mpr (lt_of_le_of_lt hv_le hmN)⟩
  calc
    ∑ m ∈ A, tau m / (m : ℝ) ^ (3 / 4 : ℝ)
      ≤ ∑ m ∈ A, Fu (uOf m) * Fv (vOf m) := by
        refine sum_le_sum fun m hm => ?_
        have heq := hfac m hm
        generalize hu_eq : uOf m = u at heq ⊢
        generalize hv_eq : vOf m = v at heq ⊢
        have htau : tau m ≤ tau u ^ 2 * tau v ^ 3 := by
          rw [← heq]
          refine (tau_submul (u ^ 2) (v ^ 3)).trans (mul_le_mul ?_ ?_ (by unfold tau; positivity) (by unfold tau; positivity))
          · rw [sq, sq]; exact tau_submul u u
          · have h3 : v ^ 3 = v * (v * v) := by ring
            have h3' : tau v ^ 3 = tau v * (tau v * tau v) := by ring
            rw [h3, h3']
            exact (tau_submul v (v * v)).trans (mul_le_mul_of_nonneg_left (tau_submul v v) (by unfold tau; positivity))
        have hpow : (m : ℝ) ^ (3 / 4 : ℝ) = (u : ℝ) ^ (3 / 2 : ℝ) * (v : ℝ) ^ (9 / 4 : ℝ) := by
          have h1 : ((u : ℝ) ^ (2 : ℕ)) ^ (3 / 4 : ℝ) = (u : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
          have h2 : ((v : ℝ) ^ (3 : ℕ)) ^ (3 / 4 : ℝ) = (v : ℝ) ^ (9 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
          rw [← heq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Nat.cast_pow, Nat.cast_pow, h1, h2]
        dsimp only [Fu, Fv]
        rw [hpow, div_mul_div_comm]
        exact div_le_div_of_nonneg_right htau (by positivity)
    _ = ∑ z ∈ A.image (fun m => (uOf m, vOf m)), Fu z.1 * Fv z.2 := by
        rw [sum_image hinj]
    _ ≤ ∑ z ∈ range N ×ˢ range N, Fu z.1 * Fv z.2 := by
        refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun z _ _ =>
          mul_nonneg (hunn z.1) (hvnn z.2)
    _ = (∑ u ∈ range N, Fu u) * (∑ v ∈ range N, Fv v) := by
        rw [sum_product, sum_mul_sum]
    _ ≤ (∑' u, Fu u) * (∑' v, Fv v) := by
        exact mul_le_mul (hu.sum_le_tsum _ fun u _ => hunn u) (hv.sum_le_tsum _ fun v _ => hvnn v)
          (sum_nonneg fun v _ => hvnn v) (tsum_nonneg hunn)

private lemma conv_sum_eq (f g : ArithmeticFunction ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (f * g) n = ∑ d ∈ Icc 1 N, f d * ∑ m ∈ Icc 1 (N / d), g m := by
  let S := (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N
  have h1 : ∑ n ∈ Icc 1 N, (f * g) n = ∑ p ∈ S, f p.1 * g p.2 := by
    have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Icc 1 N := fun p hp => by
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hp1
      exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1, hp2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have heq : S.filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
      ext p
      simp only [S, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
      constructor
      · exact fun h => ⟨h.2, hn0⟩
      · rintro ⟨hmul, _⟩
        have hp0 := mul_ne_zero_iff.mp (hmul ▸ hn0 : p.1 * p.2 ≠ 0)
        have h1 : p.1 ≤ n := hmul ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp0.2)
        have h2 : p.2 ≤ n := hmul ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp0.1)
        exact ⟨⟨⟨⟨Nat.pos_of_ne_zero hp0.1, h1.trans (mem_Icc.mp hn).2⟩,
          ⟨Nat.pos_of_ne_zero hp0.2, h2.trans (mem_Icc.mp hn).2⟩⟩, hmul.le.trans (mem_Icc.mp hn).2⟩, hmul⟩
    rw [heq, ArithmeticFunction.mul_apply]
  rw [h1]
  have hmaps2 : ∀ p ∈ S, p.1 ∈ Icc 1 N := fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
  rw [← sum_fiberwise_of_maps_to hmaps2]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [mul_sum]
  refine sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun p hp => by rw [(mem_filter.mp hp).2])
  · intro p hp
    obtain ⟨hpS, hpd⟩ := mem_filter.mp hp
    obtain ⟨hp12, hle⟩ := mem_filter.mp hpS
    have hm0 : 0 < p.2 := (mem_Icc.mp (mem_product.mp hp12).2).1
    exact mem_Icc.mpr ⟨hm0, (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm, ← hpd]; exact hle)⟩
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · intro m hm
    obtain ⟨hm0, hmle⟩ := mem_Icc.mp hm
    have hmul : d * m ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp hmle
    exact ⟨(d, m), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hd,
      mem_Icc.mpr ⟨hm0, (Nat.div_le_self N d).trans' hmle⟩⟩, hmul⟩, rfl⟩, rfl⟩

private lemma hyperbola_identity (f g : ArithmeticFunction ℂ) (N D : ℕ)
    (hD : D * D ≤ N) (hD2 : N < (D + 1) * (D + 1)) :
    ∑ n ∈ Icc 1 N, (f * g) n =
      (∑ d ∈ Icc 1 D, f d * ∑ m ∈ Icc 1 (N / d), g m) +
      (∑ m ∈ Icc 1 D, g m * ∑ d ∈ Icc 1 (N / m), f d) -
      (∑ d ∈ Icc 1 D, f d) * (∑ m ∈ Icc 1 D, g m) := by
  let S := (Icc 1 N ×ˢ Icc 1 N).filter fun p => p.1 * p.2 ≤ N
  let A := S.filter fun p => p.1 ≤ D
  let B := S.filter fun p => p.2 ≤ D
  have hAB : S = A ∪ B := by
    ext p
    simp only [A, B, mem_union, mem_filter]
    constructor
    · intro hp
      by_cases h1 : p.1 ≤ D
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : p.2 ≤ D
        · exact Or.inr ⟨hp, h2⟩
        · exfalso
          have h1' : D + 1 ≤ p.1 := by omega
          have h2' : D + 1 ≤ p.2 := by omega
          have hle : p.1 * p.2 ≤ N := (mem_filter.mp hp).2
          have hmul : (D + 1) * (D + 1) ≤ p.1 * p.2 := Nat.mul_le_mul h1' h2'
          omega
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hI : A ∩ B = Icc 1 D ×ˢ Icc 1 D := by
    ext p
    simp only [A, B, S, mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, _⟩, ⟨h2, _⟩⟩, _⟩, hd1⟩, ⟨_, hd2⟩⟩
      exact ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
    · rintro ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩⟩
      have hmul : p.1 * p.2 ≤ N := (Nat.mul_le_mul hd1 hd2).trans hD
      have hp1 : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 h2).trans hmul
      have hp2 : p.2 ≤ N := (Nat.le_mul_of_pos_left p.2 h1).trans hmul
      exact ⟨⟨⟨⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩, hmul⟩, hd1⟩, ⟨⟨⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩, hmul⟩, hd2⟩⟩
  have hS : ∑ n ∈ Icc 1 N, (f * g) n = ∑ p ∈ S, f p.1 * g p.2 := by
    have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ Icc 1 N := fun p hp => by
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hp1
      exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1, hp2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have heq : S.filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
      ext p
      simp only [S, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
      constructor
      · exact fun h => ⟨h.2, hn0⟩
      · rintro ⟨hmul, _⟩
        have hp0 := mul_ne_zero_iff.mp (hmul ▸ hn0 : p.1 * p.2 ≠ 0)
        exact ⟨⟨⟨⟨Nat.pos_of_ne_zero hp0.1, (hmul ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hp0.2)).trans (mem_Icc.mp hn).2⟩,
          ⟨Nat.pos_of_ne_zero hp0.2, (hmul ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp0.1)).trans (mem_Icc.mp hn).2⟩⟩,
          hmul.le.trans (mem_Icc.mp hn).2⟩, hmul⟩
    rw [heq, ArithmeticFunction.mul_apply]
  have hsumA : ∑ p ∈ A, f p.1 * g p.2 = ∑ d ∈ Icc 1 D, f d * ∑ m ∈ Icc 1 (N / d), g m := by
    have hmaps : ∀ p ∈ A, p.1 ∈ Icc 1 D := fun p hp =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1, (mem_filter.mp hp).2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdD : d ≤ D := (mem_Icc.mp hd).2
    rw [mul_sum]
    refine sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun p hp => by rw [(mem_filter.mp hp).2])
    · intro p hp
      obtain ⟨hpA, hpd⟩ := mem_filter.mp hp
      obtain ⟨hpS, _⟩ := mem_filter.mp hpA
      obtain ⟨hp12, hle⟩ := mem_filter.mp hpS
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp hp12).2).1,
        (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm, ← hpd]; exact hle)⟩
    · intro p hp q hq he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
    · intro m hm
      obtain ⟨hm0, hmle⟩ := mem_Icc.mp hm
      have hmul : d * m ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp hmle
      have hdN : d ≤ N := (Nat.le_mul_of_pos_right d hm0).trans hmul
      exact ⟨(d, m), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd0, hdN⟩,
        mem_Icc.mpr ⟨hm0, (Nat.div_le_self N d).trans' hmle⟩⟩, hmul⟩, hdD⟩, rfl⟩, rfl⟩
  have hsumB : ∑ p ∈ B, f p.1 * g p.2 = ∑ m ∈ Icc 1 D, g m * ∑ d ∈ Icc 1 (N / m), f d := by
    have hmaps : ∀ p ∈ B, p.2 ∈ Icc 1 D := fun p hp =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).1, (mem_filter.mp hp).2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hmD : m ≤ D := (mem_Icc.mp hm).2
    rw [mul_sum]
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ (fun p hp => by rw [(mem_filter.mp hp).2, mul_comm])
    · intro p hp
      obtain ⟨hpB, hpm⟩ := mem_filter.mp hp
      obtain ⟨hpS, _⟩ := mem_filter.mp hpB
      obtain ⟨hp12, hle⟩ := mem_filter.mp hpS
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_product.mp hp12).1).1,
        (Nat.le_div_iff_mul_le hm0).mpr (by rw [← hpm]; exact hle)⟩
    · intro p hp q hq he
      exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    · intro d hd
      obtain ⟨hd0, hdle⟩ := mem_Icc.mp hd
      have hmul : d * m ≤ N := (Nat.le_div_iff_mul_le hm0).mp hdle
      have hmN : m ≤ N := (Nat.le_mul_of_pos_left m hd0).trans hmul
      exact ⟨(d, m), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨
        mem_Icc.mpr ⟨hd0, (Nat.div_le_self N m).trans' hdle⟩, mem_Icc.mpr ⟨hm0, hmN⟩⟩, hmul⟩, hmD⟩, rfl⟩, rfl⟩
  have hsumI : ∑ p ∈ A ∩ B, f p.1 * g p.2 = (∑ d ∈ Icc 1 D, f d) * (∑ m ∈ Icc 1 D, g m) := by
    rw [hI, sum_product, sum_mul_sum]
  have hsum_ui : (∑ p ∈ A ∪ B, f p.1 * g p.2) + ∑ p ∈ A ∩ B, f p.1 * g p.2 =
      (∑ p ∈ A, f p.1 * g p.2) + ∑ p ∈ B, f p.1 * g p.2 := sum_union_inter
  rw [hS, hAB]
  rw [hsumA, hsumB, hsumI] at hsum_ui
  linear_combination hsum_ui

set_option maxHeartbeats 800000 in
theorem rootMu_saving_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ X →
      |∑ n ∈ Icc 1 N, rootMu a b 1 n| ≤ X / Real.log X ^ J := by
  have hMpos : 0 < 4 * a * b := by positivity
  have : NeZero (4 * a * b) := ⟨hMpos.ne'⟩
  let χ : DirichletCharacter ℂ (4 * a * b) := quadDirChar a b ha hb
  let d0 : ℕ := χ.conductor
  have hd0_pos : 0 < d0 := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hMpos
  have : NeZero d0 := ⟨hd0_pos.ne'⟩
  let χ0 : DirichletCharacter ℂ d0 := χ.primitiveCharacter
  have hχ0_prim : χ0.IsPrimitive := χ.primitiveCharacter_isPrimitive
  let fAF : ArithmeticFunction ℂ := ⟨fun n => (moebius n : ℂ) * (roots a b n : ℂ), by simp⟩
  let muC : ArithmeticFunction ℂ := ⟨fun n => (moebius n : ℂ), by simp⟩
  let muChi : ArithmeticFunction ℂ := ⟨fun n => (moebius n : ℂ) * χ0 (n : ZMod d0), by simp⟩
  let chiAF : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else χ0 (n : ZMod d0), by simp⟩
  let zetaC : ArithmeticFunction ℂ := (zeta : ArithmeticFunction ℂ)
  let gAF : ArithmeticFunction ℂ := fAF * zetaC * chiAF
  have hf_eq : gAF * (muC * muChi) = fAF := by
    have hmu1 : zetaC * muC = 1 := by
      rw [mul_comm]
      ext n
      have h : ((moebius * (zeta : ArithmeticFunction ℤ)) n : ℂ) = ((1 : ArithmeticFunction ℤ) n : ℂ) :=
        congrArg (fun k : ℤ => (k : ℂ))
          (congrArg (fun h : ArithmeticFunction ℤ => h n) ArithmeticFunction.moebius_mul_coe_zeta)
      rw [ArithmeticFunction.mul_apply, Int.cast_sum] at h
      rw [ArithmeticFunction.mul_apply]
      have hlhs : ∑ x ∈ n.divisorsAntidiagonal, muC x.1 * zetaC x.2 =
          ∑ x ∈ n.divisorsAntidiagonal, ((moebius x.1 * (zeta : ArithmeticFunction ℤ) x.2 : ℤ) : ℂ) := by
        refine sum_congr rfl fun p _ => ?_
        simp [muC, zetaC, ArithmeticFunction.natCoe_apply]
      rw [hlhs, h]
      simp [ArithmeticFunction.one_apply]
    have hchi1 : chiAF * muChi = 1 := by
      ext n
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [chiAF, muChi]
      · rw [ArithmeticFunction.mul_apply]
        have heq : ∑ p ∈ n.divisorsAntidiagonal, chiAF p.1 * muChi p.2 =
            χ0 (n : ZMod d0) * ∑ d ∈ n.divisors, (moebius d : ℂ) := by
          rw [Nat.sum_divisorsAntidiagonal' (fun x y => chiAF x * muChi y), mul_sum]
          refine sum_congr rfl fun d hd => ?_
          have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd))
            (Nat.pos_of_mem_divisors hd)).ne'
          simp only [chiAF, muChi, ite_eq_right hq0, ArithmeticFunction.coe_mk]
          have hmul : ((n / d : ℕ) : ZMod d0) * (d : ZMod d0) = (n : ZMod d0) := by
            rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
          rw [← hmul, map_mul]
          ring
        rw [heq]
        have hsum : (∑ d ∈ n.divisors, (moebius d : ℂ)) = if n = 1 then 1 else 0 := by
          have h : (∑ d ∈ n.divisors, (moebius d : ℤ)) = if n = 1 then 1 else 0 := by
            have hmz := congrArg (fun h : ArithmeticFunction ℤ => h n) ArithmeticFunction.moebius_mul_coe_zeta
            rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
            exact hmz
          exact_mod_cast h
        rw [hsum, ArithmeticFunction.one_apply]
        split_ifs with h1
        · subst h1; simp
        · simp
    calc
      gAF * (muC * muChi) = fAF * (zetaC * muC) * (chiAF * muChi) := by
        dsimp only [gAF]; ring
      _ = fAF := by rw [hmu1, hchi1, mul_one, mul_one]
  have hf_mult : fAF.IsMultiplicative := by
    refine ⟨by simp [fAF, roots_one], fun {m n} hmn => ?_⟩
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [fAF]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [fAF]
    simp only [fAF, ArithmeticFunction.coe_mk, isMultiplicative_moebius.map_mul_of_coprime hmn,
      roots_mul hm hn hmn, Int.cast_mul, Nat.cast_mul]
    ring
  have hchi_mult : chiAF.IsMultiplicative := by
    refine ⟨by simp [chiAF], fun {m n} _ => ?_⟩
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [chiAF]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [chiAF]
    simp [chiAF, hm.ne', hn.ne', Nat.mul_ne_zero hm.ne' hn.ne', map_mul]
  have hg_mult : gAF.IsMultiplicative :=
    (hf_mult.mul (by simpa [zetaC] using isMultiplicative_zeta.natCast)).mul hchi_mult
  have hg_prime (p : ℕ) (hp : p.Prime) (hnd : ¬ p ∣ 4 * a * b) : gAF p = 0 := by
    have hcop : p.Coprime (4 * a * b) := hp.coprime_iff_not_dvd.mpr hnd
    have hpb : ¬ p ∣ b := fun h => hnd (dvd_mul_of_dvd_right h (4 * a))
    have hχeq : χ0 (p : ZMod d0) = (quadChar a b p : ℂ) := by
      have h1 := χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
      simpa [χ0, χ, quadDirChar_apply_nat ha hb p] using h1
    have hr : (roots a b p : ℂ) = (quadChar a b p : ℂ) + 1 := by
      have h := roots_eq ha hb hab hp
      rw [ite_eq_right hpb] at h
      exact_mod_cast h
    have hfz (j : ℕ) : (fAF * zetaC) (p ^ j) = if j = 0 then 1 else 1 - (roots a b p : ℂ) := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => fAF x * zetaC y),
        Nat.divisors_prime_pow hp, sum_map]
      have hterm_eq : ∀ i ∈ range (j + 1), fAF (p ^ i) * zetaC (p ^ j / p ^ i) = fAF (p ^ i) := by
        intro i hi
        have hle : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hpos : p ^ j / p ^ i ≠ 0 := by
          rw [Nat.pow_div hle hp.pos]; exact pow_ne_zero _ hp.ne_zero
        simp [zetaC, ArithmeticFunction.natCoe_apply, zeta_apply, hpos]
      rw [sum_congr rfl fun i hi => by simp only [Function.Embedding.coeFn_mk]; exact hterm_eq i hi]
      cases j with
      | zero => simp [fAF, roots_one]
      | succ k =>
        rw [sum_range_succ', sum_range_succ']
        have hrest : ∑ i ∈ range k, fAF (p ^ (i + 1 + 1)) = 0 := by
          refine sum_eq_zero fun i _ => ?_
          have hns : ¬ Squarefree (p ^ (i + 1 + 1)) := fun hs => by
            rcases hs.eq_zero_or_one_of_pow_of_not_isUnit hp.not_isUnit with h | h <;> omega
          simp [fAF, moebius_eq_zero_of_not_squarefree hns]
        rw [hrest, zero_add]
        simp [fAF, roots_one, moebius_apply_prime hp, sub_eq_add_neg, add_comm]
    dsimp only [gAF]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => (fAF * zetaC) x * chiAF y),
      hp.divisors, sum_pair hp.ne_one.symm]
    have h1 := hfz 0; simp only [pow_zero, ↓reduceIte] at h1
    have h2 := hfz 1; simp only [pow_one, one_ne_zero, ↓reduceIte] at h2
    rw [Nat.div_one, Nat.div_self hp.pos, h1, h2]
    simp only [chiAF, ArithmeticFunction.coe_mk, hp.ne_zero, one_ne_zero, ↓reduceIte,
      Nat.cast_one, map_one, mul_one, one_mul]
    rw [hχeq, hr]
    ring
  have hg_pow_bound (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
      ‖gAF (p ^ k)‖ ≤ (if p ∣ 4 * a * b then 3 else 1) * ((k + 1 : ℕ) : ℝ) := by
    have hfz (j : ℕ) : (fAF * zetaC) (p ^ j) = if j = 0 then 1 else 1 - (roots a b p : ℂ) := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => fAF x * zetaC y),
        Nat.divisors_prime_pow hp, sum_map]
      have hterm_eq : ∀ i ∈ range (j + 1), fAF (p ^ i) * zetaC (p ^ j / p ^ i) = fAF (p ^ i) := by
        intro i hi
        have hle : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hpos : p ^ j / p ^ i ≠ 0 := by
          rw [Nat.pow_div hle hp.pos]; exact pow_ne_zero _ hp.ne_zero
        simp [zetaC, ArithmeticFunction.natCoe_apply, zeta_apply, hpos]
      rw [sum_congr rfl fun i hi => by simp only [Function.Embedding.coeFn_mk]; exact hterm_eq i hi]
      cases j with
      | zero => simp [fAF, roots_one]
      | succ m =>
        rw [sum_range_succ', sum_range_succ']
        have hrest : ∑ i ∈ range m, fAF (p ^ (i + 1 + 1)) = 0 := by
          refine sum_eq_zero fun i _ => ?_
          have hns : ¬ Squarefree (p ^ (i + 1 + 1)) := fun hs => by
            rcases hs.eq_zero_or_one_of_pow_of_not_isUnit hp.not_isUnit with h | h <;> omega
          simp [fAF, moebius_eq_zero_of_not_squarefree hns]
        rw [hrest, zero_add]
        simp [fAF, roots_one, moebius_apply_prime hp, sub_eq_add_neg, add_comm]
    have hbd_fz (j : ℕ) : ‖(fAF * zetaC) (p ^ j)‖ ≤ if p ∣ 4 * a * b then 3 else 1 := by
      rw [hfz j]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, norm_one]; split_ifs <;> norm_num
      · simp only [hj, ↓reduceIte]
        by_cases hdvd : p ∣ 4 * a * b
        · simp only [hdvd, ↓reduceIte]
          have hr2 : (roots a b p : ℝ) ≤ 2 := by exact_mod_cast roots_prime_le_two ha hb hab hp
          have h1 : ‖(1 : ℂ) - (roots a b p : ℂ)‖ ≤ 1 + (roots a b p : ℝ) := by
            simpa using norm_sub_le (1 : ℂ) (roots a b p : ℂ)
          linarith
        · simp only [hdvd, ↓reduceIte]
          have hpb : ¬ p ∣ b := fun h => hdvd (dvd_mul_of_dvd_right h (4 * a))
          have hr := roots_eq ha hb hab hp
          rw [ite_eq_right hpb] at hr
          have hrc : (1 : ℂ) - (roots a b p : ℂ) = -(quadChar a b p : ℂ) := by
            have : (roots a b p : ℂ) = (quadChar a b p : ℂ) + 1 := by exact_mod_cast hr
            rw [this]; ring
          rw [hrc, norm_neg, Complex.norm_intCast]
          exact abs_quadChar_le_one a b p
    dsimp only [gAF]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => (fAF * zetaC) x * chiAF y),
      Nat.divisors_prime_pow hp, sum_map]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ range (k + 1), ‖(fAF * zetaC) (p ^ i) * chiAF (p ^ k / p ^ i)‖
        ≤ ∑ _i ∈ range (k + 1), (if p ∣ 4 * a * b then (3 : ℝ) else 1) := by
          refine sum_le_sum fun i _ => ?_
          rw [norm_mul]
          have hchi_le : ‖chiAF (p ^ k / p ^ i)‖ ≤ 1 := by
            change ‖if p ^ k / p ^ i = 0 then (0 : ℂ) else χ0 ((p ^ k / p ^ i : ℕ) : ZMod d0)‖ ≤ 1
            split_ifs
            · simp
            · exact χ0.norm_le_one _
          exact (mul_le_of_le_one_right (norm_nonneg _) hchi_le).trans (hbd_fz i)
      _ = ((k + 1 : ℕ) : ℝ) * (if p ∣ 4 * a * b then 3 else 1) := by simp
      _ = _ := by ring
  let P0 : Finset ℕ := (4 * a * b).primeFactors
  have hg_summable : Summable (fun n : ℕ => ‖gAF n‖ / (n : ℝ) ^ (3 / 4 : ℝ)) := by
    let Fsm : ℕ → ℝ := fun n => if 0 < n ∧ n.primeFactors ⊆ P0 then tau n / (n : ℝ) ^ (3 / 4 : ℝ) else 0
    let Fpw : ℕ → ℝ := fun m => if isPowerful m then tau m / (m : ℝ) ^ (3 / 4 : ℝ) else 0
    have hsm := smooth_tau_rpow_summable P0 (fun p hp => Nat.prime_of_mem_primeFactors hp)
    have hpw := powerful_tau_rpow_summable
    have hsm_nn (n : ℕ) : 0 ≤ Fsm n := by unfold Fsm tau; split_ifs <;> positivity
    have hpw_nn (m : ℕ) : 0 ≤ Fpw m := by unfold Fpw tau; split_ifs <;> positivity
    let C3 : ℝ := 3 ^ P0.card
    apply summable_of_sum_range_le (c := C3 * ((∑' s, Fsm s) * (∑' m, Fpw m)))
      (fun _ => by positivity)
    intro N
    let splitG (n : ℕ) : ℕ × ℕ :=
      (∏ p ∈ n.primeFactors ∩ P0, p ^ n.factorization p,
       ∏ p ∈ n.primeFactors \ P0, p ^ n.factorization p)
    let A := (range N).filter fun n => 0 < n ∧ gAF n ≠ 0
    have hsumA : ∑ n ∈ range N, ‖gAF n‖ / (n : ℝ) ^ (3 / 4 : ℝ) =
        ∑ n ∈ A, ‖gAF n‖ / (n : ℝ) ^ (3 / 4 : ℝ) := by
      symm
      refine sum_subset (filter_subset _ _) fun n hn hnot => ?_
      have h : n = 0 ∨ gAF n = 0 := by
        by_contra hc; push Not at hc
        exact hnot (mem_filter.mpr ⟨hn, Nat.pos_of_ne_zero hc.1, hc.2⟩)
      rcases h with rfl | h0
      · simp
      · simp [h0]
    rw [hsumA]
    have hprod (n : ℕ) (hn : 0 < n) : (splitG n).1 * (splitG n).2 = n := by
      dsimp only [splitG]
      have hdisj : Disjoint (n.primeFactors ∩ P0) (n.primeFactors \ P0) := by
        rw [disjoint_left]; intro p hp1 hp2; exact (mem_sdiff.mp hp2).2 (mem_inter.mp hp1).2
      have hunion : (n.primeFactors ∩ P0) ∪ (n.primeFactors \ P0) = n.primeFactors := by
        ext p; simp
      have hfn : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
        have := Nat.prod_factorization_pow_eq_self hn.ne'
        rwa [Finsupp.prod, Nat.support_factorization] at this
      rw [← prod_union hdisj, hunion, hfn]
    have hinj : Set.InjOn splitG A := by
      intro x hx y hy he
      rw [← hprod x (mem_filter.mp hx).2.1, ← hprod y (mem_filter.mp hy).2.1, he]
    have hmaps : ∀ n ∈ A, splitG n ∈ range N ×ˢ range N := by
      intro n hn
      obtain ⟨hnN, hn0, _⟩ := mem_filter.mp hn
      rw [mem_range] at hnN
      have hs0 : 0 < (splitG n).1 := prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos _
      have hm0 : 0 < (splitG n).2 := by
        dsimp only [splitG]
        exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _
      have hp := hprod n hn0
      have h1 : (splitG n).1 ≤ n := by
        have := Nat.le_mul_of_pos_right (splitG n).1 hm0; omega
      have h2 : (splitG n).2 ≤ n := by
        have := Nat.le_mul_of_pos_left (splitG n).2 hs0; omega
      exact mem_product.mpr ⟨mem_range.mpr (lt_of_le_of_lt h1 hnN), mem_range.mpr (lt_of_le_of_lt h2 hnN)⟩
    have hterm (n : ℕ) (hn : n ∈ A) :
        ‖gAF n‖ / (n : ℝ) ^ (3 / 4 : ℝ) ≤ C3 * (Fsm (splitG n).1 * Fpw (splitG n).2) := by
      obtain ⟨_, hn0, hgn0⟩ := mem_filter.mp hn
      set s := (splitG n).1
      set m := (splitG n).2
      have hs0 : 0 < s := by
        dsimp only [s, splitG]
        exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos _
      have hm0 : 0 < m := by
        dsimp only [m, splitG]
        exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _
      have hsm_eq : s * m = n := hprod n hn0
      have hcop : s.Coprime m := by
        dsimp only [s, m, splitG]
        refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
        have hp' := Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1
        have hq' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
        have hne : p ≠ q := fun he => (mem_sdiff.mp hq).2 (he ▸ (mem_inter.mp hp).2)
        exact ((Nat.coprime_primes hp' hq').mpr hne).pow _ _
      have hspf : s.primeFactors ⊆ P0 := by
        intro p hp
        have hdvd : p ∣ ∏ q ∈ n.primeFactors ∩ P0, q ^ n.factorization q := Nat.dvd_of_mem_primeFactors hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        obtain ⟨q, hq, hqp⟩ := hp'.prime.exists_mem_finset_dvd hdvd
        have hqp' := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp' hqp').mp (hp'.dvd_of_dvd_pow hqp)
        exact heq ▸ (mem_inter.mp hq).2
      have hmpow : ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p := by
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∣ n := hsm_eq ▸ dvd_mul_of_dvd_right hpm s
        have hnotP0 : p ∉ P0 := by
          intro hP0
          have hps : p ∣ s := by
            have hmem : p ∈ n.primeFactors ∩ P0 :=
              mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp', hpn, hn0.ne'⟩, hP0⟩
            have h1 : 1 ≤ n.factorization p := hp'.factorization_pos_of_dvd hn0.ne' hpn
            exact (pow_one p ▸ Nat.pow_dvd_pow p h1).trans (dvd_prod_of_mem _ hmem)
          exact hp'.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hps hpm))
        have hnd : ¬ p ∣ 4 * a * b := fun h => hnotP0 (Nat.mem_primeFactors.mpr ⟨hp', h, hMpos.ne'⟩)
        have hpos : 1 ≤ m.factorization p := hp'.factorization_pos_of_dvd hm0.ne' hpm
        by_contra hlt
        have hk1 : m.factorization p = 1 := by omega
        have hcop_m : p.Coprime (m / p) := by
          have hnd_ord : ¬ p ∣ m / p ^ m.factorization p := Nat.not_dvd_ordCompl hp' hm0.ne'
          rw [hk1, pow_one] at hnd_ord
          exact hp'.coprime_iff_not_dvd.mpr hnd_ord
        have hgm : gAF m = 0 := by
          have hmeq : p * (m / p) = m := Nat.mul_div_cancel' hpm
          rw [← hmeq, hg_mult.map_mul_of_coprime hcop_m, hg_prime p hp' hnd, zero_mul]
        exact hgn0 (by rw [← hsm_eq, hg_mult.map_mul_of_coprime hcop, hgm, mul_zero])
      have hg_bd : ‖gAF n‖ ≤ C3 * (tau s * tau m) := by
        have h1 : gAF n = ∏ p ∈ n.primeFactors, gAF (p ^ n.factorization p) := by
          have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
            have := Nat.prod_factorization_pow_eq_self hn0.ne'
            rwa [Finsupp.prod, Nat.support_factorization] at this
          conv_lhs => rw [← hfac]
          have hprod_mul : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
              gAF (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, gAF (p ^ n.factorization p) := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simp [hg_mult.1]
            | insert p t hpt ih =>
              intro hpr
              have hp' := hpr p (mem_insert_self p t)
              have ht' : ∀ q ∈ t, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
              have hcop_pt : (p ^ n.factorization p).Coprime (∏ q ∈ t, q ^ n.factorization q) := by
                refine Nat.Coprime.prod_right fun q hq => ?_
                have hne : p ≠ q := fun he => hpt (he ▸ hq)
                exact ((Nat.coprime_primes hp' (ht' q hq)).mpr hne).pow _ _
              rw [prod_insert hpt, prod_insert hpt, hg_mult.map_mul_of_coprime hcop_pt, ih ht']
          exact hprod_mul n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
        rw [h1, norm_prod]
        have h2 : ∏ p ∈ n.primeFactors, ‖gAF (p ^ n.factorization p)‖ ≤
            ∏ p ∈ n.primeFactors, ((if p ∣ 4 * a * b then (3 : ℝ) else 1) * ((n.factorization p + 1 : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
          have hp' := Nat.prime_of_mem_primeFactors hp
          exact hg_pow_bound p (n.factorization p) hp'
            (hp'.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors hp))
        refine h2.trans ?_
        rw [prod_mul_distrib, ← prod_filter, prod_const]
        have hcard : (n.primeFactors.filter fun p => p ∣ 4 * a * b).card ≤ P0.card :=
          card_le_card fun p hp => Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2, hMpos.ne'⟩
        have htau_eq : ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) = tau s * tau m := by
          have : tau n = tau s * tau m := by
            unfold tau; rw [← hsm_eq, hcop.card_divisors_mul, Nat.cast_mul]
          rw [← this, tau, Nat.card_divisors hn0.ne', Nat.cast_prod]
        rw [htau_eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard)
          (by unfold tau; positivity)
      have hFsm : Fsm s = tau s / (s : ℝ) ^ (3 / 4 : ℝ) := ite_eq_left ⟨hs0, hspf⟩
      have hFpw : Fpw m = tau m / (m : ℝ) ^ (3 / 4 : ℝ) := ite_eq_left ⟨hm0, hmpow⟩
      have hpos_sm : 0 ≤ (s : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by positivity
      have hden_eq : (n : ℝ) ^ (3 / 4 : ℝ) = (s : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← hsm_eq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      rw [hFsm, hFpw, hden_eq]
      exact (div_le_div_of_nonneg_right hg_bd hpos_sm).trans_eq (by ring)
    calc
      ∑ n ∈ A, ‖gAF n‖ / (n : ℝ) ^ (3 / 4 : ℝ)
        ≤ ∑ n ∈ A, C3 * (Fsm (splitG n).1 * Fpw (splitG n).2) := sum_le_sum hterm
      _ = C3 * ∑ z ∈ A.image splitG, Fsm z.1 * Fpw z.2 := by rw [← mul_sum, sum_image hinj]
      _ ≤ C3 * ∑ z ∈ range N ×ˢ range N, Fsm z.1 * Fpw z.2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps)
            fun z _ _ => mul_nonneg (hsm_nn z.1) (hpw_nn z.2)) (by positivity)
      _ = C3 * ((∑ s ∈ range N, Fsm s) * (∑ m ∈ range N, Fpw m)) := by rw [sum_product, sum_mul_sum]
      _ ≤ C3 * ((∑' s, Fsm s) * (∑' m, Fpw m)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hsm.sum_le_tsum _ fun s _ => hsm_nn s)
            (hpw.sum_le_tsum _ fun m _ => hpw_nn m) (sum_nonneg fun m _ => hpw_nn m) (tsum_nonneg hsm_nn))
            (by positivity)
  -- Hyperbola saving for H = muC * muChi
  let H : ArithmeticFunction ℂ := muC * muChi
  have hH_saving (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 4 ≤ M →
      ‖∑ n ∈ Icc 1 M, H n‖ ≤ C * (M : ℝ) / Real.log M ^ K := by
    obtain ⟨C1, hC1, hb1⟩ := moebius_char_saving (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.conductor_one (K + 2)
    obtain ⟨C2, hC2, hb2⟩ := moebius_char_saving χ0 hχ0_prim (K + 2)
    let C0 : ℝ := max C1 C2
    have hC0 : 0 < C0 := lt_of_lt_of_le hC1 (le_max_left _ _)
    refine ⟨(4 * C0 + C0 ^ 2) * 16 ^ (K + 2), by positivity, ?_⟩
    intro M hM
    let D : ℕ := Nat.sqrt M
    have hD2 : D * D ≤ M := Nat.sqrt_le M
    have hM2 : 2 ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by omega)
    have hMpos' : (0 : ℝ) < M := by linarith
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    have hD_pos : 2 ≤ D := by
      have : 2 * 2 ≤ M := by omega
      exact (Nat.le_sqrt.mpr this)
    have hD_ge : Real.sqrt M / 2 ≤ (D : ℝ) := by
      have h1 : Real.sqrt M < (D : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        have hlt : M < (D + 1) * (D + 1) := Nat.lt_succ_sqrt M
        have hlt' : (M : ℝ) < ((D + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast hlt
        simpa using hlt'
      have h2 : (2 : ℝ) ≤ D := by exact_mod_cast hD_pos
      linarith
    have hD_le : (D : ℝ) ≤ Real.sqrt M := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hMpos'.le]
      rw [sq]; exact_mod_cast hD2
    have hdiv_ge (d : ℕ) (hd : d ∈ Icc 1 D) : Real.sqrt M / 2 ≤ ((M / d : ℕ) : ℝ) := by
      obtain ⟨hd1, hdD⟩ := mem_Icc.mp hd
      have h1 : D ≤ M / d := (Nat.le_div_iff_mul_le hd1).mpr ((Nat.mul_le_mul_left D hdD).trans hD2)
      exact hD_ge.trans (Nat.cast_le.mpr h1)
    have hdiv_two (d : ℕ) (hd : d ∈ Icc 1 D) : 2 ≤ ((M / d : ℕ) : ℝ) := by
      obtain ⟨hd1, hdD⟩ := mem_Icc.mp hd
      have : 2 ≤ M / d := hD_pos.trans ((Nat.le_div_iff_mul_le hd1).mpr ((Nat.mul_le_mul_left D hdD).trans hD2))
      exact_mod_cast this
    have hlog_half {y : ℝ} (hy : Real.sqrt M / 2 ≤ y) (hy2 : 2 ≤ y) :
        Real.log M / 4 ≤ Real.log y := by
      have h1 : Real.log (Real.sqrt M / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy
      have h2 : Real.log (Real.sqrt M / 2) = Real.log M / 2 - Real.log 2 := by
        rw [Real.log_div (Real.sqrt_pos.mpr hMpos').ne' (by norm_num), Real.log_sqrt hMpos'.le]
      have h3 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
      linarith
    have hsum1 (y : ℕ) (hy : Real.sqrt M / 2 ≤ (y : ℝ)) (hy2 : 2 ≤ (y : ℝ)) :
        ‖∑ n ∈ Icc 1 y, muC n‖ ≤ C0 * 4 ^ (K + 2) * (y : ℝ) / Real.log M ^ (K + 2) := by
      have heq : ∑ n ∈ Icc 1 y, muC n = ∑ n ∈ Ioc 0 ⌊(y : ℝ)⌋₊, muCharCoeff (1 : DirichletCharacter ℂ 1) n := by
        rw [Nat.floor_natCast]
        refine sum_congr (by ext n; simp; omega) fun n hn => ?_
        have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
          have : (n : ZMod 1) = 1 := Subsingleton.elim _ _
          rw [this, map_one]
        simp [muC, muCharCoeff, h1]
      rw [heq]
      refine (hb1 (y : ℝ) hy2).trans ?_
      have hl := hlog_half hy hy2
      have hpow : (Real.log M / 4) ^ (K + 2) ≤ Real.log y ^ (K + 2) :=
        pow_le_pow_left₀ (by positivity) hl _
      calc
        C1 * y / Real.log y ^ (K + 2)
          ≤ C0 * y / (Real.log M / 4) ^ (K + 2) := by
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              (by positivity) hpow
        _ = C0 * 4 ^ (K + 2) * y / Real.log M ^ (K + 2) := by rw [div_pow]; field_simp
    have hsum2 (y : ℕ) (hy : Real.sqrt M / 2 ≤ (y : ℝ)) (hy2 : 2 ≤ (y : ℝ)) :
        ‖∑ n ∈ Icc 1 y, muChi n‖ ≤ C0 * 4 ^ (K + 2) * (y : ℝ) / Real.log M ^ (K + 2) := by
      have heq : ∑ n ∈ Icc 1 y, muChi n = ∑ n ∈ Ioc 0 ⌊(y : ℝ)⌋₊, muCharCoeff χ0 n := by
        rw [Nat.floor_natCast]
        refine sum_congr (by ext n; simp; omega) fun _ _ => rfl
      rw [heq]
      refine (hb2 (y : ℝ) hy2).trans ?_
      have hl := hlog_half hy hy2
      have hpow : (Real.log M / 4) ^ (K + 2) ≤ Real.log y ^ (K + 2) :=
        pow_le_pow_left₀ (by positivity) hl _
      calc
        C2 * y / Real.log y ^ (K + 2)
          ≤ C0 * y / (Real.log M / 4) ^ (K + 2) := by
            exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
              (by positivity) hpow
        _ = C0 * 4 ^ (K + 2) * y / Real.log M ^ (K + 2) := by rw [div_pow]; field_simp
    have hharm : ∑ d ∈ Icc 1 D, (1 : ℝ) / d ≤ 2 * Real.log M := by
      have hh := harmonic_le_one_add_log D
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
      have hh' : ∑ d ∈ Icc 1 D, (1 : ℝ) / d ≤ 1 + Real.log D := by
        simpa only [one_div] using hh
      have hDleM : (D : ℝ) ≤ M := by
        have hsqrtM : Real.sqrt M ≤ M := by
          rw [Real.sqrt_le_left hMpos'.le]; nlinarith
        exact hD_le.trans hsqrtM
      have h1 : Real.log D ≤ Real.log M := Real.log_le_log (by positivity) hDleM
      have h2 : (1 : ℝ) ≤ Real.log M := by
        have : Real.exp 1 ≤ 4 := by
          have := Real.exp_one_lt_d9; linarith
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (this.trans (by exact_mod_cast hM))
      linarith
    have hlogM1 : 1 ≤ Real.log M := by
      have : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (this.trans (by exact_mod_cast hM))
    rw [show H = muC * muChi from rfl, hyperbola_identity muC muChi M D hD2 (Nat.lt_succ_sqrt M)]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have hterm1 : ‖∑ d ∈ Icc 1 D, muC d * ∑ m ∈ Icc 1 (M / d), muChi m‖ ≤
        2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ d ∈ Icc 1 D, ‖muC d * ∑ m ∈ Icc 1 (M / d), muChi m‖
          ≤ ∑ d ∈ Icc 1 D, (C0 * 4 ^ (K + 2) * ((M / d : ℕ) : ℝ) / Real.log M ^ (K + 2)) := by
            refine sum_le_sum fun d hd => ?_
            rw [norm_mul]
            have hm1 : ‖muC d‖ ≤ 1 := by
              change ‖(moebius d : ℂ)‖ ≤ 1
              rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := d)
            exact (mul_le_of_le_one_left (norm_nonneg _) hm1).trans (hsum2 (M / d) (hdiv_ge d hd) (hdiv_two d hd))
        _ ≤ ∑ d ∈ Icc 1 D, (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (1 / (d : ℝ)) := by
            refine sum_le_sum fun d hd => ?_
            have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp hd).1
            have hdiv : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / d := Nat.cast_div_le
            calc
              C0 * 4 ^ (K + 2) * ((M / d : ℕ) : ℝ) / Real.log M ^ (K + 2)
                ≤ C0 * 4 ^ (K + 2) * ((M : ℝ) / d) / Real.log M ^ (K + 2) := by gcongr
              _ = (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (1 / (d : ℝ)) := by ring
        _ = (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * ∑ d ∈ Icc 1 D, (1 : ℝ) / d := by rw [← mul_sum]
        _ ≤ (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (2 * Real.log M) := by gcongr
        _ ≤ 2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K := by
            have hsq : Real.log M ≤ Real.log M ^ 2 := by nlinarith
            have h1 : Real.log M / Real.log M ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
            have heq : (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (2 * Real.log M) =
                (2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K) * (Real.log M / Real.log M ^ 2) := by
              rw [pow_add]; ring
            rw [heq]
            exact mul_le_of_le_one_right (by positivity) h1
    have hterm2 : ‖∑ m ∈ Icc 1 D, muChi m * ∑ d ∈ Icc 1 (M / m), muC d‖ ≤
        2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ m ∈ Icc 1 D, ‖muChi m * ∑ d ∈ Icc 1 (M / m), muC d‖
          ≤ ∑ m ∈ Icc 1 D, (C0 * 4 ^ (K + 2) * ((M / m : ℕ) : ℝ) / Real.log M ^ (K + 2)) := by
            refine sum_le_sum fun m hm => ?_
            rw [norm_mul]
            have hm1 : ‖muChi m‖ ≤ 1 := muCharCoeff_norm_le χ0 m
            exact (mul_le_of_le_one_left (norm_nonneg _) hm1).trans (hsum1 (M / m) (hdiv_ge m hm) (hdiv_two m hm))
        _ ≤ ∑ m ∈ Icc 1 D, (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (1 / (m : ℝ)) := by
            refine sum_le_sum fun m hm => ?_
            have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp hm).1
            have hdiv : ((M / m : ℕ) : ℝ) ≤ (M : ℝ) / m := Nat.cast_div_le
            calc
              C0 * 4 ^ (K + 2) * ((M / m : ℕ) : ℝ) / Real.log M ^ (K + 2)
                ≤ C0 * 4 ^ (K + 2) * ((M : ℝ) / m) / Real.log M ^ (K + 2) := by gcongr
              _ = (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (1 / (m : ℝ)) := by ring
        _ = (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * ∑ m ∈ Icc 1 D, (1 : ℝ) / m := by rw [← mul_sum]
        _ ≤ (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (2 * Real.log M) := by gcongr
        _ ≤ 2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K := by
            have hsq : Real.log M ≤ Real.log M ^ 2 := by nlinarith
            have h1 : Real.log M / Real.log M ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
            have heq : (C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ (K + 2)) * (2 * Real.log M) =
                (2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K) * (Real.log M / Real.log M ^ 2) := by
              rw [pow_add]; ring
            rw [heq]
            exact mul_le_of_le_one_right (by positivity) h1
    have hterm3 : ‖(∑ d ∈ Icc 1 D, muC d) * (∑ m ∈ Icc 1 D, muChi m)‖ ≤
        C0 ^ 2 * (4 ^ (K + 2)) ^ 2 * (M : ℝ) / Real.log M ^ K := by
      rw [norm_mul]
      have hbD1 := hsum1 D hD_ge (by exact_mod_cast hD_pos)
      have hbD2 := hsum2 D hD_ge (by exact_mod_cast hD_pos)
      calc
        ‖∑ d ∈ Icc 1 D, muC d‖ * ‖∑ m ∈ Icc 1 D, muChi m‖
          ≤ (C0 * 4 ^ (K + 2) * D / Real.log M ^ (K + 2)) * (C0 * 4 ^ (K + 2) * D / Real.log M ^ (K + 2)) :=
            mul_le_mul hbD1 hbD2 (norm_nonneg _) (by positivity)
        _ = C0 ^ 2 * (4 ^ (K + 2)) ^ 2 * (D : ℝ) ^ 2 / Real.log M ^ (2 * K + 4) := by
            rw [div_mul_div_comm, ← pow_add, show K + 2 + (K + 2) = 2 * K + 4 by omega]; ring
        _ ≤ C0 ^ 2 * (4 ^ (K + 2)) ^ 2 * (M : ℝ) / Real.log M ^ K := by
            have hDsq : (D : ℝ) ^ 2 ≤ M := by exact_mod_cast (show D ^ 2 ≤ M by rw [sq]; exact hD2)
            have hpow : Real.log M ^ K ≤ Real.log M ^ (2 * K + 4) :=
              pow_le_pow_right₀ hlogM1 (by omega)
            exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow
    have hsum_le : 2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K +
        2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K +
        C0 ^ 2 * (4 ^ (K + 2)) ^ 2 * (M : ℝ) / Real.log M ^ K ≤
        ((4 * C0 + C0 ^ 2) * 16 ^ (K + 2)) * (M : ℝ) / Real.log M ^ K := by
      have h4le : (4 : ℝ) ^ (K + 2) ≤ 16 ^ (K + 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h4sq : ((4 : ℝ) ^ (K + 2)) ^ 2 = 16 ^ (K + 2) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4sq]
      have h1 : 2 * C0 * (4 : ℝ) ^ (K + 2) ≤ 2 * C0 * 16 ^ (K + 2) :=
        mul_le_mul_of_nonneg_left h4le (by positivity)
      have h2 : 4 * C0 * (4 : ℝ) ^ (K + 2) + C0 ^ 2 * 16 ^ (K + 2) ≤ (4 * C0 + C0 ^ 2) * 16 ^ (K + 2) := by
        linarith
      calc
        2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K +
            2 * C0 * 4 ^ (K + 2) * (M : ℝ) / Real.log M ^ K +
            C0 ^ 2 * 16 ^ (K + 2) * (M : ℝ) / Real.log M ^ K
          = (4 * C0 * 4 ^ (K + 2) + C0 ^ 2 * 16 ^ (K + 2)) * (M : ℝ) / Real.log M ^ K := by ring
        _ ≤ ((4 * C0 + C0 ^ 2) * 16 ^ (K + 2)) * (M : ℝ) / Real.log M ^ K := by gcongr
    exact (add_le_add (add_le_add hterm1 hterm2) hterm3).trans hsum_le
  -- Combine gAF and H via conv_sum_eq
  obtain ⟨CH, hCH, hbH⟩ := hH_saving (J + 1)
  let G0 : ℝ := ∑' d, ‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)
  have hG0 : 0 ≤ G0 := tsum_nonneg fun _ => by positivity
  let Ctot : ℝ := (CH * 8 ^ (J + 1) + 2) * (G0 + 1)
  filter_upwards [eventually_gt_atTop 1, log_large (max (2 * Ctot) 8),
    power_saving (by norm_num : (15 / 16 : ℝ) < 1) (4 * (G0 + 1) + 4) 1 J,
    power_saving (by norm_num : (1 / 2 : ℝ) < 1) 4 1 J,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (eventually_ge_atTop (4 : ℝ))]
    with X hx hl hsave15 hsave12 hX4
  intro N hNX
  have hx0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos hx
  have hlogX8 : 8 ≤ Real.log X := (le_max_right _ _).trans hl
  have hlogX1 : 1 ≤ Real.log X := by linarith
  have hroot_eq : ((∑ n ∈ Icc 1 N, rootMu a b 1 n : ℝ) : ℂ) = ∑ n ∈ Icc 1 N, fAF n := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    simp [rootMu, fAF]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hroot_eq, ← hf_eq, conv_sum_eq gAF H N]
  rcases le_total (N : ℝ) (X ^ (1 / 2 : ℝ)) with hsmall | hbig
  · have htriv : ‖∑ d ∈ Icc 1 N, gAF d * ∑ m ∈ Icc 1 (N / d), H m‖ ≤ (N : ℝ) * (1 + Real.log X) := by
      rw [← conv_sum_eq gAF H N, hf_eq]
      refine (norm_sum_le _ _).trans ?_
      have hle : ∑ n ∈ Icc 1 N, ‖fAF n‖ ≤ ∑ n ∈ Icc 1 N, tau n := by
        refine sum_le_sum fun n _ => ?_
        have := rootMu_bound ha hb hab 1 n
        rw [rootMu, ite_eq_left (Nat.coprime_one_right n)] at this
        simpa [fAF, Complex.norm_real] using this
      refine hle.trans ?_
      have htau_sum : ∑ n ∈ Icc 1 N, tau n ≤ (N : ℝ) * (1 + Real.log N) := by
        calc
          ∑ n ∈ Icc 1 N, tau n
            = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N with d ∣ n, (1 : ℝ) := by
              refine sum_congr rfl fun n hn => ?_
              have hd : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
                ext d
                exact ⟨fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by have := (mem_Icc.mp hn).1; omega⟩,
                  fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
                    (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors h)).trans (mem_Icc.mp hn).2⟩,
                    Nat.dvd_of_mem_divisors h⟩⟩
              simp [hd, tau]
          _ = ∑ d ∈ Icc 1 N, (((Icc 1 N).filter fun n => d ∣ n).card : ℝ) := by
              simp_rw [sum_filter]; rw [sum_comm]; simp
          _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) / d := by
              refine sum_le_sum fun d hd => ?_
              have hd0 : 0 < d := (mem_Icc.mp hd).1
              have hc : ((Icc 1 N).filter fun n => d ∣ n).card ≤ N / d := by
                have hcard_eq : (Icc 1 (N / d)).card = N / d := by simp
                rw [← hcard_eq]
                refine card_le_card_of_injOn (fun n => n / d) (fun n hn => ?_) (fun x hx y hy he => ?_)
                · obtain ⟨hn1, hdn⟩ := mem_filter.mp hn
                  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn1).1 hdn) hd0,
                    Nat.div_le_div_right (mem_Icc.mp hn1).2⟩
                · have hx' := Nat.mul_div_cancel' (mem_filter.mp hx).2
                  have hy' := Nat.mul_div_cancel' (mem_filter.mp hy).2
                  change x / d = y / d at he
                  rw [← hx', ← hy', he]
              exact (Nat.cast_le.mpr hc).trans Nat.cast_div_le
          _ = (N : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / d := by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ ≤ (N : ℝ) * (1 + Real.log N) := by
              have hh := harmonic_le_one_add_log N
              simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
              have hh' : ∑ d ∈ Icc 1 N, (1 : ℝ) / d ≤ 1 + Real.log N := by simpa only [one_div] using hh
              exact mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg N)
      rcases N.eq_zero_or_pos with rfl | hNpos
      · simp
      exact htau_sum.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hNpos) hNX) 1 |> fun h => by linarith)
        (Nat.cast_nonneg N))
    refine htriv.trans ?_
    have h1 : (N : ℝ) * (1 + Real.log X) ≤ 4 * Real.log X ^ 1 * X ^ (1 / 2 : ℝ) := by
      rw [pow_one]
      have : 1 + Real.log X ≤ 4 * Real.log X := by linarith
      nlinarith [Real.rpow_nonneg hx0.le (1 / 2 : ℝ)]
    exact h1.trans hsave12
  · have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := by omega
      subst hN0; simp at hbig
      linarith [Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)]
    let D0 : ℕ := ⌊X ^ (1 / 4 : ℝ)⌋₊
    have hD0_le : (D0 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hsplit : Icc 1 N = (Icc 1 N).filter (fun d => d ≤ D0) ∪ (Icc 1 N).filter (fun d => ¬ d ≤ D0) := by
      ext d; simp; omega
    have hdisj_D0 : Disjoint ((Icc 1 N).filter (fun d => d ≤ D0)) ((Icc 1 N).filter (fun d => ¬ d ≤ D0)) := by
      rw [disjoint_left]; intro d h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [hsplit, sum_union hdisj_D0]
    refine (norm_add_le _ _).trans ?_
    have hlow : ‖∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D0), gAF d * ∑ m ∈ Icc 1 (N / d), H m‖ ≤
        X / Real.log X ^ J / 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (d : ℕ) (hd : d ∈ (Icc 1 N).filter (fun d => d ≤ D0)) :
          ‖gAF d * ∑ m ∈ Icc 1 (N / d), H m‖ ≤
            (‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) * (CH * 8 ^ (J + 1) * X / Real.log X ^ (J + 1)) := by
        obtain ⟨hdI, hdD⟩ := mem_filter.mp hd
        have hd1 : 1 ≤ d := (mem_Icc.mp hdI).1
        have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        have hd_le_X14 : (d : ℝ) ≤ X ^ (1 / 4 : ℝ) := (Nat.cast_le.mpr hdD).trans hD0_le
        have hNd_ge : X ^ (1 / 4 : ℝ) / 2 ≤ ((N / d : ℕ) : ℝ) := by
          have h1 : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
            have := Nat.lt_mul_div_succ N hd1
            have : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast this
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hd0]
            linarith
          have h2 : X ^ (1 / 4 : ℝ) ≤ (N : ℝ) / d := by
            rw [le_div_iff₀ hd0]
            calc
              X ^ (1 / 4 : ℝ) * d ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by gcongr
              _ = X ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
              _ ≤ N := hbig
          linarith
        have hNd4 : 4 ≤ N / d := by
          have h2 : (4 : ℝ) ≤ (N : ℝ) / d := by
            refine hX4.trans ?_
            rw [le_div_iff₀ hd0]
            calc
              X ^ (1 / 4 : ℝ) * d ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by gcongr
              _ = X ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
              _ ≤ N := hbig
          exact (Nat.le_div_iff_mul_le hd1).mpr (by exact_mod_cast (le_div_iff₀ hd0).mp h2)
        have hlog_ge : Real.log X / 8 ≤ Real.log (N / d : ℕ) := by
          have h1 : Real.log (X ^ (1 / 4 : ℝ) / 2) ≤ Real.log (N / d : ℕ) :=
            Real.log_le_log (by positivity) hNd_ge
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx0] at h1
          have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          linarith
        have hHb := hbH (N / d) hNd4
        rw [norm_mul]
        have hd_rpow : (d : ℝ) ^ (3 / 4 : ℝ) ≤ (d : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (d : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hd1) (by norm_num)
        have hNd_le : ((N / d : ℕ) : ℝ) ≤ X / (d : ℝ) ^ (3 / 4 : ℝ) :=
          Nat.cast_div_le.trans ((div_le_div_of_nonneg_right hNX hd0.le).trans
            (div_le_div_of_nonneg_left hx0.le (by positivity) hd_rpow))
        have hlog_pow : (Real.log X / 8) ^ (J + 1) ≤ Real.log (N / d : ℕ) ^ (J + 1) :=
          pow_le_pow_left₀ (by positivity) hlog_ge _
        calc
          ‖gAF d‖ * ‖∑ m ∈ Icc 1 (N / d), H m‖
            ≤ ‖gAF d‖ * (CH * ((N / d : ℕ) : ℝ) / Real.log (N / d : ℕ) ^ (J + 1)) :=
              mul_le_mul_of_nonneg_left hHb (norm_nonneg _)
          _ ≤ ‖gAF d‖ * (CH * (X / (d : ℝ) ^ (3 / 4 : ℝ)) / (Real.log X / 8) ^ (J + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_pow
          _ = (‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) * (CH * 8 ^ (J + 1) * X / Real.log X ^ (J + 1)) := by
              rw [div_pow]; field_simp
      calc
        ∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D0), ‖gAF d * ∑ m ∈ Icc 1 (N / d), H m‖
          ≤ ∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D0),
              (‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) * (CH * 8 ^ (J + 1) * X / Real.log X ^ (J + 1)) :=
            sum_le_sum hterm
        _ = (∑ d ∈ (Icc 1 N).filter (fun d => d ≤ D0), ‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) *
              (CH * 8 ^ (J + 1) * X / Real.log X ^ (J + 1)) := by rw [← sum_mul]
        _ ≤ G0 * (CH * 8 ^ (J + 1) * X / Real.log X ^ (J + 1)) := by
            exact mul_le_mul_of_nonneg_right (hg_summable.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
        _ ≤ X / Real.log X ^ J / 2 := by
            have hC : 2 * (G0 * (CH * 8 ^ (J + 1))) ≤ Real.log X := by
              have h1 : 2 * Ctot ≤ Real.log X := (le_max_left _ _).trans hl
              dsimp only [Ctot] at h1
              nlinarith [mul_nonneg hCH.le (by positivity : (0 : ℝ) ≤ 8 ^ (J + 1))]
            have hle_ratio : G0 * (CH * 8 ^ (J + 1)) / Real.log X ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hlogX (by norm_num)]; linarith
            have heq : G0 * (CH * 8 ^ (J + 1) * X / Real.log X ^ (J + 1)) =
                (G0 * (CH * 8 ^ (J + 1)) / Real.log X) * (X / Real.log X ^ J) := by
              rw [pow_succ]; ring
            rw [heq]
            calc
              (G0 * (CH * 8 ^ (J + 1)) / Real.log X) * (X / Real.log X ^ J)
                ≤ (1 / 2) * (X / Real.log X ^ J) := mul_le_mul_of_nonneg_right hle_ratio (by positivity)
              _ = X / Real.log X ^ J / 2 := by ring
    have hhigh : ‖∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D0), gAF d * ∑ m ∈ Icc 1 (N / d), H m‖ ≤
        X / Real.log X ^ J / 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hH_triv (M : ℕ) (hMle : M ≤ N) : ‖∑ m ∈ Icc 1 M, H m‖ ≤ (M : ℝ) * (1 + Real.log X) := by
        refine (norm_sum_le _ _).trans ?_
        have hle : ∑ m ∈ Icc 1 M, ‖H m‖ ≤ ∑ m ∈ Icc 1 M, tau m := by
          refine sum_le_sum fun m _ => ?_
          dsimp only [H]
          rw [ArithmeticFunction.mul_apply]
          refine (norm_sum_le _ _).trans ?_
          calc
            ∑ p ∈ m.divisorsAntidiagonal, ‖muC p.1 * muChi p.2‖
              ≤ ∑ _p ∈ m.divisorsAntidiagonal, (1 : ℝ) := by
                refine sum_le_sum fun p _ => ?_
                rw [norm_mul]
                have hmu1 : ‖muC p.1‖ ≤ 1 := by
                  change ‖(moebius p.1 : ℂ)‖ ≤ 1
                  rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one (n := p.1)
                exact (mul_le_mul hmu1 (muCharCoeff_norm_le χ0 p.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            _ = tau m := by
                rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ)), sum_const, nsmul_eq_mul, mul_one]; rfl
        refine hle.trans ?_
        have htau_sum : ∑ m ∈ Icc 1 M, tau m ≤ (M : ℝ) * (1 + Real.log M) := by
          calc
            ∑ m ∈ Icc 1 M, tau m
              = ∑ m ∈ Icc 1 M, ∑ k ∈ Icc 1 M with k ∣ m, (1 : ℝ) := by
                refine sum_congr rfl fun m hm => ?_
                have hd : (Icc 1 M).filter (fun k => k ∣ m) = m.divisors := by
                  ext k
                  exact ⟨fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by have := (mem_Icc.mp hm).1; omega⟩,
                    fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
                      (Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.dvd_of_mem_divisors h)).trans (mem_Icc.mp hm).2⟩,
                      Nat.dvd_of_mem_divisors h⟩⟩
                simp [hd, tau]
            _ = ∑ k ∈ Icc 1 M, (((Icc 1 M).filter fun m => k ∣ m).card : ℝ) := by
                simp_rw [sum_filter]; rw [sum_comm]; simp
            _ ≤ ∑ k ∈ Icc 1 M, (M : ℝ) / k := by
                refine sum_le_sum fun k hk => ?_
                have hk0 : 0 < k := (mem_Icc.mp hk).1
                have hc : ((Icc 1 M).filter fun m => k ∣ m).card ≤ M / k := by
                  have hcard_eq : (Icc 1 (M / k)).card = M / k := by simp
                  rw [← hcard_eq]
                  refine card_le_card_of_injOn (fun m => m / k) (fun m hm => ?_) (fun x hx y hy he => ?_)
                  · obtain ⟨hm1, hkm⟩ := mem_filter.mp hm
                    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hm1).1 hkm) hk0,
                      Nat.div_le_div_right (mem_Icc.mp hm1).2⟩
                  · have hx' := Nat.mul_div_cancel' (mem_filter.mp hx).2
                    have hy' := Nat.mul_div_cancel' (mem_filter.mp hy).2
                    change x / k = y / k at he
                    rw [← hx', ← hy', he]
                exact (Nat.cast_le.mpr hc).trans Nat.cast_div_le
            _ = (M : ℝ) * ∑ k ∈ Icc 1 M, (1 : ℝ) / k := by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
            _ ≤ (M : ℝ) * (1 + Real.log M) := by
                have hh := harmonic_le_one_add_log M
                simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
                have hh' : ∑ k ∈ Icc 1 M, (1 : ℝ) / k ≤ 1 + Real.log M := by simpa only [one_div] using hh
                exact mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg M)
        rcases M.eq_zero_or_pos with rfl | hMpos
        · simp
        exact htau_sum.trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hMpos) ((Nat.cast_le.mpr hMle).trans hNX)) 1 |> fun h => by linarith)
          (Nat.cast_nonneg M))
      have hterm (d : ℕ) (hd : d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D0)) :
          ‖gAF d * ∑ m ∈ Icc 1 (N / d), H m‖ ≤
            (‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) * (X ^ (15 / 16 : ℝ) * (1 + Real.log X)) := by
        obtain ⟨hdI, hdgt⟩ := mem_filter.mp hd
        have hd1 : 1 ≤ d := (mem_Icc.mp hdI).1
        have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        have hd_gt : X ^ (1 / 4 : ℝ) < (d : ℝ) := by
          have : D0 < d := lt_of_not_ge hdgt
          exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast this)
        have hd14 : X ^ (1 / 16 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hd_gt.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [← Real.rpow_mul hx0.le, show (1 / 4 : ℝ) * (1 / 4) = 1 / 16 by norm_num] at h1
        have hdiv : ((N / d : ℕ) : ℝ) ≤ X ^ (15 / 16 : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ) := by
          have h1 : ((N / d : ℕ) : ℝ) ≤ X / d := Nat.cast_div_le.trans (div_le_div_of_nonneg_right hNX hd0.le)
          refine h1.trans ?_
          have hd_split : (d : ℝ) = (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hd0]; norm_num
          have hX_split : X = X ^ (1 / 16 : ℝ) * X ^ (15 / 16 : ℝ) := by
            rw [← Real.rpow_add hx0]; norm_num
          conv_lhs => rw [hd_split, hX_split]
          rw [mul_div_mul_comm]
          have hle1 : X ^ (1 / 16 : ℝ) / (d : ℝ) ^ (1 / 4 : ℝ) ≤ 1 :=
            (div_le_one (by positivity)).mpr hd14
          exact mul_le_of_le_one_left (by positivity) hle1
        rw [norm_mul]
        calc
          ‖gAF d‖ * ‖∑ m ∈ Icc 1 (N / d), H m‖
            ≤ ‖gAF d‖ * (((N / d : ℕ) : ℝ) * (1 + Real.log X)) :=
              mul_le_mul_of_nonneg_left (hH_triv (N / d) (Nat.div_le_self N d)) (norm_nonneg _)
          _ ≤ ‖gAF d‖ * ((X ^ (15 / 16 : ℝ) / (d : ℝ) ^ (3 / 4 : ℝ)) * (1 + Real.log X)) := by gcongr
          _ = (‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) * (X ^ (15 / 16 : ℝ) * (1 + Real.log X)) := by ring
      calc
        ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D0), ‖gAF d * ∑ m ∈ Icc 1 (N / d), H m‖
          ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D0),
              (‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) * (X ^ (15 / 16 : ℝ) * (1 + Real.log X)) :=
            sum_le_sum hterm
        _ = (∑ d ∈ (Icc 1 N).filter (fun d => ¬ d ≤ D0), ‖gAF d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) *
              (X ^ (15 / 16 : ℝ) * (1 + Real.log X)) := by rw [← sum_mul]
        _ ≤ G0 * (X ^ (15 / 16 : ℝ) * (1 + Real.log X)) := by
            exact mul_le_mul_of_nonneg_right (hg_summable.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
        _ ≤ (4 * (G0 + 1) + 4) * Real.log X ^ 1 * X ^ (15 / 16 : ℝ) / 2 := by
            rw [pow_one]
            have h1 : 1 + Real.log X ≤ 2 * Real.log X := by linarith
            have h2 : G0 * (X ^ (15 / 16 : ℝ) * (1 + Real.log X)) ≤ G0 * (X ^ (15 / 16 : ℝ) * (2 * Real.log X)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hG0
            have h3 : 2 * G0 ≤ (4 * (G0 + 1) + 4) / 2 := by linarith
            calc
              G0 * (X ^ (15 / 16 : ℝ) * (1 + Real.log X))
                ≤ (2 * G0) * (Real.log X * X ^ (15 / 16 : ℝ)) := by linarith
              _ ≤ ((4 * (G0 + 1) + 4) / 2) * (Real.log X * X ^ (15 / 16 : ℝ)) :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
              _ = _ := by ring
        _ ≤ X / Real.log X ^ J / 2 := by linarith only [hsave15]
    exact (add_le_add hlow hhigh).trans_eq (add_halves _)

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
