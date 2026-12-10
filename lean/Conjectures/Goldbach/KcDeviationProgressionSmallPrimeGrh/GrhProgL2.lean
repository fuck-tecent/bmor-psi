import Mathlib
import Conjectures.Goldbach.KcDeviationGridMeanSquare.GridMeanSquare
import Conjectures.Goldbach.KcDeviationSmallPrimeGrh.GrhShortIntervalL2A
import Conjectures.Goldbach.KcDeviationProgressionSmallPrimeGrh.WheelAndSing

/-!
# GRH Short-Interval Wheel L² Bound on Arithmetic Progressions (Piece 2)

For `D = d0 * Q` (`2 ∣ d0`, `Coprime d0 Q`, `Squarefree Q`, `D ≤ h / 4`), proves that for both
signs `∓` and every interval `I ⊆ (0, h]`,
  `∑_{n ∈ (N, 2N], n % d0 = r0} ((D / φ(D)) ∑_{t ∈ I, (t,D)=1} w(n ∓ t) - |I| SD_fn D n)^2`
  `≤ C * Q * (SD_fn d0 r0)^2 * N * h * (log (3 N))^2`.

Key cancellation: for each `b mod D` with `b % d0 = r0`, we split `t ∈ I` by `c = t % D ∈ GV_prog D b sgn`
and apply Cauchy-Schwarz over `c` (factor `|GV_prog D b sgn| = (φ(D)^2 / D) * SD_fn D b`).
The `(D / φ(D))^2` cancels `φ(D)^2` identically; discrete Parseval across `a = (b ∓ c) % D`
feeds into `KcDeviation.kc_deviation_grid_mean_square_under_grh` (Lemma 5) with modulus `D`,
and summing `SD_fn D b` over `b ≡ r0 (mod d0)` yields `Q * SD_fn d0 r0` with ZERO loss in `d0`
and ZERO `D / φ(D)` loss!
-/

namespace KcProgGrh

open Finset Real KcDev.SingularWheel KcDeviationSmallPrimeGrh
open scoped BigOperators Classical

noncomputable section

/-- Orthogonality of additive characters on `Finset.range D`. -/
lemma sum_range_eC_div_eq {D : ℕ} (hD : 0 < D) (m : ℤ) :
    ∑ r ∈ Finset.range D, eC ((m : ℝ) * (r : ℝ) / (D : ℝ)) =
      if (D : ℤ) ∣ m then (D : ℂ) else 0 := by
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  set ζ : ℂ := eC ((m : ℝ) / (D : ℝ))
  have hpow : ∀ r : ℕ, eC ((m : ℝ) * (r : ℝ) / (D : ℝ)) = ζ ^ r := by
    intro r
    dsimp [ζ]
    rw [← eC_nat_mul r]
    congr 1; ring
  simp_rw [hpow]
  by_cases hdvd : (D : ℤ) ∣ m
  · rw [if_pos hdvd]
    rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have : (((D : ℤ) * k : ℤ) : ℝ) / (D : ℝ) = (k : ℝ) := by
        push_cast; field_simp [hDR]
      rw [this, eC_int]
    simp [hζ1]
  · rw [if_neg hdvd]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp [ζ, eC] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hre : 2 * Real.pi * ((m : ℝ) / (D : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have hmul : (((2 * Real.pi * ((m : ℝ) / (D : ℝ)) : ℝ) : ℂ)) =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          apply mul_right_cancel₀ Complex.I_ne_zero
          simpa [mul_assoc, mul_comm, mul_left_comm] using hk
        exact Complex.ofReal_injective hmul
      have hdiv : (m : ℝ) / (D : ℝ) = (k : ℝ) := by
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith
      have hmeq : (m : ℝ) = (D : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hDR).mp hdiv; linarith
      have hmZ : m = (D : ℤ) * k := by exact_mod_cast hmeq
      exact hdvd ⟨k, hmZ⟩
    have hζD : ζ ^ D = 1 := by
      dsimp [ζ]
      rw [← eC_nat_mul D]
      have : (D : ℝ) * ((m : ℝ) / (D : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hDR
      rw [this, eC_int]
    have hgeom : (ζ - 1) * ∑ r ∈ Finset.range D, ζ ^ r = ζ ^ D - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hζD, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)

/-- Residue-class Fourier series `E_a(u) = ∑_{k ≡ a (D)} g(k) e^{-k/N} e(k u)`. -/
def resSeries (N : ℝ) (D a : ℕ) (g : ℕ → ℝ) (u : ℝ) : ℂ :=
  ∑' m : ℕ, (g (m * D + a) : ℂ) * Real.exp (-((m * D + a : ℕ) : ℝ) / N) *
    eC (((m * D + a : ℕ) : ℝ) * u)

/-- Full exponential series `D_0(x) = ∑_k g(k) e^{-k/N} e(k x)`. -/
def fullSeries (N : ℝ) (g : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, (g k : ℂ) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)

lemma summable_fullSeries {N : ℝ} (hN : 0 < N) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ k, |g k| ≤ B * ((k : ℝ) + 1)) (x : ℝ) :
    Summable (fun k : ℕ => (g k : ℂ) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)) := by
  have h1 := summable_exp_decay_complex hN (fun k => (g k : ℂ) * eC ((k : ℝ) * x)) (B := B)
    (fun k => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_eC, mul_one]; exact hg k)
  exact h1.congr fun k => by ring

lemma summable_resSeries {N : ℝ} (hN : 0 < N) {D a : ℕ} (hD : 0 < D) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ k, |g k| ≤ B * ((k : ℝ) + 1)) (u : ℝ) :
    Summable (fun m : ℕ => (g (m * D + a) : ℂ) * Real.exp (-((m * D + a : ℕ) : ℝ) / N) *
      eC (((m * D + a : ℕ) : ℝ) * u)) := by
  have hfull := summable_fullSeries hN hg u
  have hinj : Function.Injective (fun m : ℕ => m * D + a) := by
    intro m1 m2 h
    have : m1 * D = m2 * D := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_right hD this
  exact hfull.comp_injective hinj

/-- Character expansion `fullSeries N g (r/D + u) = ∑_{a < D} e(a r / D) * resSeries N D a g u`. -/
lemma fullSeries_eq_sum_resSeries {N : ℝ} (hN : 0 < N) {D : ℕ} (hD : 0 < D) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ k, |g k| ≤ B * ((k : ℝ) + 1)) (r : ℕ) (u : ℝ) :
    fullSeries N g ((r : ℝ) / (D : ℝ) + u) =
      ∑ a ∈ Finset.range D, eC (((a : ℝ) * (r : ℝ)) / (D : ℝ)) * resSeries N D a g u := by
  unfold fullSeries resSeries
  rw [tsum_nat_split_mod hD _ (summable_fullSeries hN hg _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have he : eC (((m * D + a : ℕ) : ℝ) * ((r : ℝ) / (D : ℝ) + u)) =
      eC (((a : ℝ) * (r : ℝ)) / (D : ℝ)) * eC (((m * D + a : ℕ) : ℝ) * u) := by
    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have harg : ((m * D + a : ℕ) : ℝ) * ((r : ℝ) / (D : ℝ) + u) =
        (((m * r : ℕ) : ℤ) : ℝ) + ((a : ℝ) * (r : ℝ) / (D : ℝ) + ((m * D + a : ℕ) : ℝ) * u) := by
      push_cast; field_simp [hDR]; ring
    rw [harg, eC_add, eC_int, one_mul, eC_add]
  rw [add_comm a (m * D), he]; ring

/-- Discrete Parseval identity across residue classes mod `D`. -/
lemma sum_norm_sq_resSeries {N : ℝ} (hN : 0 < N) {D : ℕ} (hD : 0 < D) {g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ k, |g k| ≤ B * ((k : ℝ) + 1)) (u : ℝ) :
    ∑ a ∈ Finset.range D, ‖resSeries N D a g u‖ ^ 2 =
      (1 / (D : ℝ)) * ∑ r ∈ Finset.range D, ‖fullSeries N g ((r : ℝ) / (D : ℝ) + u)‖ ^ 2 := by
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hC : ((∑ r ∈ Finset.range D, ‖fullSeries N g ((r : ℝ) / (D : ℝ) + u)‖ ^ 2 : ℝ) : ℂ) =
      (D : ℂ) * ((∑ a ∈ Finset.range D, ‖resSeries N D a g u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h1 : ∀ r ∈ Finset.range D,
        ((‖fullSeries N g ((r : ℝ) / (D : ℝ) + u)‖ : ℂ) ^ 2) =
        ∑ a ∈ Finset.range D, ∑ a' ∈ Finset.range D,
          resSeries N D a g u * starRingEnd ℂ (resSeries N D a' g u) *
            eC ((((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) * (r : ℝ) / (D : ℝ)) := by
      intro r _
      rw [← Complex.mul_conj', fullSeries_eq_sum_resSeries hN hD hg r u, map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_mul, ← eC_neg]
      have he : eC ((a : ℝ) * (r : ℝ) / (D : ℝ)) * eC (-((a' : ℝ) * (r : ℝ) / (D : ℝ))) =
          eC ((((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) * (r : ℝ) / (D : ℝ)) := by
        rw [← eC_add]; congr 1; push_cast; ring
      calc eC ((a : ℝ) * (r : ℝ) / (D : ℝ)) * resSeries N D a g u *
            (eC (-((a' : ℝ) * (r : ℝ) / (D : ℝ))) * starRingEnd ℂ (resSeries N D a' g u))
          = resSeries N D a g u * starRingEnd ℂ (resSeries N D a' g u) *
              (eC ((a : ℝ) * (r : ℝ) / (D : ℝ)) * eC (-((a' : ℝ) * (r : ℝ) / (D : ℝ)))) := by ring
        _ = _ := by rw [he]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ a' ∈ Finset.range D,
        (∑ r ∈ Finset.range D, resSeries N D a g u * starRingEnd ℂ (resSeries N D a' g u) *
          eC ((((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) * (r : ℝ) / (D : ℝ))) =
        if a' = a then (D : ℂ) * ((‖resSeries N D a g u‖ : ℂ) ^ 2) else 0 := by
      intro a' ha'
      rw [← Finset.mul_sum, sum_range_eC_div_eq hD ((a : ℤ) - (a' : ℤ))]
      have ha_lt := Finset.mem_range.mp ha
      have ha'_lt := Finset.mem_range.mp ha'
      have hiff : (D : ℤ) ∣ (a : ℤ) - (a' : ℤ) ↔ a' = a := by
        constructor
        · rintro ⟨k, hk⟩
          have hk0 : k = 0 := by nlinarith
          subst hk0; omega
        · rintro rfl; simp
      rw [if_congr hiff rfl rfl]
      split_ifs with h
      · subst h; rw [Complex.mul_conj']; ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range D) a, if_pos ha]
  have hR : ∑ r ∈ Finset.range D, ‖fullSeries N g ((r : ℝ) / (D : ℝ) + u)‖ ^ 2 =
      (D : ℝ) * ∑ a ∈ Finset.range D, ‖resSeries N D a g u‖ ^ 2 := by
    exact Complex.ofReal_injective (by simpa using hC)
  rw [hR]; field_simp [hDR]

/-- Continuous single-class Bessel inequality along `n ∈ NS_b` (`n % D = b`) and `t ∈ I`, `t % D = c`. -/
lemma single_class_bessel_le {N : ℝ} (hN : 0 < N) {D b c : ℕ} (hD : 0 < D) (hb : b < D) (hc : c < D)
    {g : ℕ → ℝ} {B : ℝ} (hg : ∀ k, |g k| ≤ B * ((k : ℝ) + 1))
    {x1 x2 : ℕ} (sgn : Bool) (NS_b : Finset ℕ)
    (hNS_mod : ∀ n ∈ NS_b, n % D = b)
    (hNS_ge : ∀ n ∈ NS_b, ∀ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), t ≤ n) :
    let a := if sgn then (b + D - c) % D else (b + c) % D
    let R := 1 / (2 * (D : ℝ))
    let Tc := (Finset.Ioc x1 x2).filter (fun t => t % D = c)
    let Kc : ℝ → ℂ := fun u => ∑ t ∈ Tc, eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u)
    ∑ n ∈ NS_b, (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
        Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 ≤
      (D : ℝ) * ∫ u in (-R)..R, ‖resSeries N D a g u * Kc u‖ ^ 2 := by
  intro a R Tc Kc
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  -- Reindex `n ∈ NS_b` by `q_n = n / D` and `t ∈ Tc` by `j = t / D`
  let carry : ℕ := if sgn then (if c ≤ b then 0 else 1) else (b + c) / D
  have ha_lt : a < D := by dsimp [a]; split_ifs <;> exact Nat.mod_lt _ hD
  -- Define shifted continuous function on `[0, 1]` via `θ ↦ resSeries N D a g (θ / D) * Kc (θ / D) * eC (- (b : ℝ) * θ / D)`
  let Ga : ℝ → ℂ := fun θ =>
    eC (-((a : ℝ) * θ / (D : ℝ))) * resSeries N D a g (θ / (D : ℝ))
  let Ha : ℝ → ℂ := fun θ =>
    eC ((if sgn then -((c : ℝ) * θ / (D : ℝ)) else (c : ℝ) * θ / (D : ℝ))) * Kc (θ / (D : ℝ))
  have hGa_eq : ∀ θ : ℝ, Ga θ = ∑' m : ℕ, ((g (m * D + a) : ℂ) *
      Real.exp (-((m * D + a : ℕ) : ℝ) / N)) * eC ((m : ℝ) * θ) := by
    intro θ
    dsimp [Ga, resSeries]
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have he : eC (-((a : ℝ) * θ / (D : ℝ))) * eC (((m * D + a : ℕ) : ℝ) * (θ / (D : ℝ))) =
        eC ((m : ℝ) * θ) := by
      rw [← eC_add]; congr 1; push_cast; field_simp [hDR]; ring
    calc eC (-((a : ℝ) * θ / (D : ℝ))) *
          ((g (m * D + a) : ℂ) * Real.exp (-((m * D + a : ℕ) : ℝ) / N) *
            eC (((m * D + a : ℕ) : ℝ) * (θ / (D : ℝ))))
        = (g (m * D + a) : ℂ) * Real.exp (-((m * D + a : ℕ) : ℝ) / N) *
            (eC (-((a : ℝ) * θ / (D : ℝ))) * eC (((m * D + a : ℕ) : ℝ) * (θ / (D : ℝ)))) := by ring
      _ = _ := by rw [he]
  have hHa_eq : ∀ θ : ℝ, Ha θ =
      ∑ j ∈ Tc.image (fun t => t / D), eC ((if sgn then (j : ℝ) else -(j : ℝ)) * θ) := by
    intro θ
    have hinj_t : Set.InjOn (fun t => t / D) ↑Tc := by
      intro t1 ht1 t2 ht2 heq
      have e1 := Nat.div_add_mod t1 D
      have e2 := Nat.div_add_mod t2 D
      rw [(Finset.mem_filter.mp ht1).2, (show t1 / D = t2 / D from heq)] at e1
      rw [(Finset.mem_filter.mp ht2).2] at e2; omega
    rw [Finset.sum_image hinj_t]
    dsimp [Ha, Kc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htc : t % D = c := (Finset.mem_filter.mp ht).2
    have hteq : (t : ℝ) = (t / D : ℕ) * (D : ℝ) + (c : ℝ) := by
      have e := Nat.div_add_mod t D; rw [htc] at e
      have : (D : ℝ) * (t / D : ℕ) + (c : ℝ) = (t : ℝ) := by exact_mod_cast e
      linarith
    rw [← eC_add]; congr 1
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hteq]; field_simp [hDR]; ring
    · rw [hteq]; field_simp [hDR]; ring
  have hGa_cont : Continuous Ga := by
    have hnorm : Summable (fun m : ℕ => |g (m * D + a)| * Real.exp (-((m * D + a : ℕ) : ℝ) / N)) := by
      have h1 := (summable_resSeries hN hD (a := a) hg 0).norm
      exact h1.congr fun m => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
    have hfun : Ga = fun θ => ∑' m : ℕ, ((g (m * D + a) : ℂ) *
        Real.exp (-((m * D + a : ℕ) : ℝ) / N)) * eC ((m : ℝ) * θ) := funext hGa_eq
    rw [hfun]
    refine continuous_tsum
      (fun m => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
      hnorm (fun m θ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
  have hHa_cont : Continuous Ha := by
    have hfun : Ha = fun θ => ∑ j ∈ Tc.image (fun t => t / D),
        eC ((if sgn then (j : ℝ) else -(j : ℝ)) * θ) := funext hHa_eq
    rw [hfun]
    exact continuous_sum_aux _ _ fun j _ => continuous_eC.comp (continuous_const.mul continuous_id)
  -- For each `n ∈ NS_b`, let `u_n := if sgn then n / D - carry else n / D + carry`.
  -- Check that `u_n` is injective on `NS_b` (Wait: for `sgn = true`, `n ≥ c` holds if `Tc` is nonempty!)
  by_cases hTc_emp : Tc = ∅
  · simp [hTc_emp]
    refine mul_nonneg (Nat.cast_nonneg D) ?_
    have hR0 : 0 ≤ R := by positivity
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hTc_emp
    have hq_inj : Set.InjOn (fun n => if sgn then n / D - carry else n / D + carry) ↑NS_b := by
      intro n1 hn1 n2 hn2 heq
      have h1_ge : c ≤ n1 := le_trans (by have := Nat.mod_le t0 D; rw [(Finset.mem_filter.mp ht0).2] at this; exact this)
        (hNS_ge n1 hn1 t0 ht0)
      have h2_ge : c ≤ n2 := le_trans (by have := Nat.mod_le t0 D; rw [(Finset.mem_filter.mp ht0).2] at this; exact this)
        (hNS_ge n2 hn2 t0 ht0)
      have hdiv_eq : n1 / D = n2 / D := by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq; exact Nat.add_right_cancel heq
        · simp only [↓reduceIte] at heq
          dsimp [carry] at heq
          split_ifs at heq with hcb
          · simpa using heq
          · have e1 := Nat.div_add_mod n1 D; rw [hNS_mod n1 hn1] at e1
            have e2 := Nat.div_add_mod n2 D; rw [hNS_mod n2 hn2] at e2
            have h1_pos : 1 ≤ n1 / D := by
              by_contra h0; have hzero : n1 / D = 0 := Nat.eq_zero_of_not_pos (by omega)
              rw [hzero, mul_zero, zero_add] at e1; omega
            have h2_pos : 1 ≤ n2 / D := by
              by_contra h0; have hzero : n2 / D = 0 := Nat.eq_zero_of_not_pos (by omega)
              rw [hzero, mul_zero, zero_add] at e2; omega
            omega
      have e1 := Nat.div_add_mod n1 D; rw [hNS_mod n1 hn1, hdiv_eq] at e1
      have e2 := Nat.div_add_mod n2 D; rw [hNS_mod n2 hn2] at e2; omega
    let S_u := NS_b.image (fun n => if sgn then n / D - carry else n / D + carry)
    -- Apply `bessel_unit_interval` to `Ga * Ha` on `S_u`
    have hbess := bessel_unit_interval (fun θ => Ga θ * Ha θ) (hGa_cont.mul hHa_cont) S_u
    -- Show each Fourier coefficient at `u_n` equals the convolution sum over `t ∈ Tc`
    have hcoeff : ∀ n ∈ NS_b,
        ∫ θ in (0 : ℝ)..1, (Ga θ * Ha θ) * eC (-(((if sgn then n / D - carry else n / D + carry : ℕ) : ℝ)) * θ) =
        ((∑ t ∈ Tc, g (if sgn then n - t else n + t) *
          Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N) : ℝ) : ℂ) := by
      intro n hn
      set u_n := if sgn then n / D - carry else n / D + carry
      have hterm_eq : ∀ θ : ℝ, (Ga θ * Ha θ) * eC (-((u_n : ℝ)) * θ) =
          ∑ j ∈ Tc.image (fun t => t / D),
            Ga θ * eC (((if sgn then (j : ℝ) else -(j : ℝ)) - (u_n : ℝ)) * θ) := by
        intro θ
        rw [hHa_eq θ, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← eC_add]; congr 2; ring
      rw [intervalIntegral.integral_congr (fun θ _ => hterm_eq θ)]
      rw [intervalIntegral_finset_sum_aux (Tc.image (fun t => t / D))
        (fun j θ => Ga θ * eC (((if sgn then (j : ℝ) else -(j : ℝ)) - (u_n : ℝ)) * θ))
        (fun j _ => (hGa_cont.mul (continuous_eC.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
      have hinj_t : Set.InjOn (fun t => t / D) ↑Tc := by
        intro t1 ht1 t2 ht2 heq
        have e1 := Nat.div_add_mod t1 D; rw [(Finset.mem_filter.mp ht1).2, (show t1 / D = t2 / D from heq)] at e1
        have e2 := Nat.div_add_mod t2 D; rw [(Finset.mem_filter.mp ht2).2] at e2; omega
      rw [Finset.sum_image hinj_t]
      push_cast
      refine Finset.sum_congr rfl fun t ht => ?_
      have htn : t ≤ n := hNS_ge n hn t ht
      have htc : t % D = c := (Finset.mem_filter.mp ht).2
      have hnb : n % D = b := hNS_mod n hn
      -- Express `if sgn then n - t else n + t` as `m0 * D + a` where `m0 = if sgn then u_n - t/D else u_n + t/D`
      let m0 : ℕ := if sgn then u_n - t / D else u_n + t / D
      have hm0_eq : (if sgn then n - t else n + t) = m0 * D + a := by
        have en := Nat.div_add_mod n D; rw [hnb] at en
        have et := Nat.div_add_mod t D; rw [htc] at et
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at a carry u_n m0 ⊢
          have ebc := Nat.div_add_mod (b + c) D
          have h1 : n + t = D * (n / D) + D * (t / D) + (b + c) := by omega
          rw [← ebc] at h1
          dsimp [m0, u_n, carry, a]
          have : (n / D + (b + c) / D + t / D) * D + (b + c) % D =
              D * (n / D) + D * (t / D) + (D * ((b + c) / D) + (b + c) % D) := by ring
          omega
        · simp only [↓reduceIte] at a carry u_n m0 ⊢
          by_cases hcb : c ≤ b
          · have hcar0 : carry = 0 := by dsimp [carry]; rw [if_pos hcb]
            have ha_eq : a = b - c := by
              dsimp [a]
              have : b + D - c = (b - c) + D := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hjt : t / D ≤ n / D := by
              have : (t / D) * D ≤ n := by rw [mul_comm]; omega
              exact (Nat.le_div_iff_mul_le hD).mpr this
            dsimp [m0, u_n]; rw [hcar0, Nat.sub_zero, ha_eq]
            have hmul : (n / D - t / D) * D + (t / D) * D = D * (n / D) := by
              rw [← add_mul, Nat.sub_add_cancel hjt, mul_comm]
            have hmul2 : D * (t / D) = (t / D) * D := mul_comm _ _
            omega
          · have hcar1 : carry = 1 := by dsimp [carry]; rw [if_neg hcb]
            have ha_eq : a = b + D - c := by dsimp [a]; exact Nat.mod_eq_of_lt (by omega)
            have hjt1 : 1 + t / D ≤ n / D := by
              by_contra hlt
              have hle : n / D ≤ t / D := by omega
              have : D * (n / D) ≤ D * (t / D) := Nat.mul_le_mul_left D hle
              omega
            dsimp [m0, u_n]; rw [hcar1, ha_eq]
            have hmul : (n / D - 1 - t / D) * D + D + (t / D) * D = D * (n / D) := by
              have h1 : (n / D - 1 - t / D) * D + (1 + t / D) * D = (n / D) * D := by
                rw [← add_mul, Nat.sub_sub, Nat.sub_add_cancel hjt1]
              rw [add_mul, one_mul, mul_comm (n / D) D] at h1; omega
            have hmul2 : D * (t / D) = (t / D) * D := mul_comm _ _
            omega
      have harg_int : ((if sgn then ((t / D : ℕ) : ℝ) else -((t / D : ℕ) : ℝ)) - (u_n : ℝ)) = -((m0 : ℕ) : ℝ) := by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at m0 ⊢; dsimp [m0]; push_cast; ring
        · simp only [↓reduceIte] at m0 ⊢
          have hle : t / D ≤ u_n := by
            have en := Nat.div_add_mod n D; rw [hnb] at en
            have et := Nat.div_add_mod t D; rw [htc] at et
            dsimp [u_n, carry]
            split_ifs with hcb
            · rw [Nat.sub_zero]
              have : (t / D) * D ≤ n := by rw [mul_comm]; omega
              exact (Nat.le_div_iff_mul_le hD).mpr this
            · by_contra hlt
              have hle' : n / D ≤ t / D := by omega
              have : D * (n / D) ≤ D * (t / D) := Nat.mul_le_mul_left D hle'
              omega
          dsimp [m0]; rw [Nat.cast_sub hle]; ring
      rw [harg_int]
      -- Now evaluate `∫ θ in 0..1, Ga θ * eC (-(m0 : ℝ) * θ)` by exchanging integral and `tsum`
      let coeff : ℕ → ℂ := fun m => (g (m * D + a) : ℂ) * Real.exp (-((m * D + a : ℕ) : ℝ) / N)
      have hGa_int : ∫ θ in (0 : ℝ)..1, Ga θ * eC (-((m0 : ℕ) : ℝ) * θ) = coeff m0 := by
        have hrew : ∀ θ : ℝ, Ga θ * eC (-((m0 : ℕ) : ℝ) * θ) =
            ∑' m : ℕ, coeff m * eC ((((m : ℤ) - (m0 : ℤ) : ℤ) : ℝ) * θ) := by
          intro θ
          rw [hGa_eq θ, ← tsum_mul_right]
          refine tsum_congr fun m => ?_
          dsimp [coeff]; rw [mul_assoc, ← eC_add]; congr 2; push_cast; ring
        rw [intervalIntegral.integral_congr (fun θ _ => hrew θ)]
        have hbound : Summable (fun m : ℕ => ‖coeff m‖) := by
          have h1 := (summable_resSeries hN hD (a := a) hg 0).norm
          exact h1.congr fun m => by dsimp [coeff]; rw [norm_mul, norm_eC, mul_one]
        have hint_tsum : ∫ θ in (0 : ℝ)..1,
              (∑' m : ℕ, coeff m * eC ((((m : ℤ) - (m0 : ℤ) : ℤ) : ℝ) * θ)) =
            ∑' m : ℕ, ∫ θ in (0 : ℝ)..1, coeff m * eC ((((m : ℤ) - (m0 : ℤ) : ℤ) : ℝ) * θ) := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          simp_rw [intervalIntegral.integral_of_le zero_le_one]
          rw [MeasureTheory.integral_tsum_of_summable_integral_norm]
          · intro m
            exact (continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
          · refine hbound.congr fun m => ?_
            symm
            have hnm : ∀ θ : ℝ, ‖coeff m * eC ((((m : ℤ) - (m0 : ℤ) : ℤ) : ℝ) * θ)‖ = ‖coeff m‖ := by
              intro θ; rw [norm_mul, norm_eC, mul_one]
            simp_rw [hnm]
            simp [MeasureTheory.setIntegral_const, Real.volume_Ioc]
        rw [hint_tsum]
        have hterm_int : ∀ m : ℕ,
            ∫ θ in (0 : ℝ)..1, coeff m * eC ((((m : ℤ) - (m0 : ℤ) : ℤ) : ℝ) * θ) =
            if m = m0 then coeff m0 else 0 := by
          intro m
          rw [intervalIntegral.integral_const_mul, integral_eC_int ((m : ℤ) - (m0 : ℤ))]
          by_cases h : m = m0
          · subst h; simp
          · have hne : (m : ℤ) - (m0 : ℤ) ≠ 0 := by omega
            rw [if_neg hne, if_neg h, mul_zero]
        simp_rw [hterm_int, tsum_ite_eq]
      rw [hGa_int]
      dsimp [coeff]
      rw [Complex.ofReal_exp]
      congr 1
      · rw [hm0_eq]
      · congr 1
        have hcast : (((m0 * D + a : ℕ) : ℝ) : ℂ) =
            ((if sgn = true then ((n - t : ℕ) : ℝ) else (n : ℝ) + (t : ℝ) : ℝ) : ℂ) := by
          rw [← hm0_eq]; cases sgn <;> simp
        rw [Complex.ofReal_div, Complex.ofReal_neg, hcast]
    have hsum_eq : ∑ n ∈ NS_b, (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
          Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 =
        ∑ u ∈ S_u, ‖∫ θ in (0 : ℝ)..1, (Ga θ * Ha θ) * eC (-(u : ℝ) * θ)‖ ^ 2 := by
      dsimp [S_u]
      rw [Finset.sum_image hq_inj]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hcoeff n hn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    -- Change of variables `θ = D * u` on `[-1/2, 1/2]` = `[0, 1]` by 1-periodicity
    have hper : ∀ θ : ℝ, ‖Ga (θ + 1) * Ha (θ + 1)‖ ^ 2 = ‖Ga θ * Ha θ‖ ^ 2 := by
      intro θ
      have hG1 : Ga (θ + 1) = Ga θ := by
        rw [hGa_eq, hGa_eq]
        refine tsum_congr fun m => ?_
        have : (m : ℝ) * (θ + 1) = (m : ℝ) * θ + ((m : ℤ) : ℝ) := by push_cast; ring
        rw [this, eC_add, eC_int, mul_one]
      have hH1 : Ha (θ + 1) = Ha θ := by
        rw [hHa_eq, hHa_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have : -(j : ℝ) * (θ + 1) = -(j : ℝ) * θ + ((-(j : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [this, eC_add, eC_int, mul_one]
        · have : (j : ℝ) * (θ + 1) = (j : ℝ) * θ + ((j : ℤ) : ℝ) := by push_cast; ring
          rw [this, eC_add, eC_int, mul_one]
      rw [hG1, hH1]
    have hnorm_eq : ∀ θ : ℝ, ‖Ga θ * Ha θ‖ ^ 2 = ‖resSeries N D a g (θ / (D : ℝ)) * Kc (θ / (D : ℝ))‖ ^ 2 := by
      intro θ
      dsimp [Ga, Ha]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_eC, norm_eC, one_mul, one_mul]
    have hint_eq : ∫ θ in (0 : ℝ)..1, ‖Ga θ * Ha θ‖ ^ 2 =
        (D : ℝ) * ∫ u in (-R)..R, ‖resSeries N D a g u * Kc u‖ ^ 2 := by
      have hshift : ∫ θ in (0 : ℝ)..1, ‖Ga θ * Ha θ‖ ^ 2 = ∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), ‖Ga θ * Ha θ‖ ^ 2 := by
        have hper_fun : Function.Periodic (fun θ => ‖Ga θ * Ha θ‖ ^ 2) 1 := hper
        have h := hper_fun.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
        have h1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
        rw [h1, zero_add] at h
        exact h.symm
      rw [hshift]
      simp_rw [hnorm_eq]
      have hcomp' := intervalIntegral.integral_comp_div
        (fun u => ‖resSeries N D a g u * Kc u‖ ^ 2) (a := -(1 / 2 : ℝ)) (b := 1 / 2) (c := (D : ℝ))
      have hd1 : -(1 / 2 : ℝ) / (D : ℝ) = -R := by dsimp [R]; field_simp [hDR]
      have hd2 : (1 / 2 : ℝ) / (D : ℝ) = R := by dsimp [R]; field_simp [hDR]
      rw [hd1, hd2, smul_eq_mul] at hcomp'
      exact hcomp' hDR
    rw [hsum_eq, ← hint_eq]
    exact hbess

/-- Single-class geometric kernel decay: `‖∑_{t ∈ Ioc x1 x2, t % D = c} e(± t u)‖ ≤ min (h/D + 1) (1/(2 D |u|))`. -/
lemma norm_single_class_kernel_le {D c x1 x2 : ℕ} (hD : 0 < D) (hc : c < D)
    {sgn u : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hu0 : u ≠ 0) (huR : |u| ≤ 1 / (2 * (D : ℝ))) :
    ‖∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), eC (sgn * (t : ℝ) * u)‖ ≤
      1 / (2 * (D : ℝ) * |u|) := by
  -- Map `t ↦ t / D` onto a contiguous `Finset.Ico a0 b0`
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let Tc := (Finset.Ioc x1 x2).filter (fun t => t % D = c)
  let a0 := if x1 < c then 0 else (x1 - c) / D + 1
  let b0 := if x2 < c then 0 else (x2 - c) / D + 1
  have hbij : ∑ t ∈ Tc, eC (sgn * (t : ℝ) * u) =
      eC (sgn * (c : ℝ) * u) * ∑ j ∈ Finset.Ico a0 b0, eC ((j : ℝ) * (sgn * (D : ℝ) * u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t / D) ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htI, htc⟩
      rcases Finset.mem_Ioc.mp htI with ⟨ht1, ht2⟩
      have e := Nat.div_add_mod t D; rw [htc] at e
      have hc_le_t : c ≤ t := by omega
      have hdiv_eq : t / D = (t - c) / D := by
        have : t - c = (t / D) * D := by rw [mul_comm]; omega
        rw [this, Nat.mul_div_cancel _ hD]
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · dsimp [a0]
        split_ifs with h1
        · exact Nat.zero_le _
        · have hlt : x1 - c < t - c := by omega
          have hq : (x1 - c) / D < (t - c) / D := by
            have e1 := Nat.div_add_mod (x1 - c) D
            have e2 : D * ((t - c) / D) = t - c := by rw [← hdiv_eq]; omega
            by_contra hge
            have hle : (t - c) / D ≤ (x1 - c) / D := by omega
            have := Nat.mul_le_mul_left D hle
            omega
          omega
      · dsimp [b0]
        split_ifs with h2
        · omega
        · have hle : t - c ≤ x2 - c := by omega
          have := Nat.div_le_div_right (c := D) hle
          omega
    · intro t1 ht1 t2 ht2 heq
      have e1 := Nat.div_add_mod t1 D; rw [(Finset.mem_filter.mp ht1).2, (show t1 / D = t2 / D from heq)] at e1
      have e2 := Nat.div_add_mod t2 D; rw [(Finset.mem_filter.mp ht2).2] at e2; omega
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
      refine ⟨c + j * D, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · dsimp [a0] at hj1
        split_ifs at hj1 with h1
        · omega
        · have h1' : (x1 - c) / D + 1 ≤ j := hj1
          have h2 : ((x1 - c) / D + 1) * D ≤ j * D := Nat.mul_le_mul_right D h1'
          have h3 := Nat.lt_div_mul_add (a := x1 - c) hD
          rw [add_mul, one_mul] at h2; omega
      · dsimp [b0] at hj2
        split_ifs at hj2 with h2
        · omega
        · have h1 : j ≤ (x2 - c) / D := by omega
          have h2' : j * D ≤ ((x2 - c) / D) * D := Nat.mul_le_mul_right D h1
          have h3 := Nat.div_mul_le_self (x2 - c) D
          omega
      · rw [add_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
      · rw [add_comm, mul_comm j D, Nat.mul_add_div hD, Nat.div_eq_of_lt hc, add_zero]
    · intro t ht
      have htc : t % D = c := (Finset.mem_filter.mp ht).2
      have hteq : (t : ℝ) = (c : ℝ) + (t / D : ℕ) * (D : ℝ) := by
        have e := Nat.div_add_mod t D; rw [htc] at e
        have : (D : ℝ) * (t / D : ℕ) + (c : ℝ) = (t : ℝ) := by exact_mod_cast e
        linarith
      rw [← eC_add]; congr 1; rw [hteq]; ring
  rw [hbij, norm_mul, norm_eC, one_mul]
  have hy0 : sgn * (D : ℝ) * u ≠ 0 := by
    rcases hsgn with rfl | rfl <;> simp [hDpos.ne', hu0]
  have hy_abs : |sgn * (D : ℝ) * u| = (D : ℝ) * |u| := by
    rw [abs_mul, abs_mul, abs_of_pos hDpos]
    rcases hsgn with rfl | rfl <;> simp
  have hy_half : |sgn * (D : ℝ) * u| ≤ 1 / 2 := by
    rw [hy_abs]
    have h1 := mul_le_mul_of_nonneg_left huR hDpos.le
    rw [show (D : ℝ) * (1 / (2 * (D : ℝ))) = 1 / 2 by field_simp [hDpos.ne']] at h1
    exact h1
  have hgeo := norm_sum_Ico_eC_le (a := a0) (c := b0) hy0 hy_half
  rw [hy_abs] at hgeo
  simpa [mul_assoc] using hgeo

/-- Count of `t ∈ Ioc x1 x2` with `t % D = c` is within `1` of `(x2 - x1) / D`. -/
lemma card_Ioc_mod_diff_le {D c x1 x2 : ℕ} (hD : 0 < D) (hc : c < D) (hx : x1 ≤ x2) :
    |((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) -
        ((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ)| ≤ 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  haveI : NeZero D := ⟨hD.ne'⟩
  have hI : Finset.Ioc x1 x2 = Finset.Ico (x1 + 1) ((x1 + 1) + (x2 - x1)) := by
    ext t; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hfilt : (Finset.Ioc x1 x2).filter (fun t => t % D = c) =
      (Finset.Ico (x1 + 1) ((x1 + 1) + (x2 - x1))).filter (fun t : ℕ => (t : ZMod D) = (c : ZMod D)) := by
    rw [hI]
    refine Finset.filter_congr fun t _ => ?_
    constructor
    · intro h; rw [← ZMod.natCast_mod t D, h]
    · intro h; have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hc] at hv
  have hdisc := OAI.Problem337.zmod_predicate_Ico_discrepancy D
    (fun x : ZMod D => x = (c : ZMod D)) (x1 + 1) (x2 - x1)
  have hcard1 : (Finset.univ.filter (fun x : ZMod D => x = (c : ZMod D))).card = 1 := by
    have : Finset.univ.filter (fun x : ZMod D => x = (c : ZMod D)) = {(c : ZMod D)} := by ext x; simp
    rw [this, Finset.card_singleton]
  rw [hcard1, Nat.cast_one, mul_one] at hdisc
  rw [hfilt]
  have hsub : ((x2 - x1 : ℕ) : ℝ) = (x2 : ℝ) - (x1 : ℝ) := Nat.cast_sub hx
  rw [hsub] at hdisc
  exact hdisc

private def g_fn (D : ℕ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt k : ℝ) -
    ((D : ℝ) / (D.totient : ℝ)) * (if Nat.Coprime k D then (1 : ℝ) else 0)

private def K_env_fn (h : ℝ) (u : ℝ) : ℝ :=
  (max (1 / (2 * h)) (2 * |u|))⁻¹ ^ 2

private lemma g_fn_abs_le {D : ℕ} (hD : 0 < D) (k : ℕ) :
    |g_fn D k| ≤ (D : ℝ) * ((k : ℝ) + 1) := by
  have hD1 : 1 ≤ D := hD
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hphi_pos : 0 < D.totient := Nat.totient_pos.mpr hD
  have hphiR : (1 : ℝ) ≤ (D.totient : ℝ) := by exact_mod_cast hphi_pos
  have hratio_le_D : (D : ℝ) / (D.totient : ℝ) ≤ (D : ℝ) := div_le_self hDR.le hphiR
  have hvm_nn : 0 ≤ (ArithmeticFunction.vonMangoldt k : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have hvm_le : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ (k : ℝ) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · exact (ArithmeticFunction.vonMangoldt_le_log).trans
        (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by omega))])
  have h2_le : ((D : ℝ) / (D.totient : ℝ)) * (if Nat.Coprime k D then (1 : ℝ) else 0) ≤ (D : ℝ) := by
    split_ifs
    · simpa using hratio_le_D
    · simp
  have h2_nn : 0 ≤ ((D : ℝ) / (D.totient : ℝ)) * (if Nat.Coprime k D then (1 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  rw [abs_le]; dsimp only [g_fn]; constructor <;> nlinarith only [hvm_nn, hvm_le, h2_le, h2_nn, hD1R]

private lemma K_env_fn_cont {h : ℝ} (hh0 : 0 < h) : Continuous (K_env_fn h) := by
  have hpos : ∀ u : ℝ, max (1 / (2 * h)) (2 * |u|) ≠ 0 := fun u =>
    ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  exact ((continuous_const.max (continuous_const.mul continuous_abs)).inv₀ hpos).pow 2

private lemma K_env_fn_cap {h : ℝ} (hh0 : 0 < h) (u : ℝ) :
    K_env_fn h u ≤ (1 / (1 / (2 * h))) ^ 2 := by
  dsimp [K_env_fn]
  rw [one_div_one_div, inv_pow]
  have h1 : 1 / (2 * h) ≤ max (1 / (2 * h)) (2 * |u|) := le_max_left _ _
  have h2 : (1 / (2 * h)) ^ 2 ≤ (max (1 / (2 * h)) (2 * |u|)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : ((max (1 / (2 * h)) (2 * |u|)) ^ 2)⁻¹ ≤ ((1 / (2 * h)) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) h2
  have h4 : ((1 / (2 * h)) ^ 2)⁻¹ = (2 * h) ^ 2 := by field_simp [hh0.ne']
  linarith

private lemma K_env_fn_decay {h R : ℝ} (u : ℝ) (hu0 : u ≠ 0) (_ : |u| ≤ R) :
    K_env_fn h u ≤ 1 / (4 * u ^ 2) := by
  dsimp [K_env_fn]
  have h1 : 2 * |u| ≤ max (1 / (2 * h)) (2 * |u|) := le_max_right _ _
  have h2 : (2 * |u|) ^ 2 ≤ (max (1 / (2 * h)) (2 * |u|)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : ((max (1 / (2 * h)) (2 * |u|)) ^ 2)⁻¹ ≤ ((2 * |u|) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) h2
  rw [inv_pow]
  refine h3.trans_eq ?_
  rw [mul_pow, sq_abs, one_div]; norm_num

private def F_fn (N : ℝ) (x : ℝ) : ℂ :=
  ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
    Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

private def Mq_fn (N : ℝ) (D : ℕ) (x : ℝ) : ℂ :=
  ((D : ℂ) / (D.totient : ℂ)) * ∑' k : ℕ,
    (if Nat.Coprime k D then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)

private def sb_fn (N : ℝ) (D r : ℕ) (u : ℝ) : ℂ :=
  (∑ a ∈ (Finset.range D).filter (fun a => Nat.Coprime a D),
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (r : ℂ) / (D : ℂ)))) /
  ((D.totient : ℂ) * ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)))

private lemma fullSeries_g_eq_FM {N : ℝ} (hN0 : 0 < N) (D : ℕ) (x : ℝ) :
    fullSeries N (g_fn D) x = F_fn N x - Mq_fn N D x := by
  unfold fullSeries F_fn Mq_fn
  have hsum_F : Summable (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
      Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)) := by
    have h1 := summable_exp_decay_complex hN0 (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * eC ((k : ℝ) * x)) (B := 1)
      (fun k => by
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · linarith [(ArithmeticFunction.vonMangoldt_le_log (n := k)).trans
            (Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by omega)))])
    exact h1.congr fun k => by ring
  have hsum_M : Summable (fun k : ℕ =>
      (if Nat.Coprime k D then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)) := by
    have h1 := summable_exp_decay_complex hN0 (fun k => (if Nat.Coprime k D then (1 : ℂ) else 0) * eC ((k : ℝ) * x)) (B := 1)
      (fun k => by rw [norm_mul, norm_eC, mul_one]; split_ifs <;> simp <;> positivity)
    exact h1.congr fun k => by ring
  have hF_eC : (∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
      ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x) := by
    refine tsum_congr fun k => ?_; unfold eC; congr 2; push_cast; ring
  rw [hF_eC, ← tsum_mul_left, ← hsum_F.tsum_sub (hsum_M.mul_left _)]
  refine tsum_congr fun k => ?_
  dsimp [g_fn]; split_ifs <;> push_cast <;> ring

private lemma continuous_F_fn {N : ℝ} (hN0 : 0 < N) : Continuous (F_fn N) := by
  have hnorm_vm : Summable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℝ) * Real.exp (-(k : ℝ) / N)) := by
    have h1 := (summable_exp_decay_complex hN0 (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) (B := 1)
      (fun k => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · linarith [(ArithmeticFunction.vonMangoldt_le_log (n := k)).trans
            (Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by omega)))])).norm
    exact h1.congr fun k => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hF_eC : F_fn N = fun x => ∑' k : ℕ, (((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
      Real.exp (-(k : ℝ) / N)) * eC ((k : ℝ) * x) := by
    ext x; dsimp [F_fn]; refine tsum_congr fun k => ?_; unfold eC; congr 2; push_cast; ring
  rw [hF_eC]
  refine continuous_tsum
    (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
    hnorm_vm (fun k x => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]

private lemma continuous_fullSeries_g {N : ℝ} (hN0 : 0 < N) {D : ℕ} (hDpos : 0 < D) :
    Continuous (fullSeries N (g_fn D)) := by
  have hnorm_g : Summable (fun k : ℕ => |g_fn D k| * Real.exp (-(k : ℝ) / N)) := by
    have h1 := (summable_fullSeries hN0 (g_fn_abs_le hDpos) 0).norm
    exact h1.congr fun k => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
  refine continuous_tsum
    (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
    hnorm_g (fun k x => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]

private lemma continuous_sb_fn {N : ℝ} (hN0 : 0 < N) {D : ℕ} (hDpos : 0 < D) (r : ℕ) :
    Continuous (sb_fn N D r) := by
  have hphi_pos : 0 < D.totient := Nat.totient_pos.mpr hDpos
  have hphi_ne : (D.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have hwu_cont : Continuous (fun u : ℝ => (N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hwu_ne : ∀ u : ℝ, (N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ) ≠ 0 := by
    intro u h0
    have hre1 : ((N : ℂ)⁻¹).re = N⁻¹ := by rw [← Complex.ofReal_inv, Complex.ofReal_re]
    have hre2 : (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hre : ((N : ℂ)⁻¹ - 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)).re = N⁻¹ := by
      rw [Complex.sub_re, hre1, hre2, sub_zero]
    rw [h0, Complex.zero_re] at hre
    exact (inv_pos.mpr hN0).ne' hre.symm
  have haux : ∀ c : ℂ, Continuous (fun u : ℝ => c / ((D.totient : ℂ) * ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)))) := by
    intro c
    have h1 : Continuous (fun u : ℝ => (D.totient : ℂ) * ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))) :=
      continuous_const.mul hwu_cont
    have h2 : Continuous (fun u : ℝ => ((D.totient : ℂ) * ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)))⁻¹) :=
      h1.inv₀ (fun u => mul_ne_zero hphi_ne (hwu_ne u))
    exact (continuous_const.mul h2).congr fun u => (div_eq_mul_inv c _).symm
  exact haux _

private lemma continuous_resSeries_g {N : ℝ} (hN0 : 0 < N) {D : ℕ} (hDpos : 0 < D) (a : ℕ) :
    Continuous (resSeries N D a (g_fn D)) := by
  have hnorm : Summable (fun m : ℕ => |g_fn D (m * D + a)| * Real.exp (-((m * D + a : ℕ) : ℝ) / N)) := by
    have h1 := (summable_resSeries hN0 hDpos (a := a) (g_fn_abs_le hDpos) 0).norm
    exact h1.congr fun m => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
  refine continuous_tsum
    (fun m => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
    hnorm (fun m u => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]

set_option maxHeartbeats 600000 in
private lemma grid_int_bound
    {Cgrid N h : ℝ} (hCgrid : 0 < Cgrid) (hN : 3 ≤ N) (hh16 : 16 ≤ h) (hh_hi : h ≤ Real.sqrt N)
    {D : ℕ} (hDpos : 0 < D) (hD_le_h4 : (D : ℝ) ≤ h / 4)
    (hgrid_main : ∀ (N0 : ℝ), 3 ≤ N0 → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ N0 →
      ∀ (ξ : ℝ), 0 < ξ → ξ ≤ 2 →
        (∫ u in (-ξ)..ξ, ∑ b ∈ Finset.range q, ‖F_fn N0 ((b : ℝ) / (q : ℝ) + u) - sb_fn N0 q b u‖ ^ 2) ≤
          Cgrid * (q : ℝ) * N0 * ξ * (Real.log (3 * N0)) ^ 2) :
    let R : ℝ := 1 / (2 * (D : ℝ))
    (∫ u in (-R)..R,
      (∑ r ∈ Finset.range D, ‖fullSeries N (g_fn D) ((r : ℝ) / (D : ℝ) + u)‖ ^ 2) * K_env_fn h u) ≤
      (16 * Cgrid + 2000000) * (D : ℝ) * N * h * (Real.log (3 * N)) ^ 2 := by
  intro R
  set L := Real.log (3 * N)
  have hN0 : 0 < N := by linarith
  have hh0 : 0 < h := by linarith
  have hD1 : 1 ≤ D := hDpos
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hsqrtN_ge16 : 16 ≤ Real.sqrt N := by linarith
  have hN_ge256 : 256 ≤ N := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hsqrtN_ge16 2
    rw [Real.sq_sqrt hN0.le] at this; linarith
  have hh_le_N2 : h ≤ N / 2 := by
    have h1 : Real.sqrt N ≤ N / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hD_le_N2 : (D : ℝ) ≤ N / 2 := by linarith
  have hD_le_N : (D : ℝ) ≤ N := by linarith
  have hL_ge2 : 2 ≤ L := by
    have h1 : Real.exp 2 ≤ 3 * N := by
      have he1 := Real.exp_one_lt_d9
      have hp1 := Real.exp_pos 1
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hR0 : 0 < R := by positivity
  have hR1 : R ≤ 1 := by dsimp [R]; rw [div_le_one (by positivity)]; linarith
  have hF_cont : Continuous (F_fn N) := continuous_F_fn hN0
  have hD0_cont : Continuous (fullSeries N (g_fn D)) := continuous_fullSeries_g hN0 hDpos
  have hsb_cont : ∀ r : ℕ, Continuous (sb_fn N D r) := continuous_sb_fn hN0 hDpos
  have hK_env_cont : Continuous (K_env_fn h) := K_env_fn_cont hh0
  have hK_env_nn : ∀ u, 0 ≤ K_env_fn h u := fun _ => sq_nonneg _
  have hpt_le : ∀ u ∈ Set.uIcc (-R) R,
      (∑ r ∈ Finset.range D, ‖fullSeries N (g_fn D) ((r : ℝ) / (D : ℝ) + u)‖ ^ 2) * K_env_fn h u ≤
      2 * (∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2) * K_env_fn h u +
      2 * (D : ℝ) * (400 * (D : ℝ)) ^ 2 * K_env_fn h u := by
    intro u hu
    have huR : |u| ≤ R := abs_le.mpr (by rwa [Set.uIcc_of_le (by linarith)] at hu)
    have hper_r : ∀ r ∈ Finset.range D,
        ‖fullSeries N (g_fn D) ((r : ℝ) / (D : ℝ) + u)‖ ^ 2 ≤
        2 * ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2 + 2 * (400 * (D : ℝ)) ^ 2 := by
      intro r _
      have hM0 := norm_M_sub_s_le hN hD1 (b := r) hD_le_N2 huR
      have hsb_eq : sb_fn N D r u = (∑ a ∈ (Finset.range D).filter (fun a => Nat.Coprime a D),
          eC ((a : ℝ) * (r : ℝ) / (D : ℝ))) /
          ((D.totient : ℂ) * ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))) := by
        unfold sb_fn; congr 1
        refine Finset.sum_congr rfl fun a _ => by unfold eC; congr 1; push_cast; ring
      have hM : ‖Mq_fn N D ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ≤ 400 * (D : ℝ) := by
        rw [hsb_eq]; exact hM0
      have htri : ‖fullSeries N (g_fn D) ((r : ℝ) / (D : ℝ) + u)‖ ≤
          ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ + 400 * (D : ℝ) := by
        rw [fullSeries_g_eq_FM hN0 D]
        have hsub : F_fn N ((r : ℝ) / (D : ℝ) + u) - Mq_fn N D ((r : ℝ) / (D : ℝ) + u) =
            (F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u) -
              (Mq_fn N D ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u) := by ring
        rw [hsub]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hM)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ - 400 * (D : ℝ))]
    have hsum := Finset.sum_le_sum hper_r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_right hsum (hK_env_nn u)
    linarith
  have hcont_lhs : Continuous fun u => (∑ r ∈ Finset.range D, ‖fullSeries N (g_fn D) ((r : ℝ) / (D : ℝ) + u)‖ ^ 2) * K_env_fn h u :=
    (continuous_sum_aux _ _ fun r _ => (hD0_cont.comp (continuous_const.add continuous_id)).norm.pow 2).mul hK_env_cont
  have hcont_t1 : Continuous fun u => ∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2 :=
    continuous_sum_aux _ _ fun r _ => ((hF_cont.comp (continuous_const.add continuous_id)).sub (hsb_cont r)).norm.pow 2
  have hcont_rhs1 : Continuous fun u => 2 * (∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2) * K_env_fn h u :=
    (continuous_const.mul hcont_t1).mul hK_env_cont
  have hcont_rhs2 : Continuous fun u => 2 * (D : ℝ) * (400 * (D : ℝ)) ^ 2 * K_env_fn h u :=
    continuous_const.mul hK_env_cont
  have hint_mono : (∫ u in (-R)..R, (∑ r ∈ Finset.range D, ‖fullSeries N (g_fn D) ((r : ℝ) / (D : ℝ) + u)‖ ^ 2) * K_env_fn h u) ≤
      2 * (∫ u in (-R)..R, (∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2) * K_env_fn h u) +
      2 * (D : ℝ) * (400 * (D : ℝ)) ^ 2 * (∫ u in (-R)..R, K_env_fn h u) := by
    have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
      (hcont_lhs.intervalIntegrable (-R) R) ((hcont_rhs1.add hcont_rhs2).intervalIntegrable (-R) R)
      (fun u hu => hpt_le u (by rwa [Set.uIcc_of_le (by linarith)]))
    dsimp only [Pi.add_apply] at h1
    rw [intervalIntegral.integral_add (hcont_rhs1.intervalIntegrable _ _) (hcont_rhs2.intervalIntegrable _ _)] at h1
    have hrew1 : (∫ u in (-R)..R, 2 * (∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2) * K_env_fn h u) =
        2 * ∫ u in (-R)..R, (∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2) * K_env_fn h u := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hrew1, intervalIntegral.integral_const_mul] at h1
    exact h1
  have hterm1 : (∫ u in (-R)..R, (∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2) * K_env_fn h u) ≤
      8 * Cgrid * (D : ℝ) * N * h * L ^ 2 := by
    have hd := dyadic_shell_integral_le hcont_t1 hK_env_cont
      (fun u => Finset.sum_nonneg fun _ _ => sq_nonneg _) hK_env_nn
      (R := R) (ξ0 := 1 / (2 * h)) (A := Cgrid * (D : ℝ) * N * L ^ 2)
      hR0 hR1 (by positivity) (by positivity)
      (K_env_fn_cap hh0) (K_env_fn_decay)
      (fun ξ hξ0 hξ2 => by
        have hgr := hgrid_main N hN D hD1 hD_le_N ξ hξ0 hξ2
        calc ∫ u in (-ξ)..ξ, ∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2
            ≤ Cgrid * (D : ℝ) * N * ξ * L ^ 2 := hgr
          _ = Cgrid * (D : ℝ) * N * L ^ 2 * ξ := by ring)
    calc _ ≤ 2 * (Cgrid * (D : ℝ) * N * L ^ 2) / (1 / (2 * h)) := hd
      _ = 4 * Cgrid * (D : ℝ) * N * h * L ^ 2 := by rw [div_div_eq_mul_div, div_one]; ring
      _ ≤ 8 * Cgrid * (D : ℝ) * N * h * L ^ 2 := by
          have : 0 ≤ Cgrid * (D : ℝ) * N * h * L ^ 2 := by positivity
          linarith
  have hterm2 : (∫ u in (-R)..R, K_env_fn h u) ≤ 8 * h := by
    have hd := dyadic_shell_integral_le (g := fun _ => (1 : ℝ)) continuous_const hK_env_cont
      (fun _ => zero_le_one) hK_env_nn
      (R := R) (ξ0 := 1 / (2 * h)) (A := 2)
      hR0 hR1 (by positivity) (by norm_num)
      (K_env_fn_cap hh0) (K_env_fn_decay)
      (fun ξ hξ0 _ => by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith)
    simp only [one_mul] at hd
    calc _ ≤ 2 * 2 / (1 / (2 * h)) := hd
      _ = 8 * h := by rw [div_div_eq_mul_div, div_one]; ring
  have hterm2_tot : 2 * (D : ℝ) * (400 * (D : ℝ)) ^ 2 * (∫ u in (-R)..R, K_env_fn h u) ≤
      2000000 * (D : ℝ) * N * h * L ^ 2 := by
    have hD2_le_N : (D : ℝ) ^ 2 ≤ N := by
      have h1 : (D : ℝ) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hDR.le (by linarith) 2
      have h2 : h ^ 2 ≤ N := by
        have := pow_le_pow_left₀ hh0.le hh_hi 2; rwa [Real.sq_sqrt hN0.le] at this
      exact h1.trans h2
    calc 2 * (D : ℝ) * (400 * (D : ℝ)) ^ 2 * (∫ u in (-R)..R, K_env_fn h u)
        ≤ 2 * (D : ℝ) * (400 * (D : ℝ)) ^ 2 * (8 * h) := mul_le_mul_of_nonneg_left hterm2 (by positivity)
      _ = 2560000 * (D : ℝ) * (D : ℝ) ^ 2 * h := by ring
      _ ≤ 2000000 * (D : ℝ) * N * h * L ^ 2 := by
          have hL2_ge4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge2]
          have h1 : 2560000 * (D : ℝ) * (D : ℝ) ^ 2 * h ≤ 2560000 * (D : ℝ) * N * h := by gcongr
          have h2 : 2560000 * (D : ℝ) * N * h ≤ 2000000 * (D : ℝ) * N * h * L ^ 2 := by
            have hnn : 0 ≤ (D : ℝ) * N * h := by positivity
            nlinarith only [hL2_ge4, hnn]
          exact h1.trans h2
  calc (∫ u in (-R)..R,
        (∑ r ∈ Finset.range D, ‖fullSeries N (g_fn D) ((r : ℝ) / (D : ℝ) + u)‖ ^ 2) * K_env_fn h u)
      ≤ 2 * (∫ u in (-R)..R, (∑ r ∈ Finset.range D, ‖F_fn N ((r : ℝ) / (D : ℝ) + u) - sb_fn N D r u‖ ^ 2) * K_env_fn h u) +
        2 * (D : ℝ) * (400 * (D : ℝ)) ^ 2 * (∫ u in (-R)..R, K_env_fn h u) := hint_mono
    _ ≤ 2 * (8 * Cgrid * (D : ℝ) * N * h * L ^ 2) + 2000000 * (D : ℝ) * N * h * L ^ 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num)) hterm2_tot
    _ = (16 * Cgrid + 2000000) * (D : ℝ) * N * h * L ^ 2 := by ring

set_option maxHeartbeats 2400000 in
/-- Main GRH short-interval wheel L² bound on an arithmetic progression `n % d0 = r0` (Piece 2). -/
theorem grh_prog_wheel_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N h : ℝ), 3 ≤ N → 16 ≤ h → h ≤ Real.sqrt N →
      ∀ (d0 Q r0 : ℕ), 2 ∣ d0 → 0 < d0 → 0 < Q → Nat.Coprime d0 Q → Squarefree Q →
        r0 < d0 → Even r0 → ((d0 * Q : ℕ) : ℝ) ≤ h / 4 →
      ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
        let D := d0 * Q
        let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => n % d0 = r0)
        let TS' := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
          ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
           (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t D)
        (∑ n ∈ NS, (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (n - t)) - (hi - lo) * SD_fn D (n : ℤ)) ^ 2) ≤
          C * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * (Real.log (3 * N)) ^ 2 ∧
        (∑ n ∈ NS, (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (n + t)) - (hi - lo) * SD_fn D (n : ℤ)) ^ 2) ≤
          C * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨Cgrid, hCgrid_pos, hgrid_main⟩ := KcDeviation.kc_deviation_grid_mean_square_under_grh hGRH
  let C_raw : ℝ := 3 * (2 * Real.exp 4 * (16 * Cgrid + 2000000) + 1024) + 3 * 64
  let C_tot : ℝ := C_raw / (2 * C2) + 6 * Real.exp 8
  have hC2_pos := C2_pos
  refine ⟨C_tot, by positivity, ?_⟩
  intro N h hN hh16 hh_hi d0 Q r0 h2d0 hd0 hQ hcop hsqQ hr0 heven_r0 hD_h4 lo hi lc rc hlo hlohi hhi D NS TS'
  set L := Real.log (3 * N) with hL_def
  have hN0 : 0 < N := by linarith
  have hh0 : 0 < h := by linarith
  have hDpos : 0 < D := Nat.mul_pos hd0 hQ
  have hD1 : 1 ≤ D := hDpos
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hD_le_h4 : (D : ℝ) ≤ h / 4 := by exact_mod_cast hD_h4
  have hphi_pos : 0 < D.totient := Nat.totient_pos.mpr hDpos
  have hphiR : (1 : ℝ) ≤ (D.totient : ℝ) := by exact_mod_cast hphi_pos
  have hratio_le_D : (D : ℝ) / (D.totient : ℝ) ≤ (D : ℝ) := div_le_self hDR.le hphiR
  have hsqrtN_ge16 : 16 ≤ Real.sqrt N := by linarith
  have hN_ge256 : 256 ≤ N := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hsqrtN_ge16 2
    rw [Real.sq_sqrt hN0.le] at this; linarith
  have hh_le_N2 : h ≤ N / 2 := by
    have h1 : Real.sqrt N ≤ N / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hD_le_N : (D : ℝ) ≤ N := by linarith
  have hL_ge2 : 2 ≤ L := by
    have h1 : Real.exp 2 ≤ 3 * N := by
      have he1 := Real.exp_one_lt_d9
      have hp1 := Real.exp_pos 1
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hoddQ : ¬ 2 ∣ Q := odd_of_two_dvd_coprime h2d0 hcop
  have hSD0_ge : 2 * C2 ≤ SD_fn d0 (r0 : ℤ) := SD_fn_ge_two_C2 h2d0 (by rcases even_iff_two_dvd.mp heven_r0 with ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩) hd0
  obtain ⟨x1, x2, hx12, hx2_le_h, hTS_eq, hlen_eq⟩ := interval_filter_eq_Ioc hlo hlohi hhi
  have hTS'_eq : TS' = (Finset.Ioc x1 x2).filter (fun t => Nat.Coprime t D) := by
    have h1 : TS' = ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
        (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))).filter (fun t => Nat.Coprime t D) := by
      ext t; simp only [TS', Finset.mem_filter, D]; tauto
    rw [h1, hTS_eq]
  let g := g_fn D
  have hg_bd : ∀ k : ℕ, |g k| ≤ (D : ℝ) * ((k : ℝ) + 1) := g_fn_abs_le hDpos
  let R : ℝ := 1 / (2 * (D : ℝ))
  have hR0 : 0 < R := by positivity
  let K_env := K_env_fn h
  have hK_env_cont : Continuous K_env := K_env_fn_cont hh0
  have hK_env_nn : ∀ u, 0 ≤ K_env u := fun _ => sq_nonneg _
  have hgrid_int : (∫ u in (-R)..R,
        (∑ r ∈ Finset.range D, ‖fullSeries N g ((r : ℝ) / (D : ℝ) + u)‖ ^ 2) * K_env u) ≤
      (16 * Cgrid + 2000000) * (D : ℝ) * N * h * L ^ 2 :=
    grid_int_bound hCgrid_pos hN hh16 hh_hi hDpos hD_le_h4 hgrid_main
  -- Now prove the main bound for each sign `sgn : Bool`
  have hmain_sgn : ∀ sgn : Bool,
      (∑ n ∈ NS, (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)) -
          (hi - lo) * SD_fn D (n : ℤ)) ^ 2) ≤
        C_tot * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * L ^ 2 := by
    intro sgn
    let B_set := (Finset.range D).filter (fun b => b % d0 = r0)
    have hNS_fiber : ∀ F_n : ℕ → ℝ,
        ∑ n ∈ NS, F_n n = ∑ b ∈ B_set, ∑ n ∈ NS.filter (fun n => n % D = b), F_n n := by
      intro F_n
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % D) (t := B_set)]
      intro n hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hDpos), ?_⟩
      rw [Nat.mod_mod_of_dvd n (dvd_mul_right d0 Q)]
      exact (Finset.mem_filter.mp hn).2
    -- Prove per-class bound for each `b ∈ B_set`:
    --   `≤ C_raw * SD_fn D b * N * h * L ^ 2 + 6 * (SD_fn D b) ^ 2 * N * h * L ^ 2`
    have hper_b : ∀ b ∈ B_set,
        ∑ n ∈ NS.filter (fun n => n % D = b),
          (((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)) -
            (hi - lo) * SD_fn D (n : ℤ)) ^ 2 ≤
        C_raw * SD_fn D (b : ℤ) * N * h * L ^ 2 + 6 * (SD_fn D (b : ℤ)) ^ 2 * N * h * L ^ 2 := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_d0⟩
      rw [Finset.mem_range] at hb_lt
      let NS_b := NS.filter (fun n => n % D = b)
      have hNSb_mod : ∀ n ∈ NS_b, n % D = b := fun n hn => (Finset.mem_filter.mp hn).2
      have hNSb_card : (NS_b.card : ℝ) ≤ 2 * N / (D : ℝ) := by
        have hinj : Set.InjOn (fun n => n / D) ↑NS_b := by
          intro n1 hn1 n2 hn2 hdiv
          have e1 := Nat.div_add_mod n1 D; rw [hNSb_mod n1 hn1, (show n1 / D = n2 / D from hdiv)] at e1
          have e2 := Nat.div_add_mod n2 D; rw [hNSb_mod n2 hn2] at e2; omega
        have himg : NS_b.image (fun n => n / D) ⊆ Finset.Icc (Nat.floor N / D) (Nat.floor (2 * N) / D) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
          exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right hnI.2⟩
        have hc : NS_b.card ≤ Nat.floor (2 * N) / D + 1 - Nat.floor N / D := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card himg).trans (by rw [Nat.card_Icc])
        have h1 : ((Nat.floor (2 * N) / D : ℕ) : ℝ) ≤ 2 * N / (D : ℝ) :=
          (Nat.cast_div_le).trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hDR.le)
        have h2 : N / (D : ℝ) - 2 ≤ ((Nat.floor N / D : ℕ) : ℝ) := by
          have ha : (Nat.floor N : ℝ) < ((Nat.floor N / D : ℕ) : ℝ) * (D : ℝ) + (D : ℝ) := by
            have := Nat.lt_div_mul_add (a := Nat.floor N) hDpos; exact_mod_cast this
          have hb' : N < (Nat.floor N : ℝ) + 1 := Nat.lt_floor_add_one N
          have hc' : N < ((Nat.floor N / D : ℕ) : ℝ) * (D : ℝ) + 2 * (D : ℝ) := by
            have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
            linarith
          rw [sub_le_iff_le_add, div_le_iff₀ hDR]; linarith
        have h3 : (NS_b.card : ℝ) ≤ ((Nat.floor (2 * N) / D : ℕ) : ℝ) + 1 - ((Nat.floor N / D : ℕ) : ℝ) := by
          have hle : Nat.floor N / D ≤ Nat.floor (2 * N) / D + 1 := by
            have : Nat.floor N ≤ Nat.floor (2 * N) := Nat.floor_mono (by linarith)
            exact le_trans (Nat.div_le_div_right this) (Nat.le_succ _)
          have hcast := Nat.cast_le (α := ℝ).mpr hc
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at hcast
          exact hcast
        have hN_div : 3 ≤ N / (D : ℝ) := by rw [le_div_iff₀ hDR]; linarith
        linarith
      -- Split `t ∈ TS'` by `c = t % D ∈ GV_prog D b sgn` (terms with `¬ Coprime (b ∓ c) D` have `w(n ∓ t) = 0` since `n ∓ t > D`)
      let G := GV_prog D b sgn
      have hG_card : (G.card : ℝ) = ((D.totient : ℝ) ^ 2 / (D : ℝ)) * SD_fn D (b : ℤ) :=
        GV_prog_card_eq_SD hDpos b sgn
      have hb_even : Even (b : ℤ) := by
        have hdm := Nat.div_add_mod b d0; rw [hb_d0] at hdm
        rcases h2d0 with ⟨k, hk⟩; rcases even_iff_two_dvd.mp heven_r0 with ⟨m, hm⟩
        have hb2 : 2 ∣ b := ⟨k * (b / d0) + m, by
          calc b = d0 * (b / d0) + r0 := hdm.symm
            _ = 2 * k * (b / d0) + 2 * m := by rw [hk, hm]
            _ = 2 * (k * (b / d0) + m) := by ring⟩
        rcases hb2 with ⟨j, rfl⟩; exact ⟨j, by push_cast; ring⟩
      have hSDb_pos : 0 < SD_fn D (b : ℤ) := SD_fn_pos hb_even
      -- For each `c ∈ G`, let `Tc c = (Ioc x1 x2).filter (t % D = c)` and `a_c = (b ∓ c) % D`
      have hsum_w_eq_G : ∀ n ∈ NS_b,
          ∑ t ∈ TS', w (if sgn then n - t else n + t) =
          ∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), w (if sgn then n - t else n + t) := by
        intro n hn
        rw [hTS'_eq]
        have hfil : ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => Nat.Coprime t D), w (if sgn then n - t else n + t) =
            ∑ t ∈ ((Finset.Ioc x1 x2).filter (fun t => Nat.Coprime t D)).filter (fun t => t % D ∈ G),
              w (if sgn then n - t else n + t) := by
          symm
          apply Finset.sum_filter_of_ne
          intro t ht hne
          have hp : Nat.Prime (if sgn then n - t else n + t) := by
            by_contra hnp; exact hne (by unfold w; rw [if_neg hnp])
          have hnt_gt_D : D < (if sgn then n - t else n + t) := by
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            have htI := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
            have hflN : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
            have hflD : D + Nat.floor h ≤ Nat.floor N := by
              have h1 : (D : ℝ) + h ≤ N := by linarith
              have h2 : (D : ℝ) + (Nat.floor h : ℝ) ≤ N := by linarith [Nat.floor_le hh0.le]
              exact Nat.le_floor (by push_cast; exact h2)
            cases sgn <;> simp <;> omega
          have hcop_nt : Nat.Coprime (if sgn then n - t else n + t) D := by
            rw [hp.coprime_iff_not_dvd]
            intro hdvd; have := Nat.le_of_dvd hDpos hdvd; omega
          have hcop_t : Nat.Coprime t D := (Finset.mem_filter.mp ht).2
          have hcop_tm : Nat.Coprime (t % D) D := by
            rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]; exact hcop_t.symm.gcd_eq_one
          have hmod_nt : (if sgn then n - t else n + t) % D =
              if sgn then (b + D - t % D) % D else (b + t % D) % D := by
            have hnb := hNSb_mod n hn
            haveI : NeZero D := ⟨hDpos.ne'⟩
            have hz : (((if sgn then n - t else n + t : ℕ) : ZMod D)) =
                (((if sgn then (b + D - t % D) % D else (b + t % D) % D : ℕ) : ZMod D)) := by
              cases sgn
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [ZMod.natCast_mod]; push_cast
                rw [ZMod.natCast_mod, ← ZMod.natCast_mod n D, hnb]
              · simp only [↓reduceIte]
                have htn : t ≤ n := by
                  have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
                  have htI := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
                  have hflN : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
                  omega
                rw [Nat.cast_sub htn, ZMod.natCast_mod, Nat.cast_sub (by have := Nat.mod_lt t hDpos; omega)]
                push_cast; rw [ZMod.natCast_self, add_zero, ZMod.natCast_mod, ← ZMod.natCast_mod n D, hnb]
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by split_ifs <;> exact Nat.mod_lt _ hDpos)] at hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hDpos), hcop_tm, ?_⟩
          rw [← hmod_nt, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
          exact hcop_nt.symm.gcd_eq_one
        rw [hfil, ← Finset.sum_fiberwise_of_maps_to (g := fun t => t % D) (t := G)
          (fun t ht => (Finset.mem_filter.mp ht).2)]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hccop := (Finset.mem_filter.mp hc).2.1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext t
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨htI, _⟩, _⟩, htc⟩; exact ⟨htI, htc⟩
        · rintro ⟨htI, htc⟩
          have hct : Nat.Coprime t D := by
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, htc]
            exact hccop.gcd_eq_one
          exact ⟨⟨⟨htI, hct⟩, htc ▸ hc⟩, htc⟩
      -- Decompose the target difference on `n ∈ NS_b` into 3 pieces:
      --   (1) main `g` term: `(D/φ(D)) * ∑_{c ∈ G} ∑_{t ∈ Tc c} g(n ∓ t)`
      --   (2) prime-power term: `-(D/φ(D)) * ∑_{c ∈ G} ∑_{t ∈ Tc c} (Λ - w)(n ∓ t)`
      --   (3) rounding term: `(D/φ(D))^2 * ∑_{c ∈ G} (|Tc c| - (hi - lo) / D)`
      -- Notice `(D/φ(D))^2 * ∑_{c ∈ G} ((hi - lo) / D) = (hi - lo) * SD_fn D b = (hi - lo) * SD_fn D n`!
      have hdecomp_n : ∀ n ∈ NS_b,
          ((D : ℝ) / (D.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)) -
            (hi - lo) * SD_fn D (n : ℤ) =
          ((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
            g (if sgn then n - t else n + t)) +
          (-(((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
            ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
              w (if sgn then n - t else n + t))))) +
          (((D : ℝ) / (D.totient : ℝ)) ^ 2 * (∑ c ∈ G,
            (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)))) := by
        intro n hn
        have hSDnb : SD_fn D (n : ℤ) = SD_fn D (b : ℤ) :=
          SD_fn_eq_of_mod_eq (by rw [hNSb_mod n hn, Nat.mod_eq_of_lt hb_lt])
        rw [hsum_w_eq_G n hn, hSDnb]
        have hmodel_sum : ∀ c ∈ G,
            ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              (if Nat.Coprime (if sgn then n - t else n + t) D then (1 : ℝ) else 0) =
            ((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) := by
          intro c hc
          have hc_lt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
          have hc2 := (Finset.mem_filter.mp hc).2.2
          have h1 : ∀ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              (if Nat.Coprime (if sgn then n - t else n + t) D then (1 : ℝ) else 0) = 1 := by
            intro t ht
            have htc := (Finset.mem_filter.mp ht).2
            have hnb := hNSb_mod n hn
            haveI : NeZero D := ⟨hDpos.ne'⟩
            have hmod_nt : (if sgn then n - t else n + t) % D =
                if sgn then (b + D - c) % D else (b + c) % D := by
              have hz : (((if sgn then n - t else n + t : ℕ) : ZMod D)) =
                  (((if sgn then (b + D - c) % D else (b + c) % D : ℕ) : ZMod D)) := by
                cases sgn
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [ZMod.natCast_mod]; push_cast
                  rw [← ZMod.natCast_mod n D, hnb, ← ZMod.natCast_mod t D, htc]
                · simp only [↓reduceIte]
                  have htn : t ≤ n := by
                    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
                    have htI := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
                    have hflN : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
                    omega
                  rw [Nat.cast_sub htn, ZMod.natCast_mod, Nat.cast_sub (by omega)]
                  push_cast; rw [ZMod.natCast_self, add_zero, ← ZMod.natCast_mod n D, hnb, ← ZMod.natCast_mod t D, htc]
              have hv := congrArg ZMod.val hz
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by split_ifs <;> exact Nat.mod_lt _ hDpos)] at hv
            have hcop_nt : Nat.Coprime (if sgn then n - t else n + t) D := by
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod_nt]
              exact hc2.gcd_eq_one
            rw [if_pos hcop_nt]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hmain_id : ((D : ℝ) / (D.totient : ℝ)) ^ 2 *
            (∑ _c ∈ G, ((hi - lo) / (D : ℝ))) = (hi - lo) * SD_fn D (b : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hG_card]
          have hphine : (D.totient : ℝ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
          field_simp [hDR.ne', hphine]
        have hpart1 : ∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              g (if sgn then n - t else n + t) =
            (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ)) -
            ((D : ℝ) / (D.totient : ℝ)) *
              (∑ c ∈ G, ((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ)) := by
          dsimp [g, g_fn]
          simp_rw [Finset.sum_sub_distrib]
          congr 1
          simp_rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [hmodel_sum c hc]
        have hpart2 : ∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
                w (if sgn then n - t else n + t)) =
            (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ)) -
            (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              w (if sgn then n - t else n + t)) := by
          simp_rw [Finset.sum_sub_distrib]
        have hpart3 : ∑ c ∈ G, (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)) =
            (∑ c ∈ G, ((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ)) -
            (∑ _c ∈ G, ((hi - lo) / (D : ℝ))) := Finset.sum_sub_distrib _ _
        rw [hpart1, hpart2, hpart3, mul_sub, mul_sub, mul_sub, hmain_id]
        ring
      -- Piece 2a: Main GRH `g` term via Cauchy-Schwarz on `c ∈ G` + `single_class_bessel_le` + discrete Parseval!
      have hpiece_g : ∑ n ∈ NS_b, (((D : ℝ) / (D.totient : ℝ)) *
            (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              g (if sgn then n - t else n + t))) ^ 2 ≤
          (2 * Real.exp 4 * (16 * Cgrid + 2000000) + 1024) * SD_fn D (b : ℤ) * N * h * L ^ 2 := by
        have hcs : ∀ n ∈ NS_b,
            (((D : ℝ) / (D.totient : ℝ)) *
              (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t))) ^ 2 ≤
            (D : ℝ) * SD_fn D (b : ℤ) *
              ∑ c ∈ G, (∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t)) ^ 2 := by
          intro n _
          rw [mul_pow]
          have h1 := sq_sum_le_card_mul_sum_sq (s := G)
            (f := fun c => ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t))
          have hpref : ((D : ℝ) / (D.totient : ℝ)) ^ 2 * (G.card : ℝ) = (D : ℝ) * SD_fn D (b : ℤ) := by
            rw [hG_card]; field_simp [hDR.ne', (show (D.totient : ℝ) ≠ 0 by exact_mod_cast hphi_pos.ne')]
          calc ((D : ℝ) / (D.totient : ℝ)) ^ 2 * _
              ≤ ((D : ℝ) / (D.totient : ℝ)) ^ 2 * ((G.card : ℝ) * _) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = _ := by rw [← mul_assoc, hpref]
        have hsum_cs : ∑ n ∈ NS_b, (((D : ℝ) / (D.totient : ℝ)) *
              (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t))) ^ 2 ≤
            (D : ℝ) * SD_fn D (b : ℤ) * ∑ c ∈ G, ∑ n ∈ NS_b,
              (∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t)) ^ 2 := by
          calc _ ≤ ∑ n ∈ NS_b, ((D : ℝ) * SD_fn D (b : ℤ) * ∑ c ∈ G,
                  (∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t)) ^ 2) :=
                Finset.sum_le_sum hcs
            _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
        -- For each `c ∈ G`, remove exponential weight `e^{-(n ∓ t)/N}` and apply `single_class_bessel_le`
        have hper_c : ∀ c ∈ G,
            ∑ n ∈ NS_b, (∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t)) ^ 2 ≤
            2 * Real.exp 4 * (D : ℝ) * (∫ u in (-R)..R,
              ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 * ((1 / (D : ℝ) ^ 2) * K_env u)) +
            1024 * (N / (D : ℝ)) * (h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) := by
          intro c hc
          have hc_lt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
          let Tc := (Finset.Ioc x1 x2).filter (fun t => t % D = c)
          have hTc_card : (Tc.card : ℝ) ≤ 2 * h / (D : ℝ) := by
            have h1 := (abs_le.mp (card_Ioc_mod_diff_le hDpos hc_lt hx12)).2
            have h2 : ((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ) ≤ h / (D : ℝ) := by
              have hx2h : (x2 : ℝ) ≤ h := (Nat.cast_le.mpr hx2_le_h).trans (Nat.floor_le hh0.le)
              exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) x1]) hDR.le
            have h3 : (1 : ℝ) ≤ h / (D : ℝ) := (one_le_div hDR).mpr (by linarith)
            have h2h : h / (D : ℝ) + h / (D : ℝ) = 2 * h / (D : ℝ) := by ring
            linarith
          have hrm_exp : ∀ n ∈ NS_b,
              (∑ t ∈ Tc, g (if sgn then n - t else n + t)) ^ 2 ≤
              2 * Real.exp 4 * (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                  Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 +
              512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2) := by
            intro n hn
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            have hn_le : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by linarith))
            have hexp_inv : Real.exp ((n : ℝ) / N) ≤ Real.exp 2 :=
              Real.exp_le_exp.mpr ((div_le_iff₀ hN0).mpr (by linarith))
            have hdiff_sum : |∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))| ≤
                8 * h ^ 2 * (L + (D : ℝ)) / ((D : ℝ) * N) := by
              calc _ ≤ ∑ t ∈ Tc, |g (if sgn then n - t else n + t)| *
                      |1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N)| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => abs_mul _ _))
                _ ≤ ∑ _t ∈ Tc, ((L + (D : ℝ)) * (4 * h / N)) := by
                    refine Finset.sum_le_sum fun t ht => ?_
                    have htI := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
                    have ht_le_h : (t : ℝ) ≤ h :=
                      (Nat.cast_le.mpr (le_trans htI.2 hx2_le_h)).trans (Nat.floor_le hh0.le)
                    have hnt_le : ((if sgn then n - t else n + t : ℕ) : ℝ) ≤ 3 * N := by
                      cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
                      · push_cast; linarith
                      · exact (Nat.cast_le (α := ℝ).mpr (Nat.sub_le n t)).trans (by linarith)
                    have hgk : |g (if sgn then n - t else n + t)| ≤ L + (D : ℝ) := by
                      have hvm_nn : 0 ≤ (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) :=
                        ArithmeticFunction.vonMangoldt_nonneg
                      have hvm_L : (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) ≤ L := by
                        by_cases hm0 : (if sgn then n - t else n + t) = 0
                        · rw [hm0]; simp; linarith
                        · exact (ArithmeticFunction.vonMangoldt_le_log).trans
                            (Real.log_le_log (by exact_mod_cast (show 0 < (if sgn then n - t else n + t) by omega)) hnt_le)
                      have h2_le : ((D : ℝ) / (D.totient : ℝ)) *
                          (if Nat.Coprime (if sgn then n - t else n + t) D then (1 : ℝ) else 0) ≤ (D : ℝ) := by
                        by_cases hc_nt : Nat.Coprime (if sgn then n - t else n + t) D
                        · rw [if_pos hc_nt, mul_one]; exact hratio_le_D
                        · rw [if_neg hc_nt, mul_zero]; exact hDR.le
                      have h2_nn : 0 ≤ ((D : ℝ) / (D.totient : ℝ)) *
                          (if Nat.Coprime (if sgn then n - t else n + t) D then (1 : ℝ) else 0) := by
                        split_ifs <;> positivity
                      rw [abs_le]; dsimp [g, g_fn]; constructor <;> linarith
                    have hexp_diff : |1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N)| ≤ 4 * h / N := by
                      set y : ℝ := (if sgn then (t : ℝ) else -(t : ℝ)) / N
                      have hy_abs : |y| ≤ h / N := by
                        dsimp [y]; rw [abs_div, abs_of_pos hN0]
                        cases sgn <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)] <;>
                          exact div_le_div_of_nonneg_right ht_le_h hN0.le
                      have hy_le1 : |y| ≤ 1 := hy_abs.trans ((div_le_one hN0).mpr (by linarith))
                      have h1 : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
                        have hC := norm_exp_sub_one_le_mul_exp (y : ℂ)
                        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
                          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hC
                        exact hC
                      have he1 : Real.exp |y| ≤ 4 :=
                        (Real.exp_le_exp.mpr hy_le1).trans (by linarith [Real.exp_one_lt_d9])
                      rw [abs_sub_comm]
                      calc |Real.exp y - 1| ≤ |y| * Real.exp |y| := h1
                        _ ≤ (h / N) * 4 := mul_le_mul hy_abs he1 (Real.exp_pos _).le (by positivity)
                        _ = 4 * h / N := by ring
                    exact mul_le_mul hgk hexp_diff (abs_nonneg _) (by positivity)
                _ = (Tc.card : ℝ) * ((L + (D : ℝ)) * (4 * h / N)) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 * h / (D : ℝ)) * ((L + (D : ℝ)) * (4 * h / N)) :=
                    mul_le_mul_of_nonneg_right hTc_card (by positivity)
                _ = 8 * h ^ 2 * (L + (D : ℝ)) / ((D : ℝ) * N) := by ring
            have hdecomp : (∑ t ∈ Tc, g (if sgn then n - t else n + t)) =
                Real.exp ((n : ℝ) / N) * (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                    Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) +
                (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                    (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t ht => ?_
              have ht_le_n : t ≤ n := by
                have htI := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
                have hflN : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
                omega
              have hexp_eq : Real.exp ((n : ℝ) / N) * Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N) =
                  Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N) := by
                rw [← Real.exp_add]; congr 1
                cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · push_cast; ring
                · rw [Nat.cast_sub ht_le_n]; ring
              calc g (if sgn then n - t else n + t)
                  = g (if sgn then n - t else n + t) * Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N) +
                    g (if sgn then n - t else n + t) * (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N)) := by ring
                _ = _ := by rw [← hexp_eq]; ring
            rw [hdecomp]
            have hsq_exp : (Real.exp ((n : ℝ) / N)) ^ 2 ≤ Real.exp 4 := by
              have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_inv 2
              have h2 : Real.exp 2 ^ 2 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
              linarith
            have hsq_diff : (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))) ^ 2 ≤
                128 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2) := by
              have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff_sum 2
              rw [sq_abs] at h1
              have h2 : (L + (D : ℝ)) ^ 2 ≤ 2 * (L ^ 2 + (D : ℝ) ^ 2) := by nlinarith only [sq_nonneg (L - (D : ℝ))]
              have h3 : (8 * h ^ 2 * (L + (D : ℝ)) / ((D : ℝ) * N)) ^ 2 =
                  64 * h ^ 4 * (L + (D : ℝ)) ^ 2 / ((D : ℝ) ^ 2 * N ^ 2) := by ring
              have h4 : 64 * h ^ 4 * (L + (D : ℝ)) ^ 2 / ((D : ℝ) ^ 2 * N ^ 2) ≤
                  128 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2) := by
                have hnn : 0 ≤ 64 * h ^ 4 / ((D : ℝ) ^ 2 * N ^ 2) := by positivity
                calc 64 * h ^ 4 * (L + (D : ℝ)) ^ 2 / ((D : ℝ) ^ 2 * N ^ 2)
                    = (64 * h ^ 4 / ((D : ℝ) ^ 2 * N ^ 2)) * (L + (D : ℝ)) ^ 2 := by ring
                  _ ≤ (64 * h ^ 4 / ((D : ℝ) ^ 2 * N ^ 2)) * (2 * (L ^ 2 + (D : ℝ) ^ 2)) :=
                      mul_le_mul_of_nonneg_left h2 hnn
                  _ = _ := by ring
              linarith
            set A0 := Real.exp ((n : ℝ) / N) * (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N))
            set B0 := ∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))
            have hAB : (A0 + B0) ^ 2 ≤ 2 * A0 ^ 2 + 2 * B0 ^ 2 := by nlinarith only [sq_nonneg (A0 - B0)]
            have hA2 : A0 ^ 2 ≤ Real.exp 4 * (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 := by
              dsimp [A0]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq_exp (sq_nonneg _)
            have hnn_rem : 0 ≤ h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2) := by positivity
            have h256 : 2 * (128 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) ≤
                512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2) := by
              have h1 : 2 * (128 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) =
                  256 * (h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) := by ring
              have h2 : 512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2) =
                  512 * (h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) := by ring
              rw [h1, h2]; linarith
            calc (A0 + B0) ^ 2 ≤ 2 * A0 ^ 2 + 2 * B0 ^ 2 := hAB
              _ ≤ 2 * (Real.exp 4 * (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                    Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2) +
                  2 * (128 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) := by
                  exact add_le_add (mul_le_mul_of_nonneg_left hA2 (by norm_num))
                    (mul_le_mul_of_nonneg_left hsq_diff (by norm_num))
              _ ≤ 2 * Real.exp 4 * (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                    Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 +
                  512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2) := by
                  rw [← mul_assoc]; exact add_le_add le_rfl h256
          have hbess := single_class_bessel_le hN0 hDpos hb_lt hc_lt hg_bd (x1 := x1) (x2 := x2) sgn NS_b hNSb_mod
            (fun n hn t ht => by
              have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
              have htI := Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1
              have hflN : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
              omega)
          -- Bound `‖Kc u‖^2 ≤ (1 / D^2) * K_env u` on `[-R, R]`!
          have hKc_le : ∀ u ∈ Set.Icc (-R) R,
              ‖∑ t ∈ Tc, eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u)‖ ^ 2 ≤ (1 / (D : ℝ) ^ 2) * K_env u := by
            intro u hu
            have huR : |u| ≤ R := abs_le.mpr hu
            have h1 : ‖∑ t ∈ Tc, eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u)‖ ≤ 2 * h / (D : ℝ) := by
              calc _ ≤ ∑ t ∈ Tc, ‖eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u)‖ := norm_sum_le _ _
                _ = (Tc.card : ℝ) := by simp_rw [norm_eC]; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ 2 * h / (D : ℝ) := hTc_card
            have h2 : ‖∑ t ∈ Tc, eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u)‖ ≤
                (1 / (D : ℝ)) * (max (1 / (2 * h)) (2 * |u|))⁻¹ := by
              by_cases hcmp : 2 * |u| ≤ 1 / (2 * h)
              · rw [max_eq_left hcmp]
                simpa [one_div, inv_inv, div_eq_mul_inv, mul_comm, mul_left_comm] using h1
              · push_neg at hcmp
                have hu0 : u ≠ 0 := by
                  intro h0; subst h0; rw [abs_zero, mul_zero] at hcmp
                  linarith [show (0 : ℝ) < 1 / (2 * h) by positivity]
                rw [max_eq_right hcmp.le]
                have hgeo := norm_single_class_kernel_le hDpos hc_lt (x1 := x1) (x2 := x2)
                  (sgn := if sgn then 1 else -1) (by cases sgn <;> simp) hu0 huR
                have hrew : (∑ t ∈ Tc, eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u)) =
                    ∑ t ∈ Tc, eC ((if sgn then (1 : ℝ) else -1) * (t : ℝ) * u) := by
                  refine Finset.sum_congr rfl fun t _ => ?_; cases sgn <;> simp <;> ring
                rw [hrew]
                refine hgeo.trans_eq ?_
                field_simp [hDR.ne', abs_ne_zero.mpr hu0]
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
            rw [mul_pow, one_div, inv_pow] at hsq
            simpa [K_env, K_env_fn, one_div, inv_pow] using hsq
          have hint_kc : (∫ u in (-R)..R, ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u *
                (∑ t ∈ Tc, eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u))‖ ^ 2) ≤
              ∫ u in (-R)..R, ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 *
                ((1 / (D : ℝ) ^ 2) * K_env u) := by
            have ha_cont : Continuous (resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g) :=
              continuous_resSeries_g hN0 hDpos _
            have hKc_cont : Continuous fun u => ∑ t ∈ Tc, eC ((if sgn then (t : ℝ) else -(t : ℝ)) * u) :=
              continuous_sum_aux _ _ fun t _ => continuous_eC.comp (continuous_const.mul continuous_id)
            refine intervalIntegral.integral_mono_on (by linarith)
              ((ha_cont.mul hKc_cont).norm.pow 2 |>.intervalIntegrable _ _)
              ((ha_cont.norm.pow 2 |>.mul (continuous_const.mul hK_env_cont)).intervalIntegrable _ _)
              (fun u hu => ?_)
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_left (hKc_le u hu) (sq_nonneg _)
          calc ∑ n ∈ NS_b, (∑ t ∈ Tc, g (if sgn then n - t else n + t)) ^ 2
              ≤ ∑ n ∈ NS_b, (2 * Real.exp 4 * (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                    Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 +
                  512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) := Finset.sum_le_sum hrm_exp
            _ = 2 * Real.exp 4 * (∑ n ∈ NS_b, (∑ t ∈ Tc, g (if sgn then n - t else n + t) *
                    Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2) +
                (NS_b.card : ℝ) * (512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * Real.exp 4 * ((D : ℝ) * ∫ u in (-R)..R,
                  ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 * ((1 / (D : ℝ) ^ 2) * K_env u)) +
                (2 * N / (D : ℝ)) * (512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)) := by
                have h1 := mul_le_mul_of_nonneg_left (hbess.trans (mul_le_mul_of_nonneg_left hint_kc hDR.le)) (by positivity : 0 ≤ 2 * Real.exp 4)
                have h2 := mul_le_mul_of_nonneg_right hNSb_card (by positivity : 0 ≤ 512 * h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2))
                linarith
            _ = _ := by ring
        -- Now sum `hper_c` over `c ∈ G`! Note `c ↦ (b ∓ c) % D` is injective into `range D`!
        have ha_inj : Set.InjOn (fun c => if sgn then (b + D - c) % D else (b + c) % D) ↑G := by
          intro c1 hc1 c2 hc2 heq
          have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp hc1).1
          have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp hc2).1
          haveI : NeZero D := ⟨hDpos.ne'⟩
          have hz : (((if sgn then (b + D - c1) % D else (b + c1) % D : ℕ) : ZMod D)) =
              (((if sgn then (b + D - c2) % D else (b + c2) % D : ℕ) : ZMod D)) := congrArg Nat.cast heq
          cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz
            rw [ZMod.natCast_mod, ZMod.natCast_mod] at hz; push_cast at hz
            have hcZ : (c1 : ZMod D) = (c2 : ZMod D) := add_left_cancel hz
            have hv := congrArg ZMod.val hcZ
            rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
          · simp only [↓reduceIte] at hz
            rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hz
            push_cast at hz; rw [ZMod.natCast_self, add_zero] at hz
            have hcZ : (c1 : ZMod D) = (c2 : ZMod D) := sub_right_inj.mp hz
            have hv := congrArg ZMod.val hcZ
            rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
        have ha_img : G.image (fun c => if sgn then (b + D - c) % D else (b + c) % D) ⊆ Finset.range D := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨c, _, rfl⟩
          exact Finset.mem_range.mpr (by split_ifs <;> exact Nat.mod_lt _ hDpos)
        have hsum_res_int : ∑ c ∈ G, ∫ u in (-R)..R,
              ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 * ((1 / (D : ℝ) ^ 2) * K_env u) ≤
            (1 / (D : ℝ) ^ 3) * ((16 * Cgrid + 2000000) * (D : ℝ) * N * h * L ^ 2) := by
          have ha_cont_all : ∀ a : ℕ, Continuous (resSeries N D a g) := continuous_resSeries_g hN0 hDpos
          have hD0_cont : Continuous (fullSeries N g) := continuous_fullSeries_g hN0 hDpos
          rw [← intervalIntegral_finset_sum_aux G
            (fun c u => ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 * ((1 / (D : ℝ) ^ 2) * K_env u))
            (fun c _ => ((ha_cont_all _).norm.pow 2 |>.mul (continuous_const.mul hK_env_cont)).intervalIntegrable (-R) R)]
          have hpt_u : ∀ u ∈ Set.Icc (-R) R,
              (∑ c ∈ G, ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 * ((1 / (D : ℝ) ^ 2) * K_env u)) ≤
              (1 / (D : ℝ) ^ 3) * ((∑ r ∈ Finset.range D, ‖fullSeries N g ((r : ℝ) / (D : ℝ) + u)‖ ^ 2) * K_env u) := by
            intro u _
            rw [← Finset.sum_mul]
            have h1 : ∑ c ∈ G, ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 ≤
                ∑ a ∈ Finset.range D, ‖resSeries N D a g u‖ ^ 2 := by
              rw [← Finset.sum_image (f := fun a => ‖resSeries N D a g u‖ ^ 2) ha_inj]
              exact Finset.sum_le_sum_of_subset_of_nonneg ha_img fun _ _ _ => sq_nonneg _
            rw [sum_norm_sq_resSeries hN0 hDpos hg_bd u] at h1
            have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity : 0 ≤ 1 / (D : ℝ) ^ 2) (hK_env_nn u))
            calc _ ≤ _ := hmul
              _ = _ := by ring
          have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith)
            ((continuous_sum_aux G _ fun c _ => (ha_cont_all _).norm.pow 2 |>.mul (continuous_const.mul hK_env_cont)).intervalIntegrable _ _)
            ((continuous_const.mul ((continuous_sum_aux (Finset.range D) _ fun r _ =>
              (hD0_cont.comp (continuous_const.add continuous_id)).norm.pow 2).mul hK_env_cont)).intervalIntegrable _ _)
            hpt_u
          dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, id_eq] at hmono
          rw [intervalIntegral.integral_const_mul] at hmono
          exact hmono.trans (mul_le_mul_of_nonneg_left hgrid_int (by positivity))
        -- Combine `hsum_cs` + `hper_c` + `hsum_res_int`
        have hG_le_D : (G.card : ℝ) ≤ (D : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range D)
        have hrem_bd : (D : ℝ) * SD_fn D (b : ℤ) * ((G.card : ℝ) *
            (1024 * (N / (D : ℝ)) * (h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)))) ≤
            1024 * SD_fn D (b : ℤ) * N * h * L ^ 2 := by
          have hh3 : h ^ 3 ≤ N * Real.sqrt N := by
            have h1 : h ^ 2 ≤ N := by
              have := pow_le_pow_left₀ hh0.le hh_hi 2; rwa [Real.sq_sqrt hN0.le] at this
            exact le_trans (by rw [pow_succ]; exact mul_le_mul h1 hh_hi hh0.le hN0.le) le_rfl
          have hLD : h ^ 3 * (L ^ 2 + (D : ℝ) ^ 2) / (D : ℝ) ≤ N ^ 2 * L ^ 2 := by
            have h1 : h ^ 3 * L ^ 2 / (D : ℝ) ≤ (1 / 2) * N ^ 2 * L ^ 2 := by
              have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
              have h3le : h ^ 3 ≤ (1 / 2) * N ^ 2 := by
                have hsqN : Real.sqrt N ≤ N / 2 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
                nlinarith only [hh3, hsqN, hN0]
              have hd := div_le_self (show 0 ≤ h ^ 3 * L ^ 2 by positivity) hD1R
              have hm := mul_le_mul_of_nonneg_right h3le (sq_nonneg L)
              linarith
            have h2 : h ^ 3 * (D : ℝ) ^ 2 / (D : ℝ) ≤ (1 / 2) * N ^ 2 * L ^ 2 := by
              have heq : h ^ 3 * (D : ℝ) ^ 2 / (D : ℝ) = h ^ 3 * (D : ℝ) := by field_simp [hDR.ne']
              rw [heq]
              have hDh : (D : ℝ) ≤ Real.sqrt N / 4 := by linarith
              have hprod : h ^ 3 * (D : ℝ) ≤ N ^ 2 / 4 := by
                have h1 : h ^ 3 * (D : ℝ) ≤ (N * Real.sqrt N) * (Real.sqrt N / 4) :=
                  mul_le_mul hh3 hDh hDR.le (by positivity)
                rw [show (N * Real.sqrt N) * (Real.sqrt N / 4) = N * (Real.sqrt N * Real.sqrt N) / 4 by ring,
                  Real.mul_self_sqrt hN0.le] at h1
                linarith [show N * N / 4 = N ^ 2 / 4 by ring]
              have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge2]
              nlinarith only [hprod, hL2, show (0 : ℝ) ≤ N ^ 2 by positivity]
            have hsplit : h ^ 3 * (L ^ 2 + (D : ℝ) ^ 2) / (D : ℝ) =
                h ^ 3 * L ^ 2 / (D : ℝ) + h ^ 3 * (D : ℝ) ^ 2 / (D : ℝ) := by ring
            linarith
          calc _ ≤ (D : ℝ) * SD_fn D (b : ℤ) * ((D : ℝ) *
                (1024 * (N / (D : ℝ)) * (h ^ 4 * (L ^ 2 + (D : ℝ) ^ 2) / ((D : ℝ) ^ 2 * N ^ 2)))) := by gcongr
            _ = 1024 * SD_fn D (b : ℤ) * h / N * (h ^ 3 * (L ^ 2 + (D : ℝ) ^ 2) / (D : ℝ)) := by
                field_simp [hDR.ne', hN0.ne']
            _ ≤ 1024 * SD_fn D (b : ℤ) * h / N * (N ^ 2 * L ^ 2) :=
                mul_le_mul_of_nonneg_left hLD (by positivity)
            _ = 1024 * SD_fn D (b : ℤ) * N * h * L ^ 2 := by field_simp [hN0.ne']
        refine hsum_cs.trans ?_
        have hsum_c := Finset.sum_le_sum hper_c
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_c
        have hmul := mul_le_mul_of_nonneg_left hsum_c (mul_nonneg hDR.le hSDb_pos.le)
        rw [mul_add] at hmul
        have hmain_part : (D : ℝ) * SD_fn D (b : ℤ) *
            (2 * Real.exp 4 * (D : ℝ) * ∑ c ∈ G, ∫ u in (-R)..R,
              ‖resSeries N D (if sgn then (b + D - c) % D else (b + c) % D) g u‖ ^ 2 * ((1 / (D : ℝ) ^ 2) * K_env u)) ≤
            2 * Real.exp 4 * (16 * Cgrid + 2000000) * SD_fn D (b : ℤ) * N * h * L ^ 2 := by
          calc _ ≤ (D : ℝ) * SD_fn D (b : ℤ) * (2 * Real.exp 4 * (D : ℝ) *
                ((1 / (D : ℝ) ^ 3) * ((16 * Cgrid + 2000000) * (D : ℝ) * N * h * L ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_res_int (by positivity)) (by positivity)
            _ = _ := by field_simp [hDR.ne']
        linarith [hmul, hmain_part, hrem_bd]
      -- Piece 2b: Prime-power removal via Cauchy-Schwarz on `c ∈ G` and `t ∈ Tc c` (ZERO `D` loss!)
      have hpiece_pp : ∑ n ∈ NS_b, (-(((D : ℝ) / (D.totient : ℝ)) *
            (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
                w (if sgn then n - t else n + t))))) ^ 2 ≤
          64 * SD_fn D (b : ℤ) * N * h * L ^ 2 := by
        let dpp : ℕ → ℝ := fun m => (ArithmeticFunction.vonMangoldt m : ℝ) - w m
        have hdpp_le : ∀ m : ℕ, (m : ℝ) ≤ 3 * N →
            (dpp m) ^ 2 ≤ if ¬ Nat.Prime m ∧ IsPrimePow m then L ^ 2 else 0 := by
          intro m hm
          by_cases hp : Nat.Prime m
          · have : dpp m = 0 := by dsimp [dpp, w]; rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
            rw [this, zero_pow two_ne_zero]; split_ifs <;> positivity
          · by_cases hpp : IsPrimePow m
            · rw [if_pos ⟨hp, hpp⟩]
              have : dpp m = (ArithmeticFunction.vonMangoldt m : ℝ) := by dsimp [dpp, w]; rw [if_neg hp, sub_zero]
              rw [this]
              exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
                ((ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log (by exact_mod_cast hpp.pos) hm)) 2
            · have : dpp m = 0 := by dsimp [dpp, w]; rw [if_neg hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, sub_self]
              rw [this, zero_pow two_ne_zero]; split_ifs <;> positivity
        have hpt_pp : ∀ n ∈ NS_b,
            (-(((D : ℝ) / (D.totient : ℝ)) *
              (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), dpp (if sgn then n - t else n + t)))) ^ 2 ≤
            2 * h * SD_fn D (b : ℤ) * ∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0 := by
          intro n hn
          rw [neg_sq, mul_pow]
          have hcs1 := sq_sum_le_card_mul_sum_sq (s := G)
            (f := fun c => ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), dpp (if sgn then n - t else n + t))
          have hpref : ((D : ℝ) / (D.totient : ℝ)) ^ 2 * (G.card : ℝ) = (D : ℝ) * SD_fn D (b : ℤ) := by
            rw [hG_card]; field_simp [hDR.ne', (show (D.totient : ℝ) ≠ 0 by exact_mod_cast hphi_pos.ne')]
          have hcs2 : ∀ c ∈ G,
              (∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), dpp (if sgn then n - t else n + t)) ^ 2 ≤
              (2 * h / (D : ℝ)) * ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0 := by
            intro c hc
            have hc_lt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
            have hTc_card : ((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) ≤ 2 * h / (D : ℝ) := by
              have h1 := (abs_le.mp (card_Ioc_mod_diff_le hDpos hc_lt hx12)).2
              have h2 : ((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ) ≤ h / (D : ℝ) := by
                have hx2h : (x2 : ℝ) ≤ h := (Nat.cast_le.mpr hx2_le_h).trans (Nat.floor_le hh0.le)
                exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) x1]) hDR.le
              have h3 : (1 : ℝ) ≤ h / (D : ℝ) := (one_le_div hDR).mpr (by linarith)
              have h2h : h / (D : ℝ) + h / (D : ℝ) = 2 * h / (D : ℝ) := by ring
              linarith
            have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.Ioc x1 x2).filter (fun t => t % D = c))
              (f := fun t => dpp (if sgn then n - t else n + t))
            have h2 : ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), (dpp (if sgn then n - t else n + t)) ^ 2 ≤
                ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                  if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0 := by
              refine Finset.sum_le_sum fun t ht => hdpp_le _ ?_
              have hn2N : (n : ℝ) ≤ 2 * N :=
                (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2).trans (Nat.floor_le (by linarith))
              have ht_h : (t : ℝ) ≤ h :=
                (Nat.cast_le.mpr (le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).2 hx2_le_h)).trans (Nat.floor_le hh0.le)
              cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · push_cast; linarith
              · exact (Nat.cast_le (α := ℝ).mpr (Nat.sub_le n t)).trans (by linarith)
            exact h1.trans ((mul_le_mul_of_nonneg_right hTc_card (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_left h2 (by positivity)))
          calc _ ≤ ((D : ℝ) / (D.totient : ℝ)) ^ 2 * ((G.card : ℝ) * _) := mul_le_mul_of_nonneg_left hcs1 (sq_nonneg _)
            _ = (D : ℝ) * SD_fn D (b : ℤ) * _ := by rw [← mul_assoc, hpref]
            _ ≤ (D : ℝ) * SD_fn D (b : ℤ) * ((2 * h / (D : ℝ)) * _) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hcs2
            _ = _ := by field_simp [hDR.ne']
        have hinner_t : ∀ t ∈ Finset.Ioc x1 x2,
            (∑ n ∈ NS_b, if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
                IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) ≤ 32 * Real.sqrt N * L ^ 2 := by
          intro t ht
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)
          have hinj : (NS_b.filter (fun n => ¬ Nat.Prime (if sgn then n - t else n + t) ∧
              IsPrimePow (if sgn then n - t else n + t))).card ≤
              ((Finset.Icc 1 (Nat.floor (3 * N))).filter (fun m => ¬ Nat.Prime m ∧ IsPrimePow m)).card := by
            refine Finset.card_le_card_of_injOn (fun n => if sgn then n - t else n + t) ?_ ?_
            · intro n hn
              simp only [NS_b, NS, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              have ht_le : t ≤ Nat.floor h := le_trans (Finset.mem_Ioc.mp ht).2 hx2_le_h
              have hfl_h : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
              have hn2N : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn.1.1.1.2).trans (Nat.floor_le (by linarith))
              have ht_h : (t : ℝ) ≤ h := (Nat.cast_le.mpr ht_le).trans (Nat.floor_le hh0.le)
              refine ⟨⟨?_, Nat.le_floor ?_⟩, hn.2⟩
              · cases sgn <;> simp <;> omega
              · cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · push_cast; linarith
                · exact (Nat.cast_le (α := ℝ).mpr (Nat.sub_le n t)).trans (by linarith)
            · intro n1 hn1 n2 hn2 heq
              simp only [NS_b, NS, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
              have ht_le : t ≤ Nat.floor h := le_trans (Finset.mem_Ioc.mp ht).2 hx2_le_h
              have hfl_h : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
              cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> omega
          have h1 := (Nat.cast_le.mpr hinj).trans (card_proper_prime_powers_le (Nat.floor (3 * N)))
          have h2 : Real.sqrt ((Nat.floor (3 * N) : ℕ) : ℝ) ≤ 2 * Real.sqrt N := by
            have hfl : ((Nat.floor (3 * N) : ℕ) : ℝ) ≤ 3 * N := Nat.floor_le (by linarith)
            have h3 : Real.sqrt (3 * N) ≤ 2 * Real.sqrt N := by
              rw [Real.sqrt_mul (by norm_num)]
              have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg N]
            exact (Real.sqrt_le_sqrt hfl).trans h3
          linarith
        have hIoc_card : ((Finset.Ioc x1 x2).card : ℝ) ≤ h := by
          have h1 : (Finset.Ioc x1 x2).card ≤ Nat.floor h := by rw [Nat.card_Ioc]; omega
          exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hh0.le)
        have hsub_G : ∀ n ∈ NS_b,
            ∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              (if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) ≤
            ∑ t ∈ Finset.Ioc x1 x2,
              if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0 := by
          intro n _
          have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.Ioc x1 x2).filter (fun t => t % D ∈ G))
            (t := G) (g := fun t => t % D)
            (f := fun t => if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0)
            (fun t ht => (Finset.mem_filter.mp ht).2)
          have h2 : ∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
              (if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) =
              ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D ∈ G),
              (if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) := by
            rw [← h1]
            refine Finset.sum_congr rfl fun c hc => Finset.sum_congr ?_ fun _ _ => rfl
            ext t; simp only [Finset.mem_filter]; constructor
            · rintro ⟨ht, htc⟩; exact ⟨⟨ht, htc ▸ hc⟩, htc⟩
            · rintro ⟨⟨ht, _⟩, htc⟩; exact ⟨ht, htc⟩
          rw [h2]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by split_ifs <;> positivity
        have hh_sqrt : h * Real.sqrt N ≤ N := by
          have := mul_le_mul_of_nonneg_right hh_hi (Real.sqrt_nonneg N)
          rwa [Real.mul_self_sqrt hN0.le] at this
        calc _ ≤ ∑ n ∈ NS_b, (2 * h * SD_fn D (b : ℤ) * ∑ t ∈ Finset.Ioc x1 x2,
                if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) :=
              Finset.sum_le_sum fun n hn => (hpt_pp n hn).trans (mul_le_mul_of_nonneg_left (hsub_G n hn) (by positivity))
          _ = 2 * h * SD_fn D (b : ℤ) * ∑ t ∈ Finset.Ioc x1 x2, ∑ n ∈ NS_b,
                if ¬ Nat.Prime (if sgn then n - t else n + t) ∧ IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ 2 * h * SD_fn D (b : ℤ) * ∑ _t ∈ Finset.Ioc x1 x2, (32 * Real.sqrt N * L ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_t) (by positivity)
          _ = 64 * SD_fn D (b : ℤ) * ((Finset.Ioc x1 x2).card : ℝ) * (h * Real.sqrt N) * L ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 64 * SD_fn D (b : ℤ) * h * N * L ^ 2 := by gcongr
          _ = 64 * SD_fn D (b : ℤ) * N * h * L ^ 2 := by ring
      -- Piece 2c: Rounding error `(D/φ(D))^2 * ∑_{c ∈ G} (|Tc c| - (hi - lo)/D)`!
      have hpiece_rnd : ∑ _n ∈ NS_b, (((D : ℝ) / (D.totient : ℝ)) ^ 2 *
            (∑ c ∈ G, (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)))) ^ 2 ≤
          2 * (SD_fn D (b : ℤ)) ^ 2 * N * h * L ^ 2 := by
        have hdiff_c : ∀ c ∈ G,
            |((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)| ≤ 2 := by
          intro c hc
          have hc_lt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
          have h1 := card_Ioc_mod_diff_le hDpos hc_lt hx12
          have h2 : |((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ) - (hi - lo) / (D : ℝ)| ≤ 1 := by
            rw [← sub_div, abs_div, abs_of_pos hDR, div_le_one hDR]
            have hD2 : (2 : ℝ) ≤ (D : ℝ) := by
              have h2d : 2 ≤ d0 := Nat.le_of_dvd hd0 h2d0
              have : 2 ≤ D := by dsimp [D]; nlinarith
              exact_mod_cast this
            linarith [hlen_eq]
          have htri := abs_add_le
            (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - ((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ))
            (((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ) - (hi - lo) / (D : ℝ))
          have hadd : ((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - ((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ) +
              (((x2 : ℝ) - (x1 : ℝ)) / (D : ℝ) - (hi - lo) / (D : ℝ)) =
              ((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ) := by ring
          rw [hadd] at htri; linarith
        have habs_rnd : |((D : ℝ) / (D.totient : ℝ)) ^ 2 *
            (∑ c ∈ G, (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)))| ≤
            2 * (D : ℝ) * SD_fn D (b : ℤ) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hsum_abs : |∑ c ∈ G, (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ))| ≤
              2 * (G.card : ℝ) := by
            calc _ ≤ ∑ c ∈ G, |((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _c ∈ G, (2 : ℝ) := Finset.sum_le_sum hdiff_c
              _ = 2 * (G.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          calc _ ≤ ((D : ℝ) / (D.totient : ℝ)) ^ 2 * (2 * (G.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_abs (sq_nonneg _)
            _ = 2 * (D : ℝ) * SD_fn D (b : ℤ) := by
                rw [hG_card]; field_simp [hDR.ne', (show (D.totient : ℝ) ≠ 0 by exact_mod_cast hphi_pos.ne')]
        have hsq_rnd : (((D : ℝ) / (D.totient : ℝ)) ^ 2 *
            (∑ c ∈ G, (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)))) ^ 2 ≤
            4 * (D : ℝ) ^ 2 * (SD_fn D (b : ℤ)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_rnd 2
          rw [sq_abs] at h1
          linarith [show (2 * (D : ℝ) * SD_fn D (b : ℤ)) ^ 2 = 4 * (D : ℝ) ^ 2 * (SD_fn D (b : ℤ)) ^ 2 by ring]
        rw [Finset.sum_const, nsmul_eq_mul]
        calc _ ≤ (2 * N / (D : ℝ)) * (4 * (D : ℝ) ^ 2 * (SD_fn D (b : ℤ)) ^ 2) :=
              mul_le_mul hNSb_card hsq_rnd (sq_nonneg _) (by positivity)
          _ = 8 * (D : ℝ) * N * (SD_fn D (b : ℤ)) ^ 2 := by field_simp [hDR.ne']; ring
          _ ≤ 2 * (SD_fn D (b : ℤ)) ^ 2 * N * h * L ^ 2 := by
              have h1 : 8 * (D : ℝ) ≤ 2 * h := by linarith [hD_le_h4]
              have h2 : 8 * (D : ℝ) * N * (SD_fn D (b : ℤ)) ^ 2 ≤ 2 * h * N * (SD_fn D (b : ℤ)) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hN0.le) (sq_nonneg _)
              have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := by nlinarith only [hL_ge2]
              have h3 : 2 * h * N * (SD_fn D (b : ℤ)) ^ 2 * 1 ≤ 2 * h * N * (SD_fn D (b : ℤ)) ^ 2 * L ^ 2 :=
                mul_le_mul_of_nonneg_left hL2_ge1 (by positivity)
              linarith
      -- Combine 2a + 2b + 2c via `(x + y + z)^2 ≤ 3 x^2 + 3 y^2 + 3 z^2`
      calc _ = ∑ n ∈ NS_b, (((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                g (if sgn then n - t else n + t)) +
              (-(((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
                  w (if sgn then n - t else n + t))))) +
              (((D : ℝ) / (D.totient : ℝ)) ^ 2 * (∑ c ∈ G,
                (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ))))) ^ 2 :=
            Finset.sum_congr rfl fun n hn => by rw [hdecomp_n n hn]
        _ ≤ ∑ n ∈ NS_b, (3 * (((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                g (if sgn then n - t else n + t))) ^ 2 +
              3 * (-(((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
                  w (if sgn then n - t else n + t))))) ^ 2 +
              3 * (((D : ℝ) / (D.totient : ℝ)) ^ 2 * (∑ c ∈ G,
                (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)))) ^ 2) :=
            Finset.sum_le_sum fun n _ => by
              nlinarith only [sq_nonneg (((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t)) -
                (-(((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) - w (if sgn then n - t else n + t)))))),
                sq_nonneg (((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), g (if sgn then n - t else n + t)) -
                  (((D : ℝ) / (D.totient : ℝ)) ^ 2 * (∑ c ∈ G, (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ))))),
                sq_nonneg ((-(((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c), ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) - w (if sgn then n - t else n + t))))) -
                  (((D : ℝ) / (D.totient : ℝ)) ^ 2 * (∑ c ∈ G, (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)))))]
        _ = 3 * (∑ n ∈ NS_b, (((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                g (if sgn then n - t else n + t))) ^ 2) +
            3 * (∑ n ∈ NS_b, (-(((D : ℝ) / (D.totient : ℝ)) * (∑ c ∈ G, ∑ t ∈ (Finset.Ioc x1 x2).filter (fun t => t % D = c),
                ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
                  w (if sgn then n - t else n + t))))) ^ 2) +
            3 * (∑ n ∈ NS_b, (((D : ℝ) / (D.totient : ℝ)) ^ 2 * (∑ c ∈ G,
                (((((Finset.Ioc x1 x2).filter (fun t => t % D = c)).card : ℕ) : ℝ) - (hi - lo) / (D : ℝ)))) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 3 * ((2 * Real.exp 4 * (16 * Cgrid + 2000000) + 1024) * SD_fn D (b : ℤ) * N * h * L ^ 2) +
            3 * (64 * SD_fn D (b : ℤ) * N * h * L ^ 2) +
            3 * (2 * (SD_fn D (b : ℤ)) ^ 2 * N * h * L ^ 2) := by
            exact add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hpiece_g (by norm_num))
              (mul_le_mul_of_nonneg_left hpiece_pp (by norm_num)))
              (mul_le_mul_of_nonneg_left hpiece_rnd (by norm_num))
        _ = C_raw * SD_fn D (b : ℤ) * N * h * L ^ 2 + 6 * (SD_fn D (b : ℤ)) ^ 2 * N * h * L ^ 2 := by
            dsimp [C_raw]; ring
    -- Sum `hper_b` over `b ∈ B_set` using `sum_SD_over_lift` and `sum_SD_sq_over_lift`!
    rw [hNS_fiber]
    calc _ ≤ ∑ b ∈ B_set, (C_raw * SD_fn D (b : ℤ) * N * h * L ^ 2 +
              6 * (SD_fn D (b : ℤ)) ^ 2 * N * h * L ^ 2) := Finset.sum_le_sum hper_b
      _ = C_raw * (∑ b ∈ B_set, SD_fn D (b : ℤ)) * N * h * L ^ 2 +
            6 * (∑ b ∈ B_set, (SD_fn D (b : ℤ)) ^ 2) * N * h * L ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ ≤ C_raw * ((Q : ℝ) * SD_fn d0 (r0 : ℤ)) * N * h * L ^ 2 +
            6 * (Real.exp 8 * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2) * N * h * L ^ 2 := by
          rw [sum_SD_over_lift hd0 hQ hcop hsqQ hoddQ hr0]
          have hsq_b := sum_SD_sq_over_lift hd0 hQ hcop hsqQ hoddQ hr0
          have hmul : 6 * (∑ b ∈ B_set, (SD_fn D (b : ℤ)) ^ 2) * N * h * L ^ 2 ≤
              6 * (Real.exp 8 * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2) * N * h * L ^ 2 := by
            have hnn : 0 ≤ N * h * L ^ 2 := by positivity
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_b (by norm_num : (0 : ℝ) ≤ 6)) hnn
            linarith
          linarith
      _ ≤ C_tot * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * L ^ 2 := by
          have h1 : SD_fn d0 (r0 : ℤ) ≤ (SD_fn d0 (r0 : ℤ)) ^ 2 / (2 * C2) := by
            rw [le_div_iff₀ (by positivity)]
            have h0 : 0 ≤ SD_fn d0 (r0 : ℤ) := by linarith
            nlinarith only [hSD0_ge, h0]
          have hfirst : C_raw * ((Q : ℝ) * SD_fn d0 (r0 : ℤ)) * N * h * L ^ 2 ≤
              C_raw / (2 * C2) * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * L ^ 2 := by
            calc C_raw * ((Q : ℝ) * SD_fn d0 (r0 : ℤ)) * N * h * L ^ 2
                = (C_raw * (Q : ℝ) * N * h * L ^ 2) * SD_fn d0 (r0 : ℤ) := by ring
              _ ≤ (C_raw * (Q : ℝ) * N * h * L ^ 2) * ((SD_fn d0 (r0 : ℤ)) ^ 2 / (2 * C2)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = C_raw / (2 * C2) * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 * N * h * L ^ 2 := by ring
          dsimp [C_tot]; linarith
  exact ⟨by simpa using hmain_sgn true, by simpa using hmain_sgn false⟩

end

end KcProgGrh
