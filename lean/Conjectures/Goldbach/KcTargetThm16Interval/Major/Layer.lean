import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Major.Base
import Conjectures.Goldbach.KcTargetThm16Interval.Major.Smooth

/- Energy and layer bounds for Prop 10.3(i) Step (3) (KcThm16.prop33_sharp).
Adapted from Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Layer (Karalis-Cleveland Zenodo v4):
majorC is bounded via Fourier expansion of the smooth cutoff psi on [-20, 20], and layer_bound /
cell_bound use the 4-to-1 fiber energy estimate for m * n <= 4 * M * T <= 4 * N. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate

namespace KcThm16Maj

def etaW (η : ℝ → ℝ) (Y : ℕ) (b : ℕ) : ℂ := ((η ((b : ℝ) / Y) : ℝ) : ℂ)

def majorC (S : Set ℝ) (H Y : ℕ) (A I J : Finset ℕ) (η ψ : ℝ → ℝ) (u v : ℕ → ℂ) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      u m * star (u r) * v n * star (v s) * ker S ψ H Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

set_option maxHeartbeats 1200000 in
theorem majorC_bound_exists (ψ : ℝ → ℝ)
    (hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : ∀ x, 5 ≤ |x| → ψ x = 0) :
    ∃ Cψ : ℝ, 0 < Cψ ∧
      ∀ (H Y : ℕ) (A I J : Finset ℕ) (η : ℝ → ℝ) (u v : ℕ → ℂ) (W E : ℝ),
        1 ≤ W → 0 < H → 0 < Y →
        (∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, b * m * n ≤ 16 * Y * H) →
        0 ≤ E →
        (∀ k : ℤ, ∀ θ ∈ arcs W Y,
          eng H A I J (phaseShift H Y (etaW η Y) u v θ k) ≤ (1 + |(k : ℝ)|) ^ 2 * E) →
        ‖majorC (arcs W Y) H Y A I J η ψ u v‖ ≤ Cψ * (E * (16 * W ^ 3 / Y)) := by
  obtain ⟨c, hc_sum, hc_has⟩ := cutoff_fourier hψ_diff hψ_supp
  refine ⟨(∑' k : ℤ, ‖c k‖ * (1 + |(k : ℝ)|) ^ 2) + 1,
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (tsum_nonneg fun k => by positivity)), ?_⟩
  intro H Y A I J η u v W E hW hH hY hmn hE hb
  let S := arcs W Y
  have hS : S ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1, h.2.1⟩
  let f : ℤ → ℝ → ℕ → ℕ → ℕ → ℂ := fun k θ => phaseShift H Y (etaW η Y) u v θ k
  let g : ℤ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℂ := fun k a b m r n s θ =>
    if b * m * n % H = a * r * s % H then f k θ b m n * conj (f k θ a r s) else 0
  have hg : ∀ k a b m r n s, Continuous (g k a b m r n s) := by
    intro k a b m r n s
    unfold g
    by_cases h : b * m * n % H = a * r * s % H
    · simp only [h, ite_true, f, phaseShift, ee]; fun_prop
    · simp only [h, ite_false]; exact continuous_const
  let Ik : ℤ → ℂ := fun k => ∫ θ in S, (eng H A I J (f k θ) : ℂ)
  have hIk_eq : ∀ k : ℤ,
      Ik k = ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J,
        ∫ θ in S, g k a b m r n s θ := by
    intro k
    have hex (θ : ℝ) : (eng H A I J (f k θ) : ℂ) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g k a b m r n s θ :=
      (expand_eng H hH A I J (f k θ)).trans
        (swap6 A I J (fun a b m r n s => g k a b m r n s θ))
    dsimp only [Ik]
    simp_rw [hex]
    exact integrate6 A I J S hS (g k) (hg k)
  have hterm_has : ∀ a ∈ A, ∀ b ∈ A, ∀ m ∈ I, ∀ r ∈ I, ∀ n ∈ J, ∀ s ∈ J,
      HasSum (fun k : ℤ => c k * ∫ θ in S, g k a b m r n s θ)
        (((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
          u m * star (u r) * v n * star (v s) *
          ker S ψ H Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b) := by
    intro a ha b hb' m hm r hr n hn s hs
    let t : ℤ := (b : ℤ) * m * n - (a : ℤ) * r * s
    let x : ℝ := (t : ℝ) / ((H : ℝ) * (Y : ℝ))
    have hx16 : |x| ≤ 16 := by
      dsimp only [x]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < H * (Y : ℝ) by positivity),
        div_le_iff₀ (by positivity)]
      have hu' : ((b * m * n : ℕ) : ℝ) ≤ 16 * Y * (H : ℝ) := by
        exact_mod_cast hmn b hb' m hm n hn
      have hv' : ((a * r * s : ℕ) : ℝ) ≤ 16 * Y * (H : ℝ) := by
        exact_mod_cast hmn a ha r hr s hs
      have ht' : (t : ℝ) = ((b * m * n : ℕ) : ℝ) - ((a * r * s : ℕ) : ℝ) := by
        dsimp only [t]; push_cast; ring
      rw [ht']
      exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (b * m * n)],
        by nlinarith [Nat.cast_nonneg (α := ℝ) (a * r * s)]⟩
    let coeff : ℂ := ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      u m * star (u r) * v n * star (v s)
    have hmul := (hc_has x hx16).mul_right (coeff * kerRaw S H t a b)
    have htarget : ((ψ x : ℝ) : ℂ) * (coeff * kerRaw S H t a b) =
        coeff * ker S ψ H Y t a b := by
      rw [ker_eq_mul_kerRaw]
      dsimp only [x]
      ring
    rw [htarget] at hmul
    refine hmul.congr_fun fun k => ?_
    have hkev := kernel_eval_shift S H Y (b * m * n) (a * r * s) a b k hH hY
      (etaW η Y b * u m * v n) (etaW η Y a * u r * v s)
    have hshift : (k : ℝ) * x / 40 = (k : ℝ) * (t : ℝ) / (40 * (H : ℝ) * (Y : ℝ)) := by
      dsimp only [x]
      ring
    have hcast : ((b * m * n : ℕ) : ℤ) - ((a * r * s : ℕ) : ℤ) = t := by
      dsimp only [t]; push_cast; ring
    have hcoeff_eq : (etaW η Y b * u m * v n) * conj (etaW η Y a * u r * v s) = coeff := by
      simp only [etaW, coeff, map_mul, Complex.conj_ofReal, Complex.star_def, Complex.ofReal_mul]
      ring
    have hrhs_eq :
        (∫ θ in S, if b * m * n % H = a * r * s % H then
          (etaW η Y b * u m * v n *
            ee (θ * ((↑(b * m * n) : ℝ) / H - b) +
              (k : ℝ) * (↑(b * m * n) : ℝ) / (40 * (H : ℝ) * (Y : ℝ)))) *
          conj (etaW η Y a * u r * v s *
            ee (θ * ((↑(a * r * s) : ℝ) / H - a) +
              (k : ℝ) * (↑(a * r * s) : ℝ) / (40 * (H : ℝ) * (Y : ℝ))))
        else 0) = ∫ θ in S, g k a b m r n s θ := by
      rfl
    rw [hcoeff_eq, hcast, hrhs_eq] at hkev
    rw [← hkev, hshift]
    ring
  have hsum_all : HasSum (fun k : ℤ => c k * Ik k) (majorC S H Y A I J η ψ u v) := by
    have h6 := hasSum_sum fun a ha => hasSum_sum fun b hb' =>
      hasSum_sum fun m hm => hasSum_sum fun r hr =>
      hasSum_sum fun n hn => hasSum_sum fun s hs =>
        hterm_has a ha b hb' m hm r hr n hn s hs
    refine h6.congr_fun fun k => ?_
    rw [hIk_eq k]
    simp only [Finset.mul_sum]
  have hIk_bound : ∀ k : ℤ, ‖Ik k‖ ≤ ((1 + |(k : ℝ)|) ^ 2 * E) * (16 * W ^ 3 / Y) := by
    intro k
    refine (norm_setIntegral_le_of_norm_le_const
      ((measure_mono hS).trans_lt isCompact_Icc.measure_lt_top) ?_).trans
      (mul_le_mul_of_nonneg_left (arc_bound W Y hW hY) (by positivity))
    intro θ hθ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ eng H A I J (f k θ) by
      unfold eng; positivity)]
    exact hb k θ hθ
  have hdom : Summable (fun k : ℤ => (‖c k‖ * (1 + |(k : ℝ)|) ^ 2) * (E * (16 * W ^ 3 / Y))) :=
    hc_sum.mul_right (E * (16 * W ^ 3 / Y))
  have hterm_le : ∀ k : ℤ,
      ‖c k * Ik k‖ ≤ (‖c k‖ * (1 + |(k : ℝ)|) ^ 2) * (E * (16 * W ^ 3 / Y)) := by
    intro k
    rw [norm_mul]
    calc ‖c k‖ * ‖Ik k‖
        ≤ ‖c k‖ * (((1 + |(k : ℝ)|) ^ 2 * E) * (16 * W ^ 3 / Y)) :=
          mul_le_mul_of_nonneg_left (hIk_bound k) (norm_nonneg _)
      _ = (‖c k‖ * (1 + |(k : ℝ)|) ^ 2) * (E * (16 * W ^ 3 / Y)) := by ring
  have hnorm_sum : Summable (fun k : ℤ => ‖c k * Ik k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom
  rw [← hsum_all.tsum_eq]
  have hnonneg : 0 ≤ E * (16 * W ^ 3 / Y) := by positivity
  calc ‖∑' k : ℤ, c k * Ik k‖
      ≤ ∑' k : ℤ, ‖c k * Ik k‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℤ, (‖c k‖ * (1 + |(k : ℝ)|) ^ 2) * (E * (16 * W ^ 3 / Y)) :=
        hnorm_sum.tsum_le_tsum hterm_le hdom
    _ = (∑' k : ℤ, ‖c k‖ * (1 + |(k : ℝ)|) ^ 2) * (E * (16 * W ^ 3 / Y)) := tsum_mul_right
    _ ≤ ((∑' k : ℤ, ‖c k‖ * (1 + |(k : ℝ)|) ^ 2) + 1) * (E * (16 * W ^ 3 / Y)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hnonneg

/- Elementary arithmetic -/

theorem prod_sub_one_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hm : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
    have hm2 : 2 ≤ m := hs m (mem_insert_self m s)
    have hcard : s.card ≤ m - 2 := by
      have hsub : s ⊆ Ico 2 m := fun p hp => mem_Ico.mpr ⟨hs' p hp, hlt p hp⟩
      have := card_le_card hsub
      rwa [Nat.card_Ico] at this
    rw [prod_insert hm, prod_insert hm, card_insert_of_notMem hm]
    have h1 := ih hs'
    set X := ∏ p ∈ s, (p - 1)
    calc m * ∏ p ∈ s, p ≤ m * ((s.card + 1) * X) := Nat.mul_le_mul_left m h1
      _ ≤ (s.card + 1 + 1) * ((m - 1) * X) := by
        have : m * (s.card + 1) ≤ (s.card + 1 + 1) * (m - 1) := by
          obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
          have : s.card ≤ t := by omega
          rw [show t + 2 - 1 = t + 1 by omega]
          nlinarith
        calc m * ((s.card + 1) * X) = (m * (s.card + 1)) * X := by ring
          _ ≤ ((s.card + 1 + 1) * (m - 1)) * X := Nat.mul_le_mul_right X this
          _ = _ := by ring

theorem le_totient_mul (n : ℕ) : n ≤ n.totient * (n.primeFactors.card + 1) := by
  rcases Nat.eq_zero_or_pos n with h | hn
  · simp [h]
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := prod_sub_one_bound n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h3 : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
  have : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (n.totient * (n.primeFactors.card + 1)) * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← h1]
    calc n.totient * ∏ p ∈ n.primeFactors, p ≤
        n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this h3

theorem card_primeFactors_le_log (n : ℕ) (hn : 0 < n) : n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem natlog_le_real (n : ℕ) (hn : 0 < n) : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h2 : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h1
  have h3 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]

/-- `Q ≤ φ(Q) (2 log Q + 1)`. -/
theorem totient_lower (Q : ℕ) (hQ : 0 < Q) :
    (Q : ℝ) ≤ (Q.totient : ℝ) * (2 * Real.log Q + 1) := by
  have h1 : (Q : ℝ) ≤ (Q.totient : ℝ) * ((Q.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast le_totient_mul Q
  have h2 : (Q.primeFactors.card : ℝ) ≤ 2 * Real.log Q :=
    (by exact_mod_cast card_primeFactors_le_log Q hQ : (Q.primeFactors.card : ℝ) ≤ Nat.log 2 Q).trans
      (natlog_le_real Q hQ)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem sum_inv_divisors_le (R : ℕ) :
    (∑ d ∈ R.divisors, (1 : ℝ) / d) ≤ 1 + Real.log R := by
  have hsub : R.divisors ⊆ Icc 1 R := by
    intro d hd
    obtain ⟨hdR, hR⟩ := Nat.mem_divisors.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdR (Nat.pos_of_ne_zero hR),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hR) hdR⟩
  calc _ ≤ ∑ d ∈ Icc 1 R, (1 : ℝ) / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic R : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast
      refine sum_congr rfl fun d _ => by ring
    _ ≤ _ := harmonic_le_one_add_log R

theorem card_divset_le (J : Finset ℕ) (T d : ℕ) (hJ : J ⊆ Ioc T (2 * T)) (hd : 0 < d) :
    ((divset J d).card : ℝ) ≤ 2 * T / d := by
  have h1 : (divset J d).card ≤ (J.filter (fun n => d ∣ n)).card := card_image_le
  have h2 : J.filter (fun n => d ∣ n) ⊆ (Ioc 0 (2 * T)).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨hnJ, hdn⟩ := mem_filter.mp hn
    obtain ⟨h3, h4⟩ := mem_Ioc.mp (hJ hnJ)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h4⟩, hdn⟩
  have h3 := card_le_card h2
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h3
  have h4 : ((divset J d).card : ℝ) ≤ ((2 * T / d : ℕ) : ℝ) := by exact_mod_cast h1.trans h3
  refine h4.trans ?_
  have := Nat.cast_div_le (α := ℝ) (m := 2 * T) (n := d)
  push_cast at this
  exact this

/- One layer -/

theorem layer_bound {Q : ℕ} [NeZero Q] (a i j : Finset ℕ) (w u v : ℕ → ℂ)
    (S : Finset (DirichletCharacter ℂ Q)) (Y M P Z s Tj : ℝ) (X : ℕ)
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hP : 0 ≤ P) (hZ : 0 < Z) (hTj : 0 ≤ Tj)
    (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hacard : (a.card : ℝ) ≤ 4 * Y)
    (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (hv : ∀ l ∈ j, ‖v l‖ ≤ P) (hjc : (j.card : ℝ) ≤ Tj)
    (hmn : ∀ m ∈ i, ∀ l ∈ j, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l ≤ 4 * Q)
    (hS : (S.card : ℝ) ≤ s) (hUS : ∀ χ ∈ S, ‖ch Q i u χ‖ ≤ M / Z)
    (hLS : ∀ χ, χ ∉ S → ‖ch Q a w χ‖ ≤ Y / Z) :
    layer Q a i j w u v ≤ (Y / Z) ^ 2 * (4 * P ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) +
      (Q.totient : ℝ)⁻¹ * (s * (4 * Y * (M / Z) * (P * Tj)) ^ 2) := by
  have hL : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ‖ ≤ 4 * Y := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ a, (1 : ℝ) := sum_le_sum fun b hb => by
            rw [norm_mul]
            exact mul_le_one₀ (hw b hb) (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      _ = a.card := by simp
      _ ≤ _ := hacard
  have hV : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q j v χ‖ ≤ P * Tj := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ j, P := sum_le_sum fun b hb => by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
              (hv b hb)
      _ = j.card * P := by simp
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hjc hP
  let c : ℝ := (4 * Y * (M / Z) * (P * Tj)) ^ 2
  have hpt : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2 ≤
      (Y / Z) ^ 2 * ‖ch Q i u χ * ch Q j v χ‖ ^ 2 + (if χ ∈ S then c else 0) := by
    intro χ
    by_cases h : χ ∈ S
    · rw [if_pos h]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [norm_mul, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      gcongr
      · exact hL χ
      · exact hUS χ h
      · exact hV χ
    · rw [if_neg h, add_zero, mul_assoc, norm_mul, mul_pow]
      gcongr
      exact hLS χ h
  have hpair := fiber_pair_bound Q X i j u v P hP hu hv hmn
  have hsum : (∑ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2) ≤
      (Y / Z) ^ 2 * (∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) + s * c := by
    refine (sum_le_sum fun χ _ => hpt χ).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    gcongr
  unfold layer
  have hφ : 0 ≤ (Q.totient : ℝ)⁻¹ := by positivity
  calc (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2
      ≤ (Q.totient : ℝ)⁻¹ * ((Y / Z) ^ 2 *
          (∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) + s * c) :=
        mul_le_mul_of_nonneg_left hsum hφ
    _ = (Y / Z) ^ 2 * ((Q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) +
        (Q.totient : ℝ)⁻¹ * (s * c) := by ring
    _ ≤ _ := by gcongr

/- All layers -/

theorem cell_bound (q N : ℕ) [NeZero q] [NeZero N] (a i j : Finset ℕ) (w u v : ℕ → ℂ)
    (Y M T : ℕ) (P Z : ℝ) (hY : 1 ≤ Y) (hP : 100 ≤ P) (hZ : 0 < Z)
    (ha : a ⊆ Icc Y (4 * Y)) (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hab : ∀ b ∈ a, b.Coprime (q * N))
    (hi : i ⊆ Ioc M (2 * M)) (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (him : ∀ m ∈ i, m.Coprime (q * N))
    (hj : j ⊆ Ioc T (2 * T)) (hv : ∀ n, ‖v n‖ ≤ P)
    (hMT : M * T ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M * T → (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hphi : ∀ Q : ℕ, 0 < Q → Q ∣ q * N → (Q : ℝ) ≤ Q.totient * P)
    (hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P)
    (hq : (q : ℝ) ≤ P)
    (hU : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ ∈ exc q N Q, ‖ch Q i u χ‖ ≤ M / Z)
    (hL : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ, χ ∉ exc q N Q → ‖ch Q a w χ‖ ≤ Y / Z) :
    eng (q * N) a i j (fun b m n => w b * u m * v n) ≤
      P ^ 7 * (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hR : 0 < q * N := Nat.mul_pos hq0 hN0
  have hP0 : 0 < P := by linarith
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMTr : (M : ℝ) * T ≤ N := by exact_mod_cast hMT
  have hacard : (a.card : ℝ) ≤ 4 * Y := by
    have h := card_le_card ha
    rw [Nat.card_Icc] at h
    have : a.card ≤ 4 * Y := by omega
    exact_mod_cast this
  rw [fiber_eq (q * N) a i j w u v hR hab him]
  let cst : ℝ := (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2
  have hcst : 0 ≤ cst := by positivity
  have hlay : ∀ d ∈ (q * N).divisors, lay (q * N) d a i j w u v ≤ P ^ 6 * cst * (1 / d) := by
    intro d hd
    obtain ⟨hdR, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdR hR
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    set Q := q * N / d with hQdef
    have hQ0 : 0 < Q := Nat.div_pos (Nat.le_of_dvd hR hdR) hd0
    have hdQ : d * Q = q * N := Nat.mul_div_cancel' hdR
    have hQR : Q ∣ q * N := ⟨d, by rw [← hdQ, mul_comm]⟩
    haveI : NeZero Q := ⟨hQ0.ne'⟩
    have hQr : (Q : ℝ) * d = q * N := by
      have : ((d * Q : ℕ) : ℝ) = ((q * N : ℕ) : ℝ) := by rw [hdQ]
      push_cast at this; linarith
    unfold lay
    rw [dif_neg hQ0.ne']
    let X := 4 * M * T / d
    have hXr : (X : ℝ) ≤ 4 * M * T / d := by
      have := Nat.cast_div_le (α := ℝ) (m := 4 * M * T) (n := d)
      push_cast at this
      exact this
    have hmn' : ∀ m ∈ i, ∀ l ∈ divset j d, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l ≤ 4 * Q := by
      intro m hm l hl
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hl
      obtain ⟨hnj, hdn⟩ := mem_filter.mp hn
      obtain ⟨hm1, hm2⟩ := mem_Ioc.mp (hi hm)
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp (hj hnj)
      have he : m * (n / d) * d = m * n := by rw [mul_assoc, Nat.div_mul_cancel hdn]
      have hmn4 : m * n ≤ 4 * M * T := by
        calc m * n ≤ (2 * M) * (2 * T) := Nat.mul_le_mul hm2 hn2
          _ = 4 * M * T := by ring
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < m * n := Nat.mul_pos (by omega) (by omega)
        exact Nat.pos_of_mul_pos_right (show 0 < m * (n / d) * d by omega)
      · apply (Nat.le_div_iff_mul_le hd0).mpr
        rw [he]
        exact hmn4
      · have h1 : m * (n / d) * d ≤ 4 * Q * d := by
          rw [he]
          calc m * n ≤ 4 * (M * T) := by simpa [mul_assoc] using hmn4
            _ ≤ 4 * N := Nat.mul_le_mul_left 4 hMT
            _ ≤ 4 * (q * N) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left N hq0)
            _ = 4 * (d * Q) := by rw [hdQ]
            _ = 4 * Q * d := by ring
        exact Nat.le_of_mul_le_mul_right h1 hd0
    have hjc := card_divset_le j T d hj hd0
    have hlb := layer_bound a i (divset j d) w u (fun l => v (d * l)) (exc q N Q)
      (Y : ℝ) (M : ℝ) P Z P (2 * T / d) X (by positivity) (by positivity) hP0.le hZ
      (by positivity) hw hacard hu (fun l _ => hv _) hjc hmn'
      ((exc_card q N Q hQR).trans hq) (hU Q hQR) (hL Q hQR)
    refine hlb.trans ?_
    have hDX := hD X (Nat.div_le_self _ _)
    have hφ : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ0
    have hφ' : (Q.totient : ℝ)⁻¹ ≤ P * d / N := by
      have h1 := hphi Q hQ0 hQR
      rw [inv_le_iff_one_le_mul₀ hφ]
      have hqN : (N : ℝ) ≤ Q * d := by
        rw [hQr]
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
        nlinarith
      calc (1 : ℝ) = N / N := (div_self hNr.ne').symm
        _ ≤ (Q * d) / N := by gcongr
        _ ≤ (Q.totient * P) * d / N := by gcongr
        _ = _ := by ring
    have t1 : (Y / Z : ℝ) ^ 2 * (4 * P ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤
        16 * P ^ 5 * cst * (1 / d) := by
      calc _ ≤ (Y / Z : ℝ) ^ 2 * (4 * P ^ 2 * ((4 * M * T / d) * P ^ 3)) := by
            gcongr
            exact hDX.trans (mul_le_mul_of_nonneg_right hXr (by positivity))
        _ = _ := by simp only [cst]; field_simp; ring
    have t2 : (Q.totient : ℝ)⁻¹ * (P * (4 * Y * (M / Z) * (P * (2 * T / d))) ^ 2) ≤
        64 * P ^ 4 * cst * (1 / d) := by
      calc _ ≤ (P * d / N) * (P * (4 * Y * (M / Z) * (P * (2 * T / d))) ^ 2) :=
            mul_le_mul_of_nonneg_right hφ' (by positivity)
        _ = 64 * P ^ 4 * cst * (1 / d) * ((M * T) / N) := by
            simp only [cst]; field_simp; ring
        _ ≤ 64 * P ^ 4 * cst * (1 / d) * 1 := by
            gcongr
            rw [div_le_one hNr]; exact hMTr
        _ = _ := by ring
    have hP2 : 16 * P ^ 5 + 64 * P ^ 4 ≤ P ^ 6 := by
      have h4 : 0 ≤ P ^ 4 := by positivity
      have h5 : 16 * P + 64 ≤ P ^ 2 := by nlinarith
      calc 16 * P ^ 5 + 64 * P ^ 4 = P ^ 4 * (16 * P + 64) := by ring
        _ ≤ P ^ 4 * P ^ 2 := mul_le_mul_of_nonneg_left h5 h4
        _ = P ^ 6 := by ring
    calc _ ≤ 16 * P ^ 5 * cst * (1 / d) + 64 * P ^ 4 * cst * (1 / d) := add_le_add t1 t2
      _ = (16 * P ^ 5 + 64 * P ^ 4) * (cst * (1 / d)) := by ring
      _ ≤ P ^ 6 * (cst * (1 / d)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ (q * N).divisors, P ^ 6 * cst * (1 / d) := sum_le_sum hlay
    _ = P ^ 6 * cst * ∑ d ∈ (q * N).divisors, (1 : ℝ) / d := by rw [mul_sum]
    _ ≤ P ^ 6 * cst * P := by gcongr
    _ = _ := by simp only [cst]; ring

end KcThm16Maj
