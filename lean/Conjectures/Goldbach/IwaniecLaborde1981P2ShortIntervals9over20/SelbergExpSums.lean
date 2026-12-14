import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergWeights
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.SelbergPoisson

open Finset BigOperators MeasureTheory

namespace IwaniecLaborde

noncomputable section

/-! ### Dyadic exponential sum bound via Abel summation and van der Corput `(1/2, 1/2)` -/

lemma dyadic_Ioc_bound {C : ℝ} (hC : 0 < C)
    (hvdc : ∀ (A : ℝ) (N N₁ : ℕ), 0 < A → 1 ≤ N → N < N₁ → N₁ ≤ 2 * N →
      ‖∑ n ∈ Finset.Ioc N N₁, eC (A / (n : ℝ))‖ ≤
        C * (Real.sqrt (A / (N : ℝ)) + ((N : ℝ) ^ 2) / A))
    {A L_lo U_hi : ℝ} {K₀ K₁ : ℕ} {φ : ℕ → ℝ}
    (hA : 0 < A) (hL : 2 ≤ L_lo) (hK₀ : ⌈L_lo⌉₊ ≤ K₀) (hK₁U : (K₁ : ℝ) ≤ U_hi)
    (hφ_nn : ∀ k ∈ Finset.Icc K₀ K₁, 0 ≤ φ k)
    (hφ_le : ∀ k ∈ Finset.Icc K₀ K₁, φ k ≤ 1 / (k : ℝ))
    (hφ_dec : ∀ k, K₀ ≤ k → k < K₁ → φ (k + 1) ≤ φ k) :
    ‖∑ k ∈ Finset.Icc K₀ K₁, (φ k : ℂ) * eC (A / (k : ℝ))‖ ≤
      ((Nat.log 2 K₁ + 1 : ℕ) : ℝ) * C *
        (Real.sqrt (2 * A / L_lo) * (2 / L_lo) + U_hi / A) := by
  by_cases hle : K₀ ≤ K₁
  · have hK₀2 : 2 ≤ K₀ := le_trans (Nat.le_ceil L_lo |> fun h => by
      have : (2 : ℝ) ≤ (⌈L_lo⌉₊ : ℝ) := by linarith
      exact_mod_cast this) hK₀
    set M₀ : ℕ := K₀ - 1
    have hM₀1 : 1 ≤ M₀ := by omega
    have hM₀_ge : L_lo / 2 ≤ (M₀ : ℝ) := by
      have h1 : L_lo ≤ (K₀ : ℝ) := (Nat.le_ceil L_lo).trans (by exact_mod_cast hK₀)
      have h2 : (K₀ : ℝ) = (M₀ : ℝ) + 1 := by exact_mod_cast (show K₀ = M₀ + 1 by omega)
      linarith
    have hIcc_eq : Finset.Icc K₀ K₁ = Finset.Ioc M₀ K₁ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc_eq]
    set J : ℕ := Nat.log 2 K₁ + 1
    let N : ℕ → ℕ := fun j => min (2 ^ j * M₀) K₁
    have hN0 : N 0 = M₀ := by simp [N]; omega
    have hNJ : N J = K₁ := by
      simp only [N, J, min_eq_right_iff]
      have hlt : K₁ < 2 ^ (Nat.log 2 K₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) K₁
      calc K₁ ≤ 2 ^ (Nat.log 2 K₁ + 1) := hlt.le
        _ = 2 ^ (Nat.log 2 K₁ + 1) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (Nat.log 2 K₁ + 1) * M₀ := Nat.mul_le_mul_left _ hM₀1
    have hN_mono : ∀ j, N j ≤ N (j + 1) := fun j => by
      simp only [N]
      exact min_le_min (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))) le_rfl
    have hsplit : ∑ k ∈ Finset.Ioc M₀ K₁, (φ k : ℂ) * eC (A / (k : ℝ)) =
        ∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ioc (N j) (N (j + 1)), (φ k : ℂ) * eC (A / (k : ℝ)) := by
      have haux : ∀ m : ℕ, ∑ k ∈ Finset.Ioc (N 0) (N m), (φ k : ℂ) * eC (A / (k : ℝ)) =
          ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ioc (N j) (N (j + 1)), (φ k : ℂ) * eC (A / (k : ℝ)) := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih]
          have h0n : N 0 ≤ N n := by
            clear ih; induction n with
            | zero => exact le_rfl
            | succ t iht => exact le_trans iht (hN_mono t)
          have hnn1 : N n ≤ N (n + 1) := hN_mono n
          have hunion : Finset.Ioc (N 0) (N (n + 1)) =
              Finset.Ioc (N 0) (N n) ∪ Finset.Ioc (N n) (N (n + 1)) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ioc (N 0) (N n)) (Finset.Ioc (N n) (N (n + 1))) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            simp only [Finset.mem_Ioc] at h1 h2; omega
          rw [hunion, Finset.sum_union hdisj]
      rw [← hN0, ← hNJ]
      exact haux J
    rw [hsplit]
    have hblock : ∀ j ∈ Finset.range J,
        ‖∑ k ∈ Finset.Ioc (N j) (N (j + 1)), (φ k : ℂ) * eC (A / (k : ℝ))‖ ≤
          C * (Real.sqrt (2 * A / L_lo) * (2 / L_lo) + U_hi / A) := by
      intro j _
      by_cases hlt : N j < N (j + 1)
      · have hNj_eq : N j = 2 ^ j * M₀ := by
          have : N j < K₁ := lt_of_lt_of_le hlt (min_le_right _ _)
          simp only [N] at this ⊢
          exact min_eq_left (by omega)
        have hNj_ge_M₀ : M₀ ≤ N j := by
          rw [hNj_eq]
          calc M₀ = 1 * M₀ := (one_mul _).symm
            _ ≤ 2 ^ j * M₀ := Nat.mul_le_mul_right M₀ (Nat.one_le_two_pow)
        have hNj1 : 1 ≤ N j := le_trans hM₀1 hNj_ge_M₀
        have hNj_le_2 : N (j + 1) ≤ 2 * N j := by
          calc N (j + 1) ≤ 2 ^ (j + 1) * M₀ := min_le_left _ _
            _ = 2 * (2 ^ j * M₀) := by ring
            _ = 2 * N j := by rw [hNj_eq]
        have hNj1_le_K₁ : N (j + 1) ≤ K₁ := min_le_right _ _
        have hNj_pos : (0 : ℝ) < (N j : ℝ) := by positivity
        let B : ℝ := C * (Real.sqrt (A / (N j : ℝ)) + ((N j : ℝ) ^ 2) / A)
        have hB_nn : 0 ≤ B := by positivity
        have habel := abel_sum_decreasing_bound hlt hB_nn
          (hφ_nn (N (j + 1)) (Finset.mem_Icc.mpr ⟨by omega, hNj1_le_K₁⟩))
          (fun k hk1 hk2 => hφ_dec k (by omega) (by omega))
          (fun m hm => by
            obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
            exact hvdc A (N j) m hA hNj1 hm1 (le_trans hm2 hNj_le_2))
        have hφ_bd : φ (N j + 1) ≤ 1 / (N j : ℝ) := by
          calc φ (N j + 1) ≤ 1 / ((N j + 1 : ℕ) : ℝ) :=
                hφ_le (N j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            _ ≤ 1 / (N j : ℝ) := one_div_le_one_div_of_le hNj_pos (by push_cast; linarith)
        have hNj_ge_L : L_lo / 2 ≤ (N j : ℝ) := hM₀_ge.trans (by exact_mod_cast hNj_ge_M₀)
        have hNj_le_U : (N j : ℝ) ≤ U_hi :=
          le_trans (by exact_mod_cast (le_trans hlt.le hNj1_le_K₁)) hK₁U
        have h1 : (1 / (N j : ℝ)) ≤ 2 / L_lo := by
          have := one_div_le_one_div_of_le (show (0 : ℝ) < L_lo / 2 by linarith) hNj_ge_L
          rwa [one_div_div] at this
        have h2 : Real.sqrt (A / (N j : ℝ)) ≤ Real.sqrt (2 * A / L_lo) := by
          refine Real.sqrt_le_sqrt ?_
          have hdiv := div_le_div_of_nonneg_left hA.le (show (0 : ℝ) < L_lo / 2 by linarith) hNj_ge_L
          rwa [div_div_eq_mul_div, mul_comm A 2] at hdiv
        calc ‖∑ k ∈ Finset.Ioc (N j) (N (j + 1)), (φ k : ℂ) * eC (A / (k : ℝ))‖
            ≤ φ (N j + 1) * B := habel
          _ ≤ (1 / (N j : ℝ)) * B := mul_le_mul_of_nonneg_right hφ_bd hB_nn
          _ = C * (Real.sqrt (A / (N j : ℝ)) * (1 / (N j : ℝ)) + (N j : ℝ) / A) := by
              simp only [B]; field_simp [hNj_pos.ne', hA.ne']
          _ ≤ C * (Real.sqrt (2 * A / L_lo) * (2 / L_lo) + U_hi / A) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC.le
              · exact mul_le_mul h2 h1 (by positivity) (Real.sqrt_nonneg _)
              · exact div_le_div_of_nonneg_right hNj_le_U hA.le
      · have hempty : Finset.Ioc (N j) (N (j + 1)) = ∅ :=
          Finset.Ioc_eq_empty (not_lt.mpr (le_of_not_gt hlt))
        rw [hempty, Finset.sum_empty, norm_zero]
        have hU0 : 0 ≤ U_hi := le_trans (by positivity : (0 : ℝ) ≤ (K₁ : ℝ)) hK₁U
        positivity
    calc ‖∑ j ∈ Finset.range J, ∑ k ∈ Finset.Ioc (N j) (N (j + 1)), (φ k : ℂ) * eC (A / (k : ℝ))‖
        ≤ ∑ j ∈ Finset.range J,
            ‖∑ k ∈ Finset.Ioc (N j) (N (j + 1)), (φ k : ℂ) * eC (A / (k : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, C * (Real.sqrt (2 * A / L_lo) * (2 / L_lo) + U_hi / A) :=
          Finset.sum_le_sum hblock
      _ = (J : ℝ) * C * (Real.sqrt (2 * A / L_lo) * (2 / L_lo) + U_hi / A) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · have hempty : Finset.Icc K₀ K₁ = ∅ := Finset.Icc_eq_empty hle
    rw [hempty, Finset.sum_empty, norm_zero]
    have hU0 : 0 ≤ U_hi := le_trans (by positivity : (0 : ℝ) ≤ (K₁ : ℝ)) hK₁U
    positivity

lemma T3_inner_Y_bound {C : ℝ} (hC : 0 < C)
    (hvdc : ∀ (A : ℝ) (N N₁ : ℕ), 0 < A → 1 ≤ N → N < N₁ → N₁ ≤ 2 * N →
      ‖∑ n ∈ Finset.Ioc N N₁, eC (A / (n : ℝ))‖ ≤
        C * (Real.sqrt (A / (N : ℝ)) + ((N : ℝ) ^ 2) / A))
    {d h Nmax : ℕ} (hd : Squarefree d) (hh : 1 ≤ h)
    {x y y_lo w t ε : ℝ} (hx : 16 ≤ x) (hy : 0 < y) (hy_le : y ≤ x / 2)
    (hy_lo1 : 1 < y_lo) (hy_lo_w : y_lo < w) (hw_le : w ≤ (Nmax : ℝ)) (hwx : w ≤ x)
    (hdiv_ge : 2 ≤ y_lo / (d : ℝ)) (ht_lo : x - y ≤ t) (ht_hi : t ≤ x) (_hε : 0 < ε) :
    ‖∑ n ∈ ((Finset.Icc 1 Nmax).filter (fun n : ℕ => y_lo ≤ (n : ℝ) ∧ (n : ℝ) < w)).filter
        (fun n : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
        ((((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
          eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ))‖ ≤
      3 * C * (2 * Real.log x + 2) * ((d.divisors.card : ℝ) ^ 2) *
        (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
          ((d : ℝ) * w) / ((h : ℝ) * x)) := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd.ne_zero
  have hw1 : 1 < w := lt_trans hy_lo1 hy_lo_w
  have hlogw : 0 < Real.log w := Real.log_pos hw1
  have ht_ge : x / 2 ≤ t := by linarith
  have hxpos : 0 < x := by linarith
  have htpos : 0 < t := by linarith
  let F : ℕ → ℕ → ℂ := fun v n =>
    if y_lo ≤ (n : ℝ) ∧ (n : ℝ) < w ∧ (h : ℝ) * y * x ^ (-ε) ≤ ((d * n / v : ℕ) : ℝ) then
      ((((v : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
        eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (v : ℝ))
    else 0
  have hlhs :
      ∑ n ∈ ((Finset.Icc 1 Nmax).filter (fun n : ℕ => y_lo ≤ (n : ℝ) ∧ (n : ℝ) < w)).filter
        (fun n : ℕ => (h : ℝ) * y * x ^ (-ε) ≤ (Nat.lcm d n : ℝ)),
        ((((Nat.gcd d n : ℝ) / (n : ℝ)) * (1 - Real.log (n : ℝ) / Real.log w) : ℝ) : ℂ) *
          eC (((h : ℝ) * t / ((d : ℝ) * (n : ℝ))) * (Nat.gcd d n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 Nmax, F (Nat.gcd d n) n := by
    rw [Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hlcm_eq : d * n / Nat.gcd d n = Nat.lcm d n := by
      have hgpos : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_left n (by omega)
      rw [← Nat.gcd_mul_lcm d n, Nat.mul_div_cancel_left _ hgpos]
    simp only [F, hlcm_eq, and_assoc]
  rw [hlhs, sum_gcd_moebius_decomp hd1 F]
  have hterm_va : ∀ v ∈ d.divisors, ∀ a ∈ (d / v).divisors,
      ‖(ArithmeticFunction.moebius a : ℝ) •
        ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k)‖ ≤
      3 * C * (2 * Real.log x + 2) *
        (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
          ((d : ℝ) * w) / ((h : ℝ) * x)) := by
    intro v hv a ha
    have hvd : v ∣ d := (Nat.mem_divisors.mp hv).1
    have hadv : a ∣ d / v := (Nat.mem_divisors.mp ha).1
    have havd : a * v ∣ d := by
      have : a * v ∣ (d / v) * v := mul_dvd_mul_right hadv v
      rwa [Nat.div_mul_cancel hvd] at this
    have hv1 : 1 ≤ v := Nat.pos_of_dvd_of_pos hvd (by omega)
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hadv (Nat.div_pos (Nat.le_of_dvd (by omega) hvd) hv1)
    have hav1 : 1 ≤ a * v := Nat.mul_pos ha1 hv1
    have hav_le_d : a * v ≤ d := Nat.le_of_dvd (by omega) havd
    have hmob : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
      have hasqf : Squarefree a := hd.squarefree_of_dvd (dvd_trans (dvd_mul_right a v) havd)
      rw [ArithmeticFunction.moebius_apply_of_squarefree hasqf]
      push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [norm_smul, Real.norm_eq_abs]
    have hc_pos : (0 : ℝ) < ((a * v : ℕ) : ℝ) := by positivity
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    set L_lo : ℝ := max (y_lo / ((a * v : ℕ) : ℝ))
      ((h : ℝ) * y * x ^ (-ε) / ((a : ℝ) * (d : ℝ)))
    set U_hi : ℝ := w / ((a * v : ℕ) : ℝ)
    have hL2 : 2 ≤ L_lo := by
      refine le_trans hdiv_ge (le_trans ?_ (le_max_left _ _))
      exact div_le_div_of_nonneg_left (by linarith) hc_pos (by exact_mod_cast hav_le_d)
    set K₀ : ℕ := ⌈L_lo⌉₊
    set K₁ : ℕ := ⌈U_hi⌉₊ - 1
    let φ : ℕ → ℝ := fun k =>
      (1 / (k : ℝ)) * (1 - Real.log (((a * v * k : ℕ) : ℝ)) / Real.log w)
    set A : ℝ := (h : ℝ) * t / ((a : ℝ) * (d : ℝ))
    have hA_pos : 0 < A := by positivity
    have hinner_eq : ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k) =
        ((1 / (a : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc K₀ K₁, (φ k : ℂ) * eC (A / (k : ℝ)) := by
      rw [Finset.mul_sum]
      have hflt : (Finset.Icc 1 (Nmax / (a * v))).filter
          (fun k : ℕ => y_lo ≤ ((a * v * k : ℕ) : ℝ) ∧ ((a * v * k : ℕ) : ℝ) < w ∧
            (h : ℝ) * y * x ^ (-ε) ≤ ((d * (a * v * k) / v : ℕ) : ℝ)) =
          Finset.Icc K₀ K₁ := by
        have hUceil1 : 1 ≤ ⌈U_hi⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
          have hU0 : U_hi ≤ 0 := by
            have := Nat.le_ceil U_hi
            rw [h0, Nat.cast_zero] at this
            exact this
          have : 0 < U_hi := div_pos (by linarith) hc_pos
          linarith
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hdivv : d * (a * v * k) / v = a * d * k := by
          have : d * (a * v * k) = v * (a * d * k) := by ring
          rw [this, Nat.mul_div_cancel_left _ (by omega : 0 < v)]
        rw [hdivv]
        have hiff1 : (y_lo ≤ ((a * v * k : ℕ) : ℝ) ∧
            (h : ℝ) * y * x ^ (-ε) ≤ ((a * d * k : ℕ) : ℝ)) ↔ K₀ ≤ k := by
          rw [show K₀ = ⌈L_lo⌉₊ from rfl, Nat.ceil_le, max_le_iff,
            div_le_iff₀ hc_pos, div_le_iff₀ (mul_pos ha_pos hd_pos)]
          push_cast
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        have hiff2 : ((a * v * k : ℕ) : ℝ) < w ↔ k ≤ K₁ := by
          have hlt_iff : ((a * v * k : ℕ) : ℝ) < w ↔ (k : ℝ) < U_hi := by
            rw [show U_hi = w / ((a * v : ℕ) : ℝ) from rfl, lt_div_iff₀ hc_pos]
            push_cast; constructor <;> intro h <;> linarith
          rw [hlt_iff]
          constructor
          · intro hkU
            by_contra hgt; push Not at hgt
            have : ⌈U_hi⌉₊ ≤ k := by omega
            exact not_le_of_gt hkU ((Nat.le_ceil U_hi).trans (by exact_mod_cast this))
          · intro hkle
            by_contra hge; push Not at hge
            have : ⌈U_hi⌉₊ ≤ k := Nat.ceil_le.mpr hge
            omega
        constructor
        · rintro ⟨_, h1, h2, h3⟩
          exact ⟨hiff1.mp ⟨h1, h3⟩, hiff2.mp h2⟩
        · rintro ⟨hk1, hk2⟩
          obtain ⟨h1, h3⟩ := hiff1.mpr hk1
          have h2 := hiff2.mpr hk2
          have hK₀1 : 1 ≤ K₀ := by
            have : (1 : ℝ) ≤ (K₀ : ℝ) := by linarith [Nat.le_ceil L_lo]
            exact_mod_cast this
          have hkle_Nmax : a * v * k ≤ Nmax := by
            have : ((a * v * k : ℕ) : ℝ) ≤ (Nmax : ℝ) := h2.le.trans hw_le
            exact_mod_cast this
          exact ⟨⟨le_trans hK₀1 hk1, (Nat.le_div_iff_mul_le hav1).mpr (by linarith)⟩, h1, h2, h3⟩
      have hlhs' : ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k) =
          ∑ k ∈ (Finset.Icc 1 (Nmax / (a * v))).filter
            (fun k : ℕ => y_lo ≤ ((a * v * k : ℕ) : ℝ) ∧ ((a * v * k : ℕ) : ℝ) < w ∧
              (h : ℝ) * y * x ^ (-ε) ≤ ((d * (a * v * k) / v : ℕ) : ℝ)),
            ((((v : ℝ) / ((a * v * k : ℕ) : ℝ)) *
                (1 - Real.log ((a * v * k : ℕ) : ℝ) / Real.log w) : ℝ) : ℂ) *
              eC (((h : ℝ) * t / ((d : ℝ) * ((a * v * k : ℕ) : ℝ))) * (v : ℝ)) := by
        simp only [F]; rw [Finset.sum_filter]
      rw [hlhs', hflt]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hv0 : (v : ℝ) ≠ 0 := by positivity
      have hamp : (((v : ℝ) / ((a * v * k : ℕ) : ℝ)) *
          (1 - Real.log ((a * v * k : ℕ) : ℝ) / Real.log w) : ℝ) = (1 / (a : ℝ)) * φ k := by
        simp only [φ]; push_cast; field_simp [hv0]
      have hphase : ((h : ℝ) * t / ((d : ℝ) * ((a * v * k : ℕ) : ℝ))) * (v : ℝ) = A / (k : ℝ) := by
        simp only [A]; push_cast; field_simp [hv0]
      rw [hamp, hphase, Complex.ofReal_mul, mul_assoc]
    rw [hinner_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (a : ℝ))]
    have hK₁U : (K₁ : ℝ) ≤ U_hi := by
      by_cases hU0 : ⌈U_hi⌉₊ = 0
      · simp only [K₁, hU0, zero_tsub, Nat.cast_zero]; exact (div_pos (by linarith) hc_pos).le
      · have hlt : (K₁ : ℝ) < U_hi := by
          by_contra hge; push Not at hge
          have : ⌈U_hi⌉₊ ≤ K₁ := Nat.ceil_le.mpr hge
          omega
        exact hlt.le
    have hφ_nn : ∀ k ∈ Finset.Icc K₀ K₁, 0 ≤ φ k := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by
        have : (2 : ℝ) ≤ (K₀ : ℝ) := le_trans hL2 (Nat.le_ceil L_lo)
        have : (2 : ℝ) ≤ (k : ℝ) := this.trans (by exact_mod_cast hk1)
        linarith
      have hkw : ((a * v * k : ℕ) : ℝ) ≤ w := by
        have h1 : (k : ℝ) ≤ U_hi := (by exact_mod_cast hk2 : (k : ℝ) ≤ (K₁ : ℝ)).trans hK₁U
        have := mul_le_mul_of_nonneg_left h1 hc_pos.le
        rw [mul_div_cancel₀ w hc_pos.ne'] at this
        simpa [Nat.cast_mul] using this
      have havk_pos : (0 : ℝ) < ((a * v * k : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_pos hc_pos hkpos
      have hlog : Real.log ((a * v * k : ℕ) : ℝ) / Real.log w ≤ 1 :=
        (div_le_one hlogw).mpr (Real.log_le_log havk_pos hkw)
      exact mul_nonneg (by positivity) (by linarith)
    have hφ_le : ∀ k ∈ Finset.Icc K₀ K₁, φ k ≤ 1 / (k : ℝ) := by
      intro k hk
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
      have hk_ge_A : y_lo ≤ ((a * v * k : ℕ) : ℝ) := by
        have h1 : y_lo / ((a * v : ℕ) : ℝ) ≤ (k : ℝ) :=
          le_trans (le_max_left _ _) ((Nat.le_ceil L_lo).trans (by exact_mod_cast hk1))
        have := mul_le_mul_of_nonneg_left h1 hc_pos.le
        rw [mul_div_cancel₀ y_lo hc_pos.ne'] at this
        simpa [Nat.cast_mul] using this
      have hlog_nn : 0 ≤ Real.log ((a * v * k : ℕ) : ℝ) / Real.log w :=
        div_nonneg (Real.log_nonneg (by linarith)) hlogw.le
      calc φ k = (1 / (k : ℝ)) * (1 - Real.log ((a * v * k : ℕ) : ℝ) / Real.log w) := rfl
        _ ≤ (1 / (k : ℝ)) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / (k : ℝ) := mul_one _
    have hφ_dec : ∀ k, K₀ ≤ k → k < K₁ → φ (k + 1) ≤ φ k := by
      intro k hk1 hk2
      have hkpos : (0 : ℝ) < (k : ℝ) := by
        have : (2 : ℝ) ≤ (K₀ : ℝ) := le_trans hL2 (Nat.le_ceil L_lo)
        have : (2 : ℝ) ≤ (k : ℝ) := this.trans (by exact_mod_cast hk1)
        linarith
      have havk_pos : (0 : ℝ) < ((a * v * k : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_pos hc_pos hkpos
      have havk1_pos : (0 : ℝ) < ((a * v * (k + 1) : ℕ) : ℝ) := by positivity
      have hnn1 : 0 ≤ 1 - Real.log ((a * v * (k + 1) : ℕ) : ℝ) / Real.log w := by
        have hkw : ((a * v * (k + 1) : ℕ) : ℝ) ≤ w := by
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ U_hi :=
            (by exact_mod_cast (show k + 1 ≤ K₁ by omega) : ((k + 1 : ℕ) : ℝ) ≤ (K₁ : ℝ)).trans hK₁U
          have := mul_le_mul_of_nonneg_left h1 hc_pos.le
          rw [mul_div_cancel₀ w hc_pos.ne'] at this
          simpa [Nat.cast_mul] using this
        have hlog : Real.log ((a * v * (k + 1) : ℕ) : ℝ) / Real.log w ≤ 1 :=
          (div_le_one hlogw).mpr (Real.log_le_log havk1_pos hkw)
        linarith
      have hlog_mono : Real.log ((a * v * k : ℕ) : ℝ) ≤ Real.log ((a * v * (k + 1) : ℕ) : ℝ) :=
        Real.log_le_log havk_pos (by exact_mod_cast Nat.mul_le_mul_left (a * v) (Nat.le_succ k))
      have hnum_le : 1 - Real.log ((a * v * (k + 1) : ℕ) : ℝ) / Real.log w ≤
          1 - Real.log ((a * v * k : ℕ) : ℝ) / Real.log w := by
        linarith [div_le_div_of_nonneg_right hlog_mono hlogw.le]
      have hinv_le : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le hkpos (by push_cast; linarith)
      exact mul_le_mul hinv_le hnum_le hnn1 (by positivity)
    have hdyad := dyadic_Ioc_bound hC hvdc hA_pos hL2 le_rfl hK₁U hφ_nn hφ_le hφ_dec
    have hlogK₁ : ((Nat.log 2 K₁ + 1 : ℕ) : ℝ) ≤ 2 * Real.log x + 2 := by
      have hK₁_le_x : (K₁ : ℝ) ≤ x := by
        calc (K₁ : ℝ) ≤ U_hi := hK₁U
          _ ≤ w := div_le_self (by linarith) (by exact_mod_cast hav1)
          _ ≤ x := hwx
      by_cases hK₁0 : K₁ = 0
      · simp only [hK₁0, Nat.log_zero_right, zero_add, Nat.cast_one]
        have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        linarith
      · have hpow : (2 : ℝ) ^ Nat.log 2 K₁ ≤ x := by
          have : (2 ^ Nat.log 2 K₁ : ℕ) ≤ K₁ := Nat.pow_log_le_self 2 hK₁0
          exact le_trans (by exact_mod_cast this) hK₁_le_x
        have h1 : (Nat.log 2 K₁ : ℝ) * Real.log 2 ≤ Real.log x := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
          rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
          linarith
        have h2 : (Nat.log 2 K₁ : ℝ) ≤ 2 * Real.log x := by
          have : (Nat.log 2 K₁ : ℝ) * (1 / 2) ≤ (Nat.log 2 K₁ : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
          linarith
        push_cast; linarith
    have hL_ge_hy : (h : ℝ) * y * x ^ (-ε) / ((a : ℝ) * (d : ℝ)) ≤ L_lo := le_max_right _ _
    have hL_hy_pos : 0 < (h : ℝ) * y * x ^ (-ε) / ((a : ℝ) * (d : ℝ)) := by positivity
    have hterm1 : (1 / (a : ℝ)) * (Real.sqrt (2 * A / L_lo) * (2 / L_lo)) ≤
        3 * (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2)) := by
      have hA_le : A ≤ (h : ℝ) * x / ((a : ℝ) * (d : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi hh_pos.le) (by positivity)
      have h2A_L : 2 * A / L_lo ≤ 2 * (x / y) * x ^ ε := by
        calc 2 * A / L_lo
            ≤ (2 * ((h : ℝ) * x / ((a : ℝ) * (d : ℝ)))) /
                ((h : ℝ) * y * x ^ (-ε) / ((a : ℝ) * (d : ℝ))) :=
              div_le_div₀ (by positivity) (by linarith) hL_hy_pos hL_ge_hy
          _ = 2 * (x / y) * (x ^ (-ε))⁻¹ := by
              field_simp [hh_pos.ne', hy.ne', ha_pos.ne', hd_pos.ne',
                (Real.rpow_pos_of_pos hxpos (-ε)).ne']
          _ = 2 * (x / y) * x ^ ε := by rw [← Real.rpow_neg hxpos.le, neg_neg]
      have hsqrt_le : Real.sqrt (2 * A / L_lo) ≤
          Real.sqrt 2 * Real.sqrt (x / y) * x ^ (ε / 2) := by
        have hsqx : Real.sqrt (x ^ ε) = x ^ (ε / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 1; ring
        calc Real.sqrt (2 * A / L_lo)
            ≤ Real.sqrt (2 * (x / y) * x ^ ε) := Real.sqrt_le_sqrt h2A_L
          _ = Real.sqrt 2 * Real.sqrt (x / y) * Real.sqrt (x ^ ε) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
          _ = Real.sqrt 2 * Real.sqrt (x / y) * x ^ (ε / 2) := by rw [hsqx]
      have h2_L : 2 / L_lo ≤ 2 * ((a : ℝ) * (d : ℝ) / ((h : ℝ) * y)) * x ^ ε := by
        calc 2 / L_lo
            ≤ 2 / ((h : ℝ) * y * x ^ (-ε) / ((a : ℝ) * (d : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) hL_hy_pos hL_ge_hy
          _ = 2 * ((a : ℝ) * (d : ℝ) / ((h : ℝ) * y)) * (x ^ (-ε))⁻¹ := by
              field_simp [hh_pos.ne', hy.ne', ha_pos.ne', hd_pos.ne',
                (Real.rpow_pos_of_pos hxpos (-ε)).ne']
          _ = 2 * ((a : ℝ) * (d : ℝ) / ((h : ℝ) * y)) * x ^ ε := by
              rw [← Real.rpow_neg hxpos.le, neg_neg]
      have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
        have : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hxpow : x ^ (ε / 2) * x ^ ε = x ^ ((3 : ℝ) * ε / 2) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      calc (1 / (a : ℝ)) * (Real.sqrt (2 * A / L_lo) * (2 / L_lo))
          ≤ (1 / (a : ℝ)) *
              ((Real.sqrt 2 * Real.sqrt (x / y) * x ^ (ε / 2)) *
                (2 * ((a : ℝ) * (d : ℝ) / ((h : ℝ) * y)) * x ^ ε)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hsqrt_le h2_L (by positivity) (by positivity)) (by positivity)
        _ = (2 * Real.sqrt 2) *
              (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * (x ^ (ε / 2) * x ^ ε)) := by
            field_simp [ha_pos.ne', hh_pos.ne', hy.ne']
        _ = (2 * Real.sqrt 2) *
              (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2)) := by
            rw [hxpow]
        _ ≤ 3 * (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2)) := by
            refine mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
    have hterm2 : (1 / (a : ℝ)) * (U_hi / A) ≤ 3 * (((d : ℝ) * w) / ((h : ℝ) * x)) := by
      have hA_ge : (h : ℝ) * (x / 2) / ((a : ℝ) * (d : ℝ)) ≤ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_ge hh_pos.le) (by positivity)
      have h1a : 1 / ((a * v : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hc_pos]; exact_mod_cast hav1
      calc (1 / (a : ℝ)) * (U_hi / A)
          ≤ (1 / (a : ℝ)) * ((w / ((a * v : ℕ) : ℝ)) / ((h : ℝ) * (x / 2) / ((a : ℝ) * (d : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hA_ge) (by positivity)
        _ = (2 / ((a * v : ℕ) : ℝ)) * (((d : ℝ) * w) / ((h : ℝ) * x)) := by
            push_cast; field_simp [ha_pos.ne', hh_pos.ne', hxpos.ne', hd_pos.ne',
              (show (v : ℝ) ≠ 0 by positivity)]
        _ ≤ 2 * (((d : ℝ) * w) / ((h : ℝ) * x)) := by
            have : 2 / ((a * v : ℕ) : ℝ) ≤ 2 := by
              calc 2 / ((a * v : ℕ) : ℝ) = 2 * (1 / ((a * v : ℕ) : ℝ)) := by ring
                _ ≤ 2 * 1 := by gcongr
                _ = 2 := mul_one 2
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ 3 * (((d : ℝ) * w) / ((h : ℝ) * x)) := by
            have : 0 ≤ ((d : ℝ) * w) / ((h : ℝ) * x) := by positivity
            linarith
    calc |(ArithmeticFunction.moebius a : ℝ)| *
          ((1 / (a : ℝ)) * ‖∑ k ∈ Finset.Icc K₀ K₁, (φ k : ℂ) * eC (A / (k : ℝ))‖)
        ≤ 1 * ((1 / (a : ℝ)) * (((Nat.log 2 K₁ + 1 : ℕ) : ℝ) * C *
            (Real.sqrt (2 * A / L_lo) * (2 / L_lo) + U_hi / A))) :=
          mul_le_mul hmob (mul_le_mul_of_nonneg_left hdyad (by positivity))
            (by positivity) zero_le_one
      _ = ((Nat.log 2 K₁ + 1 : ℕ) : ℝ) * C *
            ((1 / (a : ℝ)) * (Real.sqrt (2 * A / L_lo) * (2 / L_lo)) + (1 / (a : ℝ)) * (U_hi / A)) := by
          ring
      _ ≤ (2 * Real.log x + 2) * C *
            (3 * (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2)) +
              3 * (((d : ℝ) * w) / ((h : ℝ) * x))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlogK₁ hC.le) (add_le_add hterm1 hterm2)
            (by positivity) (by have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith); positivity)
      _ = 3 * C * (2 * Real.log x + 2) *
            (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
              ((d : ℝ) * w) / ((h : ℝ) * x)) := by ring
  set M : ℝ := 3 * C * (2 * Real.log x + 2) *
    (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
      ((d : ℝ) * w) / ((h : ℝ) * x))
  have hM_nn : 0 ≤ M := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)
    positivity
  calc ‖∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors,
          (ArithmeticFunction.moebius a : ℝ) •
            ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k)‖
      ≤ ∑ v ∈ d.divisors, ‖∑ a ∈ (d / v).divisors,
          (ArithmeticFunction.moebius a : ℝ) •
            ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k)‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors,
          ‖(ArithmeticFunction.moebius a : ℝ) •
            ∑ k ∈ Finset.Icc 1 (Nmax / (a * v)), F v (a * v * k)‖ :=
        Finset.sum_le_sum fun v _ => norm_sum_le _ _
    _ ≤ ∑ v ∈ d.divisors, ∑ _a ∈ (d / v).divisors, M :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => hterm_va v hv a ha
    _ = (∑ v ∈ d.divisors, ((d / v).divisors.card : ℝ)) * M := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d.divisors.card : ℝ) ^ 2) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM_nn
        calc ∑ v ∈ d.divisors, ((d / v).divisors.card : ℝ)
            ≤ ∑ _v ∈ d.divisors, (d.divisors.card : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hsub : (d / v).divisors ⊆ d.divisors :=
                Nat.divisors_subset_of_dvd hd.ne_zero (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hv).1)
              exact_mod_cast Finset.card_le_card hsub
          _ = (d.divisors.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, sq]
    _ = 3 * C * (2 * Real.log x + 2) * ((d.divisors.card : ℝ) ^ 2) *
          (((d : ℝ) / ((h : ℝ) * y)) * Real.sqrt (x / y) * x ^ ((3 : ℝ) * ε / 2) +
            ((d : ℝ) * w) / ((h : ℝ) * x)) := by simp only [M]; ring

end

end IwaniecLaborde
