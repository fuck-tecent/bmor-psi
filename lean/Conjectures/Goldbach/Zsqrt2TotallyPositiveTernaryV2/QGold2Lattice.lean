import Mathlib
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Arithmetic
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Torus

namespace QGold2Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory Finset

noncomputable section

/-! ### Section 1: Hyperbolic angle `theta`, conjugation `star`, and sectors -/

/-- The normalized hyperbolic angle `log(emb1 z / emb2 z) / (4 * log phi)` for `QGold`. -/
def theta (z : QGold) : ℝ :=
  Real.log (emb1 z / emb2 z) / (4 * Real.log phi)

lemma four_log_phi_pos : 0 < 4 * Real.log phi := by
  have := log_phi_pos; linarith

lemma theta_one : theta 1 = 0 := by
  simp [theta, emb1_one, emb2_one]

lemma theta_mul {x y : QGold} (hx : IsTP x) (hy : IsTP y) :
    theta (x * y) = theta x + theta y := by
  unfold theta
  rw [emb1_mul, emb2_mul, mul_div_mul_comm,
    Real.log_mul (div_pos hx.emb1_pos hx.emb2_pos).ne' (div_pos hy.emb1_pos hy.emb2_pos).ne', add_div]

lemma theta_epsZpow (k : ℤ) : theta (epsZpow k) = (k : ℝ) := by
  unfold theta
  rw [emb1_epsZpow, emb2_epsZpow, ← zpow_sub₀ phi_pos.ne']
  have he : 2 * k - -(2 * k) = 4 * k := by ring
  rw [he, ← Real.rpow_intCast phi (4 * k), Real.log_rpow phi_pos]
  push_cast
  have hne : Real.log phi ≠ 0 := log_phi_pos.ne'
  field_simp [hne]

lemma theta_epsZpow_mul (k : ℤ) {x : QGold} (hx : IsTP x) :
    theta (epsZpow k * x) = (k : ℝ) + theta x := by
  rw [theta_mul (isTP_epsZpow k) hx, theta_epsZpow]

lemma emb1_div_emb2_eq_phi_rpow {z : QGold} (hz : IsTP z) :
    emb1 z / emb2 z = phi ^ (4 * theta z) := by
  have hpos : 0 < emb1 z / emb2 z := div_pos hz.emb1_pos hz.emb2_pos
  rw [Real.rpow_def_of_pos phi_pos]
  have hmul : Real.log phi * (4 * theta z) = Real.log (emb1 z / emb2 z) := by
    unfold theta
    have hne : Real.log phi ≠ 0 := log_phi_pos.ne'
    field_simp [hne]
  rw [hmul, Real.exp_log hpos]

lemma isPrimary_iff_theta {z : QGold} :
    IsPrimary z ↔ IsTP z ∧ 0 ≤ theta z ∧ theta z < 1 := by
  constructor
  · intro hz
    refine ⟨hz.isTP, ?_, ?_⟩
    · unfold theta
      apply div_nonneg _ four_log_phi_pos.le
      exact Real.log_nonneg ((one_le_div hz.emb2_pos).mpr hz.2.1)
    · unfold theta
      rw [div_lt_one four_log_phi_pos]
      have h1 : emb1 z / emb2 z < phi ^ 4 := (div_lt_iff₀ hz.emb2_pos).mpr hz.2.2
      have h2 := Real.log_lt_log (div_pos hz.emb1_pos hz.emb2_pos) h1
      rwa [Real.log_pow] at h2
  · rintro ⟨htp, h0, h1⟩
    refine ⟨htp, ?_, ?_⟩
    · have hlog : 0 ≤ Real.log (emb1 z / emb2 z) := by
        unfold theta at h0
        exact (div_nonneg_iff.mp h0).resolve_right (fun h => by linarith [four_log_phi_pos]) |>.1
      have hdiv : 1 ≤ emb1 z / emb2 z := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_zero, Real.exp_log (div_pos htp.emb1_pos htp.emb2_pos)] at this
      exact (one_le_div htp.emb2_pos).mp hdiv
    · have hlog : Real.log (emb1 z / emb2 z) < 4 * Real.log phi := by
        unfold theta at h1
        exact (div_lt_one four_log_phi_pos).mp h1
      have hdiv : emb1 z / emb2 z < phi ^ 4 := by
        have := Real.exp_lt_exp.mpr hlog
        rw [Real.exp_log (div_pos htp.emb1_pos htp.emb2_pos)] at this
        have hp4 : Real.exp (4 * Real.log phi) = phi ^ 4 := by
          rw [show (4 : ℝ) * Real.log phi = Real.log (phi ^ 4) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos phi_pos 4)]
        linarith
      exact (div_lt_iff₀ htp.emb2_pos).mp hdiv

lemma emb1_star (z : QGold) : emb1 (star z) = emb2 z := by
  simp only [emb1, emb2, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, Int.cast_add,
    Int.cast_neg, Int.cast_mul, Int.cast_ofNat, one_mul]
  linear_combination -(z.im : ℝ) * phi_add_phiBar

lemma emb2_star (z : QGold) : emb2 (star z) = emb1 z := by
  simp only [emb1, emb2, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, Int.cast_add,
    Int.cast_neg, Int.cast_mul, Int.cast_ofNat, one_mul]
  linear_combination -(z.im : ℝ) * phi_add_phiBar

lemma isTP_star_iff (z : QGold) : IsTP (star z) ↔ IsTP z := by
  simp only [isTP_iff_emb, emb1_star, emb2_star, and_comm]

lemma qnorm_star (z : QGold) : qnorm (star z) = qnorm z := by
  simp [qnorm, QuadraticAlgebra.norm_star]

lemma theta_star {z : QGold} (hz : IsTP z) : theta (star z) = -theta z := by
  unfold theta
  rw [emb1_star, emb2_star, Real.log_div hz.emb2_pos.ne' hz.emb1_pos.ne',
    Real.log_div hz.emb1_pos.ne' hz.emb2_pos.ne']
  ring

/-- A generous integer box containing every `IsTP z` with `qnorm z ≤ X` and `-2 ≤ theta z ≤ 2`. -/
def qSectorBox (X : ℝ) : Finset QGold :=
  let B : ℤ := 162 * (⌊Real.sqrt X⌋₊ + 1)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).image (fun p => (⟨p.1, p.2⟩ : QGold))

/-- Hyperbolic sector `{z ∈ QGold | IsTP z ∧ qnorm z ≤ X ∧ α ≤ theta z < β}`. -/
def qSector (X α β : ℝ) : Finset QGold :=
  (qSectorBox X).filter (fun z => IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β)

lemma mem_qSector {X α β : ℝ} (hX : 0 ≤ X) (hα : -2 ≤ α) (hβ : β ≤ 2) {z : QGold} :
    z ∈ qSector X α β ↔ IsTP z ∧ (qnorm z : ℝ) ≤ X ∧ α ≤ theta z ∧ theta z < β := by
  simp only [qSector, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨htp, hle, hta, htb⟩
  have h1 : 0 < emb1 z := htp.emb1_pos
  have h2 : 0 < emb2 z := htp.emb2_pos
  have hprod : emb1 z * emb2 z = (qnorm z : ℝ) := htp.norm_eq_qnorm.symm
  have hrat : emb1 z / emb2 z = phi ^ (4 * theta z) := emb1_div_emb2_eq_phi_rpow htp
  have hphi4_lt : phi ^ (4 : ℝ) < 81 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlt : phi ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ phi_lt_three phi_pos.le (by norm_num)
    linarith
  have hphi8_lt : phi ^ (8 : ℝ) < 6561 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlt : phi ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ phi_lt_three phi_pos.le (by norm_num)
    linarith
  have he1_le : emb1 z ≤ 81 * Real.sqrt X := by
    have hsq : (emb1 z) ^ 2 ≤ (81 * Real.sqrt X) ^ 2 := by
      have hr : emb1 z / emb2 z ≤ phi ^ (8 : ℝ) := by
        rw [hrat]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by linarith)
      have he12 : (emb1 z) ^ 2 = (emb1 z / emb2 z) * (emb1 z * emb2 z) := by
        field_simp [h2.ne']
      rw [he12, hprod, mul_pow, Real.sq_sqrt hX]
      have h1 : (emb1 z / emb2 z) * (qnorm z : ℝ) ≤ 6561 * X := by
        have := mul_le_mul (hr.trans hphi8_lt.le) hle (Nat.cast_nonneg _) (by norm_num)
        exact this
      linarith
    nlinarith [Real.sqrt_nonneg X]
  have he2_le : emb2 z ≤ 81 * Real.sqrt X := by
    have hsq : (emb2 z) ^ 2 ≤ (81 * Real.sqrt X) ^ 2 := by
      have hr : emb2 z / emb1 z ≤ phi ^ (8 : ℝ) := by
        have hinv : emb2 z / emb1 z = (emb1 z / emb2 z)⁻¹ := by field_simp [h1.ne', h2.ne']
        rw [hinv, hrat, ← Real.rpow_neg phi_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by linarith)
      have he22 : (emb2 z) ^ 2 = (emb2 z / emb1 z) * (emb1 z * emb2 z) := by
        field_simp [h1.ne']
      rw [he22, hprod, mul_pow, Real.sq_sqrt hX]
      have h1' : (emb2 z / emb1 z) * (qnorm z : ℝ) ≤ 6561 * X :=
        mul_le_mul (hr.trans hphi8_lt.le) hle (Nat.cast_nonneg _) (by norm_num)
      linarith
    nlinarith [Real.sqrt_nonneg X]
  have hfl : Real.sqrt X ≤ (⌊Real.sqrt X⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hre : |(z.re : ℝ)| ≤ 162 * ((⌊Real.sqrt X⌋₊ : ℝ) + 1) := by
    rw [re_eq_emb_comb, abs_div, abs_of_pos sqrt8_pos, div_le_iff₀ sqrt8_pos]
    have hnum : |phi * emb2 z - phiBar * emb1 z| ≤ 3 * emb2 z + emb1 z := by
      calc |phi * emb2 z - phiBar * emb1 z|
          ≤ |phi * emb2 z| + |phiBar * emb1 z| := abs_sub _ _
        _ = phi * emb2 z + (-phiBar) * emb1 z := by
            rw [abs_mul, abs_mul, abs_of_pos phi_pos, abs_of_pos h2,
              abs_of_neg phiBar_neg, abs_of_pos h1]
        _ ≤ 3 * emb2 z + emb1 z := by nlinarith [phi_lt_three, neg_one_lt_phiBar]
    nlinarith [sqrt8_gt_two]
  have him : |(z.im : ℝ)| ≤ 162 * ((⌊Real.sqrt X⌋₊ : ℝ) + 1) := by
    rw [im_eq_emb_sub, abs_div, abs_of_pos sqrt8_pos, div_le_iff₀ sqrt8_pos]
    have hnum : |emb1 z - emb2 z| ≤ emb1 z + emb2 z := by
      calc |emb1 z - emb2 z| ≤ |emb1 z| + |emb2 z| := abs_sub _ _
        _ = emb1 z + emb2 z := by rw [abs_of_pos h1, abs_of_pos h2]
    nlinarith [sqrt8_gt_two]
  set B : ℤ := 162 * (⌊Real.sqrt X⌋₊ + 1)
  have hreB : |z.re| ≤ B := by
    have : |(z.re : ℝ)| ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
    exact_mod_cast this
  have himB : |z.im| ≤ B := by
    have : |(z.im : ℝ)| ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
    exact_mod_cast this
  rcases abs_le.mp hreB with ⟨hre1, hre2⟩
  rcases abs_le.mp himB with ⟨him1, him2⟩
  simp only [qSectorBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨z.re, z.im, ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩, by ext <;> rfl⟩

lemma qSector_zero_one_eq_qPrimaryBall {X : ℝ} (hX : 0 ≤ X) :
    qSector X 0 1 = qPrimaryBall ⌊X⌋₊ := by
  ext z
  rw [mem_qSector hX (by norm_num) (by norm_num), mem_qPrimaryBall, isPrimary_iff_theta]
  constructor
  · rintro ⟨htp, hle, h0, h1⟩
    exact ⟨⟨htp, h0, h1⟩, Nat.le_floor hle⟩
  · rintro ⟨⟨htp, h0, h1⟩, hle⟩
    exact ⟨htp, (Nat.cast_le.mpr hle).trans (Nat.floor_le hX), h0, h1⟩

/-! ### Section 2: 1D integer counting and monotone sum-integral bounds -/

/-- Number of integers in a bounded interval `[L, U]` (open, closed, or half-open) is within `1` of `max 0 (U - L)`. -/
lemma int_interval_card_approx {L U : ℝ} (P : ℝ → Prop)
    (hlo : ∀ x, L < x → x < U → P x) (hhi : ∀ x, P x → L ≤ x ∧ x ≤ U) :
    let S := (Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => P (n : ℝ))
    |(S.card : ℝ) - max 0 (U - L)| ≤ 1 := by
  intro S
  by_cases hLU : U ≤ L
  · have hmax : max 0 (U - L) = 0 := max_eq_left (by linarith)
    rw [hmax, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    have hcard : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have haP := hhi (a : ℝ) (Finset.mem_filter.mp ha).2
      have hbP := hhi (b : ℝ) (Finset.mem_filter.mp hb).2
      have heq : (a : ℝ) = (b : ℝ) := by linarith
      exact_mod_cast heq
    exact_mod_cast hcard
  · push Not at hLU
    have hmax : max 0 (U - L) = U - L := max_eq_right (by linarith)
    rw [hmax, abs_le]
    constructor
    · -- Lower bound: U - L - 1 ≤ S.card
      have hsub : Finset.Icc (⌊L⌋ + 1) (⌈U⌉ - 1) ⊆ S := by
        intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        apply hlo
        · have h1 := Int.lt_floor_add_one L
          have h2 : ((⌊L⌋ + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          push_cast at h2; linarith
        · have h1 := Int.ceil_lt_add_one U
          have h2 : (n : ℝ) ≤ ((⌈U⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hn2
          push_cast at h2; linarith
      by_cases hne : ⌊L⌋ + 1 ≤ ⌈U⌉ - 1
      · have hc : (Finset.Icc (⌊L⌋ + 1) (⌈U⌉ - 1)).card ≤ S.card := Finset.card_le_card hsub
        have hcr : ((⌈U⌉ - ⌊L⌋ - 1 : ℤ) : ℝ) ≤ (S.card : ℝ) := by
          have : (Finset.Icc (⌊L⌋ + 1) (⌈U⌉ - 1)).card = (⌈U⌉ - ⌊L⌋ - 1).toNat := by
            rw [Int.card_Icc]; congr 1; omega
          rw [this] at hc
          have hnn : 0 ≤ ⌈U⌉ - ⌊L⌋ - 1 := by omega
          have h1 : (⌈U⌉ - ⌊L⌋ - 1 : ℤ) ≤ (S.card : ℤ) := by omega
          exact_mod_cast h1
        have hfl := Int.floor_le L
        have hcl := Int.le_ceil U
        push_cast at hcr
        linarith
      · have hle : ⌈U⌉ ≤ ⌊L⌋ + 1 := by omega
        have hfl := Int.floor_le L
        have hcl := Int.le_ceil U
        have hleR : (⌈U⌉ : ℝ) ≤ (⌊L⌋ : ℝ) + 1 := by exact_mod_cast hle
        have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
        linarith
    · -- Upper bound: S.card ≤ U - L + 1
      have hsub : S ⊆ Finset.Icc ⌈L⌉ ⌊U⌋ := by
        intro n hn
        have hP := hhi (n : ℝ) (Finset.mem_filter.mp hn).2
        exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hP.1, Int.le_floor.mpr hP.2⟩
      have hc : S.card ≤ (Finset.Icc ⌈L⌉ ⌊U⌋).card := Finset.card_le_card hsub
      by_cases hne : ⌈L⌉ ≤ ⌊U⌋
      · have hcard : (Finset.Icc ⌈L⌉ ⌊U⌋).card = (⌊U⌋ - ⌈L⌉ + 1).toNat := by
          rw [Int.card_Icc]; congr 1; omega
        rw [hcard] at hc
        have h1 : (S.card : ℤ) ≤ ⌊U⌋ - ⌈L⌉ + 1 := by omega
        have h1r : (S.card : ℝ) ≤ ((⌊U⌋ - ⌈L⌉ + 1 : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h1r
        have hfl := Int.floor_le U
        have hcl := Int.le_ceil L
        linarith
      · have hemp : Finset.Icc ⌈L⌉ ⌊U⌋ = ∅ := Finset.Icc_eq_empty hne
        rw [hemp, Finset.card_empty] at hc
        have hc0 : S.card = 0 := Nat.le_zero.mp hc
        rw [hc0]; simp; linarith

/-- Monotone increasing sum vs integral bound on `[a, b]`. -/
lemma monotoneOn_sum_sub_integral_le {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hmono : MonotoneOn f (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f (k : ℝ)) - ∫ t in a..b, f t| ≤ 2 * M := by
  have hint : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v := by
    intro u v hau huv hvb
    have hm : MonotoneOn f (Set.uIcc u v) := by
      rw [Set.uIcc_of_le huv]
      exact hmono.mono (Set.Icc_subset_Icc hau hvb)
    exact hm.intervalIntegrable
  by_cases hne : ⌈a⌉ ≤ ⌊b⌋
  · set k1 : ℤ := ⌈a⌉
    set k2 : ℤ := ⌊b⌋
    have ha_k1 : a ≤ (k1 : ℝ) := Int.le_ceil a
    have hk1_k2 : (k1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hne
    have hk2_b : (k2 : ℝ) ≤ b := Int.floor_le b
    have hk1_a : (k1 : ℝ) - a ≤ 1 := by
      have := Int.ceil_lt_add_one a; linarith
    have hb_k2 : b - (k2 : ℝ) ≤ 1 := by
      have := Int.lt_floor_add_one b; linarith
    -- Helper: sum of unit-step integrals equals integral from k1 to k2
    have htel : ∀ n : ℕ, (k1 : ℝ) + (n : ℝ) ≤ (k2 : ℝ) →
        ∑ j ∈ Finset.range n, ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t =
        ∫ t in (k1 : ℝ)..((k1 + n : ℤ) : ℝ), f t := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by push_cast at hm ⊢; linarith)]
        have h1 : a ≤ (k1 : ℝ) := ha_k1
        have h2 : (k1 : ℝ) ≤ ((k1 + m : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have h3 : ((k1 + m : ℤ) : ℝ) ≤ ((k1 + m + 1 : ℤ) : ℝ) := by push_cast; linarith
        have h4 : ((k1 + m + 1 : ℤ) : ℝ) ≤ b := by
          have : ((k1 + (m + 1 : ℕ) : ℤ) : ℝ) ≤ (k2 : ℝ) := by push_cast at hm ⊢; linarith
          push_cast at this ⊢; linarith
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint _ _ h1 h2 (h3.trans h4)) (hint _ _ (h1.trans h2) h3 h4)
        convert hadd using 2 <;> push_cast <;> ring
    set n : ℕ := (k2 - k1).toNat
    have hn_eq : (k1 : ℤ) + (n : ℤ) = k2 := by omega
    have htel_full : ∑ j ∈ Finset.range n, ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t =
        ∫ t in (k1 : ℝ)..(k2 : ℝ), f t := by
      have h1 := htel n (by have : ((k1 + n : ℤ) : ℝ) = (k2 : ℝ) := by exact_mod_cast hn_eq
                            push_cast at this; linarith)
      rwa [show ((k1 + n : ℤ) : ℝ) = (k2 : ℝ) by exact_mod_cast hn_eq] at h1
    -- Express the Finset.Icc sum via Finset.range (n + 1)
    have hsum_range : ∑ k ∈ Finset.Icc k1 k2, f (k : ℝ) =
        ∑ j ∈ Finset.range (n + 1), f ((k1 + j : ℤ) : ℝ) := by
      refine Finset.sum_bij (fun k _ => (k - k1).toNat) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        rcases Finset.mem_Icc.mp hx with ⟨hx1, _⟩
        rcases Finset.mem_Icc.mp hy with ⟨hy1, _⟩
        omega
      · intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine ⟨k1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩
        congr 1; exact_mod_cast (show k = k1 + ((k - k1).toNat : ℤ) by omega)
    -- Step bounds on each unit interval
    have hstep_le : ∀ j ∈ Finset.range n,
        f ((k1 + j : ℤ) : ℝ) ≤ ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hu : a ≤ ((k1 + j : ℤ) : ℝ) := by
        have : (k1 : ℝ) ≤ ((k1 + j : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith
      have hv : ((k1 + j + 1 : ℤ) : ℝ) ≤ b := by
        have : (k1 + j + 1 : ℤ) ≤ k2 := by omega
        have : ((k1 + j + 1 : ℤ) : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast this
        linarith
      have hle_uv : ((k1 + j : ℤ) : ℝ) ≤ ((k1 + j + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hc : ∫ _t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f ((k1 + j : ℤ) : ℝ) =
          f ((k1 + j : ℤ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on hle_uv intervalIntegrable_const (hint _ _ hu hle_uv hv) ?_
      intro t ht
      exact hmono ⟨hu, hle_uv.trans hv⟩ ⟨hu.trans ht.1, ht.2.trans hv⟩ ht.1
    have hstep_ge : ∀ j ∈ Finset.range n,
        ∫ t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f t ≤ f ((k1 + j + 1 : ℤ) : ℝ) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hu : a ≤ ((k1 + j : ℤ) : ℝ) := by
        have : (k1 : ℝ) ≤ ((k1 + j : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith
      have hv : ((k1 + j + 1 : ℤ) : ℝ) ≤ b := by
        have : (k1 + j + 1 : ℤ) ≤ k2 := by omega
        have : ((k1 + j + 1 : ℤ) : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast this
        linarith
      have hle_uv : ((k1 + j : ℤ) : ℝ) ≤ ((k1 + j + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hc : ∫ _t in ((k1 + j : ℤ) : ℝ)..((k1 + j + 1 : ℤ) : ℝ), f ((k1 + j + 1 : ℤ) : ℝ) =
          f ((k1 + j + 1 : ℤ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on hle_uv (hint _ _ hu hle_uv hv) intervalIntegrable_const ?_
      intro t ht
      exact hmono ⟨hu.trans ht.1, ht.2.trans hv⟩ ⟨hu.trans hle_uv, hv⟩ ht.2
    -- Split ∫ a..b into a..k1 + k1..k2 + k2..b
    have hsplit : ∫ t in a..b, f t =
        (∫ t in a..(k1 : ℝ), f t) + (∫ t in (k1 : ℝ)..(k2 : ℝ), f t) + (∫ t in (k2 : ℝ)..b, f t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint a k1 le_rfl ha_k1 (hk1_k2.trans hk2_b)) (hint k1 k2 ha_k1 hk1_k2 hk2_b)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint a k2 le_rfl (ha_k1.trans hk1_k2) hk2_b) (hint k2 b (ha_k1.trans hk1_k2) hk2_b le_rfl)
      linarith
    have hleft_nn : 0 ≤ ∫ t in a..(k1 : ℝ), f t :=
      intervalIntegral.integral_nonneg ha_k1 fun t ht => hnn t ⟨ht.1, ht.2.trans (hk1_k2.trans hk2_b)⟩
    have hright_nn : 0 ≤ ∫ t in (k2 : ℝ)..b, f t :=
      intervalIntegral.integral_nonneg hk2_b fun t ht => hnn t ⟨(ha_k1.trans hk1_k2).trans ht.1, ht.2⟩
    have hleft_le : ∫ t in a..(k1 : ℝ), f t ≤ M := by
      have h1 : ∫ t in a..(k1 : ℝ), f t ≤ ∫ _t in a..(k1 : ℝ), M :=
        intervalIntegral.integral_mono_on ha_k1 (hint a k1 le_rfl ha_k1 (hk1_k2.trans hk2_b))
          intervalIntegrable_const fun t ht => hle t ⟨ht.1, ht.2.trans (hk1_k2.trans hk2_b)⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      nlinarith
    have hright_le : ∫ t in (k2 : ℝ)..b, f t ≤ M := by
      have h1 : ∫ t in (k2 : ℝ)..b, f t ≤ ∫ _t in (k2 : ℝ)..b, M :=
        intervalIntegral.integral_mono_on hk2_b (hint k2 b (ha_k1.trans hk1_k2) hk2_b le_rfl)
          intervalIntegrable_const fun t ht => hle t ⟨(ha_k1.trans hk1_k2).trans ht.1, ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      nlinarith
    rw [abs_le, hsum_range, hsplit]
    constructor
    · -- Lower bound
      have hsum_ge : ∫ t in (k1 : ℝ)..(k2 : ℝ), f t ≤ ∑ j ∈ Finset.range n, f ((k1 + j + 1 : ℤ) : ℝ) := by
        rw [← htel_full]
        exact Finset.sum_le_sum hstep_ge
      have hshift : ∑ j ∈ Finset.range (n + 1), f ((k1 + j : ℤ) : ℝ) =
          f (k1 : ℝ) + ∑ j ∈ Finset.range n, f ((k1 + j + 1 : ℤ) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      have hf1_nn : 0 ≤ f (k1 : ℝ) := hnn k1 ⟨ha_k1, hk1_k2.trans hk2_b⟩
      linarith
    · -- Upper bound
      rw [Finset.sum_range_succ]
      have hsum_le : ∑ j ∈ Finset.range n, f ((k1 + j : ℤ) : ℝ) ≤ ∫ t in (k1 : ℝ)..(k2 : ℝ), f t := by
        rw [← htel_full]
        exact Finset.sum_le_sum hstep_le
      have hfn_le : f ((k1 + n : ℤ) : ℝ) ≤ M := by
        rw [show ((k1 + n : ℤ) : ℝ) = (k2 : ℝ) by exact_mod_cast hn_eq]
        exact hle k2 ⟨ha_k1.trans hk1_k2, hk2_b⟩
      linarith
  · -- Empty Icc: b - a < 1
    have hemp : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ := Finset.Icc_eq_empty hne
    rw [hemp, Finset.sum_empty, zero_sub, abs_neg]
    have hnn_int : 0 ≤ ∫ t in a..b, f t :=
      intervalIntegral.integral_nonneg hab fun t ht => hnn t ht
    rw [abs_of_nonneg hnn_int]
    have hlen : b - a ≤ 1 := by
      have h1 : ⌊b⌋ + 1 ≤ ⌈a⌉ := by omega
      have h1r : (⌊b⌋ : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by exact_mod_cast h1
      have h2 := Int.lt_floor_add_one b
      have h3 := Int.ceil_lt_add_one a
      have h4 := Int.le_ceil a
      have h5 := Int.floor_le b
      linarith
    have h1 : ∫ t in a..b, f t ≤ ∫ _t in a..b, M :=
      intervalIntegral.integral_mono_on hab (hint a b le_rfl hab le_rfl)
        intervalIntegrable_const fun t ht => hle t ht
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith

/-- Monotone decreasing sum vs integral bound on `[a, b]`. -/
lemma antitoneOn_sum_sub_integral_le {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hanti : AntitoneOn f (Set.Icc a b))
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    |(∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f (k : ℝ)) - ∫ t in a..b, f t| ≤ 2 * M := by
  let g : ℝ → ℝ := fun x => f (-x)
  have hg_mono : MonotoneOn g (Set.Icc (-b) (-a)) := by
    intro x hx y hy hxy
    exact hanti ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hg_nn : ∀ x ∈ Set.Icc (-b) (-a), 0 ≤ g x := fun x hx =>
    hnn (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hg_le : ∀ x ∈ Set.Icc (-b) (-a), g x ≤ M := fun x hx =>
    hle (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hbound := monotoneOn_sum_sub_integral_le (by linarith : -b ≤ -a) hM hg_mono hg_nn hg_le
  have hsum_eq : ∑ k ∈ Finset.Icc ⌈-b⌉ ⌊-a⌋, g (k : ℝ) = ∑ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋, f (k : ℝ) := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      rw [Int.ceil_neg] at h1
      rw [Int.floor_neg] at h2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      refine ⟨-k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, neg_neg k⟩
      · rw [Int.ceil_neg]; omega
      · rw [Int.floor_neg]; omega
    · intro k _; simp [g]
  have hint_eq : ∫ t in (-b)..(-a), g t = ∫ t in a..b, f t := by
    simp [g]
  rwa [hsum_eq, hint_eq] at hbound

/-! ### Section 3: Exact 1D calculus for the hyperbolic sector slice -/

/-- Upper hyperbolic curve `hR R c = (-c + √(c² + 4R)) / 2`, solving `v(v + c) = R` for `v > 0`. -/
def hR (R c : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 + 4 * R)) / 2

lemma hR_pos {R : ℝ} (hRpos : 0 < R) (c : ℝ) : 0 < hR R c := by
  unfold hR
  have hsq : c ^ 2 < c ^ 2 + 4 * R := by linarith
  have h1 : |c| < Real.sqrt (c ^ 2 + 4 * R) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hsq
  have h2 : c ≤ |c| := le_abs_self c
  linarith

lemma hR_sq_add {R : ℝ} (hRpos : 0 < R) (c : ℝ) : hR R c * (hR R c + c) = R := by
  unfold hR
  have hnn : 0 ≤ c ^ 2 + 4 * R := by nlinarith [sq_nonneg c]
  have hsq : Real.sqrt (c ^ 2 + 4 * R) ^ 2 = c ^ 2 + 4 * R := Real.sq_sqrt hnn
  nlinarith

lemma hR_zero {R : ℝ} (hRnn : 0 ≤ R) : hR R 0 = Real.sqrt R := by
  unfold hR
  rw [show (0 : ℝ) ^ 2 + 4 * R = (2 * Real.sqrt R) ^ 2 by rw [mul_pow, Real.sq_sqrt hRnn]; ring,
    Real.sqrt_sq (by positivity)]
  ring

lemma hR_antitone {R : ℝ} (hRpos : 0 < R) : Antitone (hR R) := by
  intro c1 c2 hle
  by_contra hlt
  push Not at hlt
  have h1 := hR_sq_add hRpos c1
  have h2 := hR_sq_add hRpos c2
  have hp1 := hR_pos hRpos c1
  have hp2 := hR_pos hRpos c2
  have h3 : hR R c1 + c1 < hR R c2 + c2 := by linarith
  have h4 : 0 < hR R c1 + c1 := by
    have : hR R c1 * (hR R c1 + c1) = R := h1
    nlinarith
  nlinarith

lemma hR_at_ray {R A : ℝ} (hRpos : 0 < R) (hApos : 0 < A) :
    hR R ((A - 1) * Real.sqrt (R / A)) = Real.sqrt (R / A) := by
  set s := Real.sqrt (R / A)
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos hRpos hApos)
  have hssq : s ^ 2 = R / A := Real.sq_sqrt (div_pos hRpos hApos).le
  have hmul : s * (s + (A - 1) * s) = R := by
    calc s * (s + (A - 1) * s) = A * s ^ 2 := by ring
      _ = A * (R / A) := by rw [hssq]
      _ = R := mul_div_cancel₀ R hApos.ne'
  have heq := hR_sq_add hRpos ((A - 1) * s)
  have hp := hR_pos hRpos ((A - 1) * s)
  have hdiff : (hR R ((A - 1) * s) - s) * (hR R ((A - 1) * s) + s + (A - 1) * s) = 0 := by
    linarith
  have hsum_pos : 0 < hR R ((A - 1) * s) + s + (A - 1) * s := by
    have : s + (A - 1) * s = A * s := by ring
    nlinarith [mul_pos hApos hspos]
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · linarith
  · linarith

lemma hasDerivAt_hR {R : ℝ} (hRpos : 0 < R) (c : ℝ) :
    HasDerivAt (hR R) (-hR R c / Real.sqrt (c ^ 2 + 4 * R)) c := by
  have hpos : 0 < c ^ 2 + 4 * R := by nlinarith [sq_nonneg c]
  have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 + 4 * R) (2 * c) c := by
    simpa using (hasDerivAt_pow 2 c).add_const (4 * R)
  have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + 4 * R))
      (2 * c / (2 * Real.sqrt (c ^ 2 + 4 * R))) c := hd1.sqrt hpos.ne'
  have hd3 : HasDerivAt (fun x : ℝ => (-x + Real.sqrt (x ^ 2 + 4 * R)) / 2)
      ((-1 + 2 * c / (2 * Real.sqrt (c ^ 2 + 4 * R))) / 2) c :=
    ((hasDerivAt_id c).neg.add hd2).div_const 2
  have hderiv_eq : ((-1 + 2 * c / (2 * Real.sqrt (c ^ 2 + 4 * R))) / 2) =
      -hR R c / Real.sqrt (c ^ 2 + 4 * R) := by
    unfold hR
    have hsr_ne : Real.sqrt (c ^ 2 + 4 * R) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsr_ne]
    ring
  rw [← hderiv_eq]
  exact hd3

lemma hasDerivAt_hR_antideriv {R : ℝ} (hRpos : 0 < R) (c : ℝ) :
    HasDerivAt (fun x : ℝ => -R * Real.log (hR R x) - hR R x ^ 2 / 2) (hR R c) c := by
  have hh := hR_pos hRpos c
  have hd_h := hasDerivAt_hR hRpos c
  have hd_log := (hd_h.log hh.ne').const_mul (-R)
  have hd_sq : HasDerivAt (fun x => hR R x ^ 2 / 2) (hR R c * (-hR R c / Real.sqrt (c ^ 2 + 4 * R))) c := by
    have := (hd_h.pow 2).div_const 2
    convert this using 1; ring
  have hsub := hd_log.sub hd_sq
  convert hsub using 1
  have hpos : 0 < c ^ 2 + 4 * R := by nlinarith [sq_nonneg c]
  have hsr_ne : Real.sqrt (c ^ 2 + 4 * R) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (c ^ 2 + 4 * R) = 2 * hR R c + c := by unfold hR; ring
  have hmul := hR_sq_add hRpos c
  have hnum : R + hR R c ^ 2 = hR R c * Real.sqrt (c ^ 2 + 4 * R) := by
    rw [hsq]; linarith
  field_simp [hh.ne', hsr_ne]
  have h4 : c ^ 2 + R * 4 = c ^ 2 + 4 * R := by ring
  rw [h4]; linarith

lemma integral_hR {R : ℝ} (hRpos : 0 < R) (a b : ℝ) :
    ∫ c in a..b, hR R c =
      (-R * Real.log (hR R b) - hR R b ^ 2 / 2) - (-R * Real.log (hR R a) - hR R a ^ 2 / 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun c _ => hasDerivAt_hR_antideriv hRpos c) ?_
  apply Continuous.intervalIntegrable
  unfold hR; fun_prop

/-- Slice length of `{(u, v) : v > 0, uv ≤ R, Av ≤ u < Bv}` at `u - v = c ≥ 0` for `1 ≤ A < B`. -/
def sliceLen (R A B c : ℝ) : ℝ :=
  if A = 1 then
    max 0 (hR R c - c / (B - 1))
  else
    max 0 (min (hR R c) (c / (A - 1)) - c / (B - 1))

lemma sliceLen_nonneg (R A B c : ℝ) : 0 ≤ sliceLen R A B c := by
  unfold sliceLen; split_ifs <;> exact le_max_left _ _

lemma sliceLen_le_sqrt {R A B c : ℝ} (hRpos : 0 < R) (hB : 1 < B) (hc : 0 ≤ c) :
    sliceLen R A B c ≤ Real.sqrt R := by
  have hh : hR R c ≤ Real.sqrt R := by
    rw [← hR_zero hRpos.le]; exact hR_antitone hRpos hc
  have hsub : 0 ≤ c / (B - 1) := div_nonneg hc (by linarith)
  unfold sliceLen
  split_ifs
  · exact max_le (Real.sqrt_nonneg R) (by linarith)
  · exact max_le (Real.sqrt_nonneg R) (by linarith [min_le_left (hR R c) (c / (A - 1))])

lemma ray_cutoff_lt {R A B : ℝ} (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B) :
    (A - 1) * Real.sqrt (R / A) < (B - 1) * Real.sqrt (R / B) := by
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hApos.le
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
  have hlt : Real.sqrt A < Real.sqrt B := Real.sqrt_lt_sqrt hApos.le hAB
  have h1 : (A - 1) / Real.sqrt A < (B - 1) / Real.sqrt B := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hBpos)]
    have hmul : 0 < Real.sqrt A * Real.sqrt B := mul_pos (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hBpos)
    have hfactor : (B - 1) * Real.sqrt A - (A - 1) * Real.sqrt B =
        (Real.sqrt B - Real.sqrt A) * (Real.sqrt A * Real.sqrt B + 1) := by
      linear_combination Real.sqrt B * hsqA - Real.sqrt A * hsqB
    nlinarith [hlt, hmul]
  rw [Real.sqrt_div hRpos.le, Real.sqrt_div hRpos.le]
  have hr : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRpos
  calc (A - 1) * (Real.sqrt R / Real.sqrt A)
      = ((A - 1) / Real.sqrt A) * Real.sqrt R := by ring
    _ < ((B - 1) / Real.sqrt B) * Real.sqrt R := mul_lt_mul_of_pos_right h1 hr
    _ = (B - 1) * (Real.sqrt R / Real.sqrt B) := by ring

lemma sliceLen_eq_on_left {R A B c : ℝ} (hRpos : 0 < R) (hA : 1 < A) (hAB : A < B)
    (hc0 : 0 ≤ c) (hcA : c ≤ (A - 1) * Real.sqrt (R / A)) :
    sliceLen R A B c = c / (A - 1) - c / (B - 1) := by
  unfold sliceLen
  rw [if_neg (ne_of_gt hA)]
  have hmin : min (hR R c) (c / (A - 1)) = c / (A - 1) := by
    apply min_eq_right
    have h1 : c / (A - 1) ≤ Real.sqrt (R / A) := by
      rw [div_le_iff₀ (by linarith : 0 < A - 1)]; linarith
    have h2 : Real.sqrt (R / A) ≤ hR R c := by
      rw [← hR_at_ray hRpos (by linarith : 0 < A)]
      exact hR_antitone hRpos hcA
    linarith
  rw [hmin]
  apply max_eq_right
  have hle : c / (B - 1) ≤ c / (A - 1) :=
    div_le_div_of_nonneg_left hc0 (by linarith) (by linarith)
  linarith

lemma sliceLen_eq_on_right {R A B c : ℝ} (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B)
    (hcA : (A - 1) * Real.sqrt (R / A) ≤ c) (hcB : c ≤ (B - 1) * Real.sqrt (R / B)) :
    sliceLen R A B c = hR R c - c / (B - 1) := by
  have hB : 1 < B := lt_of_le_of_lt hA hAB
  have hge : c / (B - 1) ≤ hR R c := by
    have h1 : c / (B - 1) ≤ Real.sqrt (R / B) := by
      rw [div_le_iff₀ (by linarith : 0 < B - 1)]; linarith
    have h2 : Real.sqrt (R / B) ≤ hR R c := by
      rw [← hR_at_ray hRpos (by linarith : 0 < B)]
      exact hR_antitone hRpos hcB
    linarith
  unfold sliceLen
  split_ifs with hA1
  · exact max_eq_right (by linarith)
  · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
    have hmin : min (hR R c) (c / (A - 1)) = hR R c := by
      apply min_eq_left
      have h1 : Real.sqrt (R / A) ≤ c / (A - 1) := by
        rw [le_div_iff₀ (by linarith : 0 < A - 1)]; linarith
      have h2 : hR R c ≤ Real.sqrt (R / A) := by
        rw [← hR_at_ray hRpos (by linarith : 0 < A)]
        exact hR_antitone hRpos hcA
      linarith
    rw [hmin]
    exact max_eq_right (by linarith)

lemma integral_sliceLen {R A B : ℝ} (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B) :
    ∫ c in (0 : ℝ)..((B - 1) * Real.sqrt (R / B)), sliceLen R A B c =
      (R / 2) * Real.log (B / A) := by
  set cA : ℝ := (A - 1) * Real.sqrt (R / A)
  set cB : ℝ := (B - 1) * Real.sqrt (R / B)
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  have hcA_nn : 0 ≤ cA := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hcAB : cA ≤ cB := (ray_cutoff_lt hRpos hA hAB).le
  have h_hRA : hR R cA = Real.sqrt (R / A) := hR_at_ray hRpos hApos
  have h_hRB : hR R cB = Real.sqrt (R / B) := hR_at_ray hRpos hBpos
  -- Integral on [cA, cB]
  have hint_right : ∫ c in cA..cB, sliceLen R A B c =
      ∫ c in cA..cB, (hR R c - c / (B - 1)) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [Set.uIcc_of_le hcAB] at hc
    exact sliceLen_eq_on_right hRpos hA hAB hc.1 hc.2
  have h_int_lin : ∀ u v d : ℝ, ∫ c in u..v, c / d = (v ^ 2 - u ^ 2) / (2 * d) := by
    intro u v d
    have h1 : (fun c : ℝ => c / d) = (fun c : ℝ => (1 / d) * c) := by ext c; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hint_right_val : ∫ c in cA..cB, sliceLen R A B c =
      (R / 2) * Real.log (B / A) + R / (2 * A) - R / (2 * B) - (cB ^ 2 - cA ^ 2) / (2 * (B - 1)) := by
    rw [hint_right, intervalIntegral.integral_sub
      (by unfold hR; exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_hR hRpos cA cB, h_int_lin cA cB (B - 1), h_hRA, h_hRB]
    have hsqA : Real.sqrt (R / A) ^ 2 = R / A := Real.sq_sqrt (div_pos hRpos hApos).le
    have hsqB : Real.sqrt (R / B) ^ 2 = R / B := Real.sq_sqrt (div_pos hRpos hBpos).le
    have hlogA : Real.log (Real.sqrt (R / A)) = (Real.log R - Real.log A) / 2 := by
      rw [Real.log_sqrt (div_pos hRpos hApos).le, Real.log_div hRpos.ne' hApos.ne']
    have hlogB : Real.log (Real.sqrt (R / B)) = (Real.log R - Real.log B) / 2 := by
      rw [Real.log_sqrt (div_pos hRpos hBpos).le, Real.log_div hRpos.ne' hBpos.ne']
    rw [hsqA, hsqB, hlogA, hlogB, Real.log_div hBpos.ne' hApos.ne']
    ring
  by_cases hA1 : A = 1
  · subst hA1
    have hcA0 : cA = 0 := by dsimp [cA]; ring
    rw [hcA0] at hint_right_val
    rw [hint_right_val]
    have hcB2 : cB ^ 2 = (B - 1) ^ 2 * (R / B) := by
      dsimp [cB]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hBpos).le]
    rw [hcB2]
    field_simp [hBpos.ne', hB1.ne']
    ring
  · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
    have hA1pos : 0 < A - 1 := by linarith
    have hint_left : ∫ c in (0 : ℝ)..cA, sliceLen R A B c =
        ∫ c in (0 : ℝ)..cA, (c / (A - 1) - c / (B - 1)) := by
      refine intervalIntegral.integral_congr fun c hc => ?_
      rw [Set.uIcc_of_le hcA_nn] at hc
      exact sliceLen_eq_on_left hRpos hAgt hAB hc.1 hc.2
    have hint_left_val : ∫ c in (0 : ℝ)..cA, sliceLen R A B c =
        cA ^ 2 / (2 * (A - 1)) - cA ^ 2 / (2 * (B - 1)) := by
      rw [hint_left, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        h_int_lin 0 cA (A - 1), h_int_lin 0 cA (B - 1)]
      ring
    have hi1 : IntervalIntegrable (sliceLen R A B) volume 0 cA := by
      refine (Continuous.intervalIntegrable
        (u := fun c : ℝ => c / (A - 1) - c / (B - 1)) (by fun_prop) 0 cA).congr ?_
      intro c hc; rw [Set.uIoc_of_le hcA_nn] at hc
      exact (sliceLen_eq_on_left hRpos hAgt hAB hc.1.le hc.2).symm
    have hi2 : IntervalIntegrable (sliceLen R A B) volume cA cB := by
      refine (Continuous.intervalIntegrable
        (u := fun c : ℝ => hR R c - c / (B - 1)) (by unfold hR; fun_prop) cA cB).congr ?_
      intro c hc; rw [Set.uIoc_of_le hcAB] at hc
      exact (sliceLen_eq_on_right hRpos hA hAB hc.1.le hc.2).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint_left_val, hint_right_val]
    have hcA2 : cA ^ 2 = (A - 1) ^ 2 * (R / A) := by
      dsimp [cA]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hApos).le]
    have hcB2 : cB ^ 2 = (B - 1) ^ 2 * (R / B) := by
      dsimp [cB]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hBpos).le]
    rw [hcA2, hcB2]
    field_simp [hApos.ne', hBpos.ne', hA1pos.ne', hB1.ne']
    ring

/-! ### Section 4: Shifted hyperbolic lattice counting in `ℤ²` -/

set_option maxHeartbeats 800000 in
/-- Shifted hyperbolic lattice count in `Ω(R; A, B)` for `1 ≤ A < B ≤ phi^8`. -/
private lemma shifted_sector_count_ge_one {R A B s1 s2 : ℝ}
    (hRpos : 0 < R) (hA : 1 ≤ A) (hAB : A < B) (hB8 : B ≤ phi ^ 8)
    (P : ℝ → ℝ → Prop)
    (hP_lo : ∀ u v, 0 < v → u * v ≤ R → A * v < u → u < B * v → P u v)
    (hP_hi : ∀ u v, P u v → 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u ≤ B * v) :
    ∀ (F : Finset (ℤ × ℤ)),
      (∀ p : ℤ × ℤ, p ∈ F ↔ P ((p.1 : ℝ) + (p.2 : ℝ) * phi + s1) ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2)) →
      |(F.card : ℝ) - (R / (2 * Real.sqrt 8)) * Real.log (B / A)| ≤ 20 * Real.sqrt R + 5 := by
  intro F hF
  set cA : ℝ := (A - 1) * Real.sqrt (R / A)
  set cB : ℝ := (B - 1) * Real.sqrt (R / B)
  set y0 : ℝ := -(s1 - s2) / Real.sqrt 8
  set yA : ℝ := (cA - (s1 - s2)) / Real.sqrt 8
  set yB : ℝ := (cB - (s1 - s2)) / Real.sqrt 8
  have hB1 : 1 < B := lt_of_le_of_lt hA hAB
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hcA_nn : 0 ≤ cA := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hcAB : cA ≤ cB := (ray_cutoff_lt hRpos hA hAB).le
  have hy0A : y0 ≤ yA := div_le_div_of_nonneg_right (by linarith) sqrt8_pos.le
  have hyAB : yA ≤ yB := div_le_div_of_nonneg_right (by linarith) sqrt8_pos.le
  have hy0B : y0 ≤ yB := hy0A.trans hyAB
  -- Every (a, b) ∈ F has b ∈ Icc ⌈y0⌉ ⌊yB⌋
  have hb_mem : ∀ p ∈ F, p.2 ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋ := by
    intro p hp
    have hP := hP_hi _ _ ((hF p).mp hp)
    set u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
    set v := (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2
    have hdiff : u - v = (p.2 : ℝ) * Real.sqrt 8 + (s1 - s2) := by
      dsimp [u, v]; linear_combination (p.2 : ℝ) * phi_sub_phiBar
    have hc_nn : 0 ≤ u - v := by nlinarith [hP.2.1, hP.2.2.2.1]
    have hc_le : u - v ≤ cB := by
      have hv_ge : (u - v) / (B - 1) ≤ v := by
        rw [div_le_iff₀ (by linarith : 0 < B - 1)]; linarith [hP.2.2.2.2]
      have hsq : ((u - v) / (B - 1)) * (((u - v) / (B - 1)) + (u - v)) ≤ R := by
        have h1 : ((u - v) / (B - 1)) * (((u - v) / (B - 1)) + (u - v)) ≤ v * (v + (u - v)) := by
          nlinarith [div_nonneg hc_nn (by linarith : 0 ≤ B - 1)]
        have h2 : v * (v + (u - v)) = u * v := by ring
        linarith [hP.2.2.1]
      have hsq2 : (u - v) ^ 2 ≤ cB ^ 2 := by
        have hlhs : ((u - v) / (B - 1)) * (((u - v) / (B - 1)) + (u - v)) =
            B * (u - v) ^ 2 / (B - 1) ^ 2 := by
          field_simp [(by linarith : B - 1 ≠ 0)]; ring
        rw [hlhs, div_le_iff₀ (pow_pos (by linarith : 0 < B - 1) 2)] at hsq
        have hcB2 : cB ^ 2 = (B - 1) ^ 2 * (R / B) := by
          dsimp [cB]; rw [mul_pow, Real.sq_sqrt (div_pos hRpos hBpos).le]
        rw [hcB2]
        have : B * (u - v) ^ 2 ≤ B * ((B - 1) ^ 2 * (R / B)) := by
          calc B * (u - v) ^ 2 ≤ R * (B - 1) ^ 2 := hsq
            _ = B * ((B - 1) ^ 2 * (R / B)) := by field_simp [hBpos.ne']
        nlinarith
      nlinarith [hcA_nn.trans hcAB]
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · dsimp [y0]; rw [div_le_iff₀ sqrt8_pos]; linarith
    · dsimp [yB]; rw [le_div_iff₀ sqrt8_pos]; linarith
  -- Fiber decomposition by b ∈ Icc ⌈y0⌉ ⌊yB⌋
  let fiber : ℤ → Finset (ℤ × ℤ) := fun b => F.filter (fun p => p.2 = b)
  have hcard_F : (F.card : ℝ) = ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, ((fiber b).card : ℝ) := by
    have hnat : F.card = ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, (fiber b).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => hb_mem p hp
    exact_mod_cast hnat
  -- Fiber error: ≤ 1 when c(b) > 0, and ≤ √R + 1 when c(b) = 0
  have hfiber_approx : ∀ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
      |((fiber b).card : ℝ) - sliceLen R A B ((b : ℝ) * Real.sqrt 8 + (s1 - s2))| ≤
        if (b : ℝ) * Real.sqrt 8 + (s1 - s2) = 0 then Real.sqrt R + 1 else 1 := by
    intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
    set c : ℝ := (b : ℝ) * Real.sqrt 8 + (s1 - s2)
    have hc0 : 0 ≤ c := by
      have : y0 ≤ (b : ℝ) := Int.ceil_le.mp hb1
      dsimp [y0] at this; rw [div_le_iff₀ sqrt8_pos] at this; linarith
    have hcB_le : c ≤ cB := by
      have : (b : ℝ) ≤ yB := Int.le_floor.mp hb2
      dsimp [yB] at this; rw [le_div_iff₀ sqrt8_pos] at this; linarith
    set shift : ℝ := (b : ℝ) * phiBar + s2
    set L : ℝ := c / (B - 1) - shift
    set U : ℝ := (if A = 1 then hR R c else min (hR R c) (c / (A - 1))) - shift
    have hlen : max 0 (U - L) = sliceLen R A B c := by
      dsimp [U, L]; unfold sliceLen; split_ifs <;> congr 1 <;> ring
    let Pa : ℝ → Prop := fun x => P (x + (b : ℝ) * phi + s1) (x + (b : ℝ) * phiBar + s2)
    have hPa_hi : ∀ x, Pa x → L ≤ x ∧ x ≤ U := by
      intro x hx
      have hP := hP_hi _ _ hx
      set u := x + (b : ℝ) * phi + s1
      set v := x + (b : ℝ) * phiBar + s2
      have huv_diff : u - v = c := by dsimp [u, v, c]; linear_combination (b : ℝ) * phi_sub_phiBar
      constructor
      · dsimp [L, shift]; rw [sub_le_iff_le_add]
        have hv_eq : x + ((b : ℝ) * phiBar + s2) = v := by dsimp [v]; ring
        rw [hv_eq, div_le_iff₀ (by linarith : 0 < B - 1)]; linarith [hP.2.2.2.2]
      · dsimp [U, shift]; rw [le_sub_iff_add_le]
        have hv_eq : x + ((b : ℝ) * phiBar + s2) = v := by dsimp [v]; ring
        rw [hv_eq]
        have hv_h : v ≤ hR R c := by
          by_contra hlt; push Not at hlt
          have h1 := hR_sq_add hRpos c
          have hu_eq : u = v + c := by linarith
          have h2 : u * v = v * (v + c) := by rw [hu_eq]; ring
          nlinarith [hR_pos hRpos c, hP.2.1, hP.2.2.1]
        split_ifs with hA1
        · exact hv_h
        · refine le_min hv_h ?_
          have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
          rw [le_div_iff₀ (by linarith : 0 < A - 1)]; linarith [hP.2.2.2.1]
    have hcard_eq : (fiber b).card =
        ((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => Pa (n : ℝ))).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpF, rfl⟩
        have hpa : Pa (p.1 : ℝ) := (hF p).mp hpF
        have hLU := hPa_hi (p.1 : ℝ) hpa
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpa⟩
        · have hfl : (⌊L⌋ : ℝ) ≤ L := Int.floor_le L
          have : (⌊L⌋ : ℤ) ≤ p.1 := by exact_mod_cast (hfl.trans hLU.1)
          omega
        · have hcl : U ≤ (⌈U⌉ : ℝ) := Int.le_ceil U
          have : p.1 ≤ (⌈U⌉ : ℤ) := by exact_mod_cast (hLU.2.trans hcl)
          omega
      · intro p1 hp1 p2 hp2 heq
        exact Prod.ext heq ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, hpa⟩
        exact ⟨(n, b), Finset.mem_filter.mpr ⟨(hF (n, b)).mpr hpa, rfl⟩, rfl⟩
    by_cases hc_eq : c = 0
    · rw [if_pos hc_eq]
      have hcard_le : ((fiber b).card : ℝ) ≤ max 0 (U - L) + 1 := by
        rw [hcard_eq]
        have hsub : (Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => Pa (n : ℝ)) ⊆
            (Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨h1, hPa_hi _ h2⟩
        have hle1 : (((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => Pa (n : ℝ))).card : ℝ) ≤
            (((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter (fun n : ℤ => L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hap := int_interval_card_approx (L := L) (U := U) (fun x => L ≤ x ∧ x ≤ U)
          (fun x h1 h2 => ⟨h1.le, h2.le⟩) (fun _ h => h)
        dsimp only at hap
        have hap2 : (((Finset.Icc (⌊L⌋ - 1) (⌈U⌉ + 1)).filter
            (fun n : ℤ => L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U)).card : ℝ) - max 0 (U - L) ≤ 1 := by
          convert (abs_le.mp hap).2
        linarith [hle1, hap2]
      rw [hlen] at hcard_le
      have hsl_nn := sliceLen_nonneg R A B c
      have hsl_le := sliceLen_le_sqrt (A := A) hRpos hB1 hc0
      have hfc_nn : (0 : ℝ) ≤ ((fiber b).card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg hc_eq]
      have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      have hPa_lo : ∀ x, L < x → x < U → Pa x := by
        intro x hxL hxU
        set u := x + (b : ℝ) * phi + s1
        set v := x + (b : ℝ) * phiBar + s2
        have huv_diff : u - v = c := by dsimp [u, v, c]; linear_combination (b : ℝ) * phi_sub_phiBar
        have hv_gt : c / (B - 1) < v := by dsimp [L, shift, v] at hxL ⊢; linarith
        have hv_pos : 0 < v := lt_of_le_of_lt (div_nonneg hc0 (by linarith)) hv_gt
        have hv_lt_h : v < hR R c := by
          dsimp [U, shift, v] at hxU ⊢
          split_ifs at hxU
          · linarith
          · linarith [min_le_left (hR R c) (c / (A - 1))]
        have huv_le : u * v ≤ R := by
          have hu_eq : u = v + c := by linarith
          rw [hu_eq, ← hR_sq_add hRpos c]
          nlinarith [hR_pos hRpos c]
        have hBv : u < B * v := by
          have : c < v * (B - 1) := (div_lt_iff₀ (by linarith : 0 < B - 1)).mp hv_gt
          linarith
        have hAv : A * v < u := by
          by_cases hA1 : A = 1
          · subst hA1; linarith
          · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
            have hv_lt_A : v < c / (A - 1) := by
              dsimp [U, shift, v] at hxU ⊢
              rw [if_neg hA1] at hxU
              linarith [min_le_right (hR R c) (c / (A - 1))]
            have : v * (A - 1) < c := (lt_div_iff₀ (by linarith : 0 < A - 1)).mp hv_lt_A
            linarith
        exact hP_lo u v hv_pos huv_le hAv hBv
      have happrox := int_interval_card_approx Pa hPa_lo hPa_hi
      rw [hlen] at happrox
      rwa [hcard_eq]
  -- Bound the fiber-error sum: ≤ card(Icc ⌈y0⌉ ⌊yB⌋) + √R
  let g : ℝ → ℝ := fun y => sliceLen R A B (y * Real.sqrt 8 + (s1 - s2))
  have hsum_fiber_err :
      |(F.card : ℝ) - ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)| ≤
        ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) + Real.sqrt R := by
    rw [hcard_F, ← Finset.sum_sub_distrib]
    calc |∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, (((fiber b).card : ℝ) - g (b : ℝ))|
        ≤ ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, |((fiber b).card : ℝ) - g (b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
            (1 + if (b : ℝ) * Real.sqrt 8 + (s1 - s2) = 0 then Real.sqrt R else 0) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have h := hfiber_approx b hb
          dsimp [g]; split_ifs at h ⊢ <;> linarith
      _ = ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) +
            ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
              if (b : ℝ) * Real.sqrt 8 + (s1 - s2) = 0 then Real.sqrt R else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) + Real.sqrt R := by
          have hcard1 : ((Finset.Icc ⌈y0⌉ ⌊yB⌋).filter
              (fun b : ℤ => (b : ℝ) * Real.sqrt 8 + (s1 - s2) = 0)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun b1 hb1 b2 hb2 => ?_
            have h1 := (Finset.mem_filter.mp hb1).2
            have h2 := (Finset.mem_filter.mp hb2).2
            have hsub : ((b1 : ℝ) - (b2 : ℝ)) * Real.sqrt 8 = 0 := by linarith
            have heq : (b1 : ℝ) = (b2 : ℝ) := by
              rcases mul_eq_zero.mp hsub with h | h
              · linarith
              · exact absurd h sqrt8_pos.ne'
            exact_mod_cast heq
          have hsum1 : ∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋,
                (if (b : ℝ) * Real.sqrt 8 + (s1 - s2) = 0 then Real.sqrt R else 0) =
              (((Finset.Icc ⌈y0⌉ ⌊yB⌋).filter
                (fun b : ℤ => (b : ℝ) * Real.sqrt 8 + (s1 - s2) = 0)).card : ℝ) * Real.sqrt R := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hsum1]
          have h1r : (((Finset.Icc ⌈y0⌉ ⌊yB⌋).filter
              (fun b : ℤ => (b : ℝ) * Real.sqrt 8 + (s1 - s2) = 0)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard1
          nlinarith [Real.sqrt_nonneg R]
  -- Bound card(Icc ⌈y0⌉ ⌊yB⌋) ≤ 14 * √R + 2
  have hcB_le_bound : cB ≤ 36 * Real.sqrt R := by
    have hphi2_lt : phi ^ 2 < 6 := by
      rw [phi_sq]; unfold phi; linarith [sqrt8_lt_three]
    have hphi8_lt : phi ^ 8 < 1296 := by
      have : phi ^ 8 = (phi ^ 2) ^ 4 := by ring
      rw [this]
      calc (phi ^ 2) ^ 4 < 6 ^ 4 := pow_lt_pow_left₀ hphi2_lt (by positivity) (by norm_num)
        _ = 1296 := by norm_num
    have hB_lt : B < 1296 := lt_of_le_of_lt hB8 hphi8_lt
    have hsrB : Real.sqrt B < 36 := by
      have : Real.sqrt B ^ 2 < 36 ^ 2 := by rw [Real.sq_sqrt hBpos.le]; linarith
      nlinarith [Real.sqrt_nonneg B]
    have hcB_eq : cB = (B - 1) / Real.sqrt B * Real.sqrt R := by
      dsimp [cB]; rw [Real.sqrt_div hRpos.le]; ring
    have hfrac : (B - 1) / Real.sqrt B ≤ Real.sqrt B := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hBpos), Real.mul_self_sqrt hBpos.le]; linarith
    rw [hcB_eq]
    nlinarith [Real.sqrt_nonneg R]
  have hcard_b_le : ((Finset.Icc ⌈y0⌉ ⌊yB⌋).card : ℝ) ≤ 13 * Real.sqrt R + 2 := by
    by_cases hne : ⌈y0⌉ ≤ ⌊yB⌋
    · have hcard : (Finset.Icc ⌈y0⌉ ⌊yB⌋).card = (⌊yB⌋ - ⌈y0⌉ + 1).toNat := by
        rw [Int.card_Icc]; congr 1; omega
      rw [hcard]
      have h1 : (((⌊yB⌋ - ⌈y0⌉ + 1).toNat : ℕ) : ℝ) = (⌊yB⌋ : ℝ) - (⌈y0⌉ : ℝ) + 1 := by
        have hnn : 0 ≤ ⌊yB⌋ - ⌈y0⌉ + 1 := by omega
        have : ((⌊yB⌋ - ⌈y0⌉ + 1).toNat : ℤ) = ⌊yB⌋ - ⌈y0⌉ + 1 := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [h1]
      have hfl := Int.floor_le yB
      have hcl := Int.le_ceil y0
      have hdiff : yB - y0 = cB / Real.sqrt 8 := by dsimp [yB, y0]; ring
      have hdiv : cB / Real.sqrt 8 ≤ 13 * Real.sqrt R := by
        have hb : (14/5:ℝ) < Real.sqrt 8 := by nlinarith [sqrt8_sq,sqrt8_pos]
        rw [div_le_iff₀ sqrt8_pos]; nlinarith [Real.sqrt_nonneg R]
      linarith
    · rw [Finset.Icc_eq_empty hne, Finset.card_empty]; simp; positivity
  -- Bound |∑ b ∈ Icc ⌈y0⌉ ⌊yB⌋, g b - ∫ y in y0..yB, g y| ≤ 5 * √R
  have hg_nn : ∀ y ∈ Set.Icc y0 yB, 0 ≤ g y := fun _ _ => sliceLen_nonneg _ _ _ _
  have hg_le : ∀ y ∈ Set.Icc y0 yB, g y ≤ Real.sqrt R := fun y hy => by
    apply sliceLen_le_sqrt hRpos hB1
    have := hy.1; dsimp [y0] at this; rw [div_le_iff₀ sqrt8_pos] at this; linarith
  have hg_mono_left : MonotoneOn g (Set.Icc y0 yA) := by
    intro y1 hy1 y2 hy2 hle
    by_cases hA1 : A = 1
    · subst hA1
      have hy0A_eq : y0 = yA := by dsimp [y0, yA, cA]; ring
      have heq : y1 = y2 := by linarith [hy1.1, hy1.2, hy2.1, hy2.2]
      rw [heq]
    · have hAgt : 1 < A := lt_of_le_of_ne hA (Ne.symm hA1)
      have hc1 : 0 ≤ y1 * Real.sqrt 8 + (s1 - s2) ∧ y1 * Real.sqrt 8 + (s1 - s2) ≤ cA := by
        have h1 := hy1.1; have h2 := hy1.2
        dsimp [y0, yA] at h1 h2
        rw [div_le_iff₀ sqrt8_pos] at h1; rw [le_div_iff₀ sqrt8_pos] at h2
        exact ⟨by linarith, by linarith⟩
      have hc2 : 0 ≤ y2 * Real.sqrt 8 + (s1 - s2) ∧ y2 * Real.sqrt 8 + (s1 - s2) ≤ cA := by
        have h1 := hy2.1; have h2 := hy2.2
        dsimp [y0, yA] at h1 h2
        rw [div_le_iff₀ sqrt8_pos] at h1; rw [le_div_iff₀ sqrt8_pos] at h2
        exact ⟨by linarith, by linarith⟩
      dsimp [g]
      rw [sliceLen_eq_on_left hRpos hAgt hAB hc1.1 hc1.2,
        sliceLen_eq_on_left hRpos hAgt hAB hc2.1 hc2.2]
      have hcoef : 0 ≤ 1 / (A - 1) - 1 / (B - 1) := by
        have := div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < A - 1) (by linarith : A - 1 ≤ B - 1)
        linarith
      have hcdiff : y1 * Real.sqrt 8 + (s1 - s2) ≤ y2 * Real.sqrt 8 + (s1 - s2) := by
        nlinarith [sqrt8_pos]
      have hmul := mul_le_mul_of_nonneg_right hcdiff hcoef
      have h1 : (y1 * Real.sqrt 8 + (s1 - s2)) / (A - 1) - (y1 * Real.sqrt 8 + (s1 - s2)) / (B - 1) =
          (y1 * Real.sqrt 8 + (s1 - s2)) * (1 / (A - 1) - 1 / (B - 1)) := by ring
      have h2 : (y2 * Real.sqrt 8 + (s1 - s2)) / (A - 1) - (y2 * Real.sqrt 8 + (s1 - s2)) / (B - 1) =
          (y2 * Real.sqrt 8 + (s1 - s2)) * (1 / (A - 1) - 1 / (B - 1)) := by ring
      linarith
  have hg_anti_right : AntitoneOn g (Set.Icc yA yB) := by
    intro y1 hy1 y2 hy2 hle
    have hc1 : cA ≤ y1 * Real.sqrt 8 + (s1 - s2) ∧ y1 * Real.sqrt 8 + (s1 - s2) ≤ cB := by
      have h1 := hy1.1; have h2 := hy1.2
      dsimp [yA, yB] at h1 h2
      rw [div_le_iff₀ sqrt8_pos] at h1; rw [le_div_iff₀ sqrt8_pos] at h2
      exact ⟨by linarith, by linarith⟩
    have hc2 : cA ≤ y2 * Real.sqrt 8 + (s1 - s2) ∧ y2 * Real.sqrt 8 + (s1 - s2) ≤ cB := by
      have h1 := hy2.1; have h2 := hy2.2
      dsimp [yA, yB] at h1 h2
      rw [div_le_iff₀ sqrt8_pos] at h1; rw [le_div_iff₀ sqrt8_pos] at h2
      exact ⟨by linarith, by linarith⟩
    dsimp [g]
    rw [sliceLen_eq_on_right hRpos hA hAB hc1.1 hc1.2,
      sliceLen_eq_on_right hRpos hA hAB hc2.1 hc2.2]
    have hcdiff : y1 * Real.sqrt 8 + (s1 - s2) ≤ y2 * Real.sqrt 8 + (s1 - s2) := by
      nlinarith [sqrt8_pos]
    have h1 := hR_antitone hRpos hcdiff
    have h2 : (y1 * Real.sqrt 8 + (s1 - s2)) / (B - 1) ≤ (y2 * Real.sqrt 8 + (s1 - s2)) / (B - 1) :=
      div_le_div_of_nonneg_right hcdiff (by linarith)
    linarith
  have hbound_left := monotoneOn_sum_sub_integral_le hy0A (Real.sqrt_nonneg R) hg_mono_left
    (fun y hy => hg_nn y ⟨hy.1, hy.2.trans hyAB⟩) (fun y hy => hg_le y ⟨hy.1, hy.2.trans hyAB⟩)
  have hbound_right := antitoneOn_sum_sub_integral_le hyAB (Real.sqrt_nonneg R) hg_anti_right
    (fun y hy => hg_nn y ⟨hy0A.trans hy.1, hy.2⟩) (fun y hy => hg_le y ⟨hy0A.trans hy.1, hy.2⟩)
  -- Compare ∑ Icc ⌈y0⌉ ⌊yB⌋ with (∑ Icc ⌈y0⌉ ⌊yA⌋) + (∑ Icc ⌈yA⌉ ⌊yB⌋)
  have hsum_split :
      |(∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) -
        ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) + (∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)))| ≤
      Real.sqrt R := by
    by_cases hAint : ⌊yA⌋ = ⌈yA⌉
    · -- yA is an integer kA: it may appear in both halves
      set kA : ℤ := ⌊yA⌋
      have hkA_eq : (kA : ℝ) = yA := by
        have h1 : (⌊yA⌋ : ℝ) ≤ yA := Int.floor_le yA
        have h2 : yA ≤ (⌈yA⌉ : ℝ) := Int.le_ceil yA
        rw [← hAint] at h2
        linarith
      have hceil_le : ⌈y0⌉ ≤ kA := by
        rw [Int.ceil_le, hkA_eq]; exact hy0A
      have hfloor_ge : kA ≤ ⌊yB⌋ := by
        rw [Int.le_floor, hkA_eq]; exact hyAB
      have hleft_eq : Finset.Icc ⌈y0⌉ ⌊yA⌋ = Finset.Icc ⌈y0⌉ kA := rfl
      have hright_eq : Finset.Icc ⌈yA⌉ ⌊yB⌋ = insert kA (Finset.Icc (kA + 1) ⌊yB⌋) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : kA ∉ Finset.Icc (kA + 1) ⌊yB⌋ := by simp
      have hfull : Finset.Icc ⌈y0⌉ ⌊yB⌋ = Finset.Icc ⌈y0⌉ kA ∪ Finset.Icc (kA + 1) ⌊yB⌋ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc ⌈y0⌉ kA) (Finset.Icc (kA + 1) ⌊yB⌋) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rcases Finset.mem_Icc.mp hk1 with ⟨_, h2⟩
        rcases Finset.mem_Icc.mp hk2 with ⟨h1, _⟩
        omega
      rw [hfull, Finset.sum_union hdisj, hleft_eq, hright_eq, Finset.sum_insert hnotmem]
      have hrew : (∑ b ∈ Finset.Icc ⌈y0⌉ kA, g (b : ℝ)) + (∑ b ∈ Finset.Icc (kA + 1) ⌊yB⌋, g (b : ℝ)) -
          ((∑ b ∈ Finset.Icc ⌈y0⌉ kA, g (b : ℝ)) + (g (kA : ℝ) + ∑ b ∈ Finset.Icc (kA + 1) ⌊yB⌋, g (b : ℝ))) =
          -g (kA : ℝ) := by ring
      rw [hrew, abs_neg, abs_of_nonneg (hg_nn yA ⟨hy0A, hyAB⟩ |>.trans_eq (by rw [hkA_eq]))]
      rw [hkA_eq]; exact hg_le yA ⟨hy0A, hyAB⟩
    · -- yA is not an integer, so ⌈yA⌉ = ⌊yA⌋ + 1 and the two halves are disjoint!
      have hstep : ⌈yA⌉ = ⌊yA⌋ + 1 := by
        have h1 : ⌊yA⌋ ≤ ⌈yA⌉ := by
          have : (⌊yA⌋ : ℝ) ≤ (⌈yA⌉ : ℝ) := (Int.floor_le yA).trans (Int.le_ceil yA)
          exact_mod_cast this
        have h2 : ⌈yA⌉ ≤ ⌊yA⌋ + 1 := by
          have : yA < (⌊yA⌋ : ℝ) + 1 := Int.lt_floor_add_one yA
          exact Int.ceil_le.mpr (by push_cast; linarith)
        omega
      have hfull : Finset.Icc ⌈y0⌉ ⌊yB⌋ = Finset.Icc ⌈y0⌉ ⌊yA⌋ ∪ Finset.Icc ⌈yA⌉ ⌊yB⌋ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]
        have h1 : ⌈y0⌉ ≤ ⌈yA⌉ := Int.ceil_mono hy0A
        have h2 : ⌊yA⌋ ≤ ⌊yB⌋ := Int.floor_mono hyAB
        omega
      have hdisj : Disjoint (Finset.Icc ⌈y0⌉ ⌊yA⌋) (Finset.Icc ⌈yA⌉ ⌊yB⌋) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rcases Finset.mem_Icc.mp hk1 with ⟨_, h2⟩
        rcases Finset.mem_Icc.mp hk2 with ⟨h1, _⟩
        omega
      rw [hfull, Finset.sum_union hdisj, sub_self, abs_zero]
      exact Real.sqrt_nonneg R
  -- Combine integrals and substitute c = y * √8 + (s1 - s2)
  have hint_full : ∫ y in y0..yB, g y = (R / (2 * Real.sqrt 8)) * Real.log (B / A) := by
    have hcomp := intervalIntegral.integral_comp_mul_add (f := sliceLen R A B)
      (a := y0) (b := yB) sqrt8_pos.ne' (s1 - s2)
    have h0 : Real.sqrt 8 * y0 + (s1 - s2) = 0 := by
      dsimp [y0]; field_simp [sqrt8_pos.ne']; ring
    have hB_end : Real.sqrt 8 * yB + (s1 - s2) = cB := by
      dsimp [yB]; field_simp [sqrt8_pos.ne']; ring
    rw [h0, hB_end, integral_sliceLen hRpos hA hAB] at hcomp
    have hcongr : ∫ y in y0..yB, g y = ∫ y in y0..yB, sliceLen R A B (Real.sqrt 8 * y + (s1 - s2)) :=
      intervalIntegral.integral_congr fun y _ => by dsimp [g]; rw [mul_comm]
    rw [hcongr, hcomp, smul_eq_mul]
    ring
  have hi_left : IntervalIntegrable g volume y0 yA := by
    have hm : MonotoneOn g (Set.uIcc y0 yA) := by rw [Set.uIcc_of_le hy0A]; exact hg_mono_left
    exact hm.intervalIntegrable
  have hi_right : IntervalIntegrable g volume yA yB := by
    have ha : AntitoneOn g (Set.uIcc yA yB) := by rw [Set.uIcc_of_le hyAB]; exact hg_anti_right
    exact ha.intervalIntegrable
  have hint_split : ∫ y in y0..yB, g y = (∫ y in y0..yA, g y) + (∫ y in yA..yB, g y) :=
    (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
  -- Triangle inequality!
  have hsum_int : |(∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in y0..yB, g y| ≤ 5 * Real.sqrt R := by
    rw [hint_split]
    have h1 := abs_add_le
      ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) -
        ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) + (∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ))))
      (((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) - ∫ y in y0..yA, g y) +
        ((∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in yA..yB, g y))
    have h2 := abs_add_le
      ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) - ∫ y in y0..yA, g y)
      ((∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in yA..yB, g y)
    have hrew : (∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) -
          ((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) + (∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ))) +
        (((∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yA⌋, g (b : ℝ)) - ∫ y in y0..yA, g y) +
          ((∑ b ∈ Finset.Icc ⌈yA⌉ ⌊yB⌋, g (b : ℝ)) - ∫ y in yA..yB, g y)) =
        (∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) - ((∫ y in y0..yA, g y) + ∫ y in yA..yB, g y) := by ring
    rw [hrew] at h1
    linarith
  rw [← hint_full]
  have htri := abs_sub_le (F.card : ℝ) (∑ b ∈ Finset.Icc ⌈y0⌉ ⌊yB⌋, g (b : ℝ)) (∫ y in y0..yB, g y)
  linarith

/-- Shifted hyperbolic lattice count in `Ω(R; A, B)` for all `phi^(-8) ≤ A ≤ B ≤ phi^8`. -/
private lemma shifted_sector_count {R A B s1 s2 : ℝ}
    (hRpos : 0 < R) (hAlo : phi ^ (-8 : ℤ) ≤ A) (hAB : A ≤ B) (hBhi : B ≤ phi ^ 8) :
    ∀ (F : Finset (ℤ × ℤ)),
      (∀ p : ℤ × ℤ, p ∈ F ↔
        let u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
        let v := (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2
        0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v) →
      |(F.card : ℝ) - (R / (2 * Real.sqrt 8)) * Real.log (B / A)| ≤ 40 * Real.sqrt R + 10 := by
  intro F hF
  have hApos : 0 < A := lt_of_lt_of_le (zpow_pos phi_pos _) hAlo
  have hBpos : 0 < B := lt_of_lt_of_le hApos hAB
  by_cases hABeq : A = B
  · subst hABeq
    have hemp : F = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp
      have h := (hF p).mp hp
      dsimp at h
      linarith [h.2.2.2.1, h.2.2.2.2]
    rw [hemp, Finset.card_empty, div_self hApos.ne', Real.log_one]
    simp; positivity
  have hABlt : A < B := lt_of_le_of_ne hAB hABeq
  by_cases hA1 : 1 ≤ A
  · -- Directly use shifted_sector_count_ge_one
    have h := shifted_sector_count_ge_one hRpos hA1 hABlt hBhi
      (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v)
      (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv.le, hBv⟩)
      (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.le⟩)
      F hF
    linarith [Real.sqrt_nonneg R]
  · push Not at hA1
    by_cases hB1 : B ≤ 1
    · -- Swap u and v via (a, b) ↦ (a + b, -b), mapping A ≤ u/v < B to B⁻¹ < v/u ≤ A⁻¹
      set A' : ℝ := B⁻¹
      set B' : ℝ := A⁻¹
      have hA'1 : 1 ≤ A' := one_le_inv₀ hBpos |>.mpr hB1
      have hA'B' : A' < B' := inv_strictAnti₀ hApos hABlt
      have hB'8 : B' ≤ phi ^ 8 := by
        dsimp [B']
        rw [inv_le_comm₀ hApos (pow_pos phi_pos 8)]
        simpa [zpow_neg] using hAlo
      let F' : Finset (ℤ × ℤ) := F.image (fun p => (p.1 + 2 * p.2, -p.2))
      have hF'_card : F'.card = F.card := by
        apply Finset.card_image_of_injective
        intro p1 p2 h
        have h1 : p1.1 + 2 * p1.2 = p2.1 + 2 * p2.2 := congrArg Prod.fst h
        have h2 : -p1.2 = -p2.2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      have hF'_mem : ∀ q : ℤ × ℤ, q ∈ F' ↔
          let u := (q.1 : ℝ) + (q.2 : ℝ) * phi + s2
          let v := (q.1 : ℝ) + (q.2 : ℝ) * phiBar + s1
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A' * v < u ∧ u ≤ B' * v := by
        intro q
        simp only [F', Finset.mem_image]
        constructor
        · rintro ⟨p, hp, rfl⟩
          have h := (hF p).mp hp
          dsimp at h ⊢
          have hu_eq : ((p.1 + 2 * p.2 : ℤ) : ℝ) + ((-p.2 : ℤ) : ℝ) * phi + s2 =
              (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2 := by
            push_cast; linear_combination -(p.2 : ℝ) * phi_add_phiBar
          have hv_eq : ((p.1 + 2 * p.2 : ℤ) : ℝ) + ((-p.2 : ℤ) : ℝ) * phiBar + s1 =
              (p.1 : ℝ) + (p.2 : ℝ) * phi + s1 := by
            push_cast; linear_combination -(p.2 : ℝ) * phi_add_phiBar
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], ?_, ?_⟩
          · dsimp [A']; rw [inv_mul_lt_iff₀ hBpos]; linarith [h.2.2.2.2]
          · dsimp [B']; rw [inv_mul_eq_div, le_div_iff₀ hApos]; linarith [h.2.2.2.1]
        · intro h
          refine ⟨(q.1 + 2 * q.2, -q.2), ?_, Prod.ext (by omega) (by omega)⟩
          rw [hF]
          dsimp at h ⊢
          have hu_eq : ((q.1 + 2 * q.2 : ℤ) : ℝ) + ((-q.2 : ℤ) : ℝ) * phi + s1 =
              (q.1 : ℝ) + (q.2 : ℝ) * phiBar + s1 := by
            push_cast; linear_combination -(q.2 : ℝ) * phi_add_phiBar
          have hv_eq : ((q.1 + 2 * q.2 : ℤ) : ℝ) + ((-q.2 : ℤ) : ℝ) * phiBar + s2 =
              (q.1 : ℝ) + (q.2 : ℝ) * phi + s2 := by
            push_cast; linear_combination -(q.2 : ℝ) * phi_add_phiBar
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], ?_, ?_⟩
          · dsimp [B'] at h
            have hle := h.2.2.2.2
            rw [inv_mul_eq_div, le_div_iff₀ hApos] at hle; linarith
          · dsimp [A'] at h
            have hlt := h.2.2.2.1
            rw [inv_mul_lt_iff₀ hBpos] at hlt; linarith
      have hbound := shifted_sector_count_ge_one (s1 := s2) (s2 := s1) hRpos hA'1 hA'B' hB'8
        (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A' * v < u ∧ u ≤ B' * v)
        (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv, hBv.le⟩)
        (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.le, hp.2.2.2.2⟩)
        F' hF'_mem
      have hlog : Real.log (B' / A') = Real.log (B / A) := by
        dsimp [A', B']
        rw [inv_div_inv]
      rw [hF'_card, hlog] at hbound
      linarith [Real.sqrt_nonneg R]
    · -- A < 1 < B: split F into F1 (A ≤ u/v < 1) and F2 (1 ≤ u/v < B)
      push Not at hB1
      let F1 := F.filter (fun p =>
        ((p.1 : ℝ) + (p.2 : ℝ) * phi + s1) < ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2))
      let F2 := F.filter (fun p =>
        ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2) ≤ ((p.1 : ℝ) + (p.2 : ℝ) * phi + s1))
      have hdisj : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        linarith
      have hunion : F = F1 ∪ F2 := by
        ext p; simp only [F1, F2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          by_cases hlt : ((p.1 : ℝ) + (p.2 : ℝ) * phi + s1) < ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2)
          · left; exact ⟨hp, hlt⟩
          · right; exact ⟨hp, le_of_not_gt hlt⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hcard_split : (F.card : ℝ) = (F1.card : ℝ) + (F2.card : ℝ) := by
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
      -- Bound F1 via the B ≤ 1 swap argument
      have hF1_mem : ∀ p : ℤ × ℤ, p ∈ F1 ↔
          let u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
          let v := (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < 1 * v := by
        intro p; simp only [F1, Finset.mem_filter, hF, one_mul]
        constructor
        · rintro ⟨⟨h1, h2, h3, h4, _⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4, by nlinarith⟩, h5⟩
      have hF2_mem : ∀ p : ℤ × ℤ, p ∈ F2 ↔
          let u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
          let v := (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v ≤ u ∧ u < B * v := by
        intro p; simp only [F2, Finset.mem_filter, hF, one_mul]
        constructor
        · rintro ⟨⟨h1, h2, h3, _, h5⟩, h4⟩; exact ⟨h1, h2, h3, h4, h5⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, by nlinarith, h5⟩, h4⟩
      -- F2 bound
      have hb2 := shifted_sector_count_ge_one hRpos le_rfl hB1 hBhi
        (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v ≤ u ∧ u < B * v)
        (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv.le, hBv⟩)
        (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.le⟩)
        F2 hF2_mem
      -- F1 bound via swap
      let F1' : Finset (ℤ × ℤ) := F1.image (fun p => (p.1 + 2 * p.2, -p.2))
      have hF1'_card : F1'.card = F1.card := by
        apply Finset.card_image_of_injective
        intro p1 p2 h
        have h1 : p1.1 + 2 * p1.2 = p2.1 + 2 * p2.2 := congrArg Prod.fst h
        have h2 : -p1.2 = -p2.2 := congrArg Prod.snd h
        exact Prod.ext (by omega) (by omega)
      have hAinv_gt : 1 < A⁻¹ := one_lt_inv₀ hApos |>.mpr hA1
      have hAinv_8 : A⁻¹ ≤ phi ^ 8 := by
        rw [inv_le_comm₀ hApos (pow_pos phi_pos 8)]
        simpa [zpow_neg] using hAlo
      have hF1'_mem : ∀ q : ℤ × ℤ, q ∈ F1' ↔
          let u := (q.1 : ℝ) + (q.2 : ℝ) * phi + s2
          let v := (q.1 : ℝ) + (q.2 : ℝ) * phiBar + s1
          0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v < u ∧ u ≤ A⁻¹ * v := by
        intro q
        simp only [F1', Finset.mem_image, one_mul]
        constructor
        · rintro ⟨p, hp, rfl⟩
          have h := (hF1_mem p).mp hp; dsimp at h ⊢
          have hu_eq : ((p.1 + 2 * p.2 : ℤ) : ℝ) + ((-p.2 : ℤ) : ℝ) * phi + s2 =
              (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2 := by
            push_cast; linear_combination -(p.2 : ℝ) * phi_add_phiBar
          have hv_eq : ((p.1 + 2 * p.2 : ℤ) : ℝ) + ((-p.2 : ℤ) : ℝ) * phiBar + s1 =
              (p.1 : ℝ) + (p.2 : ℝ) * phi + s1 := by
            push_cast; linear_combination -(p.2 : ℝ) * phi_add_phiBar
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], by linarith [h.2.2.2.2], ?_⟩
          rw [inv_mul_eq_div, le_div_iff₀ hApos]; linarith [h.2.2.2.1]
        · intro h
          refine ⟨(q.1 + 2 * q.2, -q.2), ?_, Prod.ext (by omega) (by omega)⟩
          rw [hF1_mem]; dsimp at h ⊢
          have hu_eq : ((q.1 + 2 * q.2 : ℤ) : ℝ) + ((-q.2 : ℤ) : ℝ) * phi + s1 =
              (q.1 : ℝ) + (q.2 : ℝ) * phiBar + s1 := by
            push_cast; linear_combination -(q.2 : ℝ) * phi_add_phiBar
          have hv_eq : ((q.1 + 2 * q.2 : ℤ) : ℝ) + ((-q.2 : ℤ) : ℝ) * phiBar + s2 =
              (q.1 : ℝ) + (q.2 : ℝ) * phi + s2 := by
            push_cast; linear_combination -(q.2 : ℝ) * phi_add_phiBar
          rw [hu_eq, hv_eq]
          refine ⟨h.2.1, h.1, by linarith [h.2.2.1], ?_, by linarith [h.2.2.2.1]⟩
          have hle := h.2.2.2.2
          rw [inv_mul_eq_div, le_div_iff₀ hApos] at hle; linarith
      have hb1 := shifted_sector_count_ge_one (s1 := s2) (s2 := s1) hRpos le_rfl hAinv_gt hAinv_8
        (fun u v => 0 < u ∧ 0 < v ∧ u * v ≤ R ∧ 1 * v < u ∧ u ≤ A⁻¹ * v)
        (fun u v hv huv hAv hBv => ⟨by nlinarith, hv, huv, hAv, hBv.le⟩)
        (fun u v hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.le, hp.2.2.2.2⟩)
        F1' hF1'_mem
      rw [hF1'_card, div_one, Real.log_inv] at hb1
      rw [div_one] at hb2
      have hlog_eq : Real.log (B / A) = -Real.log A + Real.log B := by
        rw [Real.log_div hBpos.ne' hApos.ne']; ring
      rw [hcard_split, hlog_eq]
      have hrew : (F1.card : ℝ) + (F2.card : ℝ) - (R / (2 * Real.sqrt 8)) * (-Real.log A + Real.log B) =
          ((F1.card : ℝ) - (R / (2 * Real.sqrt 8)) * (-Real.log A)) +
          ((F2.card : ℝ) - (R / (2 * Real.sqrt 8)) * Real.log B) := by ring
      rw [hrew]
      exact (abs_add_le _ _).trans (by linarith)

/-! ### Section 5: Hyperbolic sector congruence lattice counting -/

set_option maxHeartbeats 900000 in
/-- Exact lattice-point count in any hyperbolic sector `qSector X α β` in a residue class `d ∣ x - r`. -/
theorem card_sector_congruence_approx {X : ℝ} (hX : 0 ≤ X) {d : QGold} (hd : d ≠ 0) (r : QGold)
    {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2) :
    |(((qSector X α β).filter (fun z => d ∣ z - r)).card : ℝ) -
      (2 * Real.log phi / Real.sqrt 8) * (β - α) * (X / (qnorm d : ℝ))| ≤
    40 * Real.sqrt (X / (qnorm d : ℝ)) + 10 := by
  by_cases hX0 : X = 0
  · subst hX0
    have hemp : (qSector 0 α β).filter (fun z => d ∣ z - r) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz _
      rw [mem_qSector le_rfl (by linarith) hβ] at hz
      have hpos : 0 < qnorm z := (qnorm_pos_iff z).mpr hz.1.ne_zero
      have hle : (qnorm z : ℝ) ≤ 0 := hz.2.1
      have : (0 : ℝ) < (qnorm z : ℝ) := by exact_mod_cast hpos
      linarith
    rw [hemp, Finset.card_empty]; simp
  have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
  set d0 : QGold := toPrimary d
  have hd0_prim : IsPrimary d0 := toPrimary_isPrimary hd
  have hd0_tp : IsTP d0 := hd0_prim.isTP
  have hd0_assoc : Associated d0 d := toPrimary_associated d
  have hd0_norm : qnorm d0 = qnorm d := qnorm_toPrimary d
  have hdn_pos : (0 : ℝ) < (qnorm d : ℝ) := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  set R : ℝ := X / (qnorm d : ℝ)
  have hRpos : 0 < R := div_pos hXpos hdn_pos
  set γ : ℝ := theta d0
  have hγ_bounds : 0 ≤ γ ∧ γ < 1 := (isPrimary_iff_theta.mp hd0_prim).2
  set A : ℝ := phi ^ (4 * (α - γ))
  set B : ℝ := phi ^ (4 * (β - γ))
  have hAlo : phi ^ (-8 : ℤ) ≤ A := by
    dsimp [A]
    rw [← Real.rpow_intCast phi (-8)]
    exact Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by push_cast; linarith)
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by linarith)
  have hBhi : B ≤ phi ^ 8 := by
    dsimp [B]
    rw [show phi ^ (8 : ℕ) = phi ^ ((8 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by push_cast; linarith)
  set s1 : ℝ := emb1 r / emb1 d0
  set s2 : ℝ := emb2 r / emb2 d0
  have hS_eq : (qSector X α β).filter (fun z => d ∣ z - r) =
      (qSector X α β).filter (fun z => d0 ∣ z - r) := by
    ext z; simp only [Finset.mem_filter, hd0_assoc.dvd_iff_dvd_left]
  -- Bijection between S and F ⊆ ℤ × ℤ via w ↦ r + d0 * ⟨w.1, w.2⟩
  let S := (qSector X α β).filter (fun z => d0 ∣ z - r)
  let toW : QGold → ℤ × ℤ := fun z =>
    let w := EuclideanDomain.quotient (z - r) d0
    (w.re, w.im)
  let F : Finset (ℤ × ℤ) := S.image toW
  have hdiv_exact : ∀ z, d0 ∣ z - r → d0 * EuclideanDomain.quotient (z - r) d0 = z - r := by
    intro z hdz
    have hrem : EuclideanDomain.remainder (z - r) d0 = 0 :=
      EuclideanDomain.mod_eq_zero.mpr hdz
    have hq := EuclideanDomain.quotient_mul_add_remainder_eq (z - r) d0
    rw [hrem, add_zero] at hq
    exact hq
  have hF_card : F.card = S.card := by
    apply Finset.card_image_of_injOn
    intro z1 hz1 z2 hz2 heq
    have h1 := hdiv_exact z1 (Finset.mem_filter.mp hz1).2
    have h2 := hdiv_exact z2 (Finset.mem_filter.mp hz2).2
    have hw_eq : EuclideanDomain.quotient (z1 - r) d0 = EuclideanDomain.quotient (z2 - r) d0 := by
      have hr : (toW z1).1 = (toW z2).1 := congrArg Prod.fst heq
      have hi : (toW z1).2 = (toW z2).2 := congrArg Prod.snd heq
      ext
      · exact hr
      · exact hi
    have hsub : z1 - r = z2 - r := by rw [← h1, ← h2, hw_eq]
    linear_combination hsub
  have hd0_prod : emb1 d0 * emb2 d0 = (qnorm d : ℝ) := by
    rw [← hd0_norm, hd0_tp.norm_eq_qnorm]
  have hd0_rat : emb1 d0 / emb2 d0 = phi ^ (4 * γ) := emb1_div_emb2_eq_phi_rpow hd0_tp
  have hF_mem : ∀ p : ℤ × ℤ, p ∈ F ↔
      let u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
      let v := (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2
      0 < u ∧ 0 < v ∧ u * v ≤ R ∧ A * v ≤ u ∧ u < B * v := by
    intro p
    set w : QGold := ⟨p.1, p.2⟩
    set z : QGold := r + d0 * w
    have hu_eq : emb1 z = emb1 d0 * ((p.1 : ℝ) + (p.2 : ℝ) * phi + s1) := by
      dsimp [z, s1, w]
      rw [emb1_add, emb1_mul]
      change emb1 r + emb1 d0 * ((p.1 : ℝ) + (p.2 : ℝ) * phi) = _
      field_simp [hd0_tp.emb1_pos.ne']; ring
    have hv_eq : emb2 z = emb2 d0 * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2) := by
      dsimp [z, s2, w]
      rw [emb2_add, emb2_mul]
      change emb2 r + emb2 d0 * ((p.1 : ℝ) + (p.2 : ℝ) * phiBar) = _
      field_simp [hd0_tp.emb2_pos.ne']; ring
    have htoW_z : toW z = p := by
      have hsub : z - r = d0 * w := by dsimp [z]; ring
      have hq : EuclideanDomain.quotient (d0 * w) d0 = w := by
        have hrem : EuclideanDomain.remainder (d0 * w) d0 = 0 :=
          EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right d0 w)
        have hmul := EuclideanDomain.quotient_mul_add_remainder_eq (d0 * w) d0
        rw [hrem, add_zero] at hmul
        exact mul_left_cancel₀ hd0_tp.ne_zero hmul
      dsimp [toW]; rw [hsub, hq]
    have hiff_z : p ∈ F ↔ z ∈ S := by
      constructor
      · intro hp
        rcases Finset.mem_image.mp hp with ⟨z', hz', hto⟩
        have h1 := hdiv_exact z' (Finset.mem_filter.mp hz').2
        have hw' : EuclideanDomain.quotient (z' - r) d0 = w := by
          ext
          · exact congrArg Prod.fst hto
          · exact congrArg Prod.snd hto
        have hz'eq : z' = z := by
          have : z' - r = d0 * w := by rw [← h1, hw']
          dsimp [z]; linear_combination this
        rwa [← hz'eq]
      · intro hz
        exact Finset.mem_image.mpr ⟨z, hz, htoW_z⟩
    rw [hiff_z]
    dsimp only [S]
    rw [Finset.mem_filter, mem_qSector hX (by linarith) hβ]
    have hdvd_z : d0 ∣ z - r := ⟨w, by dsimp [z]; ring⟩
    simp only [hdvd_z, and_true]
    set u := (p.1 : ℝ) + (p.2 : ℝ) * phi + s1
    set v := (p.1 : ℝ) + (p.2 : ℝ) * phiBar + s2
    have htp_iff : IsTP z ↔ 0 < u ∧ 0 < v := by
      rw [isTP_iff_emb, hu_eq, hv_eq,
        mul_pos_iff_of_pos_left hd0_tp.emb1_pos, mul_pos_iff_of_pos_left hd0_tp.emb2_pos]
    constructor
    · rintro ⟨htp, hle, hta, htb⟩
      obtain ⟨hu_pos, hv_pos⟩ := htp_iff.mp htp
      have huv : u * v ≤ R := by
        have hprod : emb1 z * emb2 z = (qnorm z : ℝ) := htp.norm_eq_qnorm.symm
        rw [hu_eq, hv_eq] at hprod
        have hmul : (qnorm d : ℝ) * (u * v) = (qnorm z : ℝ) := by
          calc (qnorm d : ℝ) * (u * v) = (emb1 d0 * emb2 d0) * (u * v) := by rw [hd0_prod]
            _ = (emb1 d0 * u) * (emb2 d0 * v) := by ring
            _ = (qnorm z : ℝ) := hprod
        dsimp [R]; rw [le_div_iff₀ hdn_pos]; linarith
      have hrat_z : emb1 z / emb2 z = phi ^ (4 * γ) * (u / v) := by
        rw [hu_eq, hv_eq, mul_div_mul_comm, hd0_rat]
      have hphi_z : emb1 z / emb2 z = phi ^ (4 * theta z) := emb1_div_emb2_eq_phi_rpow htp
      have hAv : A * v ≤ u := by
        rw [← le_div_iff₀ hv_pos]
        have hpow : phi ^ (4 * α) ≤ phi ^ (4 * theta z) :=
          Real.rpow_le_rpow_of_exponent_le one_lt_phi.le (by linarith)
        rw [← hphi_z, hrat_z] at hpow
        have hsplit : phi ^ (4 * α) = phi ^ (4 * γ) * A := by
          dsimp [A]; rw [← Real.rpow_add phi_pos]; congr 1; ring
        rw [hsplit] at hpow
        exact le_of_mul_le_mul_left hpow (Real.rpow_pos_of_pos phi_pos _)
      have hBv : u < B * v := by
        rw [← div_lt_iff₀ hv_pos]
        have hpow : phi ^ (4 * theta z) < phi ^ (4 * β) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_phi (by linarith)
        rw [← hphi_z, hrat_z] at hpow
        have hsplit : phi ^ (4 * β) = phi ^ (4 * γ) * B := by
          dsimp [B]; rw [← Real.rpow_add phi_pos]; congr 1; ring
        rw [hsplit] at hpow
        exact lt_of_mul_lt_mul_left hpow (Real.rpow_pos_of_pos phi_pos _).le
      exact ⟨hu_pos, hv_pos, huv, hAv, hBv⟩
    · rintro ⟨hu_pos, hv_pos, huv, hAv, hBv⟩
      have htp : IsTP z := htp_iff.mpr ⟨hu_pos, hv_pos⟩
      have hle : (qnorm z : ℝ) ≤ X := by
        have hprod : emb1 z * emb2 z = (qnorm z : ℝ) := htp.norm_eq_qnorm.symm
        rw [hu_eq, hv_eq] at hprod
        have hmul : (qnorm d : ℝ) * (u * v) = (qnorm z : ℝ) := by
          calc (qnorm d : ℝ) * (u * v) = (emb1 d0 * emb2 d0) * (u * v) := by rw [hd0_prod]
            _ = (emb1 d0 * u) * (emb2 d0 * v) := by ring
            _ = (qnorm z : ℝ) := hprod
        dsimp [R] at huv; rw [le_div_iff₀ hdn_pos] at huv; linarith
      have hrat_z : emb1 z / emb2 z = phi ^ (4 * γ) * (u / v) := by
        rw [hu_eq, hv_eq, mul_div_mul_comm, hd0_rat]
      have hphi_z : emb1 z / emb2 z = phi ^ (4 * theta z) := emb1_div_emb2_eq_phi_rpow htp
      have hta : α ≤ theta z := by
        have hpow : phi ^ (4 * α) ≤ phi ^ (4 * theta z) := by
          rw [← hphi_z, hrat_z]
          have hsplit : phi ^ (4 * α) = phi ^ (4 * γ) * A := by
            dsimp [A]; rw [← Real.rpow_add phi_pos]; congr 1; ring
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hv_pos).mpr hAv)
            (Real.rpow_pos_of_pos phi_pos _).le
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos phi_pos _) hpow
        rw [Real.log_rpow phi_pos, Real.log_rpow phi_pos] at hlog
        nlinarith [log_phi_pos]
      have htb : theta z < β := by
        have hpow : phi ^ (4 * theta z) < phi ^ (4 * β) := by
          rw [← hphi_z, hrat_z]
          have hsplit : phi ^ (4 * β) = phi ^ (4 * γ) * B := by
            dsimp [B]; rw [← Real.rpow_add phi_pos]; congr 1; ring
          rw [hsplit]
          exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hv_pos).mpr hBv)
            (Real.rpow_pos_of_pos phi_pos _)
        have hlog := Real.log_lt_log (Real.rpow_pos_of_pos phi_pos _) hpow
        rw [Real.log_rpow phi_pos, Real.log_rpow phi_pos] at hlog
        nlinarith [log_phi_pos]
      exact ⟨htp, hle, hta, htb⟩
  have hbound := shifted_sector_count hRpos hAlo hAB hBhi F hF_mem
  have hlog : Real.log (B / A) = 4 * (β - α) * Real.log phi := by
    dsimp [A, B]
    rw [← Real.rpow_sub phi_pos, Real.log_rpow phi_pos]
    ring
  rw [hS_eq, ← hF_card]
  have hmain : (R / (2 * Real.sqrt 8)) * Real.log (B / A) =
      (2 * Real.log phi / Real.sqrt 8) * (β - α) * R := by
    rw [hlog]; ring
  rw [hmain] at hbound
  exact hbound

/-- Specialization to `qPrimaryBall X` (`α = 0, β = 1`) in a residue class `d ∣ z - r`. -/
theorem card_qPrimaryBall_congruence_approx (X : ℕ) {d : QGold} (hd : d ≠ 0) (r : QGold) :
    |(((qPrimaryBall X).filter (fun z => d ∣ z - r)).card : ℝ) -
      (2 * Real.log phi / Real.sqrt 8) * ((X : ℝ) / (qnorm d : ℝ))| ≤
    40 * Real.sqrt ((X : ℝ) / (qnorm d : ℝ)) + 10 := by
  have h := card_sector_congruence_approx (X := (X : ℝ)) (Nat.cast_nonneg X) hd r
    (α := 0) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [qSector_zero_one_eq_qPrimaryBall (Nat.cast_nonneg X), Nat.floor_natCast] at h
  simpa using h

/-- Specialization to `qPrimaryBall X` with modulus `d = 1`. -/
theorem card_qPrimaryBall_approx (X : ℕ) :
    |((qPrimaryBall X).card : ℝ) - (2 * Real.log phi / Real.sqrt 8) * (X : ℝ)| ≤
    40 * Real.sqrt (X : ℝ) + 10 := by
  have h := card_qPrimaryBall_congruence_approx X (d := 1) one_ne_zero 0
  have hfilt : (qPrimaryBall X).filter (fun z => (1 : QGold) ∣ z - 0) = qPrimaryBall X := by
    ext z; simp
  rw [hfilt, qnorm_one] at h
  simpa using h

/-- Linear upper bound on `(qPrimaryBall X).card` for all `X : ℕ`. -/
lemma card_qPrimaryBall_le_linear {X : ℕ} (hX : 1 ≤ X) :
    ((qPrimaryBall X).card : ℝ) ≤ 60 * (X : ℝ) := by
  have h := (abs_le.mp (card_qPrimaryBall_approx X)).2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hsr : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    have : Real.sqrt (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hlog : Real.log phi < 1 := by
    have h1 : phi < Real.exp 1 := by unfold phi; linarith [sqrt8_lt_three,Real.exp_one_gt_d9]
    have := Real.log_lt_log phi_pos h1
    rwa [Real.log_exp] at this
  have hcoef : 2 * Real.log phi / Real.sqrt 8 ≤ 1 := by
    rw [div_le_one sqrt8_pos]; linarith [sqrt8_gt_two]
  nlinarith

end

end QGold2Mitsui


