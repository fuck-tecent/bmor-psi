import Conjectures.Erdos.EpsMrtL2ShortVariance.Center
import Conjectures.Erdos.EpsMrtL2ShortVariance.MellinAveraging
import Conjectures.Erdos.EpsMrtL2ShortVariance.Windows

namespace MrtShortVariance

open Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

private theorem divisor_sum_eq_interval (b : ℕ → ℂ) {n D : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors.filter (fun d => d ≤ D), b d) =
      ∑ d ∈ Icc 1 D, if d ∣ n then b d else 0 := by
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  exact ⟨fun ⟨⟨hd, _⟩, hD⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hn, hD⟩, hd⟩,
    fun ⟨⟨_, hD⟩, hd⟩ => ⟨⟨hd, hn.ne'⟩, hD⟩⟩

private theorem sum_Ioc_divisor_indicator (b : ℂ) {A B d : ℕ}
    (hAB : A ≤ B) (hd : 0 < d) :
    (∑ n ∈ Ioc A B, if d ∣ n then b else 0) =
      (((B / d - A / d : ℕ) : ℂ)) * b := by
  have hp (N : ℕ) : (∑ n ∈ Ioc 0 N, if d ∣ n then b else 0) = ((N / d : ℕ) : ℂ) * b := by
    rw [sum_divisible_Ioc (fun _ => b) N d hd]
    simp
  have hs := sum_Ioc_consecutive (fun n => if d ∣ n then b else 0) (Nat.zero_le A) hAB
  rw [hp A, hp B] at hs
  rw [Nat.cast_sub (Nat.div_le_div_right hAB)]
  linear_combination hs

private theorem divisor_count_error {A B d : ℕ} (hAB : A ≤ B) (hd : 0 < d) :
    |((B / d - A / d : ℕ) : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
  have hb (n : ℕ) : (↑(n / d) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d < ↑(n / d) + 1 := by
    have he : ⌊(n : ℝ) / d⌋₊ = n / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
    rw [← he]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rw [Nat.cast_sub (Nat.div_le_div_right hAB), Nat.cast_sub hAB, sub_div]
  exact abs_le.mpr ⟨by linarith [(hb A).1, (hb B).2], by linarith [(hb A).2, (hb B).1]⟩

private theorem truncated_correction_interval (g : ℕ → ℂ) {A B : ℕ}
    (hAB : A ≤ B) (D : ℕ) :
    ‖(∑ n ∈ Ioc A B, ∑ d ∈ n.divisors.filter (fun d => d ≤ D), halaszUnitCorrection g d) -
        ((B - A : ℕ) : ℂ) * unitMean g D‖ ≤ ∑ d ∈ Icc 1 D, ‖halaszUnitCorrection g d‖ := by
  let b := halaszUnitCorrection g
  have he (n : ℕ) (hn : n ∈ Ioc A B) := divisor_sum_eq_interval b (D := D)
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)
  have hs := sum_congr rfl he
  rw [hs, sum_comm, unitMean, mul_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hmem
  have hd := (mem_Icc.mp hmem).1
  rw [sum_Ioc_divisor_indicator (b d) hAB hd]
  change ‖((B / d - A / d : ℕ) : ℂ) * b d - ((B - A : ℕ) : ℂ) * (b d / (d : ℂ))‖ ≤ ‖b d‖
  rw [show ((B - A : ℕ) : ℂ) * (b d / (d : ℂ)) = (((B - A : ℕ) : ℂ) / d) * b d by ring,
    ← sub_mul, norm_mul]
  have hh := divisor_count_error hAB hd
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (B - A),
    ← Complex.ofReal_natCast d, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hh

private def correctionTail (g : ℕ → ℂ) (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => D < d), ‖halaszUnitCorrection g d‖

private theorem correctionTail_nonneg (g : ℕ → ℂ) (D n : ℕ) : 0 ≤ correctionTail g D n :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem norm_correctionTail_le (g : ℕ → ℂ) (hm : Multiplicative g) (h₁ : g 1 = 1)
    {D n : ℕ} (hn : 0 < n) :
    ‖g n - ∑ d ∈ n.divisors.filter (fun d => d ≤ D), halaszUnitCorrection g d‖ ≤
      correctionTail g D n := by
  rw [halasz_unit_correction_divisor_sum g hm h₁ hn, ← sum_filter_add_sum_filter_not n.divisors
    (fun d => d ≤ D) (halaszUnitCorrection g), add_sub_cancel_left]
  simpa only [not_le, correctionTail] using norm_sum_le
    (n.divisors.filter (fun d => ¬d ≤ D)) (fun d => halaszUnitCorrection g d)

private theorem correctionTail_count (g : ℕ → ℂ) (D B : ℕ) :
    (∑ n ∈ Ioc 0 B, correctionTail g D n) ≤
      (B : ℝ) * ∑ d ∈ Ioc D B, ‖halaszUnitCorrection g d‖ / (d : ℝ) := by
  let w := fun d : ℕ => if D < d then ‖halaszUnitCorrection g d‖ else 0
  have hw (d : ℕ) : 0 ≤ w d := by unfold w; split_ifs <;> positivity
  have he (n : ℕ) : correctionTail g D n = ∑ d ∈ n.divisorsAntidiagonal, w d.1 := by
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => w a), ← sum_filter]
    rfl
  simp_rw [he]
  rw [show Ioc 0 B = Icc 1 B by ext n; simp only [mem_Ioc, mem_Icc]; omega,
    halasz_real_hyperbola (fun d _ => w d)]
  have hh : (∑ d ∈ Icc 1 B, w d / (d : ℝ)) =
      ∑ d ∈ Ioc D B, ‖halaszUnitCorrection g d‖ / (d : ℝ) := by
    unfold w
    simp_rw [ite_div, zero_div, ← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [← hh, mul_sum]
  apply sum_le_sum
  intro d _
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ ≤ ((B : ℝ) / (d : ℝ)) * w d :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (hw d)
    _ = _ := by ring

private theorem correction_mean_diff (g : ℕ → ℂ) (hm : Multiplicative g) (h₁ : g 1 = 1)
    (hb : OneBounded g) {X : ℝ} (hX : 2 ≤ X) {B : ℕ} (hB : ⌊2 * X⌋₊ ≤ B) (D : ℕ) :
    ‖shortMean g X X - unitMean g D‖ ≤
      (2 / X) * (∑ d ∈ Icc 1 D, ‖halaszUnitCorrection g d‖ +
        (B : ℝ) * ∑ d ∈ Ioc D B, ‖halaszUnitCorrection g d‖ / (d : ℝ)) + 1 / X := by
  let A := ⌊X⌋₊
  let U := ⌊2 * X⌋₊
  let L := U - A
  let S := ∑ n ∈ Ioc A U, g n
  let b := halaszUnitCorrection g
  let c := unitMean g D
  have hX0 : 0 < X := by linarith
  have hAU : A ≤ U := Nat.floor_mono (by linarith)
  have hflo (x : ℝ) (hx : 0 ≤ x) : x - 1 ≤ (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x :=
    ⟨by linarith [Nat.lt_floor_add_one x], Nat.floor_le hx⟩
  have hL : |(L : ℝ) - X| ≤ 1 := by
    dsimp only [L]
    rw [Nat.cast_sub hAU]
    obtain ⟨h₁, h₂⟩ := hflo X hX0.le
    obtain ⟨h₃, h₄⟩ := hflo (2 * X) (by positivity)
    exact abs_le.mpr ⟨by dsimp only [A, U]; linarith, by dsimp only [A, U]; linarith⟩
  have hLlo : X / 2 ≤ (L : ℝ) := by linarith [(abs_le.mp hL).1]
  have hL0 : 0 < (L : ℝ) := by linarith
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mp hL0).ne'
  have hS : ‖S‖ ≤ (L : ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ Ioc A U, (1 : ℝ) := sum_le_sum
        (fun n hn => hb n ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1))
      _ = _ := by simp [L]
  have hSC : ‖S - (L : ℂ) * c‖ ≤
      (∑ d ∈ Icc 1 D, ‖b d‖) + (B : ℝ) * ∑ d ∈ Ioc D B, ‖b d‖ / (d : ℝ) := by
    let V := ∑ n ∈ Ioc A U, ∑ d ∈ n.divisors.filter (fun d => d ≤ D), b d
    have hV := truncated_correction_interval g hAU D
    have hS' : ‖S - V‖ ≤ (B : ℝ) * ∑ d ∈ Ioc D B, ‖b d‖ / (d : ℝ) := by
      unfold S V
      rw [← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun n hn => norm_correctionTail_le g hm h₁
        ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1))).trans
      exact (sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1,
          (mem_Ioc.mp hn).2.trans hB⟩) (fun n _ _ => correctionTail_nonneg g D n)).trans
        (correctionTail_count g D B)
    rw [show S - (L : ℂ) * c = (S - V) + (V - (L : ℂ) * c) by ring]
    exact (norm_add_le _ _).trans ((add_le_add hS' hV).trans_eq (by ring))
  have hd : ‖S / (L : ℂ) - c‖ ≤
      (2 / X) * ((∑ d ∈ Icc 1 D, ‖b d‖) + (B : ℝ) * ∑ d ∈ Ioc D B, ‖b d‖ / (d : ℝ)) := by
    rw [show S / (L : ℂ) - c = (S - (L : ℂ) * c) / (L : ℂ) by field_simp,
      norm_div, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
    apply mul_le_mul _ hSC (norm_nonneg _) (by positivity)
    simpa only [inv_div, one_div] using one_div_le_one_div_of_le (by positivity : 0 < X / 2) hLlo
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX0.ne'
  have hshift : ‖S / (X : ℂ) - S / (L : ℂ)‖ ≤ 1 / X := by
    rw [show S / (X : ℂ) - S / (L : ℂ) = ((L : ℂ) - (X : ℂ)) * S / ((X : ℂ) * (L : ℂ)) by
      field_simp, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hX0.le, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_div_of_nonneg_right (mul_le_mul hL hS (norm_nonneg _) (by norm_num)) (by positivity)).trans_eq
    field_simp
  have he : shortMean g X X = S / (X : ℂ) := by
    unfold shortMean
    rw [show X + X = 2 * X by ring]
    change ((1 / X : ℝ) : ℂ) * S = _
    push_cast
    ring
  rw [he, show S / (X : ℂ) - c = (S / (X : ℂ) - S / (L : ℂ)) + (S / (L : ℂ) - c) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hshift hd).trans_eq (by ring))

theorem unit_backwardMean_mass (g : ℕ → ℂ) (hm : Multiplicative g) (h₁ : g 1 = 1)
    (hb : OneBounded g) {X : ℝ} (hX : 2 ≤ X) {B K : ℕ}
    (hB : ⌊2 * X⌋₊ ≤ B) (hK : 0 < K) (hKA : K ≤ ⌊X⌋₊) (D : ℕ) :
    let a := fun n => g n - shortMean g X X
    let M := ∑ d ∈ Icc 1 D, ‖halaszUnitCorrection g d‖
    let E := ∑ d ∈ Ioc D B, ‖halaszUnitCorrection g d‖ / (d : ℝ)
    (∑ n ∈ Ioc ⌊X⌋₊ B, ‖backwardMean a K n‖) ≤
      (B : ℝ) * (M / K + (2 / X) * (M + B * E) + 1 / X + E) := by
  dsimp only
  let A := ⌊X⌋₊
  let a := fun n => g n - shortMean g X X
  let b := halaszUnitCorrection g
  let c := shortMean g X X
  let M := ∑ d ∈ Icc 1 D, ‖b d‖
  let E := ∑ d ∈ Ioc D B, ‖b d‖ / (d : ℝ)
  let F := M / (K : ℝ) + (2 / X) * (M + (B : ℝ) * E) + 1 / X
  let v := correctionTail g D
  have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hAB : A ≤ B := (Nat.floor_mono (show X ≤ 2 * X by linarith)).trans hB
  have hp (n : ℕ) (hn : n ∈ Ioc A B) :
      ‖backwardMean a K n‖ ≤ F + (∑ j ∈ range K, v (n - j)) / (K : ℝ) := by
    have hKn := hKA.trans (mem_Ioc.mp hn).1.le
    let V := fun m : ℕ => ∑ d ∈ m.divisors.filter (fun d => d ≤ D), b d
    have he :
        backwardMean a K n =
          ((∑ m ∈ Ioc (n - K) n, V m) - (K : ℂ) * unitMean g D) / (K : ℂ) +
          (unitMean g D - c) + (∑ m ∈ Ioc (n - K) n, (g m - V m)) / (K : ℂ) := by
      rw [backwardMean_eq_interval a hKn]
      unfold a
      simp only [sum_sub_distrib, sum_const, Nat.card_Ioc,
        show n - (n - K) = K by omega, nsmul_eq_mul]
      change ((∑ m ∈ Ioc (n - K) n, g m) - (K : ℂ) * c) / _ = _
      field_simp
      ring
    have hV := truncated_correction_interval g (Nat.sub_le n K) D
    rw [show n - (n - K) = K by omega] at hV
    have htail : ‖∑ m ∈ Ioc (n - K) n, (g m - V m)‖ ≤ ∑ j ∈ range K, v (n - j) := by
      have hh := sum_le_sum (s := Ioc (n - K) n) (fun m hm' =>
        norm_correctionTail_le g hm h₁ (D := D) ((Nat.zero_le _).trans_lt (mem_Ioc.mp hm').1))
      rw [show (∑ j ∈ range K, v (n - j)) = ∑ m ∈ Ioc (n - K) n, v m by
        have hs := backwardMean_eq_interval (fun m => (v m : ℂ)) hKn
        unfold backwardMean at hs
        simp only [← Complex.ofReal_sum] at hs
        exact Complex.ofReal_injective ((div_left_inj₀ hKc).mp hs)]
      exact (norm_sum_le _ _).trans hh
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_div, Complex.norm_natCast]
    apply add_le_add _ (div_le_div_of_nonneg_right htail hKr.le)
    apply (norm_add_le _ _).trans
    rw [norm_div, Complex.norm_natCast, norm_sub_rev (unitMean g D)]
    exact (add_le_add (div_le_div_of_nonneg_right hV hKr.le)
      (correction_mean_diff g hm h₁ hb hX hB D)).trans_eq (by unfold F; ring)
  have hv :
      (∑ n ∈ Ioc A B, (∑ j ∈ range K, v (n - j)) / (K : ℝ)) ≤ (B : ℝ) * E := by
    rw [← sum_div, sum_comm]
    apply (div_le_iff₀ hKr).mpr
    calc
      _ ≤ ∑ _j ∈ range K, (B : ℝ) * E := by
        apply sum_le_sum
        intro j hj
        have hjA := (mem_range.mp hj).le.trans hKA
        rw [sum_Ioc_backward_shift v hjA hAB]
        exact (sum_le_sum_of_subset_of_nonneg
          (Ioc_subset_Ioc (Nat.zero_le (A - j)) (Nat.sub_le B j))
          (fun n _ _ => correctionTail_nonneg g D n)).trans (correctionTail_count g D B)
      _ = _ := by simp [mul_comm]
  have hF : 0 ≤ F := by unfold F M E; positivity
  calc
    _ ≤ ∑ n ∈ Ioc A B, (F + (∑ j ∈ range K, v (n - j)) / (K : ℝ)) := sum_le_sum hp
    _ ≤ (B : ℝ) * F + (B : ℝ) * E := by
      rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B A) hF) hv
    _ = _ := by unfold F; ring

end

end MrtShortVariance
