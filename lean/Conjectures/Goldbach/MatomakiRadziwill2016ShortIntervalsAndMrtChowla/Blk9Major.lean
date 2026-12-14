import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk1GrhArith
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk3Sieve
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk6cGlue

namespace Mr2016
noncomputable section
open Real Finset

/-! ### blk9: elementary facts -/

private theorem blk9_abs_lamR_le_one (n : ℕ) : |lamR n| ≤ 1 := by
  unfold lamR
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.liouville_apply hn]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

private theorem blk9_lamR_mul (m n : ℕ) : lamR (m * n) = lamR m * lamR n := by
  unfold lamR
  rw [ArithmeticFunction.liouville_apply_mul]
  push_cast
  ring

private theorem blk9_mrInd_mem (P₁ Q₁ Y : ℝ) (n : ℕ) :
    0 ≤ mrInd P₁ Q₁ Y n ∧ mrInd P₁ Q₁ Y n ≤ 1 := by
  unfold mrInd
  split_ifs <;> norm_num

private theorem blk9_coef_le (P₁ Q₁ Y : ℝ) (n : ℕ) : |mrInd P₁ Q₁ Y n * lamR n| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (blk9_mrInd_mem P₁ Q₁ Y n).1]
  calc mrInd P₁ Q₁ Y n * |lamR n| ≤ 1 * 1 :=
        mul_le_mul (blk9_mrInd_mem P₁ Q₁ Y n).2 (blk9_abs_lamR_le_one n) (abs_nonneg _)
          zero_le_one
    _ = 1 := by ring

private theorem blk9_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

/-! ### blk9: the additive character -/

private theorem blk9_ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem blk9_ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private theorem blk9_norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem blk9_norm_ee_sub (x y : ℝ) : ‖ee x - ee y‖ ≤ 2 * Real.pi * |x - y| := by
  have hxy : y + (x - y) = x := by ring
  have h1 : ee x - ee y = ee y * (ee (x - y) - 1) := by
    rw [mul_sub, mul_one, ← blk9_ee_add, hxy]
  have h2 : ee (x - y) = Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
    unfold ee
    congr 1
    push_cast
    ring
  rw [h1, norm_mul, blk9_norm_ee, one_mul, h2]
  refine le_trans Real.norm_exp_I_mul_ofReal_sub_one_le (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos]

private theorem blk9_ee_mod (a : ℤ) (q n : ℕ) (hq : 0 < q) :
    ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) = ee (((n % q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ))) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdecomp : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n q).symm
  have hqa : (q : ℝ) * ((a : ℝ) / (q : ℝ)) = a := by field_simp
  have h1 : (n : ℝ) * ((a : ℝ) / (q : ℝ)) =
      ((((n / q : ℕ) : ℤ) * a : ℤ) : ℝ) + ((n % q : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) := by
    rw [Int.cast_mul, Int.cast_natCast, hdecomp]
    linear_combination ((n / q : ℕ) : ℝ) * hqa
  rw [h1, blk9_ee_add, blk9_ee_int, one_mul]

/-! ### blk9: residue-class sums -/

/-- The sum of `c` over `n ∈ (u, u + h]` with `n % q = b`. -/
private def blk9_cls (c : ℕ → ℝ) (q b u h : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc u (u + h)).filter (fun n => n % q = b), c n

private theorem blk9_sum_classes {M : Type*} [AddCommMonoid M] (f : ℕ → M) (s : Finset ℕ)
    (q : ℕ) (hq : 0 < q) :
    ∑ n ∈ s, f n = ∑ b ∈ Finset.range q, ∑ n ∈ s.filter (fun n => n % q = b), f n :=
  (Finset.sum_fiberwise_of_maps_to (g := fun n => n % q)
    (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hq)) f).symm

private theorem blk9_cls_abs_le (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (q b u h : ℕ) :
    |blk9_cls c q b u h| ≤ h := by
  unfold blk9_cls
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun n _ => hc n) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.Ioc u (u + h)).filter (fun n => n % q = b)).card ≤ h := by
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Nat.card_Ioc]
    omega
  exact_mod_cast hcard

/-- One short window: the additive twist `e(n a / q)` is constant on residue classes and
`e(n θ)` moves by at most `2 π |θ| ℓ` on a window of length `ℓ`. -/
private theorem blk9_sub_window (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (α : ℝ) (a : ℤ) (q : ℕ)
    (hq : 0 < q) (u ℓ : ℕ) :
    ‖∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * α)‖ ≤
      ∑ b ∈ Finset.range q, |blk9_cls c q b u ℓ| +
        2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = α - (a : ℝ) / (q : ℝ) := ⟨_, rfl⟩
  rw [← hθ]
  have hsplit : ∀ n : ℕ, ee ((n : ℝ) * α) =
      ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) * ee ((n : ℝ) * θ) := by
    intro n
    rw [← blk9_ee_add]
    congr 1
    rw [hθ]
    ring
  have h1 : ∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * α) =
      ee ((u : ℝ) * θ) *
          ∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) +
        ∑ n ∈ Finset.Ioc u (u + ℓ), (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hsplit n]
    ring
  rw [h1]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · rw [norm_mul, blk9_norm_ee, one_mul,
      blk9_sum_classes (fun n => (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))))
        (Finset.Ioc u (u + ℓ)) q hq]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
    have hcl : ∑ n ∈ (Finset.Ioc u (u + ℓ)).filter (fun n => n % q = b),
        (c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) =
        ee ((b : ℝ) * ((a : ℝ) / (q : ℝ))) * ((blk9_cls c q b u ℓ : ℝ) : ℂ) := by
      unfold blk9_cls
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_filter] at hn
      rw [blk9_ee_mod a q n hq, hn.2]
      ring
    rw [hcl, norm_mul, blk9_norm_ee, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · refine le_trans (norm_sum_le _ _) ?_
    have hb : ∀ n ∈ Finset.Ioc u (u + ℓ), ‖(c n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        (ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ))‖ ≤ 2 * Real.pi * |θ| * ℓ := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [norm_mul, norm_mul, blk9_norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h2 := blk9_norm_ee_sub ((n : ℝ) * θ) ((u : ℝ) * θ)
      have hnu : (u : ℝ) ≤ n := by exact_mod_cast hn.1.le
      have hnu2 : (n : ℝ) ≤ u + ℓ := by exact_mod_cast hn.2
      have h3 : |(n : ℝ) * θ - (u : ℝ) * θ| ≤ |θ| * ℓ := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) - u := by linarith
        rw [← sub_mul, abs_mul, abs_of_nonneg hnn]
        calc ((n : ℝ) - u) * |θ| ≤ (ℓ : ℝ) * |θ| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = |θ| * ℓ := mul_comm _ _
      have h4 : ‖ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ)‖ ≤ 2 * Real.pi * (|θ| * ℓ) :=
        le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
      calc |c n| * ‖ee ((n : ℝ) * θ) - ee ((u : ℝ) * θ)‖ ≤ 1 * (2 * Real.pi * (|θ| * ℓ)) :=
            mul_le_mul (hc n) h4 (norm_nonneg _) zero_le_one
        _ = 2 * Real.pi * |θ| * ℓ := by ring
    refine le_trans (Finset.sum_le_sum hb) (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.add_sub_cancel_left]
    ring

/-! ### blk9: splitting a long window into short ones -/

private theorem blk9_Ioc_blocks {M : Type*} [AddCommMonoid M] (F : ℕ → M) (x ℓ R : ℕ) :
    ∑ n ∈ Finset.Ioc x (x + R * ℓ), F n =
      ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ioc (x + r * ℓ) (x + r * ℓ + ℓ), F n := by
  induction R with
  | zero => simp
  | succ R ih =>
    have e : x + (R + 1) * ℓ = x + R * ℓ + ℓ := by ring
    rw [e, Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive F (Nat.le_add_right x (R * ℓ)) (Nat.le_add_right _ ℓ)]

private theorem blk9_window_split (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (x L ℓ R : ℕ)
    (hRL : R * ℓ ≤ L) :
    ‖∑ n ∈ Finset.Ioc x (x + L), F n‖ ≤
      ∑ r ∈ Finset.range R, ‖∑ n ∈ Finset.Ioc (x + r * ℓ) (x + r * ℓ + ℓ), F n‖ +
        ((L : ℝ) - (R : ℝ) * ℓ) := by
  have hle : x + R * ℓ ≤ x + L := Nat.add_le_add_left hRL x
  rw [← Finset.sum_Ioc_consecutive F (Nat.le_add_right x (R * ℓ)) hle, blk9_Ioc_blocks F x ℓ R]
  refine le_trans (norm_add_le _ _) (add_le_add (norm_sum_le _ _) ?_)
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun n _ => hF n) (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.add_sub_add_left,
    Nat.cast_sub hRL, Nat.cast_mul]

/-! ### blk9: short-minus-long per class -/

/-- Short average minus long average of the class `b mod q`, on the window starting at `u`. -/
private def blk9_SL (c : ℕ → ℝ) (q b ℓ H₂ u : ℕ) : ℝ :=
  blk9_cls c q b u ℓ / ℓ - blk9_cls c q b u H₂ / H₂

private def blk9_G (c : ℕ → ℝ) (q ℓ H₂ u : ℕ) : ℝ :=
  ∑ b ∈ Finset.range q, |blk9_SL c q b ℓ H₂ u|

private def blk9_Lam (c : ℕ → ℝ) (q H₂ u : ℕ) : ℝ :=
  (∑ b ∈ Finset.range q, |blk9_cls c q b u H₂|) / H₂

private theorem blk9_G_nonneg (c : ℕ → ℝ) (q ℓ H₂ u : ℕ) : 0 ≤ blk9_G c q ℓ H₂ u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem blk9_cls_split (c : ℕ → ℝ) (q ℓ H₂ u : ℕ) (hℓ : 0 < ℓ) (hH : 0 < H₂) :
    ∑ b ∈ Finset.range q, |blk9_cls c q b u ℓ| ≤
      ℓ * blk9_G c q ℓ H₂ u + ℓ * blk9_Lam c q H₂ u := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hHR : (0 : ℝ) < H₂ := by exact_mod_cast hH
  have hR : (ℓ : ℝ) * blk9_G c q ℓ H₂ u + ℓ * blk9_Lam c q H₂ u =
      ∑ b ∈ Finset.range q, ((ℓ : ℝ) * |blk9_SL c q b ℓ H₂ u| +
        (ℓ : ℝ) * (|blk9_cls c q b u H₂| / H₂)) := by
    unfold blk9_G blk9_Lam
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  rw [hR]
  refine Finset.sum_le_sum fun b _ => ?_
  have hc1 : (ℓ : ℝ) * (blk9_cls c q b u ℓ / ℓ) = blk9_cls c q b u ℓ :=
    mul_div_cancel₀ _ hℓR.ne'
  have e : blk9_cls c q b u ℓ = (ℓ : ℝ) * blk9_SL c q b ℓ H₂ u +
      (ℓ : ℝ) * (blk9_cls c q b u H₂ / H₂) := by
    unfold blk9_SL
    linear_combination -hc1
  calc |blk9_cls c q b u ℓ| = |(ℓ : ℝ) * blk9_SL c q b ℓ H₂ u +
        (ℓ : ℝ) * (blk9_cls c q b u H₂ / H₂)| := by rw [← e]
    _ ≤ |(ℓ : ℝ) * blk9_SL c q b ℓ H₂ u| + |(ℓ : ℝ) * (blk9_cls c q b u H₂ / H₂)| :=
        abs_add_le _ _
    _ = (ℓ : ℝ) * |blk9_SL c q b ℓ H₂ u| + (ℓ : ℝ) * (|blk9_cls c q b u H₂| / H₂) := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hℓR, abs_of_pos hHR]

/-! ### blk9: averaging over the window start -/

private theorem blk9_shift_sum (G : ℕ → ℝ) (x₀ N ℓ R : ℕ) :
    ∑ x ∈ Finset.Icc x₀ N, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 ≤
      (R : ℝ) ^ 2 * ∑ u ∈ Finset.Icc x₀ (N + R * ℓ), G u ^ 2 := by
  have h1 : ∀ x, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 ≤
      (R : ℝ) * ∑ r ∈ Finset.range R, G (x + r * ℓ) ^ 2 := by
    intro x
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range R) (f := fun r => G (x + r * ℓ))
    simpa [Finset.card_range] using h
  calc ∑ x ∈ Finset.Icc x₀ N, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2
      ≤ ∑ x ∈ Finset.Icc x₀ N, (R : ℝ) * ∑ r ∈ Finset.range R, G (x + r * ℓ) ^ 2 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = (R : ℝ) * ∑ r ∈ Finset.range R, ∑ x ∈ Finset.Icc x₀ N, G (x + r * ℓ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (R : ℝ) * ∑ _r ∈ Finset.range R, ∑ u ∈ Finset.Icc x₀ (N + R * ℓ), G u ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (Nat.cast_nonneg _)
        rw [Finset.mem_range] at hr
        have hmap : ∑ x ∈ Finset.Icc x₀ N, G (x + r * ℓ) ^ 2 =
            ∑ u ∈ (Finset.Icc x₀ N).map (addRightEmbedding (r * ℓ)), G u ^ 2 := by
          rw [Finset.sum_map]
          simp only [addRightEmbedding_apply]
        rw [hmap]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro u hu
          simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply] at hu
          obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hu
          simp only [Finset.mem_Icc]
          have hrl : r * ℓ ≤ R * ℓ := Nat.mul_le_mul_right ℓ hr.le
          constructor <;> omega
        · intro u _ _
          exact sq_nonneg _
    _ = (R : ℝ) ^ 2 * ∑ u ∈ Finset.Icc x₀ (N + R * ℓ), G u ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Dyadic blocks `[x₀ 2^i, x₀ 2^(i+1))`. -/
private theorem blk9_dyadic (F : ℕ → ℝ) (hF : ∀ u, 0 ≤ F u) (x₀ U : ℕ) (hx₀ : 1 ≤ x₀)
    (K : ℝ) (hK : 0 ≤ K)
    (hblock : ∀ i : ℕ, x₀ * 2 ^ i ≤ U →
      ∑ u ∈ Finset.Ico (x₀ * 2 ^ i) (x₀ * 2 ^ (i + 1)), F u ≤ K * ((x₀ * 2 ^ i : ℕ) : ℝ)) :
    ∑ u ∈ Finset.Icc x₀ U, F u ≤ 2 * K * U := by
  classical
  have hex : ∃ n : ℕ, U < x₀ * 2 ^ n := ⟨U, by
    calc U < 2 ^ U := Nat.lt_two_pow_self
      _ ≤ x₀ * 2 ^ U := Nat.le_mul_of_pos_left _ hx₀⟩
  have hspec : U < x₀ * 2 ^ Nat.find hex := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, x₀ * 2 ^ m ≤ U :=
    fun m hm => not_lt.mp (Nat.find_min hex hm)
  have hpart : ∀ m ≤ Nat.find hex,
      ∑ u ∈ Finset.Ico x₀ (x₀ * 2 ^ m), F u ≤ K * ((x₀ * 2 ^ m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Finset.Ico_self, Finset.sum_empty]
      positivity
    | succ m ih =>
      intro hm
      have hm' : m < Nat.find hex := by omega
      have hle : x₀ ≤ x₀ * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
      have hle2 : x₀ * 2 ^ m ≤ x₀ * 2 ^ (m + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [← Finset.sum_Ico_consecutive F hle hle2]
      have h1 := ih hm'.le
      have h2 := hblock m (hmin m hm')
      have e : ((x₀ * 2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((x₀ * 2 ^ m : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e]
      linarith
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have hU : U < x₀ := by
      rw [h0, pow_zero, mul_one] at hspec
      exact hspec
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have h1 := hmin (Nat.find hex - 1) (by omega)
    have h2 : x₀ * 2 ^ Nat.find hex = 2 * (x₀ * 2 ^ (Nat.find hex - 1)) := by
      have e : Nat.find hex = Nat.find hex - 1 + 1 := by omega
      conv_lhs => rw [e]
      ring
    calc ∑ u ∈ Finset.Icc x₀ U, F u ≤ ∑ u ∈ Finset.Ico x₀ (x₀ * 2 ^ Nat.find hex), F u := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro u hu
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hu ⊢
            constructor <;> omega
          · intro u _ _
            exact hF u
      _ ≤ K * ((x₀ * 2 ^ Nat.find hex : ℕ) : ℝ) := hpart _ le_rfl
      _ ≤ 2 * K * U := by
          rw [h2]
          have h3 : ((x₀ * 2 ^ (Nat.find hex - 1) : ℕ) : ℝ) ≤ U := by exact_mod_cast h1
          push_cast at h3 ⊢
          nlinarith

/-! ### blk9: the long average per residue class (GRH Mertens and the sieve) -/

private theorem blk9_mertens_window (CM : ℝ) (hCM : 0 < CM)
    (hM : ∀ (y : ℝ) (q b : ℕ), 0 ≤ y → 1 ≤ q →
      |∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % q = b % q), lamR n| ≤
        CM * (y ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3))
    (q b u H₂ : ℕ) (hq : 1 ≤ q) (hb : b < q) :
    |∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), lamR n| ≤
      2 * CM * (((u + H₂ : ℕ) : ℝ) ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3) := by
  have hbq : b % q = b := Nat.mod_eq_of_lt hb
  have h1 := hM ((u + H₂ : ℕ) : ℝ) q b (Nat.cast_nonneg _) hq
  have h2 := hM (u : ℝ) q b (Nat.cast_nonneg _) hq
  rw [Nat.floor_natCast, hbq] at h1 h2
  have hsplit : ∑ n ∈ (Finset.Icc 1 (u + H₂)).filter (fun n => n % q = b), lamR n =
      ∑ n ∈ (Finset.Icc 1 u).filter (fun n => n % q = b), lamR n +
      ∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), lamR n := by
    rw [← Finset.sum_union]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hnu : n ≤ u
        · exact Or.inl ⟨⟨h1, hnu⟩, h3⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, by omega⟩, h3⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn1 hn2
      omega
  have hmono : (u : ℝ) ^ (101 / 200 : ℝ) ≤ ((u + H₂ : ℕ) : ℝ) ^ (101 / 200 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_add_right u H₂)
      (by norm_num)
  have e : ∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), lamR n =
      ∑ n ∈ (Finset.Icc 1 (u + H₂)).filter (fun n => n % q = b), lamR n -
      ∑ n ∈ (Finset.Icc 1 u).filter (fun n => n % q = b), lamR n := by
    rw [hsplit]
    ring
  rw [e]
  refine le_trans (blk9_abs_sub_le _ _) ?_
  have h3 : CM * ((u : ℝ) ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3) ≤
      CM * (((u + H₂ : ℕ) : ℝ) ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hCM.le
    linarith
  linarith

private theorem blk9_long_sum (c ind : ℕ → ℝ) (hc : ∀ n, c n = ind n * lamR n)
    (hind : ∀ n, 0 ≤ ind n ∧ ind n ≤ 1) (q u H₂ : ℕ) (hq : 0 < q) (A S : ℝ)
    (hA : ∀ b < q, |∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), lamR n| ≤ A)
    (hS : ∑ n ∈ Finset.Ioc u (u + H₂), (1 - ind n) ≤ S) :
    ∑ b ∈ Finset.range q, |blk9_cls c q b u H₂| ≤ q * A + S := by
  have h1 : ∀ b ∈ Finset.range q, |blk9_cls c q b u H₂| ≤ A +
      ∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), (1 - ind n) := by
    intro b hb
    rw [Finset.mem_range] at hb
    unfold blk9_cls
    have e : ∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), c n =
        ∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), lamR n -
        ∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), (1 - ind n) * lamR n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hc n]
      ring
    rw [e]
    refine le_trans (blk9_abs_sub_le _ _) (add_le_add (hA b hb) ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ => ?_)
    have hg : 0 ≤ 1 - ind n := by linarith [(hind n).2]
    rw [abs_mul, abs_of_nonneg hg]
    calc (1 - ind n) * |lamR n| ≤ (1 - ind n) * 1 :=
          mul_le_mul_of_nonneg_left (blk9_abs_lamR_le_one n) hg
      _ = 1 - ind n := mul_one _
  calc ∑ b ∈ Finset.range q, |blk9_cls c q b u H₂| ≤
      ∑ b ∈ Finset.range q, (A +
        ∑ n ∈ (Finset.Ioc u (u + H₂)).filter (fun n => n % q = b), (1 - ind n)) :=
        Finset.sum_le_sum h1
    _ = q * A + ∑ n ∈ Finset.Ioc u (u + H₂), (1 - ind n) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← blk9_sum_classes (fun n => 1 - ind n) _ q hq]
    _ ≤ q * A + S := by linarith

/-! ### blk9: removing `d₀ = gcd(b, q)` from a residue class -/

private theorem blk9_mrInd_scale (P₁ Q₁ Y : ℝ) (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (d m : ℕ) (hd : 1 ≤ d) (hdP : (d : ℝ) < P₁) :
    mrInd P₁ Q₁ Y (d * m) = mrInd P₁ Q₁ Y m := by
  have key : mrSet P₁ Q₁ Y (d * m) ↔ mrSet P₁ Q₁ Y m := by
    unfold mrSet
    refine forall₂_congr fun j hj => exists_congr fun p => ?_
    constructor
    · rintro ⟨hp, h1, h2, h3⟩
      refine ⟨hp, h1, h2, ?_⟩
      rcases (Nat.Prime.dvd_mul hp).mp h3 with h | h
      · exfalso
        have hpd : p ≤ d := Nat.le_of_dvd (by omega) h
        have hjP : P₁ ≤ mrP P₁ Q₁ j := (mr_scale_order hP hPQ j (Finset.mem_Icc.mp hj).1).1
        have hpd' : (p : ℝ) ≤ d := by exact_mod_cast hpd
        linarith
      · exact h
    · rintro ⟨hp, h1, h2, h3⟩
      exact ⟨hp, h1, h2, Dvd.dvd.mul_left h3 d⟩
  unfold mrInd
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

private theorem blk9_dvd_of_mod (n d₀ q₀ b₀ : ℕ) (h : n % (d₀ * q₀) = d₀ * b₀) : d₀ ∣ n := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd n (Dvd.intro q₀ rfl), h, Nat.mul_mod_right]

private theorem blk9_cls_scale (c : ℕ → ℝ) (q b d₀ q₀ b₀ u h : ℕ) (hd₀ : 0 < d₀)
    (hq : q = d₀ * q₀) (hb : b = d₀ * b₀) (hscale : ∀ m, c (d₀ * m) = lamR d₀ * c m) :
    blk9_cls c q b u h =
      lamR d₀ * ∑ m ∈ (Finset.Ioc (u / d₀) ((u + h) / d₀)).filter (fun m => m % q₀ = b₀),
        c m := by
  unfold blk9_cls
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun n => n / d₀) (fun m => d₀ * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
    rw [hq, hb] at hn3
    have hn' : d₀ * (n / d₀) = n := Nat.mul_div_cancel' (blk9_dvd_of_mod n d₀ q₀ b₀ hn3)
    refine ⟨⟨?_, Nat.div_le_div_right hn2⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd₀, Nat.mul_comm, hn']
      exact hn1
    · rw [← hn', Nat.mul_mod_mul_left] at hn3
      exact Nat.eq_of_mul_eq_mul_left hd₀ hn3
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
    obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · calc u < m * d₀ := (Nat.div_lt_iff_lt_mul hd₀).mp hm1
        _ = d₀ * m := Nat.mul_comm m d₀
    · calc d₀ * m = m * d₀ := Nat.mul_comm d₀ m
        _ ≤ u + h := (Nat.le_div_iff_mul_le hd₀).mp hm2
    · rw [hq, hb, Nat.mul_mod_mul_left, hm3]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨_, hn3⟩ := hn
    rw [hq, hb] at hn3
    exact Nat.mul_div_cancel' (blk9_dvd_of_mod n d₀ q₀ b₀ hn3)
  · intro m _
    exact Nat.mul_div_cancel_left m hd₀
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨_, hn3⟩ := hn
    rw [hq, hb] at hn3
    have hn' : d₀ * (n / d₀) = n := Nat.mul_div_cancel' (blk9_dvd_of_mod n d₀ q₀ b₀ hn3)
    conv_lhs => rw [← hn']
    rw [hscale]

private theorem blk9_cls_boundary (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (q₀ b₀ u h d₀ : ℕ)
    (hd₀ : 0 < d₀) :
    ∃ e : ℝ, |e| ≤ 1 ∧
      ∑ m ∈ (Finset.Ioc (u / d₀) ((u + h) / d₀)).filter (fun m => m % q₀ = b₀), c m =
        blk9_cls c q₀ b₀ (u / d₀) (h / d₀) + e := by
  have h1 : u / d₀ + h / d₀ ≤ (u + h) / d₀ := Nat.div_add_div_le_add_div
  have h2 : (u + h) / d₀ < u / d₀ + h / d₀ + 2 := by
    rw [Nat.div_lt_iff_lt_mul hd₀]
    have hu := Nat.lt_div_mul_add (a := u) hd₀
    have hh := Nat.lt_div_mul_add (a := h) hd₀
    have e : (u / d₀ + h / d₀ + 2) * d₀ = u / d₀ * d₀ + h / d₀ * d₀ + 2 * d₀ := by ring
    rw [e]
    omega
  refine ⟨∑ m ∈ (Finset.Ioc (u / d₀ + h / d₀) ((u + h) / d₀)).filter (fun m => m % q₀ = b₀),
    c m, ?_, ?_⟩
  · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun m _ => hc m) ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Ioc (u / d₀ + h / d₀) ((u + h) / d₀)).filter
        (fun m => m % q₀ = b₀)).card ≤ 1 := by
      refine le_trans (Finset.card_filter_le _ _) ?_
      rw [Nat.card_Ioc]
      omega
    exact_mod_cast hcard
  · unfold blk9_cls
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_Ioc_consecutive _ (Nat.le_add_right (u / d₀) (h / d₀)) h1]

/-- Comparison of the class short-minus-long average at scale `n` and at scale `m = n / d`. -/
private theorem blk9_SL_real (A₁ A₂ e₁ e₂ s d k K ℓ H : ℝ) (hs : |s| ≤ 1) (he₁ : |e₁| ≤ 1)
    (he₂ : |e₂| ≤ 1) (hA₁ : |A₁| ≤ k) (hA₂ : |A₂| ≤ K) (hd : 1 ≤ d) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hℓ1 : d * k ≤ ℓ) (hℓ2 : ℓ ≤ d * k + d) (hH1 : d * K ≤ H) (hH2 : H ≤ d * K + d)
    (hℓH : ℓ ≤ H) :
    |s * (A₁ + e₁) / ℓ - s * (A₂ + e₂) / H| ≤ (1 / d) * |A₁ / k - A₂ / K| + 4 / ℓ := by
  have hdpos : 0 < d := by linarith
  have hkpos : 0 < k := by linarith
  have hKpos : 0 < K := by linarith
  have hdk : 0 < d * k := mul_pos hdpos hkpos
  have hdK : 0 < d * K := mul_pos hdpos hKpos
  have hℓpos : 0 < ℓ := by linarith
  have hHpos : 0 < H := by linarith
  have hdne := hdpos.ne'
  have hkne := hkpos.ne'
  have hKne := hKpos.ne'
  have hℓne := hℓpos.ne'
  have hHne := hHpos.ne'
  have e : s * (A₁ + e₁) / ℓ - s * (A₂ + e₂) / H =
      s * ((1 / d) * (A₁ / k - A₂ / K) + A₁ * (1 / ℓ - 1 / (d * k)) -
        A₂ * (1 / H - 1 / (d * K)) + e₁ / ℓ - e₂ / H) := by
    field_simp
    ring
  rw [e, abs_mul]
  have b1 : |A₁ * (1 / ℓ - 1 / (d * k))| ≤ 1 / ℓ := by
    have h1 : 1 / ℓ ≤ 1 / (d * k) := one_div_le_one_div_of_le hdk hℓ1
    have hneg : 1 / ℓ - 1 / (d * k) ≤ 0 := by linarith
    rw [abs_mul, abs_of_nonpos hneg]
    have h2 : k * -(1 / ℓ - 1 / (d * k)) = (ℓ - d * k) / (d * ℓ) := by
      field_simp
      ring
    have h3 : (ℓ - d * k) / (d * ℓ) ≤ 1 / ℓ := by
      rw [div_le_div_iff₀ (by positivity) hℓpos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hℓ2) hℓpos.le]
    calc |A₁| * -(1 / ℓ - 1 / (d * k)) ≤ k * -(1 / ℓ - 1 / (d * k)) :=
          mul_le_mul_of_nonneg_right hA₁ (by linarith)
      _ = (ℓ - d * k) / (d * ℓ) := h2
      _ ≤ 1 / ℓ := h3
  have b2 : |A₂ * (1 / H - 1 / (d * K))| ≤ 1 / H := by
    have h1 : 1 / H ≤ 1 / (d * K) := one_div_le_one_div_of_le hdK hH1
    have hneg : 1 / H - 1 / (d * K) ≤ 0 := by linarith
    rw [abs_mul, abs_of_nonpos hneg]
    have h2 : K * -(1 / H - 1 / (d * K)) = (H - d * K) / (d * H) := by
      field_simp
      ring
    have h3 : (H - d * K) / (d * H) ≤ 1 / H := by
      rw [div_le_div_iff₀ (by positivity) hHpos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hH2) hHpos.le]
    calc |A₂| * -(1 / H - 1 / (d * K)) ≤ K * -(1 / H - 1 / (d * K)) :=
          mul_le_mul_of_nonneg_right hA₂ (by linarith)
      _ = (H - d * K) / (d * H) := h2
      _ ≤ 1 / H := h3
  have b3 : |e₁ / ℓ| ≤ 1 / ℓ := by
    rw [abs_div, abs_of_pos hℓpos]
    gcongr
  have b4 : |e₂ / H| ≤ 1 / H := by
    rw [abs_div, abs_of_pos hHpos]
    gcongr
  have b0 : |(1 / d) * (A₁ / k - A₂ / K)| = (1 / d) * |A₁ / k - A₂ / K| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
  have hHℓ : 1 / H ≤ 1 / ℓ := one_div_le_one_div_of_le hℓpos hℓH
  have h4 : 4 / ℓ = 4 * (1 / ℓ) := by ring
  have t1 := abs_add_le ((1 / d) * (A₁ / k - A₂ / K)) (A₁ * (1 / ℓ - 1 / (d * k)))
  have t2 := blk9_abs_sub_le ((1 / d) * (A₁ / k - A₂ / K) + A₁ * (1 / ℓ - 1 / (d * k)))
    (A₂ * (1 / H - 1 / (d * K)))
  have t3 := abs_add_le ((1 / d) * (A₁ / k - A₂ / K) + A₁ * (1 / ℓ - 1 / (d * k)) -
    A₂ * (1 / H - 1 / (d * K))) (e₁ / ℓ)
  have t4 := blk9_abs_sub_le ((1 / d) * (A₁ / k - A₂ / K) + A₁ * (1 / ℓ - 1 / (d * k)) -
    A₂ * (1 / H - 1 / (d * K)) + e₁ / ℓ) (e₂ / H)
  have hT : |(1 / d) * (A₁ / k - A₂ / K) + A₁ * (1 / ℓ - 1 / (d * k)) -
      A₂ * (1 / H - 1 / (d * K)) + e₁ / ℓ - e₂ / H| ≤ (1 / d) * |A₁ / k - A₂ / K| + 4 / ℓ := by
    linarith
  calc |s| * |(1 / d) * (A₁ / k - A₂ / K) + A₁ * (1 / ℓ - 1 / (d * k)) -
        A₂ * (1 / H - 1 / (d * K)) + e₁ / ℓ - e₂ / H|
      ≤ 1 * |(1 / d) * (A₁ / k - A₂ / K) + A₁ * (1 / ℓ - 1 / (d * k)) -
        A₂ * (1 / H - 1 / (d * K)) + e₁ / ℓ - e₂ / H| :=
        mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ ≤ (1 / d) * |A₁ / k - A₂ / K| + 4 / ℓ := by rw [one_mul]; exact hT

/-! ### blk9: Dirichlet characters for a coprime class -/

private theorem blk9_char_point (q₀ b₀ m : ℕ) [NeZero q₀] (hcop : Nat.Coprime b₀ q₀)
    (hb₀ : b₀ < q₀) (x : ℝ) :
    ((if m % q₀ = b₀ then x else 0 : ℝ) : ℂ) =
      (1 / (Nat.totient q₀ : ℂ)) * ∑ ψ : DirichletCharacter ℂ q₀,
        ψ ((b₀ : ZMod q₀)⁻¹) * ((x : ℂ) * ψ (m : ZMod q₀)) := by
  have hun : IsUnit (b₀ : ZMod q₀) := (ZMod.isUnit_iff_coprime b₀ q₀).mpr hcop
  have htot : (Nat.totient q₀ : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))).ne'
  have hsum : ∑ ψ : DirichletCharacter ℂ q₀, ψ ((b₀ : ZMod q₀)⁻¹) * ((x : ℂ) * ψ (m : ZMod q₀)) =
      (x : ℂ) * ∑ ψ : DirichletCharacter ℂ q₀, ψ ((b₀ : ZMod q₀)⁻¹) * ψ (m : ZMod q₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  rw [hsum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hun (m : ZMod q₀)]
  have hiff : (b₀ : ZMod q₀) = (m : ZMod q₀) ↔ m % q₀ = b₀ := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb₀]
  by_cases h : m % q₀ = b₀
  · have h' : (b₀ : ZMod q₀) = (m : ZMod q₀) := hiff.mpr h
    rw [ite_eq_left h, ite_eq_left h']
    field_simp
  · have h' : ¬ (b₀ : ZMod q₀) = (m : ZMod q₀) := fun hc => h (hiff.mp hc)
    rw [ite_eq_right h, ite_eq_right h']
    simp

private theorem blk9_char_window (c : ℕ → ℝ) (q₀ b₀ : ℕ) [NeZero q₀] (hcop : Nat.Coprime b₀ q₀)
    (hb₀ : b₀ < q₀) (y k : ℕ) :
    ((blk9_cls c q₀ b₀ y k : ℝ) : ℂ) = (1 / (Nat.totient q₀ : ℂ)) *
      ∑ ψ : DirichletCharacter ℂ q₀,
        ψ ((b₀ : ZMod q₀)⁻¹) * winSum (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k := by
  unfold blk9_cls winSum
  rw [Finset.sum_filter, Complex.ofReal_sum]
  simp only [blk9_char_point q₀ b₀ _ hcop hb₀]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.mul_sum]

private theorem blk9_char_SL (c : ℕ → ℝ) (q₀ b₀ : ℕ) [NeZero q₀] (hcop : Nat.Coprime b₀ q₀)
    (hb₀ : b₀ < q₀) (y k K : ℕ) :
    |blk9_cls c q₀ b₀ y k / k - blk9_cls c q₀ b₀ y K / K| ≤
      (1 / (Nat.totient q₀ : ℝ)) * ∑ ψ : DirichletCharacter ℂ q₀,
        ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖ := by
  have e : (((blk9_cls c q₀ b₀ y k / k - blk9_cls c q₀ b₀ y K / K : ℝ)) : ℂ) =
      (1 / (Nat.totient q₀ : ℂ)) * ∑ ψ : DirichletCharacter ℂ q₀,
        ψ ((b₀ : ZMod q₀)⁻¹) * shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K := by
    push_cast
    rw [blk9_char_window c q₀ b₀ hcop hb₀ y k, blk9_char_window c q₀ b₀ hcop hb₀ y K,
      mul_div_assoc, mul_div_assoc, ← mul_sub, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    unfold shortLong
    ring
  have h1 : |blk9_cls c q₀ b₀ y k / k - blk9_cls c q₀ b₀ y K / K| =
      ‖(((blk9_cls c q₀ b₀ y k / k - blk9_cls c q₀ b₀ y K / K : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have htot : (0 : ℝ) < Nat.totient q₀ := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  have hn : ‖(1 / (Nat.totient q₀ : ℂ))‖ = 1 / (Nat.totient q₀ : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1, e, norm_mul, hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ψ _ => ?_)
  rw [norm_mul]
  calc ‖ψ ((b₀ : ZMod q₀)⁻¹)‖ * ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖
      ≤ 1 * ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖ :=
        mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)
    _ = ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖ := one_mul _

private theorem blk9_char_SL_sq (c : ℕ → ℝ) (q₀ b₀ : ℕ) [NeZero q₀]
    (hcop : Nat.Coprime b₀ q₀) (hb₀ : b₀ < q₀) (y k K : ℕ) :
    |blk9_cls c q₀ b₀ y k / k - blk9_cls c q₀ b₀ y K / K| ^ 2 ≤
      (1 / (Nat.totient q₀ : ℝ)) * ∑ ψ : DirichletCharacter ℂ q₀,
        ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖ ^ 2 := by
  have h := blk9_char_SL c q₀ b₀ hcop hb₀ y k K
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q₀)).card = Nat.totient q₀ := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q₀
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (DirichletCharacter ℂ q₀)))
    (f := fun ψ => ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖)
  rw [hcard] at hcs
  have htot : (0 : ℝ) < Nat.totient q₀ := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
  obtain ⟨s1, hs1⟩ : ∃ s : ℝ, s = ∑ ψ : DirichletCharacter ℂ q₀,
      ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖ := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s : ℝ, s = ∑ ψ : DirichletCharacter ℂ q₀,
      ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y k K‖ ^ 2 := ⟨_, rfl⟩
  rw [← hs1] at h hcs
  rw [← hs2] at hcs ⊢
  calc |blk9_cls c q₀ b₀ y k / k - blk9_cls c q₀ b₀ y K / K| ^ 2
      ≤ ((1 / (Nat.totient q₀ : ℝ)) * s1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (1 / (Nat.totient q₀ : ℝ)) ^ 2 * s1 ^ 2 := by ring
    _ ≤ (1 / (Nat.totient q₀ : ℝ)) ^ 2 * ((Nat.totient q₀ : ℝ) * s2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / (Nat.totient q₀ : ℝ)) * s2 := by
        field_simp

/-! ### blk9: one dyadic block -/

private theorem blk9_sum_div (F : ℕ → ℝ) (hF : ∀ y, 0 ≤ F y) (d Z : ℕ) (hd : 0 < d) :
    ∑ u ∈ Finset.Ico (d * Z) (2 * (d * Z)), F (u / d) ≤
      d * ∑ y ∈ Finset.Ico Z (2 * Z), F y := by
  have hmaps : ∀ u ∈ Finset.Ico (d * Z) (2 * (d * Z)), u / d ∈ Finset.Ico Z (2 * Z) := by
    intro u hu
    rw [Finset.mem_Ico] at hu ⊢
    constructor
    · rw [Nat.le_div_iff_mul_le hd]
      calc Z * d = d * Z := Nat.mul_comm Z d
        _ ≤ u := hu.1
    · rw [Nat.div_lt_iff_lt_mul hd]
      calc u < 2 * (d * Z) := hu.2
        _ = 2 * Z * d := by ring
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hfib : ∀ u ∈ (Finset.Ico (d * Z) (2 * (d * Z))).filter (fun u => u / d = y),
      F (u / d) = F y := by
    intro u hu
    rw [(Finset.mem_filter.mp hu).2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF y)
  have hsub : (Finset.Ico (d * Z) (2 * (d * Z))).filter (fun u => u / d = y) ⊆
      Finset.Ico (d * y) (d * y + d) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_Ico]
    obtain ⟨_, hu2⟩ := hu
    rw [← hu2]
    constructor
    · exact Nat.mul_div_le u d
    · have h := Nat.lt_div_mul_add (a := u) hd
      calc u < u / d * d + d := h
        _ = d * (u / d) + d := by ring
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact_mod_cast hc

private theorem blk9_block (c : ℕ → ℝ) (hc1 : ∀ n, |c n| ≤ 1) (q ℓ V H₂ : ℕ) (Ce : ℝ)
    (hq : 1 ≤ q) (hqV : q ∣ V) (hℓH : ℓ ≤ H₂)
    (hscale : ∀ d m : ℕ, 1 ≤ d → d ≤ q → c (d * m) = lamR d * c m)
    (hk : ∀ d : ℕ, 1 ≤ d → d ≤ q → 1 ≤ ℓ / d)
    (hSL : ∀ (d q₀ : ℕ) [NeZero q₀] (χ : DirichletCharacter ℂ q₀), 1 ≤ d → d ∣ q → q₀ ≤ q →
        ∑ y ∈ Finset.Icc (V / d) (2 * (V / d)),
          ‖shortLong (fun n => (c n : ℂ) * χ (n : ZMod q₀)) y (ℓ / d) (H₂ / d)‖ ^ 2 ≤
          ((V / d : ℕ) : ℝ) * Ce) :
    ∑ u ∈ Finset.Ico V (2 * V), blk9_G c q ℓ H₂ u ^ 2 ≤
      2 * (q : ℝ) ^ 2 * V * (Ce + 16 / (ℓ : ℝ) ^ 2) := by
  have hℓ1 : 1 ≤ ℓ := by
    have h := hk 1 le_rfl hq
    rwa [Nat.div_one] at h
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hclass : ∀ b ∈ Finset.range q,
      ∑ u ∈ Finset.Ico V (2 * V), |blk9_SL c q b ℓ H₂ u| ^ 2 ≤
        2 * V * Ce + 32 * V / (ℓ : ℝ) ^ 2 := by
    intro b hb
    rw [Finset.mem_range] at hb
    obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = Nat.gcd b q := ⟨_, rfl⟩
    have hd₀pos : 0 < d₀ := by rw [hd₀]; exact Nat.gcd_pos_of_pos_right b hq
    obtain ⟨q₀, hq₀⟩ : d₀ ∣ q := by rw [hd₀]; exact Nat.gcd_dvd_right b q
    obtain ⟨b₀, hb₀⟩ : d₀ ∣ b := by rw [hd₀]; exact Nat.gcd_dvd_left b q
    have hq₀pos : 0 < q₀ := by
      rcases Nat.eq_zero_or_pos q₀ with h | h
      · rw [h, mul_zero] at hq₀
        omega
      · exact h
    have : NeZero q₀ := ⟨hq₀pos.ne'⟩
    have hcop : Nat.Coprime b₀ q₀ := by
      have h := Nat.coprime_div_gcd_div_gcd (m := b) (n := q) (by rw [← hd₀]; exact hd₀pos)
      rw [← hd₀] at h
      have e1 : b / d₀ = b₀ := by rw [hb₀]; exact Nat.mul_div_cancel_left b₀ hd₀pos
      have e2 : q / d₀ = q₀ := by rw [hq₀]; exact Nat.mul_div_cancel_left q₀ hd₀pos
      rwa [e1, e2] at h
    have hb₀lt : b₀ < q₀ := by
      rw [hq₀, hb₀] at hb
      exact Nat.lt_of_mul_lt_mul_left hb
    have hd₀le : d₀ ≤ q := by
      rw [hq₀]
      exact Nat.le_mul_of_pos_right d₀ hq₀pos
    have hq₀le : q₀ ≤ q := by
      rw [hq₀]
      exact Nat.le_mul_of_pos_left q₀ hd₀pos
    obtain ⟨Z, hZ⟩ : d₀ ∣ V := dvd_trans ⟨q₀, hq₀⟩ hqV
    have hVd : V / d₀ = Z := by rw [hZ]; exact Nat.mul_div_cancel_left Z hd₀pos
    have hk1 : 1 ≤ ℓ / d₀ := hk d₀ hd₀pos hd₀le
    have hK1 : 1 ≤ H₂ / d₀ := le_trans hk1 (Nat.div_le_div_right hℓH)
    have hsc : ∀ m, c (d₀ * m) = lamR d₀ * c m := fun m => hscale d₀ m hd₀pos hd₀le
    obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun y =>
        |blk9_cls c q₀ b₀ y (ℓ / d₀) / ((ℓ / d₀ : ℕ) : ℝ) -
          blk9_cls c q₀ b₀ y (H₂ / d₀) / ((H₂ / d₀ : ℕ) : ℝ)| := ⟨_, rfl⟩
    have hS0 : ∀ y, 0 ≤ S y := fun y => by rw [hS]; exact abs_nonneg _
    -- pointwise comparison with the class `b₀ mod q₀` at scale `u / d₀`
    have hpt : ∀ u : ℕ, |blk9_SL c q b ℓ H₂ u| ≤ (1 / (d₀ : ℝ)) * S (u / d₀) + 4 / (ℓ : ℝ) := by
      intro u
      obtain ⟨e₁, he₁, hE₁⟩ := blk9_cls_boundary c hc1 q₀ b₀ u ℓ d₀ hd₀pos
      obtain ⟨e₂, he₂, hE₂⟩ := blk9_cls_boundary c hc1 q₀ b₀ u H₂ d₀ hd₀pos
      have h1 := blk9_cls_scale c q b d₀ q₀ b₀ u ℓ hd₀pos hq₀ hb₀ hsc
      have h2 := blk9_cls_scale c q b d₀ q₀ b₀ u H₂ hd₀pos hq₀ hb₀ hsc
      rw [hE₁] at h1
      rw [hE₂] at h2
      unfold blk9_SL
      rw [h1, h2, hS]
      have hdR : (1 : ℝ) ≤ d₀ := by exact_mod_cast hd₀pos
      have hkR : (1 : ℝ) ≤ ((ℓ / d₀ : ℕ) : ℝ) := by exact_mod_cast hk1
      have hKR : (1 : ℝ) ≤ ((H₂ / d₀ : ℕ) : ℝ) := by exact_mod_cast hK1
      have hl1 : (d₀ : ℝ) * ((ℓ / d₀ : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.mul_div_le ℓ d₀
      have hl2 : (ℓ : ℝ) ≤ (d₀ : ℝ) * ((ℓ / d₀ : ℕ) : ℝ) + d₀ := by
        have h3 := Nat.lt_div_mul_add (a := ℓ) hd₀pos
        have h4 : ℓ ≤ d₀ * (ℓ / d₀) + d₀ := by
          calc ℓ ≤ ℓ / d₀ * d₀ + d₀ := h3.le
            _ = d₀ * (ℓ / d₀) + d₀ := by ring
        exact_mod_cast h4
      have hH1 : (d₀ : ℝ) * ((H₂ / d₀ : ℕ) : ℝ) ≤ H₂ := by exact_mod_cast Nat.mul_div_le H₂ d₀
      have hH2 : (H₂ : ℝ) ≤ (d₀ : ℝ) * ((H₂ / d₀ : ℕ) : ℝ) + d₀ := by
        have h3 := Nat.lt_div_mul_add (a := H₂) hd₀pos
        have h4 : H₂ ≤ d₀ * (H₂ / d₀) + d₀ := by
          calc H₂ ≤ H₂ / d₀ * d₀ + d₀ := h3.le
            _ = d₀ * (H₂ / d₀) + d₀ := by ring
        exact_mod_cast h4
      exact blk9_SL_real _ _ e₁ e₂ (lamR d₀) (d₀ : ℝ) _ _ (ℓ : ℝ) (H₂ : ℝ)
        (blk9_abs_lamR_le_one d₀) he₁ he₂ (blk9_cls_abs_le c hc1 _ _ _ _)
        (blk9_cls_abs_le c hc1 _ _ _ _) hdR hkR hKR hl1 hl2 hH1 hH2 (by exact_mod_cast hℓH)
    have hsq : ∀ u : ℕ, |blk9_SL c q b ℓ H₂ u| ^ 2 ≤ 2 * S (u / d₀) ^ 2 + 32 / (ℓ : ℝ) ^ 2 := by
      intro u
      have h := hpt u
      have hd1 : (1 / (d₀ : ℝ)) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hd₀pos)]
        exact_mod_cast hd₀pos
      have hd0 : (0 : ℝ) ≤ 1 / (d₀ : ℝ) := by positivity
      have hx : (1 / (d₀ : ℝ)) * S (u / d₀) ≤ S (u / d₀) := by
        calc (1 / (d₀ : ℝ)) * S (u / d₀) ≤ 1 * S (u / d₀) :=
              mul_le_mul_of_nonneg_right hd1 (hS0 _)
          _ = S (u / d₀) := one_mul _
      have hx0 : 0 ≤ (1 / (d₀ : ℝ)) * S (u / d₀) := mul_nonneg hd0 (hS0 _)
      have hy0 : (0 : ℝ) ≤ 4 / (ℓ : ℝ) := by positivity
      have h2 : |blk9_SL c q b ℓ H₂ u| ^ 2 ≤ ((1 / (d₀ : ℝ)) * S (u / d₀) + 4 / (ℓ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      calc |blk9_SL c q b ℓ H₂ u| ^ 2 ≤ ((1 / (d₀ : ℝ)) * S (u / d₀) + 4 / (ℓ : ℝ)) ^ 2 := h2
        _ ≤ 2 * ((1 / (d₀ : ℝ)) * S (u / d₀)) ^ 2 + 2 * (4 / (ℓ : ℝ)) ^ 2 := by
            nlinarith [sq_nonneg ((1 / (d₀ : ℝ)) * S (u / d₀) - 4 / (ℓ : ℝ))]
        _ ≤ 2 * S (u / d₀) ^ 2 + 2 * (4 / (ℓ : ℝ)) ^ 2 := by
            have h4 := pow_le_pow_left₀ hx0 hx 2
            linarith
        _ = 2 * S (u / d₀) ^ 2 + 32 / (ℓ : ℝ) ^ 2 := by ring
    -- the character expansion and `shortLong_grh` on each block of `y`
    have hY : ∑ y ∈ Finset.Icc Z (2 * Z), S y ^ 2 ≤ (Z : ℝ) * Ce := by
      have htot : (0 : ℝ) < Nat.totient q₀ := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₀))
      calc ∑ y ∈ Finset.Icc Z (2 * Z), S y ^ 2
          ≤ ∑ y ∈ Finset.Icc Z (2 * Z), (1 / (Nat.totient q₀ : ℝ)) *
              ∑ ψ : DirichletCharacter ℂ q₀,
                ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y (ℓ / d₀) (H₂ / d₀)‖ ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [hS]
            exact blk9_char_SL_sq c q₀ b₀ hcop hb₀lt y (ℓ / d₀) (H₂ / d₀)
        _ = (1 / (Nat.totient q₀ : ℝ)) * ∑ ψ : DirichletCharacter ℂ q₀,
              ∑ y ∈ Finset.Icc Z (2 * Z),
                ‖shortLong (fun n => (c n : ℂ) * ψ (n : ZMod q₀)) y (ℓ / d₀) (H₂ / d₀)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (1 / (Nat.totient q₀ : ℝ)) * ∑ _ψ : DirichletCharacter ℂ q₀, (Z : ℝ) * Ce := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (by positivity)
            have h := hSL d₀ q₀ ψ hd₀pos ⟨q₀, hq₀⟩ hq₀le
            rw [hVd] at h
            exact h
        _ = (Z : ℝ) * Ce := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q₀, nsmul_eq_mul]
            field_simp
    have hU : ∑ u ∈ Finset.Ico V (2 * V), S (u / d₀) ^ 2 ≤ (V : ℝ) * Ce := by
      have h1 := blk9_sum_div (fun y => S y ^ 2) (fun y => sq_nonneg _) d₀ Z hd₀pos
      rw [← hZ] at h1
      have h2 : ∑ y ∈ Finset.Ico Z (2 * Z), S y ^ 2 ≤ ∑ y ∈ Finset.Icc Z (2 * Z), S y ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hy ⊢
          omega
        · intro y _ _
          exact sq_nonneg _
      have hVR : (V : ℝ) = (d₀ : ℝ) * Z := by rw [hZ]; push_cast; ring
      calc ∑ u ∈ Finset.Ico V (2 * V), S (u / d₀) ^ 2 ≤ (d₀ : ℝ) * ∑ y ∈ Finset.Ico Z (2 * Z),
            S y ^ 2 := h1
        _ ≤ (d₀ : ℝ) * ((Z : ℝ) * Ce) :=
            mul_le_mul_of_nonneg_left (le_trans h2 hY) (Nat.cast_nonneg _)
        _ = (V : ℝ) * Ce := by rw [hVR]; ring
    calc ∑ u ∈ Finset.Ico V (2 * V), |blk9_SL c q b ℓ H₂ u| ^ 2
        ≤ ∑ u ∈ Finset.Ico V (2 * V), (2 * S (u / d₀) ^ 2 + 32 / (ℓ : ℝ) ^ 2) :=
          Finset.sum_le_sum fun u _ => hsq u
      _ = 2 * ∑ u ∈ Finset.Ico V (2 * V), S (u / d₀) ^ 2 + V * (32 / (ℓ : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul]
          congr 2
          have h2V : 2 * V - V = V := by omega
          rw [h2V]
      _ ≤ 2 * ((V : ℝ) * Ce) + V * (32 / (ℓ : ℝ) ^ 2) := by linarith
      _ = 2 * V * Ce + 32 * V / (ℓ : ℝ) ^ 2 := by ring
  calc ∑ u ∈ Finset.Ico V (2 * V), blk9_G c q ℓ H₂ u ^ 2
      ≤ ∑ u ∈ Finset.Ico V (2 * V),
          (q : ℝ) * ∑ b ∈ Finset.range q, |blk9_SL c q b ℓ H₂ u| ^ 2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        unfold blk9_G
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range q)
          (f := fun b => |blk9_SL c q b ℓ H₂ u|)
        simpa [Finset.card_range] using h
    _ = (q : ℝ) * ∑ b ∈ Finset.range q, ∑ u ∈ Finset.Ico V (2 * V),
          |blk9_SL c q b ℓ H₂ u| ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (q : ℝ) * ∑ _b ∈ Finset.range q, (2 * V * Ce + 32 * V / (ℓ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hclass) (Nat.cast_nonneg _)
    _ = 2 * (q : ℝ) ^ 2 * V * (Ce + 16 / (ℓ : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### blk9: assembling the windows -/

private theorem blk9_core (c : ℕ → ℝ) (hc1 : ∀ n, |c n| ≤ 1) (α : ℝ) (a : ℤ)
    (q N M ℓ R x₀ : ℕ) (hq : 1 ≤ q) (hℓ : 1 ≤ ℓ) (hR : R * ℓ ≤ 2 * M)
    (hR2 : 2 * M ≤ R * ℓ + ℓ) (hx₀ : 1 ≤ x₀) (H₂ : ℕ → ℕ) (hH₂ : ∀ u, 1 ≤ H₂ u)
    (Λm K : ℝ) (hK : 0 ≤ K)
    (hLam : ∀ u, x₀ ≤ u → u ≤ N + R * ℓ → blk9_Lam c q (H₂ u) u ≤ Λm)
    (hblock : ∀ i : ℕ, x₀ * 2 ^ i ≤ N + R * ℓ →
      ∑ u ∈ Finset.Ico (x₀ * 2 ^ i) (x₀ * 2 ^ (i + 1)), blk9_G c q ℓ (H₂ u) u ^ 2 ≤
        K * ((x₀ * 2 ^ i : ℕ) : ℝ)) :
    ∑ x ∈ Finset.range (N + 1),
        ‖∑ m ∈ Finset.Ioc x (x + 2 * M), (c m : ℂ) * ee ((m : ℝ) * α)‖ ^ 2 ≤
      (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 +
        2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ)) +
        2 * ((N : ℝ) + 1) * ((R : ℝ) * ℓ * Λm +
          R * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun x =>
      ‖∑ m ∈ Finset.Ioc x (x + 2 * M), (c m : ℂ) * ee ((m : ℝ) * α)‖ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (R : ℝ) * ℓ * Λm +
      R * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun u => blk9_G c q ℓ (H₂ u) u := ⟨_, rfl⟩
  have hG0 : ∀ u, 0 ≤ G u := fun u => by rw [hG]; exact blk9_G_nonneg _ _ _ _ _
  have hS0 : ∀ x, 0 ≤ S x := fun x => by rw [hS]; exact norm_nonneg _
  have hFn : ∀ n, ‖(c n : ℂ) * ee ((n : ℝ) * α)‖ ≤ 1 := by
    intro n
    rw [norm_mul, blk9_norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hc1 n
  have htriv : ∀ x, S x ≤ 2 * M := by
    intro x
    rw [hS]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun n _ => hFn n) (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel_left]
    push_cast
    ring
  have hmain : ∀ x ∈ Finset.Icc x₀ N, S x ≤ ℓ * ∑ r ∈ Finset.range R, G (x + r * ℓ) + E := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have hsplit := blk9_window_split (fun n => (c n : ℂ) * ee ((n : ℝ) * α)) hFn x (2 * M) ℓ R hR
    beta_reduce at hsplit
    have hsub : ∀ r ∈ Finset.range R,
        ‖∑ n ∈ Finset.Ioc (x + r * ℓ) (x + r * ℓ + ℓ), (c n : ℂ) * ee ((n : ℝ) * α)‖ ≤
          ℓ * G (x + r * ℓ) + ℓ * Λm + 2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2 := by
      intro r hr
      rw [Finset.mem_range] at hr
      have h1 := blk9_sub_window c hc1 α a q hq (x + r * ℓ) ℓ
      have h2 := blk9_cls_split c q ℓ (H₂ (x + r * ℓ)) (x + r * ℓ) hℓ (hH₂ _)
      have hu1 : x₀ ≤ x + r * ℓ := le_trans hx.1 (Nat.le_add_right _ _)
      have hu2 : x + r * ℓ ≤ N + R * ℓ := Nat.add_le_add hx.2 (Nat.mul_le_mul_right ℓ hr.le)
      have h3 := hLam (x + r * ℓ) hu1 hu2
      have h4 : (ℓ : ℝ) * blk9_Lam c q (H₂ (x + r * ℓ)) (x + r * ℓ) ≤ ℓ * Λm :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      rw [hG]
      linarith
    have hrem : ((2 * M : ℕ) : ℝ) - (R : ℝ) * ℓ ≤ ℓ := by
      have h1 : ((2 * M : ℕ) : ℝ) ≤ ((R * ℓ + ℓ : ℕ) : ℝ) := by exact_mod_cast hR2
      push_cast at h1 ⊢
      linarith
    have hsum := Finset.sum_le_sum hsub
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    rw [hS, hE]
    linarith
  have hsq : ∀ x ∈ Finset.Icc x₀ N, S x ^ 2 ≤
      2 * (ℓ : ℝ) ^ 2 * (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 + 2 * E ^ 2 := by
    intro x hx
    have h2 : S x ^ 2 ≤ (ℓ * ∑ r ∈ Finset.range R, G (x + r * ℓ) + E) ^ 2 :=
      pow_le_pow_left₀ (hS0 x) (hmain x hx) 2
    nlinarith [sq_nonneg ((ℓ : ℝ) * ∑ r ∈ Finset.range R, G (x + r * ℓ) - E)]
  have hsplitx : ∑ x ∈ Finset.range (N + 1), S x ^ 2 ≤
      ∑ x ∈ Finset.range x₀, S x ^ 2 + ∑ x ∈ Finset.Icc x₀ N, S x ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun x => x < x₀)]
    apply add_le_add
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact hx.2
      · intro x _ _
        exact sq_nonneg _
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, not_lt] at hx ⊢
        omega
      · intro x _ _
        exact sq_nonneg _
  have hT : ∑ x ∈ Finset.range x₀, S x ^ 2 ≤ (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 := by
    calc ∑ x ∈ Finset.range x₀, S x ^ 2 ≤ ∑ _x ∈ Finset.range x₀, (2 * (M : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (hS0 x) (htriv x) 2
      _ = (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdy := blk9_dyadic (fun u => G u ^ 2) (fun u => sq_nonneg _) x₀ (N + R * ℓ) hx₀ K hK
    (fun i hi => by rw [hG]; exact hblock i hi)
  beta_reduce at hdy
  have hcard : (((Finset.Icc x₀ N).card : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    rw [Nat.card_Icc]
    have h1 : N + 1 - x₀ ≤ N + 1 := Nat.sub_le _ _
    exact_mod_cast h1
  have hMain : ∑ x ∈ Finset.Icc x₀ N, S x ^ 2 ≤
      2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ)) +
        2 * ((N : ℝ) + 1) * E ^ 2 := by
    calc ∑ x ∈ Finset.Icc x₀ N, S x ^ 2
        ≤ ∑ x ∈ Finset.Icc x₀ N, (2 * (ℓ : ℝ) ^ 2 *
            (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 + 2 * E ^ 2) :=
          Finset.sum_le_sum hsq
      _ = 2 * (ℓ : ℝ) ^ 2 * ∑ x ∈ Finset.Icc x₀ N, (∑ r ∈ Finset.range R, G (x + r * ℓ)) ^ 2 +
            ((Finset.Icc x₀ N).card : ℝ) * (2 * E ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (ℓ : ℝ) ^ 2 * ((R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ))) +
            ((N : ℝ) + 1) * (2 * E ^ 2) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine le_trans (blk9_shift_sum G x₀ N ℓ R) ?_
            exact mul_le_mul_of_nonneg_left hdy (by positivity)
          · exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ)) +
            2 * ((N : ℝ) + 1) * E ^ 2 := by ring
  have hgoal : ∑ x ∈ Finset.range (N + 1),
      ‖∑ m ∈ Finset.Ioc x (x + 2 * M), (c m : ℂ) * ee ((m : ℝ) * α)‖ ^ 2 =
      ∑ x ∈ Finset.range (N + 1), S x ^ 2 := by
    rw [hS]
  rw [hgoal, ← hE]
  linarith

/-! ### blk9: numerical side conditions -/

private theorem blk9_div_ge (ℓ d : ℕ) (W Q : ℝ) (hd : 1 ≤ d) (hdW : (d : ℝ) ≤ W) (hQ : 0 ≤ Q)
    (hℓ : W * (Q + 1) ≤ ℓ) : Q ≤ ((ℓ / d : ℕ) : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (ℓ : ℝ) < ((ℓ / d : ℕ) : ℝ) * d + d := by
    have h2 := Nat.lt_div_mul_add (a := ℓ) (by omega : 0 < d)
    exact_mod_cast h2
  have h2 : (d : ℝ) * (Q + 1) ≤ ℓ := le_trans (mul_le_mul_of_nonneg_right hdW (by linarith)) hℓ
  nlinarith

private theorem blk9_P_rpow (L : ℝ) (hL : 0 < L) :
    (L ^ 6000) ^ (-(1 / 50 : ℝ)) = 1 / L ^ 120 := by
  rw [← Real.rpow_natCast L 6000, ← Real.rpow_mul hL.le,
    show ((6000 : ℕ) : ℝ) * (-(1 / 50 : ℝ)) = -((120 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hL.le, Real.rpow_natCast, one_div]

private theorem blk9_floor_div (V d : ℕ) (T : ℝ) (hd : 0 < d) (hdV : d ∣ V) :
    ⌊((V / d : ℕ) : ℝ) / T⌋₊ = ⌊(V : ℝ) / T⌋₊ / d := by
  rw [← Nat.floor_div_natCast, Nat.cast_div hdV (by exact_mod_cast hd.ne')]
  congr 1
  ring

/-- The GRH Mertens error in the long class averages is at most `1 / log H`. -/
private theorem blk9_lam_err (CM L v q y h : ℝ) (hCM : 0 < CM) (hL1 : 1 ≤ L) (hv1 : 1 ≤ v)
    (hLv : L ≤ 200 * v) (hq0 : 0 ≤ q) (hqL : q ≤ L ^ 20) (hy0 : 0 ≤ y) (hy : y ≤ 6 * v ^ 101)
    (hh : v ^ 154 / 2 ≤ h) (hv32 : 28 * CM * 200 ^ 81 ≤ v ^ 32) :
    q * (2 * CM * (y + q ^ 3)) / h ≤ 1 / L := by
  have hvpos : 0 < v := by linarith
  have hLpos : 0 < L := by linarith
  have hhpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  rw [div_le_div_iff₀ hhpos hLpos]
  have hq3 : q ^ 3 ≤ L ^ 60 := by
    calc q ^ 3 ≤ (L ^ 20) ^ 3 := pow_le_pow_left₀ hq0 hqL 3
      _ = L ^ 60 := by ring
  have hL21 : L ^ 21 ≤ 200 ^ 21 * v ^ 21 := by
    calc L ^ 21 ≤ (200 * v) ^ 21 := pow_le_pow_left₀ hLpos.le hLv 21
      _ = 200 ^ 21 * v ^ 21 := by ring
  have hL60 : L ^ 60 ≤ 200 ^ 60 * v ^ 101 := by
    calc L ^ 60 ≤ (200 * v) ^ 60 := pow_le_pow_left₀ hLpos.le hLv 60
      _ = 200 ^ 60 * v ^ 60 := by ring
      _ ≤ 200 ^ 60 * v ^ 101 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv1 (by norm_num)) (by positivity)
  have hinner : y + q ^ 3 ≤ 7 * 200 ^ 60 * v ^ 101 := by
    have h1 : (6 : ℝ) * v ^ 101 ≤ 6 * 200 ^ 60 * v ^ 101 := by
      have h2 : (1 : ℝ) ≤ 200 ^ 60 := one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ v ^ 101 := by positivity
      nlinarith
    linarith
  have hqL' : q * L ≤ L ^ 21 := by
    calc q * L ≤ L ^ 20 * L := mul_le_mul_of_nonneg_right hqL hLpos.le
      _ = L ^ 21 := by ring
  calc q * (2 * CM * (y + q ^ 3)) * L = 2 * CM * (q * L) * (y + q ^ 3) := by ring
    _ ≤ 2 * CM * (200 ^ 21 * v ^ 21) * (7 * 200 ^ 60 * v ^ 101) := by
        apply mul_le_mul _ hinner (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (le_trans hqL' hL21) (by positivity)
    _ = 14 * CM * 200 ^ 81 * v ^ 122 := by ring
    _ ≤ (v ^ 32 / 2) * v ^ 122 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = v ^ 154 / 2 := by ring
    _ ≤ 1 * h := by linarith

set_option maxRecDepth 20000 in
/-- MRT Section 4 under GRH: major arcs `q ≤ W` (long averages per residue class, then
characters and `shortLong_grh` for `lambda * conj χ`). -/
theorem major_arcs (hGRH : GRH) :
    ∃ C H₁ : ℝ, 0 < C ∧ 16 ≤ H₁ ∧ ∀ X H : ℝ, H₁ ≤ H → H ≤ X ^ (51 / 100 : ℝ) →
      ∀ (α : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ wPar H → Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ wPar H / ((q : ℝ) * H) →
        expL2 (lamS H X) ⌊X⌋₊ ⌊H⌋₊ α ≤ C * dlt H ^ 2 * H ^ 2 * X := by
  obtain ⟨CM, hCM, -, hM⟩ := grh_mertens hGRH
  obtain ⟨Cs, hCs, hsv⟩ := sieve_mrSet
  obtain ⟨P₀, Y₀, CL, -, hCL, hSLG⟩ := shortLong_grh hGRH
  obtain ⟨Hp, C₂, -, hC₂, hpar⟩ := s2_params P₀
  obtain ⟨Y₁, -, hT0⟩ := mrT0_bounds
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ, v₀ = 40000 + 28 * CM * 200 ^ 81 := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ,
      Cf = 8 + 96 * (2 * CL + 16) + 4 * (2 * Cs * C₂ + 40) ^ 2 := ⟨_, rfl⟩
  have hCf0 : 0 < Cf := by rw [hCf]; positivity
  refine ⟨Cf, max (max 16 Hp) (max (max Y₀ Y₁) (max (Real.exp (Real.exp 1)) (v₀ ^ 200))),
    hCf0, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro X H hH hHX α a q hq hqW _ hα
  /- thresholds -/
  have hHp' : Hp ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hY₀H : Y₀ ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hH
  have hY₁H : Y₁ ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hH
  have hHee : Real.exp (Real.exp 1) ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH
  have hHv₀ : v₀ ^ 200 ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hH
  have hH16 : 16 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  clear hH
  have hHpos : 0 < H := by linarith only [hH16]
  /- `X > 1` and `H ≤ X` -/
  have hXpos : 0 < X := by
    rcases lt_trichotomy X 0 with hXn | hX0 | hXp
    · exfalso
      rw [Real.rpow_def_of_neg hXn] at hHX
      have hcos : Real.cos ((51 / 100 : ℝ) * Real.pi) < 0 := by
        apply Real.cos_neg_of_pi_div_two_lt_of_lt
        · linarith only [Real.pi_pos]
        · linarith only [Real.pi_pos]
      have hneg := mul_neg_of_pos_of_neg (Real.exp_pos (Real.log X * (51 / 100 : ℝ))) hcos
      linarith only [hneg, hHX, hHpos]
    · exfalso
      rw [hX0, Real.zero_rpow (by norm_num)] at hHX
      linarith only [hHX, hHpos]
    · exact hXp
  have hX1 : 1 < X := by
    by_contra hX1
    have h1 : X ^ (51 / 100 : ℝ) ≤ 1 := Real.rpow_le_one hXpos.le (not_lt.mp hX1) (by norm_num)
    linarith only [h1, hHX, hH16]
  have hHX' : H ≤ X := by
    calc H ≤ X ^ (51 / 100 : ℝ) := hHX
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num)
      _ = X := Real.rpow_one X
  /- `L = log H` -/
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log H := ⟨_, rfl⟩
  have hLe : Real.exp 1 ≤ L := by rw [hL, Real.le_log_iff_exp_le hHpos]; exact hHee
  have hL2 : 2 ≤ L := le_trans (by linarith only [Real.exp_one_gt_d9]) hLe
  have hLpos : 0 < L := by linarith only [hL2]
  have hL1 : 1 ≤ L := by linarith only [hL2]
  have hLL : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hLpos]; exact hLe
  have hδ : 1 / L ≤ dlt H := by
    unfold dlt
    rw [← hL]
    exact div_le_div_of_nonneg_right hLL hLpos.le
  have hδ0 : 0 ≤ dlt H := le_trans (by positivity) hδ
  have hδ2 : 1 ≤ dlt H ^ 2 * L ^ 2 := by
    have h1 : 1 ≤ dlt H * L := by
      have h2 := mul_le_mul_of_nonneg_right hδ hLpos.le
      rwa [one_div_mul_cancel hLpos.ne'] at h2
    have h3 := one_le_pow₀ h1 (n := 2)
    rwa [mul_pow] at h3
  /- the parameters of `S2(H, X)`, generalized to plain real variables -/
  obtain ⟨hP₀P, hP10, -, hPQ, hlogQ, h2case, hQW, hW1, -, hδS⟩ := hpar X H hHp' hHX
  have hW : wPar H = L ^ 20 := by unfold wPar; rw [hL]
  have hP : s2P H = L ^ 6000 := by unfold s2P; rw [hL]
  generalize hP₁ : s2P H = P₁ at hP₀P hP10 hPQ hlogQ h2case hδS hP
  generalize hQ₁ : s2Q H X = Q₁ at hPQ hlogQ h2case hQW hδS
  generalize hW₁ : wPar H = W at hQW hW1 hW hqW hα
  have hQ10 : 10 ≤ Q₁ := le_trans hP10 hPQ
  have hQpos : 0 < Q₁ := by linarith only [hQ10]
  have hPnn : 0 ≤ P₁ := by linarith only [hP10]
  have hWpos : 0 < W := by linarith only [hW1]
  have hqL : (q : ℝ) ≤ L ^ 20 := by rw [← hW]; exact hqW
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hLW : L ≤ W := by rw [hW]; exact le_self_pow₀ hL1 (by norm_num)
  /- consequences of `P₁ = L ^ 6000` -/
  have hWP1 : W + 1 ≤ P₁ := by
    have h1 : (2 : ℝ) ≤ L ^ 5980 := le_trans hL2 (le_self_pow₀ hL1 (by norm_num))
    have h2 : 2 * L ^ 20 ≤ L ^ 6000 := by
      calc 2 * L ^ 20 ≤ L ^ 5980 * L ^ 20 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = L ^ 6000 := by ring
    have h3 : (1 : ℝ) ≤ L ^ 20 := one_le_pow₀ hL1
    have h4 : L ^ 20 + 1 ≤ 2 * L ^ 20 := by linarith only [h3]
    rw [hW, hP]
    exact le_trans h4 h2
  have hL60 : L ^ 60 ≤ W * P₁ := by
    rw [hW, hP, ← pow_add]
    exact pow_le_pow_right₀ hL1 (by norm_num)
  have hL120 : L ^ 120 ≤ P₁ := by
    rw [hP]
    exact pow_le_pow_right₀ hL1 (by norm_num)
  have hPrp : P₁ ^ (-(1 / 50 : ℝ)) = 1 / L ^ 120 := by rw [hP]; exact blk9_P_rpow L hLpos
  have hH41 : 2 * L ^ 41 ≤ H := by
    have hW3 : 0 < W ^ 3 := by positivity
    have h1 : Q₁ * W ^ 3 ≤ H := (le_div_iff₀ hW3).mp hQW
    have h2 : P₁ * W ^ 3 ≤ Q₁ * W ^ 3 := mul_le_mul_of_nonneg_right hPQ hW3.le
    have h3 : (2 : ℝ) ≤ L ^ 6019 := le_trans hL2 (le_self_pow₀ hL1 (by norm_num))
    have h4 : 2 * L ^ 41 ≤ P₁ * W ^ 3 := by
      rw [hP, hW]
      calc 2 * L ^ 41 ≤ L ^ 6019 * L ^ 41 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = L ^ 6000 * (L ^ 20) ^ 3 := by ring
    linarith only [h1, h2, h4]
  clear hP
  /- `v = X^(1/200)` -/
  obtain ⟨v, hv⟩ : ∃ v, v = X ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have hvpos : 0 < v := by rw [hv]; exact Real.rpow_pos_of_pos hXpos _
  have hrp : ∀ k : ℕ, X ^ ((k : ℝ) / 200) = v ^ k := by
    intro k
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, one_div_mul_eq_div]
  have hXv : X = v ^ 200 := by rw [← hrp 200]; norm_num
  have hX51 : X ^ (51 / 100 : ℝ) = v ^ 102 := by rw [← hrp 102]; norm_num
  have hX100 : X ^ (1 / 100 : ℝ) = v ^ 2 := by rw [← hrp 2]; norm_num
  have hX2 : X ^ (1 / 2 : ℝ) = v ^ 100 := by rw [← hrp 100]; norm_num
  have hX101 : X ^ (101 / 200 : ℝ) = v ^ 101 := by rw [← hrp 101]; norm_num
  have hlogX : Real.log X = 200 * Real.log v := by
    rw [hXv, Real.log_pow]
    push_cast
    ring
  have hLX : L ≤ Real.log X := by rw [hL]; exact Real.log_le_log hHpos hHX'
  have hlogv : Real.log v ≤ v := by
    have h1 := Real.log_le_sub_one_of_pos hvpos
    linarith only [h1]
  have hL200 : L ≤ 200 * v := by linarith only [hlogX, hLX, hlogv]
  have hvv₀ : v₀ ≤ v := by
    have h1 : v₀ ^ 200 ≤ v ^ 200 := by rw [← hXv]; linarith only [hHv₀, hHX']
    exact le_of_pow_le_pow_left₀ (by norm_num) hvpos.le h1
  have hv40000 : 40000 ≤ v := by
    have h1 : (0 : ℝ) ≤ 28 * CM * 200 ^ 81 := by positivity
    linarith only [h1, hvv₀, hv₀]
  have hv1 : 1 ≤ v := by linarith only [hv40000]
  have hv2 : 2 ≤ v := by linarith only [hv40000]
  have hvCM : 28 * CM * 200 ^ 81 ≤ v ^ 32 := by
    have h1 : v ≤ v ^ 32 := le_self_pow₀ hv1 (by norm_num)
    have h2 : (0 : ℝ) ≤ 40000 := by norm_num
    linarith only [h1, hvv₀, hv₀, h2]
  have hv18 : (200 : ℝ) ^ 22 ≤ v ^ 18 := by
    have h1 : (40000 : ℝ) ^ 18 ≤ v ^ 18 := pow_le_pow_left₀ (by norm_num) hv40000 18
    have h2 : (200 : ℝ) ^ 22 ≤ 40000 ^ 18 := by norm_num
    linarith only [h1, h2]
  /- `T₀ = Q_J` -/
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = mrT0 P₁ Q₁ X := ⟨_, rfl⟩
  have hexpP : Real.exp 1 ≤ P₁ := le_trans (by linarith only [Real.exp_one_lt_d9]) hP10
  have hT0b := hT0 P₁ Q₁ X (by linarith only [hY₁H, hHX']) hexpP hPQ h2case
  have hT0v : T₀ ≤ v ^ 2 := by rw [hT₀, ← hX100]; exact hT0b.2
  have hJ := mrJ_spec (Y := X) hexpP hPQ
  have hsco := mr_scale_order hexpP hPQ (mrJ P₁ Q₁ X) hJ.1
  have hT0P : P₁ ≤ T₀ := by
    rw [hT₀]
    unfold mrT0
    exact le_trans hsco.1 hsco.2.1
  clear hJ hsco hT0b
  have hT0pos : 0 < T₀ := by linarith only [hT0P, hP10]
  have hT03 : T₀ ^ 3 ≤ v ^ 6 := by
    calc T₀ ^ 3 ≤ (v ^ 2) ^ 3 := pow_le_pow_left₀ hT0pos.le hT0v 3
      _ = v ^ 6 := by ring
  have hT31 : 1 ≤ T₀ ^ 3 := one_le_pow₀ (by linarith only [hT0P, hP10])
  /- the coefficient sequence `λ 1_S` -/
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun n => mrInd P₁ Q₁ X n * lamR n := ⟨_, rfl⟩
  have hc1 : ∀ n, |c n| ≤ 1 := by intro n; rw [hc]; exact blk9_coef_le _ _ _ n
  have hscale : ∀ d m : ℕ, 1 ≤ d → d ≤ q → c (d * m) = lamR d * c m := by
    intro d m hd hdq
    have hdP : (d : ℝ) < P₁ := by
      have h1 : (d : ℝ) ≤ q := by exact_mod_cast hdq
      linarith only [h1, hqW, hWP1]
    rw [hc]
    beta_reduce
    rw [blk9_mrInd_scale P₁ Q₁ X hexpP hPQ d m hd hdP, blk9_lamR_mul]
    ring
  /- the short window length `ℓ ≈ W (Q₁ + 1)` -/
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌈W * (Q₁ + 1)⌉₊ := ⟨_, rfl⟩
  have hWQ0 : 0 ≤ W * (Q₁ + 1) := by positivity
  have hℓlo : W * (Q₁ + 1) ≤ ℓ := by rw [hℓ]; exact Nat.le_ceil _
  have hℓhi : (ℓ : ℝ) ≤ W * (Q₁ + 1) + 1 := by
    rw [hℓ]; exact (Nat.ceil_lt_add_one hWQ0).le
  have hℓR1 : (1 : ℝ) ≤ ℓ := by
    have h1 : (1 : ℝ) ≤ W * (Q₁ + 1) :=
      one_le_mul_of_one_le_of_one_le hW1 (by linarith only [hQ10])
    linarith only [h1, hℓlo]
  have hℓ1 : 1 ≤ ℓ := by exact_mod_cast hℓR1
  have hℓL60 : L ^ 60 ≤ (ℓ : ℝ) := by
    have h1 : W * P₁ ≤ W * (Q₁ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hPQ]) hWpos.le
    linarith only [h1, hL60, hℓlo]
  have hWℓ : W * ℓ ≤ 2 * H / L := by
    have h1 : W * ℓ ≤ W * (W * (Q₁ + 1) + 1) := mul_le_mul_of_nonneg_left hℓhi hWpos.le
    have h2 : W ^ 2 * Q₁ ≤ H / W := by
      rw [le_div_iff₀ hWpos]
      have h6 : Q₁ * W ^ 3 ≤ H := (le_div_iff₀ (by positivity)).mp hQW
      have e3 : W ^ 2 * Q₁ * W = Q₁ * W ^ 3 := by ring
      linarith only [h6, e3]
    have h3 : H / W ≤ H / L := div_le_div_of_nonneg_left hHpos.le hLpos hLW
    have h4 : 2 * W ^ 2 ≤ H / L := by
      rw [le_div_iff₀ hLpos, hW]
      have e : 2 * (L ^ 20) ^ 2 * L = 2 * L ^ 41 := by ring
      linarith only [e, hH41]
    have h5 : W ≤ W ^ 2 := le_self_pow₀ hW1 (by norm_num)
    have e : W * (W * (Q₁ + 1) + 1) = W ^ 2 * Q₁ + W ^ 2 + W := by ring
    have e2 : 2 * H / L = H / L + H / L := by ring
    linarith only [h1, h2, h3, h4, h5, e, e2]
  have hℓW : (ℓ : ℝ) ≤ W * ℓ := le_mul_of_one_le_left (Nat.cast_nonneg _) hW1
  have hℓH : (ℓ : ℝ) ≤ H := by
    have h2 : 2 * H / L ≤ H := by
      rw [div_le_iff₀ hLpos]
      have h3 := mul_le_mul_of_nonneg_left hL2 hHpos.le
      linarith only [h3]
    linarith only [hℓW, hWℓ, h2]
  have hℓv : (ℓ : ℝ) ≤ v ^ 102 := by rw [← hX51]; linarith only [hℓH, hHX]
  have hQℓ : ∀ d : ℕ, 1 ≤ d → d ≤ q → Q₁ ≤ ((ℓ / d : ℕ) : ℝ) := by
    intro d hd hdq
    have hdW : (d : ℝ) ≤ W := le_trans (by exact_mod_cast hdq) hqW
    exact blk9_div_ge ℓ d W Q₁ hd hdW hQpos.le hℓlo
  have hk : ∀ d : ℕ, 1 ≤ d → d ≤ q → 1 ≤ ℓ / d := by
    intro d hd hdq
    have h1 := hQℓ d hd hdq
    have h2 : (1 : ℝ) ≤ ((ℓ / d : ℕ) : ℝ) := by linarith only [h1, hQ10]
    exact_mod_cast h2
  /- `N`, `M`, `R` -/
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊X⌋₊ := ⟨_, rfl⟩
  obtain ⟨M, hM'⟩ : ∃ M : ℕ, M = ⌊H⌋₊ := ⟨_, rfl⟩
  have hNX : (N : ℝ) ≤ X := by rw [hN]; exact Nat.floor_le hXpos.le
  have hMH : (M : ℝ) ≤ H := by rw [hM']; exact Nat.floor_le hHpos.le
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = 2 * M / ℓ := ⟨_, rfl⟩
  have hRℓ : R * ℓ ≤ 2 * M := by rw [hR]; exact Nat.div_mul_le_self _ _
  have hRℓ2 : 2 * M ≤ R * ℓ + ℓ := by
    rw [hR]
    exact (Nat.lt_div_mul_add (a := 2 * M) (by omega)).le
  have hRℓR : (R : ℝ) * ℓ ≤ 2 * H := by
    have h1 : ((R * ℓ : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast hRℓ
    push_cast at h1
    linarith only [h1, hMH]
  /- the start `x₀ = q ⌈v^160⌉` of the dyadic blocks -/
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : ℕ, Z₀ = ⌈v ^ 160⌉₊ := ⟨_, rfl⟩
  have hv160 : (0 : ℝ) ≤ v ^ 160 := by positivity
  have hZ₀lo : v ^ 160 ≤ (Z₀ : ℝ) := by rw [hZ₀]; exact Nat.le_ceil _
  have hZ₀hi : (Z₀ : ℝ) ≤ v ^ 160 + 1 := by
    rw [hZ₀]; exact (Nat.ceil_lt_add_one hv160).le
  have hZ₀1 : 1 ≤ Z₀ := by
    have h1 : (1 : ℝ) ≤ Z₀ := le_trans (one_le_pow₀ hv1) hZ₀lo
    exact_mod_cast h1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℕ, x₀ = q * Z₀ := ⟨_, rfl⟩
  have hx₀1 : 1 ≤ x₀ := by
    rw [hx₀]
    calc 1 = 1 * 1 := rfl
      _ ≤ q * Z₀ := Nat.mul_le_mul hq hZ₀1
  have hVT : ∀ V : ℕ, x₀ ≤ V → v ^ 154 ≤ (V : ℝ) / T₀ ^ 3 := by
    intro V hV
    have h1 : v ^ 160 ≤ (V : ℝ) := by
      have h2 : (Z₀ : ℝ) ≤ (x₀ : ℝ) := by
        rw [hx₀]
        push_cast
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) hq1R
      have h3 : (x₀ : ℝ) ≤ V := by exact_mod_cast hV
      linarith only [hZ₀lo, h2, h3]
    rw [le_div_iff₀ (by positivity)]
    calc v ^ 154 * T₀ ^ 3 ≤ v ^ 154 * v ^ 6 := mul_le_mul_of_nonneg_left hT03 (by positivity)
      _ = v ^ 160 := by ring
      _ ≤ V := h1
  have hv154 : 2 ≤ v ^ 154 := le_trans hv2 (le_self_pow₀ hv1 (by norm_num))
  have hH2lo : ∀ V : ℕ, x₀ ≤ V → v ^ 154 - 1 ≤ (⌊(V : ℝ) / T₀ ^ 3⌋₊ : ℝ) := by
    intro V hV
    have h1 := Nat.sub_one_lt_floor ((V : ℝ) / T₀ ^ 3)
    linarith only [hVT V hV, h1]
  have hℓfl : ∀ V : ℕ, x₀ ≤ V → ℓ ≤ ⌊(V : ℝ) / T₀ ^ 3⌋₊ := by
    intro V hV
    apply Nat.le_floor
    have h1 := hVT V hV
    have h2 : v ^ 102 ≤ v ^ 154 := pow_le_pow_right₀ hv1 (by norm_num)
    linarith only [h1, h2, hℓv]
  have hsvc : ∀ V : ℕ, x₀ ≤ V → T₀ ^ 40 ≤ (⌊(V : ℝ) / T₀ ^ 3⌋₊ : ℝ) := by
    intro V hV
    have h1 := hH2lo V hV
    have h3 : 2 ≤ v ^ 74 := le_trans hv2 (le_self_pow₀ hv1 (by norm_num))
    have h4 : (0 : ℝ) ≤ v ^ 80 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have e : v ^ 80 * v ^ 74 = v ^ 154 := by ring
    have h6 : 1 ≤ v ^ 80 := one_le_pow₀ hv1
    have h7 : T₀ ^ 40 ≤ v ^ 80 := by
      calc T₀ ^ 40 ≤ (v ^ 2) ^ 40 := pow_le_pow_left₀ hT0pos.le hT0v 40
        _ = v ^ 80 := by ring
    linarith only [h1, h5, e, h6, h7]
  /- the long window length on the dyadic block of `u` -/
  obtain ⟨H₂f, hH₂f⟩ : ∃ H₂f : ℕ → ℕ, H₂f = fun u =>
      ⌊((x₀ * 2 ^ (Nat.log 2 (u / x₀)) : ℕ) : ℝ) / T₀ ^ 3⌋₊ := ⟨_, rfl⟩
  have hlog : ∀ i u, x₀ * 2 ^ i ≤ u → u < x₀ * 2 ^ (i + 1) → Nat.log 2 (u / x₀) = i := by
    intro i u h1 h2
    have hx₀pos : 0 < x₀ := hx₀1
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [Nat.le_div_iff_mul_le hx₀pos]
      calc 2 ^ i * x₀ = x₀ * 2 ^ i := Nat.mul_comm _ _
        _ ≤ u := h1
    · rw [Nat.div_lt_iff_lt_mul hx₀pos]
      calc u < x₀ * 2 ^ (i + 1) := h2
        _ = 2 ^ (i + 1) * x₀ := Nat.mul_comm _ _
  have hVu : ∀ u, x₀ ≤ u →
      x₀ ≤ x₀ * 2 ^ (Nat.log 2 (u / x₀)) ∧ x₀ * 2 ^ (Nat.log 2 (u / x₀)) ≤ u := by
    intro u hu
    have hx₀pos : 0 < x₀ := hx₀1
    constructor
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    · have hne : u / x₀ ≠ 0 := by
        have h1 : 1 ≤ u / x₀ := (Nat.le_div_iff_mul_le hx₀pos).mpr (by omega)
        omega
      have h1 := Nat.pow_log_le_self 2 hne
      calc x₀ * 2 ^ (Nat.log 2 (u / x₀)) ≤ x₀ * (u / x₀) := Nat.mul_le_mul_left _ h1
        _ ≤ u := Nat.mul_div_le u x₀
  have hH₂f1 : ∀ u, 1 ≤ H₂f u := by
    intro u
    rw [hH₂f]
    beta_reduce
    have hV : x₀ ≤ x₀ * 2 ^ (Nat.log 2 (u / x₀)) := Nat.le_mul_of_pos_right _ (by positivity)
    have h1 := hH2lo _ hV
    have h3 : (1 : ℝ) ≤ (⌊((x₀ * 2 ^ (Nat.log 2 (u / x₀)) : ℕ) : ℝ) / T₀ ^ 3⌋₊ : ℝ) := by
      linarith only [h1, hv154]
    exact_mod_cast h3
  /- the long class averages -/
  have hLam : ∀ u, x₀ ≤ u → u ≤ N + R * ℓ →
      blk9_Lam c q (H₂f u) u ≤ Cs * C₂ * dlt H + 1 / L := by
    intro u hu1 hu2
    obtain ⟨hV1, hV2⟩ := hVu u hu1
    obtain ⟨V, hV⟩ : ∃ V, V = x₀ * 2 ^ (Nat.log 2 (u / x₀)) := ⟨_, rfl⟩
    rw [← hV] at hV1 hV2
    have hH₂u : H₂f u = ⌊(V : ℝ) / T₀ ^ 3⌋₊ := by rw [hH₂f, hV]
    rw [hH₂u]
    obtain ⟨h₂, hh₂⟩ : ∃ h₂ : ℕ, h₂ = ⌊(V : ℝ) / T₀ ^ 3⌋₊ := ⟨_, rfl⟩
    rw [← hh₂]
    have hh₂lo : v ^ 154 - 1 ≤ (h₂ : ℝ) := by rw [hh₂]; exact hH2lo V hV1
    have hh₂pos : (0 : ℝ) < h₂ := by linarith only [hh₂lo, hv154]
    have hh₂half : v ^ 154 / 2 ≤ (h₂ : ℝ) := by linarith only [hh₂lo, hv154]
    have hh₂V : (h₂ : ℝ) ≤ V := by
      rw [hh₂]
      calc (⌊(V : ℝ) / T₀ ^ 3⌋₊ : ℝ) ≤ (V : ℝ) / T₀ ^ 3 := Nat.floor_le (by positivity)
        _ ≤ V := div_le_self (Nat.cast_nonneg _) hT31
    have hsvh : T₀ ^ 40 ≤ (h₂ : ℝ) := by rw [hh₂]; exact hsvc V hV1
    have hsum := blk9_long_sum c (mrInd P₁ Q₁ X) (fun n => by rw [hc])
      (blk9_mrInd_mem _ _ _) q u h₂ (by omega)
      (2 * CM * (((u + h₂ : ℕ) : ℝ) ^ (101 / 200 : ℝ) + (q : ℝ) ^ 3))
      (Cs * h₂ * (Real.log P₁ / Real.log Q₁))
      (fun b hb => blk9_mertens_window CM hCM hM q b u h₂ hq hb)
      (by
        have h1 := hsv P₁ Q₁ X (u : ℝ) (h₂ : ℝ) hP10 hPQ
          (by rw [← hT₀]; exact hsvh) (Nat.cast_nonneg _)
        rw [Nat.floor_natCast, ← Nat.cast_add, Nat.floor_natCast] at h1
        exact h1)
    have hu6 : ((u + h₂ : ℕ) : ℝ) ≤ 6 * X := by
      have h1 : (u : ℝ) ≤ N + R * ℓ := by exact_mod_cast hu2
      have h2 : (h₂ : ℝ) ≤ u := le_trans hh₂V (by exact_mod_cast hV2)
      push_cast
      linarith only [h1, h2, hNX, hRℓR, hHX']
    have hy : ((u + h₂ : ℕ) : ℝ) ^ (101 / 200 : ℝ) ≤ 6 * v ^ 101 := by
      calc ((u + h₂ : ℕ) : ℝ) ^ (101 / 200 : ℝ) ≤ (6 * X) ^ (101 / 200 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hu6 (by norm_num)
        _ = (6 : ℝ) ^ (101 / 200 : ℝ) * X ^ (101 / 200 : ℝ) :=
            Real.mul_rpow (by norm_num) hXpos.le
        _ ≤ 6 * v ^ 101 := by
            rw [hX101]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc (6 : ℝ) ^ (101 / 200 : ℝ) ≤ (6 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 6 := Real.rpow_one 6
    have herr := blk9_lam_err CM L v q (((u + h₂ : ℕ) : ℝ) ^ (101 / 200 : ℝ)) h₂ hCM hL1 hv1
      hL200 (Nat.cast_nonneg _) hqL (by positivity) hy hh₂half hvCM
    rw [div_le_iff₀ hh₂pos] at herr
    have hδS' : Cs * h₂ * (Real.log P₁ / Real.log Q₁) ≤ Cs * C₂ * dlt H * h₂ := by
      have h1 := mul_le_mul_of_nonneg_left hδS (by positivity : (0 : ℝ) ≤ Cs * h₂)
      linarith only [h1]
    unfold blk9_Lam
    rw [div_le_iff₀ hh₂pos]
    linarith only [hsum, herr, hδS']
  /- one dyadic block -/
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = CL * (P₁ ^ (-(1 / 50 : ℝ)) + 1 / T₀) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (q : ℝ) ^ 2 * (Ce + 16 / (ℓ : ℝ) ^ 2) := ⟨_, rfl⟩
  have hCe0 : 0 ≤ Ce := by
    rw [hCe]
    have h1 : 0 ≤ P₁ ^ (-(1 / 50 : ℝ)) := Real.rpow_nonneg hPnn _
    have h2 : 0 ≤ 1 / T₀ := by positivity
    exact mul_nonneg hCL.le (add_nonneg h1 h2)
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hSL1 := hSLG X P₁ Q₁ (by linarith only [hY₀H, hHX']) hP₀P hPQ hlogQ h2case true
  have hblock : ∀ i : ℕ, x₀ * 2 ^ i ≤ N + R * ℓ →
      ∑ u ∈ Finset.Ico (x₀ * 2 ^ i) (x₀ * 2 ^ (i + 1)), blk9_G c q ℓ (H₂f u) u ^ 2 ≤
        K * ((x₀ * 2 ^ i : ℕ) : ℝ) := by
    intro i hi
    obtain ⟨V, hV⟩ : ∃ V, V = x₀ * 2 ^ i := ⟨_, rfl⟩
    rw [← hV] at hi ⊢
    have h2V : x₀ * 2 ^ (i + 1) = 2 * V := by rw [hV, pow_succ]; ring
    rw [h2V]
    have hVx : x₀ ≤ V := by rw [hV]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hcongr : ∀ u ∈ Finset.Ico V (2 * V),
        blk9_G c q ℓ (H₂f u) u ^ 2 = blk9_G c q ℓ ⌊(V : ℝ) / T₀ ^ 3⌋₊ u ^ 2 := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      have hl := hlog i u (by rw [← hV]; exact hu.1) (by rw [h2V]; exact hu.2)
      rw [hH₂f]
      simp only [hl, ← hV]
    rw [Finset.sum_congr rfl hcongr]
    have hqV : q ∣ V := by
      rw [hV, hx₀, Nat.mul_assoc]
      exact Dvd.intro _ rfl
    have hVq : V / q = Z₀ * 2 ^ i := by
      rw [hV, hx₀, Nat.mul_assoc]
      exact Nat.mul_div_cancel_left _ (by omega)
    have hSLV : ∀ (d q₀ : ℕ) [NeZero q₀] (χ : DirichletCharacter ℂ q₀), 1 ≤ d → d ∣ q →
        q₀ ≤ q → ∑ y ∈ Finset.Icc (V / d) (2 * (V / d)),
          ‖shortLong (fun n => (c n : ℂ) * χ (n : ZMod q₀)) y (ℓ / d)
            (⌊(V : ℝ) / T₀ ^ 3⌋₊ / d)‖ ^ 2 ≤ ((V / d : ℕ) : ℝ) * Ce := by
      intro d q₀ _ χ hd hdq hq₀q
      have hdV : d ∣ V := dvd_trans hdq hqV
      have hdle : d ≤ q := Nat.le_of_dvd hq hdq
      have hZd : Z₀ ≤ V / d := by
        calc Z₀ ≤ Z₀ * 2 ^ i := Nat.le_mul_of_pos_right _ (by positivity)
          _ = V / q := hVq.symm
          _ ≤ V / d := Nat.div_le_div_left hdle hd
      have hZR : (0 : ℝ) < ((V / d : ℕ) : ℝ) := by
        have h1 : 0 < V / d := lt_of_lt_of_le hZ₀1 hZd
        exact_mod_cast h1
      have hfl : ⌊((V / d : ℕ) : ℝ) / T₀ ^ 3⌋₊ = ⌊(V : ℝ) / T₀ ^ 3⌋₊ / d :=
        blk9_floor_div V d (T₀ ^ 3) hd hdV
      have hq₀X : (q₀ : ℝ) ≤ Real.log X ^ 20 := by
        have h1 : (q₀ : ℝ) ≤ q := by exact_mod_cast hq₀q
        have h2 : L ^ 20 ≤ Real.log X ^ 20 := pow_le_pow_left₀ hLpos.le hLX 20
        linarith only [h1, h2, hqL]
      have hZlo : X ^ (1 / 2 : ℝ) ≤ ((V / d : ℕ) : ℝ) := by
        rw [hX2]
        have h5 : (Z₀ : ℝ) ≤ ((V / d : ℕ) : ℝ) := by exact_mod_cast hZd
        have h6 : v ^ 100 ≤ v ^ 160 := pow_le_pow_right₀ hv1 (by norm_num)
        linarith only [h5, h6, hZ₀lo]
      have hZhi : ((V / d : ℕ) : ℝ) ≤ 3 * X := by
        have h1 : V / d ≤ N + R * ℓ := le_trans (Nat.div_le_self V d) hi
        have h2 : ((V / d : ℕ) : ℝ) ≤ ((N + R * ℓ : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith only [h2, hNX, hRℓR, hHX']
      have hh₁ : ℓ / d ≤ ⌊((V / d : ℕ) : ℝ) / mrT0 P₁ Q₁ X ^ 3⌋₊ := by
        rw [← hT₀, hfl]
        exact Nat.div_le_div_right (hℓfl V hVx)
      have h := hSL1 q₀ χ hq₀X (V / d) (ℓ / d) hZlo hZhi (hQℓ d hd hdle) hh₁
      have hseq : (fun n => ((mrInd P₁ Q₁ X n * arith true n : ℝ) : ℂ) *
          χ (n : ZMod q₀)) = (fun n => (c n : ℂ) * χ (n : ZMod q₀)) := by
        funext n
        rw [hc]
        rfl
      rw [← hT₀, hfl, hseq, one_div, inv_mul_le_iff₀ hZR] at h
      rw [hCe]
      exact h
    have hb := blk9_block c hc1 q ℓ V ⌊(V : ℝ) / T₀ ^ 3⌋₊ Ce hq hqV (hℓfl V hVx) hscale hk hSLV
    rw [hK]
    calc ∑ u ∈ Finset.Ico V (2 * V), blk9_G c q ℓ ⌊(V : ℝ) / T₀ ^ 3⌋₊ u ^ 2
        ≤ 2 * (q : ℝ) ^ 2 * V * (Ce + 16 / (ℓ : ℝ) ^ 2) := hb
      _ = 2 * (q : ℝ) ^ 2 * (Ce + 16 / (ℓ : ℝ) ^ 2) * V := by ring
  /- assemble -/
  have hcore := blk9_core c hc1 α a q N M ℓ R x₀ hq hℓ1 hRℓ hRℓ2 hx₀1 H₂f hH₂f1
    (Cs * C₂ * dlt H + 1 / L) K hK0 hLam hblock
  have hgoal : expL2 (lamS H X) ⌊X⌋₊ ⌊H⌋₊ α = ∑ x ∈ Finset.range (N + 1),
      ‖∑ m ∈ Finset.Ioc x (x + 2 * M), (c m : ℂ) * ee ((m : ℝ) * α)‖ ^ 2 := by
    rw [← hN, ← hM']
    unfold expL2 lamS
    rw [hP₁, hQ₁, hc]
  rw [hgoal]
  refine le_trans hcore ?_
  /- the three error terms -/
  have hx₀R : (x₀ : ℝ) ≤ 2 * L ^ 20 * v ^ 160 := by
    rw [hx₀]
    push_cast
    have h1 : (Z₀ : ℝ) ≤ 2 * v ^ 160 := by
      have h2 : (1 : ℝ) ≤ v ^ 160 := one_le_pow₀ hv1
      linarith only [h2, hZ₀hi]
    calc (q : ℝ) * Z₀ ≤ L ^ 20 * (2 * v ^ 160) :=
          mul_le_mul hqL h1 (Nat.cast_nonneg _) (by positivity)
      _ = 2 * L ^ 20 * v ^ 160 := by ring
  have hL22 : L ^ 22 ≤ v ^ 40 := by
    calc L ^ 22 ≤ (200 * v) ^ 22 := pow_le_pow_left₀ hLpos.le hL200 22
      _ = 200 ^ 22 * v ^ 22 := by ring
      _ ≤ v ^ 18 * v ^ 22 := mul_le_mul_of_nonneg_right hv18 (by positivity)
      _ = v ^ 40 := by ring
  have hTb : (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 ≤ 8 * dlt H ^ 2 * H ^ 2 * X := by
    have hM2 : (2 * (M : ℝ)) ^ 2 ≤ 4 * H ^ 2 := by
      have h0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have h1 := mul_le_mul hMH hMH h0 hHpos.le
      nlinarith only [h1]
    have hLv : L ^ 20 * v ^ 160 ≤ dlt H ^ 2 * v ^ 200 := by
      have h1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : (0 : ℝ) ≤ L ^ 20 * v ^ 160)
      have h2 : L ^ 20 * v ^ 160 * (dlt H ^ 2 * L ^ 2) = dlt H ^ 2 * (L ^ 22 * v ^ 160) := by
        ring
      have h3 : dlt H ^ 2 * (L ^ 22 * v ^ 160) ≤ dlt H ^ 2 * v ^ 200 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc L ^ 22 * v ^ 160 ≤ v ^ 40 * v ^ 160 :=
              mul_le_mul_of_nonneg_right hL22 (by positivity)
          _ = v ^ 200 := by ring
      linarith only [h1, h2, h3]
    calc (x₀ : ℝ) * (2 * (M : ℝ)) ^ 2 ≤ (2 * L ^ 20 * v ^ 160) * (4 * H ^ 2) :=
          mul_le_mul hx₀R hM2 (by positivity) (by positivity)
      _ = 8 * H ^ 2 * (L ^ 20 * v ^ 160) := by ring
      _ ≤ 8 * H ^ 2 * (dlt H ^ 2 * v ^ 200) := mul_le_mul_of_nonneg_left hLv (by positivity)
      _ = 8 * dlt H ^ 2 * H ^ 2 * X := by rw [hXv]; ring
  have hCeb : Ce ≤ 2 * CL / L ^ 120 := by
    rw [hCe, hPrp]
    have h1 : 1 / T₀ ≤ 1 / L ^ 120 :=
      one_div_le_one_div_of_le (by positivity) (le_trans hL120 hT0P)
    have h2 : CL * (1 / L ^ 120 + 1 / T₀) ≤ CL * (2 / L ^ 120) := by
      apply mul_le_mul_of_nonneg_left _ hCL.le
      have e : 2 / L ^ 120 = 1 / L ^ 120 + 1 / L ^ 120 := by ring
      linarith only [e, h1]
    calc CL * (1 / L ^ 120 + 1 / T₀) ≤ CL * (2 / L ^ 120) := h2
      _ = 2 * CL / L ^ 120 := by ring
  have hℓ2b : 16 / (ℓ : ℝ) ^ 2 ≤ 16 / L ^ 120 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc L ^ 120 = (L ^ 60) ^ 2 := by ring
      _ ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hℓL60 2
  have hL80 : 1 / L ^ 80 ≤ dlt H ^ 2 := by
    have h1 : 1 / L ^ 80 ≤ 1 / L ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
    have h2 : 1 / L ^ 2 ≤ dlt H ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hδ2]
    linarith only [h1, h2]
  have hKb : K ≤ 2 * (2 * CL + 16) * dlt H ^ 2 := by
    rw [hK]
    have hq2 : (q : ℝ) ^ 2 ≤ L ^ 40 := by
      calc (q : ℝ) ^ 2 ≤ (L ^ 20) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqL 2
        _ = L ^ 40 := by ring
    have hsum : Ce + 16 / (ℓ : ℝ) ^ 2 ≤ (2 * CL + 16) * (1 / L ^ 120) := by
      have e1 : (2 * CL + 16) * (1 / L ^ 120) = 2 * CL / L ^ 120 + 16 / L ^ 120 := by ring
      linarith only [e1, hCeb, hℓ2b]
    have hs0 : 0 ≤ Ce + 16 / (ℓ : ℝ) ^ 2 := by positivity
    have e2 : L ^ 40 * (1 / L ^ 120) = 1 / L ^ 80 := by
      field_simp
    calc 2 * (q : ℝ) ^ 2 * (Ce + 16 / (ℓ : ℝ) ^ 2)
        ≤ 2 * L ^ 40 * ((2 * CL + 16) * (1 / L ^ 120)) := by
          apply mul_le_mul _ hsum hs0 (by positivity)
          linarith only [hq2]
      _ = 2 * (2 * CL + 16) * (L ^ 40 * (1 / L ^ 120)) := by ring
      _ = 2 * (2 * CL + 16) * (1 / L ^ 80) := by rw [e2]
      _ ≤ 2 * (2 * CL + 16) * dlt H ^ 2 := mul_le_mul_of_nonneg_left hL80 (by positivity)
  have hFb : 2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ)) ≤
      96 * (2 * CL + 16) * dlt H ^ 2 * H ^ 2 * X := by
    have hRl2 : (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ 4 * H ^ 2 := by
      have h0 : (0 : ℝ) ≤ (R : ℝ) * ℓ := by positivity
      have h1 : ((R : ℝ) * ℓ) ^ 2 ≤ (2 * H) ^ 2 := pow_le_pow_left₀ h0 hRℓR 2
      have e1 : ((R : ℝ) * ℓ) ^ 2 = (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
      have e2 : (2 * H) ^ 2 = 4 * H ^ 2 := by ring
      linarith only [h1, e1, e2]
    have hNR : ((N + R * ℓ : ℕ) : ℝ) ≤ 3 * X := by
      push_cast
      linarith only [hNX, hRℓR, hHX']
    calc 2 * (ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2 * (2 * K * ((N + R * ℓ : ℕ) : ℝ))
        = 4 * ((ℓ : ℝ) ^ 2 * (R : ℝ) ^ 2) * (K * ((N + R * ℓ : ℕ) : ℝ)) := by ring
      _ ≤ 4 * (4 * H ^ 2) * ((2 * (2 * CL + 16) * dlt H ^ 2) * (3 * X)) := by
          apply mul_le_mul _ (mul_le_mul hKb hNR (Nat.cast_nonneg _) (by positivity))
            (by positivity) (by positivity)
          linarith only [hRl2]
      _ = 96 * (2 * CL + 16) * dlt H ^ 2 * H ^ 2 * X := by ring
  have hθb : (R : ℝ) * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) ≤
      8 * Real.pi * (H / L) := by
    have hqH : 0 < (q : ℝ) * H := by positivity
    have h1 : |α - (a : ℝ) / (q : ℝ)| * ((q : ℝ) * H) ≤ W := by
      rwa [le_div_iff₀ hqH] at hα
    have h2 : (R : ℝ) * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) =
        2 * Real.pi * ℓ * (|α - (a : ℝ) / (q : ℝ)| * ((R : ℝ) * ℓ)) := by ring
    have h3 : |α - (a : ℝ) / (q : ℝ)| * ((R : ℝ) * ℓ) ≤ |α - (a : ℝ) / (q : ℝ)| * (2 * H) :=
      mul_le_mul_of_nonneg_left hRℓR (abs_nonneg _)
    have h5 : |α - (a : ℝ) / (q : ℝ)| * H ≤ |α - (a : ℝ) / (q : ℝ)| * ((q : ℝ) * H) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hHpos.le hq1R) (abs_nonneg _)
    have h4 : |α - (a : ℝ) / (q : ℝ)| * (2 * H) ≤ 2 * W := by
      have e : |α - (a : ℝ) / (q : ℝ)| * (2 * H) = 2 * (|α - (a : ℝ) / (q : ℝ)| * H) := by ring
      linarith only [e, h5, h1]
    have h6 : 2 * Real.pi * ℓ * (|α - (a : ℝ) / (q : ℝ)| * ((R : ℝ) * ℓ)) ≤
        2 * Real.pi * ℓ * (2 * W) :=
      mul_le_mul_of_nonneg_left (le_trans h3 h4) (by positivity)
    have h8 : 4 * Real.pi * (W * ℓ) ≤ 4 * Real.pi * (2 * H / L) :=
      mul_le_mul_of_nonneg_left hWℓ (by positivity)
    have e7 : 2 * Real.pi * ℓ * (2 * W) = 4 * Real.pi * (W * ℓ) := by ring
    have e9 : 4 * Real.pi * (2 * H / L) = 8 * Real.pi * (H / L) := by ring
    linarith only [h2, h6, h8, e7, e9]
  have hEb : (R : ℝ) * ℓ * (Cs * C₂ * dlt H + 1 / L) +
      R * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ ≤
      (2 * Cs * C₂ + 40) * dlt H * H := by
    have hΛ0 : 0 ≤ Cs * C₂ * dlt H + 1 / L := by positivity
    have h1 : (R : ℝ) * ℓ * (Cs * C₂ * dlt H + 1 / L) ≤ 2 * H * (Cs * C₂ * dlt H + 1 / L) :=
      mul_le_mul_of_nonneg_right hRℓR hΛ0
    have hℓL : (ℓ : ℝ) ≤ 2 * (H / L) := by
      have e : 2 * H / L = 2 * (H / L) := by ring
      linarith only [e, hℓW, hWℓ]
    have hHL : H / L ≤ dlt H * H := by
      have h2 : H * (1 / L) ≤ H * dlt H := mul_le_mul_of_nonneg_left hδ hHpos.le
      have e : H / L = H * (1 / L) := by ring
      have e' : H * dlt H = dlt H * H := by ring
      linarith only [h2, e, e']
    have hHL0 : 0 ≤ H / L := by positivity
    have hpi : Real.pi * (H / L) ≤ 4 * (H / L) :=
      mul_le_mul_of_nonneg_right Real.pi_le_four hHL0
    have e1 : 2 * H * (Cs * C₂ * dlt H + 1 / L) = 2 * Cs * C₂ * dlt H * H + 2 * (H / L) := by
      ring
    have hδH : 0 ≤ dlt H * H := by positivity
    linarith only [h1, hℓL, hHL, hpi, e1, hδH, hθb]
  have hLb : 2 * ((N : ℝ) + 1) * ((R : ℝ) * ℓ * (Cs * C₂ * dlt H + 1 / L) +
      R * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ) ^ 2 ≤
      4 * (2 * Cs * C₂ + 40) ^ 2 * dlt H ^ 2 * H ^ 2 * X := by
    have hE0 : 0 ≤ (R : ℝ) * ℓ * (Cs * C₂ * dlt H + 1 / L) +
        R * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ := by positivity
    have hE2 := pow_le_pow_left₀ hE0 hEb 2
    have hN1 : (N : ℝ) + 1 ≤ 2 * X := by linarith only [hNX, hX1]
    calc 2 * ((N : ℝ) + 1) * ((R : ℝ) * ℓ * (Cs * C₂ * dlt H + 1 / L) +
          R * (2 * Real.pi * |α - (a : ℝ) / (q : ℝ)| * (ℓ : ℝ) ^ 2) + ℓ) ^ 2
        ≤ 2 * (2 * X) * ((2 * Cs * C₂ + 40) * dlt H * H) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN1 (by norm_num)) hE2 (by positivity)
            (by positivity)
      _ = 4 * (2 * Cs * C₂ + 40) ^ 2 * dlt H ^ 2 * H ^ 2 * X := by ring
  rw [hCf]
  linarith only [hTb, hFb, hLb]

end
end Mr2016
