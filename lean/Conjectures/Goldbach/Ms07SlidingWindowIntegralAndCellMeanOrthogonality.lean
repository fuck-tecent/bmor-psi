import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Finset

/-- Amount of time that the window contains n, allowing for clipping at either end. -/
private noncomputable def windowWeight (H U n : ℕ) : ℝ :=
  volume.real (Set.Ioc 0 ((U - H : ℕ) : ℝ) ∩ Set.Ico ((n : ℝ) - H) n)

private theorem windowWeight_le (H U n : ℕ) : windowWeight H U n ≤ (H : ℝ) := by
  unfold windowWeight
  refine (measureReal_mono Set.inter_subset_right (by simp [Real.volume_Ico])).trans ?_
  rw [Real.volume_real_Ico, sub_sub_cancel, max_eq_left (Nat.cast_nonneg H)]

private theorem integrate_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (H U : ℕ) (a : ℕ → E) :
    (∫ u in (0 : ℝ)..((U - H : ℕ) : ℝ),
      ∑ n ∈ (Icc 1 U).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + H), a n) =
    ∑ n ∈ Icc 1 U, windowWeight H U n • a n := by
  let f (n : ℕ) := (Set.Ico ((n : ℝ) - H) n).indicator (fun _ => a n)
  have heq (u : ℝ) :
      (∑ n ∈ (Icc 1 U).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + H), a n) =
      ∑ n ∈ Icc 1 U, f n u := by
    simp only [Finset.sum_filter, f, Set.indicator, Set.mem_Ico, sub_le_iff_le_add, and_comm]
  have hi (n : ℕ) (_ : n ∈ Icc 1 U) :
      IntegrableOn (f n) (Set.Ioc 0 ((U - H : ℕ) : ℝ)) volume :=
    (integrableOn_const (C := a n) (by simp [Real.volume_Ioc])).indicator measurableSet_Ico
  simp_rw [heq]
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _), integral_finsetSum _ hi]
  exact sum_congr rfl fun n _ => by
    dsimp only [f, windowWeight]
    rw [setIntegral_indicator measurableSet_Ico, setIntegral_const]

/-- Every translate inside the integration interval contains exactly H integers.
Hence the total deficit in the weights is exactly H squared, even for overlapping ends. -/
private theorem weight_deficit (H U : ℕ) (hHU : H ≤ U) :
    (∑ n ∈ Icc 1 U, ((H : ℝ) - windowWeight H U n)) = (H : ℝ) ^ 2 := by
  have hmass : (∑ n ∈ Icc 1 U, windowWeight H U n) = ((U : ℝ) - H) * H := by
    calc
      _ = (∫ u in (0 : ℝ)..((U - H : ℕ) : ℝ),
          ∑ n ∈ (Icc 1 U).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + H), (1 : ℝ)) := by
        simpa only [smul_eq_mul, mul_one] using (integrate_window H U (fun _ => (1 : ℝ))).symm
      _ = ∫ _ in (0 : ℝ)..((U - H : ℕ) : ℝ), (H : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (Nat.cast_nonneg _)] at hu
        have h0 : 0 ≤ u := hu.1
        have htop : ⌊u⌋₊ ≤ U - H := by
          simpa only [Nat.floor_natCast] using Nat.floor_mono hu.2
        have hw : ((Icc 1 U).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + H)) =
            Ioc ⌊u⌋₊ (⌊u⌋₊ + H) := by
          ext n
          rw [mem_filter, mem_Icc, mem_Ioc, ← Nat.floor_lt h0,
            ← Nat.le_floor_iff (add_nonneg h0 (Nat.cast_nonneg H)), Nat.floor_add_natCast h0]
          omega
        dsimp only
        rw [hw, sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Nat.cast_sub hHU]
  rw [sum_sub_distrib, hmass, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  ring

private theorem sliding_estimate (H U X : ℕ) (a : ℕ → ℂ)
    (hH : 1 ≤ H) (hHU : H ≤ U) (hUX : U ≤ X) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖(1 / (X : ℂ)) * ((Icc 1 U).sum a) -
      (1 / ((((H * X : ℕ) : ℝ) : ℂ))) *
        (∫ u in (0 : ℝ)..((U - H : ℕ) : ℝ),
          ∑ n ∈ (Icc 1 U).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + H), a n)‖ ≤
      (H : ℝ) / X := by
  have hX : 0 < X := by omega
  have hH' : 0 < H := hH
  have hnorm :
      ‖∑ n ∈ Icc 1 U, ((H : ℝ) - windowWeight H U n) • a n‖ ≤ (H : ℝ) ^ 2 := by
    rw [← weight_deficit H U hHU]
    refine norm_sum_le_of_le _ fun n _ => ?_
    have h := sub_nonneg.mpr (windowWeight_le H U n)
    rw [norm_smul, Real.norm_of_nonneg h]
    exact mul_le_of_le_one_right h (ha n)
  rw [integrate_window, Complex.ofReal_natCast, Nat.cast_mul]
  calc
    _ = ‖(1 / ((H : ℂ) * X)) *
          ∑ n ∈ Icc 1 U, ((H : ℝ) - windowWeight H U n) • a n‖ := by
      simp only [sub_smul, sum_sub_distrib, ← Finset.smul_sum]
      rw [Complex.real_smul, Complex.ofReal_natCast, mul_sub, ← mul_assoc]
      rw [mul_comm (H : ℂ) (X : ℂ), ← div_div,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hH'.ne' : (H : ℂ) ≠ 0)]
    _ ≤ (1 / ((H : ℝ) * X)) * (H : ℝ) ^ 2 := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by field_simp

/-- Center the phase at one point of the cell before applying the triangle inequality. -/
private theorem cell_sum_le (C : Finset ℕ) (g phi : ℕ → ℂ) (B : ℝ)
    (hne : C.Nonempty) (hg : ∀ n ∈ C, ‖g n‖ ≤ 1) (hz : C.sum g = 0)
    (hosc : ∀ a ∈ C, ∀ b ∈ C, ‖phi a - phi b‖ ≤ B) :
    ‖∑ n ∈ C, g n * phi n‖ ≤ ∑ _n ∈ C, B := by
  obtain ⟨b, hb⟩ := hne
  have hcenter : (∑ n ∈ C, g n * (phi n - phi b)) = ∑ n ∈ C, g n * phi n := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]
  rw [← hcenter]
  refine norm_sum_le_of_le _ fun n hn => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg n hn)).trans (hosc n hn b hb)

theorem Conjectures.Goldbach.Ms07SlidingWindowIntegralAndCellMeanOrthogonality : (letI := Classical.propDecidable;
(∀ (H U X : ℕ) (a : ℕ → ℂ),
  1 ≤ H → H < U → U ≤ X →
  (∀ n : ℕ, ‖a n‖ ≤ 1) →
  ‖(1 / (X : ℂ)) * ((Finset.Icc 1 U).sum a) -
    (1 / ((((H * X : ℕ) : ℝ) : ℂ))) *
      intervalIntegral
        (fun u : ℝ =>
          (((Finset.Icc (1 : ℕ) U).filter
            (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + (H : ℝ))).sum a))
        0 (((U - H : ℕ) : ℝ)) MeasureTheory.volume‖ ≤
    (2 * (H : ℝ)) / (X : ℝ)) ∧
(∀ (U q H : ℕ) (cells : Finset (Finset ℕ)) (v phi : ℕ → ℂ) (L_lip : ℝ),
  1 ≤ U → 1 ≤ q → 0 ≤ L_lip →
  cells.biUnion (fun C => C) = Finset.Icc 1 U →
  (∀ C ∈ cells, C.Nonempty) →
  (∀ C1 ∈ cells, ∀ C2 ∈ cells, C1 ≠ C2 → Disjoint C1 C2) →
  (∀ C ∈ cells, ∀ a ∈ C, ∀ b ∈ C, a % q = b % q ∧ |((a : ℤ) - (b : ℤ))| ≤ (H : ℤ)) →
  (∀ n ∈ Finset.Icc 1 U, ‖v n‖ ≤ 1) →
  (∀ a b : ℕ, a % q = b % q →
    ‖phi a - phi b‖ ≤ L_lip * ((|((a : ℤ) - (b : ℤ))| : ℤ) : ℝ) / (q : ℝ)) →
  let Lv : ℕ → ℂ := fun n =>
    (cells.filter (fun C => n ∈ C)).sum (fun C => (1 / (C.card : ℂ)) * C.sum v)
  let g : ℕ → ℂ := fun n => (v n - Lv n) / 2
  (∀ n ∈ Finset.Icc 1 U, ‖g n‖ ≤ 1) ∧
  (∀ C ∈ cells, C.sum g = 0) ∧
  ‖(Finset.Icc 1 U).sum (fun n => g n * phi n)‖ ≤
    (U : ℝ) * L_lip * ((H : ℝ) / (q : ℝ)))) := by
  constructor
  · intro H U X a hH hHU hUX ha
    have hfilter (u : ℝ) := Finset.filter_congr_decidable (Icc 1 U)
      (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ u + H) (fun _ => Classical.propDecidable _)
    simp_rw [hfilter]
    refine (sliding_estimate H U X a hH hHU.le hUX ha).trans ?_
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) H])
      (Nat.cast_nonneg X)
  · intro U q H cells v phi L _hU _hq hL hcover hne hdisj hdiam hv hlip Lv g
    -- Match the classical decisions used by the filters and the union in the statement.
    let _ := Classical.propDecidable
    let _ : DecidableEq ℕ := fun x y => Classical.propDecidable (x = y)
    have hpair : (↑cells : Set (Finset ℕ)).PairwiseDisjoint (fun C => C) :=
      fun C hC D hD h => hdisj C hC D hD h
    have hmem {C : Finset ℕ} (hC : C ∈ cells) {n : ℕ} (hn : n ∈ C) : n ∈ Icc 1 U := by
      rw [← hcover]
      exact mem_biUnion.mpr ⟨C, hC, hn⟩
    have hmean {C : Finset ℕ} (hC : C ∈ cells) {n : ℕ} (hn : n ∈ C) :
        Lv n = (1 / (C.card : ℂ)) * C.sum v := by
      unfold Lv
      refine sum_eq_single_of_mem C (mem_filter.mpr ⟨hC, hn⟩) ?_
      intro D hD hDC
      obtain ⟨hD', hnD⟩ := mem_filter.mp hD
      exact (Finset.disjoint_left.mp (hdisj D hD' C hC hDC) hnD hn).elim
    have hg (n : ℕ) (hn : n ∈ Icc 1 U) : ‖g n‖ ≤ 1 := by
      have hvn := hv n hn
      rw [← hcover] at hn
      obtain ⟨C, hC, hnC⟩ := mem_biUnion.mp hn
      have hpos : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr (hne C hC)
      have havg : ‖Lv n‖ ≤ 1 := by
        rw [hmean hC hnC, norm_mul, norm_div, norm_one, Complex.norm_natCast,
          one_div, inv_mul_le_iff₀ hpos, mul_one]
        calc
          _ ≤ ∑ _i ∈ C, (1 : ℝ) := norm_sum_le_of_le _ fun i hi => hv i (hmem hC hi)
          _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
      rw [show g n = (v n - Lv n) / 2 from rfl, norm_div, Complex.norm_ofNat]
      linarith [norm_sub_le (v n) (Lv n)]
    have hz (C : Finset ℕ) (hC : C ∈ cells) : C.sum g = 0 := by
      have hcard : (C.card : ℂ) ≠ 0 := by exact_mod_cast (hne C hC).card_ne_zero
      have havg : C.sum Lv = C.sum v := by
        calc
          _ = ∑ _n ∈ C, (1 / (C.card : ℂ)) * C.sum v :=
            sum_congr rfl (fun _ hn => hmean hC hn)
          _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hcard, one_mul]
      unfold g
      rw [← sum_div, sum_sub_distrib, havg, sub_self, zero_div]
    refine ⟨hg, hz, ?_⟩
    let B := L * (H : ℝ) / q
    have hcell (C : Finset ℕ) (hC : C ∈ cells) :
        ‖∑ n ∈ C, g n * phi n‖ ≤ ∑ _n ∈ C, B := by
      refine cell_sum_le C g phi B (hne C hC) (fun n hn => hg n (hmem hC hn)) (hz C hC) ?_
      intro a ha b hb
      obtain ⟨hmod, hd⟩ := hdiam C hC a ha b hb
      refine (hlip a b hmod).trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hL) (Nat.cast_nonneg q)
    rw [← hcover, sum_biUnion hpair]
    refine (norm_sum_le_of_le _ hcell).trans ?_
    rw [← sum_biUnion hpair, hcover, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    unfold B
    exact le_of_eq (by ring)
