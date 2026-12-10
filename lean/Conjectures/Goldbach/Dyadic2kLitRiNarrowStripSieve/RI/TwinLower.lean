import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.TwinFiniteCertificate
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NumericalMargin

open Finset Filter

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinDefect twinFactor twinConstant twinFactor_multipliable)

private theorem finite_tail_branch (s : Finset ℕ) (j : ℕ) (hj : 1 ≤ j)
    (hs : ∀ p ∈ s, 1000 < p ∧ p % 6 = j) :
    ∑ p ∈ s, twinDefect p ≤ (1 / 5940 : ℝ) := by
  let M : ℕ := max 166 (s.sup (fun p => p / 6))
  let splitIndex : ℕ → ℕ := fun p => p / 6
  have hi : s.image splitIndex ⊆ Ioc 165 M := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact mem_Ioc.mpr ⟨by dsimp [splitIndex]; have := (hs p hp).1; omega,
      (le_sup hp : splitIndex p ≤ s.sup (fun p => p / 6)).trans (le_max_right _ _)⟩
  have hinj : ∀ (p : ℕ), p ∈ s → ∀ (q : ℕ), q ∈ s → splitIndex p = splitIndex q → p = q := by
    intro p hp q hq heq
    have hpj := (hs p hp).2
    have hqj := (hs q hq).2
    dsimp [splitIndex] at heq
    omega
  have hsum : (∑ r ∈ Ioc 165 M, ((r : ℝ) ^ 2)⁻¹) ≤ (165 : ℝ)⁻¹ := by
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 165) (n := M) (by decide)
      ((by norm_num : (165 : ℕ) ≤ 166).trans (le_max_left _ _))
    exact h.trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∑ p ∈ s, (1 / 36 : ℝ) * (((splitIndex p : ℕ) : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpN, hpj⟩ := hs p hp
      have h₁ : 6 * splitIndex p + 1 ≤ p := by dsimp [splitIndex]; omega
      have h₂ : (6 : ℝ) * (splitIndex p : ℝ) ≤ (p : ℝ) - 1 := by
        have hr : (6 : ℝ) * (splitIndex p : ℝ) + 1 ≤ p := by exact_mod_cast h₁
        linarith
      have hp0 : (0 : ℝ) < splitIndex p := by
        exact_mod_cast (show 0 < splitIndex p by dsimp [splitIndex]; omega)
      unfold twinDefect
      split
      · calc
          _ ≤ 1 / ((6 : ℝ) * (splitIndex p : ℝ)) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
          _ = _ := by rw [mul_pow]; field_simp; norm_num
      · positivity
    _ = ∑ r ∈ s.image splitIndex, (1 / 36 : ℝ) * ((r : ℝ) ^ 2)⁻¹ :=
      by rw [sum_image hinj]
    _ ≤ ∑ r ∈ Ioc 165 M, (1 / 36 : ℝ) * ((r : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      calc
        _ ≤ (1 / 36 : ℝ) * (165 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = _ := by norm_num

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h : 1000 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hnd : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with hd | hd <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at hnd
  omega

private theorem finite_twin_tail (s : Finset ℕ) (hs : ∀ p ∈ s, 1000 < p) :
    ∑ p ∈ s, twinDefect p ≤ (1 / 2970 : ℝ) := by
  let t := s.filter (fun p => p.Prime ∧ 2 < p)
  have ht : ∑ p ∈ t, twinDefect p = ∑ p ∈ s, twinDefect p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hpn
    have h : ¬ (p.Prime ∧ 2 < p) := fun h => hpn (mem_filter.mpr ⟨hp, h⟩)
    simp [twinDefect, h]
  have h := sum_filter_add_sum_filter_not t (fun p => p % 6 = 1) twinDefect
  rw [← ht, ← h]
  have h₁ := finite_tail_branch (t.filter (fun p => p % 6 = 1)) 1 (by norm_num)
    (fun p hp => ⟨hs p (mem_filter.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
  have h₅ := finite_tail_branch (t.filter (fun p => ¬ p % 6 = 1)) 5 (by norm_num)
    (fun p hp => by
      obtain ⟨hpt, hnot⟩ := mem_filter.mp hp
      obtain ⟨hps, hprime, _⟩ := mem_filter.mp hpt
      exact ⟨hs p hps, (prime_mod_six hprime (hs p hps)).resolve_left hnot⟩)
  linarith

private theorem one_sub_sum_le_prod_sub (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    1 - ∑ n ∈ s, f n ≤ ∏ n ∈ s, (1 - f n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert n s hn ih =>
    rw [sum_insert hn, prod_insert hn]
    have hsum : 0 ≤ ∑ m ∈ s, f m := sum_nonneg (fun m _ => (hf m).1)
    calc
      _ ≤ (1 - f n) * (1 - ∑ m ∈ s, f m) := by
        nlinarith only [mul_nonneg (hf n).1 hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hf n).2)

private theorem lower_of_finite_prefix (small : Finset ℕ)
    (hlarge : ∀ n, n ∉ small → 1000 < n)
    (hprod : (66024 : ℝ) / 100000 < ∏ n ∈ small, twinFactor n) :
    (33 / 50 : ℝ) ≤ twinConstant := by
  have hf : ∀ n, 0 ≤ twinDefect n ∧ twinDefect n ≤ 1 := by
    intro n
    constructor
    · unfold twinDefect
      split <;> positivity
    · have h := (Dyadic2k.P3star.twinFactor_pos n).le
      unfold twinFactor at h
      linarith
  have ht : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, twinFactor n) atTop (nhds twinConstant) :=
    twinFactor_multipliable.hasProd
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop small] with s hs
  let tail := s \ small
  have htailSmall := finite_twin_tail tail
    (fun p hp => hlarge p (mem_sdiff.mp hp).2)
  have htailProd := one_sub_sum_le_prod_sub tail twinDefect hf
  have htail : (1 - 1 / 2970 : ℝ) ≤ ∏ n ∈ tail, twinFactor n := by
    unfold twinFactor
    linarith
  have hsplit := Finset.prod_sdiff hs (f := twinFactor)
  change (∏ n ∈ tail, twinFactor n) * (∏ n ∈ small, twinFactor n) =
    ∏ n ∈ s, twinFactor n at hsplit
  rw [← hsplit]
  calc
    _ ≤ (1 - 1 / 2970 : ℝ) * ((66024 : ℝ) / 100000) := by norm_num
    _ ≤ _ := mul_le_mul htail hprod.le (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 1 - 1 / 2970).trans htail)

set_option maxRecDepth 16384 in
theorem twinConstant_lower : (33 / 50 : ℝ) ≤ twinConstant := by
  have hlarge (n : ℕ) (h : n ∉ twinInitialRange) : 1000 < n := by
    rw [mem_twinInitialRange] at h
    omega
  exact lower_of_finite_prefix twinInitialRange hlarge twinFiniteProduct_lower

set_option maxRecDepth 4096 in
theorem actual_profile_margin :
    (198 / 100 : ℝ) < 2 * twinConstant * normalizedRichertProfile :=
  profile_margin twinConstant twinConstant_lower

end
end Dyadic2k.RI
