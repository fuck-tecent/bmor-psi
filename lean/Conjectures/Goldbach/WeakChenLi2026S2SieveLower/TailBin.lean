import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailBinCore
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMertens

/-!
Transfer both closed interval estimates to dyadic labels by enlarging
the interval before applying the harmonic and first moment estimates.
-/

noncomputable section
namespace Wang2.Tail
open Finset Filter WangSieve

open private Wang2.Tail.first_window Wang2.Tail.log_price from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMertens

private lemma log_enlarge {a b : ℝ} (ha : 0.01 ≤ a) (hab : a ≤ b) :
    Real.log ((b+1/10^13)/(a-1/10^13)) + 1/10^12 ≤ Real.log (b/a) + 1/10^10 := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have h₁ : 0 < a-1/10^13 := by linarith
  have h₂ : 0 < b+1/10^13 := by linarith
  have hu : Real.log (b+1/10^13) - Real.log b ≤ 101/10^13 := by
    rw [← Real.log_div h₂.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h₂ hb0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hb0]
    linarith
  have hl : Real.log a - Real.log (a-1/10^13) ≤ 101/10^13 := by
    rw [← Real.log_div ha0.ne' h₁.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 h₁)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ h₁]
    linarith
  rw [Real.log_div h₂.ne' h₁.ne', Real.log_div hb0.ne' ha0.ne']
  linarith only [hu,hl]

theorem measure_perturbed :
    ∀ᶠ N : ℕ in atTop, ∀ (x : ℕ → ℝ) (P : Finset ℕ) (Z : ℝ),
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, x p ≤ Z) →
      (∀ p ∈ P, |x p - Real.log p / Real.log N| ≤ 1/10^13) →
      Measure P x phiWeight Z := by
  obtain ⟨C,hC⟩ := Wang2.Tail.first_window
  have hlen := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [harmonic (by norm_num : (0 : ℝ) < 1/10^12) (by norm_num : (0:ℝ) < 0.009),
    hlen.eventually_ge_atTop ((C+101)*10^12),eventually_gt_atTop 1]
    with N hw hbig hN x P Z hp hz hx
  have ht : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hedge (a b : ℝ) (p : ℕ) (h : p ∈ P.filter (fun p => a ≤ x p ∧ x p ≤ b)) :
      a - 1/10^13 ≤ Real.log p / Real.log N ∧ Real.log p / Real.log N ≤ b + 1/10^13 := by
    obtain ⟨hp',hl,hu⟩ := mem_filter.mp h
    obtain ⟨hl',hu'⟩ := abs_le.mp (hx p hp')
    constructor <;> linarith only [hl,hu,hl',hu']
  have hwindow (a b : ℝ) (ha : 0.01 ≤ a) (hab : a ≤ b) :
      (∑ p ∈ P with a ≤ x p ∧ x p ≤ b, phiWeight p) ≤ Real.log (b/a) + 1/10^10 :=
    (hw _ (fun p h => hp p (mem_filter.mp h).1) (a-1/10^13) (b+1/10^13)
      (by linarith) (by linarith) (hedge a b)).trans (log_enlarge ha hab)
  refine ⟨fun p h => (phiWeight_bounds (hp p h).2).1, hz, fun a b ha hab _ => hwindow a b ha hab, ?_⟩
  intro a b ha hab hb
  let Q := P.filter fun p : ℕ => a ≤ x p ∧ x p ≤ b
  have hpr : ∀ p ∈ Q, p.Prime ∧ 2 < p := fun p h => hp p (mem_filter.mp h).1
  have h₁ : (∑ p ∈ Q, phiWeight p) ≤ 101 := by
    have ha0 : 0 < a := by linarith
    have hratio : b/a ≤ 100 := (div_le_iff₀ ha0).mpr (by linarith)
    have he : (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + 1/10^10 := hwindow a b ha hab
    linarith only [he,hratio,Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)]
  have h₂ := hC Q hpr ((a-1/10^13)*Real.log N) ((b+1/10^13)*Real.log N)
    (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    (fun p h => ⟨(le_div_iff₀ ht).mp (hedge a b p h).1,
      (div_le_iff₀ ht).mp (hedge a b p h).2⟩)
  have h₃ := sum_le_sum (s := Q) (fun p h => Wang2.Tail.log_price p (hpr p h).2)
  rw [sum_add_distrib] at h₃
  change (C+101)*10^12 ≤ Real.log N at hbig
  have hm : (∑ p ∈ Q, phiWeight p * (Real.log p / Real.log N)) ≤
      b - a + 2/10^13 + 1/10^12 := by
    simp only [← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ ht]
    linarith only [h₁,h₂,h₃,hbig]
  calc
    _ ≤ ∑ p ∈ Q, (phiWeight p * (Real.log p / Real.log N) + phiWeight p * (1/10^13)) := by
      apply sum_le_sum
      intro p h
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [(abs_le.mp (hx p (mem_filter.mp h).1)).2])
        (phiWeight_bounds (hpr p h).2).1
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      linarith only [hm,h₁]

theorem measure_bin :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η z Z : ℝ} {P : Finset ℕ}, z+1/10^6 ≤ Z → z ≤ 0.162 → P ⊆ band η z N →
      Measure P (Wang2.Sort.bin k) phiWeight Z := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 measure_perturbed
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  filter_upwards [hpow.eventually_ge_atTop (2*M), eventually_ge_atTop (10^13)]
    with k hkn hk N hN hl hu η z Z P hZ hz hP
  have hk0 : 0 < k := by omega
  have hclose (p : ℕ) (hp : p ∈ P) :
      |Wang2.Sort.bin k p - Real.log p / Real.log N| ≤ 1/10^13 :=
    (bin_close_band hk0 hN hl hu hz (hP hp)).trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
  refine hM N (by omega) _ P Z (fun _ h => band_gt (hP h)) ?_ hclose
  intro p hp
  have ht : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hx : Real.log p / Real.log N ≤ z := by
    rw [div_le_iff₀ ht, ← Real.log_rpow (by exact_mod_cast (show 0 < N by omega) :
      0 < (N:ℝ))]
    exact Real.log_le_log (by exact_mod_cast (band_gt (hP hp)).1.pos)
      (band_mem.mp (hP hp)).2.2.2.2
  linarith only [hx,hZ,(abs_le.mp (hclose p hp)).2]

end Wang2.Tail
end
