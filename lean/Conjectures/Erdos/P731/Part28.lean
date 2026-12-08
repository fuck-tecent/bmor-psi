import Mathlib
import Conjectures.Erdos.P731.Part00
import Conjectures.Erdos.P731.Part27

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripDataRepair ===
section
/-!
# Repaired strip-variance data interface

The original `StripVarianceData` imposed the normalizations `M ≤ 1` and `1 ≤ M`
and the hard-coded lower constant `1/4`.  The packet and saddle estimates naturally
produce only two-sided comparability with unspecified positive absolute constants.
This file records that faithful interface and reduces it to the mesoscopic tails.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-- Repaired concrete strip input.  The constants in the two saddle-scale
comparisons are existential, and the comparison is required only beyond an
existential absolute shift threshold. -/
def StripVarianceData' : Prop :=
  ∃ c c₀ c₁ z₀ : ℝ, 0 < c ∧ 0 < c₀ ∧ 0 < c₁ ∧ 1 ≤ z₀ ∧
    ∀ z : ℝ, z₀ ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (∃ (eta : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ 1 / 8) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp (-z)) ∧
          c₀ * Real.exp (-2 * z) ≤
            (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤
            c₁ * Real.exp (-2 * z) ∧
          (l2X X (fun n => Sd eta P d n -
            ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2
              ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ∧
      (∃ (eta : ℝ) (P : Finset ℕ) (d : ℕ),
          (∀ p ∈ P, p.Prime) ∧
          (∀ p ∈ P, 4 * X ≤ p ^ (d + 1)) ∧
          (∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp z) ∧
          c₀ * Real.exp (2 * z) ≤
            (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ∧
          (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤
            c₁ * Real.exp (2 * z) ∧
          (l2X X (fun n => Sd eta P d n -
            ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2
              ≤ c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)))

/-
The lower-edge reduction with an arbitrary positive saddle constant.
-/
set_option maxHeartbeats 1200000 in
theorem stripVariance_lower_tail_of_aggregate_data
    (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (hX : 1 ≤ X) (z c c₀ : ℝ)
    (hc₀ : 0 < c₀)
    (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (hqX : ∀ p ∈ P, ((p ^ d : ℕ) : ℝ) / X ≤ 1 / 8)
    (hy : ∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp (-z))
    (hMle1 : (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ≤ 1)
    (hMscale : c₀ * Real.exp (-2 * z) ≤
      ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hL2 : (l2X X (fun n => Sd eta P d n -
      ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2 ≤
      c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) :
    c₀ / (4 * (c + 3)) * Real.exp (-2 * z) ≤
      PP X (eventAle (calF X * Real.exp (-z))) := by
  let M := ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)
  let S := SdBlock eta P d X
  let T := Sd eta P d
  have hM : 0 < M := (mul_pos hc₀ (Real.exp_pos _)).trans_le hMscale
  have hc : 0 ≤ c := by
    by_contra! hn
    exact (not_lt_of_ge ((sq_nonneg _).trans hL2)) (mul_neg_of_neg_of_pos hn hM)
  have hC : 0 < c + 3 := by linarith
  have hpoint : ∀ n ∈ Finset.Ico X (2 * X), S n = T n := by
    intro n hn
    exact if_pos (Finset.mem_Ico.mp hn)
  have hAvg : avg X S = avg X T := by
    unfold avg
    rw [Finset.sum_congr rfl hpoint]
  have hSq : avg X (fun n => (S n) ^ 2) = avg X (fun n => (T n) ^ 2) := by
    unfold avg
    rw [Finset.sum_congr rfl (fun n hn => congrArg (fun u : ℝ => u ^ 2) (hpoint n hn))]
  have hMean := Sd_mean_two_sided eta P d X (by omega) (1 / 8) (by norm_num) hP hqX
  have hA : (1 / 2) * M ≤ avg X S := by
    rw [hAvg]
    exact hMean.1
  have hV : avg X (fun n => (S n) ^ 2) ≤ (c + 3) * M := by
    have hvar : avg X (fun n => (T n - M) ^ 2) ≤ c * M := by
      rw [← l2X_sq]
      exact hL2
    rw [hSq]
    simpa only [show (2 : ℝ) * (3 / 2) = 3 by norm_num] using
      second_moment_bound X (by omega) T M c (3 / 2) hM.le hMle1 (by norm_num) hvar hMean.2
  have hnn : ∀ n, 0 ≤ S n := SdBlock_nonneg eta P d X
  have hhalf : 0 ≤ (1 / 2 : ℝ) * M := mul_nonneg (by norm_num) hM.le
  have hVpos : 0 < avg X (fun n => (S n) ^ 2) :=
    avg_sq_pos_of_avg_pos hX hnn ((mul_pos (by norm_num) hM).trans_le hA)
  have hratio : M / (4 * (c + 3)) ≤ (avg X S) ^ 2 / avg X (fun n => (S n) ^ 2) := by
    apply (le_div_iff₀ hVpos).2
    calc
      M / (4 * (c + 3)) * avg X (fun n => (S n) ^ 2) ≤
          M / (4 * (c + 3)) * ((c + 3) * M) :=
        mul_le_mul_of_nonneg_left hV (div_nonneg hM.le (by positivity))
      _ = ((1 / 2) * M) ^ 2 := by field_simp [hC.ne'] <;> ring
      _ ≤ (avg X S) ^ 2 := pow_le_pow_left₀ hhalf hA 2
  calc
    c₀ / (4 * (c + 3)) * Real.exp (-2 * z) =
        (c₀ * Real.exp (-2 * z)) / (4 * (c + 3)) := by ring
    _ ≤ M / (4 * (c + 3)) := div_le_div_of_nonneg_right hMscale (by positivity)
    _ ≤ (avg X S) ^ 2 / avg X (fun n => (S n) ^ 2) := hratio
    _ ≤ PP X {n | 0 < S n} := paleyZygmund_PP X hX S hnn hVpos
    _ ≤ PP X (eventAle (calF X * Real.exp (-z))) :=
      PP_mono X (SdBlock_support_subset_eventAle eta P d X hP hd _ hy)


/-
The upper-edge reduction with an arbitrary positive saddle constant.
-/
theorem stripVariance_upper_tail_of_aggregate_data
    (eta : ℝ) (P : Finset ℕ) (d X : ℕ) (z c c₀ : ℝ)
    (hc₀ : 0 < c₀)
    (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ p ∈ P, 4 * X ≤ p ^ (d + 1))
    (hy : ∀ p ∈ P, (p : ℝ) ≤ calF X * Real.exp z)
    (hMge1 : 1 ≤ ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hMscale : c₀ * Real.exp (2 * z) ≤
      ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))
    (hL2 : (l2X X (fun n => Sd eta P d n -
      ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2 ≤
      c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) :
    PP X (eventAgt (calF X * Real.exp z)) ≤
      (c / c₀) * Real.exp (-2 * z) := by
  by_cases hc : c ≥ 0 <;> by_cases hX : X = 0 <;> simp_all +decide [div_eq_mul_inv, mul_assoc, mul_comm];
  · unfold PP; norm_num [ calF ] ;
    positivity;
  · have h_upper_edge : PP X (eventAgt (calF X * Real.exp z)) ≤ (c * (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) / (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2 := by
      apply le_trans _ (div_le_div_of_nonneg_right hL2 (sq_nonneg _));
      have h_upper_edge : PP X (eventAgt (calF X * Real.exp z)) ≤ avg X (fun n => (SdBlock eta P d X n - (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m))) ^ 2) / (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2 := by
        have h_upper_edge : ∀ n, n ∈ eventAgt (calF X * Real.exp z) → (SdBlock eta P d X n - ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2 ≥ (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2 := by
          intros n hn
          have h_SdBlock_zero : SdBlock eta P d X n = 0 := by
            apply SdBlock_eventAgt_subset_zero;
            exacts [ hP, fun p hp => by linarith [ hd p hp ], hy, hn ]
          rw [h_SdBlock_zero]
          simp;
        rw [ le_div_iff₀ ( by positivity ) ];
        rw [ PP, avg ];
        rw [ div_mul_eq_mul_div, div_le_div_iff_of_pos_right ];
        · have h_upper_edge : ∑ n ∈ Finset.Ico X (2 * X), (SdBlock eta P d X n - ∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2 ≥ ∑ n ∈ Finset.filter (fun n => n ∈ eventAgt (calF X * Real.exp z)) (Finset.Ico X (2 * X)), (∑ p ∈ P, periodMean (p ^ d) (fun m => wp eta p d m)) ^ 2 := by
            exact le_trans ( Finset.sum_le_sum fun x hx => h_upper_edge x <| Finset.mem_filter.mp hx |>.2 ) ( Finset.sum_le_sum_of_subset_of_nonneg ( Finset.filter_subset _ _ ) fun _ _ _ => sq_nonneg _ );
          simp_all +decide [ Set.ncard_eq_toFinset_card' ];
        · positivity;
      convert h_upper_edge using 2;
      convert l2X_sq X ( fun n => Sd eta P d n - ∑ p ∈ P, periodMean ( p ^ d ) fun m => wp eta p d m ) using 1;
      unfold avg; simp +decide;
      exact congrArg₂ _ ( Finset.sum_congr rfl fun x hx => by unfold SdBlock; aesop ) rfl;
    refine le_trans h_upper_edge ?_;
    rw [ Real.exp_neg ];
    field_simp;
    nlinarith [ mul_le_mul_of_nonneg_left hMscale hc ];
  · exact False.elim <| hc.not_ge <| by nlinarith [ show 0 ≤ ( l2X 0 fun n => Sd eta P d n - ∑ p ∈ P, periodMean ( p ^ d ) fun m => wp eta p d m ) ^ 2 by positivity ] ;
  · nlinarith [ show 0 ≤ ( l2X X fun n => Sd eta P d n - ∑ p ∈ P, periodMean ( p ^ d ) fun m => wp eta p d m ) ^ 2 by positivity ]

/-
The already-proved first-moment conjunct supplies the lower-event upper bound.
-/
theorem lower_event_upper_bound_unconditional :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ,
      ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
        PP X (eventAle (calF X * Real.exp (-z))) ≤ C₂ * Real.exp (-2 * z) := by
  have := firstMoment_conjunct1;
  obtain ⟨ c₂, hc₂, H ⟩ := this;
  refine' ⟨ c₂, hc₂, fun z hz => _ ⟩;
  obtain ⟨ X₀, hX₀ ⟩ := H z hz; use X₀; intros X hX₁ hX₂; obtain ⟨ g, hg₁, hg₂, hg₃ ⟩ := hX₀ X hX₁ hX₂; exact (by
  -- By definition of $PP$, we know that $PP X (eventAle (calF X * Real.exp (-z))) \leq avg X g$.
  have hPP_le_avg : PP X (eventAle (calF X * Real.exp (-z))) ≤ avg X g := by
    have hPP_le_avg : PP X (eventAle (calF X * Real.exp (-z))) ≤ PP X {n | 1 ≤ g n} := by
      apply_rules [ PP_mono ];
    exact hPP_le_avg.trans ( by simpa using markov_PP X g hg₁ zero_lt_one );
  exact hPP_le_avg.trans hg₃);

/-
Lower events are monotone in their real threshold.
-/
lemma eventAle_mono {a b : ℝ} (hab : a ≤ b) : eventAle a ⊆ eventAle b := by
  exact fun x hx => le_trans hx.out hab

/-
A concrete cutoff beyond which the repaired scale comparisons imply the old
unit normalizations.
-/
lemma exists_strip_unit_cutoff {c₀ c₁ z₀ : ℝ}
    (hc₀ : 0 < c₀) :
    ∃ Z : ℝ, z₀ ≤ Z ∧ 1 ≤ Z ∧
      (∀ z, Z ≤ z → c₁ * Real.exp (-2 * z) ≤ 1) ∧
      (∀ z, Z ≤ z → 1 ≤ c₀ * Real.exp (2 * z)) := by
  -- Consider the limit of $c₁ \exp(-2z)$ and $c₀ \exp(2z)$ as $z \to \infty$.
  have h_lim : Filter.Tendsto (fun z : ℝ => c₁ * Real.exp (-2 * z)) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun z : ℝ => c₀ * Real.exp (2 * z)) Filter.atTop Filter.atTop := by
    exact ⟨ by simpa using tendsto_const_nhds.mul ( Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <| Filter.tendsto_id.const_mul_atTop zero_lt_two ), by exact Filter.Tendsto.const_mul_atTop hc₀ <| Real.tendsto_exp_atTop.comp <| Filter.tendsto_id.const_mul_atTop zero_lt_two ⟩;
  rcases Filter.eventually_atTop.mp ( h_lim.1.eventually ( ge_mem_nhds zero_lt_one ) ) with ⟨ Z₁, hZ₁ ⟩ ; rcases Filter.eventually_atTop.mp ( h_lim.2.eventually_ge_atTop 1 ) with ⟨ Z₂, hZ₂ ⟩ ; exact ⟨ Max.max z₀ ( Max.max 1 ( Max.max Z₁ Z₂ ) ), le_max_left _ _, le_max_of_le_right <| le_max_left _ _, fun z hz => hZ₁ _ <| le_trans ( le_max_of_le_right <| le_max_of_le_right <| le_max_left _ _ ) hz, fun z hz => hZ₂ _ <| le_trans ( le_max_of_le_right <| le_max_of_le_right <| le_max_right _ _ ) hz ⟩ ;

/-
Above the cutoff, repaired strip data gives both strip-generated tail bounds.
-/
theorem stripVarianceData'_tails_above_cutoff
    (h : StripVarianceData') :
    ∃ D U Z : ℝ, 0 < D ∧ 0 < U ∧ 1 ≤ Z ∧
      ∀ z : ℝ, Z ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
        D * Real.exp (-2 * z) ≤
            PP X (eventAle (calF X * Real.exp (-z))) ∧
        PP X (eventAgt (calF X * Real.exp z)) ≤
            U * Real.exp (-2 * z) := by
  obtain ⟨ c, c₀, c₁, z₀, hc₀, hc₁, hc₂, hz₀, h ⟩ := h;
  obtain ⟨ Z, hZ₁, hZ₂, hZ₃, hZ₄ ⟩ := exists_strip_unit_cutoff hc₁;
  refine' ⟨ c₀ / ( 4 * ( c + 3 ) ), c / c₀ + 1, Z, _, _, _, _ ⟩ <;> try positivity;
  exact hZ₂;
  intro z hz
  obtain ⟨X₀, hX₀⟩ := h z (by linarith [hZ₁]);
  use X₀ + 1;
  intro X hX₁ hX₂;
  constructor;
  · obtain ⟨ eta, P, d, hP₁, hP₂, hP₃, hP₄, hP₅, hP₆, hP₇ ⟩ := hX₀ X ( by linarith ) hX₂ |>.1;
    convert stripVariance_lower_tail_of_aggregate_data eta P d X hX₂ z c c₀ hc₁ hP₁ hP₂ hP₃ hP₄ _ _ hP₇ using 1;
    · exact le_trans hP₆ ( hZ₃ z hz );
    · exact hP₅;
  · obtain ⟨ eta, P, d, hP₁, hP₂, hP₃, hP₄, hP₅, hP₆ ⟩ := hX₀ X ( by linarith ) hX₂ |>.2;
    refine' le_trans ( stripVariance_upper_tail_of_aggregate_data eta P d X z c c₀ hc₁ hP₁ hP₂ hP₃ _ hP₄ hP₆ ) _;
    · exact le_trans ( hZ₄ z hz ) hP₄;
    · exact mul_le_mul_of_nonneg_right ( le_add_of_nonneg_right zero_le_one ) ( Real.exp_nonneg _ )

/-
Extend tail estimates from a half-line `z ≥ Z` to all `z ≥ 1` by event
monotonicity for the lower tail and `PP ≤ 1` for the upper tail.
-/
theorem extend_strip_tails_below_cutoff
    {D U Z : ℝ} (hD : 0 < D) (hU : 0 < U) (hZ : 1 ≤ Z)
    (h : ∀ z : ℝ, Z ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      D * Real.exp (-2 * z) ≤ PP X (eventAle (calF X * Real.exp (-z))) ∧
      PP X (eventAgt (calF X * Real.exp z)) ≤ U * Real.exp (-2 * z)) :
    ∃ D' U' : ℝ, 0 < D' ∧ 0 < U' ∧
      ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
        D' * Real.exp (-2 * z) ≤
            PP X (eventAle (calF X * Real.exp (-z))) ∧
        PP X (eventAgt (calF X * Real.exp z)) ≤
            U' * Real.exp (-2 * z) := by
  refine' ⟨ D * Real.exp ( -2 * Z ), U + Real.exp ( 2 * Z ), _, _, _ ⟩ <;> try positivity;
  intro z hz
  by_cases hzZ : z ≥ Z;
  · obtain ⟨ X₀, hX₀ ⟩ := h z hzZ;
    refine' ⟨ X₀, fun X hX₁ hX₂ => ⟨ _, _ ⟩ ⟩;
    · refine' le_trans _ ( hX₀ X hX₁ hX₂ |>.1 );
      exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right hD.le ( Real.exp_le_one_iff.mpr ( by linarith ) ) ) ( Real.exp_nonneg _ );
    · exact le_trans ( hX₀ X hX₁ hX₂ |>.2 ) ( mul_le_mul_of_nonneg_right ( le_add_of_nonneg_right ( Real.exp_nonneg _ ) ) ( Real.exp_nonneg _ ) );
  · obtain ⟨ X₀, hX₀ ⟩ := h Z le_rfl;
    refine' ⟨ X₀, fun X hX₁ hX₂ => ⟨ _, _ ⟩ ⟩;
    · refine' le_trans _ ( hX₀ X hX₁ hX₂ |>.1 |> le_trans <| _ );
      · exact mul_le_of_le_one_right ( by positivity ) ( Real.exp_le_one_iff.mpr ( by linarith ) );
      · apply_rules [ PP_mono ];
        exact fun x hx => hx.trans ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr ( by linarith ) ) ( by exact le_of_lt ( show 0 < calF X from by
                                                                                                                              unfold calF; positivity; ) ) );
    · refine' le_trans ( PP_le_one hX₂ _ ) _;
      rw [ add_mul, ← Real.exp_add ] ; ring_nf;
      exact le_add_of_nonneg_of_le ( by positivity ) ( Real.one_le_exp ( by linarith ) )

/-
The repaired strip input suffices for the paper's mesoscopic tail bounds.
The compact interval `1 ≤ z ≤ Z` is absorbed into the absolute constants; the
lower event is compared with its value at `Z`, and the upper tail uses `PP ≤ 1`.
-/
theorem mesoscopicTailBounds_of_stripVarianceData'
    (h : StripVarianceData') : MesoscopicTailBounds := by
  obtain ⟨D, U, Z, hD, hU, hZ, h_tail⟩ := stripVarianceData'_tails_above_cutoff h
  obtain ⟨D', U', hD', hU', h_tail'⟩ := extend_strip_tails_below_cutoff hD hU hZ h_tail
  obtain ⟨C₂, hC₂⟩ := lower_event_upper_bound_unconditional
  use D', C₂, U';
  exact ⟨ hD', hC₂.1, hU', fun z hz => by obtain ⟨ X₀₁, hX₀₁ ⟩ := h_tail' z hz; obtain ⟨ X₀₂, hX₀₂ ⟩ := hC₂.2 z hz; exact ⟨ Max.max X₀₁ X₀₂ + 1, fun X hX => ⟨ hX₀₁ X ( by linarith [ le_max_left X₀₁ X₀₂ ] ) ( by linarith [ le_max_left X₀₁ X₀₂ ] ) |>.1, hX₀₂ X ( by linarith [ le_max_right X₀₁ X₀₂ ] ) ( by linarith [ le_max_right X₀₁ X₀₂ ] ), hX₀₁ X ( by linarith [ le_max_left X₀₁ X₀₂ ] ) ( by linarith [ le_max_left X₀₁ X₀₂ ] ) |>.2 ⟩ ⟩ ⟩

end Erdos731
end

-- === Erdos731.StripBracketBound ===
section
/-!
# The per-coset bracket bound (`eq:strip-mean-explicit`)

Connecting the Riemann-sum estimate `riemann_sum_lipschitz_le` to the concrete
smooth minorant `φ_{ε_j} = phiMin (ε_j)`, this file proves that the per-coset
'bracket' `phiBracket eta p j m` — the discrete average of `φ_{ε_j}` over the
`p`-point coset of spacing `1/p` and offset `m/p^j` — is within `O(1/p)` of the
single-factor mass `a_j = ∫₀¹ φ_{ε_j}`:

  `|phiBracket eta p j m − a_j| ≤ C_j / p`,

with `C_j` the (offset- and `p`-independent) Lipschitz constant of `φ_{ε_j}`.
Fed through `periodMean_wp_le` / `periodMean_wp_ge` this yields the two-sided
per-prime complete-period mean bound of the moving-base strip variance theorem
(arXiv:2606.29062, `sec:strip`).
-/

namespace Erdos731

open scoped BigOperators
open MeasureTheory

/-- `phiMin ε` has compact support (its tsupport lies in a compact interval). -/
lemma phiMin_hasCompactSupport (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) :
    HasCompactSupport (phiMin ε) := by
  exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (phiMin_spec ε h0 h1).2.2.2.1

/-- The uniform Lipschitz bound for `phiMin ε` (`0 < ε ≤ 1/20`). -/
lemma phiMin_lip_quant (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) (x y : ℝ) :
    |phiMin ε x - phiMin ε y| ≤ StripMinorant.bump0Lip / (2 * ε ^ 2) * |x - y| :=
  (phiMin_spec ε h0 h1).2.2.2.2.2.2 x y

/-
`phiMin ε` is Lipschitz with some nonnegative constant (identically `0`, hence
Lipschitz with constant `0`, when `ε` is out of range).
-/
lemma phiMin_lipschitz (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |phiMin ε x - phiMin ε y| ≤ C * |x - y| := by
  by_cases h : 0 < ε ∧ ε ≤ 1 / 20;
  · obtain ⟨C, hC⟩ : ∃ C : NNReal, LipschitzWith C (phiMin ε) := by
      apply Classical.byContradiction
      intro h_no_lip;
      have := @ContDiff.lipschitzWith_of_hasCompactSupport;
      exact h_no_lip <| this ( phiMin_hasCompactSupport ε h.1 h.2 ) ( phiMin_spec ε h.1 h.2 |>.1 ) ( by norm_num );
    exact ⟨ C, NNReal.coe_nonneg _, fun x y => by simpa only [ Real.dist_eq ] using hC.dist_le_mul x y ⟩;
  · unfold phiMin;
    exact ⟨ 0, by norm_num, fun x y => by norm_num [ h ] ⟩

/-
The interval integral of `phiMin ε` over any unit interval `[x₀, x₀+1]`
containing its support equals its total mass `1/2 − 4ε`.
-/
lemma phiMin_intervalIntegral_unit (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20)
    (x0 : ℝ) (hx0 : 0 ≤ x0) (hx0' : x0 < ε) :
    (∫ t in x0..(x0 + 1), phiMin ε t) = 1 / 2 - 4 * ε := by
  have h_support : tsupport (phiMin ε) ⊆ Set.Icc ε (1 / 2 - ε) := by
    exact phiMin_spec ε h0 h1 |>.2.2.2.1;
  rw [ intervalIntegral.integral_of_le ( by linarith ), MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ];
  · exact phiMin_spec ε h0 h1 |>.2.2.2.2.2.1;
  · intro x hx; contrapose! hx; have := h_support ( subset_closure hx ) ; constructor <;> linarith [ this.1, this.2 ] ;

/-
**The per-coset bracket bound** (`eq:strip-mean-explicit`).  The discrete
per-coset average `phiBracket eta p j m` is within `C_j/p` of the single-factor
mass `a_j`, whenever the offset `m/p^j < 1/p` (so all coset points lie in
`[0,1)`) and `1/p ≤ ε_j`.
-/
theorem phiBracket_sub_aj_le (eta : ℝ) (j : ℕ)
    (heps0 : 0 < StripMinorant.epsj eta j) (heps1 : StripMinorant.epsj eta j ≤ 1 / 20) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ), 0 < p → ∀ (m : ℕ),
      (m : ℝ) / (p : ℝ) ^ j < 1 / (p : ℝ) → 1 / (p : ℝ) ≤ StripMinorant.epsj eta j →
      |phiBracket eta p j m - StripMinorant.aj eta j| ≤ C / (p : ℝ) := by
  obtain ⟨ C, hC0, hC ⟩ := phiMin_lipschitz ( StripMinorant.epsj eta j );
  refine' ⟨ C, hC0, fun p hp m hm₁ hm₂ => _ ⟩;
  convert riemann_sum_lipschitz_le ( phiMin ( StripMinorant.epsj eta j ) ) C hC0 hC p hp ( m / p ^ j ) using 1;
  convert rfl using 3;
  · refine' congr_arg _ ( Finset.sum_congr rfl fun k hk => _ );
    rw [ add_comm, phiPer ];
    rw [ Int.fract ];
    rw [ show ⌊ ( k : ℝ ) / p + m / p ^ j⌋ = 0 from Int.floor_eq_zero_iff.mpr ⟨ by positivity, by linarith [ show ( k : ℝ ) / p ≤ 1 - 1 / p by rw [ div_le_iff₀ ( by positivity ) ] ; nlinarith [ show ( k : ℝ ) + 1 ≤ p by norm_cast; linarith [ Finset.mem_range.mp hk ], one_div_mul_cancel ( by positivity : ( p : ℝ ) ≠ 0 ) ] ] ⟩ ] ; norm_num;
  · convert phiMin_intervalIntegral_unit ( StripMinorant.epsj eta j ) heps0 heps1 ( m / p ^ j ) ( by positivity ) ( by linarith ) using 1 <;> rfl

/-- The explicit, uniform Lipschitz constant `bump0Lip / (2 ε²)` for `phiMin ε`
(and `0` when `ε` is out of range, where `phiMin ε ≡ 0`). -/
noncomputable def phiLip (ε : ℝ) : ℝ :=
  if 0 < ε ∧ ε ≤ 1 / 20 then StripMinorant.bump0Lip / (2 * ε ^ 2) else 0

/-- On the valid range, `phiLip ε` is exactly `bump0Lip / (2 ε²)`. -/
lemma phiLip_eq (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) :
    phiLip ε = StripMinorant.bump0Lip / (2 * ε ^ 2) := by
  unfold phiLip; rw [if_pos ⟨h0, h1⟩]

lemma phiLip_nonneg (ε : ℝ) : 0 ≤ phiLip ε := by
  unfold phiLip
  split_ifs with h
  · exact div_nonneg StripMinorant.bump0Lip_nonneg (by positivity)
  · exact le_refl 0

lemma phiLip_bound (ε x y : ℝ) : |phiMin ε x - phiMin ε y| ≤ phiLip ε * |x - y| := by
  by_cases h : 0 < ε ∧ ε ≤ 1 / 20
  · rw [phiLip_eq ε h.1 h.2]; exact phiMin_lip_quant ε h.1 h.2 x y
  · have hz : phiMin ε = fun _ => 0 := by unfold phiMin; rw [dif_neg h]
    have hL : phiLip ε = 0 := by unfold phiLip; rw [if_neg h]
    rw [hz, hL]; simp

/-
`epsj` is nonincreasing in `j`.
-/
lemma epsj_le_of_le (eta : ℝ) (h : 0 ≤ eta) {j d : ℕ} (hjd : j ≤ d) :
    StripMinorant.epsj eta d ≤ StripMinorant.epsj eta j := by
  unfold StripMinorant.epsj; gcongr ;

/-
**Per-coset bracket bound with the canonical constant.**
-/
theorem phiBracket_sub_aj_le' (eta : ℝ) (j : ℕ)
    (heps0 : 0 < StripMinorant.epsj eta j) (heps1 : StripMinorant.epsj eta j ≤ 1 / 20)
    (p : ℕ) (hp : 0 < p) (m : ℕ)
    (hoff : (m : ℝ) / (p : ℝ) ^ j < 1 / (p : ℝ)) (hps : 1 / (p : ℝ) ≤ StripMinorant.epsj eta j) :
    |phiBracket eta p j m - StripMinorant.aj eta j| ≤ phiLip (StripMinorant.epsj eta j) / (p : ℝ) := by
  have h_phiBracket : phiBracket eta p j m = (1 / (p : ℝ)) * ∑ k ∈ Finset.range p, phiMin (StripMinorant.epsj eta j) ((k : ℝ) / (p : ℝ) + (m : ℝ) / (p : ℝ) ^ j) := by
    refine' congr_arg _ ( Finset.sum_congr rfl fun k hk => _ );
    unfold phiPer;
    rw [ Int.fract_eq_self.mpr ];
    exact ⟨ by positivity, by linarith [ show ( k : ℝ ) / p ≤ 1 - 1 / p by rw [ div_le_iff₀ ( by positivity ) ] ; nlinarith [ show ( k : ℝ ) + 1 ≤ p by norm_cast; linarith [ Finset.mem_range.mp hk ], one_div_mul_cancel ( by positivity : ( p : ℝ ) ≠ 0 ) ] ] ⟩;
  have h_integral : ∫ t in (m : ℝ) / (p : ℝ) ^ j..((m : ℝ) / (p : ℝ) ^ j + 1), phiMin (StripMinorant.epsj eta j) t = StripMinorant.aj eta j := by
    convert phiMin_intervalIntegral_unit ( StripMinorant.epsj eta j ) heps0 heps1 ( ( m : ℝ ) / p ^ j ) ( by positivity ) ( by linarith ) using 1 <;> rfl;
  rw [ ← h_integral, h_phiBracket ];
  convert riemann_sum_lipschitz_le ( phiMin ( StripMinorant.epsj eta j ) ) ( phiLip ( StripMinorant.epsj eta j ) ) ( phiLip_nonneg ( StripMinorant.epsj eta j ) ) ( phiLip_bound ( StripMinorant.epsj eta j ) ) p hp ( ( m : ℝ ) / p ^ j ) using 1;
  ac_rfl

/-
**Per-prime complete-period mean: upper bound by a product** (`eq:strip-mean-explicit`).
For `0 < eta ≤ 1/100` and `p` large enough that `1/p ≤ ε_d`, the complete-period
mean of the strip minorant is at most `∏_{j=1}^d (a_j + C_j/p)`, with
`C_j = phiLip ε_j` the Lipschitz constant of the `j`-th smooth factor.
-/
theorem periodMean_wp_upper (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p : ℕ) (hp : 0 < p) (d : ℕ) (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d) :
    periodMean (p ^ d) (wp eta p d)
      ≤ ∏ j ∈ Finset.Icc 1 d,
          (StripMinorant.aj eta j + phiLip (StripMinorant.epsj eta j) / (p : ℝ)) := by
  convert periodMean_wp_le eta p hp d _ _ _ using 2;
  · exact fun j => add_nonneg ( StripMinorant.aj_nonneg heta0.le heta1 j ) ( div_nonneg ( phiLip_nonneg _ ) ( Nat.cast_nonneg _ ) );
  · intro j hj m hm;
    -- Apply the bound from `phiBracket_sub_aj_le'`.
    have h_bound : |phiBracket eta p j m - StripMinorant.aj eta j| ≤ phiLip (StripMinorant.epsj eta j) / p := by
      apply phiBracket_sub_aj_le';
      · exact div_pos heta0 ( by positivity );
      · exact le_trans ( div_le_div_of_nonneg_left ( by positivity ) ( by positivity ) ( show ( 100 * ( ( j : ℝ ) + 1 ) ^ 2 ) ≥ 100 by nlinarith only [ show ( j : ℝ ) ≥ 1 by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ] ) ) ( by linarith );
      · positivity;
      · rcases j <;> simp_all +decide [ pow_succ' ];
        rw [ inv_eq_one_div, div_lt_div_iff₀ ] <;> norm_cast <;> nlinarith [ pow_pos hp ‹_› ];
      · exact le_trans hpd ( epsj_le_of_le eta heta0.le ( Finset.mem_Icc.mp hj |>.2 ) );
    linarith [ abs_le.mp h_bound ]

/-
**Per-prime complete-period mean: lower bound by a product** (`eq:strip-mean-explicit`).
For `0 < eta ≤ 1/100` and `p` large enough that `1/p ≤ ε_d`, the complete-period
mean of the strip minorant is at least `∏_{j=1}^d max 0 (a_j − C_j/p)`.
-/
theorem periodMean_wp_lower (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1 / 100)
    (p : ℕ) (hp : 0 < p) (d : ℕ) (hpd : 1 / (p : ℝ) ≤ StripMinorant.epsj eta d) :
    (∏ j ∈ Finset.Icc 1 d,
        max 0 (StripMinorant.aj eta j - phiLip (StripMinorant.epsj eta j) / (p : ℝ)))
      ≤ periodMean (p ^ d) (wp eta p d) := by
  apply periodMean_wp_ge;
  · exact hp;
  · exact fun j => le_max_left _ _;
  · intros j hj m hm
    have h_off : (m : ℝ) / (p : ℝ) ^ j < 1 / (p : ℝ) := by
      rw [ div_lt_div_iff₀ ] <;> norm_cast <;> cases j <;> simp_all +decide [ pow_succ' ] ; nlinarith [ pow_pos hp ‹_› ] ;
    have h_ps : 1 / (p : ℝ) ≤ StripMinorant.epsj eta j := by
      exact le_trans hpd ( epsj_le_of_le _ heta0.le ( Finset.mem_Icc.mp hj |>.2 ) );
    have := phiBracket_sub_aj_le' eta j ?_ ?_ p hp m h_off h_ps;
    · exact max_le ( phiBracket_nonneg _ _ _ _ ) ( by linarith [ abs_le.mp this ] );
    · exact lt_of_lt_of_le ( by positivity ) h_ps;
    · exact le_trans ( div_le_div_of_nonneg_left ( by positivity ) ( by positivity ) ( show ( 100 : ℝ ) * ( j + 1 ) ^ 2 ≥ 100 by nlinarith only [ show ( j : ℝ ) ≥ 1 by norm_cast; linarith [ Finset.mem_Icc.mp hj ] ] ) ) ( by linarith )

end Erdos731
end

-- === Erdos731.StripConcretePacketPartition ===
section
/-!
# Finite terminal/nonterminal partition of concrete Fourier modes

This is the first finite partition used in the packet argument.  Nonzero modes
are split according to whether their coordinate support has one element
(terminal) or at least two elements (nonterminal).  The decomposition is
proved disjoint and exhaustive, and the centered Fourier sum is split along it.
-/

namespace Erdos731

open Classical

/-- All nonzero modes in the concrete Fourier box. -/
def nonzeroModes (d K : ℕ) : Finset (FourierIndex d K) :=
  Finset.univ.erase (zeroFourierIndex d K)

/-- Terminal modes have exactly one nonzero Fourier digit. -/
def terminalModes (d K : ℕ) : Finset (FourierIndex d K) :=
  (nonzeroModes d K).filter fun m => (nonzeroCoords m).card = 1

/-- Nonterminal modes have at least two nonzero Fourier digits. -/
def nonterminalModes (d K : ℕ) : Finset (FourierIndex d K) :=
  (nonzeroModes d K).filter fun m => 2 ≤ (nonzeroCoords m).card

/-
Membership in the set of nonzero modes.
-/
theorem mem_nonzeroModes {d K : ℕ} {m : FourierIndex d K} :
    m ∈ nonzeroModes d K ↔ m ≠ zeroFourierIndex d K := by
  unfold nonzeroModes; aesop;

/-
The terminal and nonterminal mode sets are disjoint.
-/
theorem disjoint_terminal_nonterminal (d K : ℕ) :
    Disjoint (terminalModes d K) (nonterminalModes d K) := by
  exact Finset.disjoint_filter.mpr fun _ _ _ _ => by linarith;

/-
Every nonzero Fourier mode is terminal or nonterminal.
-/
theorem terminal_union_nonterminal (d K : ℕ) :
    terminalModes d K ∪ nonterminalModes d K = nonzeroModes d K := by
  ext m; by_cases h : m ∈ terminalModes d K <;> simp_all +decide ;
  · exact Finset.mem_filter.mp h |>.1;
  · simp_all +decide [ Finset.mem_filter, terminalModes, nonterminalModes ];
    exact fun hm => Nat.lt_of_le_of_ne ( Finset.card_pos.mpr ( nonzeroCoords_nonempty ( by simpa [ mem_nonzeroModes ] using hm ) ) ) ( Ne.symm ( h hm ) )

/-
Cardinality characterization agrees with the dependent terminal predicate.
-/
theorem mem_terminalModes_iff {d K : ℕ} {m : FourierIndex d K}
    (hm : m ≠ zeroFourierIndex d K) :
    m ∈ terminalModes d K ↔ IsTerminalMode m hm := by
  constructor <;> intro h <;> simp_all +decide [ terminalModes, IsTerminalMode];
  · rw [ Finset.card_eq_one ] at h;
    obtain ⟨ a, ha ⟩ := h.2; simp_all +decide [ Finset.ext_iff, laterNonzeroCoords ] ;
    exact Finset.le_min' _ _ _ fun i hi => by have := ha i; have := ha a; simp_all +decide [ Finset.mem_filter, nonzeroCoords ] ;
  · exact ⟨ Finset.mem_erase_of_ne_of_mem hm ( Finset.mem_univ m ), by rw [ show nonzeroCoords m = { firstNonzero m hm } from terminal_support_singleton m hm h ] ; simp +decide ⟩

/-
Cardinality characterization of a nonterminal mode.
-/
theorem mem_nonterminalModes_iff {d K : ℕ} {m : FourierIndex d K}
    (hm : m ≠ zeroFourierIndex d K) :
    m ∈ nonterminalModes d K ↔ ¬ IsTerminalMode m hm := by
  simp +decide [ nonterminalModes];
  constructor <;> intro h <;> simp_all +decide [ IsTerminalMode ];
  · simp_all +decide [ Finset.ext_iff, laterNonzeroCoords ];
    exact Exists.elim ( Finset.exists_mem_ne ( by linarith ) ( firstNonzero m hm ) ) fun x hx => ⟨ x, hx.1, lt_of_le_of_ne ( Finset.min'_le _ _ hx.1 ) hx.2.symm ⟩;
  · exact ⟨ Finset.mem_erase_of_ne_of_mem hm ( Finset.mem_univ m ), Finset.one_lt_card.2 <| by obtain ⟨ i, hi ⟩ := Finset.nonempty_iff_ne_empty.2 h; exact ⟨ firstNonzero m hm, by
      exact Finset.min'_mem _ _, i, by
      exact Finset.mem_filter.mp hi |>.1, by
      exact ne_of_lt ( Finset.mem_filter.mp hi |>.2 ) ⟩ ⟩

/-
Any finite sum over nonzero modes splits into terminal and nonterminal
parts without overlap.
-/
theorem sum_nonzeroModes_eq_terminal_add_nonterminal
    {d K : ℕ} {R : Type*} [AddCommMonoid R]
    (f : FourierIndex d K → R) :
    ∑ m ∈ nonzeroModes d K, f m =
      (∑ m ∈ terminalModes d K, f m) +
      ∑ m ∈ nonterminalModes d K, f m := by
  rw [ ← Finset.sum_union ( disjoint_terminal_nonterminal d K ), terminal_union_nonterminal ]

/-
The concrete centered Fourier polynomial splits into its terminal and
nonterminal packet families.
-/
theorem WpProduct_sub_Ad_packet_split (eta : ℝ) (heta0 : 0 < eta)
    (heta1 : eta ≤ 1 / 100) (p d K n : ℕ) :
    WpProduct eta p d K n - (StripMinorant.Ad eta d : ℂ) =
      (∑ m ∈ terminalModes d K,
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m)) +
      ∑ m ∈ nonterminalModes d K,
        boxCoeff eta d K m * expChar ((n : ℝ) * boxFreq p d K m) := by
  convert WpProduct_sub_Ad eta heta0 heta1 p d K n using 1;
  rw [ ← sum_nonzeroModes_eq_terminal_add_nonterminal ];
  rfl

end Erdos731
end
