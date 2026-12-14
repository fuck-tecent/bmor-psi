import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPsiMod
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModel
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralAux
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralTiling
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralL2

/-!
# Helper Lemmas for the Pointwise and Norm-Fiber Approximation of `dispModelE`

Provides:
1. `sum_divisors_div_sq_tail_le`: `∑_{k ∈ Icc (G₀ + 1) (G₀²)} τ(k) / k² ≤ 8 / √G₀`.
2. `sum_moebius_divisors_eq`, `abs_moebius_le_one`, `psiMod_scaled_avg_eq_moebius`, `mod8_g_fiber_avg`.
3. `fiberScaledRegion`, `measurableSet_fiberScaledRegion`, `card_tiles_cross_fiberScaledRegion_le`,
   `sum_volume_fiberScaledRegion_eq`.
4. `dispFiber_per_kgj_bound`: per-triple `(k, g, j)` 2D block-tiling bound for `dispModelE`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section DispFiberHelpers

/-- Elementary divisor-tail bound `∑_{k ∈ Icc (G₀ + 1) (G₀^2)} τ(k) / k^2 ≤ 8 / √G₀` for `1 ≤ G₀`. -/
lemma sum_divisors_div_sq_tail_le {G₀ : ℕ} (hG₀ : 1 ≤ G₀) :
    (∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2), ((k.divisors.card : ℝ) / (k : ℝ) ^ 2)) ≤ 8 / Real.sqrt (G₀ : ℝ) := by
  set s := Nat.sqrt G₀
  have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by simpa using hG₀)
  have hs_ge : Real.sqrt (G₀ : ℝ) / 2 ≤ (s : ℝ) := by
    have hlt : Real.sqrt (G₀ : ℝ) < (s : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have h1 : G₀ < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt G₀
      exact_mod_cast h1
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  have hrew : (∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2), ((k.divisors.card : ℝ) / (k : ℝ) ^ 2)) ≤
      ∑ ab ∈ (Finset.Icc 1 (G₀ ^ 2) ×ˢ Finset.Icc 1 (G₀ ^ 2)).filter (fun ab => s + 1 ≤ ab.1 ∨ s + 1 ≤ ab.2),
        (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := by
    have h1 : (∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2), ((k.divisors.card : ℝ) / (k : ℝ) ^ 2)) =
        ∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2), ∑ a ∈ k.divisors, (1 : ℝ) / ((a : ℝ) ^ 2 * ((k / a : ℕ) : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcongr : ∀ a ∈ k.divisors, (1 : ℝ) / ((a : ℝ) ^ 2 * ((k / a : ℕ) : ℝ) ^ 2) = 1 / (k : ℝ) ^ 2 := fun a ha => by
        have hmul : a * (k / a) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
        have : (a : ℝ) * ((k / a : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hmul
        rw [← mul_pow, this]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    set Sig := (Finset.Icc (G₀ + 1) (G₀ ^ 2)).sigma (fun k => k.divisors)
    set T := (Finset.Icc 1 (G₀ ^ 2) ×ˢ Finset.Icc 1 (G₀ ^ 2)).filter (fun ab => s + 1 ≤ ab.1 ∨ s + 1 ≤ ab.2)
    have hsig : (∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2), ∑ a ∈ k.divisors, (1 : ℝ) / ((a : ℝ) ^ 2 * ((k / a : ℕ) : ℝ) ^ 2)) =
        ∑ p ∈ Sig, (1 : ℝ) / ((p.2 : ℝ) ^ 2 * ((p.1 / p.2 : ℕ) : ℝ) ^ 2) := by
      rw [Finset.sum_sigma]
    let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
    have hinj : ∀ p₁ ∈ Sig, ∀ p₂ ∈ Sig, φ p₁ = φ p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hd₁⟩; rcases Finset.mem_sigma.mp hp₂ with ⟨_, hd₂⟩
      have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
      have h1' : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁), ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂), hq, h2]
      exact Sigma.ext h1' (heq_of_eq h2)
    have hsub : Sig.image φ ⊆ T := by
      intro ab hab; rcases Finset.mem_image.mp hab with ⟨⟨k, a⟩, hp, rfl⟩
      rcases Finset.mem_sigma.mp hp with ⟨hk, ha⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
      dsimp only at hk_lo hk_hi ha
      have hdvd : a ∣ k := Nat.dvd_of_mem_divisors ha
      have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have ha_le : a ≤ k := Nat.le_of_dvd (by omega) hdvd
      have hq_pos : 1 ≤ k / a := Nat.div_pos ha_le (by omega)
      have hq_le : k / a ≤ k := Nat.div_le_self k a
      have hor : s + 1 ≤ a ∨ s + 1 ≤ k / a := by
        by_contra hnot; push Not at hnot
        have hmul : a * (k / a) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hdvd] at hmul
        have hss : s * s ≤ G₀ := Nat.sqrt_le G₀
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le.trans hk_hi⟩,
        Finset.mem_Icc.mpr ⟨hq_pos, hq_le.trans hk_hi⟩⟩, hor⟩
    rw [h1, hsig]
    calc ∑ p ∈ Sig, (1 : ℝ) / ((p.2 : ℝ) ^ 2 * ((p.1 / p.2 : ℕ) : ℝ) ^ 2)
        = ∑ ab ∈ Sig.image φ, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) :=
            (Finset.sum_image (f := fun ab : ℕ × ℕ => (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑ ab ∈ T, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  set A1 := Finset.Icc (s + 1) (G₀ ^ 2) ×ˢ Finset.Icc 1 (G₀ ^ 2)
  set A2 := Finset.Icc 1 (G₀ ^ 2) ×ˢ Finset.Icc (s + 1) (G₀ ^ 2)
  have hT_sub : (Finset.Icc 1 (G₀ ^ 2) ×ˢ Finset.Icc 1 (G₀ ^ 2)).filter (fun ab => s + 1 ≤ ab.1 ∨ s + 1 ≤ ab.2) ⊆ A1 ∪ A2 := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hprod, h1 | h2⟩
    · rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, (Finset.mem_Icc.mp ha).2⟩, hb⟩)
    · rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨ha, Finset.mem_Icc.mpr ⟨h2, (Finset.mem_Icc.mp hb).2⟩⟩)
  have htail_s : (∑ a ∈ Finset.Icc (s + 1) (G₀ ^ 2), (1 : ℝ) / (a : ℝ) ^ 2) ≤ 1 / (s : ℝ) := by
    by_cases hle : s + 1 ≤ G₀ ^ 2
    · have hle_k : ∀ k ∈ Finset.Icc (s + 1) (G₀ ^ 2), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
        intro k hk; have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have hsub1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hkm_pos.ne', hk_pos.ne']; ring
        rw [hcast, hsub1]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hkm_pos hk_pos)
          (by linarith [show (k : ℝ) ^ 2 - ((k : ℝ) - 1) * (k : ℝ) = (k : ℝ) by ring])
      have htele : ∀ n : ℕ, (∑ k ∈ Finset.Icc (s + 1) (s + n), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
          1 / (s : ℝ) - 1 / ((s + n : ℕ) : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          have hIcc : Finset.Icc (s + 1) (s + (n + 1)) = insert (s + (n + 1)) (Finset.Icc (s + 1) (s + n)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : s + (n + 1) ∉ Finset.Icc (s + 1) (s + n) := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, ih, show s + (n + 1) - 1 = s + n by omega]; ring
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show s ≤ G₀ ^ 2 by omega)
      calc _ ≤ ∑ k ∈ Finset.Icc (s + 1) (G₀ ^ 2), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum hle_k
        _ = 1 / (s : ℝ) - 1 / ((G₀ ^ 2 : ℕ) : ℝ) := by rw [hn, htele n]
        _ ≤ 1 / (s : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((G₀ ^ 2 : ℕ) : ℝ) by positivity]
    · have hemp : Finset.Icc (s + 1) (G₀ ^ 2) = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]; positivity
  have hsum_two : (∑ b ∈ Finset.Icc 1 (G₀ ^ 2), (1 : ℝ) / (b : ℝ) ^ 2) ≤ 2 := by
    have hIcc : Finset.Icc 1 (G₀ ^ 2) = insert 1 (Finset.Icc 2 (G₀ ^ 2)) := by
      have : 1 ≤ G₀ ^ 2 := by nlinarith
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : 1 ∉ Finset.Icc 2 (G₀ ^ 2) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have h2 : (∑ k ∈ Finset.Icc 2 (G₀ ^ 2), (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 := by
      by_cases hle : 2 ≤ G₀ ^ 2
      · have hle_k : ∀ k ∈ Finset.Icc 2 (G₀ ^ 2), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
          intro k hk; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          have hsub1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
            field_simp [hkm_pos.ne', hk_pos.ne']; ring
          rw [hcast, hsub1]
          exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hkm_pos hk_pos)
            (by linarith [show (k : ℝ) ^ 2 - ((k : ℝ) - 1) * (k : ℝ) = (k : ℝ) by ring])
        have htele : ∀ n : ℕ, (∑ k ∈ Finset.Icc 2 (1 + n), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
            1 - 1 / ((1 + n : ℕ) : ℝ) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            have hIcc' : Finset.Icc 2 (1 + (n + 1)) = insert (1 + (n + 1)) (Finset.Icc 2 (1 + n)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot' : 1 + (n + 1) ∉ Finset.Icc 2 (1 + n) := by simp only [Finset.mem_Icc]; omega
            rw [hIcc', Finset.sum_insert hnot', ih, show 1 + (n + 1) - 1 = 1 + n by omega]; ring
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 1 ≤ G₀ ^ 2 by omega)
        calc _ ≤ ∑ k ∈ Finset.Icc 2 (G₀ ^ 2), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum hle_k
          _ = 1 - 1 / ((G₀ ^ 2 : ℕ) : ℝ) := by rw [hn, htele n]
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / ((G₀ ^ 2 : ℕ) : ℝ) by positivity]
      · have hemp : Finset.Icc 2 (G₀ ^ 2) = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty]; norm_num
    have h1eq : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [h1eq]; linarith
  have hsum_A1 : (∑ ab ∈ A1, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) ≤ 2 / (s : ℝ) := by
    dsimp only [A1]; rw [Finset.sum_product]
    have hfac : (∑ a ∈ Finset.Icc (s + 1) (G₀ ^ 2), ∑ b ∈ Finset.Icc 1 (G₀ ^ 2), (1 : ℝ) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
        (∑ a ∈ Finset.Icc (s + 1) (G₀ ^ 2), (1 : ℝ) / (a : ℝ) ^ 2) * (∑ b ∈ Finset.Icc 1 (G₀ ^ 2), (1 : ℝ) / (b : ℝ) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfac]
    calc _ ≤ (1 / (s : ℝ)) * 2 :=
          mul_le_mul htail_s hsum_two (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 / (s : ℝ) := by ring
  have hsum_A2 : (∑ ab ∈ A2, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) ≤ 2 / (s : ℝ) := by
    dsimp only [A2]; rw [Finset.sum_product]
    have hfac : (∑ a ∈ Finset.Icc 1 (G₀ ^ 2), ∑ b ∈ Finset.Icc (s + 1) (G₀ ^ 2), (1 : ℝ) / ((a : ℝ) ^ 2 * (b : ℝ) ^ 2)) =
        (∑ a ∈ Finset.Icc 1 (G₀ ^ 2), (1 : ℝ) / (a : ℝ) ^ 2) * (∑ b ∈ Finset.Icc (s + 1) (G₀ ^ 2), (1 : ℝ) / (b : ℝ) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfac]
    calc _ ≤ 2 * (1 / (s : ℝ)) :=
          mul_le_mul hsum_two htail_s (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 / (s : ℝ) := by ring
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsq_pos : (0 : ℝ) < Real.sqrt (G₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < G₀))
  calc (∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2), ((k.divisors.card : ℝ) / (k : ℝ) ^ 2))
      ≤ ∑ ab ∈ A1 ∪ A2, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) :=
        hrew.trans (Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun _ _ _ => by positivity)
    _ ≤ (∑ ab ∈ A1, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) +
        (∑ ab ∈ A2, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2)) := by
        have hiu := Finset.sum_union_inter (s₁ := A1) (s₂ := A2) (f := fun ab : ℕ × ℕ => (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2))
        have hnn : 0 ≤ ∑ ab ∈ A1 ∩ A2, (1 : ℝ) / ((ab.1 : ℝ) ^ 2 * (ab.2 : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
    _ ≤ 4 / (s : ℝ) := by
        have h4 : 2 / (s : ℝ) + 2 / (s : ℝ) = 4 / (s : ℝ) := by ring
        linarith
    _ ≤ 8 / Real.sqrt (G₀ : ℝ) := by
        rw [div_le_div_iff₀ hs_pos hsq_pos]; linarith

/-- Möbius inversion over divisors in `ℝ`: `∑ d ∣ n, μ(d) = 1_{n = 1}`. -/
lemma sum_moebius_divisors_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  have hsum : (∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    rw [Nat.sum_divisorsAntidiagonal (fun d q =>
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) q)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hq_ne : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)))
    simp [ArithmeticFunction.zeta_apply, hq_ne]
  rw [hsum] at h
  have hR := congrArg (Int.cast (R := ℝ)) h
  simpa [Int.cast_sum] using hR

lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hs : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp

/-- Exact average of `psiMod g (k * w') z / φ(g)` over `w' ∈ [0, g)²`: equals `μ(g)` if `g ∣ k`, else `0`. -/
lemma psiMod_scaled_avg_eq_moebius {g k : ℕ} (hg : 1 ≤ g) (hsqf : Squarefree g)
    {z : GaussianInt} (hprim : IsPrimitive z) :
    (1 / (g : ℝ) ^ 2) *
      (∑ x ∈ Finset.range g, ∑ y ∈ Finset.range g,
        psiMod g ⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ z / (Nat.totient g : ℝ)) =
    if g ∣ k then (ArithmeticFunction.moebius g : ℝ) else 0 := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hsym : ∀ (m : ℕ) (w : GaussianInt), psiMod m w z = psiMod m z w := fun m w => by
    unfold psiMod; refine Finset.prod_congr rfl fun p _ => ?_; rw [mul_comm w z]
  by_cases hgk : g ∣ k
  · rw [ite_eq_left hgk]
    have hconst : ∀ x y : ℕ, psiMod g ⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ z / (Nat.totient g : ℝ) =
        (ArithmeticFunction.moebius g : ℝ) := by
      intro x y
      have hpsi : psiMod g ⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ z = ∏ p ∈ g.primeFactors, (1 - (p : ℝ)) := by
        unfold psiMod; refine Finset.prod_congr rfl fun p hp => ?_
        have hpk : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hgk)
        have hdvd : (p : ℤ) ∣ ((⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ : GaussianInt) * z).im := by
          rw [gmul_im]; dsimp only
          have : (k : ℤ) * (x : ℤ) * z.im + (k : ℤ) * (y : ℤ) * z.re = (k : ℤ) * ((x : ℤ) * z.im + (y : ℤ) * z.re) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hpk _
        exact ite_eq_left hdvd
      have htot_moeb : ∀ n : ℕ, 1 ≤ n → Squarefree n →
          (Nat.totient n : ℝ) = (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) ∧
          (ArithmeticFunction.moebius n : ℝ) = (-1 : ℝ) ^ n.primeFactors.card := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn1 hnsq
          by_cases h1 : n = 1
          · subst h1; simp
          · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
            set n' := n / p; have hnn' : n = p * n' := (Nat.mul_div_cancel' hpn).symm
            have hn'_pos : 1 ≤ n' := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
            have hn'_lt : n' < n := by
              calc n' = 1 * n' := (one_mul _).symm
                _ < p * n' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
                _ = n := hnn'.symm
            have hcop : Nat.Coprime p n' := hp.coprime_iff_not_dvd.mpr fun h =>
              hp.not_isUnit (hnsq p (by rw [hnn']; exact mul_dvd_mul_left p h))
            have hih := ih n' hn'_lt hn'_pos (hnsq.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hnn'⟩)
            have hpf : n.primeFactors = insert p n'.primeFactors := by
              rw [hnn', hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
            have hp_not : p ∉ n'.primeFactors := by
              intro hmem; exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
            constructor
            · rw [hnn', Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
                Nat.cast_sub hp.one_lt.le, Nat.cast_one, hih.1, ← hnn', hpf, Finset.prod_insert hp_not]
            · rw [hnn', ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
                ArithmeticFunction.moebius_apply_prime hp, Int.cast_mul, Int.cast_neg, Int.cast_one,
                hih.2, ← hnn', hpf, Finset.card_insert_of_notMem hp_not, pow_succ']
      rcases htot_moeb g hg hsqf with ⟨htot, hmoeb⟩
      rw [hpsi, htot, hmoeb]
      have hprod_ne : (∏ p ∈ g.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro p hp
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith
      rw [div_eq_iff hprod_ne]
      calc ∏ p ∈ g.primeFactors, (1 - (p : ℝ)) = ∏ p ∈ g.primeFactors, ((-1 : ℝ) * ((p : ℝ) - 1)) :=
            Finset.prod_congr rfl fun _ _ => by ring
        _ = (∏ _p ∈ g.primeFactors, (-1 : ℝ)) * (∏ p ∈ g.primeFactors, ((p : ℝ) - 1)) := Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ g.primeFactors.card * ∏ p ∈ g.primeFactors, ((p : ℝ) - 1) := by rw [Finset.prod_const]
    simp_rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hg_pos.ne']
  · rw [ite_eq_right hgk]
    set g₁ := Nat.gcd g k; set g₂ := g / g₁
    have hg1_dvd : g₁ ∣ g := Nat.gcd_dvd_left g k
    have hgg12 : g = g₁ * g₂ := (Nat.mul_div_cancel' hg1_dvd).symm
    have hg1_pos : 1 ≤ g₁ := Nat.pos_of_dvd_of_pos hg1_dvd (by omega)
    have hg2_pos : 1 ≤ g₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hg1_dvd) (by omega)
    have hg2_gt1 : 1 < g₂ := by
      by_contra hle; have hg2_1 : g₂ = 1 := by omega
      rw [hg2_1, mul_one] at hgg12; exact hgk (hgg12 ▸ Nat.gcd_dvd_right g k)
    have hcop12 : Nat.Coprime g₁ g₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      exact hp.not_isUnit (hsqf p (by rw [hgg12]; exact mul_dvd_mul (dvd_trans hpd (Nat.gcd_dvd_left _ _)) (dvd_trans hpd (Nat.gcd_dvd_right _ _))))
    have hcop2k : Nat.Coprime g₂ k := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hpg2 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hpk := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpg1 : p ∣ g₁ := Nat.dvd_gcd (dvd_trans hpg2 ⟨g₁, by rw [mul_comm]; exact hgg12⟩) hpk
      exact hp.not_dvd_one (hcop12.gcd_eq_one ▸ Nat.dvd_gcd hpg1 hpg2)
    have hsq2 : Squarefree g₂ := hsqf.squarefree_of_dvd ⟨g₁, by rw [mul_comm]; exact hgg12⟩
    have : NeZero g₁ := ⟨by omega⟩; have : NeZero g₂ := ⟨by omega⟩; have : NeZero (g₁ * g₂) := ⟨by omega⟩
    suffices hzero : (∑ x ∈ Finset.range g, ∑ y ∈ Finset.range g,
        psiMod g ⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ z / (Nat.totient g : ℝ)) = 0 by rw [hzero, mul_zero]
    rw [hgg12, sum_range_eq_zmod_local (N := g₁ * g₂)]
    simp_rw [sum_range_eq_zmod_local (N := g₁ * g₂)]
    rw [sum_zmod_crt_local hcop12]; simp_rw [sum_zmod_crt_local hcop12]
    have hfac : ∀ (x₁ y₁ : ZMod g₁) (x₂ y₂ : ZMod g₂),
        psiMod (g₁ * g₂) ⟨(k : ℤ) * (((ZMod.chineseRemainder hcop12).symm (x₁, x₂)).val : ℤ),
                          (k : ℤ) * (((ZMod.chineseRemainder hcop12).symm (y₁, y₂)).val : ℤ)⟩ z / (Nat.totient (g₁ * g₂) : ℝ) =
        (psiMod g₁ ⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ z / (Nat.totient g₁ : ℝ)) *
        (psiMod g₂ ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g₂ : ℝ)) := by
      intro x₁ y₁ x₂ y₂
      rw [psiMod_mul_of_coprime hcop12, Nat.totient_mul hcop12, Nat.cast_mul, div_mul_div_comm]
      congr 1; congr 1
      · rw [hsym, hsym]
        exact psiMod_mod_congr (by simpa [mul_sub] using dvd_mul_of_dvd_right (crt_symm_dvd_left hcop12 x₁ x₂) (k : ℤ))
          (by simpa [mul_sub] using dvd_mul_of_dvd_right (crt_symm_dvd_left hcop12 y₁ y₂) (k : ℤ))
      · rw [hsym, hsym]
        exact psiMod_mod_congr (by simpa [mul_sub] using dvd_mul_of_dvd_right (crt_symm_dvd_right hcop12 x₁ x₂) (k : ℤ))
          (by simpa [mul_sub] using dvd_mul_of_dvd_right (crt_symm_dvd_right hcop12 y₁ y₂) (k : ℤ))
    simp_rw [hfac]
    have hsep : (∑ x₁ : ZMod g₁, ∑ x₂ : ZMod g₂, ∑ y₁ : ZMod g₁, ∑ y₂ : ZMod g₂,
        (psiMod g₁ ⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ z / (Nat.totient g₁ : ℝ)) *
        (psiMod g₂ ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g₂ : ℝ))) =
        (∑ x₁ : ZMod g₁, ∑ y₁ : ZMod g₁, psiMod g₁ ⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ z / (Nat.totient g₁ : ℝ)) *
        (∑ x₂ : ZMod g₂, ∑ y₂ : ZMod g₂, psiMod g₂ ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g₂ : ℝ)) := by
      calc _ = ∑ x₁ : ZMod g₁, ∑ y₁ : ZMod g₁, ∑ x₂ : ZMod g₂, ∑ y₂ : ZMod g₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsep]
    have hunit : IsUnit (k : ZMod g₂) := (ZMod.isUnit_iff_coprime k g₂).mpr hcop2k.symm
    rcases hunit with ⟨uk, huk⟩
    have hsum2_eq : (∑ x₂ : ZMod g₂, ∑ y₂ : ZMod g₂,
          psiMod g₂ ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g₂ : ℝ)) =
        ∑ x₂ ∈ Finset.range g₂, ∑ y₂ ∈ Finset.range g₂,
          (psiMod g₂ z ⟨(x₂ : ℤ), (y₂ : ℤ)⟩ / (Nat.totient g₂ : ℝ)) *
          (psiMod 1 (1 : GaussianInt) ⟨(x₂ : ℤ), (y₂ : ℤ)⟩ / (Nat.totient 1 : ℝ)) := by
      have h1 : (∑ x₂ : ZMod g₂, ∑ y₂ : ZMod g₂,
            psiMod g₂ ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g₂ : ℝ)) =
          ∑ x₂ : ZMod g₂, ∑ y₂ : ZMod g₂, psiMod g₂ z ⟨(x₂.val : ℤ), (y₂.val : ℤ)⟩ / (Nat.totient g₂ : ℝ) := by
        refine Finset.sum_bij (fun x _ => (uk : ZMod g₂) * x) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => uk.isUnit.mul_left_cancel h)
          (fun y _ => ⟨((uk⁻¹ : (ZMod g₂)ˣ) : ZMod g₂) * y, Finset.mem_univ _, by rw [← mul_assoc]; simp⟩)
          (fun x _ => Finset.sum_bij (fun y _ => (uk : ZMod g₂) * y) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => uk.isUnit.mul_left_cancel h)
            (fun y _ => ⟨((uk⁻¹ : (ZMod g₂)ˣ) : ZMod g₂) * y, Finset.mem_univ _, by rw [← mul_assoc]; simp⟩)
            (fun y _ => by
              rw [hsym]; congr 1
              apply psiMod_mod_congr
              · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huk, sub_self]
              · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huk, sub_self]))
      rw [h1]; symm; rw [sum_range_eq_zmod_local (N := g₂)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_range_eq_zmod_local (N := g₂)]
      exact Finset.sum_congr rfl fun y _ => by simp [psiMod_one]
    have horth := psiMod_orthogonality_lcm (g₁ := g₂) (g₂ := 1) hg2_pos le_rfl hsq2 isUnit_one.squarefree
      hprim (by unfold IsPrimitive; decide : IsPrimitive (1 : GaussianInt))
    dsimp only at horth; rw [Nat.lcm_one_right, ite_eq_right (fun h => by omega : ¬ (g₂ = 1 ∧ (g₂ : ℤ) ∣ detIm z 1))] at horth
    have hsum2_zero : (∑ x₂ : ZMod g₂, ∑ y₂ : ZMod g₂,
        psiMod g₂ ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g₂ : ℝ)) = 0 := by
      rw [hsum2_eq]
      have hne : (1 / (g₂ : ℝ) ^ 2) ≠ 0 := by positivity
      exact (mul_eq_zero.mp horth).resolve_left hne
    rw [hsum2_zero, mul_zero]

/-- Exact average over `[0, 8 g)²` of `8 * 1_{IsPrimary (k*w') ∧ Im(k*w'*z) ≡ 1 (mod 8)} * psiMod g (k*w') z / φ(g)`. -/
lemma mod8_g_fiber_avg {g k : ℕ} (hg : 1 ≤ g) (hodd_g : Odd g) (hsqf_g : Squarefree g)
    (hodd_k : Odd k) {z : GaussianInt} (hzre : (2 : ℤ) ∣ z.re) (hzim : ¬ (2 : ℤ) ∣ z.im)
    (hprim : IsPrimitive z) :
    let P := 8 * g
    (1 / (P : ℝ) ^ 2) *
      (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
        if IsPrimary (⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ : GaussianInt) ∧
           (((⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ * z).im : ZMod 8) = 1) then
          8 * (psiMod g ⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ z / (Nat.totient g : ℝ))
        else 0) =
    if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0 := by
  dsimp only
  set P := 8 * g
  have hcop8g : Nat.Coprime 8 g := by
    have : Nat.Coprime 2 g := Nat.coprime_two_left.mpr hodd_g
    simpa using this.pow_left 3
  have : NeZero 8 := ⟨by norm_num⟩
  have : NeZero g := ⟨by omega⟩
  have : NeZero (8 * g) := ⟨by omega⟩
  have hsym : ∀ w : GaussianInt, psiMod g w z = psiMod g z w := fun w => by
    unfold psiMod; refine Finset.prod_congr rfl fun p _ => ?_; rw [mul_comm w z]
  have hrew : (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
      if IsPrimary (⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ : GaussianInt) ∧
         (((⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ * z).im : ZMod 8) = 1) then
        8 * (psiMod g ⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ z / (Nat.totient g : ℝ))
      else 0) =
      8 * (∑ x₈ ∈ Finset.range 8, ∑ y₈ ∈ Finset.range 8,
            if IsPrimary (⟨(k : ℤ) * (x₈ : ℤ), (k : ℤ) * (y₈ : ℤ)⟩ : GaussianInt) ∧
               (((⟨(k : ℤ) * (x₈ : ℤ), (k : ℤ) * (y₈ : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0) *
          (∑ xg ∈ Finset.range g, ∑ yg ∈ Finset.range g,
            psiMod g ⟨(k : ℤ) * (xg : ℤ), (k : ℤ) * (yg : ℤ)⟩ z / (Nat.totient g : ℝ)) := by
    dsimp only [P]
    rw [sum_range_eq_zmod_local (N := 8 * g)]
    simp_rw [sum_range_eq_zmod_local (N := 8 * g)]
    rw [sum_zmod_crt_local hcop8g]; simp_rw [sum_zmod_crt_local hcop8g]
    have hfac : ∀ (x₁ y₁ : ZMod 8) (x₂ y₂ : ZMod g),
        (let rx := ((ZMod.chineseRemainder hcop8g).symm (x₁, x₂)).val
         let ry := ((ZMod.chineseRemainder hcop8g).symm (y₁, y₂)).val
         if IsPrimary (⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ : GaussianInt) ∧
            (((⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ * z).im : ZMod 8) = 1) then
           8 * (psiMod g ⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ z / (Nat.totient g : ℝ)) else 0) =
        (8 * (if IsPrimary (⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ : GaussianInt) ∧
                 (((⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0)) *
        (psiMod g ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g : ℝ)) := by
      intro x₁ y₁ x₂ y₂; dsimp only
      set rx := ((ZMod.chineseRemainder hcop8g).symm (x₁, x₂)).val
      set ry := ((ZMod.chineseRemainder hcop8g).symm (y₁, y₂)).val
      have hx8 : (8 : ℤ) ∣ ((rx : ℤ) - (x₁.val : ℤ)) := crt_symm_dvd_left hcop8g x₁ x₂
      have hy8 : (8 : ℤ) ∣ ((ry : ℤ) - (y₁.val : ℤ)) := crt_symm_dvd_left hcop8g y₁ y₂
      have hxg : (g : ℤ) ∣ ((rx : ℤ) - (x₂.val : ℤ)) := crt_symm_dvd_right hcop8g x₁ x₂
      have hyg : (g : ℤ) ∣ ((ry : ℤ) - (y₂.val : ℤ)) := crt_symm_dvd_right hcop8g y₁ y₂
      have hpri_iff : IsPrimary (⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ : GaussianInt) ↔
          IsPrimary (⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ : GaussianInt) := by
        unfold IsPrimary; dsimp only
        rcases hx8 with ⟨tx, htx⟩; rcases hy8 with ⟨ty, hty⟩
        have hkx : (k : ℤ) * (rx : ℤ) = (k : ℤ) * (x₁.val : ℤ) + 8 * ((k : ℤ) * tx) := by linear_combination (k : ℤ) * htx
        have hky : (k : ℤ) * (ry : ℤ) = (k : ℤ) * (y₁.val : ℤ) + 8 * ((k : ℤ) * ty) := by linear_combination (k : ℤ) * hty
        rw [hkx, hky]; omega
      have him_iff : (((⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ * z).im : ZMod 8) = 1) ↔
          (((⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ * z).im : ZMod 8) = 1) := by
        have hrx8 : (rx : ZMod 8) = (x₁.val : ZMod 8) := by
          have h0 : (((rx : ℤ) - (x₁.val : ℤ) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hx8
          push_cast at h0; exact sub_eq_zero.mp h0
        have hry8 : (ry : ZMod 8) = (y₁.val : ZMod 8) := by
          have h0 : (((ry : ℤ) - (y₁.val : ℤ) : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hy8
          push_cast at h0; exact sub_eq_zero.mp h0
        rw [gmul_im, gmul_im]; dsimp only; push_cast; rw [hrx8, hry8]
      have hpsi_eq : psiMod g ⟨(k : ℤ) * (rx : ℤ), (k : ℤ) * (ry : ℤ)⟩ z =
          psiMod g ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z := by
        rw [hsym, hsym]
        apply psiMod_mod_congr
        · have : (k : ℤ) * (rx : ℤ) - (k : ℤ) * (x₂.val : ℤ) = (k : ℤ) * ((rx : ℤ) - (x₂.val : ℤ)) := by ring
          rw [this]; exact dvd_mul_of_dvd_right hxg (k : ℤ)
        · have : (k : ℤ) * (ry : ℤ) - (k : ℤ) * (y₂.val : ℤ) = (k : ℤ) * ((ry : ℤ) - (y₂.val : ℤ)) := by ring
          rw [this]; exact dvd_mul_of_dvd_right hyg (k : ℤ)
      rw [hpsi_eq]
      by_cases hc : IsPrimary (⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ : GaussianInt) ∧
          (((⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ * z).im : ZMod 8) = 1)
      · rw [ite_eq_left ⟨hpri_iff.mpr hc.1, him_iff.mpr hc.2⟩, ite_eq_left hc]; ring
      · rw [ite_eq_right (fun h => hc ⟨hpri_iff.mp h.1, him_iff.mp h.2⟩), ite_eq_right hc]; ring
    simp_rw [hfac]
    have h8_eq : (∑ x₁ : ZMod 8, ∑ y₁ : ZMod 8,
        if IsPrimary (⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ : GaussianInt) ∧
           (((⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0) =
        ∑ x₈ ∈ Finset.range 8, ∑ y₈ ∈ Finset.range 8,
        if IsPrimary (⟨(k : ℤ) * (x₈ : ℤ), (k : ℤ) * (y₈ : ℤ)⟩ : GaussianInt) ∧
           (((⟨(k : ℤ) * (x₈ : ℤ), (k : ℤ) * (y₈ : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0 := by
      symm; rw [sum_range_eq_zmod_local (N := 8)]
      exact Finset.sum_congr rfl fun _ _ => sum_range_eq_zmod_local (N := 8) _
    have hg_eq : (∑ x₂ : ZMod g, ∑ y₂ : ZMod g,
        psiMod g ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g : ℝ)) =
        ∑ xg ∈ Finset.range g, ∑ yg ∈ Finset.range g,
        psiMod g ⟨(k : ℤ) * (xg : ℤ), (k : ℤ) * (yg : ℤ)⟩ z / (Nat.totient g : ℝ) := by
      symm; rw [sum_range_eq_zmod_local (N := g)]
      exact Finset.sum_congr rfl fun _ _ => sum_range_eq_zmod_local (N := g) _
    calc _ = ∑ x₁ : ZMod 8, ∑ y₁ : ZMod 8, ∑ x₂ : ZMod g, ∑ y₂ : ZMod g,
              (8 * (if IsPrimary (⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ : GaussianInt) ∧
                       (((⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0)) *
              (psiMod g ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g : ℝ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (8 * ∑ x₁ : ZMod 8, ∑ y₁ : ZMod 8,
            if IsPrimary (⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ : GaussianInt) ∧
               (((⟨(k : ℤ) * (x₁.val : ℤ), (k : ℤ) * (y₁.val : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0) *
          (∑ x₂ : ZMod g, ∑ y₂ : ZMod g,
            psiMod g ⟨(k : ℤ) * (x₂.val : ℤ), (k : ℤ) * (y₂.val : ℤ)⟩ z / (Nat.totient g : ℝ)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1; simp_rw [← Finset.mul_sum]
      _ = _ := by rw [h8_eq, hg_eq]
  rw [hrew, mod8_primary_im_count hodd_k hzre hzim]
  have hpsi_avg := psiMod_scaled_avg_eq_moebius (k := k) hg hsqf_g hprim
  have hP_eq : (P : ℝ) ^ 2 = 64 * (g : ℝ) ^ 2 := by dsimp only [P]; push_cast; ring
  have h1 : (1 / (P : ℝ) ^ 2) * (8 * 2 *
      ∑ xg ∈ Finset.range g, ∑ yg ∈ Finset.range g,
        psiMod g ⟨(k : ℤ) * (xg : ℤ), (k : ℤ) * (yg : ℤ)⟩ z / (Nat.totient g : ℝ)) =
      (1 / 4) * ((1 / (g : ℝ) ^ 2) *
        ∑ xg ∈ Finset.range g, ∑ yg ∈ Finset.range g,
          psiMod g ⟨(k : ℤ) * (xg : ℤ), (k : ℤ) * (yg : ℤ)⟩ z / (Nat.totient g : ℝ)) := by
    rw [hP_eq]; ring
  rw [h1, hpsi_avg]; split_ifs <;> ring

/-- Scaled annulus-box region in `w' = w / k` coordinates for fixed `z`, `k`, and vertical strip `j`. -/
def fiberScaledRegion (X H M k j : ℕ) (z : GaussianInt) : Set (ℝ × ℝ) :=
  { w' : ℝ × ℝ |
    (M : ℝ) / (k : ℝ) ^ 2 ≤ w'.1 ^ 2 + w'.2 ^ 2 ∧
    w'.1 ^ 2 + w'.2 ^ 2 ≤ 2 * (M : ℝ) / (k : ℝ) ^ 2 ∧
    (2 : ℝ) ≤ (k : ℝ) * reProdR z w' ∧ (k : ℝ) * reProdR z w' ≤ 2 * (boxK X : ℝ) ∧
    (subLeft X H j : ℝ) ^ 2 < (k : ℝ) * imProdR z w' ∧
    (k : ℝ) * imProdR z w' ≤ (subRight X H j : ℝ) ^ 2 }

lemma measurableSet_fiberScaledRegion (X H M k j : ℕ) (z : GaussianInt) :
    MeasurableSet (fiberScaledRegion X H M k j z) := by
  have hcont_norm : Continuous (fun w' : ℝ × ℝ => w'.1 ^ 2 + w'.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hcont_re : Continuous (fun w' : ℝ × ℝ => (k : ℝ) * reProdR z w') :=
    continuous_const.mul ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd))
  have hcont_im : Continuous (fun w' : ℝ × ℝ => (k : ℝ) * imProdR z w') :=
    continuous_const.mul ((continuous_const.mul continuous_snd).add (continuous_const.mul continuous_fst))
  have hm1 : MeasurableSet {w' : ℝ × ℝ | (M : ℝ) / (k : ℝ) ^ 2 ≤ w'.1 ^ 2 + w'.2 ^ 2} :=
    measurableSet_le measurable_const hcont_norm.measurable
  have hm2 : MeasurableSet {w' : ℝ × ℝ | w'.1 ^ 2 + w'.2 ^ 2 ≤ 2 * (M : ℝ) / (k : ℝ) ^ 2} :=
    measurableSet_le hcont_norm.measurable measurable_const
  have hm3 : MeasurableSet {w' : ℝ × ℝ | (2 : ℝ) ≤ (k : ℝ) * reProdR z w'} :=
    measurableSet_le measurable_const hcont_re.measurable
  have hm4 : MeasurableSet {w' : ℝ × ℝ | (k : ℝ) * reProdR z w' ≤ 2 * (boxK X : ℝ)} :=
    measurableSet_le hcont_re.measurable measurable_const
  have hm5 : MeasurableSet {w' : ℝ × ℝ | (subLeft X H j : ℝ) ^ 2 < (k : ℝ) * imProdR z w'} :=
    measurableSet_lt measurable_const hcont_im.measurable
  have hm6 : MeasurableSet {w' : ℝ × ℝ | (k : ℝ) * imProdR z w' ≤ (subRight X H j : ℝ) ^ 2} :=
    measurableSet_le hcont_im.measurable measurable_const
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter hm6))))

/-- At most `28 * (2 * N + 1)` tiles in `[-N, N]²` cross the 2-circle + 4-line boundary of `fiberScaledRegion`. -/
lemma card_tiles_cross_fiberScaledRegion_le {X H M k P N : ℕ} {z : GaussianInt}
    (hP : 1 ≤ P) (hk : 1 ≤ k) (hz : z ≠ 0) (j : ℕ) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun ab => tileCrossesSet P (fiberScaledRegion X H M k j z) ab.1 ab.2)).card ≤
    28 * (2 * N + 1) := by
  set G := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hne_re : (k : ℝ) * (z.re : ℝ) ≠ 0 ∨ -((k : ℝ) * (z.im : ℝ)) ≠ 0 := by
    by_contra h; push Not at h
    have h1 : (z.re : ℝ) = 0 := (mul_eq_zero.mp h.1).resolve_left hk_ne
    have h2 : (z.im : ℝ) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h.2)).resolve_left hk_ne
    exact hz (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h1) (by simp; exact Int.cast_eq_zero.mp h2))
  have hne_im : (k : ℝ) * (z.im : ℝ) ≠ 0 ∨ (k : ℝ) * (z.re : ℝ) ≠ 0 := by
    by_contra h; push Not at h
    have h1 : (z.im : ℝ) = 0 := (mul_eq_zero.mp h.1).resolve_left hk_ne
    have h2 : (z.re : ℝ) = 0 := (mul_eq_zero.mp h.2).resolve_left hk_ne
    exact hz (Zsqrtd.ext (by simp; exact Int.cast_eq_zero.mp h2) (by simp; exact Int.cast_eq_zero.mp h1))
  set C1 := G.filter (fun ab => tileCrossesCircle P ((M : ℝ) / (k : ℝ) ^ 2) ab.1 ab.2)
  set C2 := G.filter (fun ab => tileCrossesCircle P (2 * (M : ℝ) / (k : ℝ) ^ 2) ab.1 ab.2)
  set L1 := G.filter (fun ab => tileCrossesLine P ((k : ℝ) * (z.re : ℝ)) (-((k : ℝ) * (z.im : ℝ))) 2 ab.1 ab.2)
  set L2 := G.filter (fun ab => tileCrossesLine P ((k : ℝ) * (z.re : ℝ)) (-((k : ℝ) * (z.im : ℝ))) (2 * (boxK X : ℝ)) ab.1 ab.2)
  set L3 := G.filter (fun ab => tileCrossesLine P ((k : ℝ) * (z.im : ℝ)) ((k : ℝ) * (z.re : ℝ)) ((subLeft X H j : ℝ) ^ 2) ab.1 ab.2)
  set L4 := G.filter (fun ab => tileCrossesLine P ((k : ℝ) * (z.im : ℝ)) ((k : ℝ) * (z.re : ℝ)) ((subRight X H j : ℝ) ^ 2) ab.1 ab.2)
  have hsub : G.filter (fun ab => tileCrossesSet P (fiberScaledRegion X H M k j z) ab.1 ab.2) ⊆
      C1 ∪ C2 ∪ L1 ∪ L2 ∪ L3 ∪ L4 := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨habG, ⟨u, huT, huS⟩, ⟨v, hvT, hvN⟩⟩
    have huC := tileBox_subset_closed P ab.1 ab.2 huT
    have hvC := tileBox_subset_closed P ab.1 ab.2 hvT
    have hre_eq : ∀ p : ℝ × ℝ, (k : ℝ) * reProdR z p = ((k : ℝ) * (z.re : ℝ)) * p.1 + (-((k : ℝ) * (z.im : ℝ))) * p.2 :=
      fun p => by unfold reProdR; ring
    have him_eq : ∀ p : ℝ × ℝ, (k : ℝ) * imProdR z p = ((k : ℝ) * (z.im : ℝ)) * p.1 + ((k : ℝ) * (z.re : ℝ)) * p.2 :=
      fun p => by unfold imProdR; ring
    simp only [Finset.mem_union]
    by_contra hnone; push Not at hnone
    rcases hnone with ⟨⟨⟨⟨⟨hC1, hC2⟩, hL1⟩, hL2⟩, hL3⟩, hL4⟩
    have hv1 : (M : ℝ) / (k : ℝ) ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
      by_contra hlt; push Not at hlt
      exact hC1 (Finset.mem_filter.mpr ⟨habG, ⟨v, hvC, hlt.le⟩, ⟨u, huC, huS.1⟩⟩)
    have hv2 : v.1 ^ 2 + v.2 ^ 2 ≤ 2 * (M : ℝ) / (k : ℝ) ^ 2 := by
      by_contra hgt; push Not at hgt
      exact hC2 (Finset.mem_filter.mpr ⟨habG, ⟨u, huC, huS.2.1⟩, ⟨v, hvC, hgt.le⟩⟩)
    have hv3 : (2 : ℝ) ≤ (k : ℝ) * reProdR z v := by
      by_contra hlt; push Not at hlt
      exact hL1 (Finset.mem_filter.mpr ⟨habG, ⟨v, hvC, by rw [← hre_eq]; exact hlt.le⟩,
        ⟨u, huC, by rw [← hre_eq]; exact huS.2.2.1⟩⟩)
    have hv4 : (k : ℝ) * reProdR z v ≤ 2 * (boxK X : ℝ) := by
      by_contra hgt; push Not at hgt
      exact hL2 (Finset.mem_filter.mpr ⟨habG, ⟨u, huC, by rw [← hre_eq]; exact huS.2.2.2.1⟩,
        ⟨v, hvC, by rw [← hre_eq]; exact hgt.le⟩⟩)
    have hv5 : (subLeft X H j : ℝ) ^ 2 < (k : ℝ) * imProdR z v := by
      by_contra hle; push Not at hle
      exact hL3 (Finset.mem_filter.mpr ⟨habG, ⟨v, hvC, by rw [← him_eq]; exact hle⟩,
        ⟨u, huC, by rw [← him_eq]; exact huS.2.2.2.2.1.le⟩⟩)
    have hv6 : (k : ℝ) * imProdR z v ≤ (subRight X H j : ℝ) ^ 2 := by
      by_contra hgt; push Not at hgt
      exact hL4 (Finset.mem_filter.mpr ⟨habG, ⟨u, huC, by rw [← him_eq]; exact huS.2.2.2.2.2⟩,
        ⟨v, hvC, by rw [← him_eq]; exact hgt.le⟩⟩)
    exact hvN ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩
  have cC1 : C1.card ≤ 8 * (2 * N + 1) := card_tiles_cross_circle_le (N := N) hP ((M : ℝ) / (k : ℝ) ^ 2)
  have cC2 : C2.card ≤ 8 * (2 * N + 1) := card_tiles_cross_circle_le (N := N) hP (2 * (M : ℝ) / (k : ℝ) ^ 2)
  have cL1 : L1.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le (N := N) hP hne_re (γ := 2)
  have cL2 : L2.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le (N := N) hP hne_re (γ := 2 * (boxK X : ℝ))
  have cL3 : L3.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le (N := N) hP hne_im (γ := (subLeft X H j : ℝ) ^ 2)
  have cL4 : L4.card ≤ 3 * (2 * N + 1) := card_tiles_cross_line_le (N := N) hP hne_im (γ := (subRight X H j : ℝ) ^ 2)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (C1 ∪ C2 ∪ L1 ∪ L2) L3
  have h3 := Finset.card_union_le (C1 ∪ C2 ∪ L1) L2
  have h4 := Finset.card_union_le (C1 ∪ C2) L1
  have h5 := Finset.card_union_le C1 C2
  omega

/-- Exact linear change-of-variables volume identity:
`∑ j, c(j) * volume(fiberScaledRegion k j z) = annulusBoxIntegral X z₀ H M d / (k² * d)`. -/
lemma sum_volume_fiberScaledRegion_eq {X z₀ H M k : ℕ} {z : GaussianInt}
    (hk : 1 ≤ k) (hz : z ≠ 0) :
    let d := z.norm.natAbs
    (∑ j ∈ Finset.range H,
      (((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) * (volume (fiberScaledRegion X H M k j z)).toReal) =
    annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ)) := by
  dsimp only
  set d := z.norm.natAbs
  have hz_norm_pos : 0 < z.norm := by
    rw [gnorm_eq]; by_contra hle; push Not at hle
    have hre0 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him0 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact hz (Zsqrtd.ext hre0 him0)
  have hd_eq : (d : ℝ) = (z.norm : ℝ) := by
    have : (d : ℤ) = z.norm := Int.natAbs_of_nonneg hz_norm_pos.le
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by rw [hd_eq]; exact_mod_cast hz_norm_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (k : ℝ) • mulGaussLinearMap z
  have hdetT : LinearMap.det T = (k : ℝ) ^ 2 * (d : ℝ) := by
    let b := Module.Basis.finTwoProd ℝ
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, hd_eq]
    simp [b, T, LinearMap.toMatrix_apply, mulGaussLinearMap, reProdR, imProdR, Module.Basis.finTwoProd, gnorm_eq]
    ring
  have hdetT_ne : LinearMap.det T ≠ 0 := by rw [hdetT]; positivity
  let U : ℕ → Set (ℝ × ℝ) := fun j =>
    { u : ℝ × ℝ | (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ) ∧
      (2 : ℝ) ≤ u.1 ∧ u.1 ≤ 2 * (boxK X : ℝ) ∧
      (subLeft X H j : ℝ) ^ 2 < u.2 ∧ u.2 ≤ (subRight X H j : ℝ) ^ 2 }
  have hpre : ∀ j, fiberScaledRegion X H M k j z = T ⁻¹' U j := fun j => by
    ext w'
    have hTw : T w' = ((k : ℝ) * reProdR z w', (k : ℝ) * imProdR z w') := rfl
    have hnormT : ((k : ℝ) * reProdR z w') ^ 2 + ((k : ℝ) * imProdR z w') ^ 2 =
        (k : ℝ) ^ 2 * (d : ℝ) * (w'.1 ^ 2 + w'.2 ^ 2) := by
      have h1 := reProdR_sq_add_imProdR_sq z w'
      rw [← hd_eq] at h1
      calc ((k : ℝ) * reProdR z w') ^ 2 + ((k : ℝ) * imProdR z w') ^ 2
          = (k : ℝ) ^ 2 * ((reProdR z w') ^ 2 + (imProdR z w') ^ 2) := by ring
        _ = (k : ℝ) ^ 2 * ((d : ℝ) * (w'.1 ^ 2 + w'.2 ^ 2)) := by rw [h1]
        _ = _ := by ring
    simp only [Set.mem_preimage, fiberScaledRegion, U, Set.mem_ofPred_eq, hTw, hnormT]
    have h1 : (M : ℝ) / (k : ℝ) ^ 2 ≤ w'.1 ^ 2 + w'.2 ^ 2 ↔
        (M : ℝ) * (d : ℝ) ≤ (k : ℝ) ^ 2 * (d : ℝ) * (w'.1 ^ 2 + w'.2 ^ 2) := by
      rw [div_le_iff₀ (sq_pos_of_pos hk_pos)]
      constructor <;> intro h
      · calc (M : ℝ) * (d : ℝ) ≤ ((w'.1 ^ 2 + w'.2 ^ 2) * (k : ℝ) ^ 2) * (d : ℝ) := mul_le_mul_of_nonneg_right h hd_pos.le
          _ = _ := by ring
      · have : (M : ℝ) * (d : ℝ) ≤ ((w'.1 ^ 2 + w'.2 ^ 2) * (k : ℝ) ^ 2) * (d : ℝ) := by linarith
        exact le_of_mul_le_mul_right this hd_pos
    have h2 : w'.1 ^ 2 + w'.2 ^ 2 ≤ 2 * (M : ℝ) / (k : ℝ) ^ 2 ↔
        (k : ℝ) ^ 2 * (d : ℝ) * (w'.1 ^ 2 + w'.2 ^ 2) ≤ 2 * (M : ℝ) * (d : ℝ) := by
      rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]
      constructor <;> intro h
      · calc (k : ℝ) ^ 2 * (d : ℝ) * (w'.1 ^ 2 + w'.2 ^ 2) = ((w'.1 ^ 2 + w'.2 ^ 2) * (k : ℝ) ^ 2) * (d : ℝ) := by ring
          _ ≤ (2 * (M : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right h hd_pos.le
      · have : ((w'.1 ^ 2 + w'.2 ^ 2) * (k : ℝ) ^ 2) * (d : ℝ) ≤ (2 * (M : ℝ)) * (d : ℝ) := by linarith
        exact le_of_mul_le_mul_right this hd_pos
    rw [h1, h2]
  have hvol_eq : ∀ j, (volume (fiberScaledRegion X H M k j z)).toReal =
      (volume (U j)).toReal / ((k : ℝ) ^ 2 * (d : ℝ)) := fun j => by
    rw [hpre j, Measure.addHaar_preimage_linearMap volume hdetT_ne, hdetT,
      abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) ^ 2 * (d : ℝ))⁻¹),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div]
  have hmeasU : ∀ j, MeasurableSet (U j) := fun j => by
    have hcn : Continuous (fun u : ℝ × ℝ => u.1 ^ 2 + u.2 ^ 2) := (continuous_fst.pow 2).add (continuous_snd.pow 2)
    have hm1 : MeasurableSet {u : ℝ × ℝ | (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2} :=
      measurableSet_le measurable_const hcn.measurable
    have hm2 : MeasurableSet {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ)} :=
      measurableSet_le hcn.measurable measurable_const
    have hm3 : MeasurableSet {u : ℝ × ℝ | (2 : ℝ) ≤ u.1} := measurableSet_le measurable_const continuous_fst.measurable
    have hm4 : MeasurableSet {u : ℝ × ℝ | u.1 ≤ 2 * (boxK X : ℝ)} := measurableSet_le continuous_fst.measurable measurable_const
    have hm5 : MeasurableSet {u : ℝ × ℝ | (subLeft X H j : ℝ) ^ 2 < u.2} := measurableSet_lt measurable_const continuous_snd.measurable
    have hm6 : MeasurableSet {u : ℝ × ℝ | u.2 ≤ (subRight X H j : ℝ) ^ 2} := measurableSet_le continuous_snd.measurable measurable_const
    exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter hm6))))
  have hvolU_lt : ∀ j, volume (U j) < ⊤ := fun j => by
    have hsub : U j ⊆ Set.Icc (2 : ℝ) (2 * (boxK X : ℝ)) ×ˢ Set.Ioc ((subLeft X H j : ℝ) ^ 2) ((subRight X H j : ℝ) ^ 2) :=
      fun u hu => ⟨⟨hu.2.2.1, hu.2.2.2.1⟩, ⟨hu.2.2.2.2.1, hu.2.2.2.2.2⟩⟩
    exact (measure_mono hsub).trans_lt (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hann_eq : annulusBoxIntegral X z₀ H M d =
      ∑ j ∈ Finset.range H, (((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) * (volume (U j)).toReal := by
    unfold annulusBoxIntegral
    have hfun : (fun u : ℝ × ℝ => if (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ) then
        boxDensityUnit X z₀ H u else 0) =
        fun u => ∑ j ∈ Finset.range H, (U j).indicator (fun _ => ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) u := by
      ext u; unfold boxDensityUnit
      by_cases ha : (M : ℝ) * (d : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 ≤ 2 * (M : ℝ) * (d : ℝ)
      · rw [ite_eq_left ha]
        by_cases hre : (2 : ℝ) ≤ u.1 ∧ u.1 ≤ 2 * (boxK X : ℝ)
        · rw [ite_eq_left hre]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases him : (subLeft X H j : ℝ) ^ 2 < u.2 ∧ u.2 ≤ (subRight X H j : ℝ) ^ 2
          · rw [ite_eq_left him, Set.indicator_of_mem (show u ∈ U j from ⟨ha.1, ha.2, hre.1, hre.2, him.1, him.2⟩)]
          · rw [ite_eq_right him, Set.indicator_of_notMem (show u ∉ U j from fun hu => him ⟨hu.2.2.2.2.1, hu.2.2.2.2.2⟩)]
        · rw [ite_eq_right hre]; symm
          exact Finset.sum_eq_zero fun j _ =>
            Set.indicator_of_notMem (show u ∉ U j from fun hu => hre ⟨hu.2.2.1, hu.2.2.2.1⟩) _
      · rw [ite_eq_right ha]; symm
        exact Finset.sum_eq_zero fun j _ =>
          Set.indicator_of_notMem (show u ∉ U j from fun hu => ha ⟨hu.1, hu.2.1⟩) _
    rw [hfun, integral_finsetSum _ (fun j _ => (integrable_indicator_iff (hmeasU j)).mpr (integrableOn_const (hvolU_lt j).ne))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (hmeasU j), smul_eq_mul, mul_comm]; rfl
  rw [hann_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hvol_eq j, mul_div_assoc]

/-- Per-triple `(k, g, j)` 2D block-tiling bound for `dispModelE` at a single primitive `z`. -/
lemma dispFiber_per_kgj_bound {X z₀ H M G₀ k g j : ℕ} {z : GaussianInt}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hH4 : 4 * H ≤ boxP2 X - (boxP1 X - 1))
    (hM : 1 ≤ M) (hzre : (2 : ℤ) ∣ z.re) (hzim : ¬ (2 : ℤ) ∣ z.im) (hprim : IsPrimitive z) (hz_ne : z ≠ 0)
    (hk : k ∈ oddSqfUpTo (G₀ ^ 2)) (hg : g ∈ oddSqfUpTo G₀) :
    let P := 8 * g
    let N := Nat.sqrt (2 * M) / (k * P) + 1
    let boxInt := Finset.Ico (-(N : ℤ) * (P : ℤ)) (((N : ℤ) + 1) * (P : ℤ))
    |(((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j) *
      ((∑ x ∈ boxInt, ∑ y ∈ boxInt,
        if ((x : ℝ), (y : ℝ)) ∈ fiberScaledRegion X H M k j z then
          (if IsPrimary (⟨(k : ℤ) * x, (k : ℤ) * y⟩ : GaussianInt) ∧
              (((⟨(k : ℤ) * x, (k : ℤ) * y⟩ * z).im : ZMod 8) = 1) then
            8 * (psiMod g ⟨(k : ℤ) * x, (k : ℤ) * y⟩ z / (Nat.totient g : ℝ)) else 0) else 0) -
       (if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
         (volume (fiberScaledRegion X H M k j z)).toReal)| ≤
    (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ) := by
  dsimp only
  have hk' := mem_oddSqfUpTo_iff.mp hk
  have hg' := mem_oddSqfUpTo_iff.mp hg
  set P := 8 * g
  have hP_pos : 1 ≤ P := by omega
  set N := Nat.sqrt (2 * M) / (k * P) + 1
  let A : ℤ × ℤ → ℝ := fun xy =>
    let w : GaussianInt := ⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩
    if IsPrimary w ∧ (((w * z).im : ZMod 8) = 1) then
      8 * (psiMod g w z / (Nat.totient g : ℝ)) else 0
  have hsym : ∀ w : GaussianInt, psiMod g w z = psiMod g z w := fun w => by
    unfold psiMod; refine Finset.prod_congr rfl fun p _ => ?_; rw [mul_comm w z]
  have hA_per : ∀ x y dx dy : ℤ, A (x + dx * (P : ℤ), y + dy * (P : ℤ)) = A (x, y) := by
    intro x y dx dy; dsimp only [A]
    have hP8 : (8 : ℤ) ∣ (P : ℤ) := ⟨(g : ℤ), by dsimp only [P]; push_cast; ring⟩
    have hPg : (g : ℤ) ∣ (P : ℤ) := ⟨8, by dsimp only [P]; push_cast; ring⟩
    have hpri : IsPrimary (⟨(k : ℤ) * (x + dx * (P : ℤ)), (k : ℤ) * (y + dy * (P : ℤ))⟩ : GaussianInt) ↔
        IsPrimary (⟨(k : ℤ) * x, (k : ℤ) * y⟩ : GaussianInt) := by
      unfold IsPrimary; dsimp only
      rcases hP8 with ⟨t, ht⟩
      have h1 : (k : ℤ) * (x + dx * (P : ℤ)) = (k : ℤ) * x + 8 * ((k : ℤ) * dx * t) := by linear_combination (k : ℤ) * dx * ht
      have h2 : (k : ℤ) * (y + dy * (P : ℤ)) = (k : ℤ) * y + 8 * ((k : ℤ) * dy * t) := by linear_combination (k : ℤ) * dy * ht
      rw [h1, h2]; omega
    have hP8z : (P : ZMod 8) = 0 := by
      rw [← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hP8
    have him8 : (((⟨(k : ℤ) * (x + dx * (P : ℤ)), (k : ℤ) * (y + dy * (P : ℤ))⟩ * z).im : ZMod 8) = 1) ↔
        (((⟨(k : ℤ) * x, (k : ℤ) * y⟩ * z).im : ZMod 8) = 1) := by
      rw [gmul_im, gmul_im]; dsimp only; push_cast; rw [hP8z]; ring_nf
    have hpsi : psiMod g ⟨(k : ℤ) * (x + dx * (P : ℤ)), (k : ℤ) * (y + dy * (P : ℤ))⟩ z =
        psiMod g ⟨(k : ℤ) * x, (k : ℤ) * y⟩ z := by
      rw [hsym, hsym]
      apply psiMod_mod_congr
      · have : (k : ℤ) * (x + dx * (P : ℤ)) - (k : ℤ) * x = (k : ℤ) * dx * (P : ℤ) := by ring
        rw [this]; exact dvd_mul_of_dvd_right hPg _
      · have : (k : ℤ) * (y + dy * (P : ℤ)) - (k : ℤ) * y = (k : ℤ) * dy * (P : ℤ) := by ring
        rw [this]; exact dvd_mul_of_dvd_right hPg _
    rw [hpsi]
    by_cases hc : IsPrimary (⟨(k : ℤ) * x, (k : ℤ) * y⟩ : GaussianInt) ∧
        (((⟨(k : ℤ) * x, (k : ℤ) * y⟩ * z).im : ZMod 8) = 1)
    · rw [ite_eq_left ⟨hpri.mpr hc.1, him8.mpr hc.2⟩, ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc ⟨hpri.mp h.1, him8.mp h.2⟩), ite_eq_right hc]
  have hA_bd : ∀ x y : ℤ, |A (x, y)| ≤ 8 := fun x y => by
    dsimp only [A]; split_ifs
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      linarith [abs_psiMod_div_totient_le_one hg'.1 hg'.2.2.2 ⟨(k : ℤ) * x, (k : ℤ) * y⟩ z]
    · rw [abs_zero]; norm_num
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hS_sub : fiberScaledRegion X H M k j z ⊆
      Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)) ×ˢ
      Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)) := by
    intro w' hw'
    have hNP : Real.sqrt (2 * (M : ℝ)) / (k : ℝ) < (N : ℝ) * (P : ℝ) := by
      have hsq : Real.sqrt (2 * (M : ℝ)) < (Nat.sqrt (2 * M) : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        have hlt := Nat.lt_succ_sqrt (2 * M)
        have hnat : 2 * M < (Nat.sqrt (2 * M) + 1) ^ 2 := by rw [sq]; simpa [Nat.succ_eq_add_one] using hlt
        exact_mod_cast hnat
      have hdiv_nat : Nat.sqrt (2 * M) + 1 ≤ k * (N * P) := by
        dsimp only [N]
        have h1 := Nat.lt_mul_div_succ (Nat.sqrt (2 * M)) (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < P))
        have h2 : k * ((Nat.sqrt (2 * M) / (k * P) + 1) * P) = (k * P) * (Nat.sqrt (2 * M) / (k * P) + 1) := by ring
        omega
      have hdiv_R : (Nat.sqrt (2 * M) : ℝ) + 1 ≤ (k : ℝ) * ((N : ℝ) * (P : ℝ)) := by exact_mod_cast hdiv_nat
      rw [div_lt_iff₀ hk_pos]; linarith
    have hnorm : w'.1 ^ 2 + w'.2 ^ 2 ≤ (Real.sqrt (2 * (M : ℝ)) / (k : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; exact hw'.2.1
    have hx_abs : |w'.1| ≤ Real.sqrt (2 * (M : ℝ)) / (k : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt (w'.1 ^ 2) ≤ Real.sqrt ((Real.sqrt (2 * (M : ℝ)) / (k : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [hnorm, sq_nonneg w'.2])
        _ = Real.sqrt (2 * (M : ℝ)) / (k : ℝ) := Real.sqrt_sq (by positivity)
    have hy_abs : |w'.2| ≤ Real.sqrt (2 * (M : ℝ)) / (k : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt (w'.2 ^ 2) ≤ Real.sqrt ((Real.sqrt (2 * (M : ℝ)) / (k : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [hnorm, sq_nonneg w'.1])
        _ = Real.sqrt (2 * (M : ℝ)) / (k : ℝ) := Real.sqrt_sq (by positivity)
    have hP_R : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    rw [abs_le] at hx_abs hy_abs
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (push_cast; linarith)
  have htiling := abs_periodic_sum_sub_integral_le (N := N) hP_pos A 8 (by norm_num) hA_per hA_bd
    (fiberScaledRegion X H M k j z) (measurableSet_fiberScaledRegion X H M k j z) hS_sub (28 * (2 * N + 1))
    (card_tiles_cross_fiberScaledRegion_le hP_pos hk'.1 hz_ne j)
  dsimp only at htiling
  have havg := mod8_g_fiber_avg hg'.1 hg'.2.2.1 hg'.2.2.2 hk'.2.2.1 hzre hzim hprim
  dsimp only at havg
  rw [havg] at htiling
  rw [abs_mul]
  have hc_nn : 0 ≤ ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j :=
    div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j)
  have hc_le : ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j ≤ 1 / (boxP1 X : ℝ) :=
    subCoeff_le_inv_boxP1 hX (by have := subLeft_lt_subRight_of_hH4 (j := j) hH hH4; omega)
  rw [abs_of_nonneg hc_nn]
  have hN_le : (N : ℝ) * (P : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + (P : ℝ) := by
    have h1 : (k * P) * (Nat.sqrt (2 * M) / (k * P)) ≤ Nat.sqrt (2 * M) := Nat.mul_div_le _ _
    have h2 : (Nat.sqrt (2 * M) : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (2 * M))
    have h1R : (k : ℝ) * ((Nat.sqrt (2 * M) / (k * P) : ℕ) : ℝ) * (P : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) := by
      have : ((k * P * (Nat.sqrt (2 * M) / (k * P)) : ℕ) : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    have hdiv : ((Nat.sqrt (2 * M) / (k * P) : ℕ) : ℝ) * (P : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; linarith
    dsimp only [N]; push_cast; linarith
  have hNP_bd : (P : ℝ) ^ 2 * ((28 * (2 * N + 1) : ℕ) : ℝ) ≤
      28 * (16 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 192 * (g : ℝ) ^ 2) := by
    push_cast
    have h1 : (P : ℝ) ^ 2 * (28 * (2 * (N : ℝ) + 1)) = 28 * (2 * (P : ℝ) * ((N : ℝ) * (P : ℝ)) + (P : ℝ) ^ 2) := by ring
    rw [h1]
    have h2 : 2 * (P : ℝ) * ((N : ℝ) * (P : ℝ)) ≤ 2 * (P : ℝ) * (Real.sqrt (2 * (M : ℝ)) / (k : ℝ)) + 2 * (P : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hN_le (show 0 ≤ 2 * (P : ℝ) by positivity)
      linarith [show 2 * (P : ℝ) * (Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + (P : ℝ)) =
        2 * (P : ℝ) * (Real.sqrt (2 * (M : ℝ)) / (k : ℝ)) + 2 * (P : ℝ) ^ 2 by ring]
    have hPg : (P : ℝ) = 8 * (g : ℝ) := by dsimp only [P]; push_cast; ring
    have h3 : 2 * (P : ℝ) * (Real.sqrt (2 * (M : ℝ)) / (k : ℝ)) = 16 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) := by
      rw [hPg]; ring
    have h4 : 3 * (P : ℝ) ^ 2 = 192 * (g : ℝ) ^ 2 := by rw [hPg]; ring
    linarith
  calc _ ≤ (1 / (boxP1 X : ℝ)) * (2 * 8 * (P : ℝ) ^ 2 * ((28 * (2 * N + 1) : ℕ) : ℝ)) :=
        mul_le_mul hc_le htiling (abs_nonneg _) (by positivity)
    _ ≤ (1 / (boxP1 X : ℝ)) * (16 * (28 * (16 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 192 * (g : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (7168 * (g : ℝ) * Real.sqrt (2 * (M : ℝ)) / (k : ℝ) + 86016 * (g : ℝ) ^ 2) / (boxP1 X : ℝ) := by ring

/-- Tail bound `∑_{k ∈ Ktail} |μ(k) * ∑_{w ∈ Wpri, k ∣ w} fW w| ≤ 320 * M / (boxP1 X * G₀)`. -/
lemma dispFiber_tail_bound {X z₀ H M G₀ : ℕ} {z : GaussianInt}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) :
    let Rw : ℤ := (Nat.sqrt (2 * M) : ℤ)
    let Wpri : Finset GaussianInt :=
      ((Finset.Icc (-Rw) Rw ×ˢ Finset.Icc (-Rw) Rw).image (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
        (fun w => (M : ℤ) ≤ w.norm ∧ w.norm ≤ 2 * (M : ℤ) ∧ IsPrimary w)
    let fW : GaussianInt → ℝ := fun w =>
      if ((w * z).im : ZMod 8) = 1 then
        8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
          ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)
      else 0
    let Ktail := (oddSqfUpTo (max (G₀ ^ 2) (Nat.sqrt (2 * M)))).filter (fun k => G₀ ^ 2 < k)
    |∑ k ∈ Ktail, (ArithmeticFunction.moebius k : ℝ) *
      ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w| ≤
      320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) := by
  dsimp only
  set Gset := oddSqfUpTo G₀
  set Kmax := max (G₀ ^ 2) (Nat.sqrt (2 * M))
  set Ktail := (oddSqfUpTo Kmax).filter (fun k => G₀ ^ 2 < k)
  set Rw : ℤ := (Nat.sqrt (2 * M) : ℤ)
  set Wpri : Finset GaussianInt :=
    ((Finset.Icc (-Rw) Rw ×ˢ Finset.Icc (-Rw) Rw).image (fun xy => (⟨xy.1, xy.2⟩ : GaussianInt))).filter
      (fun w => (M : ℤ) ≤ w.norm ∧ w.norm ≤ 2 * (M : ℤ) ∧ IsPrimary w)
  let fW : GaussianInt → ℝ := fun w =>
    if ((w * z).im : ZMod 8) = 1 then
      8 * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
        ∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)
    else 0
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hGset_card : (Gset.card : ℝ) ≤ (G₀ : ℝ) := by
    have : Gset.card ≤ (Finset.Icc 1 G₀).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at this; exact_mod_cast (by omega : Gset.card ≤ G₀)
  have hfW_bd : ∀ w, |fW w| ≤ 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := fun w => by
    dsimp only [fW]; split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        abs_of_nonneg (boxDensityF_nonneg X z₀ H w ((z.re : ℝ), (z.im : ℝ)))]
      have hpsi : |∑ g ∈ Gset, psiMod g w z / (Nat.totient g : ℝ)| ≤ (G₀ : ℝ) := by
        calc _ ≤ ∑ g ∈ Gset, |psiMod g w z / (Nat.totient g : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _g ∈ Gset, (1 : ℝ) := Finset.sum_le_sum fun g hg =>
              abs_psiMod_div_totient_le_one (mem_oddSqfUpTo_iff.mp hg).1 (mem_oddSqfUpTo_iff.mp hg).2.2.2 w z
          _ = (Gset.card : ℝ) := by simp
          _ ≤ (G₀ : ℝ) := hGset_card
      calc _ ≤ 8 * (1 / (boxP1 X : ℝ)) * (G₀ : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (boxDensityF_le hX w _) (by norm_num)) hpsi (abs_nonneg _) (by positivity)
        _ = 8 * (G₀ : ℝ) / (boxP1 X : ℝ) := by ring
    · rw [abs_zero]; positivity
  have hcard_k : ∀ k ∈ Ktail,
      ((Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im)).card : ℝ) ≤ 20 * (M : ℝ) / (k : ℝ) ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_oddSqfUpTo_iff.mp (Finset.mem_filter.mp hk).1).1
    by_cases hk_le_sq : k ≤ Nat.sqrt (2 * M)
    · set rk : ℤ := (Nat.sqrt (2 * M) / k : ℤ)
      set B := Finset.Icc (-rk) rk ×ˢ Finset.Icc (-rk) rk
      have hsub : Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im) ⊆
          B.image (fun xy => (⟨(k : ℤ) * xy.1, (k : ℤ) * xy.2⟩ : GaussianInt)) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwP, ⟨a, ha⟩, ⟨b, hb⟩⟩
        have hw' := (Finset.mem_filter.mp hwP).2
        have ha2 : (k * a.natAbs) ^ 2 ≤ 2 * M := by
          have hle2 : (w.re ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at hw'; linarith [sq_nonneg w.im]
          have h1 : (((k * a.natAbs) ^ 2 : ℕ) : ℤ) = w.re ^ 2 := by
            rw [ha]; push_cast; rw [mul_pow, mul_pow, sq_abs]
          have h2 : (((k * a.natAbs) ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by
            rw [h1]; push_cast; exact hle2
          exact_mod_cast h2
        have hb2 : (k * b.natAbs) ^ 2 ≤ 2 * M := by
          have hle2 : (w.im ^ 2 : ℤ) ≤ 2 * (M : ℤ) := by rw [gnorm_eq] at hw'; linarith [sq_nonneg w.re]
          have h1 : (((k * b.natAbs) ^ 2 : ℕ) : ℤ) = w.im ^ 2 := by
            rw [hb]; push_cast; rw [mul_pow, mul_pow, sq_abs]
          have h2 : (((k * b.natAbs) ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by
            rw [h1]; push_cast; exact hle2
          exact_mod_cast h2
        have ha_le : a.natAbs ≤ Nat.sqrt (2 * M) / k :=
          (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [mul_comm]; exact Nat.le_sqrt.mpr (by simpa [sq] using ha2))
        have hb_le : b.natAbs ≤ Nat.sqrt (2 * M) / k :=
          (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [mul_comm]; exact Nat.le_sqrt.mpr (by simpa [sq] using hb2))
        refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩,
          Zsqrtd.ext ha.symm hb.symm⟩ <;> dsimp only [rk] <;> omega
      have hBcard : B.card ≤ (2 * (Nat.sqrt (2 * M) / k) + 1) ^ 2 := by
        dsimp only [B]; rw [Finset.card_product, Int.card_Icc, sq]
        have : (rk + 1 - -rk).toNat = 2 * (Nat.sqrt (2 * M) / k) + 1 := by dsimp only [rk]; omega
        rw [this]
      have h1le : 1 ≤ Nat.sqrt (2 * M) / k := Nat.div_pos hk_le_sq (by omega)
      have hsq_le : (2 * (Nat.sqrt (2 * M) / k) + 1) ^ 2 ≤ 9 * (Nat.sqrt (2 * M) / k) ^ 2 := by
        have : 2 * (Nat.sqrt (2 * M) / k) + 1 ≤ 3 * (Nat.sqrt (2 * M) / k) := by omega
        calc _ ≤ (3 * (Nat.sqrt (2 * M) / k)) ^ 2 := Nat.pow_le_pow_left this 2
          _ = _ := by ring
      have hdiv_sq : ((Nat.sqrt (2 * M) / k : ℕ) : ℝ) ^ 2 ≤ 2 * (M : ℝ) / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
        have h1 : (Nat.sqrt (2 * M) / k * k) ^ 2 ≤ 2 * M :=
          (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) 2).trans (by simpa [sq] using Nat.sqrt_le (2 * M))
        have h1R : (((Nat.sqrt (2 * M) / k * k) ^ 2 : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h1R; linarith [show ((Nat.sqrt (2 * M) / k : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 2 =
          (((Nat.sqrt (2 * M) / k : ℕ) : ℝ) * (k : ℝ)) ^ 2 by ring]
      have hc_nat : (Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im)).card ≤ 9 * (Nat.sqrt (2 * M) / k) ^ 2 :=
        ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hBcard.trans hsq_le)
      have hc_R : ((Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im)).card : ℝ) ≤
          9 * ((Nat.sqrt (2 * M) / k : ℕ) : ℝ) ^ 2 := by exact_mod_cast hc_nat
      have hnn : 0 ≤ (M : ℝ) / (k : ℝ) ^ 2 := by positivity
      have h18 : 9 * (2 * (M : ℝ) / (k : ℝ) ^ 2) = 18 * ((M : ℝ) / (k : ℝ) ^ 2) := by ring
      have h20 : 20 * (M : ℝ) / (k : ℝ) ^ 2 = 20 * ((M : ℝ) / (k : ℝ) ^ 2) := by ring
      linarith
    · have hemp : Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨hwP, ⟨a, ha⟩, ⟨b, hb⟩⟩
        have hw' := (Finset.mem_filter.mp hwP).2
        have hnorm : w.norm = (k : ℤ) ^ 2 * (a ^ 2 + b ^ 2) := by rw [gnorm_eq, ha, hb]; ring
        have hab1 : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
          by_contra h0; have : a ^ 2 + b ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b]
          rw [this, mul_zero] at hnorm; omega
        have hk2 : k ^ 2 ≤ 2 * M := by
          have : ((k ^ 2 : ℕ) : ℤ) ≤ ((2 * M : ℕ) : ℤ) := by push_cast; nlinarith [sq_nonneg (k : ℤ)]
          exact_mod_cast this
        exact hk_le_sq (Nat.le_sqrt.mpr (by simpa [sq] using hk2))
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hKtail_sub : Ktail ⊆ Finset.Icc (G₀ ^ 2 + 1) Kmax := fun k hk => by
    rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, (mem_oddSqfUpTo_iff.mp hk1).2.1⟩
  have htail_sq : (∑ k ∈ Finset.Icc (G₀ ^ 2 + 1) Kmax, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / ((G₀ ^ 2 : ℕ) : ℝ) := by
    by_cases hle : G₀ ^ 2 + 1 ≤ Kmax
    · have hle_k : ∀ k ∈ Finset.Icc (G₀ ^ 2 + 1) Kmax, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
        intro k hk; have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; nlinarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        have hsub1 : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hkm_pos.ne', hk_pos.ne']; ring
        rw [hcast, hsub1]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hkm_pos hk_pos)
          (by linarith [show (k : ℝ) ^ 2 - ((k : ℝ) - 1) * (k : ℝ) = (k : ℝ) by ring])
      have htele : ∀ n : ℕ, (∑ k ∈ Finset.Icc (G₀ ^ 2 + 1) (G₀ ^ 2 + n), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
          1 / ((G₀ ^ 2 : ℕ) : ℝ) - 1 / ((G₀ ^ 2 + n : ℕ) : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          have hIcc : Finset.Icc (G₀ ^ 2 + 1) (G₀ ^ 2 + (n + 1)) = insert (G₀ ^ 2 + (n + 1)) (Finset.Icc (G₀ ^ 2 + 1) (G₀ ^ 2 + n)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : G₀ ^ 2 + (n + 1) ∉ Finset.Icc (G₀ ^ 2 + 1) (G₀ ^ 2 + n) := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, ih, show G₀ ^ 2 + (n + 1) - 1 = G₀ ^ 2 + n by omega]; ring
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show G₀ ^ 2 ≤ Kmax by omega)
      calc _ ≤ ∑ k ∈ Finset.Icc (G₀ ^ 2 + 1) Kmax, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum hle_k
        _ = 1 / ((G₀ ^ 2 : ℕ) : ℝ) - 1 / (Kmax : ℝ) := by rw [hn, htele n]
        _ ≤ 1 / ((G₀ ^ 2 : ℕ) : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (Kmax : ℝ) by positivity]
    · have hemp : Finset.Icc (G₀ ^ 2 + 1) Kmax = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]; positivity
  calc _ ≤ ∑ k ∈ Ktail, (20 * (M : ℝ) / (k : ℝ) ^ 2) * (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul]
        have hsum_w : |∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), fW w| ≤
            (20 * (M : ℝ) / (k : ℝ) ^ 2) * (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) := by
          calc _ ≤ ∑ w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), |fW w| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _w ∈ Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im), (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) :=
                  Finset.sum_le_sum fun w _ => hfW_bd w
            _ = ((Wpri.filter (fun w => (k : ℤ) ∣ w.re ∧ (k : ℤ) ∣ w.im)).card : ℝ) * (8 * (G₀ : ℝ) / (boxP1 X : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (hcard_k k hk) (by positivity)
        calc _ ≤ 1 * ((20 * (M : ℝ) / (k : ℝ) ^ 2) * (8 * (G₀ : ℝ) / (boxP1 X : ℝ))) :=
              mul_le_mul (abs_moebius_le_one k) hsum_w (abs_nonneg _) (by norm_num)
          _ = _ := one_mul _
    _ ≤ ∑ k ∈ Finset.Icc (G₀ ^ 2 + 1) Kmax, (160 * (M : ℝ) * (G₀ : ℝ) / (boxP1 X : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hKtail_sub fun _ _ _ => by positivity).trans_eq ?_
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (160 * (M : ℝ) * (G₀ : ℝ) / (boxP1 X : ℝ)) * ∑ k ∈ Finset.Icc (G₀ ^ 2 + 1) Kmax, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (160 * (M : ℝ) * (G₀ : ℝ) / (boxP1 X : ℝ)) * (1 / ((G₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left htail_sq (by positivity)
    _ ≤ 320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) := by
        have hG₀_ne : (G₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : G₀ ≠ 0)
        have h1 : (160 * (M : ℝ) * (G₀ : ℝ) / (boxP1 X : ℝ)) * (1 / ((G₀ ^ 2 : ℕ) : ℝ)) =
            160 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) := by push_cast; field_simp [hP1_pos.ne', hG₀_ne]
        rw [h1]; have hnn : 0 ≤ (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) := by positivity
        linarith [show 160 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) = 160 * ((M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ))) by ring,
                  show 320 * (M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ)) = 320 * ((M : ℝ) / ((boxP1 X : ℝ) * (G₀ : ℝ))) by ring]

/-- Möbius cancellation bound on `MainK`: `k = 1` gives `(1 / (4 d)) * annulusBoxIntegral`,
`1 < k ≤ G₀` vanishes, and `G₀ < k ≤ G₀²` is bounded by `(2 / √G₀) * (annulusBoxIntegral / d)`. -/
lemma dispFiber_mainK_bound {X z₀ H M G₀ d : ℕ} (hG₀ : 1 ≤ G₀) (hd : 1 ≤ d) :
    |(∑ k ∈ oddSqfUpTo (G₀ ^ 2), (ArithmeticFunction.moebius k : ℝ) *
        (∑ g ∈ oddSqfUpTo G₀, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
        (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ)))) -
      (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d| ≤
    (2 / Real.sqrt (G₀ : ℝ)) * (annulusBoxIntegral X z₀ H M d / (d : ℝ)) := by
  set Gset := oddSqfUpTo G₀
  set Kset := oddSqfUpTo (G₀ ^ 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hann_nn : 0 ≤ annulusBoxIntegral X z₀ H M d := by
    unfold annulusBoxIntegral
    refine integral_nonneg fun u => ?_
    split_ifs
    · unfold boxDensityUnit; split_ifs
      · exact Finset.sum_nonneg fun j _ => by split_ifs; exact div_nonneg (Nat.cast_nonneg _) (subSqLen_nonneg X H j); rfl
      · rfl
    · rfl
  have h1_mem : 1 ∈ Kset := mem_oddSqfUpTo_iff.mpr ⟨le_rfl, by nlinarith, odd_one, isUnit_one.squarefree⟩
  have h1_term : (ArithmeticFunction.moebius 1 : ℝ) *
      (∑ g ∈ Gset, if g ∣ 1 then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
      (annulusBoxIntegral X z₀ H M d / ((1 : ℕ) ^ 2 * (d : ℝ))) =
      (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d := by
    have h1G : 1 ∈ Gset := mem_oddSqfUpTo_iff.mpr ⟨le_rfl, hG₀, odd_one, isUnit_one.squarefree⟩
    have hsum1 : (∑ g ∈ Gset, if g ∣ 1 then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) = 1 / 4 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro g _ hne; exact ite_eq_right fun h => hne (Nat.dvd_one.mp h)
      · intro hnot; exact absurd h1G hnot
    rw [hsum1]; simp; ring
  have hmid_zero : ∀ k ∈ Kset, k ≠ 1 → k ≤ G₀ →
      (∑ g ∈ Gset, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) = 0 := by
    intro k hk hne1 hkle
    have hk' := mem_oddSqfUpTo_iff.mp hk
    have hfilt : Gset.filter (fun g => g ∣ k) = k.divisors := by
      ext g; simp only [Finset.mem_filter, Gset, mem_oddSqfUpTo_iff, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hgk⟩; exact ⟨hgk, by omega⟩
      · rintro ⟨hgk, _⟩
        have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgk (by omega)
        have hgle : g ≤ G₀ := (Nat.le_of_dvd (by omega) hgk).trans hkle
        have hgsqf : Squarefree g := hk'.2.2.2.squarefree_of_dvd hgk
        have hgodd : Odd g := by
          have hnd : ¬ 2 ∣ g := fun h2 => by
            have := Nat.odd_iff.mp hk'.2.2.1; have := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans h2 hgk); omega
          rw [Nat.odd_iff]; omega
        exact ⟨⟨hg1, hgle, hgodd, hgsqf⟩, hgk⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_div, sum_moebius_divisors_eq hk'.1, ite_eq_right hne1, zero_div]
  have hdiff_eq : (∑ k ∈ Kset, (ArithmeticFunction.moebius k : ℝ) *
        (∑ g ∈ Gset, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
        (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ)))) -
      (1 / (4 * (d : ℝ))) * annulusBoxIntegral X z₀ H M d =
      ∑ k ∈ Kset.filter (fun k => G₀ + 1 ≤ k),
        (ArithmeticFunction.moebius k : ℝ) *
          (∑ g ∈ Gset, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0) *
          (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ))) := by
    rw [← Finset.add_sum_erase _ _ h1_mem, h1_term, add_sub_cancel_left]
    symm; refine Finset.sum_subset (fun k hk => by
      rcases Finset.mem_filter.mp hk with ⟨hkK, hkG⟩
      exact Finset.mem_erase.mpr ⟨by omega, hkK⟩) (fun k hk hnot => ?_)
    rcases Finset.mem_erase.mp hk with ⟨hne1, hkK⟩
    have hle : k ≤ G₀ := by
      by_contra hgt; push Not at hgt
      exact hnot (Finset.mem_filter.mpr ⟨hkK, by omega⟩)
    rw [hmid_zero k hkK hne1 hle, mul_zero, zero_mul]
  rw [hdiff_eq]
  have hsub : Kset.filter (fun k => G₀ + 1 ≤ k) ⊆ Finset.Icc (G₀ + 1) (G₀ ^ 2) := fun k hk => by
    rcases Finset.mem_filter.mp hk with ⟨hkK, hkG⟩
    exact Finset.mem_Icc.mpr ⟨hkG, (mem_oddSqfUpTo_iff.mp hkK).2.1⟩
  calc _ ≤ ∑ k ∈ Kset.filter (fun k => G₀ + 1 ≤ k),
          ((k.divisors.card : ℝ) / 4) * (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have hk' := mem_oddSqfUpTo_iff.mp (Finset.mem_filter.mp hk).1
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ)))]
        have hsum_g_bd : |∑ g ∈ Gset, if g ∣ k then (ArithmeticFunction.moebius g : ℝ) / 4 else 0| ≤
            (k.divisors.card : ℝ) / 4 := by
          rw [← Finset.sum_filter]
          have hsub_d : Gset.filter (fun g => g ∣ k) ⊆ k.divisors := fun g hg =>
            Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hg).2, by omega⟩
          calc _ ≤ ∑ g ∈ Gset.filter (fun g => g ∣ k), |(ArithmeticFunction.moebius g : ℝ) / 4| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _g ∈ Gset.filter (fun g => g ∣ k), ((1 : ℝ) / 4) := Finset.sum_le_sum fun g _ => by
                rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
                exact div_le_div_of_nonneg_right (abs_moebius_le_one g) (by norm_num)
            _ = ((Gset.filter (fun g => g ∣ k)).card : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (k.divisors.card : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_d) (by norm_num)
            _ = _ := by ring
        calc _ ≤ 1 * ((k.divisors.card : ℝ) / 4) * (annulusBoxIntegral X z₀ H M d / ((k : ℝ) ^ 2 * (d : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (abs_moebius_le_one k) hsum_g_bd (abs_nonneg _) (by norm_num)) (by positivity)
          _ = _ := by rw [one_mul]
    _ ≤ ∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2),
          ((k.divisors.card : ℝ) / (k : ℝ) ^ 2) * ((annulusBoxIntegral X z₀ H M d / (d : ℝ)) / 4) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans_eq ?_
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ k ∈ Finset.Icc (G₀ + 1) (G₀ ^ 2), ((k.divisors.card : ℝ) / (k : ℝ) ^ 2)) *
          ((annulusBoxIntegral X z₀ H M d / (d : ℝ)) / 4) := (Finset.sum_mul _ _ _).symm
    _ ≤ (8 / Real.sqrt (G₀ : ℝ)) * ((annulusBoxIntegral X z₀ H M d / (d : ℝ)) / 4) :=
        mul_le_mul_of_nonneg_right (sum_divisors_div_sq_tail_le hG₀) (by positivity)
    _ = (2 / Real.sqrt (G₀ : ℝ)) * (annulusBoxIntegral X z₀ H M d / (d : ℝ)) := by ring

end DispFiberHelpers

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
