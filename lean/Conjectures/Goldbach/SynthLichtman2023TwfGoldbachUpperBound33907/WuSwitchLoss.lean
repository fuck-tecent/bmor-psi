import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchGrid
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowBase

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, WeakChenUnrestrictedComplementMass/ChenLowSavings.lean.
Revision acd786e73c02e7cfeba4e7cda998230a839c7413, Apache-2.0.
Modified by Tazocin for two sets of rough numbers, with the noncoprime pairs
counted directly and one extra divisor weight absorbed into the sum.
-/

noncomputable section

namespace WuChen.Switch

open Finset Filter Goldbach.Dyadic2k.HighModulus
open ChenBox (radius radius_pos mods mem_mods level level_le budget polylog
  divisor_envelope sum_mods_le log_radius_top)

variable {k D X L r : ℕ} {E : Finset ℕ}

/-- All prime divisors in one side exceed the roughness threshold. -/
theorem Shape.multiples_le (h : Shape k E D X) {p : ℕ} (hp : p.Prime) :
    ((E.filter fun q => p ∣ q).card : ℝ) ≤ X / radius k ^ (15/100 : ℝ) := by
  have hh := radius_pos k
  have hs : (E.filter fun q => p ∣ q) ⊆ (Ioc 0 X).filter fun q => p ∣ q := by
    intro q hq
    obtain ⟨he, hd⟩ := mem_filter.mp hq
    obtain ⟨hl, hu, _⟩ := h.mem he
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le D).trans_lt hl, hu⟩, hd⟩
  have hc := card_le_card hs
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
  by_cases hn : (E.filter fun q => p ∣ q).Nonempty
  · obtain ⟨q, hq⟩ := hn
    obtain ⟨he, hd⟩ := mem_filter.mp hq
    apply (le_div_iff₀ (by positivity : 0 < radius k ^ (15/100 : ℝ))).mpr
    refine (mul_le_mul_of_nonneg_left (h.rough he hp hd).le (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast (Nat.mul_le_mul_right p hc).trans (Nat.div_mul_le_self X p)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity

theorem Shape.nonunits_le (h : Shape k E D X) (hr : 0 < r) :
    ((E.filter fun q => ¬ q.Coprime r).card : ℝ) ≤
      r.divisors.card * ((X : ℝ) / radius k ^ (15/100 : ℝ)) := by
  have hh := radius_pos k
  have hs : (E.filter fun q => ¬ q.Coprime r) ⊆
      r.primeFactors.biUnion (fun p => E.filter fun q => p ∣ q) := by
    intro q hq
    obtain ⟨he, hn⟩ := mem_filter.mp hq
    by_contra hb
    exact hn (Nat.coprime_of_dvd fun p hp hd hdr => hb
      (mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdr, hr.ne'⟩,
        mem_filter.mpr ⟨he, hd⟩⟩))
  have hsub : r.primeFactors ⊆ r.divisors := fun _ hp =>
    Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2
  calc
    _ ≤ ∑ p ∈ r.primeFactors, ((E.filter fun q => p ∣ q).card : ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _p ∈ r.primeFactors, (X : ℝ) / radius k ^ (15/100 : ℝ) :=
      sum_le_sum fun _ hp => h.multiples_le (Nat.prime_of_mem_primeFactors hp)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)

namespace Box

variable (B : Box k L)

/-- The loss counts exactly those pairs whose product is not a unit modulo r. -/
theorem loss_abs (r : ℕ) :
    |B.loss r| = ((B.pool.filter fun t => ¬ (t.1 * t.2).Coprime r).card : ℝ) *
      (r.totient : ℝ)⁻¹ := by
  have herr : B.err r = B.residue r -
      ∑ t ∈ B.pool, if (t.1 * t.2).Coprime r then (r.totient : ℝ)⁻¹ else 0 := by
    simp only [err, residue, hbKernel, pool, sum_product, sum_sub_distrib]
  have hcard : ((B.pool.filter fun t => (t.1 * t.2).Coprime r).card : ℝ) +
      ((B.pool.filter fun t => ¬ (t.1 * t.2).Coprime r).card : ℝ) = B.pool.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B.pool) (fun t => (t.1 * t.2).Coprime r)
  have he : B.loss r = -(((B.pool.filter fun t => ¬ (t.1 * t.2).Coprime r).card : ℝ) *
      (r.totient : ℝ)⁻¹) := by
    rw [loss, herr, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv, ← hcard]
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity)]

theorem loss_point (hr : 0 < r) :
    |B.loss r| ≤ r.divisors.card * (2 * radius k ^ (85/100 : ℝ)) * (r.totient : ℝ)⁻¹ := by
  let U := B.Q₂.filter fun q => ¬ q.Coprime r
  let V := B.Q₃.filter fun q => ¬ q.Coprime r
  have hs : (B.pool.filter fun t => ¬ (t.1 * t.2).Coprime r) ⊆
      (U ×ˢ B.Q₃) ∪ (B.Q₂ ×ˢ V) := by
    intro t ht
    obtain ⟨hm, hn⟩ := mem_filter.mp ht
    obtain ⟨hq, hj⟩ := mem_product.mp hm
    by_cases h : t.1.Coprime r
    · have hn' : ¬ t.2.Coprime r := fun h' => hn (h.mul_left h')
      exact mem_union_right _ (mem_product.mpr ⟨hq, mem_filter.mpr ⟨hj, hn'⟩⟩)
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hq, h⟩, hj⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_product, card_product] at hc
  have hh := radius_pos k
  have hvol : (B.X₂ : ℝ) * B.X₃ ≤ radius k := by
    unfold radius
    exact_mod_cast B.inside.le.trans B.upper
  have hv : (B.X₂ : ℝ) * B.X₃ / radius k ^ (15/100 : ℝ) ≤ radius k ^ (85/100 : ℝ) := by
    refine (div_le_div_of_nonneg_right hvol (by positivity : 0 ≤ radius k ^ (15/100 : ℝ))).trans_eq ?_
    rw [show (85/100 : ℝ) = 1 - 15/100 by norm_num, Real.rpow_sub hh, Real.rpow_one]
  rw [B.loss_abs]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (U.card : ℝ) * B.Q₃.card + (B.Q₂.card : ℝ) * V.card := by exact_mod_cast hc
    _ ≤ r.divisors.card * ((B.X₂ : ℝ) / radius k ^ (15/100 : ℝ)) * B.X₃ +
          (B.X₂ : ℝ) * (r.divisors.card * ((B.X₃ : ℝ) / radius k ^ (15/100 : ℝ))) := by
      exact add_le_add
        (mul_le_mul (B.shape₂.nonunits_le hr) (Nat.cast_le.mpr B.shape₃.card_le)
          (by positivity) (by positivity))
        (mul_le_mul (Nat.cast_le.mpr B.shape₂.card_le) (B.shape₃.nonunits_le hr)
          (by positivity) (by positivity))
    _ = r.divisors.card * (2 * ((B.X₂ : ℝ) * B.X₃ / radius k ^ (15/100 : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by norm_num)) (by positivity)

end Box

theorem loss_saving (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, ∀ B : Box k L, ∀ w : ℕ → ℝ,
      (∀ r, |w r| ≤ (r.divisors.card:ℝ)^J) →
      |weightedError (mods (level k) L) w B.loss| ≤ budget k A := by
  obtain ⟨C, hC, hw⟩ := divisor_envelope (J+1) (show (0 : ℝ) < 1/100 by norm_num)
  filter_upwards [polylog (show (85/100 : ℝ) + 1/100 < 1 by norm_num)
    (show 0 < 8*C by positivity) 2 A, log_radius_top.eventually_ge_atTop 1] with k hs hl L B w hb
  let S := mods (level k) L
  let H := radius k
  have hH : 0 < H := radius_pos k
  have hL : 1 ≤ Real.log H := hl
  let T := 2 * H ^ (85/100 : ℝ)
  let v := fun r : ℕ => w r * (r.divisors.card : ℝ)
  have hT : 0 ≤ T := by unfold T; positivity
  have hh (r : ℕ) (hr : r ∈ S) :
      |w r * B.loss r| ≤ T * (|v r| * (r.totient : ℝ)⁻¹) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (B.loss_point (mem_mods.mp hr).1.1.1)
      (abs_nonneg _)).trans_eq ?_
    unfold v
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r.divisors.card : (0 : ℝ) ≤ _)]
    change |w r| * (r.divisors.card * T * (r.totient : ℝ)⁻¹) = _
    ring
  have hs' : (∑ r ∈ S, |v r| * (r.totient : ℝ)⁻¹) ≤
      C * H ^ (1/100 : ℝ) * (2 * Real.log H)^2 := by
    refine (sum_mods_le (w := v) (by positivity : 0 ≤ C * H ^ (1/100 : ℝ)) (level_le k)
      (fun r hr => ?_)).trans ?_
    · have hr' := (mem_mods.mp hr).1.1
      refine le_trans ?_ (hw k r hr'.1 (hr'.2.trans (level_le k)))
      unfold v
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r.divisors.card : (0 : ℝ) ≤ _), pow_succ]
      exact mul_le_mul_of_nonneg_right (hb r) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by change 0 ≤ 1 + Real.log H; linarith) (by change 1 + Real.log H ≤ _; linarith) 2)
        (by positivity)
  unfold weightedError
  calc
    _ ≤ ∑ r ∈ S, |w r * B.loss r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S, T * (|v r| * (r.totient : ℝ)⁻¹) := sum_le_sum hh
    _ = T * (∑ r ∈ S, |v r| * (r.totient : ℝ)⁻¹) := (mul_sum ..).symm
    _ ≤ T * (C * H ^ (1/100 : ℝ) * (2 * Real.log H)^2) :=
      mul_le_mul_of_nonneg_left hs' hT
    _ = 8*C * H ^ ((85/100 : ℝ) + 1/100) * Real.log H ^ 2 := by
      rw [Real.rpow_add hH]
      unfold T
      ring
    _ ≤ _ := hs

end WuChen.Switch

end
