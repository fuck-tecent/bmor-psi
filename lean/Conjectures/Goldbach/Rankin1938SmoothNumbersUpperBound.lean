import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

theorem Conjectures.Goldbach.Rankin1938SmoothNumbersUpperBound : (letI := Classical.propDecidable;
∀ N y : ℕ, N ≥ 1 → y ≥ 2 → ∀ σ : ℝ, σ > 0 →
  ((((Finset.Icc 1 N).filter (fun n : ℕ => ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y)).card : ℝ)
    ≤ (N : ℝ) ^ σ * ∏ p ∈ (Finset.Icc 2 y).filter Nat.Prime,
        (1 - ((p : ℝ) ^ (-σ)))⁻¹)) := by
  intro N y _ _ σ hσ
  classical
  let P := Finset.Icc 2 y
  let T := (Finset.Icc 1 N).filter
    (fun n : ℕ => ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ y)
  let f := fun n : ℕ => (n : ℝ) ^ (-σ)
  have hpos (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow (p k : ℕ) : f (p ^ k) = (f p) ^ k := by
    dsimp [f]
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      mul_comm (k : ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have hp_lt {p : ℕ} (hp : p.Prime) : f p < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hσ)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := f) (by simp [f])
    (fun {m n} _ => by simp [f, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)])
    (fun {p} hp => by
      simpa only [hpow, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hpos p) _)] using
        summable_geometric_of_lt_one (hpos p) (hp_lt hp)) P).2
  have hT (n : ℕ) (hn : n ∈ T) : n ∈ Nat.factoredNumbers P := by
    apply Nat.mem_factoredNumbers'.2
    intro p hp hpn
    exact Finset.mem_Icc.mpr ⟨hp.two_le, (Finset.mem_filter.mp hn).2 p hp hpn⟩
  have hsum : ∑ n ∈ T, f n ≤ ∑' m : Nat.factoredNumbers P, f m := by
    let U := T.subtype (· ∈ Nat.factoredNumbers P)
    have hmap : U.map (Function.Embedding.subtype _) = T := Finset.subtype_map_of_mem hT
    calc
      ∑ n ∈ T, f n = ∑ m ∈ U, f m := by
        conv_lhs => rw [← hmap, Finset.sum_map]
        rfl
      _ ≤ _ := hs.summable.sum_le_tsum U (fun m _ => hpos m)
  have hgeom : (∑' m : Nat.factoredNumbers P, f m) =
      ∏ p ∈ P.filter Nat.Prime, (1 - f p)⁻¹ := by
    rw [hs.tsum_eq]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [hpow]
    exact tsum_geometric_of_lt_one (hpos p) (hp_lt (Finset.mem_filter.mp hp).2)
  have hfilter : @Finset.filter ℕ Nat.Prime (fun p => Classical.propDecidable _) P =
      P.filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter]
  rw [hfilter]
  change (T.card : ℝ) ≤ (N : ℝ) ^ σ * ∏ p ∈ P.filter Nat.Prime, (1 - f p)⁻¹
  calc
    (T.card : ℝ) = ∑ _n ∈ T, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ T, (N : ℝ) ^ σ * f n := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn₁)
      have hx := Real.rpow_pos_of_pos hnpos σ
      have hle := Real.rpow_le_rpow hnpos.le (show (n : ℝ) ≤ N by exact_mod_cast hnN) hσ.le
      change 1 ≤ (N : ℝ) ^ σ * (n : ℝ) ^ (-σ)
      rw [Real.rpow_neg hnpos.le]
      calc
        1 = (n : ℝ) ^ σ * ((n : ℝ) ^ σ)⁻¹ := (mul_inv_cancel₀ hx.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hx.le)
    _ = (N : ℝ) ^ σ * ∑ n ∈ T, f n := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.trans_eq hgeom) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
