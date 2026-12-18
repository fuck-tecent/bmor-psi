import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part006
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part015
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part018
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part020
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part021

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open Filter

private theorem radius_replacement_scalar_eq (B₀ G₀ : ℝ) {k : ℕ} (hk : (0 : ℝ) < (k : ℝ)) :
    (64 * (primeRectangleRadius k : ℝ)) ^ 2 * (B₀ * (k : ℝ) ^ 2) ^ 5 * (G₀ / (k : ℝ) ^ 40) =
      (((64 * 4000 : ℝ) ^ 2 * B₀ ^ 5 * G₀) / (k : ℝ) ^ 2) * (4 : ℝ) ^ k := by
  let K := (64 * 4000 : ℝ) ^ 2 * B₀ ^ 5 * G₀
  have htwo : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    calc
      _ = (2 : ℝ) ^ (k * 2) := (pow_mul _ _ _).symm
      _ = (2 : ℝ) ^ (2 * k) := by rw [Nat.mul_comm k 2]
      _ = _ := by norm_num [pow_mul]
  have hcancel : (k : ℝ) ^ 38 / (k : ℝ) ^ 40 = 1 / (k : ℝ) ^ 2 := by
    apply (div_eq_div_iff (pow_ne_zero _ hk.ne') (pow_ne_zero _ hk.ne')).mpr
    rw [one_mul, ← pow_add]
  rw [primeRectangleRadius_cast]
  calc
    _ = K * ((k : ℝ) ^ 38 / (k : ℝ) ^ 40) * (4 : ℝ) ^ k := by
      simp only [mul_pow, htwo, K, div_eq_mul_inv]
      ring
    _ = _ := by rw [hcancel]; simp only [K, div_eq_mul_inv, one_mul]

theorem eventually_rectangle_replacement_scalar_le {p : ℕ → ℕ} {B₀ G₀ ε : ℝ}
    (hB₀ : 0 < B₀) (hG₀ : 0 < G₀) (hε : 0 < ε)
    (hp : ∀ᶠ k : ℕ in atTop, p k ≤ 64 * primeRectangleRadius k) :
    ∀ᶠ k : ℕ in atTop,
      (p k : ℝ) ^ 2 * (B₀ * (k : ℝ) ^ 2) ^ 5 * (G₀ / (k : ℝ) ^ 40) ≤ ε * (4 : ℝ) ^ k := by
  let K := (64 * 4000 : ℝ) ^ 2 * B₀ ^ 5 * G₀
  filter_upwards [hp, eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (K / ε)] with k hpk hk hlarge
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1
  have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hk1 hk0.le
  have hK : K / (k : ℝ) ^ 2 ≤ ε := by
    apply (div_le_iff₀ (pow_pos hk0 2)).mpr
    calc
      K ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hlarge
      _ = ε * (k : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hksq hε.le
  have hpk' : (p k : ℝ) ≤ 64 * (primeRectangleRadius k : ℝ) := by exact_mod_cast hpk
  have hB : 0 ≤ (B₀ * (k : ℝ) ^ 2) ^ 5 := pow_nonneg (mul_nonneg hB₀.le (sq_nonneg _)) _
  have hG : 0 ≤ G₀ / (k : ℝ) ^ 40 := div_nonneg hG₀.le (pow_nonneg hk0.le _)
  calc
    _ ≤ (64 * (primeRectangleRadius k : ℝ)) ^ 2 * (B₀ * (k : ℝ) ^ 2) ^ 5 * (G₀ / (k : ℝ) ^ 40) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hpk' 2) hB) hG
    _ = (K / (k : ℝ) ^ 2) * (4 : ℝ) ^ k := radius_replacement_scalar_eq B₀ G₀ hk0
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (by positivity)

end Jsp000881

end

section
namespace Jsp000881

open scoped BigOperators

def castRectanglePoint (p : ℕ) (nm : ℤ × ℤ) : ZMod p × ZMod p :=
  (nm.1, nm.2)

noncomputable def fieldRectangleMask (p : ℕ) (T : ℤ) (x : ZMod p × ZMod p) : ℂ :=
  sideMask p (rectangleFirstStart T) (rectangleFirstLength T) x.1 *
    sideMask p rectangleSecondStart (rectangleSecondLength T) x.2

noncomputable def rectangleMask (p : ℕ) (T : ℤ) (nm : ℤ × ℤ) : ℝ :=
  (sideMask p (rectangleFirstStart T) (rectangleFirstLength T) (nm.1 : ZMod p)).re *
    (sideMask p rectangleSecondStart (rectangleSecondLength T) (nm.2 : ZMod p)).re

theorem fieldRectangleMask_cast (p : ℕ) (T : ℤ) (nm : ℤ × ℤ) :
    fieldRectangleMask p T (castRectanglePoint p nm) = (rectangleMask p T nm : ℂ) := by
  unfold fieldRectangleMask rectangleMask castRectanglePoint
  rw [Complex.ofReal_mul, ← sideMask_eq_ofReal_re, ← sideMask_eq_ofReal_re]

theorem rectangleMask_bounds (p : ℕ) (T : ℤ) (nm : ℤ × ℤ) :
    0 ≤ rectangleMask p T nm ∧ rectangleMask p T nm ≤ 1 := by
  obtain ⟨ha, ha'⟩ := sideMask_re_bounds p (rectangleFirstStart T) (rectangleFirstLength T) ↑nm.1
  obtain ⟨hb, hb'⟩ := sideMask_re_bounds p rectangleSecondStart (rectangleSecondLength T) ↑nm.2
  exact ⟨mul_nonneg ha hb, mul_le_one₀ ha' hb hb'⟩

theorem rectangleMask_ge_quarter {p : ℕ} {T : ℤ} {nm : ℤ × ℤ}
    (hp₁ : sideMaskRadius (rectangleFirstLength T) < p)
    (hp₂ : sideMaskRadius (rectangleSecondLength T) < p)
    (ha : nm.1 ∈ interval (sideMaskCoreStart (rectangleFirstStart T) (rectangleFirstLength T))
      (sideMaskCoreLength (rectangleFirstLength T)))
    (hb : nm.2 ∈ interval (sideMaskCoreStart rectangleSecondStart (rectangleSecondLength T))
      (sideMaskCoreLength (rectangleSecondLength T))) :
    (1 : ℝ) / 4 ≤ rectangleMask p T nm := by
  have h₁ := sideMask_re_ge_half_of_mem_core hp₁ ha
  have h₂ := sideMask_re_ge_half_of_mem_core hp₂ hb
  have h := mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans h₁)
  simpa only [rectangleMask, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using h

theorem fieldRectangleMask_support {p : ℕ} {T : ℤ} (hT : 0 ≤ T)
    (ha : 1 ≤ rectangleFirstLength T) (hb : 1 ≤ rectangleSecondLength T)
    {x : ZMod p × ZMod p} (hx : fieldRectangleMask p T x ≠ 0) :
    ∃ nm ∈ latticeRectangle T, castRectanglePoint p nm = x := by
  have h₁ : sideMask p (rectangleFirstStart T) (rectangleFirstLength T) x.1 ≠ 0 := by
    intro h
    apply hx
    simp only [fieldRectangleMask, h, zero_mul]
  have h₂ : sideMask p rectangleSecondStart (rectangleSecondLength T) x.2 ≠ 0 := by
    intro h
    apply hx
    simp only [fieldRectangleMask, h, mul_zero]
  obtain ⟨a, ha', he₁⟩ := sideMask_support (s := rectangleFirstStart T) ha h₁
  obtain ⟨b, hb', he₂⟩ := sideMask_support (s := rectangleSecondStart) hb h₂
  refine ⟨(a, b), ?_, Prod.ext he₁.symm he₂.symm⟩
  rw [latticeRectangle_eq_intervals hT, Finset.product_eq_sprod]
  exact Finset.mem_product.mpr ⟨ha', hb'⟩

private theorem intCast_inj_of_abs_le {p : ℕ} {R a b : ℤ} (hp : 2 * R < (p : ℤ))
    (ha : |a| ≤ R) (hb : |b| ≤ R) (he : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_sub, he, sub_self])
  by_contra hab
  have hlarge := Int.le_abs_of_dvd (sub_ne_zero.mpr hab) hd
  have hsmall := (abs_sub a b).trans (add_le_add ha hb)
  omega

theorem castRectanglePoint_injOn {p : ℕ} {T R : ℤ} (hp : 2 * R < (p : ℤ))
    (hR : ∀ nm ∈ latticeRectangle T, |nm.1| ≤ R ∧ |nm.2| ≤ R) :
    Set.InjOn (castRectanglePoint p) (latticeRectangle T : Set (ℤ × ℤ)) := by
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := hR a ha
  obtain ⟨hb₁, hb₂⟩ := hR b hb
  exact Prod.ext (intCast_inj_of_abs_le hp ha₁ hb₁ (congrArg Prod.fst he))
    (intCast_inj_of_abs_le hp ha₂ hb₂ (congrArg Prod.snd he))

theorem fieldRectangle_sum {p : ℕ} [NeZero p] {T R : ℤ}
    (hT : 0 ≤ T) (ha : 1 ≤ rectangleFirstLength T) (hb : 1 ≤ rectangleSecondLength T)
    (hp : 2 * R < (p : ℤ)) (hR : ∀ nm ∈ latticeRectangle T, |nm.1| ≤ R ∧ |nm.2| ≤ R)
    (F : ZMod p × ZMod p → ℂ) :
    (∑ x, fieldRectangleMask p T x * F x) =
      ∑ nm ∈ latticeRectangle T, (rectangleMask p T nm : ℂ) * F (castRectanglePoint p nm) := by
  classical
  let U := (latticeRectangle T).image (castRectanglePoint p)
  symm
  calc
    _ = ∑ nm ∈ latticeRectangle T, fieldRectangleMask p T (castRectanglePoint p nm) *
        F (castRectanglePoint p nm) := by
      apply Finset.sum_congr rfl
      intro nm _
      rw [fieldRectangleMask_cast]
    _ = ∑ x ∈ U, fieldRectangleMask p T x * F x :=
      (Finset.sum_image (f := fun x => fieldRectangleMask p T x * F x)
        (castRectanglePoint_injOn hp hR)).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x hx hx'
      have hz : fieldRectangleMask p T x = 0 := by
        by_contra he
        obtain ⟨nm, hnm, he'⟩ := fieldRectangleMask_support hT ha hb he
        exact hx' (Finset.mem_image.mpr ⟨nm, hnm, he'⟩)
      rw [hz, zero_mul]

end Jsp000881

end

section
namespace PrimeUniformity

open scoped BigOperators

theorem harmonic_sum_pow_two_le (N : ℕ) :
    (∑ j ∈ Finset.range ((2 : ℕ) ^ N + 1), (1 : ℝ) / (j : ℝ)) ≤ (N : ℝ) + 1 := by
  induction N with
  | zero =>
    have htwo : Finset.range 2 = {0, 1} := by decide
    norm_num [htwo]
  | succ N ih =>
    let D : ℕ := (2 : ℕ) ^ N
    have hD : 0 < D := pow_pos (by decide : (0 : ℕ) < 2) _
    have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hlen : (2 : ℕ) ^ (N + 1) + 1 = (D + 1) + D := by
      dsimp only [D]
      rw [pow_succ]
      omega
    have htail : (∑ j ∈ Finset.range D, (1 : ℝ) / ((D + 1 + j : ℕ) : ℝ)) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ Finset.range D, (1 : ℝ) / (D : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact one_div_le_one_div_of_le hDr (by exact_mod_cast (show D ≤ D + 1 + j by omega))
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hDr.ne']
    change (∑ j ∈ Finset.range ((2 : ℕ) ^ (N + 1) + 1), (1 : ℝ) / (j : ℝ)) ≤
      ((N + 1 : ℕ) : ℝ) + 1
    rw [hlen, Finset.sum_range_add]
    calc
      _ ≤ ((N : ℝ) + 1) + 1 := add_le_add ih htail
      _ = _ := by simp only [Nat.cast_add, Nat.cast_one]

private theorem mem_cramerPrimeSet_iff {p Q : ℕ} :
    p ∈ cramerPrimeSet Q ↔ p ≤ Q ∧ p.Prime := by
  simp only [cramerPrimeSet, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private theorem cramerPrimeSet_one_eq_empty : cramerPrimeSet 1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hle, hprime⟩ := mem_cramerPrimeSet_iff.mp hp
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) (hprime.two_le.trans hle)

private theorem cramerPrimeSet_pow_succ (n : ℕ) :
    cramerPrimeSet ((2 : ℕ) ^ (n + 1)) =
      cramerPrimeSet ((2 : ℕ) ^ n) ∪ dyadicPrimeBlock n := by
  ext p
  by_cases hp : p.Prime
  · simp only [Finset.mem_union, mem_cramerPrimeSet_iff, mem_dyadicPrimeBlock, hp,
      and_true, pow_succ, mul_two, two_mul]
    constructor
    · intro h
      by_cases hmid : p ≤ (2 : ℕ) ^ n
      · exact Or.inl hmid
      · exact Or.inr ⟨lt_of_not_ge hmid, h⟩
    · rintro (h | h)
      · exact h.trans (Nat.le_add_right _ _)
      · exact h.2
  · simp [mem_cramerPrimeSet_iff, mem_dyadicPrimeBlock, hp]

private theorem cramerPrimeSet_disjoint_block (n : ℕ) :
    Disjoint (cramerPrimeSet ((2 : ℕ) ^ n)) (dyadicPrimeBlock n) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (not_lt_of_ge (mem_cramerPrimeSet_iff.mp hp).1) (mem_dyadicPrimeBlock.mp hq).1

private theorem sum_prime_reciprocals_pow_le (N : ℕ) :
    (∑ p ∈ cramerPrimeSet ((2 : ℕ) ^ N), (1 : ℝ) / (p : ℝ)) ≤
      1 / 2 + 2 * (∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ)) := by
  induction N with
  | zero => norm_num [cramerPrimeSet_one_eq_empty]
  | succ N ih =>
    rw [cramerPrimeSet_pow_succ, Finset.sum_union (cramerPrimeSet_disjoint_block N),
      Finset.sum_range_succ]
    by_cases hN : N = 0
    · subst N
      have hblock : dyadicPrimeBlock 0 = {2} := by decide
      norm_num [cramerPrimeSet_one_eq_empty, hblock]
    · have htail : (∑ p ∈ dyadicPrimeBlock N, (1 : ℝ) / (p : ℝ)) ≤
          2 * (1 / (N : ℝ)) := by
        calc
          _ ≤ 2 / (N : ℝ) := dyadicPrimeBlock_reciprocal_sum_le N (Nat.pos_of_ne_zero hN)
          _ = _ := by ring
      calc
        _ ≤ (1 / 2 + 2 * (∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ))) +
            2 * (1 / (N : ℝ)) := add_le_add ih htail
        _ = _ := by ring

theorem sum_cramerPrimeReciprocal_le_exp_index {Q N B : ℕ}
    (hQ : Q ≤ (2 : ℕ) ^ N) (hN : N ≤ (2 : ℕ) ^ B) :
    (∑ p ∈ cramerPrimeSet Q, (1 : ℝ) / (p : ℝ)) ≤ 1 / 2 + 2 * ((B : ℝ) + 1) := by
  have hsub : cramerPrimeSet Q ⊆ cramerPrimeSet ((2 : ℕ) ^ N) := by
    intro p hp
    obtain ⟨hle, hprime⟩ := mem_cramerPrimeSet_iff.mp hp
    exact mem_cramerPrimeSet_iff.mpr ⟨hle.trans hQ, hprime⟩
  have hsub' : Finset.range N ⊆ Finset.range ((2 : ℕ) ^ B + 1) := by
    intro n hn
    exact Finset.mem_range.mpr
      ((Finset.mem_range.mp hn).trans_le (hN.trans (Nat.le_succ _)))
  have hharm : (∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ)) ≤ (B : ℝ) + 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)).trans
      (harmonic_sum_pow_two_le B)
  calc
    _ ≤ ∑ p ∈ cramerPrimeSet ((2 : ℕ) ^ N), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / 2 + 2 * (∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ)) := sum_prime_reciprocals_pow_le N
    _ ≤ _ := by linarith only [hharm]

private theorem cramerLocalDenominator_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  exact sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith only [hp2]))

private theorem log_cramerLocalInv_le {p : ℕ} (hp : p.Prime) :
    Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp2]
  have hd := cramerLocalDenominator_pos hp
  calc
    _ ≤ (1 - 1 / (p : ℝ))⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
    _ = 1 / ((p : ℝ) - 1) := by field_simp [hp0.ne', hp1.ne', hd.ne'] <;> ring
    _ ≤ _ := (div_le_div_iff₀ hp1 hp0).mpr (by linarith only [hp2])

theorem cramerNormalization_positive (Q : ℕ) : 0 < cramerNormalization Q :=
  Finset.prod_pos fun _ hp => inv_pos.mpr (cramerLocalDenominator_pos (mem_cramerPrimeSet_iff.mp hp).2)

theorem cramerNormalization_le_exp_dyadic {Q N B : ℕ}
    (hQ : Q ≤ (2 : ℕ) ^ N) (hN : N ≤ (2 : ℕ) ^ B) :
    cramerNormalization Q ≤ Real.exp (5 + 4 * (B : ℝ)) := by
  have hlog : Real.log (cramerNormalization Q) ≤ 5 + 4 * (B : ℝ) := by
    unfold cramerNormalization
    rw [Real.log_prod (fun _ hp => (inv_pos.mpr
      (cramerLocalDenominator_pos (mem_cramerPrimeSet_iff.mp hp).2)).ne')]
    calc
      _ ≤ ∑ p ∈ cramerPrimeSet Q, (2 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum fun _ hp => log_cramerLocalInv_le (mem_cramerPrimeSet_iff.mp hp).2
      _ = 2 * (∑ p ∈ cramerPrimeSet Q, (1 : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum]
        simp only [div_eq_mul_inv, one_mul]
      _ ≤ _ := by linarith only [sum_cramerPrimeReciprocal_le_exp_index hQ hN]
  exact (Real.exp_log (cramerNormalization_positive Q)).symm.le.trans (Real.exp_le_exp.mpr hlog)

private theorem exp_four_le_two_pow_eight : Real.exp 4 ≤ (2 : ℝ) ^ 8 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  have hh : (4 : ℝ) ≤ ((8 : ℕ) : ℝ) * Real.log 2 := by
    norm_num at h ⊢
    linarith only [h]
  calc
    _ ≤ Real.exp (((8 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hh
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem cramerNormalization_le_poly_dyadic {Q N : ℕ} (hQ : Q ≤ (2 : ℕ) ^ N) :
    cramerNormalization Q ≤ Real.exp 5 * (2 * max (N : ℝ) 1) ^ 8 := by
  let M := max N 1
  let B := M.log2 + 1
  have hMge : 1 ≤ M := le_max_right _ _
  have hM : M ≠ 0 := (Nat.zero_lt_one.trans_le hMge).ne'
  have hN : N ≤ (2 : ℕ) ^ B := (le_max_left N 1).trans (Nat.lt_log2_self (n := M)).le
  have hB : (2 : ℕ) ^ B ≤ 2 * M := by
    calc
      _ = (2 : ℕ) ^ M.log2 * 2 := pow_succ _ _
      _ ≤ M * 2 := Nat.mul_le_mul_right _ (Nat.log2_self_le hM)
      _ = _ := Nat.mul_comm _ _
  have hBr : (2 : ℝ) ^ B ≤ 2 * (M : ℝ) := by exact_mod_cast hB
  have hMcast : (M : ℝ) = max (N : ℝ) 1 := by
    by_cases hz : N = 0
    · subst N
      norm_num [M]
    · have hpos : 1 ≤ N := Nat.pos_of_ne_zero hz
      have hpos' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
      simp only [M, max_eq_left hpos, max_eq_left hpos']
  calc
    _ ≤ Real.exp (5 + 4 * (B : ℝ)) := cramerNormalization_le_exp_dyadic hQ hN
    _ = Real.exp 5 * (Real.exp 4) ^ B := by
      rw [Real.exp_add, mul_comm (4 : ℝ) (B : ℝ), Real.exp_nat_mul]
    _ ≤ Real.exp 5 * ((2 : ℝ) ^ 8) ^ B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_four_le_two_pow_eight _)
        (Real.exp_pos _).le
    _ = Real.exp 5 * ((2 : ℝ) ^ B) ^ 8 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 8 B]
    _ ≤ Real.exp 5 * (2 * (M : ℝ)) ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBr _) (Real.exp_pos _).le
    _ = _ := by rw [hMcast]

theorem abs_cramerWeight_le_poly_dyadic {Q N : ℕ} (hQ : Q ≤ (2 : ℕ) ^ N) (n : ℤ) :
    |cramerWeight Q n| ≤ Real.exp 5 * (2 * max (N : ℝ) 1) ^ 8 := by
  unfold cramerWeight
  split
  · rw [abs_of_pos (cramerNormalization_positive Q)]
    exact cramerNormalization_le_poly_dyadic hQ
  · simp only [abs_zero]
    positivity

private theorem reciprocal_step_product (n : ℕ) :
    (∏ j ∈ Finset.range n, ((j : ℝ) + 2) / ((j : ℝ) + 1)) = (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn] <;> ring

theorem cramerNormalization_le_cutoff {Q : ℕ} (hQ : 1 ≤ Q) :
    cramerNormalization Q ≤ (Q : ℝ) := by
  classical
  let P := cramerPrimeSet Q
  let f := fun j : ℕ => ((j : ℝ) + 2) / ((j : ℝ) + 1)
  have hP (p : ℕ) (hp : p ∈ P) : 2 ≤ p ∧ p ≤ Q := by
    have hprime := (mem_cramerPrimeSet_iff.mp hp).2
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact ⟨hprime.two_le, Nat.lt_succ_iff.mp hlt⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 2) (P : Set ℕ) := by
    intro p hp q hq he
    have h₁ := (hP p hp).1
    have h₂ := (hP q hq).1
    change p - 2 = q - 2 at he
    omega
  have hsub : P.image (fun p => p - 2) ⊆ Finset.range (Q - 1) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have := hP p hp
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∏ p ∈ P, f (p - 2) := by
      unfold cramerNormalization
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast ((mem_cramerPrimeSet_iff.mp hp).2).pos
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := (hP p hp).1; omega)
      have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) :=
        sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by simpa using hp1))
      dsimp [f]
      rw [Nat.cast_sub (hP p hp).1]
      push_cast
      rw [sub_add_cancel, show (p : ℝ) - 2 + 1 = p - 1 by ring]
      have hne := (sub_pos.mpr hp1).ne'
      field_simp [hp0.ne', hpos.ne', hne] <;> ring
    _ = ∏ j ∈ P.image (fun p => p - 2), f j := by rw [Finset.prod_image hinj]
    _ ≤ ∏ j ∈ Finset.range (Q - 1), f j := by
      have hf (j : ℕ) : 1 ≤ f j := by
        dsimp [f]
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hone (s : Finset ℕ) : 1 ≤ ∏ j ∈ s, f j := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.prod_insert hj]
          exact one_le_mul_of_one_le_of_one_le (hf j) ih
      rw [← Finset.prod_sdiff hsub]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => zero_le_one.trans (hf j)) (hone _)
    _ = _ := by
      rw [show (∏ j ∈ Finset.range (Q - 1), f j) = ((Q - 1 : ℕ) : ℝ) + 1 from reciprocal_step_product _,
        Nat.cast_sub hQ, Nat.cast_one, sub_add_cancel]

end PrimeUniformity

end
