import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagSetup
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagUStarHelpers

open Finset BigOperators

namespace BettinChandee

/-! Part 3b: Total Variation of Smooth Phase -/

private lemma tv_add_le {lo hi : ℕ} (f g : ℕ → ℝ) :
    ∑ x ∈ Finset.Ico lo hi, |(f x + g x) - (f (x + 1) + g (x + 1))| ≤
      (∑ x ∈ Finset.Ico lo hi, |f x - f (x + 1)|) +
      (∑ x ∈ Finset.Ico lo hi, |g x - g (x + 1)|) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have heq : (f x + g x) - (f (x + 1) + g (x + 1)) = (f x - f (x + 1)) + (g x - g (x + 1)) := by ring
  rw [heq]; exact abs_add_le _ _

private lemma tv_sub_le {lo hi : ℕ} (f g : ℕ → ℝ) :
    ∑ x ∈ Finset.Ico lo hi, |(f x - g x) - (f (x + 1) - g (x + 1))| ≤
      (∑ x ∈ Finset.Ico lo hi, |f x - f (x + 1)|) +
      (∑ x ∈ Finset.Ico lo hi, |g x - g (x + 1)|) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have heq : (f x - g x) - (f (x + 1) - g (x + 1)) = (f x - f (x + 1)) - (g x - g (x + 1)) := by ring
  rw [heq]; exact abs_sub _ _

private lemma tv_inv_nat_le {lo hi : ℕ} (hlo : 1 ≤ lo) (hle : lo ≤ hi) :
    ∑ x ∈ Finset.Ico lo hi, |(1 : ℝ) / (x : ℝ) - (1 : ℝ) / ((x + 1 : ℕ) : ℝ)| ≤
      1 / (lo : ℝ) := by
  have hanti : ∀ x ∈ Finset.Ico lo hi, (1 : ℝ) / ((x + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (x : ℝ) := by
    intro x hx
    have hx1 : 1 ≤ x := by have := (Finset.mem_Ico.mp hx).1; omega
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    exact div_le_div_of_nonneg_left zero_le_one hxpos (by push_cast; linarith)
  rw [total_variation_antitone_le hle (fun x => (1 : ℝ) / (x : ℝ)) hanti]
  have hnn : 0 ≤ (1 : ℝ) / (hi : ℝ) := by positivity
  linarith only [hnn]

private lemma tv_inv_mReal_le {M : ℝ} {n₁' ℓ₁ ℓ₂ lo hi : ℕ} {d : ℤ}
    (hM : 0 < M) (hd : d ≠ 0) (hle : lo ≤ hi)
    (hm_lo : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal ℓ₁ ℓ₂ n₁' d x) :
    ∑ x ∈ Finset.Ico lo hi,
      |(1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x - (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d (x + 1)| ≤ 2 / M := by
  have hM2_pos : 0 < M / 2 := by positivity
  have hl2_nn : (0 : ℝ) ≤ (ℓ₂ : ℝ) := Nat.cast_nonneg _
  have hpos_x : ∀ x ∈ Finset.Icc lo hi, 0 < mReal ℓ₁ ℓ₂ n₁' d x := fun x hx =>
    lt_trans hM2_pos (hm_lo x hx)
  have hinv_le : ∀ x ∈ Finset.Icc lo hi, (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x ≤ 2 / M := fun x hx => by
    have h := div_le_div_of_nonneg_left zero_le_one hM2_pos (hm_lo x hx).le
    calc (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x ≤ 1 / (M / 2) := h
      _ = 2 / M := by ring
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · have hdR : (d : ℝ) < 0 := by exact_mod_cast hdneg
    have hanti : ∀ x ∈ Finset.Ico lo hi,
        (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d (x + 1) ≤ (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x := by
      intro x hx
      have hx_mem : x ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp hx).1, by have := (Finset.mem_Ico.mp hx).2; omega⟩
      have hle_m : mReal ℓ₁ ℓ₂ n₁' d x ≤ mReal ℓ₁ ℓ₂ n₁' d (x + 1) := by
        unfold mReal
        rw [div_eq_mul_inv, div_eq_mul_inv]
        apply mul_le_mul_of_nonpos_right _ (inv_nonpos.mpr hdR.le)
        push_cast; nlinarith only [hl2_nn]
      exact div_le_div_of_nonneg_left zero_le_one (hpos_x x hx_mem) hle_m
    rw [total_variation_antitone_le hle (fun x => (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x) hanti]
    have h1 := hinv_le lo (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)
    have h2 : 0 ≤ (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d hi :=
      div_nonneg zero_le_one (hpos_x hi (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩)).le
    linarith only [h1, h2]
  · have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hmono : ∀ x ∈ Finset.Ico lo hi,
        (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x ≤ (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d (x + 1) := by
      intro x hx
      have hx1_mem : x + 1 ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Ico.mp hx).1; omega, (Finset.mem_Ico.mp hx).2⟩
      have hle_m : mReal ℓ₁ ℓ₂ n₁' d (x + 1) ≤ mReal ℓ₁ ℓ₂ n₁' d x := by
        unfold mReal
        apply div_le_div_of_nonneg_right _ hdR.le
        push_cast; nlinarith only [hl2_nn]
      exact div_le_div_of_nonneg_left zero_le_one (hpos_x (x + 1) hx1_mem) hle_m
    rw [total_variation_monotone_le hle (fun x => (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x) hmono]
    have h1 := hinv_le hi (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩)
    have h2 : 0 ≤ (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d lo :=
      div_nonneg zero_le_one (hpos_x lo (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)).le
    linarith only [h1, h2]

private lemma tv_inv_mReal_mul_nat_le {M N : ℝ} {n₁' ℓ₁ ℓ₂ lo hi : ℕ} {d : ℤ}
    (hM : 0 < M) (hN : 0 < N) (hd : d ≠ 0) (hle : lo ≤ hi)
    (hlo_dy : lo ∈ dyadic N)
    (hm_lo : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal ℓ₁ ℓ₂ n₁' d x) :
    ∑ x ∈ Finset.Ico lo hi,
      |(1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d x * (x : ℝ)) -
       (1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d (x + 1) * ((x + 1 : ℕ) : ℝ))| ≤ 8 / (M * N) := by
  set u : ℕ → ℝ := fun x => (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x
  set v : ℕ → ℝ := fun x => (1 : ℝ) / (x : ℝ)
  have hM2 : 0 < M / 2 := by positivity
  have hN2 : 0 < N / 2 := by positivity
  have hlo_gt : N / 2 < (lo : ℝ) := dyadic_gt_half hlo_dy
  have hlo_pos : 1 ≤ lo := dyadic_pos hlo_dy
  have hstep : ∀ x ∈ Finset.Ico lo hi,
      |(1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d x * (x : ℝ)) -
       (1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d (x + 1) * ((x + 1 : ℕ) : ℝ))| ≤
      |u x - u (x + 1)| * (2 / N) + (2 / M) * |v x - v (x + 1)| := by
    intro x hx
    have hx_lo : lo ≤ x := (Finset.mem_Ico.mp hx).1
    have hx1_hi : x + 1 ≤ hi := (Finset.mem_Ico.mp hx).2
    have hprod_eq : ∀ y : ℕ, (1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d y * (y : ℝ)) = u y * v y := fun y => by
      dsimp only [u, v]; ring
    rw [hprod_eq x, hprod_eq (x + 1)]
    have hsplit : u x * v x - u (x + 1) * v (x + 1) =
        (u x - u (x + 1)) * v x + u (x + 1) * (v x - v (x + 1)) := by ring
    rw [hsplit]
    have hv_pos : 0 < v x := by
      dsimp only [v]
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      positivity
    have hv_le : v x ≤ 2 / N := by
      dsimp only [v]
      have hxgt : N / 2 < (x : ℝ) := lt_of_lt_of_le hlo_gt (by exact_mod_cast hx_lo)
      have := div_le_div_of_nonneg_left zero_le_one hN2 hxgt.le
      calc (1 : ℝ) / (x : ℝ) ≤ 1 / (N / 2) := this
        _ = 2 / N := by ring
    have hu1_pos : 0 < u (x + 1) := by
      dsimp only [u]
      have hgt := hm_lo (x + 1) (Finset.mem_Icc.mpr ⟨by omega, hx1_hi⟩)
      have : 0 < mReal ℓ₁ ℓ₂ n₁' d (x + 1) := lt_trans hM2 hgt
      positivity
    have hu1_le : u (x + 1) ≤ 2 / M := by
      dsimp only [u]
      have hgt := hm_lo (x + 1) (Finset.mem_Icc.mpr ⟨by omega, hx1_hi⟩)
      have := div_le_div_of_nonneg_left zero_le_one hM2 hgt.le
      calc (1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d (x + 1) ≤ 1 / (M / 2) := this
        _ = 2 / M := by ring
    calc |(u x - u (x + 1)) * v x + u (x + 1) * (v x - v (x + 1))|
        ≤ |(u x - u (x + 1)) * v x| + |u (x + 1) * (v x - v (x + 1))| := abs_add_le _ _
      _ = |u x - u (x + 1)| * v x + u (x + 1) * |v x - v (x + 1)| := by
            rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos hu1_pos]
      _ ≤ |u x - u (x + 1)| * (2 / N) + (2 / M) * |v x - v (x + 1)| :=
            (add_le_add (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hu1_le (abs_nonneg _)))
  have hv_tot : ∑ x ∈ Finset.Ico lo hi, |v x - v (x + 1)| ≤ 2 / N := by
    have h1 := tv_inv_nat_le hlo_pos hle
    have h2 : 1 / (lo : ℝ) ≤ 2 / N := by
      have := div_le_div_of_nonneg_left zero_le_one hN2 hlo_gt.le
      calc 1 / (lo : ℝ) ≤ 1 / (N / 2) := this
        _ = 2 / N := by ring
    exact h1.trans h2
  have hu_tot : ∑ x ∈ Finset.Ico lo hi, |u x - u (x + 1)| ≤ 2 / M :=
    tv_inv_mReal_le hM hd hle hm_lo
  calc _ ≤ ∑ x ∈ Finset.Ico lo hi, (|u x - u (x + 1)| * (2 / N) + (2 / M) * |v x - v (x + 1)|) :=
          Finset.sum_le_sum hstep
    _ = (∑ x ∈ Finset.Ico lo hi, |u x - u (x + 1)|) * (2 / N) +
        (2 / M) * (∑ x ∈ Finset.Ico lo hi, |v x - v (x + 1)|) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (2 / M) * (2 / N) + (2 / M) * (2 / N) :=
          (add_le_add (mul_le_mul_of_nonneg_right hu_tot (by positivity))
            (mul_le_mul_of_nonneg_left hv_tot (by positivity)))
    _ = 8 / (M * N) := by ring

private lemma total_variation_ustar_le
    {b L n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ lo hi : ℕ} {M N A lam : ℝ} {Lset : Finset ℕ} {d d' ϑ : ℤ}
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hAmp : IsAmpSet L Lset)
    (hℓ1 : ℓ₁ ∈ Lset) (hℓ1' : ℓ₁' ∈ Lset)
    (hd : d ∈ dRange (dMax L M N)) (hd' : d' ∈ dRange (dMax L M N))
    (hn₁ : n₁' ∈ dyadic N) (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A)
    (hle : lo ≤ hi) (hlo_dy : lo ∈ dyadic N)
    (hm_lo : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal ℓ₁ ℓ₂ n₁' d x)
    (hm'_lo : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal ℓ₁' ℓ₂' n₁' d' x) :
    ∑ x ∈ Finset.Ico lo hi,
      |phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam x -
       phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam (x + 1)| ≤
    48 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hAmp.1
  have hd_ne : d ≠ 0 := (Finset.mem_filter.mp hd).2
  have hd'_ne : d' ≠ 0 := (Finset.mem_filter.mp hd').2
  have hn1_gt : N / 2 < (n₁' : ℝ) := dyadic_gt_half hn₁
  have hlo_gt : N / 2 < (lo : ℝ) := dyadic_gt_half hlo_dy
  have hlo_pos : 1 ≤ lo := dyadic_pos hlo_dy
  have ha1_le : (a₁ : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₁
  have ha1'_le : (a₁' : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₁'
  have ha2_le : (a₂ : ℝ) ≤ A := dyadic_le (by linarith only [hA_ge1]) ha₂
  set f0 : ℕ → ℝ := fun x =>
    -((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ))) /
      ((b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ) * (x : ℝ))
  set f1 : ℕ → ℝ := fun x => lam * ((ϑ : ℝ) * (a₁ : ℝ)) / (mReal ℓ₁ ℓ₂ n₁' d x * ((b : ℝ) * (n₁' : ℝ)))
  set f2 : ℕ → ℝ := fun x => lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (mReal ℓ₁ ℓ₂ n₁' d x * ((b : ℝ) * (x : ℝ)))
  set f3 : ℕ → ℝ := fun x => lam * ((ϑ : ℝ) * (a₁' : ℝ)) / (mReal ℓ₁' ℓ₂' n₁' d' x * ((b : ℝ) * (n₁' : ℝ)))
  set f4 : ℕ → ℝ := fun x => lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (mReal ℓ₁' ℓ₂' n₁' d' x * ((b : ℝ) * (x : ℝ)))
  have hsplit_all :
      ∑ x ∈ Finset.Ico lo hi,
        |phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam x -
         phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam (x + 1)| ≤
      (∑ x ∈ Finset.Ico lo hi, |f0 x - f0 (x + 1)|) +
      (∑ x ∈ Finset.Ico lo hi, |f1 x - f1 (x + 1)|) +
      (∑ x ∈ Finset.Ico lo hi, |f2 x - f2 (x + 1)|) +
      (∑ x ∈ Finset.Ico lo hi, |f3 x - f3 (x + 1)|) +
      (∑ x ∈ Finset.Ico lo hi, |f4 x - f4 (x + 1)|) := by
    have hphi : ∀ x, phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam x =
        (((f0 x + f1 x) - f2 x) - f3 x) + f4 x := fun _ => rfl
    simp_rw [hphi]
    have t1 := tv_add_le (lo := lo) (hi := hi) (fun x => ((f0 x + f1 x) - f2 x) - f3 x) f4
    have t2 := tv_sub_le (lo := lo) (hi := hi) (fun x => (f0 x + f1 x) - f2 x) f3
    have t3 := tv_sub_le (lo := lo) (hi := hi) (fun x => f0 x + f1 x) f2
    have t4 := tv_add_le (lo := lo) (hi := hi) f0 f1
    linarith only [t1, t2, t3, t4]
  have hscale_tv : ∀ (K : ℝ) (g : ℕ → ℝ),
      (∑ x ∈ Finset.Ico lo hi, |K * g x - K * g (x + 1)|) =
        |K| * ∑ x ∈ Finset.Ico lo hi, |g x - g (x + 1)| := fun K g => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [← mul_sub, abs_mul]
  have hb0 : ∑ x ∈ Finset.Ico lo hi, |f0 x - f0 (x + 1)| ≤
      24 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by
    set K0 : ℝ := -((ϑ : ℝ) * (a₂ : ℝ) * ((d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ))) /
      ((b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ))
    have hf0 : ∀ x, f0 x = K0 * ((1 : ℝ) / (x : ℝ)) := fun x => by dsimp only [f0, K0]; ring
    simp_rw [hf0]; rw [hscale_tv]
    have hK0_le : |K0| ≤ (12 * |(ϑ : ℝ)| * A) / ((b : ℝ) * M) := by
      have hl1_lo : (L : ℝ) ≤ (ℓ₁ : ℝ) := by exact_mod_cast (hAmp.2 ℓ₁ hℓ1).1
      have hl1'_lo : (L : ℝ) ≤ (ℓ₁' : ℝ) := by exact_mod_cast (hAmp.2 ℓ₁' hℓ1').1
      have hl1_pos : (0 : ℝ) < (ℓ₁ : ℝ) := lt_of_lt_of_le hL_pos hl1_lo
      have hl1'_pos : (0 : ℝ) < (ℓ₁' : ℝ) := lt_of_lt_of_le hL_pos hl1'_lo
      have hd_le : |(d : ℝ)| ≤ 3 * (L : ℝ) * N / M := by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have habs : (d.natAbs : ℕ) ≤ dMax L M N := by omega
        have h1 : |(d : ℝ)| = (d.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]
        exact (by exact_mod_cast habs : (d.natAbs : ℝ) ≤ (dMax L M N : ℝ)).trans (Nat.floor_le (by positivity))
      have hd'_le : |(d' : ℝ)| ≤ 3 * (L : ℝ) * N / M := by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1
        have habs : (d'.natAbs : ℕ) ≤ dMax L M N := by omega
        have h1 : |(d' : ℝ)| = (d'.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]
        exact (by exact_mod_cast habs : (d'.natAbs : ℝ) ≤ (dMax L M N : ℝ)).trans (Nat.floor_le (by positivity))
      have hratio : |(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)| / ((ℓ₁ : ℝ) * (ℓ₁' : ℝ)) ≤ 6 * N / M := by
        have htri : |(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)| ≤
            |(d : ℝ)| * (ℓ₁' : ℝ) + |(d' : ℝ)| * (ℓ₁ : ℝ) := by
          calc |(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)|
              ≤ |(d : ℝ) * (ℓ₁' : ℝ)| + |(d' : ℝ) * (ℓ₁ : ℝ)| := abs_sub _ _
            _ = |(d : ℝ)| * (ℓ₁' : ℝ) + |(d' : ℝ)| * (ℓ₁ : ℝ) := by
                  rw [abs_mul, abs_mul, abs_of_pos hl1'_pos, abs_of_pos hl1_pos]
        have hdiv1 : |(d : ℝ)| / (ℓ₁ : ℝ) ≤ 3 * N / M := by
          calc |(d : ℝ)| / (ℓ₁ : ℝ) ≤ (3 * (L : ℝ) * N / M) / (L : ℝ) :=
                div_le_div₀ (by positivity) hd_le hL_pos hl1_lo
            _ = 3 * N / M := by field_simp [hL_pos.ne']
        have hdiv2 : |(d' : ℝ)| / (ℓ₁' : ℝ) ≤ 3 * N / M := by
          calc |(d' : ℝ)| / (ℓ₁' : ℝ) ≤ (3 * (L : ℝ) * N / M) / (L : ℝ) :=
                div_le_div₀ (by positivity) hd'_le hL_pos hl1'_lo
            _ = 3 * N / M := by field_simp [hL_pos.ne']
        have hsplit_r : (|(d : ℝ)| * (ℓ₁' : ℝ) + |(d' : ℝ)| * (ℓ₁ : ℝ)) / ((ℓ₁ : ℝ) * (ℓ₁' : ℝ)) =
            |(d : ℝ)| / (ℓ₁ : ℝ) + |(d' : ℝ)| / (ℓ₁' : ℝ) := by field_simp [hl1_pos.ne', hl1'_pos.ne']
        calc |(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)| / ((ℓ₁ : ℝ) * (ℓ₁' : ℝ))
            ≤ (|(d : ℝ)| * (ℓ₁' : ℝ) + |(d' : ℝ)| * (ℓ₁ : ℝ)) / ((ℓ₁ : ℝ) * (ℓ₁' : ℝ)) :=
              div_le_div_of_nonneg_right htri (by positivity)
          _ = |(d : ℝ)| / (ℓ₁ : ℝ) + |(d' : ℝ)| / (ℓ₁' : ℝ) := hsplit_r
          _ ≤ 3 * N / M + 3 * N / M := add_le_add hdiv1 hdiv2
          _ = 6 * N / M := by ring
      have hn1_pos : (0 : ℝ) < (n₁' : ℝ) := lt_trans (by positivity) hn1_gt
      have ha2_abs : |(a₂ : ℝ)| = (a₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg a₂)
      have hK0_rw : |K0| = (|(ϑ : ℝ)| * (a₂ : ℝ)) / ((b : ℝ) * (n₁' : ℝ)) *
          (|(d : ℝ) * (ℓ₁' : ℝ) - (d' : ℝ) * (ℓ₁ : ℝ)| / ((ℓ₁ : ℝ) * (ℓ₁' : ℝ))) := by
        dsimp only [K0]
        rw [abs_div, abs_neg, abs_mul, abs_mul, ha2_abs,
          abs_of_pos (by positivity : 0 < (b : ℝ) * (ℓ₁ : ℝ) * (ℓ₁' : ℝ) * (n₁' : ℝ))]
        ring
      rw [hK0_rw]
      have hfac1 : (|(ϑ : ℝ)| * (a₂ : ℝ)) / ((b : ℝ) * (n₁' : ℝ)) ≤
          (|(ϑ : ℝ)| * A) / ((b : ℝ) * (N / 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha2_le (abs_nonneg _))
          (by positivity) (mul_le_mul_of_nonneg_left hn1_gt.le hb_pos.le)
      calc _ ≤ ((|(ϑ : ℝ)| * A) / ((b : ℝ) * (N / 2))) * (6 * N / M) :=
            mul_le_mul hfac1 hratio (by positivity) (by positivity)
        _ = (12 * |(ϑ : ℝ)| * A) / ((b : ℝ) * M) := by field_simp [hN_pos.ne', hb_pos.ne', hM_pos.ne']; ring
    have hlo_inv : 1 / (lo : ℝ) ≤ 2 / N := by
      have := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < N / 2) hlo_gt.le
      calc 1 / (lo : ℝ) ≤ 1 / (N / 2) := this
        _ = 2 / N := by ring
    calc |K0| * ∑ x ∈ Finset.Ico lo hi, |(1 : ℝ) / (x : ℝ) - (1 : ℝ) / ((x + 1 : ℕ) : ℝ)|
        ≤ ((12 * |(ϑ : ℝ)| * A) / ((b : ℝ) * M)) * (2 / N) :=
          mul_le_mul hK0_le ((tv_inv_nat_le hlo_pos hle).trans hlo_inv)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = 24 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by ring
  have hbn1_inv : ∀ a : ℕ, (a : ℝ) ≤ A →
      |lam * ((ϑ : ℝ) * (a : ℝ)) / ((b : ℝ) * (n₁' : ℝ))| * (2 / M) ≤
      4 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by
    intro a ha_le
    have hbn1_pos : 0 < (b : ℝ) * (n₁' : ℝ) := mul_pos hb_pos (lt_trans (by positivity) hn1_gt)
    have ha_abs : |(a : ℝ)| = (a : ℝ) := abs_of_nonneg (Nat.cast_nonneg a)
    have hnum : |lam * ((ϑ : ℝ) * (a : ℝ))| ≤ |(ϑ : ℝ)| * A := by
      rw [abs_mul, abs_mul, ha_abs]
      calc |lam| * (|(ϑ : ℝ)| * (a : ℝ)) ≤ 1 * (|(ϑ : ℝ)| * A) :=
            mul_le_mul hlam (mul_le_mul_of_nonneg_left ha_le (abs_nonneg _)) (by positivity) zero_le_one
        _ = |(ϑ : ℝ)| * A := one_mul _
    rw [abs_div, abs_of_pos hbn1_pos]
    have h1 : |lam * ((ϑ : ℝ) * (a : ℝ))| / ((b : ℝ) * (n₁' : ℝ)) ≤
        (|(ϑ : ℝ)| * A) / ((b : ℝ) * (N / 2)) :=
      div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hn1_gt.le hb_pos.le)
    calc _ ≤ ((|(ϑ : ℝ)| * A) / ((b : ℝ) * (N / 2))) * (2 / M) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 4 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by ring
  have hb1 : ∑ x ∈ Finset.Ico lo hi, |f1 x - f1 (x + 1)| ≤ 4 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by
    set K1 : ℝ := lam * ((ϑ : ℝ) * (a₁ : ℝ)) / ((b : ℝ) * (n₁' : ℝ))
    have hf1 : ∀ x, f1 x = K1 * ((1 : ℝ) / mReal ℓ₁ ℓ₂ n₁' d x) := fun x => by dsimp only [f1, K1]; ring
    simp_rw [hf1]; rw [hscale_tv]
    exact (mul_le_mul_of_nonneg_left (tv_inv_mReal_le hM_pos hd_ne hle hm_lo) (abs_nonneg _)).trans
      (hbn1_inv a₁ ha1_le)
  have hb3 : ∑ x ∈ Finset.Ico lo hi, |f3 x - f3 (x + 1)| ≤ 4 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by
    set K3 : ℝ := lam * ((ϑ : ℝ) * (a₁' : ℝ)) / ((b : ℝ) * (n₁' : ℝ))
    have hf3 : ∀ x, f3 x = K3 * ((1 : ℝ) / mReal ℓ₁' ℓ₂' n₁' d' x) := fun x => by dsimp only [f3, K3]; ring
    simp_rw [hf3]; rw [hscale_tv]
    exact (mul_le_mul_of_nonneg_left (tv_inv_mReal_le hM_pos hd'_ne hle hm'_lo) (abs_nonneg _)).trans
      (hbn1_inv a₁' ha1'_le)
  have hK24 : |lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (b : ℝ)| ≤ (|(ϑ : ℝ)| * A) / (b : ℝ) := by
    have ha2_abs : |(a₂ : ℝ)| = (a₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg a₂)
    rw [abs_div, abs_of_pos hb_pos, abs_mul, abs_mul, ha2_abs]
    refine div_le_div_of_nonneg_right ?_ hb_pos.le
    calc |lam| * (|(ϑ : ℝ)| * (a₂ : ℝ)) ≤ 1 * (|(ϑ : ℝ)| * A) :=
          mul_le_mul hlam (mul_le_mul_of_nonneg_left ha2_le (abs_nonneg _)) (by positivity) zero_le_one
      _ = |(ϑ : ℝ)| * A := one_mul _
  have hb2 : ∑ x ∈ Finset.Ico lo hi, |f2 x - f2 (x + 1)| ≤ 8 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by
    set K2 : ℝ := lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (b : ℝ)
    have hf2 : ∀ x, f2 x = K2 * ((1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d x * (x : ℝ))) := fun x => by dsimp only [f2, K2]; ring
    simp_rw [hf2]; rw [hscale_tv]
    calc |K2| * ∑ x ∈ Finset.Ico lo hi,
            |(1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d x * (x : ℝ)) -
             (1 : ℝ) / (mReal ℓ₁ ℓ₂ n₁' d (x + 1) * ((x + 1 : ℕ) : ℝ))|
        ≤ ((|(ϑ : ℝ)| * A) / (b : ℝ)) * (8 / (M * N)) :=
          mul_le_mul hK24 (tv_inv_mReal_mul_nat_le hM_pos hN_pos hd_ne hle hlo_dy hm_lo)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = 8 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by ring
  have hb4 : ∑ x ∈ Finset.Ico lo hi, |f4 x - f4 (x + 1)| ≤ 8 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by
    set K4 : ℝ := lam * ((ϑ : ℝ) * (a₂ : ℝ)) / (b : ℝ)
    have hf4 : ∀ x, f4 x = K4 * ((1 : ℝ) / (mReal ℓ₁' ℓ₂' n₁' d' x * (x : ℝ))) := fun x => by dsimp only [f4, K4]; ring
    simp_rw [hf4]; rw [hscale_tv]
    calc |K4| * ∑ x ∈ Finset.Ico lo hi,
            |(1 : ℝ) / (mReal ℓ₁' ℓ₂' n₁' d' x * (x : ℝ)) -
             (1 : ℝ) / (mReal ℓ₁' ℓ₂' n₁' d' (x + 1) * ((x + 1 : ℕ) : ℝ))|
        ≤ ((|(ϑ : ℝ)| * A) / (b : ℝ)) * (8 / (M * N)) :=
          mul_le_mul hK24 (tv_inv_mReal_mul_nat_le hM_pos hN_pos hd'_ne hle hlo_dy hm'_lo)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = 8 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by ring
  have hsum48 :
      24 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) + 4 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) +
      8 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) + 4 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) +
      8 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) = 48 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by ring
  linarith only [hsplit_all, hb0, hb1, hb2, hb3, hb4, hsum48]

/-! Part 4: Inner `n₂'` Kloosterman Bound -/

private lemma log_add_one_le_rpow_ustar {ε' x : ℝ} (hε' : 0 < ε') (hx : 1 ≤ x) :
    Real.log x + 1 ≤ (1 + 1 / ε') * x ^ ε' := by
  have hxpos : 0 < x := by linarith only [hx]
  have hrpow_pos : 0 < x ^ ε' := Real.rpow_pos_of_pos hxpos ε'
  have hrpow_ge1 : 1 ≤ x ^ ε' := Real.one_le_rpow hx hε'.le
  have hlog : Real.log (x ^ ε') ≤ x ^ ε' - 1 := Real.log_le_sub_one_of_pos hrpow_pos
  rw [Real.log_rpow hxpos] at hlog
  have hlogx : Real.log x ≤ x ^ ε' / ε' := by rw [le_div_iff₀ hε']; linarith only [hlog]
  have hcalc : (1 + 1 / ε') * x ^ ε' = x ^ ε' + x ^ ε' / ε' := by ring
  linarith only [hlogx, hrpow_ge1, hcalc]

private lemma gcd_mul_right_le (a b c : ℕ) (hb : 1 ≤ b) :
    Nat.gcd a (b * c) ≤ b * Nat.gcd a c := by
  have h1 : Nat.gcd a (b * c) ∣ b * Nat.gcd a c := by
    have hd : Nat.gcd a (b * c) ∣ Nat.gcd (b * a) (b * c) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left a (b * c)).trans (dvd_mul_left a b)) (Nat.gcd_dvd_right a (b * c))
    rwa [Nat.gcd_mul_left] at hd
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp; exact Nat.le_mul_of_pos_left a hb
  · exact Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_right a hc)) h1

private lemma n2ValidSet_filter_eq_Icc
    {b η L : ℕ} {M N : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂'₀ c ℓ₁ ℓ₂ ℓ₁' ℓ₂' lo hi r : ℕ} {d d' v_r : ℤ}
    (hM : 1 ≤ M) (hAmp : IsAmpSet L Lset)
    (hc : c ∈ cSet b 1 1)
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hn₂'₀ : n₂'₀ ∈ n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d'))
    (hS_Icc_eq : n2IntervalSet M N n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' = Finset.Icc lo hi)
    (hv_r : ∀ x : ℕ, ((x : ℤ) ≡ v_r [ZMOD ((b * Nat.lcm d.natAbs d'.natAbs * η * uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' : ℕ) : ℤ)]) ↔
      ((x : ℤ) ≡ (n₂'₀ : ℤ) [ZMOD ((b * Nat.lcm d.natAbs d'.natAbs * η : ℕ) : ℤ)] ∧
       x % uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂' = r)) :
    let g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let k_U := b * Nat.lcm d.natAbs d'.natAbs * η * g
    let γ_U := P₁ * n₁'
    let δ_U := b * (ℓ₂ * ℓ₂')
    (n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')).filter (fun x : ℕ => x % g = r) =
      (Finset.Icc lo hi).filter (fun x : ℕ => (x : ℤ) ≡ v_r [ZMOD (k_U : ℤ)] ∧ Nat.Coprime x (γ_U * δ_U)) := by
  dsimp only
  obtain ⟨hn₂'₀_set, hu₀, hu'₀⟩ := Finset.mem_filter.mp hn₂'₀
  obtain ⟨hℓ1, hℓ2, hd_mem, _, _, _, _, hcop_u₀, hc12, hv₀⟩ := mem_innerSet_iff_ustar.mp hu₀
  obtain ⟨hℓ1', hℓ2', hd'_mem, _, _, _, _, hcop_u'₀, hc12', hv'₀⟩ := mem_innerSet_iff_ustar.mp hu'₀
  have hc_cop : Nat.Coprime c (b * 1 * 1) := (Finset.mem_filter.mp hc).2
  have hup := uCase_props hAmp hℓ1 hℓ2 hℓ1' hℓ2' hc12 hc12' hnc
  set g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₂ := uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set k₀ := b * Nat.lcm d.natAbs d'.natAbs * η
  set k_U := k₀ * g
  set γ_U := P₁ * n₁'
  set δ_U := b * (ℓ₂ * ℓ₂')
  have hl11'_eq : ℓ₁ * ℓ₁' = g * P₁ := hup.2.2.2.1
  have hl22'_eq : ℓ₂ * ℓ₂' = g * P₂ := hup.2.2.2.2.1
  have hP1_dvd : P₁ ∣ ℓ₁ * ℓ₁' := hup.2.2.2.2.2.2.2.1
  have hcmd0 := coprime_md_of_innerSet_one hn₂'₀_set hu₀
  have hcmd'0 := coprime_md_of_innerSet_one hn₂'₀_set hu'₀
  have hcop_l2_b : Nat.Coprime ℓ₂ b :=
    (hcop_u₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)
  have hcop_l2'_b : Nat.Coprime ℓ₂' b :=
    (hcop_u'₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).coprime_dvd_left (dvd_mul_left ℓ₂' ℓ₁')
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx_S, hmod_g⟩
    obtain ⟨hx_n2, hxu, hxu'⟩ := Finset.mem_filter.mp hx_S
    obtain ⟨hx_dy, hx_cop⟩ := Finset.mem_filter.mp hx_n2
    obtain ⟨_, _, _, _, _, _, _, hcop_xu, _, hxv⟩ := mem_innerSet_iff_ustar.mp hxu
    obtain ⟨_, _, _, _, _, _, _, hcop_xu', _, hxv'⟩ := mem_innerSet_iff_ustar.mp hxu'
    have hx_Icc : x ∈ Finset.Icc lo hi := by
      rw [← hS_Icc_eq]
      refine Finset.mem_filter.mpr ⟨by simpa only [mul_one, Nat.cast_one, div_one] using hx_dy, ?_, ?_, ?_, ?_⟩
      · rw [← mNat_cast_eq_mReal hxv]; exact dyadic_gt_half hxv.2.2.2.1
      · rw [← mNat_cast_eq_mReal hxv]; exact dyadic_le (by linarith only [hM]) hxv.2.2.2.1
      · rw [← mNat_cast_eq_mReal hxv']; exact dyadic_gt_half hxv'.2.2.2.1
      · rw [← mNat_cast_eq_mReal hxv']; exact dyadic_le (by linarith only [hM]) hxv'.2.2.2.1
    have hx_real := (Finset.mem_filter.mp (hS_Icc_eq.symm ▸ hx_Icc)).2
    have hd1 : ((d.natAbs * b * η : ℕ) : ℤ) ∣ (x : ℤ) - (n₂'₀ : ℤ) :=
      (validM_iff_dvd_diff hM hc_cop hcop_l2_b hcmd0 hv₀ ⟨hx_real.1, hx_real.2.1⟩).mp hxv
    have hd2 : ((d'.natAbs * b * η : ℕ) : ℤ) ∣ (x : ℤ) - (n₂'₀ : ℤ) :=
      (validM_iff_dvd_diff hM hc_cop hcop_l2'_b hcmd'0 hv'₀ ⟨hx_real.2.2.1, hx_real.2.2.2⟩).mp hxv'
    have hk0_dvd : (k₀ : ℤ) ∣ (x : ℤ) - (n₂'₀ : ℤ) := by
      rw [Int.natCast_dvd] at hd1 hd2 ⊢
      have hlcm_eq : k₀ = Nat.lcm (d.natAbs * b * η) (d'.natAbs * b * η) := by
        dsimp only [k₀]; rw [Nat.lcm_mul_right, Nat.lcm_mul_right]; ring
      rw [hlcm_eq]; exact Nat.lcm_dvd hd1 hd2
    have hx_vr : (x : ℤ) ≡ v_r [ZMOD (k_U : ℤ)] :=
      (hv_r x).mpr ⟨Int.modEq_iff_dvd.mpr (dvd_neg.mp (by convert hk0_dvd using 1; ring)), hmod_g⟩
    have hx_cop_γδ : Nat.Coprime x (γ_U * δ_U) := by
      have hb_c : Nat.Coprime x b := hx_cop.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
      have hn1_c : Nat.Coprime x n₁' := hx_cop.coprime_mul_left_right
      have hl1_c : Nat.Coprime x ℓ₁ := (hcop_xu.coprime_mul_left_right.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)).symm
      have hl2_c : Nat.Coprime x ℓ₂ := (hcop_xu.coprime_mul_left_right.coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)).symm
      have hl1'_c : Nat.Coprime x ℓ₁' := (hcop_xu'.coprime_mul_left_right.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂')).symm
      have hl2'_c : Nat.Coprime x ℓ₂' := (hcop_xu'.coprime_mul_left_right.coprime_dvd_left (dvd_mul_left ℓ₂' ℓ₁')).symm
      have hP1_c : Nat.Coprime x P₁ := (hl1_c.mul_right hl1'_c).coprime_dvd_right hP1_dvd
      exact (hP1_c.mul_right hn1_c).mul_right (hb_c.mul_right (hl2_c.mul_right hl2'_c))
    exact ⟨hx_Icc, hx_vr, hx_cop_γδ⟩
  · rintro ⟨hx_Icc, hx_vr, hx_cop_γδ⟩
    obtain ⟨hx_k0, hx_mod_g⟩ := (hv_r x).mp hx_vr
    have hx_S_Icc := Finset.mem_filter.mp (hS_Icc_eq.symm ▸ hx_Icc)
    have hk0_dvd : (k₀ : ℤ) ∣ (x : ℤ) - (n₂'₀ : ℤ) :=
      dvd_neg.mp (by convert Int.modEq_iff_dvd.mp hx_k0 using 1; ring)
    have hd1 : ((d.natAbs * b * η : ℕ) : ℤ) ∣ (x : ℤ) - (n₂'₀ : ℤ) := by
      have h2 : d.natAbs * b * η ∣ k₀ := by
        rcases Nat.dvd_lcm_left d.natAbs d'.natAbs with ⟨q, hq⟩
        exact ⟨q, by dsimp only [k₀]; rw [hq]; ring⟩
      exact (Int.natCast_dvd_natCast.mpr h2).trans hk0_dvd
    have hd2 : ((d'.natAbs * b * η : ℕ) : ℤ) ∣ (x : ℤ) - (n₂'₀ : ℤ) := by
      have h2 : d'.natAbs * b * η ∣ k₀ := by
        rcases Nat.dvd_lcm_right d.natAbs d'.natAbs with ⟨q, hq⟩
        exact ⟨q, by dsimp only [k₀]; rw [hq]; ring⟩
      exact (Int.natCast_dvd_natCast.mpr h2).trans hk0_dvd
    have hxv : validM b η M 1 1 1 1 n₁' x c ℓ₁ ℓ₂ d :=
      (validM_iff_dvd_diff hM hc_cop hcop_l2_b hcmd0 hv₀ ⟨hx_S_Icc.2.1, hx_S_Icc.2.2.1⟩).mpr hd1
    have hxv' : validM b η M 1 1 1 1 n₁' x c ℓ₁' ℓ₂' d' :=
      (validM_iff_dvd_diff hM hc_cop hcop_l2'_b hcmd'0 hv'₀ ⟨hx_S_Icc.2.2.2.1, hx_S_Icc.2.2.2.2⟩).mpr hd2
    have hx_b : Nat.Coprime x b := hx_cop_γδ.coprime_mul_left_right.coprime_mul_right_right
    have hx_n1 : Nat.Coprime x n₁' := hx_cop_γδ.coprime_mul_right_right.coprime_mul_left_right
    have hx_P1 : Nat.Coprime x P₁ := hx_cop_γδ.coprime_mul_right_right.coprime_mul_right_right
    have hx_l22' : Nat.Coprime x (ℓ₂ * ℓ₂') := hx_cop_γδ.coprime_mul_left_right.coprime_mul_left_right
    have hx_g : Nat.Coprime x g := hx_l22'.coprime_dvd_right (hl22'_eq ▸ dvd_mul_right g P₂)
    have hx_l11' : Nat.Coprime x (ℓ₁ * ℓ₁') := hl11'_eq ▸ hx_g.mul_right hx_P1
    have hx_l12 : Nat.Coprime (ℓ₁ * ℓ₂) x :=
      ((hx_l11'.coprime_dvd_right (dvd_mul_right ℓ₁ ℓ₁')).mul_right
        (hx_l22'.coprime_dvd_right (dvd_mul_right ℓ₂ ℓ₂'))).symm
    have hx_l12' : Nat.Coprime (ℓ₁' * ℓ₂') x :=
      ((hx_l11'.coprime_dvd_right (dvd_mul_left ℓ₁' ℓ₁)).mul_right
        (hx_l22'.coprime_dvd_right (dvd_mul_left ℓ₂' ℓ₂))).symm
    have hx_n2set : x ∈ n2Set b N 1 1 n₁' := by
      refine Finset.mem_filter.mpr ⟨by simpa only [mul_one, Nat.cast_one, div_one] using hx_S_Icc.1, ?_⟩
      simpa only [mul_one] using hx_b.mul_right hx_n1
    have hxu : (ℓ₁, ℓ₂, d) ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' x c :=
      mem_innerSet_iff_ustar.mpr ⟨hℓ1, hℓ2, hd_mem, one_dvd _, one_dvd _, one_dvd _, one_dvd _,
        (hcop_u₀.coprime_mul_right_right).mul_right hx_l12, hc12, hxv⟩
    have hxu' : (ℓ₁', ℓ₂', d') ∈ innerSet b η L M N Lset ϑ 1 1 1 1 n₁' x c :=
      mem_innerSet_iff_ustar.mpr ⟨hℓ1', hℓ2', hd'_mem, one_dvd _, one_dvd _, one_dvd _, one_dvd _,
        (hcop_u'₀.coprime_mul_right_right).mul_right hx_l12', hc12', hxv'⟩
    exact ⟨Finset.mem_filter.mpr ⟨hx_n2set, hxu, hxu'⟩, hx_mod_g⟩

private lemma inner_n2_class_bound
    {b η L : ℕ} {M N A lam : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' n₂'₀ c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ lo hi r : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hAmp : IsAmpSet L Lset)
    (hn₁ : n₁' ∈ n1Set b N ϑ 1 1)
    (hc : c ∈ cSet b 1 1)
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A)
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hn₂'₀ : n₂'₀ ∈ n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d'))
    (hS_Icc_eq : n2IntervalSet M N n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' = Finset.Icc lo hi)
    (hlo_hi : lo ≤ hi) (hlo_dy : lo ∈ dyadic N)
    (hr : r < uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂') :
    let g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
    let k_U := b * Nat.lcm d.natAbs d'.natAbs * η * g
    let γ_U := P₁ * n₁'
    let δ_U := b * (ℓ₂ * ℓ₂')
    let γ₁ := γ_U / gcdInfty k_U γ_U
    let V : ℝ := 48 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)
    ‖∑ n₂' ∈ (n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')).filter (fun x : ℕ => x % g = r),
      eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
          phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' d') (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)‖ ≤
    (1 + 2 * Real.pi * V) * (((Nat.divisors δ_U).card : ℝ) *
      (((Nat.divisors γ₁).card : ℝ) * (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
        (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ))) +
       3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ))) := by
  dsimp only
  obtain ⟨hn₂'₀_set, hu₀, hu'₀⟩ := Finset.mem_filter.mp hn₂'₀
  obtain ⟨hℓ1, hℓ2, hd_mem, _, _, _, _, hcop_u₀, hc12, hv₀⟩ := mem_innerSet_iff_ustar.mp hu₀
  obtain ⟨hℓ1', hℓ2', hd'_mem, _, _, _, _, hcop_u'₀, hc12', hv'₀⟩ := mem_innerSet_iff_ustar.mp hu'₀
  obtain ⟨hn₁_dy, hn₁_sqf, hn₁_cop⟩ := Finset.mem_filter.mp hn₁
  have hn₁_pos : 1 ≤ n₁' := dyadic_pos hn₁_dy
  have hup := uCase_props hAmp hℓ1 hℓ2 hℓ1' hℓ2' hc12 hc12' hnc
  set g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₂ := uCaseP2 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set k₀ := b * Nat.lcm d.natAbs d'.natAbs * η
  set k_U := k₀ * g
  set γ_U := P₁ * n₁'
  set δ_U := b * (ℓ₂ * ℓ₂')
  set M_rec : ℤ := ϑ * (a₂ : ℤ) * (d * (ℓ₁' : ℤ) - d' * (ℓ₁ : ℤ))
  set α_U : ℤ := ϑ * deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂ * (invVal (b * g * P₂) γ_U : ℤ)
  have hg_pos : 1 ≤ g := hup.1
  have hP1_pos : 1 ≤ P₁ := hup.2.1
  have hg_dvd_u : g ∣ ℓ₁ * ℓ₂ := hup.2.2.2.2.2.1
  have hg_dvd_u' : g ∣ ℓ₁' * ℓ₂' := hup.2.2.2.2.2.2.1
  have hP1_dvd : P₁ ∣ ℓ₁ * ℓ₁' := hup.2.2.2.2.2.2.2.1
  have hP2_dvd : P₂ ∣ ℓ₂ * ℓ₂' := hup.2.2.2.2.2.2.2.2.1
  have hcop_P1P2 : Nat.Coprime P₁ P₂ := hup.2.2.2.2.2.2.2.2.2.1
  have hcop_P1g : Nat.Coprime P₁ g := hup.2.2.2.2.2.2.2.2.2.2.1
  have hsq_P1 : Squarefree P₁ := hup.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hv₀.1
  have hd'_pos : 1 ≤ d'.natAbs := Int.natAbs_pos.mpr hv'₀.1
  have hlcm_pos : 1 ≤ Nat.lcm d.natAbs d'.natAbs := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hk_pos : 1 ≤ k_U := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb hlcm_pos) hη) hg_pos
  have hγ_pos : 1 ≤ γ_U := Nat.mul_pos hP1_pos hn₁_pos
  have hδ_pos : 1 ≤ δ_U := Nat.mul_pos hb (Nat.mul_pos (isAmpSet_pos hAmp hℓ2) (isAmpSet_pos hAmp hℓ2'))
  have hcmd0 := coprime_md_of_innerSet_one hn₂'₀_set hu₀
  have hcmd'0 := coprime_md_of_innerSet_one hn₂'₀_set hu'₀
  have hcop_u_b : Nat.Coprime (ℓ₁ * ℓ₂) b :=
    hcop_u₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
  have hcop_u_ϑ : Nat.Coprime (ℓ₁ * ℓ₂) ϑ.natAbs :=
    hcop_u₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right
  have hcop_u_n1 : Nat.Coprime (ℓ₁ * ℓ₂) n₁' := hcop_u₀.coprime_mul_right_right.coprime_mul_left_right
  have hcop_u'_b : Nat.Coprime (ℓ₁' * ℓ₂') b :=
    hcop_u'₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
  have hcop_u'_ϑ : Nat.Coprime (ℓ₁' * ℓ₂') ϑ.natAbs :=
    hcop_u'₀.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right
  have hcop_u'_n1 : Nat.Coprime (ℓ₁' * ℓ₂') n₁' := hcop_u'₀.coprime_mul_right_right.coprime_mul_left_right
  have hcop_g_b : Nat.Coprime g b := hcop_u_b.coprime_dvd_left hg_dvd_u
  have hcop_g_n1 : Nat.Coprime g n₁' := hcop_u_n1.coprime_dvd_left hg_dvd_u
  have hcop_g_d : Nat.Coprime g d.natAbs :=
    (hcmd0.2.coprime_dvd_right ((dvd_mul_right ℓ₁ n₁').trans (dvd_mul_right _ _)) |>.mul_right
      (hcmd0.2.coprime_dvd_right ((dvd_mul_right ℓ₂ n₂'₀).trans (dvd_mul_left _ _)))).symm.coprime_dvd_left hg_dvd_u
  have hcop_g_d' : Nat.Coprime g d'.natAbs :=
    (hcmd'0.2.coprime_dvd_right ((dvd_mul_right ℓ₁' n₁').trans (dvd_mul_right _ _)) |>.mul_right
      (hcmd'0.2.coprime_dvd_right ((dvd_mul_right ℓ₂' n₂'₀).trans (dvd_mul_left _ _)))).symm.coprime_dvd_left hg_dvd_u'
  have hcop_g_η : Nat.Coprime g η :=
    ((hcmd0.1.coprime_dvd_left hv₀.2.2.2.2.1).coprime_dvd_right
      ((dvd_mul_right ℓ₁ n₁').trans (dvd_mul_right _ _)) |>.mul_right
      ((hcmd0.1.coprime_dvd_left hv₀.2.2.2.2.1).coprime_dvd_right
        ((dvd_mul_right ℓ₂ n₂'₀).trans (dvd_mul_left _ _)))).symm.coprime_dvd_left hg_dvd_u
  have hcop_k0_g : Nat.Coprime k₀ g :=
    (hcop_g_b.symm.mul_left (coprime_lcm_of_coprime hcop_g_d.symm hcop_g_d'.symm)).mul_left hcop_g_η.symm
  have hcop_P1_n1 : Nat.Coprime P₁ n₁' :=
    ((hcop_u_n1.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)).mul_left
      (hcop_u'_n1.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂'))).coprime_dvd_left hP1_dvd
  have hsq_γ : Squarefree γ_U := (Nat.squarefree_mul hcop_P1_n1).mpr ⟨hsq_P1, hn₁_sqf⟩
  obtain ⟨v_r, hv_r⟩ := crt_mod_g_exists hg_pos hr hcop_k0_g n₂'₀
  have hfilt_eq := n2ValidSet_filter_eq_Icc hM hAmp hc hnc hn₂'₀ hS_Icc_eq hv_r
  dsimp only at hfilt_eq
  set bg_res : ℕ := (v_r % ((b * g : ℕ) : ℤ)).toNat
  have hbg_mod : ∀ x : ℕ, (x : ℤ) ≡ v_r [ZMOD (k_U : ℤ)] → x ≡ bg_res [MOD b * g] := by
    intro x hx
    have hbg_dvd_k : b * g ∣ k_U := ⟨Nat.lcm d.natAbs d'.natAbs * η, by dsimp only [k_U, k₀]; ring⟩
    have h1 : (x : ℤ) ≡ v_r [ZMOD ((b * g : ℕ) : ℤ)] := hx.of_dvd (Int.natCast_dvd_natCast.mpr hbg_dvd_k)
    have h2 : (bg_res : ℤ) = v_r % ((b * g : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg v_r (by exact_mod_cast (Nat.mul_pos hb hg_pos).ne'))
    exact Int.natCast_modEq_iff.mp (h2 ▸ h1.trans (Int.mod_modEq v_r _).symm)
  set C_r : ℂ :=
    eC (((ϑ * ((a₁ : ℤ) - (a₁' : ℤ)) * (invVal (c * n₁') b : ℤ) : ℤ) : ℝ) / (b : ℝ)) *
    eC (((M_rec * (invVal (γ_U * bg_res) (b * g) : ℤ) : ℤ) : ℝ) / ((b * g : ℕ) : ℝ))
  set φ_U : ℕ → ℝ := phiU b n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ d d' ϑ lam
  have hsum_eq :
      ∑ n₂' ∈ (n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')).filter (fun x : ℕ => x % g = r),
        eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
            phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' d') (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam) =
      C_r * ∑ x ∈ (Finset.Icc lo hi).filter (fun x : ℕ => (x : ℤ) ≡ v_r [ZMOD (k_U : ℤ)] ∧ Nat.Coprime x (γ_U * δ_U)),
        eC (((α_U * (invVal x γ_U : ℤ) : ℤ) : ℝ) / (γ_U : ℝ)) * eC (φ_U x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr hfilt_eq fun x hx => ?_
    have hx_S := (Finset.mem_filter.mp (hfilt_eq.symm ▸ hx)).1
    have hx_Icc_f := Finset.mem_filter.mp hx
    have hph := phase_diff_ustar_eq (a₁ := a₁) (a₁' := a₁') (a₂ := a₂) (lam := lam)
      hb hAmp hn₁ hc hx_S hnc
    dsimp only at hph
    rw [hph, invVal_eq_of_modEq ((hbg_mod x hx_Icc_f.2.1).mul_left γ_U)]
    dsimp only [C_r, φ_U]
    ring
  rw [hsum_eq, norm_mul]
  have hCr_norm : ‖C_r‖ = 1 := by dsimp only [C_r]; rw [norm_mul, norm_eC, norm_eC, mul_one]
  rw [hCr_norm, one_mul]
  set V : ℝ := 48 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)
  have hV_nn : 0 ≤ V := by positivity
  have hm_lo_all : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal ℓ₁ ℓ₂ n₁' d x := fun x hx =>
    (Finset.mem_filter.mp (hS_Icc_eq.symm ▸ hx)).2.1
  have hm'_lo_all : ∀ x ∈ Finset.Icc lo hi, M / 2 < mReal ℓ₁' ℓ₂' n₁' d' x := fun x hx =>
    (Finset.mem_filter.mp (hS_Icc_eq.symm ▸ hx)).2.2.2.1
  have hvar : ∑ x ∈ Finset.Ico lo hi, |φ_U x - φ_U (x + 1)| ≤ V :=
    total_variation_ustar_le hb hM hN hA_ge1 hlam hAmp hℓ1 hℓ1'
      (by simpa only [mul_one, Nat.div_one] using hd_mem)
      (by simpa only [mul_one, Nat.div_one] using hd'_mem)
      (by simpa only [mul_one, Nat.cast_one, div_one] using hn₁_dy)
      ha₁ ha₁' ha₂ hlo_hi hlo_dy hm_lo_all hm'_lo_all
  have hkl := incomplete_kloosterman_ap_phase lo hi k_U γ_U δ_U hk_pos hγ_pos hδ_pos v_r α_U φ_U V hV_nn hvar
  dsimp only at hkl
  have hh1_eq : gcdInfty k_U γ_U = Nat.gcd k_U γ_U := gcdInfty_eq_gcd_of_squarefree hγ_pos hsq_γ
  have hratio1 : ((gcdInfty k_U γ_U : ℕ) : ℝ) / ((Nat.gcd k_U γ_U : ℕ) : ℝ) = 1 := by
    rw [hh1_eq]; exact div_self (by exact_mod_cast (Nat.gcd_pos_of_pos_right k_U hγ_pos).ne')
  set γ₁ := γ_U / gcdInfty k_U γ_U
  have hgcd_α : Nat.gcd α_U.natAbs γ₁ = Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ := by
    have hcop_P1_ϑ : Nat.Coprime P₁ ϑ.natAbs :=
      ((hcop_u_ϑ.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)).mul_left
        (hcop_u'_ϑ.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂'))).coprime_dvd_left hP1_dvd
    have hcop_n1_ϑ : Nat.Coprime n₁' ϑ.natAbs :=
      hn₁_cop.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_left_right
    have hcop_ϑ_γ : Nat.Coprime ϑ.natAbs γ_U := (hcop_P1_ϑ.mul_left hcop_n1_ϑ).symm
    have hcop_P1_b : Nat.Coprime P₁ b :=
      ((hcop_u_b.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)).mul_left
        (hcop_u'_b.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂'))).coprime_dvd_left hP1_dvd
    have hcop_b_n1 : Nat.Coprime b n₁' :=
      (hn₁_cop.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right).symm
    have hcop_P2_n1 : Nat.Coprime P₂ n₁' :=
      ((hcop_u_n1.coprime_dvd_left (dvd_mul_left ℓ₂ ℓ₁)).mul_left
        (hcop_u'_n1.coprime_dvd_left (dvd_mul_left ℓ₂' ℓ₁'))).coprime_dvd_left hP2_dvd
    have hcop_bgP2_γ : Nat.Coprime (b * g * P₂) γ_U :=
      (((hcop_P1_b.symm.mul_right hcop_b_n1).mul_left (hcop_P1g.symm.mul_right hcop_g_n1)).mul_left
        (hcop_P1P2.symm.mul_right hcop_P2_n1))
    have hγ1_dvd : γ₁ ∣ γ_U := Nat.div_dvd_of_dvd (gcdInfty_dvd k_U γ_U)
    have hc1 : Nat.Coprime ϑ.natAbs γ₁ := hcop_ϑ_γ.coprime_dvd_right hγ1_dvd
    have hc2 : Nat.Coprime (invVal (b * g * P₂) γ_U) γ₁ := (invVal_coprime hγ_pos hcop_bgP2_γ).coprime_dvd_right hγ1_dvd
    dsimp only [α_U]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, hc2.gcd_mul_right_cancel, hc1.gcd_mul_left_cancel]
  rw [hratio1, mul_one, hgcd_α] at hkl
  exact hkl

lemma inner_n2_sum_bound
    {b η L : ℕ} {M N A lam ε C_d : ℝ} {Lset : Finset ℕ} {ϑ : ℤ}
    {n₁' c ℓ₁ ℓ₂ ℓ₁' ℓ₂' a₁ a₁' a₂ : ℕ} {d d' : ℤ}
    (hb : 1 ≤ b) (hη : 1 ≤ η) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA_ge1 : 1 ≤ A) (hlam : |lam| ≤ 1)
    (hε : 0 < ε) (hC_d : 0 < C_d)
    (hdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_d * (n : ℝ) ^ (ε / 16))
    (hAmp : IsAmpSet L Lset)
    (hn₁ : n₁' ∈ n1Set b N ϑ 1 1)
    (hc : c ∈ cSet b 1 1)
    (ha₁ : a₁ ∈ dyadic A) (ha₁' : a₁' ∈ dyadic A) (ha₂ : a₂ ∈ dyadic A)
    (hnc : ¬ Nat.Coprime (ℓ₁ * ℓ₁') (ℓ₂ * ℓ₂'))
    (hnonempty : (n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')).Nonempty) :
    let Z : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
    ‖∑ n₂' ∈ n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d'),
      eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
          phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' d') (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)‖ ≤
    4608 * C_d ^ 3 * (1 + 4 / ε) * (Z ^ (ε / 2)) *
      (1 + (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)) *
      ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) +
       (L : ℝ) ^ 2 * Real.sqrt N) := by
  classical
  dsimp only
  set S_n2 := n2ValidSet b η L M N Lset ϑ n₁' c (ℓ₁, ℓ₂, d) (ℓ₁', ℓ₂', d')
  obtain ⟨n₂'₀, hn₂'₀⟩ := hnonempty
  obtain ⟨hn₂'₀_set, hu₀, hu'₀⟩ := Finset.mem_filter.mp hn₂'₀
  obtain ⟨hℓ1, hℓ2, _, _, _, _, _, hcop_u₀, hc12, hv₀⟩ := mem_innerSet_iff_ustar.mp hu₀
  obtain ⟨hℓ1', hℓ2', _, _, _, _, _, hcop_u'₀, hc12', hv'₀⟩ := mem_innerSet_iff_ustar.mp hu'₀
  obtain ⟨hn₁_dy, hn₁_sqf, _⟩ := Finset.mem_filter.mp hn₁
  have hn₁_dy' : n₁' ∈ dyadic N := by simpa only [mul_one, Nat.cast_one, div_one] using hn₁_dy
  have hn₁_pos : 1 ≤ n₁' := dyadic_pos hn₁_dy'
  have hup := uCase_props hAmp hℓ1 hℓ2 hℓ1' hℓ2' hc12 hc12' hnc
  set g := uCaseG ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set P₁ := uCaseP1 ℓ₁ ℓ₂ ℓ₁' ℓ₂'
  set k₀ := b * Nat.lcm d.natAbs d'.natAbs * η
  set k_U := k₀ * g
  set γ_U := P₁ * n₁'
  set δ_U := b * (ℓ₂ * ℓ₂')
  have hg_pos : 1 ≤ g := hup.1
  have hP1_pos : 1 ≤ P₁ := hup.2.1
  have hg_dvd_u : g ∣ ℓ₁ * ℓ₂ := hup.2.2.2.2.2.1
  have hP1_dvd : P₁ ∣ ℓ₁ * ℓ₁' := hup.2.2.2.2.2.2.2.1
  have hcop_P1g : Nat.Coprime P₁ g := hup.2.2.2.2.2.2.2.2.2.2.1
  have hsq_P1 : Squarefree P₁ := hup.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hP1_le : P₁ ≤ 2 * L := hup.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg_sqrt_P1 : (g : ℝ) * Real.sqrt (P₁ : ℝ) ≤ 4 * (L : ℝ) ^ 2 :=
    hup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd_pos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hv₀.1
  have hd'_pos : 1 ≤ d'.natAbs := Int.natAbs_pos.mpr hv'₀.1
  have hlcm_pos : 1 ≤ Nat.lcm d.natAbs d'.natAbs := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hk0_pos : 1 ≤ k₀ := Nat.mul_pos (Nat.mul_pos hb hlcm_pos) hη
  have hγ_pos : 1 ≤ γ_U := Nat.mul_pos hP1_pos hn₁_pos
  have hδ_pos : 1 ≤ δ_U := Nat.mul_pos hb (Nat.mul_pos (isAmpSet_pos hAmp hℓ2) (isAmpSet_pos hAmp hℓ2'))
  have hcop_u_n1 : Nat.Coprime (ℓ₁ * ℓ₂) n₁' := hcop_u₀.coprime_mul_right_right.coprime_mul_left_right
  have hcop_u'_n1 : Nat.Coprime (ℓ₁' * ℓ₂') n₁' := hcop_u'₀.coprime_mul_right_right.coprime_mul_left_right
  have hcop_g_γ : Nat.Coprime g γ_U := hcop_P1g.symm.mul_right (hcop_u_n1.coprime_dvd_left hg_dvd_u)
  have hcop_P1_n1 : Nat.Coprime P₁ n₁' :=
    ((hcop_u_n1.coprime_dvd_left (dvd_mul_right ℓ₁ ℓ₂)).mul_left
      (hcop_u'_n1.coprime_dvd_left (dvd_mul_right ℓ₁' ℓ₂'))).coprime_dvd_left hP1_dvd
  have hsq_γ : Squarefree γ_U := (Nat.squarefree_mul hcop_P1_n1).mpr ⟨hsq_P1, hn₁_sqf⟩
  -- Convex interval [lo, hi]
  set S_Icc := n2IntervalSet M N n₁' ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d'
  have hn₂'₀_Icc : n₂'₀ ∈ S_Icc := by
    refine Finset.mem_filter.mpr
      ⟨by simpa only [mul_one, Nat.cast_one, div_one] using (Finset.mem_filter.mp hn₂'₀_set).1, ?_, ?_, ?_, ?_⟩
    · rw [← mNat_cast_eq_mReal hv₀]; exact dyadic_gt_half hv₀.2.2.2.1
    · rw [← mNat_cast_eq_mReal hv₀]; exact dyadic_le (by linarith only [hM]) hv₀.2.2.2.1
    · rw [← mNat_cast_eq_mReal hv'₀]; exact dyadic_gt_half hv'₀.2.2.2.1
    · rw [← mNat_cast_eq_mReal hv'₀]; exact dyadic_le (by linarith only [hM]) hv'₀.2.2.2.1
  have hS_Icc_ne : S_Icc.Nonempty := ⟨n₂'₀, hn₂'₀_Icc⟩
  obtain ⟨hS_Icc_eq, hlo_hi, hlo_dy, _, hlen_le⟩ :=
    n2IntervalSet_convex (by linarith only [hN]) hv₀.1 hv'₀.1 hS_Icc_ne
  set lo := S_Icc.min' hS_Icc_ne
  set hi := S_Icc.max' hS_Icc_ne
  set h := Nat.gcd k_U γ_U
  set h₁ := gcdInfty k_U γ_U
  set γ₁ := γ_U / h₁
  have hh1_eq_h : h₁ = h := gcdInfty_eq_gcd_of_squarefree hγ_pos hsq_γ
  have hγ₁_pos : 1 ≤ γ₁ := Nat.div_pos (Nat.le_of_dvd hγ_pos (gcdInfty_dvd k_U γ_U)) (gcdInfty_pos hγ_pos)
  have hlog_nn : 0 ≤ Real.log (γ₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hγ₁_pos)
  set V : ℝ := 48 * (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)
  set B_class : ℝ :=
    (1 + 2 * Real.pi * V) * (((Nat.divisors δ_U).card : ℝ) *
      (((Nat.divisors γ₁).card : ℝ) * (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
        (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ))) +
       3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * Real.sqrt (γ₁ : ℝ)))
  have hnorm_g :
      ‖∑ n₂' ∈ S_n2,
        eC (phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁ ℓ₂ d) (1 * 1 * n₁') (1 * 1 * n₂') a₁ a₂ ϑ lam -
            phaseDiff b (mNat 1 1 1 1 n₁' n₂' ℓ₁' ℓ₂' d') (1 * 1 * n₁') (1 * 1 * n₂') a₁' a₂ ϑ lam)‖ ≤
      (g : ℝ) * B_class := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ => x % g)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hg_pos))]
    calc _ ≤ ∑ r ∈ Finset.range g, B_class :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr =>
              inner_n2_class_bound hb hη hM hN hA_ge1 hlam hAmp hn₁ hc ha₁ ha₁' ha₂ hnc hn₂'₀
                hS_Icc_eq hlo_hi hlo_dy (Finset.mem_range.mp hr))
      _ = (g : ℝ) * B_class := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Simplify (g : ℝ) * B_class
  set Z : ℝ := 2 * (b : ℝ) * (L : ℝ) * M * N * A
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hAmp.1
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hZ_ge1 : 1 ≤ Z := by
    have h4 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hL1) hM) hN) hA_ge1
    dsimp only [Z]; linarith only [h4]
  have hZ_pos : 0 < Z := by linarith only [hZ_ge1]
  have hCd1 : 1 ≤ C_d := by simpa using hdiv 1 le_rfl
  have hram : (g : ℝ) * ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
      (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ)))) ≤
      2 * (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) := by
    have hh_eq : h = Nat.gcd k₀ γ_U := by
      dsimp only [h, k_U]; rw [mul_comm k₀ g]; exact hcop_g_γ.gcd_mul_left_cancel k₀
    have hh_le_k0 : h ≤ k₀ := hh_eq ▸ Nat.le_of_dvd hk0_pos (Nat.gcd_dvd_left k₀ γ_U)
    have hγ1_k0 : γ_U ≤ γ₁ * k₀ := by
      calc γ_U = h₁ * γ₁ := (gcdInfty_mul_div k_U γ_U).symm
        _ = γ₁ * h := by rw [hh1_eq_h, mul_comm]
        _ ≤ γ₁ * k₀ := Nat.mul_le_mul_left γ₁ hh_le_k0
    have hgcd_le : Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ ≤
        P₁ * Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' :=
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hγ_pos)
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
          (Nat.div_dvd_of_dvd (gcdInfty_dvd k_U γ_U))))).trans (gcd_mul_right_le _ P₁ n₁' hP1_pos)
    have hden_ge : (γ_U : ℝ) * (g : ℝ) ≤ (γ₁ : ℝ) * (k_U : ℝ) := by
      exact_mod_cast (show γ_U * g ≤ γ₁ * k_U from
        (Nat.mul_le_mul_right g hγ1_k0).trans (le_of_eq (by dsimp only [k_U]; ring)))
    have hn1_gt : N / 2 < (n₁' : ℝ) := dyadic_gt_half hn₁_dy'
    have hP1_posR : (0 : ℝ) < (P₁ : ℝ) := by exact_mod_cast hP1_pos
    have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hn1_posR : (0 : ℝ) < (n₁' : ℝ) := by exact_mod_cast hn₁_pos
    calc _ ≤ (g : ℝ) * (((P₁ : ℝ) * (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ)) *
            (N / ((γ_U : ℝ) * (g : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast hgcd_le)
            (div_le_div₀ (by positivity) hlen_le (by positivity) hden_ge) (by positivity) (by positivity))
            hg_posR.le
      _ = (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) * (N / (n₁' : ℝ)) := by
          have hγ_cast : (γ_U : ℝ) = (P₁ : ℝ) * (n₁' : ℝ) := by dsimp only [γ_U]; push_cast; ring
          rw [hγ_cast]; field_simp [hP1_posR.ne', hg_posR.ne', hn1_posR.ne']
      _ ≤ (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hn1_posR).mpr (by linarith only [hn1_gt])) (Nat.cast_nonneg _)
      _ = 2 * (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) := by ring
  have hγ1_le_P1N : (γ₁ : ℝ) ≤ (P₁ : ℝ) * N := by
    have h1 : (γ₁ : ℝ) ≤ (γ_U : ℝ) := by exact_mod_cast Nat.div_le_self γ_U h₁
    have h2 : (n₁' : ℝ) ≤ N := dyadic_le (by linarith only [hN]) hn₁_dy'
    have h3 : (γ_U : ℝ) = (P₁ : ℝ) * (n₁' : ℝ) := by dsimp only [γ_U]; push_cast; ring
    rw [h3] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hweil_sqrt : (g : ℝ) * Real.sqrt (γ₁ : ℝ) ≤ 4 * (L : ℝ) ^ 2 * Real.sqrt N := by
    calc (g : ℝ) * Real.sqrt (γ₁ : ℝ)
        ≤ (g : ℝ) * Real.sqrt ((P₁ : ℝ) * N) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ1_le_P1N) (Nat.cast_nonneg _)
      _ = ((g : ℝ) * Real.sqrt (P₁ : ℝ)) * Real.sqrt N := by rw [Real.sqrt_mul (Nat.cast_nonneg P₁)]; ring
      _ ≤ (4 * (L : ℝ) ^ 2) * Real.sqrt N := mul_le_mul_of_nonneg_right hg_sqrt_P1 (Real.sqrt_nonneg _)
  have hδ_le_Z2 : (δ_U : ℝ) ≤ Z ^ 2 := by
    have h1 : ℓ₂ ≤ 2 * L := (hAmp.2 ℓ₂ hℓ2).2.1
    have h2 : ℓ₂' ≤ 2 * L := (hAmp.2 ℓ₂' hℓ2').2.1
    have h3 : (δ_U : ℝ) ≤ (b : ℝ) * (2 * (L : ℝ)) * (2 * (L : ℝ)) := by
      have : δ_U ≤ b * ((2 * L) * (2 * L)) := Nat.mul_le_mul_left b (Nat.mul_le_mul h1 h2)
      calc (δ_U : ℝ) ≤ ((b * ((2 * L) * (2 * L)) : ℕ) : ℝ) := by exact_mod_cast this
        _ = (b : ℝ) * (2 * (L : ℝ)) * (2 * (L : ℝ)) := by push_cast; ring
    have h4 : (b : ℝ) * (2 * (L : ℝ)) * (2 * (L : ℝ)) ≤ (2 * (b : ℝ) * (L : ℝ)) ^ 2 := by
      have hL2 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
      have hb2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith only [hb1]
      nlinarith only [hb2, hL2]
    have h2bL_le_Z : 2 * (b : ℝ) * (L : ℝ) ≤ Z := by
      have hMNA : 1 ≤ M * N * A := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hN) hA_ge1
      have hnn : 0 ≤ 2 * (b : ℝ) * (L : ℝ) := by positivity
      have hZeq : Z = (2 * (b : ℝ) * (L : ℝ)) * (M * N * A) := by dsimp only [Z]; ring
      rw [hZeq]; nlinarith only [hMNA, hnn]
    linarith only [h3, h4, pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (b : ℝ) * (L : ℝ)) h2bL_le_Z 2]
  have hγ1_le_Z : (γ₁ : ℝ) ≤ Z := by
    have h2 : (P₁ : ℝ) * N ≤ 2 * (L : ℝ) * N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hP1_le) (by linarith only [hN])
    have hbMA : 1 ≤ (b : ℝ) * M * A :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hb1 hM) hA_ge1
    have hnn : 0 ≤ 2 * (L : ℝ) * N := by positivity
    have hZeq : Z = (2 * (L : ℝ) * N) * ((b : ℝ) * M * A) := by dsimp only [Z]; ring
    rw [hZeq]; nlinarith only [hγ1_le_P1N, h2, hbMA, hnn]
  have hτ_δ : ((Nat.divisors δ_U).card : ℝ) ≤ C_d * Z ^ (ε / 8) := by
    have hZsq : (Z ^ 2) ^ (ε / 16) = Z ^ (ε / 8) := by
      rw [← Real.rpow_natCast Z 2, ← Real.rpow_mul hZ_pos.le]; congr 1; ring
    calc ((Nat.divisors δ_U).card : ℝ) ≤ C_d * (δ_U : ℝ) ^ (ε / 16) := hdiv δ_U hδ_pos
      _ ≤ C_d * (Z ^ 2) ^ (ε / 16) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hδ_le_Z2 (by linarith only [hε])) hC_d.le
      _ = C_d * Z ^ (ε / 8) := by rw [hZsq]
  have hτ_γ1 : ((Nat.divisors γ₁).card : ℝ) ≤ C_d * Z ^ (ε / 16) :=
    (hdiv γ₁ hγ₁_pos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hγ1_le_Z (by linarith only [hε])) hC_d.le)
  have hlog_γ1 : Real.log (γ₁ : ℝ) + 1 ≤ (1 + 4 / ε) * Z ^ (ε / 4) := by
    have h1 := log_add_one_le_rpow_ustar (ε' := ε / 4) (by linarith only [hε])
      (by exact_mod_cast hγ₁_pos : (1 : ℝ) ≤ (γ₁ : ℝ))
    have hinv : 1 + 1 / (ε / 4) = 1 + 4 / ε := by ring
    rw [hinv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hγ1_le_Z (by linarith only [hε])) (by positivity))
  have habel : 1 + 2 * Real.pi * V ≤ 384 * (1 + (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hX_nn : 0 ≤ (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N) := by positivity
    have hV_eq : V = 48 * ((|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N)) := by dsimp only [V]; ring
    rw [hV_eq]; nlinarith only [hpi4, hX_nn]
  have hZ_pow_ram : Z ^ (ε / 8) * Z ^ (ε / 16) ≤ Z ^ (ε / 2) := by
    rw [← Real.rpow_add hZ_pos]; exact Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by linarith only [hε])
  have hZ_pow_weil : Z ^ (ε / 8) * (Z ^ (ε / 16)) ^ 2 * Z ^ (ε / 4) = Z ^ (ε / 2) := by
    rw [← Real.rpow_natCast (Z ^ (ε / 16)) 2, ← Real.rpow_mul hZ_pos.le,
      ← Real.rpow_add hZ_pos, ← Real.rpow_add hZ_pos]; congr 1; ring
  have hpart1 :
      ((Nat.divisors δ_U).card : ℝ) *
        (((Nat.divisors γ₁).card : ℝ) *
          ((g : ℝ) * ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
            (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ)))))) ≤
      12 * C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2) *
        (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) := by
    have h1 : ((Nat.divisors δ_U).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ≤ C_d ^ 2 * Z ^ (ε / 2) := by
      calc _ ≤ (C_d * Z ^ (ε / 8)) * (C_d * Z ^ (ε / 16)) :=
            mul_le_mul hτ_δ hτ_γ1 (Nat.cast_nonneg _) (by positivity)
        _ = C_d ^ 2 * (Z ^ (ε / 8) * Z ^ (ε / 16)) := by ring
        _ ≤ C_d ^ 2 * Z ^ (ε / 2) := mul_le_mul_of_nonneg_left hZ_pow_ram (by positivity)
    have h2 : 2 * C_d ^ 2 * Z ^ (ε / 2) ≤ 12 * C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2) := by
      have h14 : (1 : ℝ) ≤ 1 + 4 / ε := by
        have hpos : 0 < 4 / ε := by positivity
        linarith only [hpos]
      have hc3 : C_d ^ 2 ≤ C_d ^ 3 := by nlinarith only [hCd1, hC_d]
      have hcoef : 2 * C_d ^ 2 ≤ 12 * C_d ^ 3 * (1 + 4 / ε) := by
        have h1' : 2 * C_d ^ 2 ≤ 12 * C_d ^ 3 := by nlinarith only [hc3, hC_d]
        have hnn3 : 0 ≤ 12 * C_d ^ 3 := by positivity
        nlinarith only [h1', h14, hnn3]
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    calc _ = (((Nat.divisors δ_U).card : ℝ) * ((Nat.divisors γ₁).card : ℝ)) *
            ((g : ℝ) * ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
              (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ))))) := by ring
      _ ≤ (C_d ^ 2 * Z ^ (ε / 2)) * (2 * (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ)) :=
          mul_le_mul h1 hram (by positivity) (by positivity)
      _ = (2 * C_d ^ 2 * Z ^ (ε / 2)) * (Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hpart2 :
      ((Nat.divisors δ_U).card : ℝ) *
        (3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) *
          ((g : ℝ) * Real.sqrt (γ₁ : ℝ))) ≤
      12 * C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2) * ((L : ℝ) ^ 2 * Real.sqrt N) := by
    have h1 : ((Nat.divisors δ_U).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ^ 2 *
        (Real.log (γ₁ : ℝ) + 1) ≤ C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2) := by
      calc _ ≤ ((C_d * Z ^ (ε / 8)) * (C_d * Z ^ (ε / 16)) ^ 2) * ((1 + 4 / ε) * Z ^ (ε / 4)) :=
            mul_le_mul (mul_le_mul hτ_δ (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_γ1 2) (sq_nonneg _) (by positivity))
              hlog_γ1 (by linarith only [hlog_nn]) (by positivity)
        _ = C_d ^ 3 * (1 + 4 / ε) * (Z ^ (ε / 8) * (Z ^ (ε / 16)) ^ 2 * Z ^ (ε / 4)) := by ring
        _ = C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2) := by rw [hZ_pow_weil]
    calc _ = 3 * (((Nat.divisors δ_U).card : ℝ) * ((Nat.divisors γ₁).card : ℝ) ^ 2 *
            (Real.log (γ₁ : ℝ) + 1)) * ((g : ℝ) * Real.sqrt (γ₁ : ℝ)) := by ring
      _ ≤ 3 * (C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2)) * (4 * (L : ℝ) ^ 2 * Real.sqrt N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hweil_sqrt (by positivity) (by positivity)
      _ = _ := by ring
  have hbody :
      ((Nat.divisors δ_U).card : ℝ) *
        (((Nat.divisors γ₁).card : ℝ) *
            ((g : ℝ) * ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
              (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ))))) +
         3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * ((g : ℝ) * Real.sqrt (γ₁ : ℝ))) ≤
      12 * C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2) *
        ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + (L : ℝ) ^ 2 * Real.sqrt N) := by
    rw [mul_add]
    exact (add_le_add hpart1 hpart2).trans (le_of_eq (by ring))
  have hgB_eq : (g : ℝ) * B_class =
      (1 + 2 * Real.pi * V) *
        (((Nat.divisors δ_U).card : ℝ) *
          (((Nat.divisors γ₁).card : ℝ) *
              ((g : ℝ) * ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
                (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ))))) +
           3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * ((g : ℝ) * Real.sqrt (γ₁ : ℝ)))) := by
    dsimp only [B_class]; ring
  have hbody_nn : 0 ≤
      ((Nat.divisors δ_U).card : ℝ) *
        (((Nat.divisors γ₁).card : ℝ) *
            ((g : ℝ) * ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
              (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ))))) +
         3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) * ((g : ℝ) * Real.sqrt (γ₁ : ℝ))) := by
    have hnn1 : 0 ≤ ((Nat.divisors γ₁).card : ℝ) *
        ((g : ℝ) * ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs γ₁ : ℝ) *
          (((hi + 1 - lo : ℕ) : ℝ) / ((γ₁ : ℝ) * (k_U : ℝ))))) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))))
    have hnn2 : 0 ≤ 3 * ((Nat.divisors γ₁).card : ℝ) ^ 2 * (Real.log (γ₁ : ℝ) + 1) *
        ((g : ℝ) * Real.sqrt (γ₁ : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hlog_nn]))
        (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hnn1 hnn2)
  calc _ ≤ (g : ℝ) * B_class := hnorm_g
    _ = _ := hgB_eq
    _ ≤ (384 * (1 + (|(ϑ : ℝ)| * A) / ((b : ℝ) * M * N))) *
        (12 * C_d ^ 3 * (1 + 4 / ε) * Z ^ (ε / 2) *
          ((Nat.gcd (deltaU ℓ₁ ℓ₂ ℓ₁' ℓ₂' d d' a₁ a₁' a₂).natAbs n₁' : ℝ) + (L : ℝ) ^ 2 * Real.sqrt N)) :=
        mul_le_mul habel hbody hbody_nn (by positivity)
    _ = _ := by ring


end BettinChandee
