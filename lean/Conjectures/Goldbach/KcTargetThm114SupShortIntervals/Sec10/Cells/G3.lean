import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! The third test (G3) of Section A.10 and Lemma 10.16 (its exceptional set has small
measure).  Block (e), owner KTe.

Parseval's identity for a trigonometric polynomial with distinct integer frequencies on
`[0,1]`, Chebyshev's inequality, and the union over the divisors `b`, the integers `l` and the
points `ξ` of the grid `X`. -/

namespace KcSec10.Cells

open Finset MeasureTheory
open Classical

/-- `e(x) = exp(2 π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma conj_eC (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  simp

lemma continuous_eC_mul (n : ℝ) : Continuous fun x : ℝ => eC (n * x) := by
  unfold eC; fun_prop

lemma integral_eC_int (k : ℤ) :
    (∫ x in (0 : ℝ)..1, eC ((k : ℝ) * x)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have e1 : (fun x : ℝ => eC ((k : ℝ) * x)) =
        fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * x) := by
      funext x; unfold eC; congr 1; push_cast; ring
    rw [e1, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; ring
    rw [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, h1, Complex.exp_zero]
    simp

/-- Parseval's identity on `[0,1]` for distinct integer frequencies. -/
theorem parseval (C : Finset ℕ) (n : ℕ → ℤ) (hn : Set.InjOn n C) (c : ℕ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖∑ a ∈ C, c a * eC ((n a : ℝ) * x)‖ ^ 2) = ∑ a ∈ C, ‖c a‖ ^ 2 := by
  have hpt : ∀ x : ℝ, ((‖∑ a ∈ C, c a * eC ((n a : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ C, ∑ b ∈ C, c a * (starRingEnd ℂ) (c b) * eC (((n a - n b : ℤ) : ℝ) * x) := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, conj_eC]
    have : ((n a - n b : ℤ) : ℝ) * x = (n a : ℝ) * x + -((n b : ℝ) * x) := by push_cast; ring
    rw [this, eC_add]; ring
  have hcomplex : (∫ x in (0 : ℝ)..1, ((‖∑ a ∈ C, c a * eC ((n a : ℝ) * x)‖ ^ 2 : ℝ) : ℂ)) =
      ((∑ a ∈ C, ‖c a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single a]
        · rw [intervalIntegral.integral_const_mul, integral_eC_int]
          simp only [sub_self, if_true]
          rw [mul_one, Complex.mul_conj']
        · intro b hb hba
          rw [intervalIntegral.integral_const_mul, integral_eC_int]
          have : n a - n b ≠ 0 := by
            intro h
            exact hba (hn hb ha (by linarith))
          simp [this]
        · intro h; exact absurd ha h
      · intro b _
        exact (continuous_const.mul (continuous_eC_mul _)).intervalIntegrable _ _
    · intro a _
      refine (continuous_finsetSum _ fun b _ => ?_).intervalIntegrable _ _
      exact continuous_const.mul (continuous_eC_mul _)
  rw [intervalIntegral.integral_ofReal] at hcomplex
  exact_mod_cast hcomplex

/-- Chebyshev's inequality after Parseval: the set of `ρ ∈ [0,1]` where the trigonometric
polynomial exceeds `ε` has measure at most `∑ |c_a|² / ε²`. -/
theorem large_values_measure (C : Finset ℕ) (n : ℕ → ℤ) (hn : Set.InjOn n C) (c : ℕ → ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ε < ‖∑ a ∈ C, c a * eC ((n a : ℝ) * ρ)‖}) ≤
      (∑ a ∈ C, ‖c a‖ ^ 2) / ε ^ 2 := by
  set P : ℝ → ℂ := fun ρ => ∑ a ∈ C, c a * eC ((n a : ℝ) * ρ)
  set f : ℝ → ℝ := fun ρ => ‖P ρ‖ ^ 2
  have hPc : Continuous P := continuous_finsetSum _ fun a _ =>
    continuous_const.mul (continuous_eC_mul _)
  have hfc : Continuous f := (continuous_norm.comp hPc).pow 2
  set μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hint : Integrable f μ := hfc.integrableOn_Icc
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun x => by positivity) hint (ε ^ 2)
  have hI : ∫ x, f x ∂μ = ∑ a ∈ C, ‖c a‖ ^ 2 := by
    simp only [μ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact parseval C n hn c
  rw [hI] at hmk
  have hmeas : μ.real {x | ε ^ 2 ≤ f x} =
      volume.real ({x | ε ^ 2 ≤ f x} ∩ Set.Icc (0 : ℝ) 1) := by
    simp only [μ, measureReal_def]
    rw [Measure.restrict_apply' measurableSet_Icc]
  have hsub : Set.Icc (0 : ℝ) 1 ∩ {ρ | ε < ‖P ρ‖} ⊆ {x | ε ^ 2 ≤ f x} ∩ Set.Icc (0 : ℝ) 1 := by
    intro x ⟨hx1, hx2⟩
    refine ⟨?_, hx1⟩
    simp only [Set.mem_ofPred_eq, f] at hx2 ⊢
    nlinarith
  have hfin : volume ({x | ε ^ 2 ≤ f x} ∩ Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    simp
  have hmono := measureReal_mono hsub hfin
  rw [le_div_iff₀ (by positivity)]
  calc volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ε < ‖P ρ‖}) * ε ^ 2
      ≤ volume.real ({x | ε ^ 2 ≤ f x} ∩ Set.Icc (0 : ℝ) 1) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hmono (by positivity)
    _ = ε ^ 2 * μ.real {x | ε ^ 2 ≤ f x} := by rw [hmeas, mul_comm]
    _ ≤ _ := hmk

/-! ## The test (G3) -/

/-- `K₀ = 2 d₁ + 2`. -/
noncomputable def K0of (d₁ : ℝ) : ℝ := 2 * d₁ + 2

/-- The step `δ_X = L^(-4K₀-γ₀-3)` of the grid `X`. -/
noncomputable def deltaX (N : ℕ) (d₁ γ₀ : ℝ) : ℝ :=
  Real.log (N : ℝ) ^ (-4 * K0of d₁ - γ₀ - 3)

/-- The grid point `ξ_j = 1/32 + j δ_X`. -/
noncomputable def xiG (N : ℕ) (d₁ γ₀ : ℝ) (j : ℕ) : ℝ := 1 / 32 + (j : ℝ) * deltaX N d₁ γ₀

/-- `N_b`: the multipliers of the scale compatible with `b` (their windows meet that of `b`);
`ϖ(N_b) = ν_Y(b)`. -/
noncomputable def Nb (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y b : ℕ) : Finset ℕ :=
  (KcThm26.AY N k lam Y).filter (fun a => KcThm114.WindowsMeet N T b a)

/-- The trigonometric sum of (G3): `∑_{a ∈ N_b} ϖ(a) e(l P_a ξ / X) e(l d a ρ)`. -/
noncomputable def G3sum (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (X : ℝ)
    (b d l : ℕ) (ξ ρ : ℝ) : ℂ :=
  ∑ a ∈ Nb N k lam T Y b,
    ((KcThm114.varpi N k lam a : ℂ) * eC ((l : ℝ) * (T a).1 * ξ / X)) *
      eC ((((l * d * a : ℕ) : ℤ) : ℝ) * ρ)

/-- The test (G3) for a label `c` and a real number `ρ`. -/
def G3 (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ) (d₁ γ₀ X : ℝ) (c : ℕ)
    (ρ : ℝ) : Prop :=
  ∀ b ∈ KcThm26.AY N k lam Y, b ∣ c → D ≤ c / b → c / b < 2 * D →
  ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Real.log (N : ℝ) ^ (2 * K0of d₁) →
  ∀ j : ℕ, (j : ℝ) ≤ 8 / deltaX N d₁ γ₀ →
    ‖G3sum N k lam T Y X b (c / b) l (xiG N d₁ γ₀ j) ρ‖ ≤ Real.log (N : ℝ) ^ (-(2 * K0of d₁))

lemma varpi_nonneg (N k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : 0 ≤ KcThm114.varpi N k lam a := by
  unfold KcThm114.varpi
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => ?_
  have h1 : 0 ≤ ∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  positivity

/-- The divisors `b` of the label that enter (G3). -/
noncomputable def G3divs (N k : ℕ) (lam : ℕ → ℝ) (Y D c : ℕ) : Finset ℕ :=
  (KcThm26.AY N k lam Y).filter (fun b => b ∣ c ∧ D ≤ c / b ∧ c / b < 2 * D)

/-- **Lemma 10.16, measure, general form.**  If `ϖ ≤ Δ` on the scale and `ϖ(A ∩ [Y,4Y]) ≤ 1`,
the set of `ρ ∈ [0,1]` for which `c` and `ρ` fail (G3) has measure at most
`#b · L^(2K₀) · (8/δ_X + 1) · Δ L^(4K₀)`. -/
theorem lemma1016_measure_gen (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ)
    (d₁ γ₀ X : ℝ) (c : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ Real.log (N : ℝ)) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hmax : ∀ a ∈ KcThm26.AY N k lam Y, KcThm114.varpi N k lam a ≤ Δ)
    (hsum : ∑ a ∈ KcThm26.AY N k lam Y, KcThm114.varpi N k lam a ≤ 1) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ G3 N k lam T Y D d₁ γ₀ X c ρ}) ≤
      ((G3divs N k lam Y D c).card : ℝ) * Real.log (N : ℝ) ^ (2 * K0of d₁) *
        (8 / deltaX N d₁ γ₀ + 1) * (Δ / (Real.log (N : ℝ) ^ (-(2 * K0of d₁))) ^ 2) := by
  set L := Real.log (N : ℝ)
  set ε := L ^ (-(2 * K0of d₁))
  have hε : 0 < ε := Real.rpow_pos_of_pos (by linarith) _
  set Bs := G3divs N k lam Y D c
  set Ls := Finset.Icc 1 ⌊L ^ (2 * K0of d₁)⌋₊
  set Js := Finset.range (⌊8 / deltaX N d₁ γ₀⌋₊ + 1)
  set I := Bs ×ˢ Ls ×ˢ Js
  set piece : ℕ × ℕ × ℕ → Set ℝ := fun t => Set.Icc (0 : ℝ) 1 ∩
    {ρ | ε < ‖G3sum N k lam T Y X t.1 (c / t.1) t.2.1 (xiG N d₁ γ₀ t.2.2) ρ‖}
  set m := Δ / ε ^ 2
  have hm : 0 ≤ m := by positivity
  -- inclusion
  have hsub : Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ G3 N k lam T Y D d₁ γ₀ X c ρ} ⊆ ⋃ t ∈ I, piece t := by
    intro ρ ⟨hρ, hbad⟩
    simp only [Set.mem_ofPred_eq, G3, not_forall, not_le] at hbad
    obtain ⟨b, hb, hbc, hD1, hD2, l, hl1, hl2, j, hj, hgt⟩ := hbad
    refine Set.mem_iUnion₂.mpr ⟨(b, l, j), ?_, ⟨hρ, hgt⟩⟩
    simp only [I, Bs, Ls, Js, G3divs, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_range]
    refine ⟨⟨hb, hbc, hD1, hD2⟩, ⟨hl1, Nat.le_floor hl2⟩, Nat.lt_succ_of_le (Nat.le_floor hj)⟩
  -- each piece
  have hpiece : ∀ t ∈ I, volume (piece t) ≤ ENNReal.ofReal m := by
    intro t ht
    simp only [I, Bs, G3divs, Finset.mem_product, Finset.mem_filter] at ht
    obtain ⟨⟨hb, _, hD1, _⟩, hl, _⟩ := ht
    have hl1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp hl).1
    have hd : 1 ≤ c / t.1 := le_trans hD hD1
    have hinj : Set.InjOn (fun a : ℕ => (((t.2.1 * (c / t.1) * a : ℕ) : ℤ))) (Nb N k lam T Y t.1) := by
      intro a _ a' _ h
      simp only [Nat.cast_inj] at h
      have hpos : 0 < t.2.1 * (c / t.1) := Nat.mul_pos hl1 hd
      exact Nat.eq_of_mul_eq_mul_left hpos h
    have hlv := large_values_measure (Nb N k lam T Y t.1)
      (fun a : ℕ => (((t.2.1 * (c / t.1) * a : ℕ) : ℤ))) hinj
      (fun a => (KcThm114.varpi N k lam a : ℂ) *
        eC ((t.2.1 : ℝ) * (T a).1 * xiG N d₁ γ₀ t.2.2 / X)) ε hε
    have hcoef : ∑ a ∈ Nb N k lam T Y t.1,
        ‖(KcThm114.varpi N k lam a : ℂ) * eC ((t.2.1 : ℝ) * (T a).1 * xiG N d₁ γ₀ t.2.2 / X)‖ ^ 2
          ≤ Δ := by
      have hNsub : Nb N k lam T Y t.1 ⊆ KcThm26.AY N k lam Y := by
        unfold Nb; exact Finset.filter_subset _ _
      calc _ = ∑ a ∈ Nb N k lam T Y t.1, KcThm114.varpi N k lam a ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (varpi_nonneg _ _ _ _)]
        _ ≤ ∑ a ∈ Nb N k lam T Y t.1, Δ * KcThm114.varpi N k lam a := by
            refine Finset.sum_le_sum fun a ha => ?_
            have h0 := varpi_nonneg N k lam a
            have h1 := hmax a (hNsub ha)
            nlinarith
        _ = Δ * ∑ a ∈ Nb N k lam T Y t.1, KcThm114.varpi N k lam a := by rw [Finset.mul_sum]
        _ ≤ Δ * ∑ a ∈ KcThm26.AY N k lam Y, KcThm114.varpi N k lam a :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hNsub
              fun a _ _ => varpi_nonneg _ _ _ _) hΔ
        _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left hsum hΔ
        _ = Δ := mul_one Δ
    have hreal : volume.real (piece t) ≤ m := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hcoef (by positivity))
      exact hlv
    have hfin : volume (piece t) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal
  have htot : volume (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ G3 N k lam T Y D d₁ γ₀ X c ρ}) ≤
      ENNReal.ofReal ((I.card : ℝ) * m) := by
    calc _ ≤ volume (⋃ t ∈ I, piece t) := measure_mono hsub
      _ ≤ ∑ t ∈ I, volume (piece t) := measure_biUnion_finset_le I piece
      _ ≤ ∑ t ∈ I, ENNReal.ofReal m := Finset.sum_le_sum hpiece
      _ = ENNReal.ofReal ((I.card : ℝ) * m) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  have hcard : (I.card : ℝ) ≤ (Bs.card : ℝ) * L ^ (2 * K0of d₁) * (8 / deltaX N d₁ γ₀ + 1) := by
    have hδ : 0 < deltaX N d₁ γ₀ := Real.rpow_pos_of_pos (by linarith) _
    simp only [I, Finset.card_product, Nat.cast_mul]
    have hLs : (Ls.card : ℝ) ≤ L ^ (2 * K0of d₁) := by
      simp only [Ls, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    have hJs : (Js.card : ℝ) ≤ 8 / deltaX N d₁ γ₀ + 1 := by
      simp only [Js, Finset.card_range, Nat.cast_add, Nat.cast_one]
      have := Nat.floor_le (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 8) hδ))
      linarith
    have h0 : (0 : ℝ) ≤ Bs.card := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ Ls.card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ Js.card := Nat.cast_nonneg _
    calc (Bs.card : ℝ) * ((Ls.card : ℝ) * (Js.card : ℝ))
        ≤ (Bs.card : ℝ) * (L ^ (2 * K0of d₁) * (8 / deltaX N d₁ γ₀ + 1)) := by
          apply mul_le_mul_of_nonneg_left _ h0
          exact mul_le_mul hLs hJs h2 (Real.rpow_nonneg (by linarith) _)
      _ = _ := by ring
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by
    have hδ : 0 < deltaX N d₁ γ₀ := Real.rpow_pos_of_pos (by linarith) _
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ L by linarith) (2 * K0of d₁)
    positivity) (htot.trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_right hcard hm

/-- **Lemma 10.16 (measure).**  With at most `2^k L^(kι)` divisors `b` and `ϖ ≤ 2 L^(-B)` on the
scale (the bound `Δ ≤ 2 L^(-B)` after (A.3)), the set of `ρ ∈ [0,1]` for which `c` and `ρ` fail
(G3) has measure at most `2^(k+5) L^(kι + 10K₀ + γ₀ + 3 - B)`. -/
theorem lemma1016_measure (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y D : ℕ)
    (d₁ γ₀ X ι B : ℝ) (hd₁ : 0 ≤ d₁) (hγ₀ : 0 ≤ γ₀) (c : ℕ) (hD : 1 ≤ D)
    (hL : 1 ≤ Real.log (N : ℝ))
    (hcard : ((G3divs N k lam Y D c).card : ℝ) ≤ 2 ^ k * Real.log (N : ℝ) ^ ((k : ℝ) * ι))
    (hmax : ∀ a ∈ KcThm26.AY N k lam Y, KcThm114.varpi N k lam a ≤ 2 * Real.log (N : ℝ) ^ (-B))
    (hsum : ∑ a ∈ KcThm26.AY N k lam Y, KcThm114.varpi N k lam a ≤ 1) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ G3 N k lam T Y D d₁ γ₀ X c ρ}) ≤
      2 ^ (k + 5) * Real.log (N : ℝ) ^ ((k : ℝ) * ι + 10 * K0of d₁ + γ₀ + 3 - B) := by
  set L := Real.log (N : ℝ)
  have hL0 : 0 < L := by linarith
  set K := K0of d₁
  have hK : 0 ≤ K := by simp only [K, K0of]; linarith
  have hΔ : 0 ≤ 2 * L ^ (-B) := by positivity
  have hgen := lemma1016_measure_gen N k lam T Y D d₁ γ₀ X c hD hL _ hΔ hmax hsum
  refine hgen.trans ?_
  set δ := deltaX N d₁ γ₀
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hδL : δ * L ^ (4 * K + γ₀ + 3) = 1 := by
    simp only [δ, deltaX]
    rw [← Real.rpow_add hL0]
    have : -4 * K0of d₁ - γ₀ - 3 + (4 * K + γ₀ + 3) = 0 := by simp only [K]; ring
    rw [this, Real.rpow_zero]
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h8 : 8 / δ + 1 ≤ 9 * L ^ (4 * K + γ₀ + 3) := by
    have hinv : 1 / δ = L ^ (4 * K + γ₀ + 3) := by
      rw [div_eq_iff hδ.ne', mul_comm, hδL]
    have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    calc 8 / δ + 1 ≤ 8 / δ + 1 / δ := by linarith
      _ = 9 * (1 / δ) := by ring
      _ = _ := by rw [hinv]
  have hε : (L ^ (-(2 * K))) ^ 2 * L ^ (4 * K) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    have : -(2 * K) * ((2 : ℕ) : ℝ) + 4 * K = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  have hεpos : 0 < (L ^ (-(2 * K))) ^ 2 := by positivity
  have hdiv : 2 * L ^ (-B) / (L ^ (-(2 * K))) ^ 2 = 2 * L ^ (-B) * L ^ (4 * K) := by
    rw [div_eq_iff hεpos.ne']
    calc 2 * L ^ (-B) = 2 * L ^ (-B) * ((L ^ (-(2 * K))) ^ 2 * L ^ (4 * K)) := by rw [hε, mul_one]
      _ = _ := by ring
  have hexp : L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) * L ^ (4 * K) =
      L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1; ring
  rw [hdiv]
  have hA : 0 ≤ L ^ (2 * K) := by positivity
  have hB : 0 ≤ 2 * L ^ (-B) * L ^ (4 * K) := by positivity
  calc ((G3divs N k lam Y D c).card : ℝ) * L ^ (2 * K) * (8 / δ + 1) * (2 * L ^ (-B) * L ^ (4 * K))
      ≤ (2 ^ k * L ^ ((k : ℝ) * ι)) * L ^ (2 * K) * (9 * L ^ (4 * K + γ₀ + 3)) *
          (2 * L ^ (-B) * L ^ (4 * K)) := by
        gcongr
    _ = 18 * 2 ^ k * (L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) *
          L ^ (4 * K)) := by ring
    _ ≤ 2 ^ (k + 5) * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
        rw [hexp, pow_add]
        have : (0 : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by positivity
        nlinarith

end KcSec10.Cells
