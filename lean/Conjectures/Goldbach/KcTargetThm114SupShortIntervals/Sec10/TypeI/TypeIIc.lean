import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIIb
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmF

/-! Block (c) (owner KTc): auxiliary bounds for the Type II part of Proposition 10.20:
the factor of Lemma 10.19 is at most `w(T,l)`, far boxes vanish, the number of contributing
boxes, the number of scales. -/

namespace KcSec10.TypeI

open Finset
open Classical

/-- `((N-Pm) l)^(1/4) X^(1/2) min(1, l/X)^(1/4) ≤ w(T,l)` for `0 < X ≤ Pp`. -/
theorem lem1019_factor_le (N : ℕ) (Pm Pp l X : ℝ) (hPm : Pm ≤ N) (hl : 0 < l) (hX : 0 < X)
    (hXP : X ≤ Pp) :
    (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) * Real.sqrt X * (min 1 (l / X)) ^ ((1 : ℝ) / 4) ≤
      KcThm114.wTl N Pm Pp l := by
  have hNP : 0 ≤ (N : ℝ) - Pm := by linarith
  have hm : min 1 (l / X) ≤ l / X := min_le_right _ _
  have hm0 : 0 ≤ min 1 (l / X) := le_min zero_le_one (by positivity)
  have h4 : (min 1 (l / X)) ^ ((1 : ℝ) / 4) ≤ (l / X) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hm0 hm (by norm_num)
  have hsq : Real.sqrt X = X ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow X
  have hsl : Real.sqrt l = l ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow l
  have key : (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 2) * (l / X) ^ ((1 : ℝ) / 4) =
      l ^ ((1 : ℝ) / 2) * (X * ((N : ℝ) - Pm)) ^ ((1 : ℝ) / 4) := by
    rw [Real.mul_rpow hNP hl.le, Real.div_rpow hl.le hX.le, Real.mul_rpow hX.le hNP]
    have e1 : X ^ ((1 : ℝ) / 2) = X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hX]; norm_num
    have e2 : l ^ ((1 : ℝ) / 2) = l ^ ((1 : ℝ) / 4) * l ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hl]; norm_num
    have hX4 : 0 < X ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hX _
    rw [e1, e2]; field_simp
  calc (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) * Real.sqrt X * (min 1 (l / X)) ^ ((1 : ℝ) / 4)
      ≤ (((N : ℝ) - Pm) * l) ^ ((1 : ℝ) / 4) * Real.sqrt X * (l / X) ^ ((1 : ℝ) / 4) := by
        gcongr
    _ = l ^ ((1 : ℝ) / 2) * (X * ((N : ℝ) - Pm)) ^ ((1 : ℝ) / 4) := by rw [hsq, key]
    _ ≤ l ^ ((1 : ℝ) / 2) * (Pp * ((N : ℝ) - Pm)) ^ ((1 : ℝ) / 4) := by
        gcongr
    _ = KcThm114.wTl N Pm Pp l := by unfold KcThm114.wTl; rw [hsl]

/-- A box with `M₁ M₂ ≥ Pp` or `4 M₁ M₂ < e` contributes nothing when all intervals of `S`
lie in `[e, Pp]`. -/
theorem bilSum_far_zero (N k : ℕ) (lam : ℕ → ℝ) (ζ : ℝ) (M₁ M₂ : ℕ) (β c : ℕ → ℂ)
    (S : Finset ℕ) (J T : ℕ → ℝ × ℝ) (e Pp : ℝ) (hT : ∀ a, (T a).1 < (T a).2)
    (hJ : ∀ a ∈ S, e ≤ (J a).1 ∧ (J a).2 ≤ Pp)
    (hfar : Pp ≤ (M₁ : ℝ) * M₂ ∨ 4 * ((M₁ : ℝ) * M₂) < e) :
    BilSum N k lam ζ M₁ (2 * M₁) M₂ (2 * M₂) β c (Ihat S J T) = 0 := by
  unfold BilSum
  refine sum_eq_zero fun m hm => sum_eq_zero fun n hn => sum_eq_zero fun a ha => ?_
  exfalso
  obtain ⟨_, _, _, h3, h4⟩ := mem_filter.mp ha
  have hm' := mem_Ioc.mp hm
  have hn' := mem_Ioc.mp hn
  by_cases haS : a ∈ S
  · simp only [Ihat, if_pos haS] at h3 h4
    obtain ⟨he, hP⟩ := hJ a haS
    have hlo : (M₁ : ℝ) * M₂ < ((m * n : ℕ) : ℝ) := by
      push_cast
      have : (M₁ : ℝ) < m := by exact_mod_cast hm'.1
      have : (M₂ : ℝ) < n := by exact_mod_cast hn'.1
      nlinarith [Nat.cast_nonneg (α := ℝ) M₁, Nat.cast_nonneg (α := ℝ) M₂]
    have hhi : ((m * n : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * M₂) := by
      push_cast
      have : (m : ℝ) ≤ 2 * M₁ := by exact_mod_cast hm'.2
      have : (n : ℝ) ≤ 2 * M₂ := by exact_mod_cast hn'.2
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    rcases hfar with h | h <;> linarith
  · simp only [Ihat, if_neg haS] at h3 h4
    have := hT a; linarith

/-- The structure `a = ∏ g i` for every `a` with `InA` (not only those `≤ N`). -/
theorem inA_struct {N k : ℕ} {lam : ℕ → ℝ}
    (hsep : ∀ i j : Fin k, i < j → 2 * lam ((i : ℕ) + 1) ≤ lam ((j : ℕ) + 1))
    {a : ℕ} (hA : KcThm26.InA N k lam a) :
    ∃ g : Fin k → ℕ, (∀ i, g i ∈ KcThm26.markSet N k lam i) ∧ a = ∏ i, g i := by
  obtain ⟨hsq, hcard, hone⟩ := hA
  have hex : ∀ i : Fin k, ∃ x, a.primeFactors.filter (fun ℓ => ℓ ∈ KcThm26.markSet N k lam i) = {x} :=
    fun i => Finset.card_eq_one.mp (hone i)
  choose g hg using hex
  have hmem : ∀ i, g i ∈ a.primeFactors ∧ g i ∈ KcThm26.markSet N k lam i := by
    intro i
    have : g i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ KcThm26.markSet N k lam i) := by
      rw [hg i]; exact mem_singleton_self _
    exact mem_filter.mp this
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (markSet_disjoint hsep hne) (hmem i).2 (hij ▸ (hmem j).2)
  have himg : univ.image g = a.primeFactors := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (hmem i).1
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard]
  refine ⟨g, fun i => (hmem i).2, ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq, ← himg, prod_image (fun i _ j _ h => hinj h)]

theorem inA_le_std {N k : ℕ} {B : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ Real.log (N : ℝ)) {a : ℕ}
    (hA : KcThm26.InA N k (KcThm114.stdLam N B) a) :
    (a : ℝ) ≤ Real.log (N : ℝ) ^ (2 * k * (7 : ℝ) ^ k * B) := by
  obtain ⟨g, hg, rfl⟩ := inA_struct (stdLam_sep hB (Real.log_nonneg hL)) hA
  refine le_trans ?_ (prod_exp_le hB hL)
  push_cast
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have := hg i
  unfold KcThm26.markSet at this
  exact (mem_filter.mp this).2.2.2.2

/-- The number of scales of a family is at most `log₂ (max a) + 1`. -/
theorem nScales_le (N k : ℕ) (lam : ℕ → ℝ) (amax : ℝ) (hamax : 1 ≤ amax)
    (ha : ∀ a, KcThm26.InA N k lam a → (a : ℝ) ≤ amax) :
    (nScales N k lam : ℝ) ≤ Real.logb 2 amax + 1 := by
  unfold nScales
  have hsub : (Finset.range (Nat.log 2 N + 2)).filter
      (fun j => (KcThm26.AY N k lam (2 ^ j)).Nonempty) ⊆
      Finset.range (⌊Real.logb 2 amax⌋₊ + 1) := by
    intro j hj
    obtain ⟨_, a, haY⟩ := mem_filter.mp hj
    unfold KcThm26.AY at haY
    obtain ⟨haI, hA⟩ := mem_filter.mp haY
    have h1 : ((2 : ℝ) ^ j) ≤ amax := by
      have : ((2 ^ j : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (mem_Icc.mp haI).1
      push_cast at this
      exact this.trans (ha a hA)
    have h2 : (j : ℝ) ≤ Real.logb 2 amax := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]; exact h1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h2))
  calc (((Finset.range (Nat.log 2 N + 2)).filter
        (fun j => (KcThm26.AY N k lam (2 ^ j)).Nonempty)).card : ℝ)
      ≤ ((Finset.range (⌊Real.logb 2 amax⌋₊ + 1)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (⌊Real.logb 2 amax⌋₊ : ℝ) + 1 := by rw [card_range]; push_cast; ring
    _ ≤ Real.logb 2 amax + 1 := by
        gcongr; exact Nat.floor_le (Real.logb_nonneg (by norm_num) hamax)

/-- Few dyadic `j` with `lo ≤ c 2^j ≤ P`. -/
theorem good_j_card (K : ℕ) (c P lo : ℝ) (hc : 0 < c) (hlo : 0 < lo) :
    ((range K).filter (fun j => lo ≤ c * 2 ^ j ∧ c * 2 ^ j ≤ P)).card ≤
      Nat.log 2 ⌊P / lo⌋₊ + 1 := by
  set A := (range K).filter (fun j => lo ≤ c * 2 ^ j ∧ c * 2 ^ j ≤ P)
  rcases A.eq_empty_or_nonempty with h | hne
  · rw [h]; simp
  set j₀ := A.min' hne
  have hj₀ : j₀ ∈ A := A.min'_mem hne
  have hsub : A ⊆ Icc j₀ (j₀ + Nat.log 2 ⌊P / lo⌋₊) := by
    intro j hj
    have hle : j₀ ≤ j := A.min'_le j hj
    refine mem_Icc.mpr ⟨hle, ?_⟩
    obtain ⟨_, h1, _⟩ := mem_filter.mp hj₀
    obtain ⟨_, _, h2⟩ := mem_filter.mp hj
    have hpow : ((2 ^ (j - j₀) : ℕ) : ℝ) ≤ P / lo := by
      rw [le_div_iff₀ hlo]
      have : (2 : ℝ) ^ j = 2 ^ (j - j₀) * 2 ^ j₀ := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      push_cast
      have hp0 : (0 : ℝ) ≤ 2 ^ (j - j₀) := by positivity
      nlinarith
    have : 2 ^ (j - j₀) ≤ ⌊P / lo⌋₊ := Nat.le_floor hpow
    have := Nat.le_log_of_pow_le (by norm_num) this
    omega
  calc A.card ≤ (Icc j₀ (j₀ + Nat.log 2 ⌊P / lo⌋₊)).card := card_le_card hsub
    _ = Nat.log 2 ⌊P / lo⌋₊ + 1 := by rw [Nat.card_Icc]; omega

end KcSec10.TypeI
