import Mathlib
import Conjectures.Erdos.P731.Part21
import Conjectures.Erdos.P731.Part35
import Conjectures.Erdos.P731.Part37
import Conjectures.Erdos.P731.Part42

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripConcreteTerminalSum ===
section
/-!
# The concrete terminal summation leaves (PRIORITY 1)

This module proves the two explicit terminal Minkowski summation inequalities
`lowerStrip_terminal_sum_bound` / `upperStrip_terminal_sum_bound`
(paper `prop:terminal-contribution` / `eq:terminal-first-small`), uniform in
`z ≥ 1` and eventually in `X`.

The proof follows the terminal/nonterminal split in the paper:

* **(A) reindexing** `terminal_sum_reindex`: the sum over `paperTerminalModes d K`
  of any function of the last digit is a sum over `a ∈ [-K,K] \ {0}`;
* **(B) per-digit sqrt split** `sqrt_saddle_split` plus the two convergent digit
  sums `phiCoeff_digit_sum_le` (`B1`) and `phiCoeff_digit_sqrt_sum_le` (`B2`);
* **(C) saddle balance** `terminal_saddle_scalar_tendsto`, the deep vanishing
  limit tying `Pp^{d+1}/(2Xd)` to `A_{d-1}`;
* **(D) assembly**, `terminal_sum_bound_lower_allz`, valid for all real `z`, from
  which both signed leaves follow.
-/

namespace Erdos731

open Filter Topology
open scoped BigOperators Real

/-- **Terminal coefficient factorization.**  A paper-terminal mode `m` has its only
nonzero Fourier digit in the last coordinate `d`; hence its box coefficient factors as
the zero-mode mass of the first `d-1` coordinates (`A_{d-1}`) times the single last-digit
coefficient.  This is the structural identity behind `eq:terminal-coeff`. -/
theorem terminal_boxCoeff_norm_eq (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1/100)
    (d K : ℕ) (hd : 1 ≤ d) (m : FourierIndex d K) (hm : m ∈ paperTerminalModes d K) :
    ‖boxCoeff eta d K m‖ =
      StripMinorant.Ad eta (d - 1) *
        ‖phiCoeff (StripMinorant.epsj eta d) (concreteDigitInt m d)‖ := by
  obtain ⟨hm, hlast⟩ := mem_paperTerminalModes_iff.mp hm
  -- The first nonzero is at position d-1
  have hfn : firstNonzero m hm = ⟨d - 1, by omega⟩ := by
    apply Fin.ext
    show (firstNonzero m hm).val = d - 1
    omega
  -- The mode is terminal (no nonzero after first)
  have hterm : IsTerminalMode m hm := by
    rw [IsTerminalMode]
    unfold laterNonzeroCoords
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    have hlt := hmem.2
    have hge : (i : ℕ) < d := i.is_lt
    have hfnv : (firstNonzero m hm).val = d - 1 := by omega
    have : (firstNonzero m hm).val < (i : ℕ) := hlt
    omega
  have hsing : nonzeroCoords m = {firstNonzero m hm} := terminal_support_singleton m hm hterm
  unfold boxCoeff
  have hzero : ∀ i : Fin d, i ≠ firstNonzero m hm → fourierDigit m i = 0 := by
    intro i hi
    have := Finset.ext_iff.mp hsing i
    simp [nonzeroCoords] at this
    by_contra h
    exact hi (this.mp h)
  have hprod : ∏ i : Fin d, phiCoeff (StripMinorant.epsj eta (i.val + 1)) (fourierDigit m i) =
    (∏ i : Fin (d - 1), phiCoeff (StripMinorant.epsj eta (i.val + 1)) 0) *
    phiCoeff (StripMinorant.epsj eta d) (fourierDigit m ⟨d - 1, by omega⟩) := by
    have hdpos : 0 < d := hd
    have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
    set last : Fin d := ⟨d - 1, by omega⟩
    let emb : Fin (d - 1) → Fin d := fun i => ⟨i.val, by omega⟩
    have emb_inj : Function.Injective emb := fun x y h => Fin.ext (by simpa [emb] using h)
    have himage : Finset.image emb Finset.univ = Finset.univ \ {last} := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩
        unfold emb at *
        simp [last]
        omega
      · intro hi
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        rfl
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ last)]
    rw [← Finset.sdiff_singleton_eq_erase, ← himage, Finset.prod_image emb_inj.injOn]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : emb i ≠ firstNonzero m hm := by
      rw [hfn]
      unfold emb at *
      simp [last]
      omega
    have := hzero (emb i) hi'
    simp [emb, this]
    ring_nf
    congr 1
    simp [last]
    rw [Nat.add_sub_cancel' hd]
  rw [hprod]
  rw [norm_mul]
  have hdigit : fourierDigit m ⟨d - 1, by omega⟩ = concreteDigitInt m d := by
    unfold concreteDigitInt
    simp [hd]
  rw [hdigit]
  have hprod_norm : ‖∏ i : Fin (d - 1), phiCoeff (StripMinorant.epsj eta (i.val + 1)) 0‖ =
      StripMinorant.Ad eta (d - 1) := by
    have hdpos : 0 < d := hd
    have h_eps_le : ∀ i : Fin (d - 1), StripMinorant.epsj eta (i.val + 1) ≤ 1 / 20 := fun i => by
      have hsq : (((i.val : ℕ) + 1) + 1 : ℝ) ^ 2 ≥ 1 := by
        have h1 : ((i.val : ℕ) + 1) + 1 ≥ 1 := by linarith
        exact one_le_pow₀ (by norm_cast : (1 : ℝ) ≤ ((i.val : ℕ) + 1) + 1)
      have hpos : (0 : ℝ) < 100 * (((i.val : ℕ) + 1) + 1) ^ 2 := by positivity
      calc StripMinorant.epsj eta (i.val + 1)
          = eta / (100 * ((↑(i.val + 1) : ℝ) + 1) ^ 2) := rfl
        _ = eta / (100 * (((i.val : ℕ) + 1) + 1 : ℝ) ^ 2) := by push_cast; ring
        _ ≤ (1 / 100) / 100 := by rw [div_le_div_iff₀ hpos (by positivity)]; nlinarith
        _ = 1 / 10000 := by ring
        _ ≤ 1 / 20 := by norm_num
    have h_real_pos : ∀ i : Fin (d - 1), 0 < 1 / 2 - 4 * StripMinorant.epsj eta (i.val + 1) := fun i => by
      nlinarith [h_eps_le i]
    have h_eps_pos : ∀ i : Fin (d - 1), 0 < StripMinorant.epsj eta (i.val + 1) := fun i => by
      rw [StripMinorant.epsj]; positivity
    rw [Complex.norm_prod]
    simp_rw [phiCoeff_zero _ (h_eps_pos _) (h_eps_le _)]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_real_pos _)]
    unfold StripMinorant.Ad StripMinorant.aj
    rw [Finset.prod_fin_eq_prod_range]
    simp [Finset.prod_ite]
    rw [show (Finset.range (d - 1) |>.filter (fun x => x < d - 1)) = Finset.range (d - 1) by
      ext; simp]
    have : Finset.Icc 1 (d - 1) = Finset.image (fun i => i + 1) (Finset.range (d - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [this, Finset.prod_image (by simp)]
  rw [hprod_norm]

/-- Structural data of a paper-terminal mode: it is nonzero, its leading (and only)
nonzero digit is the last coordinate `⟨d-1⟩`, and every other digit vanishes. -/
theorem paperTerminal_structure (d K : ℕ) (hd : 1 ≤ d) (m : FourierIndex d K)
    (hm : m ∈ paperTerminalModes d K) :
    (∀ i : Fin d, (i : ℕ) ≠ d - 1 → fourierDigit m i = 0) ∧
      concreteDigitInt m d ≠ 0 := by
  obtain ⟨hm0, hlast⟩ := mem_paperTerminalModes_iff.mp hm
  have hfn : firstNonzero m hm0 = ⟨d - 1, by omega⟩ := by
    apply Fin.ext; show (firstNonzero m hm0).val = d - 1; omega
  have hterm : IsTerminalMode m hm0 := by
    rw [IsTerminalMode]; unfold laterNonzeroCoords
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    have hge : (i : ℕ) < d := i.is_lt
    have hfnv : (firstNonzero m hm0).val = d - 1 := by omega
    have : (firstNonzero m hm0).val < (i : ℕ) := hlt
    omega
  have hsing : nonzeroCoords m = {firstNonzero m hm0} := terminal_support_singleton m hm0 hterm
  have hzero : ∀ i : Fin d, i ≠ firstNonzero m hm0 → fourierDigit m i = 0 := by
    intro i hi
    have := Finset.ext_iff.mp hsing i
    simp [nonzeroCoords] at this
    by_contra h; exact hi (this.mp h)
  refine ⟨fun i hi => hzero i ?_, ?_⟩
  · rw [hfn]; intro h; apply hi; rw [h]
  · have hne := fourierDigit_firstNonzero_ne m hm0
    rw [hfn] at hne
    have : concreteDigitInt m d = fourierDigit m ⟨d - 1, by omega⟩ := by
      unfold concreteDigitInt; simp [hd]
    rw [this]; exact hne

/-- The paper-terminal mode with a prescribed nonzero last digit `a ∈ [-K,K]`.
All coordinates but the last decode to `0`; the last decodes to `a`. -/
def terminalMode (d K : ℕ) (a : ℤ) : FourierIndex d K :=
  fun i => if (i : ℕ) = d - 1 then ⟨min (a + K).toNat (2 * K),
      by have := Nat.min_le_right (a + K).toNat (2 * K); omega⟩
    else ⟨K, by omega⟩

/-- Value of `terminalMode` at the last coordinate. -/
theorem terminalMode_val_last (d K : ℕ) (a : ℤ) (i : Fin d) (hi : (i : ℕ) = d - 1) :
    (terminalMode d K a i).val = min (a + K).toNat (2 * K) := by
  unfold terminalMode; rw [if_pos hi]

/-- Value of `terminalMode` away from the last coordinate. -/
theorem terminalMode_val_ne (d K : ℕ) (a : ℤ) (i : Fin d) (hi : (i : ℕ) ≠ d - 1) :
    (terminalMode d K a i).val = K := by
  unfold terminalMode; rw [if_neg hi]

/-- The Fourier digit of `terminalMode` at the last coordinate is `a` (for `a ∈ [-K,K]`). -/
theorem fourierDigit_terminalMode_last (d K : ℕ) (a : ℤ) (i : Fin d) (hi : (i : ℕ) = d - 1)
    (ha : -(K : ℤ) ≤ a) (ha' : a ≤ (K : ℤ)) :
    fourierDigit (terminalMode d K a) i = a := by
  have h0 : 0 ≤ a + K := by linarith
  have h2 : (a + K).toNat ≤ 2 * K := by omega
  have hv : (terminalMode d K a i).val = (a + K).toNat := by
    rw [terminalMode_val_last d K a i hi, Nat.min_eq_left h2]
  unfold fourierDigit
  rw [hv, Int.toNat_of_nonneg h0]; ring

/-- The Fourier digit of `terminalMode` away from the last coordinate is `0`. -/
theorem fourierDigit_terminalMode_ne (d K : ℕ) (a : ℤ) (i : Fin d) (hi : (i : ℕ) ≠ d - 1) :
    fourierDigit (terminalMode d K a) i = 0 := by
  unfold fourierDigit
  rw [terminalMode_val_ne d K a i hi]; ring

/-- The last digit of `terminalMode d K a` is `a`, for `a ∈ [-K,K]`. -/
theorem concreteDigitInt_terminalMode (d K : ℕ) (hd : 1 ≤ d) (a : ℤ)
    (ha : -(K : ℤ) ≤ a) (ha' : a ≤ (K : ℤ)) :
    concreteDigitInt (terminalMode d K a) d = a := by
  unfold concreteDigitInt
  rw [dif_pos ⟨hd, le_refl d⟩]
  exact fourierDigit_terminalMode_last d K a _ rfl ha ha'

/-- `terminalMode d K a` is a paper-terminal mode when `a ≠ 0`, `a ∈ [-K,K]`. -/
theorem terminalMode_mem (d K : ℕ) (hd : 1 ≤ d) (a : ℤ) (ha0 : a ≠ 0)
    (ha : -(K : ℤ) ≤ a) (ha' : a ≤ (K : ℤ)) :
    terminalMode d K a ∈ paperTerminalModes d K := by
  have hlastdig : fourierDigit (terminalMode d K a) (⟨d - 1, by omega⟩ : Fin d) = a :=
    fourierDigit_terminalMode_last d K a _ rfl ha ha'
  have hother : ∀ i : Fin d, (i : ℕ) ≠ d - 1 → fourierDigit (terminalMode d K a) i = 0 :=
    fun i hi => fourierDigit_terminalMode_ne d K a i hi
  have hm0 : terminalMode d K a ≠ zeroFourierIndex d K := by
    intro h
    have hz := fourierDigit_zero d K (⟨d - 1, by omega⟩ : Fin d)
    rw [← h] at hz; rw [hlastdig] at hz; exact ha0 hz
  rw [mem_paperTerminalModes_iff]
  refine ⟨hm0, ?_⟩
  have hlastmem : (⟨d - 1, by omega⟩ : Fin d) ∈ nonzeroCoords (terminalMode d K a) := by
    simp only [nonzeroCoords, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlastdig]; exact ha0
  have hsub : nonzeroCoords (terminalMode d K a) ⊆ {(⟨d - 1, by omega⟩ : Fin d)} := by
    intro i hi
    simp only [nonzeroCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_singleton]
    by_contra hne
    exact hi (hother i (by intro h; apply hne; exact Fin.ext h))
  have hsing : nonzeroCoords (terminalMode d K a) = {(⟨d - 1, by omega⟩ : Fin d)} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hlastmem)
  have hfnz : firstNonzero (terminalMode d K a) hm0 = ⟨d - 1, by omega⟩ := by
    have hmem' : firstNonzero (terminalMode d K a) hm0 ∈ nonzeroCoords (terminalMode d K a) :=
      Finset.min'_mem _ _
    rw [hsing] at hmem'; simpa using hmem'
  rw [hfnz]; show d - 1 + 1 = d; omega

/-- The inverse map: reconstructing a paper-terminal mode from its last digit. -/
theorem terminalMode_concreteDigitInt (d K : ℕ) (hd : 1 ≤ d) (m : FourierIndex d K)
    (hm : m ∈ paperTerminalModes d K) : terminalMode d K (concreteDigitInt m d) = m := by
  obtain ⟨hzero, _hne⟩ := paperTerminal_structure d K hd m hm
  have hmem := abs_concreteDigitInt_le m d
  rw [abs_le] at hmem
  set a := concreteDigitInt m d with ha_def
  funext i
  apply Fin.ext
  by_cases hi : (i : ℕ) = d - 1
  · rw [terminalMode_val_last d K a i hi]
    have hival : i = (⟨d - 1, by omega⟩ : Fin d) := Fin.ext hi
    have hfd : fourierDigit m i = a := by
      rw [ha_def, hival]; unfold concreteDigitInt; rw [dif_pos ⟨hd, le_refl d⟩]
    have e1 : ((m i).val : ℤ) = a + K := by
      have hh := hfd; unfold fourierDigit at hh; linarith
    have hb : (m i).val ≤ 2 * K := by have := (m i).isLt; omega
    omega
  · rw [terminalMode_val_ne d K a i hi]
    have hz : fourierDigit m i = 0 := hzero i hi
    have e1 : ((m i).val : ℤ) = (K : ℤ) := by
      unfold fourierDigit at hz; linarith
    omega

/-- **(A) Reindexing.**  A sum over `paperTerminalModes d K` of any function of the
last digit equals a sum over the nonzero digits `a ∈ [-K,K] \ {0}`. -/
theorem terminal_sum_reindex {M : Type*} [AddCommMonoid M] (d K : ℕ) (hd : 1 ≤ d)
    (F : ℤ → M) :
    ∑ m ∈ paperTerminalModes d K, F (concreteDigitInt m d)
      = ∑ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, F a := by
  apply Finset.sum_bij' (fun m _ => concreteDigitInt m d) (fun a _ => terminalMode d K a)
  · intro m hm
    rw [Finset.mem_erase]
    refine ⟨(paperTerminal_structure d K hd m hm).2, ?_⟩
    rw [Finset.mem_Icc]
    have := abs_concreteDigitInt_le m d
    rw [abs_le] at this; exact this
  · intro a ha
    rw [Finset.mem_erase, Finset.mem_Icc] at ha
    exact terminalMode_mem d K hd a ha.1 ha.2.1 ha.2.2
  · intro m hm
    exact terminalMode_concreteDigitInt d K hd m hm
  · intro a ha
    rw [Finset.mem_erase, Finset.mem_Icc] at ha
    exact concreteDigitInt_terminalMode d K hd a ha.2.1 ha.2.2
  · intro m _; rfl

/-- Subadditivity of the square root. -/
theorem sqrt_add_le' (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
    mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

/-- **(B) per-digit sqrt split.**  Splitting the terminal per-digit weight into a
'saddle' branch `S/√|a|` and a '+2' branch `√2`. -/
theorem terminal_digit_sqrt_le (S c : ℝ) (a : ℤ) (hS : 0 ≤ S) (ha : a ≠ 0) :
    Real.sqrt ((S ^ 2 / |(a : ℝ)| + 2) * c)
      ≤ Real.sqrt c * (S / Real.sqrt |(a : ℝ)| + Real.sqrt 2) := by
  have haR : (0 : ℝ) < |(a : ℝ)| := by
    have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    positivity
  have hbranch : Real.sqrt (S ^ 2 / |(a : ℝ)| + 2) ≤ S / Real.sqrt |(a : ℝ)| + Real.sqrt 2 := by
    refine (sqrt_add_le' _ _ (by positivity) (by norm_num)).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hS]
  rw [Real.sqrt_mul (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left hbranch (Real.sqrt_nonneg c)

/-- The fixed per-digit terminal coefficient budget `4/(2π)² · (½ ε⁻³ ‖ψ''‖_∞)`;
the common bound for both digit sums (`B1`, `B2`). -/
noncomputable def terminalDigitBound (ε : ℝ) : ℝ :=
  4 / (2 * Real.pi) ^ 2 * (1 / 2 * (ε⁻¹) ^ 3 * StripMinorant.bump0DerivSup 2)

lemma terminalDigitBound_nonneg (ε : ℝ) (hε : 0 < ε) : 0 ≤ terminalDigitBound ε := by
  unfold terminalDigitBound
  have : 0 ≤ StripMinorant.bump0DerivSup 2 := StripMinorant.bump0DerivSup_nonneg 2
  positivity

/-- Bound on the sum of `1/a²` over the nonzero digits `a ∈ [-K,K]`. -/
theorem digit_inv_sq_sum_le (K : ℕ) :
    ∑ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, (1 / (a : ℝ) ^ 2) ≤ 4 := by
  have hnat : ∑ n ∈ Finset.Icc 1 K, (1 / ((n : ℝ)) ^ 2) ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (K + 1)
    have hset : Finset.Ioo 0 (K + 1) = Finset.Icc 1 K := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
    rw [hset] at h
    calc ∑ n ∈ Finset.Icc 1 K, (1 / ((n : ℝ)) ^ 2)
        = ∑ n ∈ Finset.Icc 1 K, (((n : ℝ)) ^ 2)⁻¹ := by
          apply Finset.sum_congr rfl; intro n _; rw [one_div]
      _ ≤ 2 / (↑(0:ℕ) + 1) := h
      _ = 2 := by norm_num
  have hsplit : (Finset.Icc (-(K:ℤ)) K).erase 0
      = (Finset.Icc (-(K:ℤ)) (-1)) ∪ (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(K:ℤ)) (-1)) (Finset.Icc 1 K) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_Icc] at hx hx'; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpos : ∑ a ∈ Finset.Icc (1:ℤ) K, (1/(a:ℝ)^2) = ∑ n ∈ Finset.Icc 1 K, (1/((n:ℝ))^2) := by
    apply Finset.sum_bij' (fun (a : ℤ) _ => a.toNat) (fun (n : ℕ) _ => (n:ℤ))
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha; omega
    · intro n hn; simp
    · intro a ha; simp only [Finset.mem_Icc] at ha
      rw [show (a:ℝ) = ((a.toNat : ℕ):ℝ) from by exact_mod_cast (show a = (a.toNat:ℤ) from by omega)]
  have hneg : ∑ a ∈ Finset.Icc (-(K:ℤ)) (-1), (1/(a:ℝ)^2) = ∑ n ∈ Finset.Icc 1 K, (1/((n:ℝ))^2) := by
    apply Finset.sum_bij' (fun (a : ℤ) _ => (-a).toNat) (fun (n : ℕ) _ => -(n:ℤ))
    · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha
      rw [show (((-a).toNat : ℕ) : ℝ) = -(a:ℝ) from by
            exact_mod_cast (show ((-a).toNat:ℤ) = -a from by omega), neg_sq]
  rw [hpos, hneg]; linarith

/-- **(B1) first digit sum.**  The summed terminal coefficient norms over all nonzero
digits `a ∈ [-K,K]`, bounded by the fixed order-2 digit budget.

Strategy: for each `a ≠ 0`, `phiCoeff_norm_le_orderK ε h0 h1 2 a ha` gives
`‖phiCoeff ε a‖ ≤ (1/2·ε⁻³·bump0DerivSup 2)/(2π|a|)²`.  Since `(2π|a|)² = (2π)²·|a|²`
and `|(a:ℝ)|² = (a:ℝ)²`, factor out the constant `(1/2·ε⁻³·bump0DerivSup 2)/(2π)²`
(nonneg) and bound the residual `∑_{a≠0,|a|≤K} 1/(a:ℝ)² ≤ 4` by `digit_inv_sq_sum_le K`.
The result is `4/(2π)²·(1/2·ε⁻³·bump0DerivSup 2) = terminalDigitBound ε` (unfold it). -/
theorem phiCoeff_digit_sum_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) (K : ℕ) :
    ∑ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, ‖phiCoeff ε a‖
      ≤ terminalDigitBound ε := by
  set C2 : ℝ := 1/2 * (ε⁻¹)^3 * StripMinorant.bump0DerivSup 2 with hC2
  have hbnn : 0 ≤ StripMinorant.bump0DerivSup 2 := StripMinorant.bump0DerivSup_nonneg 2
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  have hD2nn : 0 ≤ C2 / (2*Real.pi)^2 := by positivity
  have hterm : ∀ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0,
      ‖phiCoeff ε a‖ ≤ C2 / (2*Real.pi)^2 * (1/(a:ℝ)^2) := by
    intro a ha
    rw [Finset.mem_erase] at ha
    have ha0 : a ≠ 0 := ha.1
    have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha0
    have hb := phiCoeff_norm_le_orderK ε h0 h1 2 a ha0
    have hden : (2*Real.pi*|(a:ℝ)|)^2 = (2*Real.pi)^2*(a:ℝ)^2 := by rw [mul_pow, sq_abs]
    rw [hden] at hb
    have hnum : (1/2 * (ε⁻¹)^(2+1) * StripMinorant.bump0DerivSup 2) = C2 := by rw [hC2]
    rw [hnum] at hb
    refine hb.trans (le_of_eq ?_)
    rw [div_mul_eq_div_div, div_eq_mul_one_div]
  calc ∑ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, ‖phiCoeff ε a‖
      ≤ ∑ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, (C2/(2*Real.pi)^2 * (1/(a:ℝ)^2)) :=
        Finset.sum_le_sum hterm
    _ = C2/(2*Real.pi)^2 * ∑ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, (1/(a:ℝ)^2) := by
        rw [Finset.mul_sum]
    _ ≤ C2/(2*Real.pi)^2 * 4 := mul_le_mul_of_nonneg_left (digit_inv_sq_sum_le K) hD2nn
    _ = terminalDigitBound ε := by unfold terminalDigitBound; rw [hC2]; ring

/-- **(B2) second digit sum.**  The `1/√|a|`-weighted variant, with the same bound
(since `1/√|a| ≤ 1` for `|a| ≥ 1`). -/
theorem phiCoeff_digit_sqrt_sum_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 20) (K : ℕ) :
    ∑ a ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, ‖phiCoeff ε a‖ / Real.sqrt |(a : ℝ)|
      ≤ terminalDigitBound ε := by
  refine le_trans (Finset.sum_le_sum ?_) (phiCoeff_digit_sum_le ε h0 h1 K)
  intro a ha
  rw [Finset.mem_erase] at ha
  have ha0 : a ≠ 0 := ha.1
  have h1a : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs ha0
  have h1s : (1 : ℝ) ≤ Real.sqrt |(a : ℝ)| := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1a
  exact div_le_self (norm_nonneg _) h1s

/-- Telescoping the product scale: `A_D = A_{D-1} · a_D`. -/
lemma Ad_pred_mul (eta : ℝ) (D : ℕ) (hD : 1 ≤ D) :
    StripMinorant.Ad eta D = StripMinorant.Ad eta (D - 1) * StripMinorant.aj eta D := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold StripMinorant.Ad
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ D' + 1)]

/-- Reusable: `√(x^n) = (√x)^n` for `x ≥ 0`. -/
lemma sqrt_natPow_eq (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

/-- Reusable: a polynomial times a geometric factor `(<1)^n` vanishes. -/
lemma poly_geom_tendsto (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) atTop (nhds 0) := by
  have hbase := tendsto_pow_const_mul_const_pow_of_lt_one k hr0.le hr1
  have hshift : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1)) atTop (nhds 0) :=
    hbase.comp (tendsto_add_atTop_nat 1)
  have h2 : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1) * r⁻¹)
      = (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) := by
    funext n; push_cast; rw [pow_succ]; field_simp
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) atTop (nhds (0 * r⁻¹)) := by
    rw [← h2]; exact hshift.mul_const r⁻¹
  simpa using hlim

/-- **(C) Terminal saddle balance (deep leaf).**  The saddle scalar
`√(A_{D-1}·P₊^{D+1}/(X·D))` times the polynomial digit budget vanishes as `X → ∞`.

Paper computation (`eq:terminal-L2 → eq:terminal-first-small → eq:terminal-exponent →
eq:terminal-small`), all at the lower edge, uniform in `z`:

* `P₊ = exp(L/(D+1/4))` with `L = Ldef X = log(2X)`, so `P₊^{D+1}/(2X) =
  exp((3/4)·L/(D+1/4))` (`eq:terminal-first-small`).
* `A_{D-1} ≤ 2^{-(D-1)}` (`StripMinorant.Ad_bounds`), so the saddle scalar squared is
  `≤ 2^{-(D-1)}·exp((3/4)L/(D+1/4))/(X·D)`.
* The exponent is `-(D-1)log2 + (3/4)L/(D+1/4)` (`eq:terminal-exponent`).  Since
  `L/D² → log 2` (`lowerStrip_L_div_d_sq_tendsto`), eventually `L ≤ (7/6)log2·D²`, whence
  `L/(D+1/4) ≤ (7/6)log2·D` and the exponent `≤ log2·D·(-1/4 + (7/6-1)·3/4) = -log2·D/8`
  (`eq:terminal-small`).
* `terminalDigitBound (ε_D) = c·(D+1)^6` is polynomial in `D` (`ε_D = 1/(10000(D+1)²)`),
  and `poly(D)·exp(-log2·D/8) → 0` since `D → ∞` (`lowerStripD_tendsto_atTop`). -/
theorem terminal_saddle_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ =>
      Real.sqrt (StripMinorant.Ad (1 / 100) (lowerStripD X z - 1)
          * lowerStripPp X z ^ (lowerStripD X z + 1) / ((X : ℝ) * (lowerStripD X z : ℝ)))
        * terminalDigitBound (StripMinorant.epsj (1 / 100) (lowerStripD X z)))
      atTop (nhds 0) := by
  set cc : ℝ := 4 / (2*Real.pi)^2 * (1/2 * (10000:ℝ)^3 * StripMinorant.bump0DerivSup 2) with hcc
  have hccnn : 0 ≤ cc := by rw [hcc]; have := StripMinorant.bump0DerivSup_nonneg 2; positivity
  have hDBid : ∀ d : ℕ, terminalDigitBound (StripMinorant.epsj (1/100) d) = cc * ((d:ℝ)+1)^6 := by
    intro d
    have he : (StripMinorant.epsj (1/100) d)⁻¹ = 10000 * ((d:ℝ)+1)^2 := by
      unfold StripMinorant.epsj; rw [inv_div]; ring
    unfold terminalDigitBound; rw [he, hcc]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ : ℝ := Real.exp (-(1/16) * Real.log 2) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by
    have hneg : -(1/16) * Real.log 2 < 0 := by nlinarith [hlog2]
    calc ρ = Real.exp (-(1/16)*Real.log 2) := hρ
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hneg
      _ = 1 := Real.exp_zero
  have hmaj : Tendsto (fun X : ℕ =>
      2 * cc * (((lowerStripD (X:ℝ) z : ℝ)) + 1)^6 * ρ ^ (lowerStripD (X:ℝ) z)) atTop (nhds 0) := by
    have hpg := (poly_geom_tendsto 6 hρ0 hρ1).comp (lowerStripD_tendsto_atTop z)
    have hml := hpg.const_mul (2 * cc)
    simpa [Function.comp, mul_assoc] using hml
  have hev : ∀ᶠ X : ℕ in atTop,
      Real.sqrt (StripMinorant.Ad (1 / 100) (lowerStripD (X:ℝ) z - 1)
          * lowerStripPp (X:ℝ) z ^ (lowerStripD (X:ℝ) z + 1) / ((X : ℝ) * (lowerStripD (X:ℝ) z : ℝ)))
        * terminalDigitBound (StripMinorant.epsj (1 / 100) (lowerStripD (X:ℝ) z))
      ≤ 2 * cc * (((lowerStripD (X:ℝ) z : ℝ)) + 1)^6 * ρ ^ (lowerStripD (X:ℝ) z) := by
    have hLbd : ∀ᶠ X : ℕ in atTop,
        Ldef (X:ℝ) / ((lowerStripD (X:ℝ) z : ℝ))^2 < (7/6) * Real.log 2 :=
      (lowerStrip_L_div_d_sq_tendsto z).eventually_lt_const (by nlinarith)
    filter_upwards [hLbd, (lowerStripD_tendsto_atTop z).eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 1] with X hLrat hd1 hX1
    set d := lowerStripD (X:ℝ) z with hd
    set L := Ldef (X:ℝ) with hLdef
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd1
    have hdpos : (0:ℝ) < (d:ℝ) := by linarith
    have hdne : (d:ℝ) ≠ 0 := hdpos.ne'
    have hden : (0:ℝ) < (d:ℝ) + 1/4 := by linarith
    have hXR : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1
    have hXpos : (0:ℝ) < (X:ℝ) := by linarith
    have hXne : (X:ℝ) ≠ 0 := hXpos.ne'
    have hL : L ≤ (7/6) * Real.log 2 * (d:ℝ)^2 := by
      rw [hLdef]
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2)).mp hLrat
      nlinarith [this]
    have hXe : Real.exp L = 2 * (X:ℝ) := by rw [hLdef]; unfold Ldef; rw [Real.exp_log (by positivity)]
    have hPp : lowerStripPp (X:ℝ) z = Real.exp (L / ((d:ℝ) + 1/4)) := by
      unfold lowerStripPp; rw [← hd, ← hLdef]
    have hAdnn : 0 ≤ StripMinorant.Ad (1/100) (d-1) :=
      (StripMinorant.Ad_pos (by norm_num) (by norm_num) _).le
    have hpow12 : (1/2:ℝ)^(d-1) = 2*(1/2)^d := by
      conv_rhs => rw [show d = (d-1)+1 from by omega, pow_succ]
      ring
    have hAd : StripMinorant.Ad (1/100) (d-1) ≤ 2 * (1/2:ℝ)^d := by
      obtain ⟨C, hC0, hC⟩ := StripMinorant.Ad_bounds (show (0:ℝ) < 1/100 by norm_num) (by norm_num)
      exact le_trans (hC (d-1)).2 (le_of_eq hpow12)
    have hPppow2 : lowerStripPp (X:ℝ) z ^ (d+1) = 2 * (X:ℝ) * Real.exp ((3/4)*L/((d:ℝ)+1/4)) := by
      rw [hPp, ← Real.exp_nat_mul, ← hXe, ← Real.exp_add]
      congr 1; field_simp; push_cast; ring
    have hgeq : StripMinorant.Ad (1/100) (d-1) * lowerStripPp (X:ℝ) z ^ (d+1) / ((X:ℝ)*(d:ℝ))
        = StripMinorant.Ad (1/100) (d-1) * 2 * Real.exp ((3/4)*L/((d:ℝ)+1/4)) / (d:ℝ) := by
      rw [hPppow2]; field_simp
    have hexpb : Real.exp ((3/4)*L/((d:ℝ)+1/4)) ≤ Real.exp ((7/8)*Real.log 2*(d:ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ hden]
      nlinarith [hL, hlog2, hdR]
    have hfinid : 4*(1/2:ℝ)^d*Real.exp ((7/8)*Real.log 2*(d:ℝ)) = (2*ρ^d)^2 := by
      have h12 : (1/2:ℝ)^d = Real.exp (-(Real.log 2)*(d:ℝ)) := by
        rw [show -(Real.log 2)*(d:ℝ) = (d:ℝ)*Real.log (1/2) from by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hρd : ρ^d = Real.exp (-(1/16)*Real.log 2*(d:ℝ)) := by
        rw [hρ, show -(1/16)*Real.log 2*(d:ℝ) = (d:ℝ)*(-(1/16)*Real.log 2) from by ring,
          Real.exp_nat_mul]
      rw [h12, hρd, mul_assoc, ← Real.exp_add,
        show (2*Real.exp (-(1/16)*Real.log 2*(d:ℝ)))^2
            = 4*(Real.exp (-(1/16)*Real.log 2*(d:ℝ)) * Real.exp (-(1/16)*Real.log 2*(d:ℝ))) from by ring,
        ← Real.exp_add,
        show -(Real.log 2)*(d:ℝ) + (7/8)*Real.log 2*(d:ℝ)
            = -(1/16)*Real.log 2*(d:ℝ) + -(1/16)*Real.log 2*(d:ℝ) from by ring]
    have hg4 : StripMinorant.Ad (1 / 100) (d - 1)
          * lowerStripPp (X:ℝ) z ^ (d + 1) / ((X : ℝ) * (d : ℝ))
        ≤ (2 * ρ ^ d) ^ 2 := by
      rw [hgeq]
      calc StripMinorant.Ad (1/100) (d-1) * 2 * Real.exp ((3/4)*L/((d:ℝ)+1/4)) / (d:ℝ)
          ≤ StripMinorant.Ad (1/100) (d-1) * 2 * Real.exp ((3/4)*L/((d:ℝ)+1/4)) := by
            rw [div_le_iff₀ hdpos]
            nlinarith [mul_nonneg (mul_nonneg hAdnn (by norm_num:(0:ℝ)≤2)) (Real.exp_nonneg ((3/4)*L/((d:ℝ)+1/4))), hdR]
        _ ≤ (2*(1/2:ℝ)^d) * 2 * Real.exp ((7/8)*Real.log 2*(d:ℝ)) := by
            have h1 : StripMinorant.Ad (1/100) (d-1) * 2 ≤ (2*(1/2:ℝ)^d)*2 :=
              mul_le_mul_of_nonneg_right hAd (by norm_num)
            exact mul_le_mul h1 hexpb (Real.exp_nonneg _) (by positivity)
        _ = (2*ρ^d)^2 := by linear_combination hfinid
    rw [hDBid d]
    have hsq : Real.sqrt (StripMinorant.Ad (1 / 100) (d - 1)
          * lowerStripPp (X:ℝ) z ^ (d + 1) / ((X : ℝ) * (d : ℝ))) ≤ 2 * ρ^d := by
      calc Real.sqrt _ ≤ Real.sqrt ((2*ρ^d)^2) := Real.sqrt_le_sqrt hg4
        _ = 2 * ρ^d := Real.sqrt_sq (mul_nonneg (by norm_num) (pow_nonneg hρ0.le d))
    calc Real.sqrt (StripMinorant.Ad (1 / 100) (d - 1)
            * lowerStripPp (X:ℝ) z ^ (d + 1) / ((X : ℝ) * (d : ℝ))) * (cc * ((d:ℝ)+1)^6)
        ≤ (2 * ρ^d) * (cc * ((d:ℝ)+1)^6) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg hccnn (by positivity))
      _ = 2 * cc * ((d:ℝ)+1)^6 * ρ^d := by ring
  refine squeeze_zero' ?_ hev hmaj
  exact Filter.Eventually.of_forall (fun X => mul_nonneg (Real.sqrt_nonneg _)
    (terminalDigitBound_nonneg _ (by unfold StripMinorant.epsj; positivity)))

/-- **(aux) Terminal geometric decay.**  `√(A_{D-1})·terminalDigitBound(ε_D) → 0`; the
`√2` ('+2') branch.

Strategy: `A_{D-1} ≤ (1/2)^{D-1}` (`StripMinorant.Ad_bounds`), so
`√(A_{D-1}) ≤ (1/2)^{(D-1)/2}` is geometric in `D`; `terminalDigitBound (ε_D)` with
`ε_D = epsj (1/100) D = 1/(10000(D+1)²)` is polynomial in `D` (`≍ (D+1)^6`).  Since
`lowerStripD_tendsto_atTop z` gives `D → ∞`, `poly(D)·geometric(D) → 0`.  A robust route:
  produce a `C·(D+1)^6·(√(1/2))^{D-1}`-type majorant and use `squeeze_zero` with a
  `tendsto_pow_atTop_nhds_zero`-based polynomial-times-geometric limit (or bound
  `√(A_{D-1}) ≤ √((1/2)^{D-1})` via `Real.sqrt_le_sqrt` and (`StripMinorant.Ad_bounds`)). -/
theorem terminal_aux_tendsto (z : ℝ) :
    Tendsto (fun X : ℕ =>
      Real.sqrt (StripMinorant.Ad (1 / 100) (lowerStripD X z - 1))
        * terminalDigitBound (StripMinorant.epsj (1 / 100) (lowerStripD X z)))
      atTop (nhds 0) := by
  set r : ℝ := Real.sqrt (1/2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr1 : r < 1 := by
    rw [hr, show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr2 : Real.sqrt 2 * r = 1 := by
    rw [hr, ← Real.sqrt_mul (by norm_num)]; norm_num
  set cc : ℝ := 4 / (2*Real.pi)^2 * (1/2 * (10000:ℝ)^3 * StripMinorant.bump0DerivSup 2) with hcc
  have hccnn : 0 ≤ cc := by
    rw [hcc]; have := StripMinorant.bump0DerivSup_nonneg 2; positivity
  have hDBid : ∀ d : ℕ, terminalDigitBound (StripMinorant.epsj (1/100) d) = cc * ((d:ℝ)+1)^6 := by
    intro d
    have he : (StripMinorant.epsj (1/100) d)⁻¹ = 10000 * ((d:ℝ)+1)^2 := by
      unfold StripMinorant.epsj; rw [inv_div]; ring
    unfold terminalDigitBound
    rw [he, hcc]; ring
  have hmaj : Tendsto (fun X : ℕ =>
      Real.sqrt 2 * cc * (((lowerStripD (X:ℝ) z : ℝ)) + 1)^6 * r ^ (lowerStripD (X:ℝ) z))
      atTop (nhds 0) := by
    have hpg := poly_geom_tendsto 6 hr0 hr1
    have hcomp := hpg.comp (lowerStripD_tendsto_atTop z)
    have hml := hcomp.const_mul (Real.sqrt 2 * cc)
    simpa [Function.comp, mul_assoc] using hml
  refine squeeze_zero (fun X => ?_) (fun X => ?_) hmaj
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (terminalDigitBound_nonneg _ (by unfold StripMinorant.epsj; positivity))
  · set d := lowerStripD (X:ℝ) z with hd
    have hAdle : StripMinorant.Ad (1/100) (d-1) ≤ (1/2)^(d-1) := by
      obtain ⟨C, hC0, hC⟩ := StripMinorant.Ad_bounds (show (0:ℝ) < 1/100 by norm_num) (by norm_num)
      exact (hC (d-1)).2
    have hsqle : Real.sqrt (StripMinorant.Ad (1/100) (d-1)) ≤ r ^ (d-1) := by
      have h1 : Real.sqrt (StripMinorant.Ad (1/100) (d-1)) ≤ Real.sqrt ((1/2)^(d-1)) :=
        Real.sqrt_le_sqrt hAdle
      rwa [sqrt_natPow_eq (1/2) (by norm_num)] at h1
    have hgeo : r ^ (d-1) ≤ Real.sqrt 2 * r ^ d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · rw [h0]; simp only [Nat.zero_sub, pow_zero, mul_one]
        rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      · have heq : Real.sqrt 2 * r ^ d = r ^ (d-1) := by
          have hrd : r ^ d = r ^ (d-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hpos]
          rw [hrd, show Real.sqrt 2 * (r^(d-1)*r) = (Real.sqrt 2 * r)*r^(d-1) from by ring,
            hr2, one_mul]
        exact le_of_eq heq.symm
    calc Real.sqrt (StripMinorant.Ad (1/100) (d-1))
            * terminalDigitBound (StripMinorant.epsj (1/100) d)
        ≤ r^(d-1) * (cc * ((d:ℝ)+1)^6) := by
          rw [hDBid d]; exact mul_le_mul_of_nonneg_right hsqle (by positivity)
      _ ≤ (Real.sqrt 2 * r^d) * (cc * ((d:ℝ)+1)^6) :=
          mul_le_mul_of_nonneg_right hgeo (by positivity)
      _ = Real.sqrt 2 * cc * ((d:ℝ)+1)^6 * r^d := by ring

/-- The terminal comparison ratio: what must eventually drop below `√(½ a_D)`. -/
noncomputable def terminalRatio (z : ℝ) (X : ℕ) : ℝ :=
  Real.sqrt (StripMinorant.Ad (1 / 100) (lowerStripD X z - 1)) * Real.sqrt (1 + 2 * Real.pi)
    * (Real.sqrt (lowerStripPp X z ^ (lowerStripD X z + 1) / ((X : ℝ) * (lowerStripD X z : ℝ)))
        + Real.sqrt 2)
    * terminalDigitBound (StripMinorant.epsj (1 / 100) (lowerStripD X z))

/-- The terminal comparison ratio vanishes (combines `C` and `aux`). -/
theorem terminalRatio_tendsto (z : ℝ) : Tendsto (terminalRatio z) atTop (nhds 0) := by
  have hcomb : Tendsto (fun X : ℕ => Real.sqrt (1 + 2 * Real.pi) *
      (Real.sqrt (StripMinorant.Ad (1 / 100) (lowerStripD X z - 1)
            * lowerStripPp X z ^ (lowerStripD X z + 1) / ((X : ℝ) * (lowerStripD X z : ℝ)))
          * terminalDigitBound (StripMinorant.epsj (1 / 100) (lowerStripD X z))
        + Real.sqrt 2 * (Real.sqrt (StripMinorant.Ad (1 / 100) (lowerStripD X z - 1))
          * terminalDigitBound (StripMinorant.epsj (1 / 100) (lowerStripD X z)))))
      atTop (nhds 0) := by
    have h := ((terminal_saddle_tendsto z).add
        ((terminal_aux_tendsto z).const_mul (Real.sqrt 2))).const_mul (Real.sqrt (1 + 2 * Real.pi))
    simpa using h
  refine hcomb.congr (fun X => ?_)
  have hA1 : (0 : ℝ) ≤ StripMinorant.Ad (1 / 100) (lowerStripD X z - 1) :=
    (StripMinorant.Ad_pos (by norm_num) (by norm_num) _).le
  rw [show StripMinorant.Ad (1 / 100) (lowerStripD X z - 1)
        * lowerStripPp X z ^ (lowerStripD X z + 1) / ((X : ℝ) * (lowerStripD X z : ℝ))
      = StripMinorant.Ad (1 / 100) (lowerStripD X z - 1)
        * (lowerStripPp X z ^ (lowerStripD X z + 1) / ((X : ℝ) * (lowerStripD X z : ℝ)))
      from by ring, Real.sqrt_mul hA1]
  unfold terminalRatio
  ring

/-- Abstract algebra of the terminal assembly: the summed upper bound `√Pc·A1·√c·(S+√2)·DB`
is `≤ √M` once the comparison ratio `Rt = √A1·√c·(S+√2)·DB` is `≤ √(½·aj)`. -/
lemma terminal_assembly_ineq (Pc A1 aj c S DB Rt M : ℝ)
    (hPc : 0 ≤ Pc) (hA1 : 0 ≤ A1)
    (hRt : Rt = Real.sqrt A1 * Real.sqrt c * (S + Real.sqrt 2) * DB)
    (hM : Pc * (1 / 2 * (A1 * aj)) ≤ M)
    (hRtb : Rt ≤ Real.sqrt (1 / 2 * aj))
    (sum : ℝ)
    (hsum : sum ≤ Real.sqrt Pc * A1 * Real.sqrt c * (S + Real.sqrt 2) * DB) :
    sum ≤ Real.sqrt M := by
  have hAA : Real.sqrt A1 * Real.sqrt A1 = A1 := Real.mul_self_sqrt hA1
  have key : Real.sqrt Pc * A1 * Real.sqrt c * (S + Real.sqrt 2) * DB
      = Real.sqrt Pc * Real.sqrt A1 * Rt := by
    rw [hRt]; conv_lhs => rw [← hAA]
    ring
  have hfact : Real.sqrt Pc * Real.sqrt A1 * Real.sqrt (1 / 2 * aj)
      = Real.sqrt (Pc * (1 / 2 * (A1 * aj))) := by
    rw [show Pc * (1 / 2 * (A1 * aj)) = Pc * (A1 * (1 / 2 * aj)) from by ring,
      Real.sqrt_mul hPc, Real.sqrt_mul hA1, mul_assoc]
  calc sum ≤ Real.sqrt Pc * A1 * Real.sqrt c * (S + Real.sqrt 2) * DB := hsum
    _ = Real.sqrt Pc * Real.sqrt A1 * Rt := key
    _ ≤ Real.sqrt Pc * Real.sqrt A1 * Real.sqrt (1 / 2 * aj) :=
        mul_le_mul_of_nonneg_left hRtb (by positivity)
    _ = Real.sqrt (Pc * (1 / 2 * (A1 * aj))) := hfact
    _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hM

set_option maxHeartbeats 1000000 in
/-- **(D) Assembly — the lower terminal summation bound, for every real `z`.** -/
theorem terminal_sum_bound_lower_allz (z : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      ∑ m ∈ paperTerminalModes (lowerStripD X z) (lowerStripK X z),
          Real.sqrt ((2 * (1 / (2 * (X : ℝ))) * (lowerStripPp X z) ^ (lowerStripD X z + 1) /
                ((lowerStripD X z : ℝ) * |(concreteDigitInt m (lowerStripD X z) : ℝ)|) + 2)
              * (1 + 2 * Real.pi))
            * Real.sqrt (((lowerStripPrimes X z).card : ℝ)
                * ‖boxCoeff (1 / 100) (lowerStripD X z) (lowerStripK X z) m‖ ^ 2)
        ≤ Real.sqrt (lowerStripM X z) := by
  filter_upwards [(lowerStripD_tendsto_atTop z).eventually_ge_atTop 2,
    Filter.eventually_ge_atTop 1, lowerStripM_sandwich z,
    (terminalRatio_tendsto z).eventually_lt_const (show (0 : ℝ) < 2 / 5 by norm_num)]
    with X hd2 hX1 hMsand hRatioLt
  set D := lowerStripD X z with hD
  set K := lowerStripK X z with hK
  set Pp := lowerStripPp X z with hPp
  set Pc := ((lowerStripPrimes X z).card : ℝ) with hPc
  set M := lowerStripM X z with hM
  set ε := StripMinorant.epsj (1 / 100) D with hε
  set A1 := StripMinorant.Ad (1 / 100) (D - 1) with hA1def
  set DB := terminalDigitBound ε with hDBdef
  set S := Real.sqrt (Pp ^ (D + 1) / ((X : ℝ) * (D : ℝ))) with hSdef
  have hd : 1 ≤ D := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hPppos : 0 < Pp := Real.exp_pos _
  have hPcnn : 0 ≤ Pc := by positivity
  have hA1nn : 0 ≤ A1 := (StripMinorant.Ad_pos (by norm_num) (by norm_num) _).le
  have hεpos : 0 < ε := by rw [hε, StripMinorant.epsj]; positivity
  have hεle : ε ≤ 1 / 20 := by
    rw [hε, StripMinorant.epsj, div_le_iff₀ (by positivity)]
    nlinarith [show (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 from by nlinarith [Nat.cast_nonneg (α := ℝ) D]]
  have hDBnn : 0 ≤ DB := by rw [hDBdef]; exact terminalDigitBound_nonneg ε hεpos
  have hSnn : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = Pp ^ (D + 1) / ((X : ℝ) * (D : ℝ)) := Real.sq_sqrt (by positivity)
  set C := Real.sqrt Pc * A1 * Real.sqrt (1 + 2 * Real.pi) with hCdef
  set Fdig : ℤ → ℝ := fun a => (S / Real.sqrt |(a : ℝ)| + Real.sqrt 2) * ‖phiCoeff ε a‖ with hFdig
  set T := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 with hT
  -- per-mode bound
  have per_mode : ∀ m ∈ paperTerminalModes D K,
      Real.sqrt ((2 * (1 / (2 * (X : ℝ))) * Pp ^ (D + 1) /
            ((D : ℝ) * |(concreteDigitInt m D : ℝ)|) + 2) * (1 + 2 * Real.pi))
          * Real.sqrt (Pc * ‖boxCoeff (1 / 100) D K m‖ ^ 2)
        ≤ C * Fdig (concreteDigitInt m D) := by
    intro m hm
    have ha0 : concreteDigitInt m D ≠ 0 := (paperTerminal_structure D K hd m hm).2
    have haR : (0 : ℝ) < |(concreteDigitInt m D : ℝ)| := by
      have : (concreteDigitInt m D : ℝ) ≠ 0 := by exact_mod_cast ha0
      positivity
    have hbox := terminal_boxCoeff_norm_eq (1 / 100) (by norm_num) (le_refl _) D K hd m hm
    have hrhs2 : Real.sqrt (Pc * ‖boxCoeff (1 / 100) D K m‖ ^ 2)
        = Real.sqrt Pc * (A1 * ‖phiCoeff ε (concreteDigitInt m D)‖) := by
      rw [hbox, Real.sqrt_mul hPcnn, Real.sqrt_sq (mul_nonneg hA1nn (norm_nonneg _))]
    have hcoef : 2 * (1 / (2 * (X : ℝ))) * Pp ^ (D + 1) /
          ((D : ℝ) * |(concreteDigitInt m D : ℝ)|)
        = S ^ 2 / |(concreteDigitInt m D : ℝ)| := by
      rw [hS2]; field_simp
    rw [hcoef, hrhs2]
    have hsplit := terminal_digit_sqrt_le S (1 + 2 * Real.pi) (concreteDigitInt m D) hSnn ha0
    calc Real.sqrt ((S ^ 2 / |(concreteDigitInt m D : ℝ)| + 2) * (1 + 2 * Real.pi))
            * (Real.sqrt Pc * (A1 * ‖phiCoeff ε (concreteDigitInt m D)‖))
        ≤ (Real.sqrt (1 + 2 * Real.pi)
              * (S / Real.sqrt |(concreteDigitInt m D : ℝ)| + Real.sqrt 2))
            * (Real.sqrt Pc * (A1 * ‖phiCoeff ε (concreteDigitInt m D)‖)) :=
          mul_le_mul_of_nonneg_right hsplit
            (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hA1nn (norm_nonneg _)))
      _ = C * Fdig (concreteDigitInt m D) := by rw [hCdef, hFdig]; ring
  -- sum splitting
  have hFsum : ∑ a ∈ T, Fdig a
      = S * (∑ a ∈ T, ‖phiCoeff ε a‖ / Real.sqrt |(a : ℝ)|)
        + Real.sqrt 2 * ∑ a ∈ T, ‖phiCoeff ε a‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _; simp only [hFdig]; ring
  have hUB :
      ∑ m ∈ paperTerminalModes D K,
          Real.sqrt ((2 * (1 / (2 * (X : ℝ))) * Pp ^ (D + 1) /
                ((D : ℝ) * |(concreteDigitInt m D : ℝ)|) + 2) * (1 + 2 * Real.pi))
            * Real.sqrt (Pc * ‖boxCoeff (1 / 100) D K m‖ ^ 2)
        ≤ Real.sqrt Pc * A1 * Real.sqrt (1 + 2 * Real.pi) * (S + Real.sqrt 2) * DB := by
    have hCnn : 0 ≤ C := by
      rw [hCdef]; exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hA1nn) (Real.sqrt_nonneg _)
    have hb1 : ∑ a ∈ T, ‖phiCoeff ε a‖ ≤ DB := by
      rw [hDBdef]; exact phiCoeff_digit_sum_le ε hεpos hεle K
    have hb2 : ∑ a ∈ T, ‖phiCoeff ε a‖ / Real.sqrt |(a : ℝ)| ≤ DB := by
      rw [hDBdef]; exact phiCoeff_digit_sqrt_sum_le ε hεpos hεle K
    calc ∑ m ∈ paperTerminalModes D K, _
        ≤ ∑ m ∈ paperTerminalModes D K, C * Fdig (concreteDigitInt m D) :=
          Finset.sum_le_sum per_mode
      _ = C * ∑ a ∈ T, Fdig a := by
          rw [← Finset.mul_sum, terminal_sum_reindex D K hd Fdig]
      _ = C * (S * (∑ a ∈ T, ‖phiCoeff ε a‖ / Real.sqrt |(a : ℝ)|)
              + Real.sqrt 2 * ∑ a ∈ T, ‖phiCoeff ε a‖) := by rw [hFsum]
      _ ≤ C * (S * DB + Real.sqrt 2 * DB) := by
          apply mul_le_mul_of_nonneg_left _ hCnn
          have h1 := mul_le_mul_of_nonneg_left hb2 hSnn
          have h2 := mul_le_mul_of_nonneg_left hb1 (Real.sqrt_nonneg 2)
          linarith
      _ = Real.sqrt Pc * A1 * Real.sqrt (1 + 2 * Real.pi) * (S + Real.sqrt 2) * DB := by
          rw [hCdef]; ring
  -- lower bound wiring via the abstract algebra lemma
  have hAd : StripMinorant.Ad (1 / 100) D = A1 * StripMinorant.aj (1 / 100) D := by
    rw [hA1def]; exact Ad_pred_mul (1 / 100) D hd
  have hRt : terminalRatio z X
      = Real.sqrt A1 * Real.sqrt (1 + 2 * Real.pi) * (S + Real.sqrt 2) * DB := by
    rw [terminalRatio, ← hD, ← hPp, ← hA1def, ← hSdef, ← hε, ← hDBdef]
  have hajlow : (2 : ℝ) / 5 ≤ Real.sqrt (1 / 2 * StripMinorant.aj (1 / 100) D) := by
    have haj : StripMinorant.aj (1 / 100) D = 1 / 2 - 4 * ε := by rw [hε]; rfl
    have hεsmall : ε ≤ 1 / 10000 := by
      rw [hε, StripMinorant.epsj, div_le_iff₀ (by positivity)]
      nlinarith [show (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 from by nlinarith [Nat.cast_nonneg (α := ℝ) D]]
    have h25 : (2 : ℝ) / 5 = Real.sqrt ((2 / 5) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    rw [h25]; apply Real.sqrt_le_sqrt
    rw [haj]; nlinarith [hεpos, hεsmall]
  have hRtb : terminalRatio z X ≤ Real.sqrt (1 / 2 * StripMinorant.aj (1 / 100) D) :=
    le_trans (le_of_lt hRatioLt) hajlow
  have hMle : Pc * (1 / 2 * (A1 * StripMinorant.aj (1 / 100) D)) ≤ M := by
    rw [← hAd]; exact hMsand.1
  exact terminal_assembly_ineq Pc A1 (StripMinorant.aj (1 / 100) D) (1 + 2 * Real.pi) S DB
    (terminalRatio z X) M hPcnn hA1nn hRt hMle hRtb _ hUB


/-! ### Signed-`z` symmetry: every upper-edge datum is a lower-edge datum at `-z`. -/

lemma upperStripU_eq_lower (X z : ℝ) : upperStripU X z = lowerStripU X (-z) := by
  unfold upperStripU lowerStripU; ring

lemma upperStripD_eq_lower (X z : ℝ) : upperStripD X z = lowerStripD X (-z) := by
  unfold upperStripD lowerStripD; rw [upperStripU_eq_lower]

lemma upperStripPp_eq_lower (X z : ℝ) : upperStripPp X z = lowerStripPp X (-z) := by
  unfold upperStripPp lowerStripPp; rw [upperStripD_eq_lower]

lemma upperStripPm_eq_lower (X z : ℝ) : upperStripPm X z = lowerStripPm X (-z) := by
  unfold upperStripPm lowerStripPm; rw [upperStripD_eq_lower]

lemma upperStripK_eq_lower (X z : ℝ) : upperStripK X z = lowerStripK X (-z) := by
  unfold upperStripK lowerStripK; rw [upperStripPp_eq_lower]

lemma upperStripPrimes_eq_lower (X z : ℝ) : upperStripPrimes X z = lowerStripPrimes X (-z) := by
  unfold upperStripPrimes lowerStripPrimes; rw [upperStripPm_eq_lower, upperStripPp_eq_lower]

lemma upperStripM_eq_lower (X z : ℝ) : upperStripM X z = lowerStripM X (-z) := by
  unfold upperStripM lowerStripM; rw [upperStripPrimes_eq_lower, upperStripD_eq_lower]

/-- **Lower terminal-family summation inequality.** -/
theorem lowerStrip_terminal_sum_bound :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      ∑ m ∈ paperTerminalModes (lowerStripD X z) (lowerStripK X z),
          Real.sqrt ((2 * (1 / (2 * (X:ℝ))) * (lowerStripPp X z) ^ (lowerStripD X z + 1) /
                ((lowerStripD X z : ℝ) * |(concreteDigitInt m (lowerStripD X z) : ℝ)|) + 2)
              * (1 + 2 * Real.pi))
            * Real.sqrt (((lowerStripPrimes X z).card : ℝ)
                * ‖boxCoeff (1/100) (lowerStripD X z) (lowerStripK X z) m‖ ^ 2)
        ≤ Ct * Real.sqrt (lowerStripM X z) := by
  refine ⟨1, zero_le_one, fun z _ => ?_⟩
  filter_upwards [terminal_sum_bound_lower_allz z] with X hX
  rw [one_mul]; exact hX

/-- **Upper terminal-family summation inequality** (via the signed-`z` symmetry
`upper _ z = lower _ (-z)`). -/
theorem upperStrip_terminal_sum_bound :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ z : ℝ, 1 ≤ z → ∀ᶠ X : ℕ in atTop,
      ∑ m ∈ paperTerminalModes (upperStripD X z) (upperStripK X z),
          Real.sqrt ((2 * (1 / (2 * (X:ℝ))) * (upperStripPp X z) ^ (upperStripD X z + 1) /
                ((upperStripD X z : ℝ) * |(concreteDigitInt m (upperStripD X z) : ℝ)|) + 2)
              * (1 + 2 * Real.pi))
            * Real.sqrt (((upperStripPrimes X z).card : ℝ)
                * ‖boxCoeff (1/100) (upperStripD X z) (upperStripK X z) m‖ ^ 2)
        ≤ Ct * Real.sqrt (upperStripM X z) := by
  refine ⟨1, zero_le_one, fun z _ => ?_⟩
  filter_upwards [terminal_sum_bound_lower_allz (-z)] with X hX
  rw [one_mul]
  rw [upperStripD_eq_lower, upperStripK_eq_lower, upperStripPp_eq_lower,
    upperStripPrimes_eq_lower, upperStripM_eq_lower]
  exact hX

end Erdos731
end
