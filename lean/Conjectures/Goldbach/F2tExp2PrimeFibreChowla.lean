import Mathlib
import Conjectures.Goldbach.F2tExp2CorrChar2Chowla

/-
The prime-fibre bound and auxiliary estimates below adapt the formalization by
HY Wang, nap, and xiaodu121 in Part29dQuadrantExp2AssemblyFq at upstream
revision 803a6f8d0d9f157610ca05c3546fde8986cb969a, with the Goldbach port
by danbaofan666 providing the verified foundational results.
https://github.com/CappuChira/fq-char2-full-chowla-collapse/pull/1

MIT License

Copyright (c) 2026 CappuChira

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace GoldbachF2tPrimeFibre

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C
open GoldbachF2tExp2CorrAux.Part27b2CS
open GoldbachF2tExp2CorrAux.Part27b2D
open GoldbachF2tExp2CorrAux.Part29a
open GoldbachF2tExp2CorrAux.Part29b
open GoldbachF2tExp2CorrAux.Part29c1
open scoped Classical
open GoldbachF2tExp2CorrAux.Part29d

section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]


omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one_29d {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ


private theorem one_le_log_of_three_le {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this


private noncomputable def badDensityConstK (K : Type*) [Field K] [Fintype K] [CharP K 2] (L : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  1 + (L : ℝ) * (Csqf + 1 + 10 * Cband)

private theorem badDensityConstK_pos (L : ℕ) : 0 < badDensityConstK K L := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  unfold badDensityConstK; dsimp only; positivity


private theorem exp2_odd_bad_density_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : Exp2LargeMParams K h m) :
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := badDensityConstK K L
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ (m + 1) ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) := by
    refine le_trans ?_ h1m_le
    exact one_div_le_one_div_of_le hm_pos (by nlinarith)
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) := by
    refine le_trans ?_ h1m_le
    exact one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log
    dsimp only [Cband]; nlinarith
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hE2 := P.hK2_le; have hm49 := P.hm49; have hmH := P.hmH
  have hκ1 := P.hκ1; have hj2 := P.hj2_1

  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2)
        ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hd := density_isBadColOddK (K := K) (h := h) (m := m) (κ₀ := P.κ₀) (j₂ := P.j₂)
    (K_gap := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2) (by omega) (by omega) hE2 hα2_pos
  have htop := hband_div (2 * P.κ₀ + P.j₂ + 2) (m - (2 * P.κ₀ + P.j₂))
    (by push_cast; linarith) (by omega) (by omega)
  have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2)
    ((m - (2 * P.κ₀ + P.j₂)) / 2)
    (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
        have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by
          exact_mod_cast this
        linarith) (by omega) (by omega)
  have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := P.hqκ.trans h1m4_le
  have hrkt := P.hrk2.trans h1m_le
  refine hd.trans ?_
  calc _ ≤ Real.log (m : ℝ) / (m : ℝ) + (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
          Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
          5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
        refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        linarith [hsqf_term, hrkt, htop, hmid]
    _ = Cδ * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [Cδ, badDensityConstK, Csqf, Cband]; ring

private theorem prime_fibre_bound
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      (∑ P ∈ monicIrredFinsetK K m, |(oddFibreSumK h m P : ℝ)| / (qK K : ℝ) ^ (m + 1)) / (Iq K m : ℝ) ≤
        C * Real.log (m : ℝ) / (m : ℝ) := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set Cδ : ℝ := badDensityConstK K L
  set CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L))
  have hCδ_pos : 0 < Cδ := badDensityConstK_pos L
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (M₀ : ℝ) / Real.log 2
  set C : ℝ := Cδ + Real.sqrt (2 * CL2) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun m hm2 => ?_⟩
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hIq_lb : qK K ^ m ≤ 2 * (m * Iq K m) := Iq_lower_bound (by omega)
  have hIq_pos_nat : 0 < Iq K m := by
    by_contra h0; push Not at h0
    have h0' : Iq K m = 0 := by omega
    rw [h0', mul_zero, mul_zero] at hIq_lb
    have := pow_pos (qK_pos (K := K)) m; omega
  have hIq_pos : (0 : ℝ) < (Iq K m : ℝ) := by exact_mod_cast hIq_pos_nat
  by_cases hm_small : m < M₀
  · have hle1 : (∑ P ∈ monicIrredFinsetK K m, |(oddFibreSumK h m P : ℝ)| / (qK K : ℝ) ^ (m + 1)) /
        (Iq K m : ℝ) ≤ 1 := by
      rw [div_le_one hIq_pos]
      calc _ ≤ ∑ _P ∈ monicIrredFinsetK K m, (1 : ℝ) :=
            Finset.sum_le_sum (fun P _ => abs_oddFibreSumK_div_le_one h m P)
        _ = (Iq K m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hm_small
    have hlog_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have h1_le : 1 ≤ C_fin * Real.log (m : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, one_mul]
      dsimp only [C_fin]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul hm_le hlog_ge hlog2_pos.le (by positivity)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith [Real.sqrt_nonneg (2 * CL2)]
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (hlog2_pos.le.trans hlog_ge)) hm_pos.le))
  · push Not at hm_small
    obtain ⟨P⟩ := hP_ex m hm_small
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by omega)
    set S₁ : Finset (MonicDegK K m) := Finset.univ
    set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    set I_m := S₁.filter (fun F₁ => Irreducible F₁.1)
    set E₀ := S₀.filter (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
      dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
      dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
    have hIm_card_nat : I_m.card = Iq K m := by
      unfold Iq
      refine Finset.card_bij (fun F₁ _ => F₁.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro F₁ hF₁
        exact mem_monicIrredFinsetK.mpr ⟨F₁.2.1, F₁.2.2, (Finset.mem_filter.mp hF₁).2⟩
      · intro Q hQ
        obtain ⟨hQm, hQd, hQirr⟩ := mem_monicIrredFinsetK.mp hQ
        exact ⟨⟨Q, hQm, hQd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQirr⟩, rfl⟩
    have hIm_card : (I_m.card : ℝ) = (Iq K m : ℝ) := by exact_mod_cast hIm_card_nat
    have hIm_ne : I_m.Nonempty := Finset.card_pos.mp (hIm_card_nat ▸ hIq_pos_nat)
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
    have hlhs_eq : (∑ Q ∈ monicIrredFinsetK K m, |(oddFibreSumK h m Q : ℝ)| / (qK K : ℝ) ^ (m + 1)) /
        (Iq K m : ℝ) = (∑ F₁ ∈ I_m, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((I_m.card : ℝ) * (S₀.card : ℝ)) := by
      rw [← Finset.sum_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1)), hIm_card, hS₀card]
      congr 1
      symm
      refine Finset.sum_bij (fun F₁ _ => F₁.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro F₁ hF₁
        exact mem_monicIrredFinsetK.mpr ⟨F₁.2.1, F₁.2.2, (Finset.mem_filter.mp hF₁).2⟩
      · intro Q hQ
        obtain ⟨hQm, hQd, hQirr⟩ := mem_monicIrredFinsetK.mp hQ
        exact ⟨⟨Q, hQm, hQd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQirr⟩, rfl⟩
      · intro F₁ _
        unfold oddFibreSumK M; rw [Int.cast_sum]
    have hpf := prime_fibre_l1_le_of_l2 S₁ S₀ I_m E₀ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hIm_ne hS₀_ne M (fun F₁ _ F₀ _ => abs_prod_muK_le_one_29d _)
    have hδ0 := exp2_odd_bad_density_le hL P
    rw [← hS₀card] at hδ0
    have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
        CL2 / (m : ℝ) ^ 4 :=
      gram_l2_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hm_box48
        (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
        P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2
    have hratio_S1 : (S₁.card : ℝ) / (I_m.card : ℝ) ≤ 2 * (m : ℝ) := by
      rw [hS₁card, hIm_card, div_le_iff₀ hIq_pos]
      have hR : (qK K : ℝ) ^ m ≤ 2 * ((m : ℝ) * (Iq K m : ℝ)) := by exact_mod_cast hIq_lb
      linarith
    have hsqrt_le : Real.sqrt (((S₁.card : ℝ) / (I_m.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
        Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) := by
      have hinner : ((S₁.card : ℝ) / (I_m.card : ℝ)) *
          ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
          (2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) ^ 2 := by
        have h1 := mul_le_mul hratio_S1 hB_L2
          (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
        refine h1.trans ?_
        rw [show (2 * (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) = (2 * CL2) * (1 / (m : ℝ) ^ 3) by
          field_simp [hm_pos.ne']]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_pow, div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        exact mul_le_mul (one_le_pow₀ (n := 2) hlog1)
          (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      calc _ ≤ Real.sqrt ((2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinner
        _ = Real.sqrt (2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) := by ring
    rw [hlhs_eq]
    calc _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) + Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) :=
          hpf.trans (add_le_add hδ0 hsqrt_le)
      _ = (Cδ + Real.sqrt (2 * CL2)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ C * Real.log (m : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (M₀ : ℝ) / Real.log 2 by positivity])
            (by positivity)) hm_pos.le

private theorem coefficient_primes_eq (m : ℕ) :
    @Finset.filter (Polynomial K) Irreducible (Classical.decPred _)
      (@Finset.image (Fin m → K) (Polynomial K) (Classical.decEq _)
        (fun c => (Polynomial.X : Polynomial K) ^ m +
          ∑ j : Fin m, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) Finset.univ) =
      monicIrredFinsetK K m := by
  classical
  let e := (degreeLTEquivFun K m).symm.trans (degreeLTEquivMonicDegK K m)
  ext P
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    mem_monicIrredFinsetK]
  constructor
  · rintro ⟨⟨c, rfl⟩, hIrr⟩
    exact ⟨(e c).2.1, (e c).2.2, hIrr⟩
  · rintro ⟨hMonic, hDegree, hIrr⟩
    let p : MonicDegK K m := ⟨P, hMonic, hDegree⟩
    exact ⟨⟨e.symm p, congrArg Subtype.val (e.apply_symm_apply p)⟩, hIrr⟩

private theorem coefficient_fibre_eq {L : ℕ} (h : Fin L → Polynomial K) (m : ℕ)
    (P : Polynomial K) :
    (∑ c : Fin (m + 1) → K, ∏ i : Fin L,
      muK ((∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) ^ 2 +
        Polynomial.X * P ^ 2 + h i)) = oddFibreSumK h m P := by
  classical
  let _ := fintypeDegreeLTK K (m + 1)
  unfold oddFibreSumK
  exact Fintype.sum_equiv (degreeLTEquivFun K (m + 1)).symm _ _ (fun _ => rfl)

end

end GoldbachF2tPrimeFibre

theorem Conjectures.Goldbach.F2tExp2PrimeFibreChowla : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2] (L : ℕ), 1 ≤ L → ∀ (h : Fin L → Polynomial K), Function.Injective h → letI : DecidableEq K := Classical.decEq K; let muK : Polynomial K → ℤ := fun F => @ite ℤ (Squarefree F) (Classical.propDecidable _) ((-1 : ℤ) ^ (@UniqueFactorizationMonoid.normalizedFactors (Polynomial K) _ _ _ F).card) 0; let monicPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let degLTPoly : (d : ℕ) → (Fin d → K) → Polynomial K := fun d c => ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ); let q : ℕ := Fintype.card K; let evenFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin m → K, ∏ i : Fin L, muK ((monicPoly m c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let oddFibreSumK : ℕ → Polynomial K → ℤ := fun m F₁ => ∑ c : Fin (m + 1) → K, ∏ i : Fin L, muK ((degLTPoly (m + 1) c) ^ 2 + Polynomial.X * F₁ ^ 2 + h i); let evenFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|evenFibreSumK m (degLTPoly m c)| : ℝ) / (q : ℝ) ^ m; let oddFullSpaceFibreL1K : ℕ → ℝ := fun m => (1 / (q : ℝ) ^ m) * ∑ c : Fin m → K, (|oddFibreSumK m (monicPoly m c)| : ℝ) / (q : ℝ) ^ (m + 1); let fullSpaceFibreL1K : ℕ → ℝ := fun n => @ite ℝ (Even n) (Classical.propDecidable _) (evenFullSpaceFibreL1K (n / 2)) (oddFullSpaceFibreL1K (n / 2)); let fullSpaceCorrK : ℕ → ℝ := fun n => (1 / (q : ℝ) ^ n) * ((∑ c : Fin n → K, ∏ i : Fin L, muK (monicPoly n c + h i) : ℤ) : ℝ); let monicIrredFinsetK : ℕ → Finset (Polynomial K) := fun m => @Finset.filter (Polynomial K) Irreducible (Classical.decPred _) (@Finset.image (Fin m → K) (Polynomial K) (Classical.decEq _) (monicPoly m) Finset.univ); let Iq : ℕ → ℕ := fun m => (monicIrredFinsetK m).card; ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → (∑ P ∈ monicIrredFinsetK m, |(oddFibreSumK m P : ℝ)| / (q : ℝ) ^ (m + 1)) / (Iq m : ℝ) ≤ C * Real.log (m : ℝ) / (m : ℝ)) := by
  classical
  intro K _ _ _ L hL h hh
  obtain ⟨C, hC, hbound⟩ := GoldbachF2tPrimeFibre.prime_fibre_bound (K := K) hL h hh
  refine ⟨C, hC, fun m hm => ?_⟩
  simpa only [GoldbachF2tExp2CorrAux.Part27a1.Iq, GoldbachF2tExp2CorrAux.Part27a1.qK,
    ← GoldbachF2tPrimeFibre.coefficient_primes_eq (K := K) m,
    ← GoldbachF2tPrimeFibre.coefficient_fibre_eq h m,
    GoldbachF2tExp2CorrAux.Part27a1.muK, Int.cast_abs] using hbound m hm

