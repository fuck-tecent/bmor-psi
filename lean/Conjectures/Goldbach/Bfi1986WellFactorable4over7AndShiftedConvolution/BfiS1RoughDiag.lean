import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1RoughDiagCore

namespace Bfi47

open Finset ArithmeticFunction Filter Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap Classical

noncomputable section

set_option maxHeartbeats 800000 in
/-- Main-term `P₀`-rough difference bound: `stage1M1Bfi - stage1M1GoodBfi 2`. -/
private lemma stage1M1_rough_diff_bound {ε : ℝ} (hε : 0 < ε)
    {X P₀ M₁ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ}
    (hX_ge1 : 1 ≤ X) (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ)) (hlogX_pos : (0 : ℝ) < Real.log (X : ℝ))
    (hP₀3 : 3 ≤ P₀) (hP₀1 : 1 ≤ P₀)
    (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hK₂ : K₂ ≤ 2 * K₁) (hK₂X : K₂ ≤ X)
    (_hK₁_pos : (0 : ℝ) < (K₁ : ℝ))
    (hD₁ : 1 ≤ D₁) (hD₂ : D₂ ≤ 2 * D₁) (hD₁_pos : (0 : ℝ) < (D₁ : ℝ))
    (hDK : (D₁ : ℝ) / (K₁ : ℝ) ≤ (X : ℝ) ^ (-(ε / 10)))
    (hR₁ : 1 ≤ R₁) (hR : R₁ ≤ R₂) (hR₂ : R₂ ≤ 2 * R₁) (hR₂_le_2X : (R₂ : ℝ) ≤ 2 * (X : ℝ))
    {β : ℕ → ℂ} {γr : ℕ → ℝ}
    (hβ_tau : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2)
    (hβ_rough : ∀ k, ¬ IsRough P₀ k → β k = 0)
    (hγr : ∀ r, |γr r| ≤ 1)
    (Dset Rset : Finset ℕ)
    (hDset_sub : Dset ⊆ Finset.Icc D₁ D₂)
    (hRset_sub : Rset ⊆ Finset.Icc R₁ R₂) :
    ‖stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β‖ ≤
      16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 *
        (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) +
      64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (7 * (X : ℝ))) ^ 33 *
        (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ) := by
  have hlog2_pos : (0 : ℝ) < 1 + Real.log (2 * (X : ℝ)) := by
    linarith only [Real.log_nonneg (by linarith only [hX1] : (1 : ℝ) ≤ 2 * (X : ℝ))]
  have hlog7_pos : (0 : ℝ) < 1 + Real.log (7 * (X : ℝ)) := by
    linarith only [Real.log_nonneg (by linarith only [hX1] : (1 : ℝ) ≤ 7 * (X : ℝ))]
  have hrough_gcd : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → IsRough P₀ k₁ → (Nat.gcd k₁ k₂ < 2 ↔ Nat.gcd k₁ k₂ < P₀) := by
    intro k₁ k₂ hk₁ hr₁
    constructor
    · intro h; omega
    · intro hlt
      have hcop := isRough_coprime_of_gcd_lt hr₁ hlt hk₁
      rw [hcop.gcd_eq_one]; omega
  unfold stage1M1Bfi stage1M1GoodBfi
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_natCast]
  have hsub_eq :
      (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then β k₁ * starRingEnd ℂ (β k₂) else 0) -
      (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                β k₁ * starRingEnd ℂ (β k₂) else 0) =
      ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂)) ∧
                 k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                β k₁ * starRingEnd ℂ (β k₂) else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← mul_sub]; congr 1
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ _ => ?_
    by_cases hr₁ : IsRough P₀ k₁
    · have hiff := hrough_gcd k₁ k₂ (hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1) hr₁
      by_cases hmod : k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · by_cases heq : k₁ = k₂
        · simp [heq]
        · by_cases hlt : Nat.gcd k₁ k₂ < 2
          · have hnot : ¬ P₀ ≤ Nat.gcd k₁ k₂ := by have := hiff.mp hlt; omega
            simp [hmod, heq, hlt, hnot]
          · have hge : P₀ ≤ Nat.gcd k₁ k₂ := by by_contra h; push Not at h; exact hlt (hiff.mpr h)
            simp [hmod, heq, hlt, hge]
      · simp [hmod]
    · simp [hβ_rough k₁ hr₁]
  rw [hsub_eq]
  have hsum_r : ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) ≤
      4 * (1 + Real.log (2 * (X : ℝ))) := by
    have hR₂1 : 1 ≤ R₂ := hR₁.trans hR
    have hlogR : Real.log (R₂ : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hR₂1) hR₂_le_2X
    exact (sum_gcd_div_mul_le hR₁ hR hR₂ Rset hRset_sub).trans (by linarith only [hlogR])
  have hdiag_k : ∑ k ∈ Finset.Icc K₁ K₂, (k.divisors.card : ℝ) ^ 4 ≤
      2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 := by
    have hlog : Real.log (K₂ : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (hK₁.trans hK)) (by exact_mod_cast (hK₂X.trans (by omega : X ≤ 2 * X)))
    calc ∑ k ∈ Finset.Icc K₁ K₂, (k.divisors.card : ℝ) ^ 4
        ≤ ∑ k ∈ Finset.Icc 1 K₂, (k.divisors.card : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hK₁) fun _ _ _ => by positivity
      _ ≤ (K₂ : ℝ) * (1 + Real.log (K₂ : ℝ)) ^ (2 ^ 4) := sum_divisors_card_pow_le 4 K₂ (hK₁.trans hK)
      _ ≤ (2 * (K₁ : ℝ)) * (1 + Real.log (2 * (X : ℝ))) ^ 16 :=
          mul_le_mul (by exact_mod_cast hK₂)
            (pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by exact_mod_cast (hK₁.trans hK) : (1 : ℝ) ≤ (K₂ : ℝ))])
              (by linarith only [hlog]) 16)
            (by positivity) (by positivity)
  have hper_d (d : ℕ) (hd : d ∈ Dset) :
      ‖∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂)) ∧
                 k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤
      (4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
        (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
          8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ)) := by
    have hdI := Finset.mem_Icc.mp (hDset_sub hd)
    have hbad_d := sum_badK_tau_sq_le_bfi hK₁ hK₂ hD₁ hdI.1 hP₀1 hK₂X hX_ge1
    have hper_r (r₁ r₂ : ℕ) (hr₁ : r₁ ∈ Rset) (hr₂ : r₂ ∈ Rset) :
        ‖((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂)) ∧
                 k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤
        (((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) / (D₁ : ℝ)) *
          (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
            8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ)))]
      have hcoef : |γr r₁| * |γr r₂| * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) ≤
          ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) / (D₁ : ℝ) := by
        have hγ1 : |γr r₁| * |γr r₂| ≤ 1 := (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        refine (mul_le_of_le_one_left (by positivity) hγ1).trans ?_
        rw [div_div, mul_comm ((r₁ : ℝ) * (r₂ : ℝ)) (D₁ : ℝ), ← mul_assoc]
        have hr1p : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hR₁.trans (Finset.mem_Icc.mp (hRset_sub hr₁)).1
        have hr2p : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hR₁.trans (Finset.mem_Icc.mp (hRset_sub hr₂)).1
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hdI.1) hr1p.le) hr2p.le)
      refine mul_le_mul hcoef ?_ (norm_nonneg _) (by positivity)
      let Kd := (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d)
      let fMaj : ℕ → ℕ → ℝ := fun k₁ k₂ =>
        (if k₁ = k₂ then (k₁.divisors.card : ℝ) ^ 4 else 0) +
        (if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
          (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 else 0)
      have hsub1 : (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)) ⊆ Kd := fun k hk =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.coprime_dvd_right (dvd_mul_right d r₁)⟩
      have hsub2 : (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)) ⊆ Kd := fun k hk =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.coprime_dvd_right (dvd_mul_right d r₂)⟩
      have hterm : ∀ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∀ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            ‖if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂)) ∧
                k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
              β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤ fMaj k₁ k₂ := by
        intro k₁ hk₁ k₂ hk₂
        dsimp only [fMaj]
        by_cases hc : (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂)) ∧
            k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
        · rw [ite_eq_left hc, norm_mul, RCLike.norm_conj]
          have hβ12 : ‖β k₁‖ * ‖β k₂‖ ≤ (k₁.divisors.card : ℝ) ^ 2 * (k₂.divisors.card : ℝ) ^ 2 :=
            mul_le_mul (hβ_tau k₁ (Finset.mem_filter.mp hk₁).1) (hβ_tau k₂ (Finset.mem_filter.mp hk₂).1)
              (norm_nonneg _) (by positivity)
          rcases hc.1 with rfl | ⟨hne, hge⟩
          · rw [ite_eq_left rfl, ite_eq_right (fun h => h.1 rfl), add_zero]
            exact hβ12.trans_eq (by ring)
          · have hmod_d : k₁ % d = k₂ % d := Nat.ModEq.of_dvd (dvd_mul_right d _) hc.2
            rw [ite_eq_right hne, zero_add, ite_eq_left ⟨hne, hge, hmod_d⟩]; exact hβ12
        · rw [ite_eq_right hc, norm_zero]; positivity
      have hfMaj_nn : ∀ k₁ k₂, 0 ≤ fMaj k₁ k₂ := fun k₁ k₂ => by dsimp only [fMaj]; positivity
      have hsum_bd : ‖∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂)) ∧
               k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
              β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤
          ∑ k₁ ∈ Kd, ∑ k₂ ∈ Kd, fMaj k₁ k₂ := by
        calc _ ≤ ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
                ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)), fMaj k₁ k₂ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂))
          _ ≤ ∑ k₁ ∈ Kd, ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)), fMaj k₁ k₂ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun k₁ _ _ => Finset.sum_nonneg fun k₂ _ => hfMaj_nn k₁ k₂)
          _ ≤ ∑ k₁ ∈ Kd, ∑ k₂ ∈ Kd, fMaj k₁ k₂ :=
              Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun k₂ _ _ => hfMaj_nn k₁ k₂)
      refine hsum_bd.trans ?_
      dsimp only [fMaj]
      simp_rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · have h1 : (∑ k₁ ∈ Kd, ∑ k₂ ∈ Kd, if k₁ = k₂ then (k₁.divisors.card : ℝ) ^ 4 else 0) =
            ∑ k ∈ Kd, (k.divisors.card : ℝ) ^ 4 :=
          Finset.sum_congr rfl fun k₁ hk₁ => by rw [Finset.sum_ite_eq Kd k₁, ite_eq_left hk₁]
        rw [h1]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hdiag_k
      · rw [← Finset.sum_product', ← Finset.sum_filter]; exact hbad_d
    calc _ ≤ ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ))) / (D₁ : ℝ)) *
            (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
              8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => hper_r r₁ r₂ hr₁ hr₂))
      _ = ((∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((Nat.gcd r₁ r₂ : ℝ) / ((r₁ : ℝ) * (r₂ : ℝ)))) / (D₁ : ℝ)) *
            (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
              8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ)) := by
          simp_rw [← Finset.sum_mul, Finset.sum_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_r hD₁_pos.le) (by positivity)
  have hD_card : (Dset.card : ℝ) ≤ 2 * (D₁ : ℝ) := by
    have : Dset.card ≤ 2 * D₁ := (Finset.card_le_card hDset_sub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hinner :
      ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        ((γr r₁ * γr r₂ * ((Nat.gcd r₁ r₂ : ℝ) / ((d : ℝ) * (r₁ : ℝ) * (r₂ : ℝ))) : ℝ) : ℂ) *
          ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
            ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
              if (k₁ = k₂ ∨ (k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂)) ∧
                 k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then
                β k₁ * starRingEnd ℂ (β k₂) else 0‖ ≤
      8 * (1 + Real.log (2 * (X : ℝ))) *
        (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
          8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ)) := by
    calc _ ≤ ∑ _d ∈ Dset, (4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
            (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
              8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hper_d)
      _ = (Dset.card : ℝ) * ((4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
            (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
              8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D₁ : ℝ)) * ((4 * (1 + Real.log (2 * (X : ℝ))) / (D₁ : ℝ)) *
            (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
              8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hD_card (by positivity)
      _ = _ := by field_simp [hD₁_pos.ne']; ring
  have hlog2_7 : 1 + Real.log (2 * (X : ℝ)) ≤ 1 + Real.log (7 * (X : ℝ)) := by
    linarith only [Real.log_le_log (by positivity) (by linarith only [hXpos] : 2 * (X : ℝ) ≤ 7 * (X : ℝ))]
  have hlogX_7 : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (7 * (X : ℝ)) := by
    linarith only [Real.log_le_log hXpos (by linarith only [hXpos] : (X : ℝ) ≤ 7 * (X : ℝ))]
  have hDK20 : (D₁ : ℝ) / (K₁ : ℝ) ≤ (X : ℝ) ^ (-(ε / 20)) :=
    hDK.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε]))
  calc (M₁ : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖∑ d ∈ Dset, _‖
      ≤ (M₁ : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ *
          (8 * (1 + Real.log (2 * (X : ℝ))) *
            (2 * (K₁ : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 16 +
              8 * ((K₁ : ℝ) ^ 2 / (D₁ : ℝ)) * (1 + Real.log (X : ℝ)) ^ 32 / (P₀ : ℝ))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 *
          (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * ((D₁ : ℝ) / (K₁ : ℝ)) +
        64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ((1 + Real.log (2 * (X : ℝ))) * (1 + Real.log (X : ℝ)) ^ 32) *
          (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ) := by
        field_simp [(show (K₁ : ℝ) ≠ 0 by positivity), hD₁_pos.ne']; ring
    _ ≤ 16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 *
          (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) +
        64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (7 * (X : ℝ))) ^ 33 *
          (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hDK20 (by positivity)) ?_
        have hp33 : (1 + Real.log (2 * (X : ℝ))) * (1 + Real.log (X : ℝ)) ^ 32 ≤
            (1 + Real.log (7 * (X : ℝ))) ^ 33 := by
          calc (1 + Real.log (2 * (X : ℝ))) * (1 + Real.log (X : ℝ)) ^ 32
              ≤ (1 + Real.log (7 * (X : ℝ))) * (1 + Real.log (7 * (X : ℝ))) ^ 32 :=
                mul_le_mul hlog2_7 (pow_le_pow_left₀ (by linarith only [hlogX_pos]) hlogX_7 32) (by positivity) (by positivity)
            _ = (1 + Real.log (7 * (X : ℝ))) ^ 33 := by ring
        gcongr

set_option maxHeartbeats 1200000 in
/-- `S_1` `P₀`-rough difference bound: `stage1S1Bfi - stage1S1GoodBfi 2`. -/
private lemma stage1S1_rough_diff_bound {a : ℤ} {ε η Cdiv : ℝ}
    (hε : 0 < ε) (hη_eq : η = ε / 2000) (hη : 0 < η) (hCdiv_pos : 0 < Cdiv)
    (hDiv : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ η)
    {X P₀ M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ}
    (hX_ge1 : 1 ≤ X) (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hXpos : (0 : ℝ) < (X : ℝ))
    (hP₀3 : 3 ≤ P₀) (hP₀1 : 1 ≤ P₀)
    (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂)
    (hK₁ : 1 ≤ K₁) (hK₂ : K₂ ≤ 2 * K₁) (hK₂X : K₂ ≤ X) (_hK₁_pos : (0 : ℝ) < (K₁ : ℝ))
    (hMK_hi : M₂ * K₂ ≤ X)
    (hD₁ : 1 ≤ D₁) (hD : D₁ ≤ D₂) (hD₂ : D₂ ≤ 2 * D₁) (_hD₁_pos : (0 : ℝ) < (D₁ : ℝ))
    (hD₂_le_K₁ : D₂ ≤ K₁) (hD₂_le_3M₁ : D₂ ≤ 3 * M₁)
    (ha_lt_K₁ : a.natAbs < K₁) (_ha_le_X : a.natAbs ≤ X)
    (hDK : (D₁ : ℝ) / (K₁ : ℝ) ≤ (X : ℝ) ^ (-(ε / 10)))
    {β : ℕ → ℂ} {γr : ℕ → ℝ}
    (hβ_tau : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2)
    (hβ_rough : ∀ k, ¬ IsRough P₀ k → β k = 0)
    (hγr : ∀ r, |γr r| ≤ 1) :
    let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
    let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
    ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β‖ ≤
      6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) +
      128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 13) / Real.sqrt (P₀ : ℝ) := by
  intro Dset Rset
  have hrough_gcd : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → IsRough P₀ k₁ → (Nat.gcd k₁ k₂ < 2 ↔ Nat.gcd k₁ k₂ < P₀) := by
    intro k₁ k₂ hk₁ hr₁
    constructor
    · intro h; omega
    · intro hlt
      have hcop := isRough_coprime_of_gcd_lt hr₁ hlt hk₁
      rw [hcop.gcd_eq_one]; omega
  -- 2. `stage1S1Bfi - stage1S1GoodBfi 2 = DiagPart + BadCkPart(P₀)`!
  have hS1_eq : stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β =
      (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) +
      (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ m ∈ Finset.Icc 1 (3 * M₁),
                  if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
                     (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
                    dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
            else 0) := by
    unfold stage1S1Bfi stage1S1GoodBfi
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
    rw [← mul_sub, ← mul_add]; congr 1
    have hd_cop : d.Coprime a.natAbs := (Finset.mem_filter.mp hd).2.2
    have hr₁_cop : r₁.Coprime a.natAbs := (Finset.mem_filter.mp hr₁).2.2
    have hr₂_cop : r₂.Coprime a.natAbs := (Finset.mem_filter.mp hr₂).2.2
    have hdr₁_cop : (d * r₁).Coprime a.natAbs := hd_cop.mul_left hr₁_cop
    have hdr₂_cop : (d * r₂).Coprime a.natAbs := hd_cop.mul_left hr₂_cop
    let T : ℕ → ℕ → ℂ := fun k₁ k₂ =>
      β k₁ * starRingEnd ℂ (β k₂) *
        ∑ m ∈ Finset.Icc 1 (3 * M₁),
          if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
             (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
            dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0
    have hT_zero_of_not : ∀ k₁ k₂,
        ¬ (k₁.Coprime (d * r₁) ∧ k₂.Coprime (d * r₂) ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)) →
        T k₁ k₂ = 0 := by
      intro k₁ k₂ hnot
      suffices h0 : (∑ m ∈ Finset.Icc 1 (3 * M₁),
          if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k₁ : ℕ) : ℤ) - a)) ∧
             (((d * r₂ : ℕ) : ℤ) ∣ (((m * k₂ : ℕ) : ℤ) - a)) then
            dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0) = 0 by dsimp only [T]; rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨h1, h2⟩ => hnot ?_
      exact ⟨(coprime_of_dvd_sub_int hdr₁_cop h1).1, (coprime_of_dvd_sub_int hdr₂_cop h2).1,
        modEq_dg_of_joint_dvd hdr₁_cop h1 h2⟩
    have hGood_eq :
        (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₁)),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * r₂)),
            if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂) then T k₁ k₂ else 0) =
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 then T k₁ k₂ else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases hk1 : k₁.Coprime (d * r₁)
      · rw [ite_eq_left hk1, Finset.sum_filter]; refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : k₂.Coprime (d * r₂)
        · rw [ite_eq_left hk2]
          by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2
          · by_cases hm : k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
            · rw [ite_eq_left ⟨hc.1, hc.2, hm⟩, ite_eq_left hc]
            · rw [ite_eq_right (fun h => hm h.2.2), ite_eq_left hc, hT_zero_of_not k₁ k₂ (fun h => hm h.2.2)]
          · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right hc]
        · rw [ite_eq_right hk2]
          by_cases hc : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2
          · rw [ite_eq_left hc, hT_zero_of_not k₁ k₂ (fun h => hk2 h.2.1)]
          · rw [ite_eq_right hc]
      · rw [ite_eq_right hk1]; symm
        exact Finset.sum_eq_zero fun k₂ _ => by
          split_ifs
          · exact hT_zero_of_not k₁ k₂ (fun h => hk1 h.1)
          · rfl
    have hBad_eq :
        (∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k d),
            if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ ∧ k₁ % d = k₂ % d then T k₁ k₂ else 0) =
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂ then T k₁ k₂ else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases hk1 : k₁.Coprime d
      · rw [ite_eq_left hk1, Finset.sum_filter]; refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : k₂.Coprime d
        · rw [ite_eq_left hk2]
          by_cases hc : k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂
          · by_cases hm : k₁ % d = k₂ % d
            · rw [ite_eq_left ⟨hc.1, hc.2, hm⟩, ite_eq_left hc]
            · rw [ite_eq_right (fun h => hm h.2.2), ite_eq_left hc,
                hT_zero_of_not k₁ k₂ (fun h => hm (Nat.ModEq.of_dvd (dvd_mul_right d _) h.2.2))]
          · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right hc]
        · rw [ite_eq_right hk2]
          by_cases hc : k₁ ≠ k₂ ∧ P₀ ≤ Nat.gcd k₁ k₂
          · rw [ite_eq_left hc, hT_zero_of_not k₁ k₂ (fun h => hk2 (h.2.1.coprime_dvd_right (dvd_mul_right d r₂)))]
          · rw [ite_eq_right hc]
      · rw [ite_eq_right hk1]; symm
        exact Finset.sum_eq_zero fun k₂ _ => by
          split_ifs
          · exact hT_zero_of_not k₁ k₂ (fun h => hk1 (h.1.coprime_dvd_right (dvd_mul_right d r₁)))
          · rfl
    have hDiag_eq : (∑ k ∈ Finset.Icc K₁ K₂, T k k) =
        ∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, if k₁ = k₂ then T k₁ k₂ else 0 :=
      Finset.sum_congr rfl fun k₁ hk₁ => by rw [Finset.sum_ite_eq (Finset.Icc K₁ K₂) k₁, ite_eq_left hk₁]
    change (∑ k₁ ∈ Finset.Icc K₁ K₂, ∑ k₂ ∈ Finset.Icc K₁ K₂, T k₁ k₂) - _ = _
    rw [hGood_eq, hBad_eq, hDiag_eq]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ _ => ?_
    by_cases hr₁ : IsRough P₀ k₁
    · have hiff := hrough_gcd k₁ k₂ (hK₁.trans (Finset.mem_Icc.mp hk₁).1) hr₁
      by_cases heq : k₁ = k₂
      · simp [heq]
      · by_cases hlt : Nat.gcd k₁ k₂ < 2
        · have hnot : ¬ P₀ ≤ Nat.gcd k₁ k₂ := by have := hiff.mp hlt; omega
          simp [heq, hlt, hnot]
        · have hge : P₀ ≤ Nat.gcd k₁ k₂ := by by_contra h; push Not at h; exact hlt (hiff.mpr h)
          simp [heq, hlt, hge]
    · have hT0 : T k₁ k₂ = 0 := by dsimp only [T]; rw [hβ_rough k₁ hr₁, zero_mul, zero_mul]
      simp [hT0]
  -- 2A. Diagonal (`k₁ = k₂`) bound (power-saving `X^(-ε/20)`!):
  have hDiag_bd :
      ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
          ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
              dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0‖ ≤
      6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) := by
    have hphi1 : ∀ m : ℕ, ‖dispPhiS ((m : ℝ) / (M₁ : ℝ))‖ ≤ 1 := fun m => by
      change ‖(dispPhi ((m : ℝ) / (M₁ : ℝ)) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
      exact dispPhi_le_one _
    have hβ_pow : ∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ * ‖β k‖ ≤ Cdiv ^ 4 * (X : ℝ) ^ (4 * η) := by
      intro k hk
      have hk1 : 1 ≤ k := hK₁.trans (Finset.mem_Icc.mp hk).1
      have hkX : (k : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans hK₂X
      have hτ : (k.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ η :=
        (hDiv k hk1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hkX hη.le) hCdiv_pos.le)
      have h1 : ‖β k‖ ≤ (Cdiv * (X : ℝ) ^ η) ^ 2 := (hβ_tau k hk).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 2)
      calc ‖β k‖ * ‖β k‖ ≤ (Cdiv * (X : ℝ) ^ η) ^ 2 * (Cdiv * (X : ℝ) ^ η) ^ 2 :=
            mul_le_mul h1 h1 (norm_nonneg _) (by positivity)
        _ = Cdiv ^ 4 * ((X : ℝ) ^ η) ^ 4 := by ring
        _ = Cdiv ^ 4 * (X : ℝ) ^ (4 * η) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ η) 4, ← Real.rpow_mul hXpos.le]; ring_nf
    have htri :
        ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
            ∑ m ∈ Finset.Icc 1 (3 * M₁),
              if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                 (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
                dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0‖ ≤
        (Cdiv ^ 4 * (X : ℝ) ^ (4 * η)) *
        ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 := by
      have hstep1 :
          ‖∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ((γr r₁ * γr r₂ : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc K₁ K₂, β k * starRingEnd ℂ (β k) *
              ∑ m ∈ Finset.Icc 1 (3 * M₁),
                if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                   (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then
                  dispPhiS ((m : ℝ) / (M₁ : ℝ)) else 0‖ ≤
          ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            (Cdiv ^ 4 * (X : ℝ) ^ (4 * η)) *
              (if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
                  (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hγ1 : |γr r₁| * |γr r₂| ≤ 1 := (mul_le_mul (hγr r₁) (hγr r₂) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        refine (mul_le_of_le_one_left (norm_nonneg _) hγ1).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj, ← Finset.mul_sum]
        exact mul_le_mul (hβ_pow k hk) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
          split_ifs
          · exact hphi1 m
          · rw [norm_zero])) (norm_nonneg _) (by positivity)
      refine hstep1.trans_eq ?_
      simp_rw [← Finset.mul_sum]
      refine congrArg ((Cdiv ^ 4 * (X : ℝ) ^ (4 * η)) * ·) ?_
      have s1 : ∀ d r₁, (∑ r₂ ∈ Rset, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁),
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ r₂ ∈ Rset,
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 :=
        fun d r₁ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have s2 : ∀ d, (∑ r₁ ∈ Rset, ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ r₂ ∈ Rset,
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.Icc K₁ K₂, ∑ m ∈ Finset.Icc 1 (3 * M₁), ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0 :=
        fun d => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [s1, s2]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hcount_km : ∀ k ∈ Finset.Icc K₁ K₂, ∀ m ∈ Finset.Icc 1 (3 * M₁),
        (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
             (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) ≤
        Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (X : ℝ) ^ (3 * η) := by
      intro k hk m hm
      have hkI := Finset.mem_Icc.mp hk; have hmI := Finset.mem_Icc.mp hm
      set N := (((m * k : ℕ) : ℤ) - a).natAbs
      have hne0 : N ≠ 0 := by
        have : a.natAbs < m * k := lt_of_lt_of_le ha_lt_K₁ (hkI.1.trans (Nat.le_mul_of_pos_left k (by omega)))
        dsimp only [N]; omega
      have hN_le : N ≤ 7 * X := by
        have hmk : m * k ≤ 3 * X := by
          calc m * k ≤ (3 * M₁) * K₂ := Nat.mul_le_mul hmI.2 hkI.2
            _ ≤ (3 * M₂) * K₂ := Nat.mul_le_mul_right K₂ (Nat.mul_le_mul_left 3 hM)
            _ = 3 * (M₂ * K₂) := by ring
            _ ≤ 3 * X := Nat.mul_le_mul_left 3 hMK_hi
        dsimp only [N]; omega
      have hτ : (N.divisors.card : ℝ) ≤ Cdiv * (7 * (X : ℝ)) ^ η :=
        (hDiv N (Nat.one_le_iff_ne_zero.mpr hne0)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hN_le) hη.le) hCdiv_pos.le)
      have hle_div :
          (∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            if (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧
               (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) then (1 : ℝ) else 0) ≤
          (N.divisors.card : ℝ) ^ 3 := by
        calc _ ≤ ∑ d ∈ Dset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
              (if d ∈ N.divisors then (1 : ℝ) else 0) * (if r₁ ∈ N.divisors then (1 : ℝ) else 0) *
              (if r₂ ∈ N.divisors then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => by
                by_cases h : (((d * r₁ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a)) ∧ (((d * r₂ : ℕ) : ℤ) ∣ (((m * k : ℕ) : ℤ) - a))
                · have h1 : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right d r₁)) h.1), hne0⟩
                  have h2 : r₁ ∈ N.divisors := Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ d)) h.1), hne0⟩
                  have h3 : r₂ ∈ N.divisors := Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₂ d)) h.2), hne0⟩
                  rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]; norm_num
                · rw [ite_eq_right h]; positivity
          _ = (∑ d ∈ Dset, if d ∈ N.divisors then (1 : ℝ) else 0) * (∑ r₁ ∈ Rset, if r₁ ∈ N.divisors then (1 : ℝ) else 0) *
              (∑ r₂ ∈ Rset, if r₂ ∈ N.divisors then (1 : ℝ) else 0) := by
                symm
                rw [Finset.sum_mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun r₁ _ => ?_
                rw [Finset.mul_sum]
          _ ≤ (N.divisors.card : ℝ) * (N.divisors.card : ℝ) * (N.divisors.card : ℝ) := by
              have hleS : ∀ S : Finset ℕ, (∑ x ∈ S, if x ∈ N.divisors then (1 : ℝ) else 0) ≤ (N.divisors.card : ℝ) := fun S => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
              exact mul_le_mul (mul_le_mul (hleS Dset) (hleS Rset) (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _))
                (hleS Rset) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = (N.divisors.card : ℝ) ^ 3 := by ring
      have hpow3 : (Cdiv * (7 * (X : ℝ)) ^ η) ^ 3 = Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (X : ℝ) ^ (3 * η) := by
        rw [Real.mul_rpow (by norm_num) hXpos.le, mul_pow, mul_pow,
          ← Real.rpow_natCast ((7 : ℝ) ^ η) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7),
          ← Real.rpow_natCast ((X : ℝ) ^ η) 3, ← Real.rpow_mul hXpos.le]; ring_nf
      exact (hle_div.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 3)).trans_eq hpow3
    have hcardK : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 2 * (K₁ : ℝ) := by
      have : (Finset.Icc K₁ K₂).card ≤ 2 * K₁ := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hcardM : ((Finset.Icc 1 (3 * M₁)).card : ℝ) = 3 * (M₁ : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; push_cast; ring
    have hexp_le : (X : ℝ) ^ (-(ε / 10)) * (X : ℝ) ^ (4 * η) * (X : ℝ) ^ (3 * η) ≤ (X : ℝ) ^ (-(ε / 20)) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hη_eq, hε])
    calc _ ≤ (Cdiv ^ 4 * (X : ℝ) ^ (4 * η)) *
            ∑ _k ∈ Finset.Icc K₁ K₂, ∑ _m ∈ Finset.Icc 1 (3 * M₁), (Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (X : ℝ) ^ (3 * η)) :=
          htri.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => hcount_km k hk m hm) (by positivity))
      _ = (Cdiv ^ 4 * (X : ℝ) ^ (4 * η)) *
            (((Finset.Icc K₁ K₂).card : ℝ) * (((Finset.Icc 1 (3 * M₁)).card : ℝ) * (Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (X : ℝ) ^ (3 * η)))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Cdiv ^ 4 * (X : ℝ) ^ (4 * η)) *
            ((2 * (K₁ : ℝ)) * ((3 * (M₁ : ℝ)) * (Cdiv ^ 3 * (7 : ℝ) ^ (3 * η) * (X : ℝ) ^ (3 * η)))) := by
          rw [hcardM]; gcongr
      _ = 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
            (((D₁ : ℝ) / (K₁ : ℝ)) * (X : ℝ) ^ (4 * η) * (X : ℝ) ^ (3 * η)) := by
          field_simp [(show (D₁ : ℝ) ≠ 0 by positivity), (show (K₁ : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
            ((X : ℝ) ^ (-(ε / 10)) * (X : ℝ) ^ (4 * η) * (X : ℝ) ^ (3 * η)) := by gcongr
      _ ≤ 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hBad_bd := stage1S1_badCk_rough_bound (a := a) (R₁ := R₁) (R₂ := R₂)
    hM₁ hM hK₁ hK₂ hMK_hi hD₁ hD hD₂ hD₂_le_K₁ hD₂_le_3M₁ ha_lt_K₁ hP₀1 hX_ge1 hβ_tau hγr Dset Rset subset_rfl
  rw [hS1_eq]; exact (norm_add_le _ _).trans (add_le_add hDiag_bd hBad_bd)

section
set_option maxHeartbeats 800000 in
/-- Main rough diagonal bound for `stage1S1 - stage1M1` vs `stage1S1Good - stage1M1Good`
for `P₀`-rough sequences `β` (`‖β k‖ ≤ τ(k)^2`, `3 ≤ P₀`, `(1/2) (log X)^(4 A + 20000) ≤ P₀`)! -/
theorem stage1S1_sub_M1_rough_diag_bound {a : ℤ} {ε A : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) (_hA : 1 ≤ A) :
    ∃ X₀ : ℝ, Real.exp 2000 ≤ X₀ ∧
      ∀ (X P₀ : ℕ), X₀ ≤ (X : ℝ) →
        3 ≤ P₀ → (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A + 20000) ≤ (P₀ : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
          ∀ (β : ℕ → ℂ) (γr : ℕ → ℝ),
            (∀ k ∈ Finset.Icc K₁ K₂, ‖β k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
            (∀ k, ¬ IsRough P₀ k → β k = 0) →
            (∀ r, |γr r| ≤ 1) →
            let Dset := (Finset.Icc D₁ D₂).filter (fun d => Odd d ∧ Nat.Coprime d a.natAbs)
            let Rset := (Finset.Icc R₁ R₂).filter (fun r => Odd r ∧ Nat.Coprime r a.natAbs)
            ‖(stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
             (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)‖ ≤
              (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A + 200) := by
  let η : ℝ := ε / 2000
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η) hη
  let K_pow : ℝ := 16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) + 1
  have hKpow_pos : 0 < K_pow := by positivity
  let K_log : ℝ := 128 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 256 + 1
  have hKlog_pos : 0 < K_log := by positivity
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp 2000 ≤ x ∧
      (2 * (a.natAbs : ℝ) + 4) ^ (4 : ℕ) ≤ x ∧
      (512 : ℝ) ≤ x ^ (ε / 40) ∧
      K_pow * (1 + Real.log (2 * x)) ^ 17 * (Real.log x) ^ (2 * A + 200) ≤ (1 / 128 : ℝ) * x ^ (ε / 20) ∧
      K_log * (1 + Real.log (7 * x)) ^ (8192 : ℝ) ≤ (1 / 128 : ℝ) * (Real.log x) ^ (9800 : ℝ) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp 2000 ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, (2 * (a.natAbs : ℝ) + 4) ^ (4 : ℕ) ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (512 : ℝ) ≤ x ^ (ε / 40) :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 40)).eventually_ge_atTop 512
    have h4 : ∀ᶠ x : ℝ in atTop,
        K_pow * (1 + Real.log (2 * x)) ^ 17 * (Real.log x) ^ (2 * A + 200) ≤ (1 / 128 : ℝ) * x ^ (ε / 20) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (2 * A + 217) (show (0 : ℝ) < ε / 20 by positivity)).bound
        (show 0 < (1 / 128 : ℝ) / (K_pow * (2 : ℝ) ^ 17) by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx2000
      have hlogx : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
      have hlog_pos : 0 < Real.log x := by linarith only [hlogx]
      have h2x : 1 + Real.log (2 * x) ≤ 2 * Real.log x := by
        rw [Real.log_mul (by norm_num) hxpos.ne']; linarith only [hlogx, Real.log_two_lt_d9]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (by positivity)] at hx
      have hpow_split : (Real.log x) ^ 17 * (Real.log x) ^ (2 * A + 200) = (Real.log x) ^ (2 * A + 217) := by
        rw [← Real.rpow_natCast (Real.log x) 17, ← Real.rpow_add hlog_pos]; congr 1; push_cast; ring
      have h12x : 0 ≤ 1 + Real.log (2 * x) := by
        have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (2000 : ℝ), hx2000]
        linarith only [Real.log_nonneg (by linarith only [hx1] : (1 : ℝ) ≤ 2 * x)]
      calc K_pow * (1 + Real.log (2 * x)) ^ 17 * (Real.log x) ^ (2 * A + 200)
          ≤ K_pow * (2 * Real.log x) ^ 17 * (Real.log x) ^ (2 * A + 200) := by gcongr
        _ = (K_pow * (2 : ℝ) ^ 17) * ((Real.log x) ^ 17 * (Real.log x) ^ (2 * A + 200)) := by ring
        _ = (K_pow * (2 : ℝ) ^ 17) * (Real.log x) ^ (2 * A + 217) := by rw [hpow_split]
        _ ≤ (K_pow * (2 : ℝ) ^ 17) * ((1 / 128 : ℝ) / (K_pow * (2 : ℝ) ^ 17) * x ^ (ε / 20)) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = (1 / 128 : ℝ) * x ^ (ε / 20) := by field_simp [hKpow_pos.ne']
    have h5 : ∀ᶠ x : ℝ in atTop,
        K_log * (1 + Real.log (7 * x)) ^ (8192 : ℝ) ≤ (1 / 128 : ℝ) * (Real.log x) ^ (9800 : ℝ) := by
      have ht : Tendsto (fun x : ℝ => (Real.log x) ^ (1608 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1608)).comp Real.tendsto_log_atTop
      filter_upwards [ht.eventually_ge_atTop (128 * K_log * (2 : ℝ) ^ (8192 : ℝ)), eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2000) hx2000
      have hlogx : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
      have hlog7 : Real.log 7 ≤ 3 := by
        have h1 : (7 : ℝ) ≤ Real.exp 3 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have h2 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 3
          rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith only [h2]
        rw [← Real.log_exp 3]; exact Real.log_le_log (by norm_num) h1
      have h7x : 1 + Real.log (7 * x) ≤ 2 * Real.log x := by
        rw [Real.log_mul (by norm_num) hxpos.ne']; linarith only [hlog7, hlogx]
      have h7x_nn : 0 ≤ 1 + Real.log (7 * x) := by
        have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (2000 : ℝ), hx2000]
        linarith only [Real.log_nonneg (by linarith only [hx1] : (1 : ℝ) ≤ 7 * x)]
      calc K_log * (1 + Real.log (7 * x)) ^ (8192 : ℝ)
          ≤ K_log * (2 * Real.log x) ^ (8192 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h7x_nn h7x (by norm_num)) hKlog_pos.le
        _ = (1 / 128 : ℝ) * (128 * K_log * (2 : ℝ) ^ (8192 : ℝ)) * (Real.log x) ^ (8192 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by linarith only [hlogx])]; ring
        _ ≤ (1 / 128 : ℝ) * (Real.log x) ^ (1608 : ℝ) * (Real.log x) ^ (8192 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (Real.rpow_nonneg (by linarith only [hlogx]) _)
        _ = (1 / 128 : ℝ) * (Real.log x) ^ (9800 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add (by linarith only [hlogx])]; norm_num
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5 using ⟨hx1, hx2, hx3, hx4, hx5⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ (Real.exp 2000), le_max_right _ _, ?_⟩
  intro X P₀ hX hP₀3 hP₀_lo M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hDR_hi
    β γr hβ_tau hβ_rough hγr Dset Rset
  obtain ⟨hX_exp, hX_a, hXeps40_ge, hDomPow, hDomLog⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hX_ge1 : 1 ≤ X := by exact_mod_cast hX1
  have hlogX_ge2000 : 2000 ≤ Real.log (X : ℝ) := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge2000]
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by positivity
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by positivity
  have hP₀1 : 1 ≤ P₀ := by omega
  have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := by positivity
  have hK₂X : K₂ ≤ X := (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)).trans hMK_hi
  have ha_lt_K₁ : a.natAbs < K₁ := by
    have h1 : 2 * (a.natAbs : ℝ) + 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpow : (2 * (a.natAbs : ℝ) + 4) ^ (4 : ℕ) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hXpos.le,
          show ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        exact hX_a
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (K₁ : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans hK_lo
    exact_mod_cast (by linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) a.natAbs] : (a.natAbs : ℝ) < (K₁ : ℝ))
  have ha_le_X : a.natAbs ≤ X := ha_lt_K₁.le.trans (hK.trans hK₂X)
  have hD₂_le_K₁ : D₂ ≤ K₁ := by
    have h1 : (D₂ : ℝ) ≤ (K₁ : ℝ) := hD_hi.trans (div_le_self hK₁_pos.le (Real.one_le_rpow hX1 (by positivity)))
    exact_mod_cast h1
  have hD₂_le_3M₁ : D₂ ≤ 3 * M₁ := by
    have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
    have hM1_lo : (X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ) ≤ (M₁ : ℝ) := by rw [div_le_iff₀ hK₁_pos]; exact_mod_cast hMK_lo
    have hDM : (D₂ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
      calc (D₂ : ℝ) / (M₁ : ℝ)
          ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / ((X : ℝ) ^ (1 - ε / 40) / (K₁ : ℝ)) :=
            div_le_div₀ (by positivity) hD_hi (by positivity) hM1_lo
        _ = (K₁ : ℝ) ^ 2 / ((X : ℝ) ^ (ε / 10) * (X : ℝ) ^ (1 - ε / 40)) := by
            field_simp [hK₁_pos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
        _ ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
            rw [← Real.rpow_add hXpos, show ε / 10 + (1 - ε / 40) = 1 + 3 * ε / 40 by ring]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hK₁_pos.le hK1_hi 2) (by positivity)
        _ = 256 * (X : ℝ) / ((X : ℝ) ^ (1 + 3 * ε / 40)) := by
            rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hXpos.le]; norm_num
        _ = 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
            rw [mul_div_assoc, show (X : ℝ) / (X : ℝ) ^ (1 + 3 * ε / 40) =
              (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 + 3 * ε / 40) by rw [Real.rpow_one],
              ← Real.rpow_sub hXpos]; ring_nf
    have hle1 : 256 * (X : ℝ) ^ (-(3 * ε / 40)) ≤ 1 := by
      rw [Real.rpow_neg hXpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hXpos _), one_mul]
      calc (256 : ℝ) ≤ 512 := by norm_num
        _ ≤ (X : ℝ) ^ (ε / 40) := hXeps40_ge
        _ ≤ (X : ℝ) ^ (3 * ε / 40) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
    have : D₂ ≤ M₁ := by exact_mod_cast (div_le_one hM₁_pos).mp (hDM.trans hle1)
    omega
  have hR₂_le_2X : (R₂ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
      hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
    have hD2_1 : (1 : ℝ) ≤ (D₂ : ℝ) := by exact_mod_cast (hD₁.trans hD)
    push_cast at h1; nlinarith only [h1, hD2_1, Nat.cast_nonneg (α := ℝ) R₂]
  have hDK : (D₁ : ℝ) / (K₁ : ℝ) ≤ (X : ℝ) ^ (-(ε / 10)) := by
    calc (D₁ : ℝ) / (K₁ : ℝ) ≤ (D₂ : ℝ) / (K₁ : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hD) hK₁_pos.le
      _ ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) / (K₁ : ℝ) := div_le_div_of_nonneg_right hD_hi hK₁_pos.le
      _ = (X : ℝ) ^ (-(ε / 10)) := by
          rw [div_div, mul_comm _ (K₁ : ℝ), ← div_div, div_self hK₁_pos.ne', one_div, Real.rpow_neg hXpos.le]

  -- 1. Main-term difference `‖stage1M1Bfi - stage1M1GoodBfi 2‖`:
  have hM1_diff := stage1M1_rough_diff_bound (M₁ := M₁) hε hX_ge1 hX1 hXpos hlogX_pos hP₀3 hP₀1
    hK₁ hK hK₂ hK₂X hK₁_pos hD₁ hD₂ hD₁_pos hDK hR₁ hR hR₂ hR₂_le_2X
    hβ_tau hβ_rough hγr Dset Rset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  -- 2. `S_1` rough difference bound:
  have hS1_tot := stage1S1_rough_diff_bound (a := a) (R₁ := R₁) (R₂ := R₂) hε rfl hη hCdiv_pos hDiv
    hX_ge1 hX1 hXpos hP₀3 hP₀1 hM₁ hM hK₁ hK₂ hK₂X hK₁_pos hMK_hi hD₁ hD hD₂ hD₁_pos
    hD₂_le_K₁ hD₂_le_3M₁ ha_lt_K₁ ha_le_X hDK hβ_tau hβ_rough hγr
  -- Combine all 4 pieces!
  have hrearr :
      (stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β) -
      (stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β) =
      (stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β) -
      (stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β) := by ring
  rw [hrearr]
  let L8 : ℝ := (1 + Real.log (7 * (X : ℝ))) ^ (8192 : ℝ)
  have hlog7_ge1 : (1 : ℝ) ≤ 1 + Real.log (7 * (X : ℝ)) := by
    linarith only [Real.log_nonneg (by linarith only [hX1] : (1 : ℝ) ≤ 7 * (X : ℝ))]
  have hL8_eq : (1 + Real.log (7 * (X : ℝ))) ^ (2 ^ 13) = L8 := by
    dsimp only [L8]; rw [← Real.rpow_natCast]; norm_num
  rw [hL8_eq] at hS1_tot
  have hL8_nn : 0 ≤ L8 := Real.rpow_nonneg (by linarith only [hlog7_ge1]) _

  have hsqrtP_lo : (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 10000) ≤ Real.sqrt (P₀ : ℝ) := by
    have hsq : ((1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 10000)) ^ 2 ≤ (P₀ : ℝ) := by
      have h1 : ((1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 10000)) ^ 2 =
          (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (4 * A + 20000) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.log (X : ℝ)) ^ (2 * A + 10000)) 2, ← Real.rpow_mul hlogX_pos.le]; ring_nf
      rw [h1]; linarith only [hP₀_lo, show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (4 * A + 20000) by positivity]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hinv_sqrtP : 1 / Real.sqrt (P₀ : ℝ) ≤ 2 / (Real.log (X : ℝ)) ^ (2 * A + 10000) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hP₀_pos) (by positivity)]
    linarith only [hsqrtP_lo]
  have hinv_P : 1 / (P₀ : ℝ) ≤ 2 / (Real.log (X : ℝ)) ^ (2 * A + 10000) := by
    have hsqrt_le : Real.sqrt (P₀ : ℝ) ≤ (P₀ : ℝ) := by
      have h1 : (1 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP₀1
      exact (Real.sqrt_le_sqrt (by nlinarith only [h1] : (P₀ : ℝ) ≤ (P₀ : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hP₀_pos.le)
    exact (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hP₀_pos) hsqrt_le).trans hinv_sqrtP
  have hPow_part :
      (16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 + 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η)) *
        (X : ℝ) ^ (-(ε / 20)) ≤ (1 / 128 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 200) := by
    have h1l : (1 : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ 17 :=
      one_le_pow₀ (by linarith only [Real.log_nonneg (by linarith only [hX1] : (1 : ℝ) ≤ 2 * (X : ℝ))])
    have hc : 16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 + 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) ≤
        K_pow * (1 + Real.log (2 * (X : ℝ))) ^ 17 := by
      dsimp only [K_pow]
      have hnn : 0 ≤ 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1l hnn
      linarith only [h2, h1l]
    rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 + 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η)) *
            (Real.log (X : ℝ)) ^ (2 * A + 200)
        ≤ K_pow * (1 + Real.log (2 * (X : ℝ))) ^ 17 * (Real.log (X : ℝ)) ^ (2 * A + 200) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ (1 / 128 : ℝ) * (X : ℝ) ^ (ε / 20) := hDomPow
  have hLog_part :
      64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (7 * (X : ℝ))) ^ 33 / (P₀ : ℝ) +
      128 * L8 / Real.sqrt (P₀ : ℝ) ≤
      (1 / 128 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 200) := by
    have hp33_8192 : (1 + Real.log (7 * (X : ℝ))) ^ 33 ≤ L8 := by
      dsimp only [L8]; rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog7_ge1 (by norm_num)
    have hsplit : (Real.log (X : ℝ)) ^ (2 * A + 10000) =
        (Real.log (X : ℝ)) ^ (9800 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 200) := by
      rw [← Real.rpow_add hlogX_pos, show (2 * A + 10000 : ℝ) = (9800 : ℝ) + (2 * A + 200) by ring]
    have hA1 : 64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (7 * (X : ℝ))) ^ 33 / (P₀ : ℝ) ≤
        128 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * L8 / (Real.log (X : ℝ)) ^ (2 * A + 10000) := by
      calc _ = (64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (7 * (X : ℝ))) ^ 33) * (1 / (P₀ : ℝ)) := by ring
        _ ≤ (64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * L8) * (2 / (Real.log (X : ℝ)) ^ (2 * A + 10000)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp33_8192 (by positivity)) hinv_P (by positivity)
              (mul_nonneg (by positivity) hL8_nn)
        _ = _ := by ring
    have hA2 : 128 * L8 / Real.sqrt (P₀ : ℝ) ≤
        256 * L8 / (Real.log (X : ℝ)) ^ (2 * A + 10000) := by
      calc _ = (128 * L8) * (1 / Real.sqrt (P₀ : ℝ)) := by ring
        _ ≤ (128 * L8) * (2 / (Real.log (X : ℝ)) ^ (2 * A + 10000)) :=
            mul_le_mul_of_nonneg_left hinv_sqrtP (mul_nonneg (by norm_num) hL8_nn)
        _ = _ := by ring
    have hcomb : (128 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 256) * L8 ≤ K_log * L8 :=
      mul_le_mul_of_nonneg_right (by dsimp only [K_log]; linarith only []) hL8_nn
    have hL9800_pos : 0 < (Real.log (X : ℝ)) ^ (9800 : ℝ) := Real.rpow_pos_of_pos hlogX_pos _
    calc _ ≤ 128 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * L8 / (Real.log (X : ℝ)) ^ (2 * A + 10000) +
            256 * L8 / (Real.log (X : ℝ)) ^ (2 * A + 10000) := add_le_add hA1 hA2
      _ = (128 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 256) * L8 / (Real.log (X : ℝ)) ^ (2 * A + 10000) := by
            rw [← add_div, ← add_mul]
      _ ≤ (K_log * L8) / ((Real.log (X : ℝ)) ^ (9800 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 200)) := by
            rw [hsplit]; exact div_le_div_of_nonneg_right hcomb (mul_nonneg hL9800_pos.le (by positivity))
      _ ≤ ((1 / 128 : ℝ) * (Real.log (X : ℝ)) ^ (9800 : ℝ)) /
            ((Real.log (X : ℝ)) ^ (9800 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 200)) :=
            div_le_div_of_nonneg_right hDomLog (mul_nonneg hL9800_pos.le (by positivity))
      _ = (1 / 128 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 200) := by
            rw [mul_comm (1 / 128 : ℝ), mul_div_mul_left _ _ hL9800_pos.ne']
  calc ‖(stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β) -
        (stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β)‖
      ≤ ‖stage1S1Bfi a M₁ Dset Rset γr K₁ K₂ β - stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β‖ +
        ‖stage1M1Bfi M₁ Dset Rset γr K₁ K₂ β - stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β‖ := norm_sub_le _ _
    _ ≤ (6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) +
          128 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * L8 / Real.sqrt (P₀ : ℝ)) +
        (16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) * (X : ℝ) ^ (-(ε / 20)) +
          64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (7 * (X : ℝ))) ^ 33 * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (P₀ : ℝ)) := by
        exact add_le_add hS1_tot hM1_diff
    _ = (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          ((16 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (2 * (X : ℝ))) ^ 17 + 6 * Cdiv ^ 7 * (7 : ℝ) ^ (3 * η)) *
            (X : ℝ) ^ (-(ε / 20)) +
           (64 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (1 + Real.log (7 * (X : ℝ))) ^ 33 / (P₀ : ℝ) +
            128 * L8 / Real.sqrt (P₀ : ℝ))) := by ring
    _ ≤ (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) *
          ((1 / 128 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 200) + (1 / 128 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 200)) :=
        mul_le_mul_of_nonneg_left (add_le_add hPow_part hLog_part) (by positivity)
    _ = (1 / 64 : ℝ) * (((M₁ : ℝ) * (K₁ : ℝ) ^ 2) / (D₁ : ℝ)) / (Real.log (X : ℝ)) ^ (2 * A + 200) := by ring
end

/-! ### 3. Exact `C₀ = 2` coprime-odd collapse of `stage1S1GoodBfi`, `stage1M1GoodBfi`, and `stage1S1TruncPerG` -/

/-- `s1InvPhaseBfi 1 u num = 1` unconditionally. -/
theorem s1InvPhaseBfi_one (u : ℕ) (num : ℤ) : s1InvPhaseBfi 1 u num = 1 := by
  unfold s1InvPhaseBfi
  rw [dite_eq_left ⟨le_rfl, Nat.coprime_one_right u⟩]
  have hz : (num : ZMod 1) * (↑(ZMod.unitOfCoprime u (Nat.coprime_one_right u))⁻¹ : ZMod 1) = 0 :=
    Subsingleton.elim _ _
  rw [hz]; exact AddChar.map_zero_eq_one _

/-- For `P₀`-rough `β` (`3 ≤ P₀`), `stage1S1GoodBfi` at `C₀ = 2` equals `stage1S1GoodParBfi` with `P_k1 = Odd`. -/
theorem stage1S1Good_eq_GoodPar_of_rough {a : ℤ} {M₁ P₀ K₁ K₂ : ℕ}
    (hP₀3 : 3 ≤ P₀) (hK₁ : 1 ≤ K₁) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (β : ℕ → ℂ)
    (hβ_rough : ∀ k, ¬ IsRough P₀ k → β k = 0) :
    stage1S1GoodBfi a M₁ 2 Dset Rset γr K₁ K₂ β =
      stage1S1GoodParBfi a M₁ 2 Dset Rset γr K₁ K₂ β Odd := by
  unfold stage1S1GoodBfi stage1S1GoodParBfi
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  congr 1; refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
  have hk₁1 : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
  by_cases hr₁ : IsRough P₀ k₁
  · by_cases hr₂ : IsRough P₀ k₂
    · have ho₁ : Odd k₁ := isRough_odd hP₀3 hr₁
      have ho₂ : Odd k₂ := isRough_odd hP₀3 hr₂
      by_cases hcond : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · have hg1 : Nat.gcd k₁ k₂ = 1 := by
          have := Nat.gcd_pos_of_pos_left k₂ hk₁1; omega
        rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2, by simpa [hg1] using ho₁, by simpa [hg1] using ho₂⟩]
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
    · simp [hβ_rough k₂ hr₂]
  · simp [hβ_rough k₁ hr₁]

/-- For `P₀`-rough `β` (`3 ≤ P₀`), `stage1M1GoodBfi` at `C₀ = 2` equals `stage1M1GoodParBfi` with `P_k1 = Odd`. -/
theorem stage1M1Good_eq_GoodPar_of_rough {M₁ P₀ K₁ K₂ : ℕ}
    (hP₀3 : 3 ≤ P₀) (hK₁ : 1 ≤ K₁) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (β : ℕ → ℂ)
    (hβ_rough : ∀ k, ¬ IsRough P₀ k → β k = 0) :
    stage1M1GoodBfi M₁ 2 Dset Rset γr K₁ K₂ β =
      stage1M1GoodParBfi M₁ 2 Dset Rset γr K₁ K₂ β Odd := by
  unfold stage1M1GoodBfi stage1M1GoodParBfi
  congr 1; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  dsimp only; congr 1
  refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
  have hk₁1 : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
  by_cases hr₁ : IsRough P₀ k₁
  · by_cases hr₂ : IsRough P₀ k₂
    · have ho₁ : Odd k₁ := isRough_odd hP₀3 hr₁
      have ho₂ : Odd k₂ := isRough_odd hP₀3 hr₂
      by_cases hcond : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * Nat.gcd r₁ r₂) = k₂ % (d * Nat.gcd r₁ r₂)
      · have hg1 : Nat.gcd k₁ k₂ = 1 := by
          have := Nat.gcd_pos_of_pos_left k₂ hk₁1; omega
        rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2, by simpa [hg1] using ho₁, by simpa [hg1] using ho₂⟩]
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩)]
    · simp [hβ_rough k₂ hr₂]
  · simp [hβ_rough k₁ hr₁]

/-- Clean coprime-odd truncated oscillatory `S_1` sum (`c_k = c₁ = c₂ = 1`, `Odd k₁`, `Odd k₂`, `k₁.Coprime k₂`)! -/
def stage1S1TruncPerGCoprime (a : ℤ) (M₁ g H_g : ℕ) (Dset Rset : Finset ℕ) (γr : ℕ → ℝ)
    (K₁ K₂ : ℕ) (β : ℕ → ℂ) : ℂ :=
  let R'set := (Finset.Icc 1 (Rset.sup id)).filter fun r' => g * r' ∈ Rset
  ∑ d ∈ Dset, ∑ r₁' ∈ R'set, ∑ r₂' ∈ R'set,
    if r₁'.Coprime r₂' then
      let L : ℕ := d * g * r₁' * r₂'
      ((γr (g * r₁') * γr (g * r₂') * ((M₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        ∑ k₁ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₁'))),
          ∑ k₂ ∈ (Finset.Icc K₁ K₂).filter (fun k => Nat.Coprime k (d * (g * r₂'))),
            if k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂ then
              let f' : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) / ((d * g : ℕ) : ℤ)
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (fun h => h ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * (M₁ : ℝ) / (L : ℝ)) *
                  s1InvPhaseBfi (k₁ * r₂') (r₁' * k₂) (a * f' * h)
            else 0
    else 0

/-- Exact collapse: `stage1S1TruncPerG` at `C₀ = 2`, `P_k1 = Odd` equals `stage1S1TruncPerGCoprime`! -/
theorem stage1S1TruncPerG_eq_coprime (a : ℤ) {M₁ g H_g K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁)
    (Dset Rset : Finset ℕ) (γr : ℕ → ℝ) (β : ℕ → ℂ) :
    stage1S1TruncPerG a M₁ 2 g H_g Dset Rset γr K₁ K₂ β Odd =
      stage1S1TruncPerGCoprime a M₁ g H_g Dset Rset γr K₁ K₂ β := by
  unfold stage1S1TruncPerG stage1S1TruncPerGCoprime
  dsimp only
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun r₂' _ => ?_
  by_cases hcop : r₁'.Coprime r₂'
  · rw [ite_eq_left hcop, ite_eq_left hcop]; congr 1
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ _ => ?_
    have hk₁1 : 1 ≤ k₁ := hK₁.trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
    have hlt_iff : Nat.gcd k₁ k₂ < 2 ↔ k₁.Coprime k₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have := Nat.gcd_pos_of_pos_left k₂ hk₁1; omega
    by_cases hc : k₁ ≠ k₂ ∧ k₁.Coprime k₂ ∧ k₁ % (d * g) = k₂ % (d * g) ∧ Odd k₁ ∧ Odd k₂
    · have hg1 : Nat.gcd k₁ k₂ = 1 := hc.2.1.gcd_eq_one
      have hcond1 : k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * g) = k₂ % (d * g) ∧
          Odd (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂) :=
        ⟨hc.1, hlt_iff.mpr hc.2.1, hc.2.2.1, by simpa [hg1] using hc.2.2.2.1, by simpa [hg1] using hc.2.2.2.2⟩
      rw [ite_eq_left hcond1, ite_eq_left hc]
      simp only [hg1, Nat.div_one, Nat.gcd_one_left, one_mul, s1InvPhaseBfi_one, mul_one]
    · have hnot : ¬ (k₁ ≠ k₂ ∧ Nat.gcd k₁ k₂ < 2 ∧ k₁ % (d * g) = k₂ % (d * g) ∧
          Odd (k₁ / Nat.gcd k₁ k₂) ∧ Odd (k₂ / Nat.gcd k₁ k₂)) := by
        intro h
        have hg1 : Nat.gcd k₁ k₂ = 1 := (hlt_iff.mp h.2.1).gcd_eq_one
        exact hc ⟨h.1, hlt_iff.mp h.2.1, h.2.2.1, by simpa [hg1] using h.2.2.2.1, by simpa [hg1] using h.2.2.2.2⟩
      rw [ite_eq_right hnot, ite_eq_right hc]
  · rw [ite_eq_right hcop, ite_eq_right hcop]

end
end Bfi47

