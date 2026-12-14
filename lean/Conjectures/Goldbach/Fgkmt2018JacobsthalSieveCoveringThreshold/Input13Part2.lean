import Mathlib.Algebra.Order.Chebyshev
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input13Part1

namespace FgkmtInput13
namespace Erdos687FgkmtH3
open Finset Filter Real
open scoped BigOperators Classical
set_option maxRecDepth 8192 in
lemma step_M_main_markov
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D κ δ η : ℝ} {r A m k : ℕ}
    (hk : k < m) (hD : 1 ≤ D) (hr : 1 ≤ r) (hA : 1 ≤ A)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hη_1000 : η ≤ 1 / 1000) (hA2D : (A : ℝ) ^ 2 * D * κ⁻¹ ^ A ≤ 1 / (1000 * η))
    (hA2D2 : (A : ℝ) ^ 2 * D ^ 2 ≤ 1 / (1000 * η)) (hδ_η : δ ≤ η ^ 1000)
    (hedge : ∀ i ∈ I k, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hw_nn : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hcodeg : ∀ v ∈ V, ∀ u ∈ V, v ≠ u →
      (∑ i ∈ I k, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤ δ)
    (hdeg : ∀ v ∈ V, degI (I k) E w v ≤ D * survP I E w k v)
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {W : Ω → Finset ℕ}
    (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hIH : ∀ e ⊆ V, e.card + 2 * r * k ≤ A →
      |fprob μ (fun ω => e ⊆ W ω) - survPE I E w k e| ≤ η ^ 100 * survPE I E w k e)
    {e : Finset ℕ} (heV : e ⊆ V) (hecard : e.card + 2 * r * (k + 1) ≤ A) :
    fprob μ (fun ω => e ⊆ W ω ∧
      η ^ 16 < |∑ v ∈ e, mTerm I E w k v (W ω) - ∑ v ∈ e, degI (I k) E w v / survP I E w k v|) ≤
      η ^ 62 * fprob μ (fun ω => e ⊆ W ω) := by
  have h2rk_eq : 2 * r * (k + 1) = 2 * r * k + 2 * r := by ring
  have hη_le1 : η ≤ 1 := by linarith
  have hη100_half : η ^ 100 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 100 by norm_num)).trans (by linarith)
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hPr_e_pos : 0 < fprob μ (fun ω => e ⊆ W ω) := by
    have hih := (abs_le.mp (hIH e heV (by omega))).1
    have := survPE_pos hk.le hw_nn e; nlinarith
  have hM_var : ∀ v ∈ e,
      fexpOn μ (fun ω => e ⊆ W ω) (fun ω => (mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v) ^ 2) ≤
        η ^ 96 * fprob μ (fun ω => e ⊆ W ω) := by
    intro v hv
    set μ_v : ℝ := degI (I k) E w v / survP I E w k v
    have hPv_pos : 0 < survP I E w k v := (survP_pos_and_le_one hw_nn k hk.le v).1
    have hμv_nn : 0 ≤ μ_v := div_nonneg (degI_nonneg (hw_nn k hk) v) hPv_pos.le
    have hμv_le : μ_v ≤ D := by rw [div_le_iff₀ hPv_pos]; exact hdeg v (heV hv)
    have hM1_lb := step_M_first_moment hk hD hA hη0 hη_1000 hA2D2 hedge hw_nn hdeg hIH heV hecard hv
    have hM2_ub := step_M_second_moment hk hD hr hA hκ0 hκ1 hδ0 hη0 hη_1000 hA2D hA2D2 hδ_η
      hedge hw_nn hcodeg hdeg hkap hIH heV hecard hv
    have hvar_eq : fexpOn μ (fun ω => e ⊆ W ω) (fun ω => (mTerm I E w k v (W ω) - μ_v) ^ 2) =
        fexpOn μ (fun ω => e ⊆ W ω) (fun ω => (mTerm I E w k v (W ω)) ^ 2) -
        2 * μ_v * fexpOn μ (fun ω => e ⊆ W ω) (fun ω => mTerm I E w k v (W ω)) +
        μ_v ^ 2 * fprob μ (fun ω => e ⊆ W ω) := by
      simp only [fexpOn, fprob, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    have h12D : (1 + 2 * μ_v) * η ^ 98 ≤ η ^ 96 := by
      have h1 : 1 + 2 * μ_v ≤ 3 * ((A : ℝ) ^ 2 * D ^ 2) := by
        have : 1 ≤ (A : ℝ) ^ 2 := by nlinarith
        have : D ≤ D ^ 2 := by nlinarith
        nlinarith
      calc (1 + 2 * μ_v) * η ^ 98
          ≤ 3 * (1 / (1000 * η)) * η ^ 98 :=
            mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hA2D2 (by norm_num))) (by positivity)
        _ = 3 * η ^ 97 / 1000 := by field_simp [hη0.ne']
        _ ≤ η ^ 96 := by
            have : η ^ 97 ≤ η ^ 96 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
            linarith [pow_pos hη0 97]
    rw [hvar_eq]
    nlinarith [hM1_lb, hM2_ub, hPr_e_pos]
  set L : ℝ := ∑ v ∈ e, degI (I k) E w v / survP I E w k v
  have hmono : fprob μ (fun ω => e ⊆ W ω ∧ η ^ 16 < |∑ v ∈ e, mTerm I E w k v (W ω) - L|) ≤
      fprob μ (fun ω => e ⊆ W ω ∧ (η ^ 16) ^ 2 < (∑ v ∈ e, mTerm I E w k v (W ω) - L) ^ 2) := by
    refine fprob_mono hμ0 fun ω ⟨hW, hlt⟩ => ⟨hW, ?_⟩
    have hsq := pow_lt_pow_left₀ hlt (pow_nonneg hη0.le 16) (by norm_num : 2 ≠ 0)
    rwa [sq_abs] at hsq
  have hmark := fprob_markov_on_gt hμ0 (fun ω => e ⊆ W ω)
    (X := fun ω => (∑ v ∈ e, mTerm I E w k v (W ω) - L) ^ 2) (fun ω _ => sq_nonneg _)
    (pow_pos (pow_pos hη0 16) 2)
  have hCS : ∀ ω : Ω, (∑ v ∈ e, mTerm I E w k v (W ω) - L) ^ 2 ≤
      (A : ℝ) * ∑ v ∈ e, (mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v) ^ 2 := by
    intro ω
    rw [show (∑ v ∈ e, mTerm I E w k v (W ω) - L) =
        ∑ v ∈ e, (mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v) by
          simp only [L, Finset.sum_sub_distrib]]
    have h1 := sq_sum_le_card_mul_sum_sq (s := e)
      (f := fun v => mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v)
    have heA : (e.card : ℝ) ≤ A := by exact_mod_cast (show e.card ≤ A by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right heA (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum_CS : fexpOn μ (fun ω => e ⊆ W ω) (fun ω => (∑ v ∈ e, mTerm I E w k v (W ω) - L) ^ 2) ≤
      (A : ℝ) ^ 2 * η ^ 96 * fprob μ (fun ω => e ⊆ W ω) := by
    calc fexpOn μ (fun ω => e ⊆ W ω) (fun ω => (∑ v ∈ e, mTerm I E w k v (W ω) - L) ^ 2)
        ≤ ∑ ω : Ω, (if e ⊆ W ω then
            (A : ℝ) * ∑ v ∈ e, μ ω * (mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs
          · rw [← Finset.mul_sum, ← mul_assoc, mul_comm (A : ℝ), mul_assoc]
            exact mul_le_mul_of_nonneg_left (hCS ω) (hμ0 ω)
          · exact le_rfl
      _ = (A : ℝ) * ∑ v ∈ e, fexpOn μ (fun ω => e ⊆ W ω)
            (fun ω => (mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v) ^ 2) := by
          have hrew : ∀ ω : Ω, (if e ⊆ W ω then
              (A : ℝ) * ∑ v ∈ e, μ ω * (mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v) ^ 2 else 0) =
              (A : ℝ) * ∑ v ∈ e,
                if e ⊆ W ω then μ ω * (mTerm I E w k v (W ω) - degI (I k) E w v / survP I E w k v) ^ 2 else 0 := by
            intro ω; by_cases hW : e ⊆ W ω <;> simp [hW]
          simp_rw [hrew, ← Finset.mul_sum]; congr 1; simp only [fexpOn]; exact Finset.sum_comm
      _ ≤ (A : ℝ) * ∑ _v ∈ e, η ^ 96 * fprob μ (fun ω => e ⊆ W ω) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hM_var) (by positivity)
      _ = (A : ℝ) * ((e.card : ℝ) * (η ^ 96 * fprob μ (fun ω => e ⊆ W ω))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ) * ((A : ℝ) * (η ^ 96 * fprob μ (fun ω => e ⊆ W ω))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show e.card ≤ A by omega)) (by positivity)) (by positivity)
      _ = (A : ℝ) ^ 2 * η ^ 96 * fprob μ (fun ω => e ⊆ W ω) := by ring
  have hA2_96 : (A : ℝ) ^ 2 * η ^ 96 ≤ η ^ 94 := by
    have h1 : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 * D ^ 2 := by
      have : 1 ≤ D ^ 2 := by nlinarith
      nlinarith [sq_nonneg (A : ℝ)]
    calc (A : ℝ) ^ 2 * η ^ 96 ≤ (1 / (1000 * η)) * η ^ 96 :=
          mul_le_mul_of_nonneg_right (h1.trans hA2D2) (by positivity)
      _ = η ^ 95 / 1000 := by field_simp [hη0.ne']
      _ ≤ η ^ 94 := by
          have : η ^ 95 ≤ η ^ 94 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
          linarith [pow_pos hη0 95]
  calc fprob μ (fun ω => e ⊆ W ω ∧ η ^ 16 < |∑ v ∈ e, mTerm I E w k v (W ω) - L|)
      ≤ ((A : ℝ) ^ 2 * η ^ 96 * fprob μ (fun ω => e ⊆ W ω)) / (η ^ 16) ^ 2 :=
        hmono.trans (hmark.trans (div_le_div_of_nonneg_right hsum_CS (by positivity)))
    _ ≤ (η ^ 94 * fprob μ (fun ω => e ⊆ W ω)) / (η ^ 16) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA2_96 hPr_e_pos.le) (by positivity)
    _ = η ^ 62 * fprob μ (fun ω => e ⊆ W ω) := by field_simp [hη0.ne']

set_option maxRecDepth 8192 in
lemma step_assemble_final
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {E_ev : Ω → Prop} {Y_fn S_fn M_fn Err_fn : Ω → ℝ} {L P_k η : ℝ}
    (hη0 : 0 < η) (hη_1000 : η ≤ 1 / 1000) (hPk_pos : 0 < P_k)
    (hL_nn : 0 ≤ L) (hexpL_ge : 1000 * η ≤ Real.exp (-L))
    (hPr_e : |fprob μ E_ev - P_k| ≤ η ^ 100 * P_k)
    (hY_all : ∀ ω, 0 ≤ Y_fn ω ∧ Y_fn ω ≤ 1 ∧
      Real.exp (-S_fn ω - η ^ 100) ≤ Y_fn ω ∧ Y_fn ω ≤ Real.exp (-S_fn ω + η ^ 100))
    (hS_M : ∀ ω, |S_fn ω - M_fn ω| ≤ Err_fn ω)
    (hPr_err : fprob μ (fun ω => E_ev ω ∧ η ^ 16 < Err_fn ω) ≤ (6 / 1000) * η ^ 16 * fprob μ E_ev)
    (hPr_main : fprob μ (fun ω => E_ev ω ∧ η ^ 16 < |M_fn ω - L|) ≤ η ^ 62 * fprob μ E_ev) :
    |fexpOn μ E_ev Y_fn - P_k * Real.exp (-L)| ≤ η ^ 10 * (P_k * Real.exp (-L)) := by
  have hη_le1 : η ≤ 1 := by linarith
  have hη100_half : η ^ 100 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 100 by norm_num)).trans (by linarith)
  have hPr_b := abs_le.mp hPr_e
  have hPr_pos : 0 < fprob μ E_ev := by nlinarith
  have hexpL_le1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let GoodG : Ω → Prop := fun ω => Err_fn ω ≤ η ^ 16 ∧ |M_fn ω - L| ≤ η ^ 16
  have hY_diff : |fexpOn μ E_ev Y_fn - Real.exp (-L) * fprob μ E_ev| ≤
      (1 / 4) * η ^ 10 * Real.exp (-L) * fprob μ E_ev := by
    have hdiff_eq : fexpOn μ E_ev Y_fn - Real.exp (-L) * fprob μ E_ev =
        ∑ ω : Ω, if E_ev ω then μ ω * (Y_fn ω - Real.exp (-L)) else 0 := by
      rw [fexpOn, fprob, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hdiff_eq]
    have habs_le : |∑ ω : Ω, if E_ev ω then μ ω * (Y_fn ω - Real.exp (-L)) else 0| ≤
        ∑ ω : Ω, if E_ev ω then μ ω * |Y_fn ω - Real.exp (-L)| else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
      split_ifs
      · rw [abs_mul, abs_of_nonneg (hμ0 ω)]
      · simp
    have hgood_bound : ∀ ω, GoodG ω → |Y_fn ω - Real.exp (-L)| ≤ 6 * η ^ 16 * Real.exp (-L) := by
      intro ω ⟨hE, hM⟩
      have hSL : |S_fn ω - L| ≤ 2 * η ^ 16 := by
        have htri := abs_sub_le (S_fn ω) (M_fn ω) L; linarith [hS_M ω]
      have hSL_b := abs_le.mp hSL
      have hη100_16 : η ^ 100 ≤ η ^ 16 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
      have h3η16 : 3 * η ^ 16 ≤ 1 / 2 := by
        have : η ^ 16 ≤ 1 / 1000 :=
          (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 16 by norm_num)).trans (by simpa using hη_1000)
        linarith
      have hlo : Real.exp (-L) * (1 - 3 * η ^ 16) ≤ Y_fn ω := by
        calc Real.exp (-L) * (1 - 3 * η ^ 16)
            ≤ Real.exp (-L) * Real.exp (-(3 * η ^ 16)) :=
              mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (Real.exp_pos _).le
          _ = Real.exp (-L - 3 * η ^ 16) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-S_fn ω - η ^ 100) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Y_fn ω := (hY_all ω).2.2.1
      have hhi : Y_fn ω ≤ Real.exp (-L) * (1 + 6 * η ^ 16) := by
        calc Y_fn ω ≤ Real.exp (-S_fn ω + η ^ 100) := (hY_all ω).2.2.2
          _ ≤ Real.exp (-L + 3 * η ^ 16) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (-L) * Real.exp (3 * η ^ 16) := Real.exp_add _ _
          _ ≤ Real.exp (-L) * (1 + 2 * (3 * η ^ 16)) :=
              mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul (by positivity) h3η16) (Real.exp_pos _).le
          _ = Real.exp (-L) * (1 + 6 * η ^ 16) := by ring
      rw [abs_le]; constructor <;> nlinarith [Real.exp_pos (-L), pow_pos hη0 16]
    have hsplit_sum : (∑ ω : Ω, if E_ev ω then μ ω * |Y_fn ω - Real.exp (-L)| else 0) ≤
        6 * η ^ 16 * Real.exp (-L) * fprob μ E_ev + fprob μ (fun ω => E_ev ω ∧ ¬ GoodG ω) := by
      rw [fprob, fprob, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hW : E_ev ω
      · by_cases hG : GoodG ω
        · simp only [hW, hG, not_true_eq_false, and_false, ↓reduceIte, add_zero]
          have := hgood_bound ω hG; nlinarith [hμ0 ω]
        · simp only [hW, hG, not_false_eq_true, and_true, ↓reduceIte]
          have hY01 := hY_all ω
          have hdiff1 : |Y_fn ω - Real.exp (-L)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [Real.exp_pos (-L)]
          have h1 : μ ω * |Y_fn ω - Real.exp (-L)| ≤ μ ω := by
            calc _ ≤ μ ω * 1 := mul_le_mul_of_nonneg_left hdiff1 (hμ0 ω)
              _ = μ ω := mul_one _
          have h2 : 0 ≤ 6 * η ^ 16 * Real.exp (-L) * μ ω := mul_nonneg (by positivity) (hμ0 ω)
          linarith
      · simp [hW]
    have hbad_pr : fprob μ (fun ω => E_ev ω ∧ ¬ GoodG ω) ≤ η ^ 15 * fprob μ E_ev := by
      have hsub : fprob μ (fun ω => E_ev ω ∧ ¬ GoodG ω) ≤
          fprob μ (fun ω => (E_ev ω ∧ η ^ 16 < Err_fn ω) ∨ (E_ev ω ∧ η ^ 16 < |M_fn ω - L|)) := by
        refine fprob_mono hμ0 fun ω ⟨hW, hG⟩ => ?_
        simp only [GoodG, not_and_or, not_le] at hG
        rcases hG with h1 | h2
        · exact Or.inl ⟨hW, h1⟩
        · exact Or.inr ⟨hW, h2⟩
      have hor := fprob_or_le hμ0
        (fun ω => E_ev ω ∧ η ^ 16 < Err_fn ω) (fun ω => E_ev ω ∧ η ^ 16 < |M_fn ω - L|)
      have hnum : (6 / 1000) * η ^ 16 + η ^ 62 ≤ η ^ 15 := by
        have h1 : η ^ 16 ≤ (1 / 1000) * η ^ 15 := by rw [pow_succ]; nlinarith [pow_pos hη0 15]
        have h2 : η ^ 62 ≤ (1 / 1000) * η ^ 15 := by
          have : η ^ 47 ≤ 1 / 1000 :=
            (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 47 by norm_num)).trans (by simpa using hη_1000)
          calc η ^ 62 = η ^ 47 * η ^ 15 := by ring
            _ ≤ (1 / 1000) * η ^ 15 := mul_le_mul_of_nonneg_right this (by positivity)
        linarith [pow_pos hη0 15]
      calc _ ≤ (6 / 1000) * η ^ 16 * fprob μ E_ev + η ^ 62 * fprob μ E_ev :=
            hsub.trans (hor.trans (add_le_add hPr_err hPr_main))
        _ = ((6 / 1000) * η ^ 16 + η ^ 62) * fprob μ E_ev := by ring
        _ ≤ η ^ 15 * fprob μ E_ev := mul_le_mul_of_nonneg_right hnum hPr_pos.le
    have hη15_exp : η ^ 15 ≤ (η ^ 14 / 1000) * Real.exp (-L) := by
      calc η ^ 15 = (η ^ 14 / 1000) * (1000 * η) := by ring
        _ ≤ (η ^ 14 / 1000) * Real.exp (-L) := mul_le_mul_of_nonneg_left hexpL_ge (by positivity)
    have hcoeff : 6 * η ^ 16 + η ^ 14 / 1000 ≤ (1 / 4) * η ^ 10 := by
      have h1 : η ^ 16 ≤ (1 / 1000) * η ^ 10 := by
        have : η ^ 6 ≤ 1 / 1000 :=
          (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 6 by norm_num)).trans (by simpa using hη_1000)
        calc η ^ 16 = η ^ 6 * η ^ 10 := by ring
          _ ≤ (1 / 1000) * η ^ 10 := mul_le_mul_of_nonneg_right this (by positivity)
      have h2 : η ^ 14 ≤ η ^ 10 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
      linarith [pow_pos hη0 10]
    calc _ ≤ 6 * η ^ 16 * Real.exp (-L) * fprob μ E_ev + η ^ 15 * fprob μ E_ev :=
          habs_le.trans (hsplit_sum.trans (add_le_add_right hbad_pr _))
      _ ≤ 6 * η ^ 16 * Real.exp (-L) * fprob μ E_ev +
            (η ^ 14 / 1000) * Real.exp (-L) * fprob μ E_ev := add_le_add_right (mul_le_mul_of_nonneg_right hη15_exp hPr_pos.le) _
      _ = (6 * η ^ 16 + η ^ 14 / 1000) * Real.exp (-L) * fprob μ E_ev := by ring
      _ ≤ (1 / 4) * η ^ 10 * Real.exp (-L) * fprob μ E_ev :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le) hPr_pos.le
  have htri := abs_sub_le (fexpOn μ E_ev Y_fn) (Real.exp (-L) * fprob μ E_ev) (P_k * Real.exp (-L))
  have hterm2 : |Real.exp (-L) * fprob μ E_ev - P_k * Real.exp (-L)| ≤
      η ^ 100 * (P_k * Real.exp (-L)) := by
    rw [show Real.exp (-L) * fprob μ E_ev - P_k * Real.exp (-L) =
        Real.exp (-L) * (fprob μ E_ev - P_k) by ring, abs_mul, abs_of_pos (Real.exp_pos (-L))]
    calc Real.exp (-L) * |fprob μ E_ev - P_k| ≤ Real.exp (-L) * (η ^ 100 * P_k) :=
          mul_le_mul_of_nonneg_left hPr_e (Real.exp_pos _).le
      _ = η ^ 100 * (P_k * Real.exp (-L)) := by ring
  have hterm1 : (1 / 4) * η ^ 10 * Real.exp (-L) * fprob μ E_ev ≤
      (1 / 2) * η ^ 10 * (P_k * Real.exp (-L)) := by
    calc _ ≤ (1 / 4) * η ^ 10 * Real.exp (-L) * (2 * P_k) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = (1 / 2) * η ^ 10 * (P_k * Real.exp (-L)) := by ring
  have hη100_10 : η ^ 100 ≤ (1 / 2) * η ^ 10 := by
    have : η ^ 90 ≤ 1 / 2 :=
      (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 90 by norm_num)).trans (by linarith)
    calc η ^ 100 = η ^ 90 * η ^ 10 := by ring
      _ ≤ (1 / 2) * η ^ 10 := mul_le_mul_of_nonneg_right this (by positivity)
  have hpos_P : 0 ≤ P_k * Real.exp (-L) := mul_nonneg hPk_pos.le (Real.exp_pos _).le
  calc _ ≤ (1 / 2) * η ^ 10 * (P_k * Real.exp (-L)) + η ^ 100 * (P_k * Real.exp (-L)) :=
        htri.trans (add_le_add (hY_diff.trans hterm1) hterm2)
    _ ≤ η ^ 10 * (P_k * Real.exp (-L)) := by nlinarith

set_option maxRecDepth 8192 in
lemma packing_quant_step
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D κ δ : ℝ} {r A m k : ℕ}
    (hk : k < m) (hD : 1 ≤ D) (hr : 1 ≤ r) (hA : 1 ≤ A)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hδ0 : 0 < δ)
    (hdisj : ∀ j₁ < m, ∀ j₂ < m, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂))
    (hsmall : δ ≤ (κ ^ A / (1000 * Real.exp ((A : ℝ) * D))) ^ (10 ^ (m + 2)))
    (hedge : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hprob : ∀ j < m, ∀ i ∈ I j, (∑ e ∈ E i, w i e) = 1 ∧ ∀ e ∈ E i, 0 ≤ w i e)
    (hsparse : ∀ j < m, ∀ i ∈ I j, ∀ v ∈ V,
      (∑ e ∈ (E i).filter (v ∈ ·), w i e) ≤ δ / Real.sqrt (I j).card)
    (hcodeg : ∀ j < m, ∀ v ∈ V, ∀ u ∈ V, v ≠ u →
      (∑ i ∈ I j, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤ δ)
    (hdeg : ∀ j < m, ∀ v ∈ V, degI (I j) E w v ≤ D * survP I E w j v)
    (hkap : ∀ j ≤ m, ∀ v ∈ V, κ ≤ survP I E w j v)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {pick : Ω → ℕ → Finset ℕ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hpick_in : ∀ ω, ∀ p ∈ (Finset.range k).biUnion I, pick ω p = ∅ ∨ pick ω p ∈ E p)
    (hpick_out : ∀ ω, ∀ p, p ∉ (Finset.range k).biUnion I → pick ω p = ∅)
    (hIH : ∀ e ⊆ V, e.card + 2 * r * k ≤ A →
      |fprob μ (fun ω => e ⊆ V \ ((Finset.range k).biUnion I).biUnion (pick ω)) -
        survPE I E w k e| ≤ δ ^ ((1 : ℝ) / (10 ^ (k + 1) : ℕ)) * survPE I E w k e) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (μ' : Ω' → ℝ) (pick' : Ω' → ℕ → Finset ℕ),
      (∀ ω, 0 ≤ μ' ω) ∧ (∑ ω, μ' ω = 1) ∧
      (∀ ω, ∀ p ∈ (Finset.range (k + 1)).biUnion I, pick' ω p = ∅ ∨ pick' ω p ∈ E p) ∧
      (∀ ω, ∀ p, p ∉ (Finset.range (k + 1)).biUnion I → pick' ω p = ∅) ∧
      (∀ e ⊆ V, e.card + 2 * r * (k + 1) ≤ A →
        |fprob μ' (fun ω => e ⊆ V \ ((Finset.range (k + 1)).biUnion I).biUnion (pick' ω)) -
          survPE I E w (k + 1) e| ≤ δ ^ ((1 : ℝ) / (10 ^ (k + 2) : ℕ)) * survPE I E w (k + 1) e) := by
  have hused_succ : (Finset.range (k + 1)).biUnion I = (Finset.range k).biUnion I ∪ I k := by
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  have hdisj_used : Disjoint ((Finset.range k).biUnion I) (I k) := by
    rw [Finset.disjoint_biUnion_left]
    intro j hj
    exact hdisj j (lt_trans (Finset.mem_range.mp hj) hk) k hk (ne_of_lt (Finset.mem_range.mp hj))
  by_cases hA_small : A < 2 * r * (k + 1)
  · refine ⟨Ω, inferInstance, μ, pick, hμ0, hμ1, ?_, ?_, fun _ _ hcard => by omega⟩
    · intro ω p hp; rw [hused_succ, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact hpick_in ω p hp
      · exact Or.inl (hpick_out ω p (Finset.disjoint_right.mp hdisj_used hp))
    · intro ω p hp; rw [hused_succ, Finset.mem_union, not_or] at hp
      exact hpick_out ω p hp.1
  push Not at hA_small
  have h2rk_eq : 2 * r * (k + 1) = 2 * r * k + 2 * r := by ring
  have hw_nn : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e := fun j hj i hi => (hprob j hj i hi).2
  set B : ℝ := κ ^ A / (1000 * Real.exp ((A : ℝ) * D))
  have hBpos : 0 < B := div_pos (pow_pos hκ0 A) (by positivity)
  have hBle1 : B ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : κ ^ A ≤ 1 := pow_le_one₀ hκ0.le (by linarith)
    have h2 : 1 ≤ Real.exp ((A : ℝ) * D) := Real.one_le_exp (by positivity)
    linarith
  set t : ℕ := 10 ^ (k + 1)
  have ht_ge : 10 ≤ t := by
    simpa [t] using Nat.pow_le_pow_right (show 0 < 10 by norm_num) (Nat.succ_pos k)
  have h100t_le : 100 * t ≤ 10 ^ (m + 2) := by
    have h1 : 100 * t = 10 ^ (k + 3) := by
      simp only [t]; rw [show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_add]; ring_nf
    rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  set η : ℝ := δ ^ ((1 : ℝ) / (100 * t : ℕ))
  have hη0 : 0 < η := Real.rpow_pos_of_pos hδ0 _
  have hη_pow100t : η ^ (100 * t) = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    have hne : ((100 * t : ℕ) : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hne, Real.rpow_one]
  have hη_le_B : η ≤ B := by
    have hδ_le_B : δ ≤ B ^ (100 * t) := hsmall.trans (pow_le_pow_of_le_one hBpos.le hBle1 h100t_le)
    have hpow : η ^ (100 * t) ≤ B ^ (100 * t) := by rwa [hη_pow100t]
    exact le_of_pow_le_pow_left₀ (show 100 * t ≠ 0 by positivity) hBpos.le hpow
  have hη100 : η ^ 100 = δ ^ ((1 : ℝ) / (t : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    have hexp : (1 : ℝ) / ((100 * t : ℕ) : ℝ) * ((100 : ℕ) : ℝ) = (1 : ℝ) / (t : ℝ) := by
      push_cast
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp [ht0]
    rw [hexp]
  have hη10 : η ^ 10 = δ ^ ((1 : ℝ) / (10 ^ (k + 2) : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]
    have h10t : (10 ^ (k + 2) : ℕ) = 10 * t := by simp only [t]; rw [pow_succ, mul_comm]
    have hexp : (1 : ℝ) / ((100 * t : ℕ) : ℝ) * ((10 : ℕ) : ℝ) = (1 : ℝ) / ((10 ^ (k + 2) : ℕ) : ℝ) := by
      rw [h10t]; push_cast
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      field_simp [ht0]
      norm_num
    rw [hexp]
  obtain ⟨hη_1000, _, hA2D, hA2D2, hexp_neg⟩ := eta_basic_bounds hD hA hκ0 hκ1 hη0 hη_le_B
  have hη_le1 : η ≤ 1 := by linarith
  have hδ_η : δ ≤ η ^ 1000 := by
    rw [← hη_pow100t]; exact pow_le_pow_of_le_one hη0.le hη_le1 (by omega)
  have hη33_half : η ^ 33 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 33 by norm_num)).trans (by linarith)
  let W : Ω → Finset ℕ := fun ω => V \ ((Finset.range k).biUnion I).biUnion (pick ω)
  have hIH_η : ∀ e ⊆ V, e.card + 2 * r * k ≤ A →
      |fprob μ (fun ω => e ⊆ W ω) - survPE I E w k e| ≤ η ^ 100 * survPE I E w k e := by
    intro e heV hcard; rw [hη100]; exact hIH e heV hcard
  let Step : Type := ∀ i : I k, { e : Finset ℕ // e ∈ insert ∅ (E i.1) }
  let condProb : Finset ℕ → (i : I k) → { e : Finset ℕ // e ∈ insert ∅ (E i.1) } → ℝ :=
    fun W₀ i e =>
      if goodEvt I E w k η i.1 W₀ then
        if e.1 ∈ E i.1 ∧ e.1 ⊆ W₀ then (w i.1 e.1 / survPE I E w k e.1) / xNorm I E w k i.1 W₀ else 0
      else if e.1 = ∅ then 1 else 0
  have hcond_nn : ∀ W₀ (i : I k) e, 0 ≤ condProb W₀ i e := by
    intro W₀ i e; simp only [condProb]
    split_ifs with hF he
    · have hXhalf : 1 / 2 ≤ xNorm I E w k i.1 W₀ := by linarith [(abs_le.mp hF).1]
      exact div_nonneg (div_nonneg (hw_nn k hk i.1 i.2 e.1 he.1)
        (survPE_pos hk.le hw_nn e.1).le) (by linarith)
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  have hcond_sum : ∀ W₀ (i : I k), ∑ e, condProb W₀ i e = 1 := by
    intro W₀ i; simp only [condProb]
    by_cases hF : goodEvt I E w k η i.1 W₀
    · simp only [hF, ↓reduceIte]
      have hXpos : 0 < xNorm I E w k i.1 W₀ := by linarith [(abs_le.mp hF).1]
      rw [Finset.univ_eq_attach, Finset.sum_attach (insert ∅ (E i.1))
        (fun e => if e ∈ E i.1 ∧ e ⊆ W₀ then (w i.1 e / survPE I E w k e) / xNorm I E w k i.1 W₀ else 0),
        ← Finset.sum_filter]
      have hfilt : (insert ∅ (E i.1)).filter (fun e => e ∈ E i.1 ∧ e ⊆ W₀) =
          (E i.1).filter (· ⊆ W₀) := by ext e; simp only [Finset.mem_filter, Finset.mem_insert]; tauto
      rw [hfilt, ← Finset.sum_div]; exact div_self hXpos.ne'
    · simp only [hF, ↓reduceIte]
      rw [Finset.univ_eq_attach, Finset.sum_attach (insert ∅ (E i.1))
        (fun e => if e = ∅ then (1 : ℝ) else 0),
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_insert_self ∅ _)]
  let μ' : Ω × Step → ℝ := fun x => μ x.1 * ∏ i : I k, condProb (W x.1) i (x.2 i)
  let pick' : Ω × Step → ℕ → Finset ℕ := fun x p => if hp : p ∈ I k then (x.2 ⟨p, hp⟩).1 else pick x.1 p
  have hμ'0 : ∀ x, 0 ≤ μ' x := fun x =>
    mul_nonneg (hμ0 x.1) (Finset.prod_nonneg fun i _ => hcond_nn (W x.1) i (x.2 i))
  have hμ'1 : ∑ x : Ω × Step, μ' x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [μ', ← Finset.mul_sum]
    have hinner : ∀ ω : Ω, ∑ g : Step, ∏ i : I k, condProb (W ω) i (g i) = 1 := fun ω => by
      dsimp only [Step]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hcond_sum (W ω) i
    simp_rw [hinner, mul_one]; exact hμ1
  have hpick'_in : ∀ x, ∀ p ∈ (Finset.range (k + 1)).biUnion I, pick' x p = ∅ ∨ pick' x p ∈ E p := by
    intro x p hp; rw [hused_succ, Finset.mem_union] at hp
    by_cases hpI : p ∈ I k
    · simp only [pick', dite_eq_left hpI]; exact Finset.mem_insert.mp (x.2 ⟨p, hpI⟩).2
    · simp only [pick', dite_eq_right hpI]; exact hpick_in x.1 p (hp.resolve_right hpI)
  have hpick'_out : ∀ x, ∀ p, p ∉ (Finset.range (k + 1)).biUnion I → pick' x p = ∅ := by
    intro x p hp; rw [hused_succ, Finset.mem_union, not_or] at hp
    simp only [pick', dite_eq_right hp.2]; exact hpick_out x.1 p hp.1
  have hPr_notF := step_X_notF hk hD hA hA_small hκ0 hκ1 hδ0 hη0 hη_1000 hA2D hδ_η
    (hedge k hk) (hprob k hk) hw_nn (hsparse k hk) (hkap k hk.le) hμ0 hμ1 hIH_η
  refine ⟨Ω × Step, inferInstance, μ', pick', hμ'0, hμ'1, hpick'_in, hpick'_out, ?_⟩
  intro e heV hecard
  rw [← hη10]
  have hPr'_eq : fprob μ' (fun x => e ⊆ V \ ((Finset.range (k + 1)).biUnion I).biUnion (pick' x)) =
      fexpOn μ (fun ω => e ⊆ W ω) (fun ω => ySurv I E w k η e (W ω)) := by
    rw [fprob, fexpOn, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hcond_equiv : ∀ g : Step,
        (e ⊆ V \ ((Finset.range (k + 1)).biUnion I).biUnion (pick' (ω, g))) ↔
          (e ⊆ W ω ∧ ∀ i : I k, Disjoint e (g i).1) := by
      intro g
      have hbi : ((Finset.range (k + 1)).biUnion I).biUnion (pick' (ω, g)) =
          ((Finset.range k).biUnion I).biUnion (pick ω) ∪
            (I k).biUnion (fun p => if hp : p ∈ I k then (g ⟨p, hp⟩).1 else ∅) := by
        rw [hused_succ, Finset.union_biUnion]; congr 1
        · refine Finset.biUnion_congr rfl fun p hp => by
            simp [pick', Finset.disjoint_left.mp hdisj_used hp]
        · refine Finset.biUnion_congr rfl fun p hp => by simp [pick', hp]
      rw [hbi]
      constructor
      · intro hsub
        refine ⟨fun v hv => ?_, fun i => ?_⟩
        · have hv' := Finset.mem_sdiff.mp (hsub hv)
          exact Finset.mem_sdiff.mpr ⟨hv'.1, fun h => hv'.2 (Finset.mem_union_left _ h)⟩
        · rw [Finset.disjoint_left]; intro v hve hvg
          exact (Finset.mem_sdiff.mp (hsub hve)).2
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i.1, i.2, by simpa [i.2] using hvg⟩))
      · rintro ⟨hW, hD⟩ v hv
        have hvW := Finset.mem_sdiff.mp (hW hv)
        refine Finset.mem_sdiff.mpr ⟨hvW.1, ?_⟩
        rw [Finset.mem_union, not_or]
        refine ⟨hvW.2, fun hmem => ?_⟩
        obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hmem
        simp only [dite_eq_left hp] at hvp
        exact Finset.disjoint_left.mp (hD ⟨p, hp⟩) hv hvp
    by_cases hW : e ⊆ W ω
    · simp only [hW, ↓reduceIte, hcond_equiv, true_and]
      have hsum_step : (∑ g : Step, if ∀ i : I k, Disjoint e (g i).1 then μ' (ω, g) else 0) =
          μ ω * ∑ g : Step, ∏ i : I k, (if Disjoint e (g i).1 then condProb (W ω) i (g i) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hall : ∀ i : I k, Disjoint e (g i).1
        · rw [ite_eq_left hall]; simp only [μ']; congr 1
          exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hall i)).symm
        · rw [ite_eq_right hall]
          push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), mul_zero]
      rw [hsum_step, ySurv]; congr 1
      have hprod_sum : (∑ g : Step, ∏ i : I k, (if Disjoint e (g i).1 then condProb (W ω) i (g i) else 0)) =
          ∏ i : I k, ∑ e' : { e' : Finset ℕ // e' ∈ insert ∅ (E i.1) },
            if Disjoint e e'.1 then condProb (W ω) i e' else 0 :=
        (Fintype.prod_sum fun (i : I k) (e' : { e' : Finset ℕ // e' ∈ insert ∅ (E i.1) }) =>
          if Disjoint e e'.1 then condProb (W ω) i e' else 0).symm
      rw [hprod_sum, ← Finset.prod_attach (I k)]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsplit : (∑ e' : { e' : Finset ℕ // e' ∈ insert ∅ (E i.1) },
          if Disjoint e e'.1 then condProb (W ω) i e' else 0) +
          (∑ e' : { e' : Finset ℕ // e' ∈ insert ∅ (E i.1) },
          if ¬ Disjoint e e'.1 then condProb (W ω) i e' else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hcond_sum (W ω) i]
        exact Finset.sum_congr rfl fun e' _ => by by_cases h : Disjoint e e'.1 <;> simp [h]
      have hbad_eq : (∑ e' : { e' : Finset ℕ // e' ∈ insert ∅ (E i.1) },
          if ¬ Disjoint e e'.1 then condProb (W ω) i e' else 0) =
          if goodEvt I E w k η i.1 (W ω) then qHit I E w k e i.1 (W ω) else 0 := by
        by_cases hF : goodEvt I E w k η i.1 (W ω)
        · simp only [hF, ↓reduceIte, condProb, qHit]
          rw [Finset.univ_eq_attach, Finset.sum_attach (insert ∅ (E i.1))
            (fun e' => if ¬ Disjoint e e' then
              if e' ∈ E i.1 ∧ e' ⊆ W ω then (w i.1 e' / survPE I E w k e') / xNorm I E w k i.1 (W ω) else 0
              else 0), ← Finset.sum_filter]
          have hfilt : (insert ∅ (E i.1)).filter (fun e' => ¬ Disjoint e e') =
              (E i.1).filter (fun e' => ¬ Disjoint e e') := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hE, hnd⟩
              · exact absurd (Finset.disjoint_empty_right e) hnd
              · exact ⟨hE, hnd⟩
            · rintro ⟨hE, hnd⟩; exact ⟨Or.inr hE, hnd⟩
          rw [hfilt]
          have hrew : ∀ e' ∈ (E i.1).filter (fun e' => ¬ Disjoint e e'),
              (if e' ∈ E i.1 ∧ e' ⊆ W ω then (w i.1 e' / survPE I E w k e') / xNorm I E w k i.1 (W ω) else 0) =
              (if e' ⊆ W ω then (w i.1 e' / survPE I E w k e') / xNorm I E w k i.1 (W ω) else 0) :=
            fun e' he' => by simp [(Finset.mem_filter.mp he').1]
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
          congr 1; ext e'; simp only [Finset.mem_filter]; tauto
        · simp only [hF, ↓reduceIte, condProb]
          refine Finset.sum_eq_zero fun e' _ => ?_
          by_cases hnd : ¬ Disjoint e e'.1
          · rw [ite_eq_left hnd]
            by_cases hem : e'.1 = ∅
            · rw [hem] at hnd; exact absurd (Finset.disjoint_empty_right e) hnd
            · rw [ite_eq_right hem]
          · rw [ite_eq_right hnd]
      linarith
    · simp only [hW, ↓reduceIte, hcond_equiv, false_and, Finset.sum_const_zero]
  have h2r_le_A : 2 * r ≤ A := by omega
  have hPr_e_ih := hIH_η e heV (by omega)
  have hPr_e_lb : (1 - η ^ 100) * survPE I E w k e ≤ fprob μ (fun ω => e ⊆ W ω) := by
    linarith [(abs_le.mp hPr_e_ih).1]
  have hY_all := fun ω => step_Y_bounds_and_exp hk hD hA h2r_le_A hκ0 hκ1 hδ0 hη0 hη_1000
    hA2D hδ_η (hedge k hk) hw_nn (hsparse k hk) (hcodeg k hk) (hkap k hk.le) heV (by omega) (W ω)
  obtain ⟨hS_M, hPr_err⟩ := step_err_markov hk hD hA hκ0 hκ1 hη0 hη_1000 hA2D
    (hedge k hk) hw_nn (hdeg k hk) (hkap k hk.le) hμ0 hμ1 hPr_notF heV (by omega) hPr_e_lb
  have hPr_main := step_M_main_markov hk hD hr hA hκ0 hκ1 hδ0 hη0 hη_1000 hA2D hA2D2 hδ_η
    (hedge k hk) hw_nn (hcodeg k hk) (hdeg k hk) (hkap k hk.le) hμ0 hIH_η heV hecard
  set L : ℝ := ∑ v ∈ e, degI (I k) E w v / survP I E w k v
  have hL_le : L ≤ (A : ℝ) * D := by
    calc L ≤ ∑ _v ∈ e, D := Finset.sum_le_sum fun v hv => by
            rw [div_le_iff₀ (survP_pos_and_le_one hw_nn k hk.le v).1]; exact hdeg k hk v (heV hv)
      _ = (e.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ) * D := mul_le_mul_of_nonneg_right (by exact_mod_cast (show e.card ≤ A by omega)) (by positivity)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun v _ =>
    div_nonneg (degI_nonneg (hw_nn k hk) v) (survP_pos_and_le_one hw_nn k hk.le v).1.le
  have hexpL_ge : 1000 * η ≤ Real.exp (-L) := hexp_neg.trans (Real.exp_le_exp.mpr (by linarith))
  rw [hPr'_eq, survPE_succ]
  exact step_assemble_final hμ0 hη0 hη_1000 (survPE_pos hk.le hw_nn e) hL_nn hexpL_ge
    hPr_e_ih hY_all (fun ω => hS_M (W ω)) hPr_err hPr_main

set_option maxRecDepth 8192 in
lemma packing_quant
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D κ δ : ℝ} {r A m : ℕ}
    (hD : 1 ≤ D) (hr : 1 ≤ r) (hA : 1 ≤ A)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hδ0 : 0 < δ)
    (hdisj : ∀ j₁ < m, ∀ j₂ < m, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂))
    (hsmall : δ ≤ (κ ^ A / (1000 * Real.exp ((A : ℝ) * D))) ^ (10 ^ (m + 2)))
    (hedge : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hprob : ∀ j < m, ∀ i ∈ I j, (∑ e ∈ E i, w i e) = 1 ∧ ∀ e ∈ E i, 0 ≤ w i e)
    (hsparse : ∀ j < m, ∀ i ∈ I j, ∀ v ∈ V,
      (∑ e ∈ (E i).filter (v ∈ ·), w i e) ≤ δ / Real.sqrt (I j).card)
    (hcodeg : ∀ j < m, ∀ v ∈ V, ∀ u ∈ V, v ≠ u →
      (∑ i ∈ I j, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤ δ)
    (hdeg : ∀ j < m, ∀ v ∈ V, degI (I j) E w v ≤ D * survP I E w j v)
    (hkap : ∀ j ≤ m, ∀ v ∈ V, κ ≤ survP I E w j v) :
    ∀ k ≤ m,
      ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (pick : Ω → ℕ → Finset ℕ),
        (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
        (∀ ω, ∀ p ∈ (Finset.range k).biUnion I, pick ω p = ∅ ∨ pick ω p ∈ E p) ∧
        (∀ ω, ∀ p, p ∉ (Finset.range k).biUnion I → pick ω p = ∅) ∧
        (∀ e ⊆ V, e.card + 2 * r * k ≤ A →
          |fprob μ (fun ω => e ⊆ V \ ((Finset.range k).biUnion I).biUnion (pick ω)) -
            survPE I E w k e| ≤ δ ^ ((1 : ℝ) / (10 ^ (k + 1) : ℕ)) * survPE I E w k e) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => ∅,
      fun _ => zero_le_one, by simp, fun _ _ h => by simp at h, fun _ _ _ => rfl, ?_⟩
    intro e heV _
    have hP0 : survPE I E w 0 e = 1 := by simp [survPE, survP]
    have hpr : fprob (fun _ : Unit => (1 : ℝ)) (fun _ => e ⊆ V \ (∅ : Finset ℕ)) = 1 := by
      simp [fprob, heV]
    simp only [Finset.range_zero, Finset.biUnion_empty, hP0, hpr, sub_self, abs_zero, mul_one]
    exact Real.rpow_nonneg hδ0.le _
  | succ k ih =>
    intro hkm
    obtain ⟨Ω, hFin, μ, pick, hμ0, hμ1, hpin, hpout, hIH⟩ := ih (Nat.le_of_succ_le hkm)
    exact packing_quant_step hkm hD hr hA hκ0 hκ1 hδ0 hdisj hsmall hedge hprob hsparse hcodeg
      hdeg hkap hμ0 hμ1 hpin hpout hIH

set_option maxRecDepth 8192 in
lemma geom_sum_one_fifth (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 5 : ℝ) ^ k = (5 / 4 : ℝ) * (1 - (1 / 5 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

set_option maxRecDepth 8192 in
lemma exists_good_partition
    {P V : Finset ℕ} {d : ℕ → ℕ → ℝ} {C U X : ℝ} {x m : ℕ}
    (hXx : X = (x : ℝ)) (hP : P.card ≤ x) (hV : V.card ≤ x ^ 100)
    (hC : 3 ≤ C) (hU : 1 ≤ U) (hX : 1 ≤ X)
    (hd_bounds : ∀ p ∈ P, ∀ q ∈ V, 0 ≤ d p q ∧ d p q ≤ X ^ (-3 / 5 : ℝ))
    (hd_sum : ∀ q ∈ V, |(∑ p ∈ P, d p q) - C| ≤ 1 / U ^ 2)
    (hunion : 2 * (m : ℝ) * X ^ 100 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) < 1) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j < m, I j ⊆ P) ∧
      (∀ j₁ < m, ∀ j₂ < m, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂)) ∧
      (∀ j < m, ∀ q ∈ V, |(∑ p ∈ I j, d p q) - (1 / 5 : ℝ) ^ j * Real.log 5| ≤ 2 / U ^ 2) := by
  have hlog5 := log_five_bounds
  have hCpos : 0 < C := by linarith
  let pWt : Fin (m + 1) → ℝ := fun j =>
    if j.1 < m then (1 / 5 : ℝ) ^ j.1 * Real.log 5 / C
    else 1 - ∑ k ∈ Finset.range m, (1 / 5 : ℝ) ^ k * Real.log 5 / C
  have hsum_m : ∑ k ∈ Finset.range m, (1 / 5 : ℝ) ^ k * Real.log 5 / C ≤ 25 / 36 := by
    have hrew : ∑ k ∈ Finset.range m, (1 / 5 : ℝ) ^ k * Real.log 5 / C =
        (∑ k ∈ Finset.range m, (1 / 5 : ℝ) ^ k) * (Real.log 5 / C) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, geom_sum_one_fifth]
    have h1 : (5 / 4 : ℝ) * (1 - (1 / 5 : ℝ) ^ m) ≤ 5 / 4 := by
      have : 0 ≤ (1 / 5 : ℝ) ^ m := by positivity
      linarith
    have h2 : Real.log 5 / C ≤ 5 / 9 := by
      rw [div_le_iff₀ hCpos]; linarith
    have h1nn : 0 ≤ (5 / 4 : ℝ) * (1 - (1 / 5 : ℝ) ^ m) := by
      have : (1 / 5 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc _ ≤ (5 / 4 : ℝ) * (5 / 9 : ℝ) :=
          mul_le_mul h1 h2 (div_nonneg (by linarith) hCpos.le) (by norm_num)
      _ = 25 / 36 := by norm_num
  have hpWt_nn : ∀ j : Fin (m + 1), 0 ≤ pWt j := by
    intro j; simp only [pWt]
    split_ifs
    · exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hCpos.le
    · linarith
  have hpWt_sum : ∑ j : Fin (m + 1), pWt j = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ j : Fin m, pWt j.castSucc =
        ∑ k ∈ Finset.range m, (1 / 5 : ℝ) ^ k * Real.log 5 / C := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (1 / 5 : ℝ) ^ k * Real.log 5 / C) m]
      refine Finset.sum_congr rfl fun j _ => by simp [pWt, j.isLt]
    have hlast : pWt (Fin.last m) = 1 - ∑ k ∈ Finset.range m, (1 / 5 : ℝ) ^ k * Real.log 5 / C := by
      simp [pWt]
    rw [hfirst, hlast]; ring
  have hpWt_le1 : ∀ j : Fin (m + 1), pWt j ≤ 1 := fun j => by
    rw [← hpWt_sum]
    exact Finset.single_le_sum (f := pWt) (fun c _ => hpWt_nn c) (Finset.mem_univ j)
  let Ω : Type := { p // p ∈ P } → Fin (m + 1)
  let μ : Ω → ℝ := fun ω => ∏ p : { p // p ∈ P }, pWt (ω p)
  have hμ0 : ∀ ω : Ω, 0 ≤ μ ω := fun ω => Finset.prod_nonneg fun p _ => hpWt_nn (ω p)
  have hμ1 : ∑ ω : Ω, μ ω = 1 := by
    change ∑ ω : { p // p ∈ P } → Fin (m + 1), ∏ p, pWt (ω p) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => hpWt_sum
  
  have hMGF : ∀ (j : Fin (m + 1)) (a : { p // p ∈ P } → ℝ) (M s : ℝ),
      0 ≤ M → (∀ p, 0 ≤ a p ∧ a p ≤ M) → |s| * M ≤ 1 →
      fexp μ (fun ω => Real.exp (s * ∑ p : { p // p ∈ P }, a p * ((if ω p = j then (1 : ℝ) else 0) - pWt j))) ≤
        Real.exp ((P.card : ℝ) * s ^ 2 * M ^ 2) := by
    intro j a M s hM0 ha hsM
    have hfac : fexp μ (fun ω => Real.exp (s * ∑ p : { p // p ∈ P }, a p * ((if ω p = j then (1 : ℝ) else 0) - pWt j))) =
        ∏ p : { p // p ∈ P }, ∑ c : Fin (m + 1),
          pWt c * Real.exp (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) := by
      have hrew : ∀ ω : Ω, μ ω * Real.exp (s * ∑ p : { p // p ∈ P }, a p * ((if ω p = j then (1 : ℝ) else 0) - pWt j)) =
          ∏ p : { p // p ∈ P }, (pWt (ω p) * Real.exp (s * a p * ((if ω p = j then (1 : ℝ) else 0) - pWt j))) := by
        intro ω
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => by ring_nf
      simp only [fexp]
      simp_rw [hrew]
      exact (Fintype.prod_sum fun (p : { p // p ∈ P }) (c : Fin (m + 1)) =>
        pWt c * Real.exp (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j))).symm
    rw [hfac]
    have hcoord : ∀ p : { p // p ∈ P },
        ∑ c : Fin (m + 1), pWt c * Real.exp (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) ≤
          Real.exp (s ^ 2 * M ^ 2) := by
      intro p
      have hterm : ∀ c : Fin (m + 1),
          pWt c * Real.exp (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) ≤
            pWt c * (1 + s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j) +
              (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) ^ 2) := by
        intro c
        refine mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq ?_) (hpWt_nn c)
        rw [abs_mul, abs_mul, abs_of_nonneg (ha p).1]
        have hdiff1 : |(if c = j then (1 : ℝ) else 0) - pWt j| ≤ 1 := by
          split_ifs
          · rw [abs_le]; constructor <;> linarith [hpWt_nn j, hpWt_le1 j]
          · rw [zero_sub, abs_neg, abs_of_nonneg (hpWt_nn j)]; exact hpWt_le1 j
        calc |s| * a p * |(if c = j then (1 : ℝ) else 0) - pWt j|
            ≤ |s| * M * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (ha p).2 (abs_nonneg s))
              hdiff1 (abs_nonneg _) (mul_nonneg (abs_nonneg s) hM0)
          _ = |s| * M := mul_one _
          _ ≤ 1 := hsM
      have hlin : ∑ c : Fin (m + 1), pWt c * (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) = 0 := by
        have h1 : ∀ c : Fin (m + 1), pWt c * (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) =
            (s * a p) * ((if c = j then pWt c else 0) - pWt j * pWt c) := by
          intro c; split_ifs <;> ring
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, hpWt_sum]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      have hsq : ∑ c : Fin (m + 1), pWt c * (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) ^ 2 ≤
          s ^ 2 * M ^ 2 := by
        calc _ ≤ ∑ c : Fin (m + 1), pWt c * (s ^ 2 * M ^ 2) := by
              refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hpWt_nn c)
              have hdiff1 : |(if c = j then (1 : ℝ) else 0) - pWt j| ≤ 1 := by
                split_ifs
                · rw [abs_le]; constructor <;> linarith [hpWt_nn j, hpWt_le1 j]
                · rw [zero_sub, abs_neg, abs_of_nonneg (hpWt_nn j)]; exact hpWt_le1 j
              have habs : |s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)| ≤ |s| * M := by
                rw [abs_mul, abs_mul, abs_of_nonneg (ha p).1]
                calc |s| * a p * |(if c = j then (1 : ℝ) else 0) - pWt j|
                    ≤ |s| * M * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (ha p).2 (abs_nonneg s))
                      hdiff1 (abs_nonneg _) (mul_nonneg (abs_nonneg s) hM0)
                  _ = |s| * M := mul_one _
              have hsq_le := pow_le_pow_left₀ (abs_nonneg _) habs 2
              simpa [sq_abs, mul_pow] using hsq_le
          _ = (∑ c : Fin (m + 1), pWt c) * (s ^ 2 * M ^ 2) := (Finset.sum_mul _ _ _).symm
          _ = s ^ 2 * M ^ 2 := by rw [hpWt_sum, one_mul]
      calc ∑ c : Fin (m + 1), pWt c * Real.exp (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j))
          ≤ ∑ c : Fin (m + 1), (pWt c + pWt c * (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) +
              pWt c * (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) ^ 2) := by
            refine Finset.sum_le_sum fun c _ => (hterm c).trans_eq (by ring)
        _ = (∑ c : Fin (m + 1), pWt c) +
            (∑ c : Fin (m + 1), pWt c * (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j))) +
            (∑ c : Fin (m + 1), pWt c * (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j)) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 1 + 0 + s ^ 2 * M ^ 2 := by rw [hpWt_sum, hlin]; linarith
        _ ≤ Real.exp (s ^ 2 * M ^ 2) := by linarith [Real.add_one_le_exp (s ^ 2 * M ^ 2)]
    calc ∏ p : { p // p ∈ P }, ∑ c : Fin (m + 1),
          pWt c * Real.exp (s * a p * ((if c = j then (1 : ℝ) else 0) - pWt j))
        ≤ ∏ _p : { p // p ∈ P }, Real.exp (s ^ 2 * M ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun c _ =>
            mul_nonneg (hpWt_nn c) (Real.exp_pos _).le) (fun p _ => hcoord p)
      _ = Real.exp (s ^ 2 * M ^ 2) ^ (Fintype.card { p // p ∈ P }) := Finset.prod_const _
      _ = Real.exp ((P.card : ℝ) * s ^ 2 * M ^ 2) := by
          rw [Fintype.card_coe, ← Real.exp_nat_mul]; ring_nf
  
  have hXpos : 0 < X := by linarith
  have hUpos : 0 < U := by linarith
  set M : ℝ := X ^ (-3 / 5 : ℝ)
  have hM0 : 0 ≤ M := Real.rpow_nonneg hXpos.le _
  set lam : ℝ := X ^ ((1 : ℝ) / 5) / (2 * U ^ 2)
  have hlam0 : 0 < lam := div_pos (Real.rpow_pos_of_pos hXpos _) (by positivity)
  have hlamM : lam * M ≤ 1 := by
    have hmul : X ^ ((1 : ℝ) / 5) * X ^ (-3 / 5 : ℝ) = X ^ (-2 / 5 : ℝ) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    have hle1 : X ^ (-2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by norm_num)
    have hU2 : 1 ≤ U ^ 2 := one_le_pow₀ hU
    calc lam * M = X ^ (-2 / 5 : ℝ) / (2 * U ^ 2) := by simp only [lam, M]; rw [div_mul_eq_mul_div, hmul]
      _ ≤ 1 / (2 * 1) := div_le_div₀ zero_le_one hle1 (by positivity) (by linarith)
      _ ≤ 1 := by norm_num
  have hP_M2 : (P.card : ℝ) * lam ^ 2 * M ^ 2 ≤ X ^ ((1 : ℝ) / 5) / (4 * U ^ 4) := by
    have hPX : (P.card : ℝ) ≤ X := by rw [hXx]; exact_mod_cast hP
    have hM2 : M ^ 2 = X ^ (-6 / 5 : ℝ) := by
      simp only [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    have hlam2 : lam ^ 2 = X ^ ((2 : ℝ) / 5) / (4 * U ^ 4) := by
      simp only [lam, div_pow, mul_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      congr 1; · congr 1; norm_num
      · ring
    calc (P.card : ℝ) * lam ^ 2 * M ^ 2
        ≤ X * lam ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPX (sq_nonneg _)) (sq_nonneg _)
      _ = (X * X ^ ((2 : ℝ) / 5) * X ^ (-6 / 5 : ℝ)) / (4 * U ^ 4) := by rw [hlam2, hM2]; ring
      _ = X ^ ((1 : ℝ) / 5) / (4 * U ^ 4) := by
          congr 1
          calc X * X ^ ((2 : ℝ) / 5) * X ^ (-6 / 5 : ℝ)
              = X ^ (1 : ℝ) * X ^ ((2 : ℝ) / 5) * X ^ (-6 / 5 : ℝ) := by rw [Real.rpow_one]
            _ = X ^ ((1 : ℝ) + (2 : ℝ) / 5 + (-6 / 5 : ℝ)) := by
                rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
            _ = X ^ ((1 : ℝ) / 5) := by congr 1; norm_num
  have hconc_qj : ∀ q ∈ V, ∀ j : Fin m,
      fprob μ (fun ω => 1 / U ^ 2 <
        |∑ p : { p // p ∈ P }, d p.1 q * ((if ω p = j.castSucc then (1 : ℝ) else 0) - pWt j.castSucc)|) ≤
        2 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) := by
    intro q hq j
    set Z : Ω → ℝ := fun ω =>
      ∑ p : { p // p ∈ P }, d p.1 q * ((if ω p = j.castSucc then (1 : ℝ) else 0) - pWt j.castSucc)
    have hone_side : ∀ s : ℝ, |s| = lam →
        fprob μ (fun ω => lam / U ^ 2 < s * Z ω) ≤ Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) := by
      intro s hs
      have hmono : fprob μ (fun ω => lam / U ^ 2 < s * Z ω) ≤
          fprob μ (fun ω => Real.exp (lam / U ^ 2) < Real.exp (s * Z ω)) :=
        fprob_mono hμ0 fun ω hω => Real.exp_lt_exp.mpr hω
      have hmark := fprob_markov_gt hμ0 (fun ω => (Real.exp_pos (s * Z ω)).le) (Real.exp_pos (lam / U ^ 2))
      have hmgf := hMGF j.castSucc (fun p => d p.1 q) M s hM0 (fun p => hd_bounds p.1 p.2 q hq) (by rwa [hs])
      have hs2 : s ^ 2 = lam ^ 2 := by rw [← sq_abs s, hs]
      have hdiv_exp : Real.exp ((P.card : ℝ) * s ^ 2 * M ^ 2) / Real.exp (lam / U ^ 2) ≤
          Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) := by
        rw [← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        rw [hs2]
        have hlam_U2 : lam / U ^ 2 = X ^ ((1 : ℝ) / 5) / (2 * U ^ 4) := by
          simp only [lam]; ring
        have hsub : X ^ ((1 : ℝ) / 5) / (4 * U ^ 4) - X ^ ((1 : ℝ) / 5) / (2 * U ^ 4) =
            -(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4)) := by ring
        rw [hlam_U2]
        linarith [hP_M2, hsub]
      exact hmono.trans (hmark.trans ((div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le).trans hdiv_exp))
    have hsplit : fprob μ (fun ω => 1 / U ^ 2 < |Z ω|) ≤
        fprob μ (fun ω => lam / U ^ 2 < lam * Z ω) + fprob μ (fun ω => lam / U ^ 2 < (-lam) * Z ω) := by
      have hsub : fprob μ (fun ω => 1 / U ^ 2 < |Z ω|) ≤
          fprob μ (fun ω => lam / U ^ 2 < lam * Z ω ∨ lam / U ^ 2 < (-lam) * Z ω) := by
        refine fprob_mono hμ0 fun ω hω => ?_
        have hlt : lam / U ^ 2 < lam * |Z ω| := by
          rw [show lam / U ^ 2 = lam * (1 / U ^ 2) by ring]
          exact mul_lt_mul_of_pos_left hω hlam0
        rcases le_or_gt 0 (Z ω) with hZ | hZ
        · rw [abs_of_nonneg hZ] at hlt; exact Or.inl hlt
        · rw [abs_of_neg hZ] at hlt; exact Or.inr (by linarith)
      exact hsub.trans (fprob_or_le hμ0 _ _)
    have hpos_side := hone_side lam (abs_of_pos hlam0)
    have hneg_side := hone_side (-lam) (by rw [abs_neg, abs_of_pos hlam0])
    linarith
  
  have hbad_lt : fprob μ (fun ω => ∃ q ∈ V, ∃ j ∈ (Finset.univ : Finset (Fin m)),
      1 / U ^ 2 < |∑ p : { p // p ∈ P }, d p.1 q * ((if ω p = j.castSucc then (1 : ℝ) else 0) - pWt j.castSucc)|) < 1 := by
    have h1 := fprob_exists_finset_le hμ0 V (fun q ω => ∃ j ∈ (Finset.univ : Finset (Fin m)),
      1 / U ^ 2 < |∑ p : { p // p ∈ P }, d p.1 q * ((if ω p = j.castSucc then (1 : ℝ) else 0) - pWt j.castSucc)|)
    have h2 : ∑ q ∈ V, fprob μ (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin m)),
        1 / U ^ 2 < |∑ p : { p // p ∈ P }, d p.1 q * ((if ω p = j.castSucc then (1 : ℝ) else 0) - pWt j.castSucc)|) ≤
        2 * (m : ℝ) * X ^ 100 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) := by
      calc _ ≤ ∑ q ∈ V, ∑ j : Fin m, fprob μ (fun ω => 1 / U ^ 2 <
              |∑ p : { p // p ∈ P }, d p.1 q * ((if ω p = j.castSucc then (1 : ℝ) else 0) - pWt j.castSucc)|) :=
            Finset.sum_le_sum fun q _ => fprob_exists_finset_le hμ0 Finset.univ _
        _ ≤ ∑ _q ∈ V, ∑ _j : Fin m, 2 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) :=
            Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j _ => hconc_qj q hq j
        _ = (V.card : ℝ) * ((m : ℝ) * (2 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ X ^ 100 * ((m : ℝ) * (2 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))))) := by
            have hVX : (V.card : ℝ) ≤ X ^ 100 := by rw [hXx]; exact_mod_cast hV
            exact mul_le_mul_of_nonneg_right hVX (by positivity)
        _ = 2 * (m : ℝ) * X ^ 100 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) := by ring
    exact (h1.trans h2).trans_lt hunion
  obtain ⟨ω, hω⟩ := exists_not_of_fprob_lt_one hμ1 hbad_lt
  push Not at hω
  let I : ℕ → Finset ℕ := fun j =>
    P.filter (fun p => if hp : p ∈ P then (ω ⟨p, hp⟩).1 = j else False)
  refine ⟨I, fun j _ => Finset.filter_subset _ _, ?_, ?_⟩
  · intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hpP := (Finset.mem_filter.mp hp1).1
    simp only [dite_eq_left hpP] at h1 h2
    exact hne (h1.symm.trans h2)
  · intro j hj q hq
    have hgood := hω q hq ⟨j, hj⟩ (Finset.mem_univ _)
    have hsum_I : ∑ p ∈ I j, d p q =
        ∑ p : { p // p ∈ P }, d p.1 q * (if ω p = (⟨j, hj⟩ : Fin m).castSucc then (1 : ℝ) else 0) := by
      dsimp only [I]
      rw [Finset.sum_filter, ← Finset.sum_attach P, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [dite_eq_left p.2, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> ring
    have hsum_diff : (∑ p ∈ I j, d p q) - pWt (⟨j, hj⟩ : Fin m).castSucc * ∑ p ∈ P, d p q =
        ∑ p : { p // p ∈ P }, d p.1 q * ((if ω p = (⟨j, hj⟩ : Fin m).castSucc then (1 : ℝ) else 0) -
          pWt (⟨j, hj⟩ : Fin m).castSucc) := by
      rw [hsum_I, ← Finset.sum_attach P (fun p => d p q), ← Finset.univ_eq_attach,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hpWtj : pWt (⟨j, hj⟩ : Fin m).castSucc = (1 / 5 : ℝ) ^ j * Real.log 5 / C := by
      simp [pWt, hj]
    have hmean : |pWt (⟨j, hj⟩ : Fin m).castSucc * (∑ p ∈ P, d p q) - (1 / 5 : ℝ) ^ j * Real.log 5| ≤
        1 / U ^ 2 := by
      have hrew : pWt (⟨j, hj⟩ : Fin m).castSucc * (∑ p ∈ P, d p q) - (1 / 5 : ℝ) ^ j * Real.log 5 =
          pWt (⟨j, hj⟩ : Fin m).castSucc * ((∑ p ∈ P, d p q) - C) := by
        rw [hpWtj]; field_simp [hCpos.ne']
      rw [hrew, abs_mul, abs_of_nonneg (hpWt_nn _)]
      calc pWt (⟨j, hj⟩ : Fin m).castSucc * |(∑ p ∈ P, d p q) - C|
          ≤ 1 * (1 / U ^ 2) := mul_le_mul (hpWt_le1 _) (hd_sum q hq) (abs_nonneg _) zero_le_one
        _ = 1 / U ^ 2 := one_mul _
    have htri := abs_sub_le (∑ p ∈ I j, d p q)
      (pWt (⟨j, hj⟩ : Fin m).castSucc * ∑ p ∈ P, d p q) ((1 / 5 : ℝ) ^ j * Real.log 5)
    rw [hsum_diff] at htri
    have hadd2 : 1 / U ^ 2 + 1 / U ^ 2 = 2 / U ^ 2 := by ring
    linarith

set_option maxRecDepth 8192 in
lemma survP_approx
    {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {m : ℕ} {U : ℝ} {q : ℕ}
    (hU : 100 ≤ U) (h5m : (5 : ℝ) ^ m ≤ U) (h4m : (4 : ℝ) ^ m / U ≤ 1 / 20)
    (hdeg_approx : ∀ j < m, |degI (I j) E w q - (1 / 5 : ℝ) ^ j * Real.log 5| ≤ 2 / U ^ 2) :
    ∀ j ≤ m, |survP I E w j q / (1 / 5 : ℝ) ^ j - 1| ≤ (4 : ℝ) ^ j / U := by
  have hlog5 := log_five_bounds
  have hUpos : 0 < U := by linarith
  intro j
  induction j with
  | zero =>
    intro _
    simp [survP]
    exact hUpos.le
  | succ j ih =>
    intro hjm
    have hjm_lt : j < m := hjm
    have h5pow_pos : 0 < (1 / 5 : ℝ) ^ j := by positivity
    have h5succ_pos : 0 < (1 / 5 : ℝ) ^ (j + 1) := by positivity
    
    set θ : ℝ := degI (I j) E w q / ((1 / 5 : ℝ) ^ j * Real.log 5) - 1
    have hθ_abs : |θ| ≤ 1 / U := by
      have hdenom_pos : 0 < (1 / 5 : ℝ) ^ j * Real.log 5 := mul_pos h5pow_pos (by linarith)
      have h5j : (5 : ℝ) ^ (j + 1) ≤ U :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hjm).trans h5m
      have hlb : 5 / U ≤ (1 / 5 : ℝ) ^ j * Real.log 5 := by
        have h1 : 5 / U ≤ (1 / 5 : ℝ) ^ j := by
          rw [div_le_iff₀ hUpos, one_div, inv_pow]
          have hpow_ne : (5 : ℝ) ^ j ≠ 0 := by positivity
          calc (5 : ℝ) = ((5 : ℝ) ^ j)⁻¹ * (5 : ℝ) ^ (j + 1) := by rw [pow_succ]; field_simp [hpow_ne]
            _ ≤ ((5 : ℝ) ^ j)⁻¹ * U := mul_le_mul_of_nonneg_left h5j (by positivity)
        calc 5 / U ≤ (1 / 5 : ℝ) ^ j := h1
          _ = (1 / 5 : ℝ) ^ j * 1 := (mul_one _).symm
          _ ≤ (1 / 5 : ℝ) ^ j * Real.log 5 := mul_le_mul_of_nonneg_left (by linarith) h5pow_pos.le
      have hrew : θ = (degI (I j) E w q - (1 / 5 : ℝ) ^ j * Real.log 5) / ((1 / 5 : ℝ) ^ j * Real.log 5) := by
        simp only [θ]; field_simp [hdenom_pos.ne']
      rw [hrew, abs_div, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
      calc |degI (I j) E w q - (1 / 5 : ℝ) ^ j * Real.log 5| ≤ 2 / U ^ 2 := hdeg_approx j hjm_lt
        _ ≤ (1 / U) * (5 / U) := by
            have : (1 / U) * (5 / U) = 5 / U ^ 2 := by ring
            rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg U)
        _ ≤ (1 / U) * ((1 / 5 : ℝ) ^ j * Real.log 5) := mul_le_mul_of_nonneg_left hlb (by positivity)
    set ε : ℝ := survP I E w j q / (1 / 5 : ℝ) ^ j - 1
    have hρ_le : (4 : ℝ) ^ j / U ≤ 1 / 20 := by
      have : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hjm)
      exact (div_le_div_of_nonneg_right this hUpos.le).trans h4m
    have hε_abs : |ε| ≤ (4 : ℝ) ^ j / U := ih (Nat.le_of_succ_le hjm)
    have h1ε_ge : 19 / 20 ≤ 1 + ε := by linarith [(abs_le.mp hε_abs).1]
    have h1ε_pos : 0 < 1 + ε := by linarith
    
    have hP_eq : survP I E w j q = (1 + ε) * (1 / 5 : ℝ) ^ j := by
      simp only [ε]; field_simp [h5pow_pos.ne']; ring
    have hd_eq : degI (I j) E w q = (1 + θ) * ((1 / 5 : ℝ) ^ j * Real.log 5) := by
      simp only [θ]; field_simp [h5pow_pos.ne', (show Real.log 5 ≠ 0 by linarith)]; ring
    have hrat_step : survP I E w (j + 1) q / (1 / 5 : ℝ) ^ (j + 1) =
        (1 + ε) * Real.exp (-Real.log 5 * (θ - ε) / (1 + ε)) := by
      have hdiv_dP : degI (I j) E w q / survP I E w j q =
          Real.log 5 + Real.log 5 * (θ - ε) / (1 + ε) := by
        rw [hP_eq, hd_eq]; field_simp [h5pow_pos.ne', h1ε_pos.ne']; ring
      have hexp5 : Real.exp (-Real.log 5) = (1 / 5 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5), one_div]
      rw [survP, hdiv_dP, hP_eq, pow_succ]
      rw [show -(Real.log 5 + Real.log 5 * (θ - ε) / (1 + ε)) =
          -Real.log 5 + (-Real.log 5 * (θ - ε) / (1 + ε)) by ring, Real.exp_add, hexp5]
      field_simp [h5pow_pos.ne']
    rw [hrat_step]
    set u : ℝ := -Real.log 5 * (θ - ε) / (1 + ε)
    set ρ : ℝ := (4 : ℝ) ^ j / U
    have hρ0 : 0 ≤ ρ := by positivity
    have hu_abs : |u| ≤ (22 / 10 : ℝ) * ρ := by
      have hθ_plus_ε : |θ - ε| ≤ (5 / 4 : ℝ) * ρ := by
        cases j with
        | zero =>
          have hε0 : ε = 0 := by simp [ε, survP]
          rw [hε0, sub_zero]
          have : ρ = 1 / U := by simp [ρ]
          rw [this]; linarith
        | succ j' =>
          have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ (j' + 1) := by
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (j' + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos j')
            simpa using this
          have hθ_quarter : |θ| ≤ ρ / 4 := by
            calc |θ| ≤ 1 / U := hθ_abs
              _ = 4 / U / 4 := by ring
              _ ≤ ρ / 4 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h4ge hUpos.le) (by norm_num)
          have htri : |θ - ε| ≤ |θ| + |ε| := abs_sub θ ε
          linarith
      rw [show u = -(Real.log 5 * (θ - ε)) / (1 + ε) by simp only [u]; ring,
        abs_div, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < Real.log 5), abs_of_pos h1ε_pos,
        div_le_iff₀ h1ε_pos]
      calc Real.log 5 * |θ - ε| ≤ (5 / 3 : ℝ) * ((5 / 4 : ℝ) * ρ) :=
            mul_le_mul (by linarith) hθ_plus_ε (abs_nonneg _) (by norm_num)
        _ ≤ (22 / 10 : ℝ) * ρ * (19 / 20 : ℝ) := by linarith
        _ ≤ (22 / 10 : ℝ) * ρ * (1 + ε) := mul_le_mul_of_nonneg_left h1ε_ge (by positivity)
    have hu1 : |u| ≤ 1 := hu_abs.trans (by linarith)
    have hexp_ub : Real.exp u ≤ 1 + (22 / 10 : ℝ) * ρ + ((22 / 10 : ℝ) * ρ) ^ 2 := by
      have h1 := exp_le_one_add_add_sq hu1
      have hu_le : u ≤ (22 / 10 : ℝ) * ρ := (abs_le.mp hu_abs).2
      have hu_sq : u ^ 2 ≤ ((22 / 10 : ℝ) * ρ) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg u) hu_abs 2; rwa [sq_abs] at this
      linarith
    have hexp_lb : 1 - (22 / 10 : ℝ) * ρ ≤ Real.exp u := by
      have h1 := Real.add_one_le_exp u
      have hu_ge : -((22 / 10 : ℝ) * ρ) ≤ u := (abs_le.mp hu_abs).1
      linarith
    have hε_b := abs_le.mp hε_abs
    have htarget : (4 : ℝ) ^ (j + 1) / U = 4 * ρ := by simp only [ρ, pow_succ]; ring
    rw [htarget, abs_le]
    constructor
    · have hmul : (1 - ρ) * (1 - (22 / 10 : ℝ) * ρ) ≤ (1 + ε) * Real.exp u :=
        mul_le_mul (by linarith) hexp_lb (by linarith) (by linarith)
      nlinarith
    · have hmul : (1 + ε) * Real.exp u ≤ (1 + ρ) * (1 + (22 / 10 : ℝ) * ρ + ((22 / 10 : ℝ) * ρ) ^ 2) :=
        mul_le_mul (by linarith) hexp_ub (Real.exp_pos u).le (by linarith)
      have hρ2 : ρ ^ 2 ≤ (1 / 20 : ℝ) * ρ := by nlinarith
      have hρ3 : ρ ^ 3 ≤ (1 / 400 : ℝ) * ρ := by nlinarith
      nlinarith

set_option maxRecDepth 8192 in
lemma ev_rpow_fifth_ge_log5 :
    ∀ᶠ x : ℕ in atTop, 800 * Real.log (x : ℝ) ^ 5 ≤ (x : ℝ) ^ ((1 : ℝ) / 5) := by
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht5 : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp htx
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 5)).bound
    (show (0 : ℝ) < 1 / 2500000 by norm_num)
  filter_upwards [ht5.eventually hlo, htx.eventually_ge_atTop 2] with x hx hx2
  have hxpos : (0 : ℝ) < x := by linarith
  have htpos : 0 < (x : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hxpos _
  have ht1 : 1 ≤ (x : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogt : 0 ≤ Real.log ((x : ℝ) ^ ((1 : ℝ) / 5)) := Real.log_nonneg ht1
  simp only [id, norm_pow, Real.norm_eq_abs, abs_of_nonneg hlogt, abs_of_pos htpos] at hx
  have hlog_rel : Real.log (x : ℝ) = 5 * Real.log ((x : ℝ) ^ ((1 : ℝ) / 5)) := by
    rw [Real.log_rpow hxpos]; ring
  rw [hlog_rel, mul_pow]
  linarith

set_option maxRecDepth 8192 in
lemma ev_log_ge_log2_pow8 :
    ∀ᶠ x : ℕ in atTop,
      (400000000 : ℝ) * Real.log (Real.log (x : ℝ)) ^ 8 ≤ Real.log (x : ℝ) := by
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htl : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htx
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound
    (show (0 : ℝ) < 1 / 400000000 by norm_num)
  filter_upwards [htl.eventually hlo, htl.eventually_ge_atTop 2] with x hx hl2
  have hU0 : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
  simp only [id, norm_pow, Real.norm_eq_abs, abs_of_nonneg hU0,
    abs_of_pos (show (0 : ℝ) < Real.log (x : ℝ) by linarith)] at hx
  linarith

set_option maxRecDepth 8192 in
lemma h3_partition_union_bound {X L U : ℝ} {m : ℕ}
    (hL : L = Real.log X) (hU : U = Real.log L)
    (hx100 : 100 ≤ X) (hl100 : 100 ≤ L) (hUpos : 0 < U)
    (h5log : 800 * L ^ 5 ≤ X ^ ((1 : ℝ) / 5)) (hm_le_U : (m : ℝ) ≤ U) :
    2 * (m : ℝ) * X ^ 100 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) < 1 := by
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hUL : U ≤ L := by rw [hU]; linarith [Real.log_le_sub_one_of_pos hLpos]
  have hU4_L4 : U ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hUpos.le hUL 4
  have hexp_arg : 200 * L ≤ X ^ ((1 : ℝ) / 5) / (4 * U ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    calc 200 * L * (4 * U ^ 4) = 800 * L * U ^ 4 := by ring
      _ ≤ 800 * L * L ^ 4 := mul_le_mul_of_nonneg_left hU4_L4 (by positivity)
      _ = 800 * L ^ 5 := by ring
      _ ≤ X ^ ((1 : ℝ) / 5) := h5log
  have hexp_le : Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) ≤ (X ^ 200)⁻¹ := by
    calc Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4)))
        ≤ Real.exp (-(200 * L)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (200 * L))⁻¹ := Real.exp_neg _
      _ = (X ^ 200)⁻¹ := by
          congr 1
          rw [show (200 : ℝ) * L = ((200 : ℕ) : ℝ) * Real.log X by rw [hL]; norm_num,
            Real.exp_nat_mul, Real.exp_log hXpos]
  have hLX : L ≤ X := by rw [hL]; linarith [Real.log_le_sub_one_of_pos hXpos]
  have hmX : (m : ℝ) ≤ X := hm_le_U.trans (hUL.trans hLX)
  have h2m : 2 * (m : ℝ) * X ^ 100 < X ^ 200 := by
    have hX101 : 2 * X * X ^ 100 < X ^ 200 := by
      have h1 : 2 < X ^ 99 := by
        calc (2 : ℝ) < 100 := by norm_num
          _ ≤ X := hx100
          _ = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 2 * X ^ 101 < X ^ 99 * X ^ 101 := mul_lt_mul_of_pos_right h1 (by positivity)
      calc 2 * X * X ^ 100 = 2 * X ^ 101 := by ring
        _ < X ^ 99 * X ^ 101 := h2
        _ = X ^ 200 := by ring
    have h3 : 2 * (m : ℝ) * X ^ 100 ≤ 2 * X * X ^ 100 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmX (by norm_num)) (by positivity)
    linarith
  calc 2 * (m : ℝ) * X ^ 100 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4)))
      ≤ 2 * (m : ℝ) * X ^ 100 * (X ^ 200)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ < X ^ 200 * (X ^ 200)⁻¹ := mul_lt_mul_of_pos_right h2m (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

set_option maxRecDepth 8192 in
lemma h3_small_delta_bound {X L U : ℝ} {m r A : ℕ}
    (hL : L = Real.log X) (hXpos : 0 < X) (hl100 : 100 ≤ L) (hu514 : (5 : ℝ) ^ 14 ≤ U)
    (h8log : 400000000 * U ^ 8 ≤ L) (h5m_le_U : (5 : ℝ) ^ m ≤ U) (hm_le_U : (m : ℝ) ≤ U)
    (hr : r = ⌊√L⌋₊ + 1) (hA : A = 2 * r * m + 1) :
    X ^ (-1 / 10 : ℝ) ≤ ((1 / (2 * U)) ^ A / (1000 * Real.exp ((A : ℝ) * 2))) ^ (10 ^ (m + 2)) := by
  have hLpos : 0 < L := by linarith
  have hU100 : 100 ≤ U := by norm_num at hu514; linarith
  have hUpos : 0 < U := by linarith
  have hκ0 : (0 : ℝ) < 1 / (2 * U) := by positivity
  have hδ0 : (0 : ℝ) < X ^ (-1 / 10 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hbase_pos : 0 < (1 / (2 * U)) ^ A / (1000 * Real.exp ((A : ℝ) * 2)) := by positivity
  rw [← Real.log_le_log_iff hδ0 (pow_pos hbase_pos _), Real.log_rpow hXpos, Real.log_pow,
    Real.log_div (pow_pos hκ0 A).ne' (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hlogκ : Real.log (1 / (2 * U)) = -Real.log (2 * U) := by
    rw [one_div, Real.log_inv]
  rw [hlogκ]
  have h10m : ((10 ^ (m + 2) : ℕ) : ℝ) ≤ 100 * U ^ 2 := by
    have h1 : (10 : ℝ) ^ m ≤ U ^ 2 := by
      calc (10 : ℝ) ^ m ≤ (25 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        _ = ((5 : ℝ) ^ m) ^ 2 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        _ ≤ U ^ 2 := pow_le_pow_left₀ (by positivity) h5m_le_U 2
    push_cast
    rw [pow_add]
    norm_num
    linarith
  have hr_le : (r : ℝ) ≤ 2 * √L := by
    have hfl : (⌊√L⌋₊ : ℝ) ≤ √L := Nat.floor_le (Real.sqrt_nonneg L)
    have hsqL : (1 : ℝ) ≤ √L := by rw [Real.le_sqrt zero_le_one hLpos.le]; linarith
    rw [hr]; push_cast; linarith
  have hA_le : (A : ℝ) ≤ 5 * √L * U := by
    have h1 : (1 : ℝ) ≤ √L * U := by
      have : (1 : ℝ) ≤ √L := by rw [Real.le_sqrt zero_le_one hLpos.le]; linarith
      nlinarith
    rw [hA]; push_cast
    have h2 : 2 * (r : ℝ) * (m : ℝ) ≤ 2 * (2 * √L) * U :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hm_le_U (Nat.cast_nonneg m) (by positivity)
    linarith
  have hlog2U : Real.log (2 * U) + 2 ≤ 3 * U := by
    have : Real.log (2 * U) ≤ 2 * U - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hlog1000 : Real.log 1000 ≤ U := by
    have : Real.log 1000 ≤ 1000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at hu514; linarith
  have hU4_sqrtL : 20000 * U ^ 4 ≤ √L := by
    rw [Real.le_sqrt (by positivity) hLpos.le]
    have h1 : (20000 * U ^ 4) ^ 2 = 400000000 * U ^ 8 := by ring
    rw [h1]; exact h8log
  have hinner : (A : ℝ) * (Real.log (2 * U) + 2) + Real.log 1000 ≤ 20 * √L * U ^ 2 := by
    have h1 : (A : ℝ) * (Real.log (2 * U) + 2) ≤ (5 * √L * U) * (3 * U) :=
      mul_le_mul hA_le hlog2U (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * U by linarith)]) (by positivity)
    have h2 : U ≤ √L * U ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ √L := by rw [Real.le_sqrt zero_le_one hLpos.le]; linarith
      have hU1 : (1 : ℝ) ≤ U := by linarith
      nlinarith
    nlinarith
  have hprod_bound : ((10 ^ (m + 2) : ℕ) : ℝ) * ((A : ℝ) * (Real.log (2 * U) + 2) + Real.log 1000) ≤
      (1 / 10 : ℝ) * L := by
    have hsqL : √L * √L = L := Real.mul_self_sqrt hLpos.le
    have hinner_nn : 0 ≤ (A : ℝ) * (Real.log (2 * U) + 2) + Real.log 1000 := by
      have h1 : 0 ≤ Real.log (2 * U) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
      positivity
    calc ((10 ^ (m + 2) : ℕ) : ℝ) * ((A : ℝ) * (Real.log (2 * U) + 2) + Real.log 1000)
        ≤ (100 * U ^ 2) * (20 * √L * U ^ 2) := mul_le_mul h10m hinner hinner_nn (by positivity)
      _ = (1 / 10 : ℝ) * ((20000 * U ^ 4) * √L) := by ring
      _ ≤ (1 / 10 : ℝ) * (√L * √L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU4_sqrtL (Real.sqrt_nonneg L)) (by norm_num)
      _ = (1 / 10 : ℝ) * L := by rw [hsqL]
  have hneg_rew : ((10 ^ (m + 2) : ℕ) : ℝ) * ((A : ℝ) * -Real.log (2 * U) - (Real.log 1000 + (A : ℝ) * 2)) =
      -(((10 ^ (m + 2) : ℕ) : ℝ) * ((A : ℝ) * (Real.log (2 * U) + 2) + Real.log 1000)) := by ring
  rw [hneg_rew, ← hL]
  linarith

set_option maxRecDepth 8192 in
theorem main_H3 :
    ∀ K : ℝ, 3 ≤ K → ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      let X : ℝ := x
      let U := Real.log (Real.log X)
      ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
        P.card ≤ x → U ^ 3 < V.card → V.card ≤ x ^ 100 → 3 ≤ C → C ≤ K →
        (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card : ℝ) ≤ √(Real.log X)) →
        (∀ p ∈ P, (∑ e ∈ E p, w p e) = 1 ∧ ∀ e ∈ E p, 0 ≤ w p e) →
        (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X ^ (-3 / 5 : ℝ)) →
        (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e) - C| ≤ 1 / U ^ 2) →
        (∀ q ∈ V, ∀ r ∈ V, q < r →
          (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ X ^ (-3 / 5 : ℝ)) →
        ∃ f : ℕ → Finset ℕ, (∀ p ∈ P, f p = ∅ ∨ f p ∈ E p) ∧
          ((V \ P.biUnion f).card : ℝ) ≤ D * V.card / U := by
  intro K _
  refine ⟨11, by norm_num, ?_⟩
  have htx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htl : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htx
  have htu : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htl
  filter_upwards [htx.eventually_ge_atTop 100, htl.eventually_ge_atTop 100,
    htu.eventually_ge_atTop ((5 : ℝ) ^ 14), ev_rpow_fifth_ge_log5, ev_log_ge_log2_pow8] with
    x hx100 hl100 hu514 h5log h8log
  dsimp only
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  set U : ℝ := Real.log L
  have hlog5 := log_five_bounds
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hU100 : 100 ≤ U := by norm_num at hu514; linarith
  have hUpos : 0 < U := by linarith
  set m : ℕ := ⌊Real.log U / Real.log 5⌋₊
  have hm_ge14 : 14 ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by linarith)]
    have hlogU : 14 * Real.log 5 ≤ Real.log U := by
      have h1 := Real.log_le_log (by positivity) hu514
      rwa [Real.log_pow] at h1
    push_cast
    exact hlogU
  have h5m_le_U : (5 : ℝ) ^ m ≤ U := by
    have hfl : (m : ℝ) ≤ Real.log U / Real.log 5 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
    have hmul : (m : ℝ) * Real.log 5 ≤ Real.log U := (le_div_iff₀ (by linarith)).mp hfl
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log hUpos, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)] at hexp
    exact hexp
  have hU_lt_5m1 : U < (5 : ℝ) ^ (m + 1) := by
    have hfl : Real.log U / Real.log 5 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : Real.log U < ((m : ℝ) + 1) * Real.log 5 := (div_lt_iff₀ (by linarith)).mp hfl
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log hUpos, show ((m : ℝ) + 1) * Real.log 5 = ((m + 1 : ℕ) : ℝ) * Real.log 5 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5)] at hexp
    exact hexp
  have h4m_U : (4 : ℝ) ^ m / U ≤ 1 / 20 := by
    calc (4 : ℝ) ^ m / U ≤ (4 : ℝ) ^ m / (5 : ℝ) ^ m :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h5m_le_U
      _ = (4 / 5 : ℝ) ^ m := (div_pow 4 5 m).symm
      _ ≤ (4 / 5 : ℝ) ^ 14 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge14
      _ ≤ 1 / 20 := by norm_num
  have hm_le_U : (m : ℝ) ≤ U := by
    have h1 : (m : ℝ) ≤ (5 : ℝ) ^ m := by
      exact_mod_cast (Nat.lt_pow_self (show 1 < 5 by norm_num) (n := m)).le
    exact h1.trans h5m_le_U
  
  intro P V E w C hP hVlo hVhi hC _ hedge hprob hsparse hdeg hcodeg
  
  have hunion : 2 * (m : ℝ) * X ^ 100 * Real.exp (-(X ^ ((1 : ℝ) / 5) / (4 * U ^ 4))) < 1 :=
    h3_partition_union_bound rfl rfl hx100 hl100 hUpos h5log hm_le_U
  obtain ⟨I, hIsub, hIdisj, hIdeg⟩ := exists_good_partition
    (d := fun p q => ∑ e ∈ (E p).filter (q ∈ ·), w p e) (X := X) (U := U) (C := C) (x := x) (m := m)
    rfl hP hVhi hC (by linarith) (by linarith)
    (fun p hp q hq => ⟨Finset.sum_nonneg fun e he => (hprob p hp).2 e (Finset.mem_filter.mp he).1, hsparse p hp q hq⟩)
    hdeg hunion
  
  have hPapprox : ∀ q ∈ V, ∀ j ≤ m, |survP I E w j q / (1 / 5 : ℝ) ^ j - 1| ≤ (4 : ℝ) ^ j / U :=
    fun q hq => survP_approx hU100 h5m_le_U h4m_U (fun j hj => hIdeg j hj q hq)
  
  set r : ℕ := ⌊√L⌋₊ + 1
  set A : ℕ := 2 * r * m + 1
  set κ : ℝ := 1 / (2 * U)
  set δ : ℝ := X ^ (-1 / 10 : ℝ)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hXpos _
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := by
    simp only [κ]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hsmall : δ ≤ (κ ^ A / (1000 * Real.exp ((A : ℝ) * 2))) ^ (10 ^ (m + 2)) :=
    h3_small_delta_bound rfl hXpos hl100 hu514 h8log h5m_le_U hm_le_U rfl rfl
  have hkap_all : ∀ j ≤ m, ∀ q ∈ V, κ ≤ survP I E w j q := by
    intro j hj q hq
    have h1 := (abs_le.mp (hPapprox q hq j hj)).1
    have h4j : (4 : ℝ) ^ j / U ≤ 1 / 20 := by
      have : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
      exact (div_le_div_of_nonneg_right this hUpos.le).trans h4m_U
    have h5j_ge : 1 / U ≤ (1 / 5 : ℝ) ^ j := by
      rw [one_div, one_div, inv_pow, inv_le_inv₀ hUpos (by positivity)]
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hj).trans h5m_le_U
    have hP_ge : (19 / 20 : ℝ) * (1 / 5 : ℝ) ^ j ≤ survP I E w j q := by
      have hpos : (0 : ℝ) < (1 / 5 : ℝ) ^ j := by positivity
      have := (le_div_iff₀ hpos).mp (show 19 / 20 ≤ survP I E w j q / (1 / 5 : ℝ) ^ j by linarith)
      linarith
    have h1U : (0 : ℝ) < 1 / U := by positivity
    calc κ = (1 / 2 : ℝ) * (1 / U) := by simp only [κ]; ring
      _ ≤ (19 / 20 : ℝ) * (1 / 5 : ℝ) ^ j := by linarith
      _ ≤ survP I E w j q := hP_ge
  have hdeg_all : ∀ j < m, ∀ q ∈ V, degI (I j) E w q ≤ 2 * survP I E w j q := by
    intro j hj q hq
    have h1 := (abs_le.mp (hPapprox q hq j hj.le)).1
    have h4j : (4 : ℝ) ^ j / U ≤ 1 / 20 := by
      have : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj.le
      exact (div_le_div_of_nonneg_right this hUpos.le).trans h4m_U
    have hP_ge : (19 / 20 : ℝ) * (1 / 5 : ℝ) ^ j ≤ survP I E w j q := by
      have hpos : (0 : ℝ) < (1 / 5 : ℝ) ^ j := by positivity
      have := (le_div_iff₀ hpos).mp (show 19 / 20 ≤ survP I E w j q / (1 / 5 : ℝ) ^ j by linarith)
      linarith
    have h5j : (5 : ℝ) ^ (j + 1) ≤ U :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) hj).trans h5m_le_U
    have h2U2 : 2 / U ^ 2 ≤ (1 / 5 : ℝ) ^ j * (1 / 20 : ℝ) := by
      have h1 : 5 / U ≤ (1 / 5 : ℝ) ^ j := by
        rw [div_le_iff₀ hUpos, one_div, inv_pow]
        have hne : (5 : ℝ) ^ j ≠ 0 := by positivity
        calc (5 : ℝ) = ((5 : ℝ) ^ j)⁻¹ * (5 : ℝ) ^ (j + 1) := by rw [pow_succ]; field_simp [hne]
          _ ≤ ((5 : ℝ) ^ j)⁻¹ * U := mul_le_mul_of_nonneg_left h5j (by positivity)
      calc 2 / U ^ 2 ≤ (5 / U) * (1 / 20 : ℝ) := by
            rw [show (5 / U) * (1 / 20 : ℝ) = (U / 4) / U ^ 2 by field_simp [hUpos.ne']; ring]
            exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg U)
        _ ≤ (1 / 5 : ℝ) ^ j * (1 / 20 : ℝ) := mul_le_mul_of_nonneg_right h1 (by norm_num)
    have hd_ub : degI (I j) E w q ≤ (1 / 5 : ℝ) ^ j * Real.log 5 + 2 / U ^ 2 := by
      unfold degI
      linarith [(abs_le.mp (hIdeg j hj q hq)).2]
    have hpos : (0 : ℝ) < (1 / 5 : ℝ) ^ j := by positivity
    have hmul_log5 : (1 / 5 : ℝ) ^ j * Real.log 5 ≤ (1 / 5 : ℝ) ^ j * (5 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog5.2.le hpos.le
    linarith
  have hsparse_all : ∀ j < m, ∀ i ∈ I j, ∀ q ∈ V,
      (∑ e ∈ (E i).filter (q ∈ ·), w i e) ≤ δ / Real.sqrt (I j).card := by
    intro j hj i hi q hq
    have hsp := hsparse i (hIsub j hj hi) q hq
    have hIcard : ((I j).card : ℝ) ≤ X := by
      have : (I j).card ≤ x := (Finset.card_le_card (hIsub j hj)).trans hP
      simp only [X]
      exact_mod_cast this
    have hsqrt_le : Real.sqrt (I j).card ≤ X ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hIcard
    have hIpos : 0 < Real.sqrt (I j).card :=
      Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩)
    calc ∑ e ∈ (E i).filter (q ∈ ·), w i e ≤ X ^ (-3 / 5 : ℝ) := hsp
      _ = δ / X ^ ((1 : ℝ) / 2) := by
          simp only [δ]; rw [← Real.rpow_sub hXpos]; congr 1; norm_num
      _ ≤ δ / Real.sqrt (I j).card := div_le_div_of_nonneg_left hδ0.le hIpos hsqrt_le
  have hcodeg_all : ∀ j < m, ∀ v ∈ V, ∀ u ∈ V, v ≠ u →
      (∑ i ∈ I j, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤ δ := by
    intro j hj v hv u hu hne
    have hsub_sum : (∑ i ∈ I j, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤
        ∑ i ∈ P, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e :=
      Finset.sum_le_sum_of_subset_of_nonneg (hIsub j hj) fun i hi _ =>
        Finset.sum_nonneg fun e he => (hprob i hi).2 e (Finset.mem_filter.mp he).1
    have hPcodeg : (∑ i ∈ P, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤ X ^ (-3 / 5 : ℝ) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcodeg v hv u hu hlt
      · have heq : ∀ i, (E i).filter (fun e => v ∈ e ∧ u ∈ e) = (E i).filter (fun e => u ∈ e ∧ v ∈ e) := by
          intro i; ext e; simp only [Finset.mem_filter]; tauto
        simp_rw [heq]; exact hcodeg u hu v hv hgt
    have hpow_le : X ^ (-3 / 5 : ℝ) ≤ δ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact (hsub_sum.trans hPcodeg).trans hpow_le
  have hedge_all : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r := by
    intro j hj i hi e he
    obtain ⟨heV, hecard⟩ := hedge i (hIsub j hj hi) e he
    refine ⟨heV, ?_⟩
    have : e.card ≤ ⌊√L⌋₊ := Nat.le_floor hecard
    omega
  
  obtain ⟨Ω, hFin, μ, pick, hμ0, hμ1, hpin, hpout, hsurv⟩ :=
    packing_quant (V := V) (I := I) (E := E) (w := w) (D := 2) (κ := κ) (δ := δ)
      (r := r) (A := A) (m := m) (by norm_num) (by omega) (by omega) hκ0 hκ1 hδ0 hIdisj hsmall
      hedge_all (fun j hj i hi => hprob i (hIsub j hj hi)) hsparse_all hcodeg_all hdeg_all hkap_all m le_rfl
  
  have hδ_le1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hδpow_le1 : δ ^ ((1 : ℝ) / (10 ^ (m + 1) : ℕ)) ≤ 1 :=
    Real.rpow_le_one hδ0.le hδ_le1 (by positivity)
  have hE_uncov : fexp μ (fun ω => ((V \ ((Finset.range m).biUnion I).biUnion (pick ω)).card : ℝ)) ≤
      11 * (V.card : ℝ) / U := by
    have hlin : fexp μ (fun ω => ((V \ ((Finset.range m).biUnion I).biUnion (pick ω)).card : ℝ)) =
        ∑ q ∈ V, fprob μ (fun ω => ({q} : Finset ℕ) ⊆ V \ ((Finset.range m).biUnion I).biUnion (pick ω)) := by
      have hcard_eq : ∀ ω : Ω, ((V \ ((Finset.range m).biUnion I).biUnion (pick ω)).card : ℝ) =
          ∑ q ∈ V, if ({q} : Finset ℕ) ⊆ V \ ((Finset.range m).biUnion I).biUnion (pick ω) then (1 : ℝ) else 0 := by
        intro ω
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext q; simp [Finset.singleton_subset_iff]
      simp only [fexp, hcard_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [fprob]; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    rw [hlin]
    have hq_le : ∀ q ∈ V,
        fprob μ (fun ω => ({q} : Finset ℕ) ⊆ V \ ((Finset.range m).biUnion I).biUnion (pick ω)) ≤
          11 / U := by
      intro q hq
      have hih := (abs_le.mp (hsurv {q} (Finset.singleton_subset_iff.mpr hq) (by simp [A]; omega))).2
      have hPq_eq : survPE I E w m {q} = survP I E w m q := by simp [survPE]
      rw [hPq_eq] at hih
      have hP_ub : survP I E w m q ≤ (21 / 20 : ℝ) * (1 / 5 : ℝ) ^ m := by
        have h1 := (abs_le.mp (hPapprox q hq m le_rfl)).2
        have hpos : (0 : ℝ) < (1 / 5 : ℝ) ^ m := by positivity
        have := (div_le_iff₀ hpos).mp (show survP I E w m q / (1 / 5 : ℝ) ^ m ≤ 21 / 20 by linarith)
        linarith
      have h5m_ub : (1 / 5 : ℝ) ^ m ≤ 5 / U := by
        rw [one_div, inv_pow, le_div_iff₀ hUpos]
        have hne : (5 : ℝ) ^ m ≠ 0 := by positivity
        calc ((5 : ℝ) ^ m)⁻¹ * U ≤ ((5 : ℝ) ^ m)⁻¹ * (5 : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left hU_lt_5m1.le (by positivity)
          _ = 5 := by rw [pow_succ]; field_simp [hne]
      have hP_pos : 0 ≤ survP I E w m q := (survP_pos_and_le_one
        (fun j hj i hi => (hprob i (hIsub j hj hi)).2) m le_rfl q).1.le
      calc fprob μ (fun ω => ({q} : Finset ℕ) ⊆ V \ ((Finset.range m).biUnion I).biUnion (pick ω))
          ≤ (1 + δ ^ ((1 : ℝ) / (10 ^ (m + 1) : ℕ))) * survP I E w m q := by linarith
        _ ≤ 2 * survP I E w m q := by nlinarith
        _ ≤ 2 * ((21 / 20 : ℝ) * (5 / U)) := by
            have : survP I E w m q ≤ (21 / 20 : ℝ) * (5 / U) :=
              hP_ub.trans (mul_le_mul_of_nonneg_left h5m_ub (by norm_num))
            linarith
        _ = (21 / 2 : ℝ) / U := by ring
        _ ≤ 11 / U := div_le_div_of_nonneg_right (by norm_num) hUpos.le
    calc _ ≤ ∑ _q ∈ V, (11 / U) := Finset.sum_le_sum hq_le
      _ = (V.card : ℝ) * (11 / U) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 11 * (V.card : ℝ) / U := by ring
  obtain ⟨ω, hω⟩ := exists_le_fexp hμ0 hμ1
    (fun ω => ((V \ ((Finset.range m).biUnion I).biUnion (pick ω)).card : ℝ))
  refine ⟨pick ω, ?_, ?_⟩
  · intro p hp
    by_cases hmem : p ∈ (Finset.range m).biUnion I
    · exact hpin ω p hmem
    · exact Or.inl (hpout ω p hmem)
  · have hbi_eq : P.biUnion (pick ω) = ((Finset.range m).biUnion I).biUnion (pick ω) := by
      ext q
      constructor
      · intro hq
        obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
        by_cases hmem : p ∈ (Finset.range m).biUnion I
        · exact Finset.mem_biUnion.mpr ⟨p, hmem, hqp⟩
        · rw [hpout ω p hmem] at hqp; simp at hqp
      · intro hq
        obtain ⟨p, hmem, hqp⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.mem_biUnion.mpr ⟨p, hIsub j (Finset.mem_range.mp hj) hpj, hqp⟩
    rw [hbi_eq]
    exact hω.trans hE_uncov

end Erdos687FgkmtH3

end FgkmtInput13
