import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogPrimeBulk
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternLogIntegrand
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkWeightedErrorRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPrimeHaarError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBadEventRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotRatioPair
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TotientSqrtBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternGiantSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedPageDeletion

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternGiantVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem movingFourierVariationBudget_mono_frequency (ψ : 𝓢(ℝ, ℂ))
    (V W lo hi : ℝ) (n : ℕ) (hV : 0 ≤ V) (hVW : V ≤ W) (hhi : lo ≤ hi) :
    movingFourierVariationBudget ψ V lo hi n ≤ movingFourierVariationBudget ψ W lo hi n := by
  have hB := (norm_nonneg (ψ 0)).trans (ψ.norm_le_seminorm ℝ 0)
  have hD := schwartz_profile_lip_nonneg ψ
  have hwidth := sub_nonneg.mpr hhi
  unfold movingFourierVariationBudget
  gcongr

theorem movingWindow_width_le_exp (Δ C A m hi : ℝ) (hm : 1 ≤ m)
    (hΔ : Δ ≤ A * m) (hhi : hi ≤ Real.exp (Δ + C)) :
    hi - Real.exp Δ ≤ Real.exp ((A + |C|) * m) := by
  have hCm : C ≤ |C| * m := (le_abs_self C).trans
    (le_mul_of_one_le_right (abs_nonneg C) hm)
  apply (show hi - Real.exp Δ ≤ hi by linarith [Real.exp_pos Δ]).trans
  apply hhi.trans
  exact Real.exp_le_exp.mpr (by nlinarith)


theorem movingPattern_pointwise_cost_budget (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin B D : ℝ) (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let m := spectatorBulkCount k L
      ∀ (p : Fin m → ℕ) (V lo hi : ℝ), 0 ≤ V → V ≤ Real.exp (A * m) →
      lo ≤ hi → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      4 * (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 *
          (movingFourierVariationBudget ψ V lo hi n *
            (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 ≤
        Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
  obtain ⟨Cw, hCw, hkernel⟩ := movingPatternKernelBudget_spectatorScale_window
    ψ n r₀ k A Wwin B D hA hWwin
  let K := (k : ℝ) ^ 4 + 4
  let Cs := (((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K
  let C := max Cw Cs
  have hK : 4 ≤ K := by
    dsimp only [K]
    linarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4]
  have hCwC : Cw ≤ C := le_max_left _ _
  have hCsC : Cs ≤ C := le_max_right _ _
  refine ⟨C, hCw.trans hCwC, ?_⟩
  intro L hL
  dsimp only
  intro p V lo hi hV hVA hhi hwidth hp
  let m := spectatorBulkCount k L
  have hL0 : 0 ≤ L := by linarith
  have hm : (m : ℝ) ≤ K * L := (spectatorBulkCount_upper k L hL0).trans
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hL0)
  have hKL : 4 ≤ K * L := by nlinarith
  have hamp : (4 : ℝ) ≤ Real.exp (K * L) := by
    linarith [Real.add_one_le_exp (K * L)]
  have hspec := moving_spectator_linear_cost n m p K L 4 (by linarith) hL0 (by norm_num) hm hamp hp
  have hprod : (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 = ∏ i, (p i : ℝ) ^ (2 ^ (n + 1)) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, pow_succ]
  have hspec' : 4 * (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 ≤
      Real.exp (C * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    rw [hprod]
    apply hspec.trans
    apply Real.exp_le_exp.mpr
    change Cs * L * Real.exp ((1 / 1000 : ℝ) * L) ≤ _
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hCsC hL0
    · exact Real.exp_le_exp.mpr (by nlinarith)
    · exact Real.exp_nonneg _
    · exact mul_nonneg (by linarith [hCw.trans hCwC]) hL0
  have hvar := movingFourierVariationBudget_mono_frequency ψ V (Real.exp (A * m)) lo hi n hV hVA hhi
  have hsmooth :
      (movingFourierVariationBudget ψ V lo hi n *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 ≤
      Real.exp (C * L ^ 2) := by
    have hpow :
        (movingFourierVariationBudget ψ V lo hi n *
          (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 ≤
        (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
          (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (movingFourierVariationBudget_nonneg ψ V lo hi n hV hhi) hvar 2)
        (sq_nonneg _)
    exact hpow.trans ((bulkKernelPair_smooth_le_budget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 B D).trans
      ((hkernel L hL lo hi hhi hwidth).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCwC (sq_nonneg L)))))
  calc
    _ ≤ Real.exp (C * L * Real.exp ((1 / 1000 : ℝ) * L)) * Real.exp (C * L ^ 2) :=
      mul_le_mul hspec' hsmooth (sq_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem movingPattern_giant_variation_budget (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin B D : ℝ) (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let m := spectatorBulkCount k L
      ∀ (p : Fin m → ℕ) (V lo hi : ℝ), 0 ≤ V → V ≤ Real.exp (A * m) →
      lo ≤ hi → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      2 * (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 *
          (movingFourierVariationBudget ψ V lo hi n *
            (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 ≤
        Real.exp (C * L ^ 2 + C * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
  obtain ⟨C, hC, hb⟩ := movingPattern_pointwise_cost_budget ψ n r₀ k A Wwin B D hA hWwin
  refine ⟨C, hC, ?_⟩
  intro L hL
  dsimp only
  intro p V lo hi hV hVA hhi hwidth hp
  apply le_trans _ (le_trans (hb L hL p V lo hi hV hVA hhi hwidth hp) ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (sq_nonneg _))
      (sq_nonneg _)
  · apply Real.exp_le_exp.mpr
    apply add_le_add (le_refl _)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (mul_nonneg (by linarith) (by linarith))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOuterVariationScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem movingOuterVariationBudget_bound (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ)
    (n : ℕ) (B D : ℝ) (diagonal : Bool) :
    2 * giantOuterScalar diagonal * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
      (2 * Real.exp 1 * (2 * B + D * (Real.exp 2 - 1)) ^ 2 * (3 + Real.exp 2)) *
        (movingFourierVariationBudget ψ V lo hi n *
          (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2 := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hcoef : 2 * giantOuterScalar diagonal * (if diagonal then 1 + Real.exp 2 else 2) ≤
      2 * Real.exp 1 * (3 + Real.exp 2) := by
    have hp := mul_nonneg (Real.exp_nonneg (1 : ℝ)) (Real.exp_nonneg (2 : ℝ))
    cases diagonal <;> simp only [giantOuterScalar, Bool.false_eq_true, ite_false, ite_true] <;>
      nlinarith only [he, hp, Real.exp_pos (1 : ℝ)]
  have hh := mul_le_mul_of_nonneg_right hcoef
    (mul_nonneg (sq_nonneg (2 * B + D * (Real.exp 2 - 1)))
      (sq_nonneg (movingFourierVariationBudget ψ V lo hi n *
        (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1))))
  convert hh using 1 <;> (try unfold movingOuterVariationBudget) <;> ring


theorem moving_outer_variation_scale (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin B D H : ℝ) (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hH : 0 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let m := spectatorBulkCount k L
      ∀ (p : Fin m → ℕ) (V lo hi amp : ℝ) (diagonal : Bool),
      0 ≤ V → V ≤ Real.exp (A * m) → lo ≤ hi → hi - lo ≤ Real.exp (Wwin * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      0 ≤ amp → amp ≤ 4 * (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 * Real.exp (H * L + H * L * Real.exp ((12 / 1000 : ℝ) * L)) →
      2 * (amp * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C * L ^ 2 + C * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
  obtain ⟨C₀, hC₀, hbase⟩ := movingPattern_pointwise_cost_budget ψ n r₀ k A Wwin B D hA hWwin
  let F := 2 * Real.exp 1 * (2 * B + D * (Real.exp 2 - 1)) ^ 2 * (3 + Real.exp 2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  let C := C₀ + H + F
  have hC : C₀ ≤ C := by dsimp only [C]; linarith only [hH, hF]
  refine ⟨C, hC₀.trans hC, ?_⟩
  intro L hL
  dsimp only
  intro p V lo hi amp diagonal hV hVA hhi hwidth hp hamp hampup
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have houter := movingOuterVariationBudget_bound ψ V lo hi n B D diagonal
  have hbase' := hbase L hL p V lo hi hV hVA hhi hwidth hp
  let W := (movingFourierVariationBudget ψ V lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  have hFE : F ≤ Real.exp (F * L) := by
    have hh := mul_le_mul_of_nonneg_left hL hF
    linarith only [hh, Real.add_one_le_exp (F * L)]
  have hbound :
      2 * (amp * giantOuterScalar diagonal) * movingOuterVariationBudget ψ V lo hi n B D diagonal ≤
        Real.exp (C₀ * L ^ 2 + C₀ * L * Real.exp ((1 / 1000 : ℝ) * L)) *
          Real.exp ((H + F) * L + H * L * Real.exp ((12 / 1000 : ℝ) * L)) := by
    calc
      _ = amp * (2 * giantOuterScalar diagonal * movingOuterVariationBudget ψ V lo hi n B D diagonal) := by ring
      _ ≤ amp * (F * W) := mul_le_mul_of_nonneg_left houter hamp
      _ ≤ (4 * (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 * Real.exp (H * L + H * L * Real.exp ((12 / 1000 : ℝ) * L))) * (F * W) :=
        mul_le_mul_of_nonneg_right hampup (mul_nonneg hF (sq_nonneg _))
      _ = (4 * (∏ i, (p i : ℝ) ^ (2 ^ n)) ^ 2 * W) * (F * Real.exp (H * L + H * L * Real.exp ((12 / 1000 : ℝ) * L))) := by ring
      _ ≤ Real.exp (C₀ * L ^ 2 + C₀ * L * Real.exp ((1 / 1000 : ℝ) * L)) *
          (Real.exp (F * L) * Real.exp (H * L + H * L * Real.exp ((12 / 1000 : ℝ) * L))) :=
        mul_le_mul hbase' (mul_le_mul_of_nonneg_right hFE (Real.exp_nonneg _))
          (mul_nonneg hF (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  apply hbound.trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL]
  have hpoly := mul_le_mul_of_nonneg_left hLsq (add_nonneg hH hF)
  have hscale : Real.exp ((1 / 1000 : ℝ) * L) ≤ Real.exp ((12 / 1000 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith only [hL0])
  have hterm := mul_le_mul_of_nonneg_left hscale
    (mul_nonneg (le_trans (by norm_num) hC₀) hL0)
  have hextra := mul_nonneg (mul_nonneg hF hL0)
    (Real.exp_nonneg ((12 / 1000 : ℝ) * L))
  dsimp only [C] at ⊢
  nlinarith only [hpoly, hterm, hextra]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogCellError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.movingPattern_half_log_cell_error_rate_window
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A H B D F Cnorm Dlog : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hDlog : 0 ≤ Dlog) (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ n) :
    ∃ C : ℝ, 1 ≤ C ∧ Cnorm ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      let m := spectatorBulkCount k L
      ∀ lo hi : ℝ, lo ≤ hi → hi - lo ≤ Real.exp (H * m) →
      ∀ (Cell : Type) [Fintype Cell] (M Q : ℕ) [NeZero M], 2 ≤ Q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp ((12 / 10000 : ℝ) * L) →
      ∀ (p : Fin m → ℕ) (Z : (TreeLeafIndex n × Fin m) → ℝ)
        (a : ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) → ℂ) (amp T : ℝ) (rlog : ℕ),
      rlog ≤ 2 ^ n * (r₀ + m + 4 * n) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∀ j, 0 ≤ Z j) → (∀ j, Z j ≤ Real.exp (C * L)) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) →
      0 ≤ amp → amp ≤ Real.exp (F * m) →
      (∀ z, ‖a z‖ ≤ amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))) →
      Real.exp ((39 / 10000 : ℝ) * L) ≤ T →
      ∀ u : (TreeLeafIndex n × Fin m) → Cell → ℝ, (∀ j c, T ≤ u j c) →
      (∏ j, Z j) * ∑ c : (TreeLeafIndex n × Fin m) → Cell,
        ∑ z : (TreeLeafIndex n × Fin m) → (ZMod M)ˣ, ‖a z‖ *
          (2 ^ Fintype.card (TreeLeafIndex n × Fin m) * ∑ j,
            bulkLogWeightedKernelPairBudget ψ (Real.exp (A * m)) lo hi n
              (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 tlog rlog B D Dlog *
              bulkPrimeErrorFactor P Q (u j (c j))) ≤
        Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := movingPatternHalfLogKernelBudget_spectatorScale_window ψ n r₀ k A H B D Dlog hA hH hDlog
  let K := (F + 1) * ((k : ℝ) ^ 4 + 1)
  let C := max C₀ ((((2 ^ (n + 1) : ℕ) : ℝ) + 1) * K)

  let C' := max (max C (((2 ^ n : ℕ) : ℝ) * (k : ℝ) ^ 4)) Cnorm
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC₀C : C₀ ≤ C' := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC' : 1 ≤ C' := hC₀.trans hC₀C
  refine ⟨C', hC', le_max_right _ _, ?_⟩
  filter_upwards [P.bulk_weighted_error_rate C' hC', eventually_ge_atTop (1 : ℝ)] with L hrate hL
  dsimp only
  intro lo hi hhi hwidth Cell _ M Q _ hQ hQlog p Z a amp T rlog hrlog hp hZ0 hZ hcell hunit hamp0 hamp ha hT u hu
  let m := spectatorBulkCount k L
  have hL0 : 0 ≤ L := by linarith
  have hm := spectatorBulkCount_upper k L hL0
  have hFK : F * (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4]
  have hKk : (k : ℝ) ^ 4 ≤ K := by
    dsimp only [K]
    nlinarith [mul_nonneg hF (pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) 4)]
  have hmK : (m : ℝ) ≤ K * L := hm.trans (mul_le_mul_of_nonneg_right hKk hL0)
  have hampK : amp ≤ Real.exp (K * L) := hamp.trans (Real.exp_le_exp.mpr (by
    exact (mul_le_mul_of_nonneg_left hm hF).trans (by nlinarith [mul_le_mul_of_nonneg_right hFK hL0])))
  let bound := amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1))
  have hbound0 : 0 ≤ bound := mul_nonneg hamp0 (Finset.prod_nonneg fun i _ => by positivity)
  have hbound : bound ≤ Real.exp (C' * L * Real.exp ((1 / 1000 : ℝ) * L)) := by
    apply (moving_spectator_linear_cost n m p K L amp hK hL0 hamp0 hmK hampK hp).trans
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hL0
    exact (le_max_right C₀ _).trans ((le_max_left C _).trans (le_max_left _ _))
  have hdim : (Fintype.card (TreeLeafIndex n × Fin m) : ℝ) ≤ C' * L := by
    simp only [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ (2 ^ n : ℕ) * ((k : ℝ) ^ 4 * L) :=
        mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ C' * L := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hL0
  have hbudget := hkernel L hL lo hi hhi hwidth tlog rlog htlog hrlog
  have hbudget' : bulkLogWeightedKernelPairBudget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 tlog rlog B D Dlog ≤
      Real.exp (C' * L ^ 2) :=
    hbudget.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg L)))
  have hb := @hrate (TreeLeafIndex n × Fin m) Cell inferInstance inferInstance M Q
    inferInstance hQ hQlog Z a bound
    (bulkLogWeightedKernelPairBudget ψ (Real.exp (A * m)) lo hi n
      (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 tlog rlog B D Dlog)
    T hZ0 hbound0 (by
      have he : 0 ≤ Real.exp 2 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
      unfold bulkLogWeightedKernelPairBudget
      positivity)
    hdim hZ hcell hunit hbound hbudget' ha hT u hu
  simpa only [finite_univ_canonical] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternHalfLogWindowPrimeRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_half_log_original_prime_rate_window
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A H Bφ Dφ F Cmass gain : ℝ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (Dlog : ℝ) (hDlog : 0 ≤ Dlog)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dlog * |x - y|)
    (tlog : ℕ) (htlog : tlog ≤ 4 * 2 ^ (n + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ cutoff : ℕ, 3 ≤ cutoff ∧
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi), hi - lo ≤ Real.exp (H * m) →
      ∀ (Bidx Cidx Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ (n + 2))
        (small : Bool → TreeLeafTuple (List Bidx) (n + 2))
        (slot : (TreeLeafIndex (n + 2) × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
        (pattern : Bool × MovingSampleIndex (n + 2) → Cidx)
        (base : Fin (N + 1) → ℕ) (primes : Finset ℕ)
        (hprimes : ∀ p ∈ primes, p.Prime)
        (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
        (childBound pivotBound : ℕ → ℕ)
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), s ≠ 0)
        (Fw : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ)
        (Ew : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℤ → ℤ → ℝ)
        (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
        [NeZero (∏ i, bulkResidueModuli r p i)]
        (twist : ∀ i, Bool → (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (β : Fin m → ℝ) (Qfreq : ℕ) (y X : ℝ) (_j₀ : TreeLeafIndex (n + 2) × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (XL U : ℝ)
        (u v : (TreeLeafIndex (n + 2) × Fin m) → Cell → ℝ)
        (deleted : (TreeLeafIndex (n + 2) × Fin m) → Finset ℕ)
        (logSlots : Fin tlog → List (Fin (N + 1))) (cb : ℝ),
      let data := movingPatternFinBulkData e (n + 2) m t small slot perm pattern
      let M := ∏ i, bulkResidueModuli r p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
        ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
      (∀ j, (logSlots j).length ≤ 2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) →
      1 ≤ m →
      (∀ b, ∀ i ∈ flattenMovingSlots (n + 2) (small b), i ∉ Set.range slot) →
      (∀ i, n + 2 ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b, MovingLeafLengthLE (n + 2) (small b) r₀) →
      (∀ b, (data b).frequencyProduct ∣ R) → R ^ (n + 2 + 1) ∣ (r : ℤ) →
      (∀ b, ∀ s ∈ allFrequencyList (n + 2) (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, cutoff ≤ p i) →
      (∀ i b, ∀ s ∈ allFrequencyList (n + 2) (t b), s.natAbs < p i) →
      (∀ i b, ∀ j ∈ flattenMovingSlots (n + 2) (small b),
        (base (e.symm (.inl j)) : ZMod (p i)) ≠ 0) →
      (∀ i c, (base (e.symm (.inr c)) : ZMod (p i)) ≠ 0) →
      4 * Fintype.card (arrangementGraph m perm).ConnectedComponent ≤
        3 * Fintype.card (TreeLeafIndex (n + 2)) →
      (∀ i, (1 / 3 : ℝ) ≤ residueDensity (sets i)) →
      (∀ i, residueDensity (sets i) ≤ 2 / 3) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      (∀ i, 2 * β i ≤ ε) →
      (∀ i (χ : MulChar (ZMod (p i)) ℂ), χ ≠ 1 → ∀ a : ZMod (p i),
        ‖((sets i).card : ℂ)⁻¹ * ∑ x ∈ sets i, χ⁻¹ (-a - x)‖ ≤ β i) →
      amp ≤ Real.exp (F * m) → 0 ≤ y →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      pageAtModulus M (selectedPageZero P (bulkProgressionCutoff L)) =
        pageAtModulus r (selectedPageZero P (bulkProgressionCutoff L)) →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j) →
      (∀ q ∈ outside, q.Prime) → (∀ j q, q ∈ outside → q ∈ deleted j) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      ‖∑ x : (TreeLeafIndex (n + 2) × Fin m) → primes,
        ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
          movingPatternLogPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
            childBound pivotBound hfreq Fw Ew outside R r p
            (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
            y ψ X lo hi hlo hhi φ G XL U logSlots cb x‖ ≤
        Real.exp (-gain * m) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  obtain ⟨ε, δ, hε, hε1, hδ, cutoff, hcutoff, hgain⟩ :=
    exists_movingPatternPrimeGain_window ψ n r₀ A H Bφ Dφ F gain hA hH
  obtain ⟨Cerr, hCerr, hCnorm, hcellRate⟩ :=
    P.movingPattern_half_log_cell_error_rate_window ψ (n + 2) r₀ k A H Bφ Dφ F (Cmass + 1) Dlog hA hH hF hDlog tlog htlog
  obtain ⟨Tcell, _, hcellTwo⟩ := P.short_prime_cell_mass_two
  have hlarge : ∀ᶠ L : ℝ in atTop, Tcell ≤ Real.exp ((39 / 10000 : ℝ) * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))).eventually
      (eventually_ge_atTop Tcell)
  refine ⟨ε, hε, hε1, cutoff, hcutoff, ?_⟩
  filter_upwards [hcellRate, movingPattern_bad_event_rate_window ψ (n + 2) r₀ k
    A H Bφ Dφ F (Cmass + 1) hA hH hF,
    P.original_harmonic_box_rate Cmass hCmass, hlarge, eventually_ge_atTop (2000 : ℝ)]
    with L herror hbad hnormal hlarge hL
  dsimp only
  intro lo hi hlo hhi hwidth Bidx Cidx Cell _ N e tierB tierC t small slot perm pattern base primes hprimes hbase
    childBound pivotBound hfreq Fw Ew outside R r _ p _ hc _ twist sets β Qfreq y X j₀ φ G XL U u v deleted logSlots cb
    hslots hm hsmall hB htier hsmallLen hR hr hV hp hfreqp hsmallp hsamplesp hgood
    hdlo hdhi hsets hsetsp hβ hbias hamp hy hpupper hMQ hpage hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout c₀
  let m := spectatorBulkCount k L
  let data := movingPatternFinBulkData e (n + 2) m t small slot perm pattern
  let M := ∏ i, bulkResidueModuli r p i
  let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
    (fun c => u j c.1) (fun c => v j c.1)
  let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
    ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
  let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi (n + 2) *
    (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ (n + 2) - 1)) ^ 2
  let freq := frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
    Fw Ew data childBound R r P Qfreq y
  let spec := fun i => frozenBulkSpectatorHaar base (n + 2) m t
    (fun b => movingPatternFiniteSmall e (n + 2) (small b))
    (movingPatternFiniteSamples e (n + 2) pattern) (twist i) perm
    (normalizedResidueTransform (sets i))
  let a := fun z => freq (bulkResidueEquiv r p hc z).1 *
    ∏ i, spec i ((bulkResidueEquiv r p hc z).2 i)
  have hamp0 : 0 ≤ amp := by dsimp only [amp]; positivity
  have hg := hgain m hm lo hi hhi hwidth Bidx Cidx N e base t small pattern p hp
    (fun i b s hs => ⟨hfreq b s hs, hfreqp i b s hs⟩) hsmallp hsamplesp
    twist perm hgood sets hdlo hdhi hsets hsetsp β hβ hbias amp hamp0 hamp
  have hQ := bulkProgressionCutoff_bounds L hL
  have hnorm (j) : 0 < (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹) ∧
      Z j ≤ Real.exp ((Cmass + 1) * L) ∧
      Z j * (∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹) ≤ 2 := by
    have heq := unitPrimeCellSupport_eq M (u j) (v j) (hMcell j)
    have hh := hnormal Cell (bulkProgressionCutoff L) hQ.1 hQ.2 hcard
      (u j) (v j) (deleted j) (hu j) (hulow j) (huv j) (hshort j) (hsep j) (hdel j)
    simpa only [← heq, S, Z] using hh (by simpa only [← heq, S] using hmass j)
  have hlow (j) (q : ℕ) (hq : q ∈ S j) :
      Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ) := by
    obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, _, hql, _⟩ := mem_primeLogCellSet_iff.mp hqc
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hqp.pos)).mp ((hulow j c.1).trans hql.le)
  have hZ0 (j) : 0 ≤ Z j := inv_nonneg.mpr (hnorm j).1.le
  have hZ (j) : Z j ≤ Real.exp (Cerr * L) := (hnorm j).2.1.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCnorm (by linarith)))
  have hunit : (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) :=
    bulkResidueModulus_unit_card hMQ (Nat.floor_le (Real.exp_nonneg _))
  have ha (z) : ‖a z‖ ≤ amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 2 + 1)) := by
    exact moving_frozen_residue_coefficient_norm base (movingPatternBulkEmbedding e slot) outside
      Fw Ew (n + 2) m data childBound R r P Qfreq y hy p sets hsets hsetsp
      t _ _ twist perm (bulkResidueEquiv r p hc z).1 (bulkResidueEquiv r p hc z).2
  have he := herror lo hi hhi hwidth Cell M (bulkProgressionCutoff L) hQ.1 hQ.2 p Z a amp
    (Real.exp ((39 / 10000 : ℝ) * L)) (2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) le_rfl hpupper hZ0 hZ hcard hunit hamp0 hamp ha le_rfl u hulow
  have hbd := hbad lo hi hhi hwidth p S deleted Z amp ((Cmass + 1) * L)
    (Real.exp ((39 / 10000 : ℝ) * L)) hpupper hZ0 (fun j => (hnorm j).2.1)
    (fun j => (hdel j).trans (Real.exp_le_exp.mpr (by nlinarith))) le_rfl hamp0 hamp le_rfl hlow
  have hb := P.movingPattern_log_mixed_prime_signed_bound e tierB tierC t small slot perm pattern
    hsmall hB htier base primes hprimes hbase childBound pivotBound hfreq Fw Ew outside R r
    hR hr p hc (fun i => normalizedResidueTransform (sets i))
    (fun i => normalizedResidueTransform_zero (sets i)) twist (bulkProgressionCutoff L) Qfreq y
    j₀ ψ X lo hi (Real.exp (A * m)) hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout XL U logSlots cb Dlog hDlog hloglip
    (2 ^ (n + 2) * (r₀ + m + 4 * (n + 2))) hslots r₀ hsmallLen hy hQ.1 hMQ hpage u v hu huv hshort
    (fun j c z => hcellTwo M z.val.val (u j c) (v j c) (hlarge.trans (hulow j c)) (hshort j c))
    c₀ hS (fun j => unitPrimeCells_separated M (u j) (v j) (hsep j)) deleted
    (fun j => (hnorm j).1.ne') hdelbase hout hdelout (fun i => (p i : ℝ))
    (fun i => Nat.cast_nonneg _) (fun i z => normalizedResidueTransform_norm_le_prime (sets i) (hsets i) (hsetsp i) z)
    δ hδ.le ((Cmass + 1) * L) (Real.exp ((39 / 10000 : ℝ) * L))
    hg.1 (fun j => (hnorm j).2.2) (fun j => (hnorm j).2.1)
    (fun j q hq => hlow j q (Finset.mem_sdiff.mp hq).1)
  dsimp only at hb
  calc
    _ ≤ _ := hb
    _ ≤ Real.exp (-gain * m) + Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
        Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
      have hh := add_le_add (add_le_add hg.2 he) hbd
      simpa only [add_assoc, W, amp, Z, a, spec, freq, data, M, S] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternMixedPrimeNormRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_original_mixed_prime_norm_rate
    (P : PublishedProgressionInput) (ψ : 𝓢(ℝ, ℂ)) (n r₀ k : ℕ)
    (A Wwin Bφ Dφ F Cmass : ℝ)
    (hA : 0 ≤ A) (hWwin : 0 ≤ Wwin) (hF : 0 ≤ F) (hCmass : 1 ≤ Cmass)
    (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi),
      hi - lo ≤ Real.exp (Wwin * m) →
      ∀ (Bidx Cidx Cell : Type) [Fintype Cell] (N : ℕ)
        (e : Fin (N + 1) ≃ Bidx ⊕ Cidx) (tierB : Bidx → ℕ) (tierC : Cidx → ℕ)
        (t : Bool → FrequencyTree ℤ n)
        (small : Bool → TreeLeafTuple (List Bidx) n)
        (slot : (TreeLeafIndex n × Fin m) ↪ Bidx)
        (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
        (pattern : Bool × MovingSampleIndex n → Cidx)
        (base : Fin (N + 1) → ℕ) (primes : Finset ℕ)
        (hprimes : ∀ p ∈ primes, p.Prime)
        (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
        (childBound pivotBound : ℕ → ℕ)
        (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
        (Fw : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℂ)
        (Ew : Bool → {d : ℕ} → MovingSlotData (Fin (N + 1)) d → ℤ → ℤ → ℤ → ℝ)
        (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
        (p : Fin m → ℕ) [∀ i, Fact (p i).Prime]
        (_hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
        [NeZero (∏ i, bulkResidueModuli r p i)]
        (twist : ∀ i, Bool → (ZMod (p i))ˣ) (sets : ∀ i, Finset (ZMod (p i)))
        (Qfreq : ℕ) (y X A₀ : ℝ) (_j₀ : TreeLeafIndex n × Fin m)
        (φ : ℝ → ℝ) (G : ℕ → ℝ) (XL U : ℝ)
        (u v : (TreeLeafIndex n × Fin m) → Cell → ℝ)
        (deleted : (TreeLeafIndex n × Fin m) → Finset ℕ),
      let data := movingPatternFinBulkData e n m t small slot perm pattern
      let M := ∏ i, bulkResidueModuli r p i
      let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
        (fun c => u j c.1) (fun c => v j c.1)
      let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
        ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
      let freq := frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
        Fw Ew data childBound R r P Qfreq y
      let spec := fun i => frozenBulkSpectatorHaar base n m t
        (fun b => movingPatternFiniteSmall e n (small b)) (movingPatternFiniteSamples e n pattern)
        (twist i) perm (normalizedResidueTransform (sets i))
      let a := fun z => freq (bulkResidueEquiv r p _hc z).1 *
        ∏ i, spec i ((bulkResidueEquiv r p _hc z).2 i)
      (∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot) →
      (∀ i, n ≤ tierB i) → (∀ i, tierC (pattern i) = movingSampleTier i.2) →
      (∀ b, MovingLeafLengthLE n (small b) r₀) →
      (∀ b, (data b).frequencyProduct ∣ R) → R ^ (n + 1) ∣ (r : ℤ) →
      (∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ Real.exp (A * m)) →
      (∀ i, (sets i).Nonempty) → (∀ i, (sets i).card < p i) →
      amp ≤ Real.exp (F * m) → 0 ≤ y →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      M ≤ bulkProgressionCutoff L →
      (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Dφ * |x - y|) →
      (∀ x, 1 ≤ |x| → φ x = 0) →
      (Fintype.card Cell : ℝ) ≤ Real.exp (Real.exp ((14 / 10000 : ℝ) * L)) →
      (∀ j c, 1 ≤ u j c) → (∀ j c, Real.exp ((39 / 10000 : ℝ) * L) ≤ u j c) →
      (∀ j c, u j c ≤ v j c) → (∀ j c, v j c ≤ u j c + 1) →
      (∀ j c d, c ≠ d → v j c ≤ u j d ∨ v j d ≤ u j c) →
      (∀ j c, (M : ℝ) ≤ Real.exp (u j c)) →
      (∀ j, S j ⊆ primes) →
      (∀ j, ((deleted j).card : ℝ) ≤ Real.exp (Cmass * L)) →
      (∀ j, Real.exp (-Cmass * L) ≤ ∑ q ∈ S j, (q : ℝ)⁻¹) →
      (∀ j i, i ∉ Set.range (movingPatternBulkEmbedding e slot) → base i ∈ deleted j) →
      (∀ q ∈ outside, q.Prime) → (∀ j q, q ∈ outside → q ∈ deleted j) →
      0 ≤ A₀ →
      (∀ z : (TreeLeafIndex n × Fin m) → ℝ, (∀ j, 0 ≤ z j) →
        (Fintype.card ((TreeLeafIndex n × Fin m) → (ZMod M)ˣ) : ℝ)⁻¹ *
          ∑ w, ‖a w * ∏ j, pageGiantWeight P (bulkProgressionCutoff L) M
            (w j).val.val (z j)‖ ≤ A₀) →
      ∀ _c₀ : Cell × (ZMod M)ˣ,
      ‖∑ x : (TreeLeafIndex n × Fin m) → primes,
        ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
          movingPatternPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
            childBound pivotBound hfreq Fw Ew outside R r p
            (fun i => normalizedResidueTransform (sets i)) twist P Qfreq
            y ψ X lo hi hlo hhi φ G XL U x‖ ≤
        ((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
          Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m) +
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) +
          Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) := by
  obtain ⟨Cerr, hCerr, hCnorm, hcellRate⟩ :=
    P.movingPattern_cell_error_rate_window ψ n r₀ k A Wwin Bφ Dφ F (Cmass + 1) hA hWwin hF
  obtain ⟨Tcell, _, hcellTwo⟩ := P.short_prime_cell_mass_two
  have hlarge : ∀ᶠ L : ℝ in atTop, Tcell ≤ Real.exp ((39 / 10000 : ℝ) * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))).eventually
      (eventually_ge_atTop Tcell)
  filter_upwards [hcellRate, movingPattern_bad_event_rate_window ψ n r₀ k
    A Wwin Bφ Dφ F (Cmass + 1) hA hWwin hF,
    P.original_harmonic_box_rate Cmass hCmass, hlarge, eventually_ge_atTop (2000 : ℝ)]
    with L herror hbad hnormal hlarge hL
  dsimp only
  intro lo hi hlo hhi hwindow Bidx Cidx Cell _ N e tierB tierC t small slot perm pattern base primes hprimes hbase
    childBound pivotBound hfreq Fw Ew outside R r _ p _ hc _ twist sets Qfreq y X A₀ j₀ φ G XL U u v deleted
    hsmall hB htier hsmallLen hR hr hV hsets hsetsp hamp hy hpupper hMQ hφ hlip hφout
    hcard hu hulow huv hshort hsep hMcell hS hdel hmass hdelbase hout hdelout hA₀ hlocal c₀
  let m := spectatorBulkCount k L
  let data := movingPatternFinBulkData e n m t small slot perm pattern
  let M := ∏ i, bulkResidueModuli r p i
  let S := fun j => primeCellSupport M (fun c : Cell × (ZMod M)ˣ => c.2.val.val)
    (fun c => u j c.1) (fun c => v j c.1)
  let amp := 2 * (‖movingDataWeight (Fw false) (Ew false) (data false)‖ *
    ‖movingDataWeight (Fw true) (Ew true) (data true)‖)
  let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
  let W := (movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n *
    (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
  let freq := frozenBulkFrequencyFactor base (movingPatternBulkEmbedding e slot) outside
    Fw Ew data childBound R r P Qfreq y
  let spec := fun i => frozenBulkSpectatorHaar base n m t
    (fun b => movingPatternFiniteSmall e n (small b))
    (movingPatternFiniteSamples e n pattern) (twist i) perm
    (normalizedResidueTransform (sets i))
  let a := fun z => freq (bulkResidueEquiv r p hc z).1 *
    ∏ i, spec i ((bulkResidueEquiv r p hc z).2 i)
  have hamp0 : 0 ≤ amp := by dsimp only [amp]; positivity
  have hQ := bulkProgressionCutoff_bounds L hL
  have hnorm (j) : 0 < (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹) ∧
      Z j ≤ Real.exp ((Cmass + 1) * L) ∧
      Z j * (∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹) ≤ 2 := by
    have heq := unitPrimeCellSupport_eq M (u j) (v j) (hMcell j)
    have hh := hnormal Cell (bulkProgressionCutoff L) hQ.1 hQ.2 hcard
      (u j) (v j) (deleted j) (hu j) (hulow j) (huv j) (hshort j) (hsep j) (hdel j)
    simpa only [← heq, S, Z] using hh (by simpa only [← heq, S] using hmass j)
  have hlow (j) (q : ℕ) (hq : q ∈ S j) :
      Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (q : ℝ) := by
    obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, _, hql, _⟩ := mem_primeLogCellSet_iff.mp hqc
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hqp.pos)).mp ((hulow j c.1).trans hql.le)
  have hZ0 (j) : 0 ≤ Z j := inv_nonneg.mpr (hnorm j).1.le
  have hZ (j) : Z j ≤ Real.exp (Cerr * L) := (hnorm j).2.1.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCnorm (by linarith)))
  have hunit : (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) :=
    bulkResidueModulus_unit_card hMQ (Nat.floor_le (Real.exp_nonneg _))
  have ha (z) : ‖a z‖ ≤ amp * ∏ i, (p i : ℝ) ^ (2 ^ (n + 1)) := by
    exact moving_frozen_residue_coefficient_norm base (movingPatternBulkEmbedding e slot) outside
      Fw Ew n m data childBound R r P Qfreq y hy p sets hsets hsetsp
      t _ _ twist perm (bulkResidueEquiv r p hc z).1 (bulkResidueEquiv r p hc z).2
  have he := herror lo hi hhi hwindow Cell M (bulkProgressionCutoff L) hQ.1 hQ.2 p Z a amp
    (Real.exp ((39 / 10000 : ℝ) * L)) hpupper hZ0 hZ hcard hunit hamp0 hamp ha le_rfl u hulow
  have hbd := hbad lo hi hhi hwindow p S deleted Z amp ((Cmass + 1) * L)
    (Real.exp ((39 / 10000 : ℝ) * L)) hpupper hZ0 (fun j => (hnorm j).2.1)
    (fun j => (hdel j).trans (Real.exp_le_exp.mpr (by nlinarith))) le_rfl hamp0 hamp le_rfl hlow
  have hb := P.movingPattern_original_mixed_prime_norm_bound e tierB tierC t small slot perm pattern
    hsmall hB htier base primes hprimes hbase childBound pivotBound hfreq Fw Ew outside R r
    hR hr p hc (fun i => normalizedResidueTransform (sets i))
    (fun i => normalizedResidueTransform_zero (sets i)) twist (bulkProgressionCutoff L) Qfreq y
    j₀ ψ X lo hi (Real.exp (A * m)) hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hφout XL U
    r₀ hsmallLen hy hQ.1 hMQ u v hu huv hshort
    (fun j c z => hcellTwo M z.val.val (u j c) (v j c) (hlarge.trans (hulow j c)) (hshort j c))
    c₀ hS (fun j => unitPrimeCells_separated M (u j) (v j) (hsep j)) deleted
    (fun j => (hnorm j).1.ne') hdelbase hout hdelout (fun i => (p i : ℝ))
    (fun i => Nat.cast_nonneg _) (fun i z => normalizedResidueTransform_norm_le_prime (sets i) (hsets i) (hsetsp i) z)
    A₀ hA₀ ((Cmass + 1) * L) (Real.exp ((39 / 10000 : ℝ) * L))
    hlocal (fun j => (hnorm j).2.2) (fun j => (hnorm j).2.1)
    (fun j q hq => hlow j q (Finset.mem_sdiff.mp hq).1)
  dsimp only at hb
  have hh := add_le_add (le_refl
    (((((SchwartzMap.seminorm ℝ 0 0 ψ / Real.sqrt lo) ^ (2 ^ n) *
      Bφ ^ (2 ^ n - 1)) ^ 2) * A₀) * 2 ^ Fintype.card (TreeLeafIndex n × Fin m))) (add_le_add he hbd)
  apply hb.trans
  simpa only [add_assoc, W, amp, Z, a, spec, freq, data, M, S] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternModulusRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators


noncomputable def giantProgressionCutoff (L : ℝ) : ℕ := bulkProgressionCutoff (10 * L)

theorem giantProgressionCutoff_bounds (L : ℝ) (hL : 200 ≤ L) :
    2 ≤ giantProgressionCutoff L ∧
      Real.log (4 * (giantProgressionCutoff L : ℝ)) ≤
        2 * Real.exp ((12 / 1000 : ℝ) * L) := by
  have h := bulkProgressionCutoff_bounds (10 * L) (by linarith)
  norm_num [giantProgressionCutoff, ← mul_assoc] at h ⊢
  exact h

theorem movingArithmeticModuli_exp_bound (m r : ℕ) (p : Fin m → ℕ) (P : Finset ℕ)
    (F U V : ℝ) (hr : (r : ℝ) ≤ Real.exp (F * m))
    (hP : ∀ q ∈ P, (q : ℝ) ≤ Real.exp U)
    (hp : ∀ i, (p i : ℝ) ≤ Real.exp V) :
    ((∏ b, movingArithmeticModuli r p P Finset.univ b : ℕ) : ℝ) ≤
      Real.exp (F * m + 2 * P.card * U + (m : ℝ) * V) := by
  have hprod : ((∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.exp ((P.card : ℝ) * U) := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _q ∈ P, Real.exp U :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hP
      _ = _ := by simp only [Finset.prod_const, ← Real.exp_nat_mul]
  have hspec : ((∏ i : Fin m, p i : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * V) := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _i : Fin m, Real.exp V :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hp i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  rw [movingArithmeticModuli_product]
  simp only [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ Real.exp (F * m) * ((Real.exp ((P.card : ℝ) * U)) ^ 2 *
        Real.exp ((m : ℝ) * V)) :=
      mul_le_mul hr (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hprod 2)
        hspec (Nat.cast_nonneg _) (by positivity)) (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring


theorem movingArithmeticModuli_giant_range (n : ℕ) (F K : ℝ)
    (hF : 0 ≤ F) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ (m r : ℕ) (p : Fin m → ℕ) (P : Finset ℕ),
      (m : ℝ) ≤ K * L → P.card ≤ 4 * n * 2 ^ n →
      (r : ℝ) ≤ Real.exp (F * m) →
      (∀ q ∈ P, (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∏ b, movingArithmeticModuli r p P Finset.univ b) ≤ giantProgressionCutoff L := by
  let J : ℝ := 4 * n * 2 ^ n
  let C := F * K + 2 * J + K
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hFK : 0 ≤ F * K := mul_nonneg hF hK
  filter_upwards [arithmetic_exponent_absorption (11 / 1000) (12 / 1000) 0 C 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro m r p P hm hc hr hP hp
  apply Nat.le_floor
  have hbound := movingArithmeticModuli_exp_bound m r p P F
    (Real.exp ((11 / 1000 : ℝ) * L)) (Real.exp ((1 / 1000 : ℝ) * L)) hr hP hp
  apply hbound.trans
  change Real.exp _ ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * (10 * L)))
  rw [show (12 / 10000 : ℝ) * (10 * L) = (12 / 1000 : ℝ) * L by ring]
  apply Real.exp_le_exp.mpr
  have hc' : (P.card : ℝ) ≤ J := by
    dsimp only [J]
    exact_mod_cast hc
  have he : Real.exp ((1 / 1000 : ℝ) * L) ≤ Real.exp ((11 / 1000 : ℝ) * L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hKL : 0 ≤ K * L := mul_nonneg hK (by linarith)
  have hmain := mul_le_mul_of_nonneg_left hm hF
  have hi := mul_le_mul_of_nonneg_right hc' (Real.exp_nonneg ((11 / 1000 : ℝ) * L))
  have hiL : 2 * J * Real.exp ((11 / 1000 : ℝ) * L) ≤
      (2 * J * L) * Real.exp ((11 / 1000 : ℝ) * L) := by
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (mul_nonneg (by norm_num) hJ) hL) (Real.exp_nonneg _)
  have hs := mul_le_mul hm he (Real.exp_nonneg _) hKL
  have hC1 : F * K ≤ C := by dsimp only [C]; linarith
  have hC2 : 2 * J + K ≤ C := by dsimp only [C]; linarith
  have hC1L := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ L by linarith)
  have hC2L := mul_le_mul_of_nonneg_right hC2 (show 0 ≤ L by linarith)
  have hC2e := mul_le_mul_of_nonneg_right hC2L (Real.exp_nonneg ((11 / 1000 : ℝ) * L))
  simp only [pow_one, zero_mul, Real.exp_zero, one_mul] at hrate
  nlinarith only [hmain, hi, hiL, hs, hC1L, hC2e, hrate]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternGiantBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem giantProgressionCutoff_log_le {M : ℕ} {L : ℝ}
    (hM : 0 < M) (hbound : M ≤ giantProgressionCutoff L) :
    Real.log (M : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) := by
  have hupper : (M : ℝ) ≤ Real.exp (Real.exp ((12 / 1000 : ℝ) * L)) := by
    apply (Nat.cast_le.mpr hbound).trans
    have h := Nat.floor_le (Real.exp_nonneg (Real.exp ((12 / 10000 : ℝ) * (10 * L))))
    simpa only [giantProgressionCutoff, bulkProgressionCutoff,
      show (12 / 10000 : ℝ) * (10 * L) = (12 / 1000 : ℝ) * L by ring] using h
  have hlog := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast hM) hupper
  simpa only [Real.log_exp] using hlog

theorem naturalProduct_exp_bound {σ : Type*} (value : σ → ℕ) (A : ℝ)
    (hvalue : ∀ i, (value i : ℝ) ≤ Real.exp A) (slots : List σ) :
    (MovingSlotReversal.naturalProduct value slots : ℝ) ≤ Real.exp (slots.length * A) := by
  induction slots with
  | nil => simp [MovingSlotReversal.naturalProduct]
  | cons i slots ih =>
    simp only [MovingSlotReversal.naturalProduct, List.map_cons, List.prod_cons, Nat.cast_mul]
    apply (mul_le_mul (hvalue i) ih (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

theorem naturalProduct_log_bound {σ : Type*} (value : σ → ℕ) (A : ℝ)
    (hpos : ∀ i, value i ≠ 0) (hvalue : ∀ i, (value i : ℝ) ≤ Real.exp A) (slots : List σ) :
    Real.log (MovingSlotReversal.naturalProduct value slots : ℝ) ≤ slots.length * A := by
  have hn : MovingSlotReversal.naturalProduct value slots ≠ 0 := by
    apply List.prod_ne_zero
    intro hz
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hz
    exact hpos i hi
  have hp : (0 : ℝ) < MovingSlotReversal.naturalProduct value slots := by
    exact_mod_cast Nat.pos_of_ne_zero hn
  have h := Real.log_le_log hp (naturalProduct_exp_bound value A hvalue slots)
  simpa only [Real.log_exp] using h


theorem naturalProduct_giant_log_range (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ (σ : Type) (value : σ → ℕ) (slots : List σ),
      (∀ i, value i ≠ 0) → (slots.length : ℝ) ≤ K * L →
      (∀ i, (value i : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      Real.log (MovingSlotReversal.naturalProduct value slots : ℝ) ≤
        Real.exp ((12 / 1000 : ℝ) * L) := by
  filter_upwards [arithmetic_exponent_absorption (11 / 1000) (12 / 1000) 0 K 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with L hL
  intro σ value slots hpos hlen hvalue
  have hlog := naturalProduct_log_bound value (Real.exp ((11 / 1000 : ℝ) * L)) hpos hvalue slots
  have hlen' := mul_le_mul_of_nonneg_right hlen (Real.exp_nonneg ((11 / 1000 : ℝ) * L))
  simp only [pow_zero, mul_one, zero_mul, Real.exp_zero, one_mul] at hL
  exact (hlog.trans hlen').trans (by linarith)


theorem movingPattern_regular_giant_log_range (n r₀ k : ℕ) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (B C : Type) (N : ℕ) (e : Fin (N + 1) ≃ B ⊕ C)
        (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (value : Fin (N + 1) → ℕ),
      MovingLeafLengthLE n small r₀ → (∀ i, value i ≠ 0) →
      (∀ i, (value i : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      Real.log (MovingSlotReversal.naturalProduct value
        (flattenMovingSlots n (movingPatternFiniteSmall e n small) ++
          flattenMovingSlots n (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))) : ℝ) ≤
        Real.exp ((12 / 1000 : ℝ) * L) := by
  let K : ℝ := (2 ^ n : ℕ) * ((r₀ : ℝ) + (k : ℝ) ^ 4)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  filter_upwards [naturalProduct_giant_log_range K hK, eventually_ge_atTop (1 : ℝ)]
    with L hL hlarge
  dsimp only
  intro B C N e small slot value hsmall hpos hvalue
  apply hL (Fin (N + 1)) value _ hpos _ hvalue
  have hsmall' := moving_flatten_length_le n (movingPatternFiniteSmall e n small) r₀
    (movingLeafLengthLE_map _ n small r₀ hsmall)
  have hbulk := moving_flatten_length_le n
    (bulkSlotLeaves n (spectatorBulkCount k L) (movingPatternBulkEmbedding e slot))
    (spectatorBulkCount k L) (bulkSlotLeaves_length n _ _)
  have hlen := Nat.cast_le (α := ℝ).mpr (Nat.add_le_add hsmall' hbulk)
  have hm := spectatorBulkCount_upper k L (by linarith)
  have hr := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg r₀)
  have hh := mul_le_mul_of_nonneg_left (add_le_add hr hm)
    (show (0 : ℝ) ≤ (2 ^ n : ℕ) by positivity)
  rw [List.length_append, Nat.cast_add]
  push_cast at hlen
  apply hlen.trans
  simpa only [K, mul_one, Nat.cast_pow, Nat.cast_ofNat, mul_add, add_mul, mul_assoc] using hh


theorem frequencyModelModulus_exp_bound (S : Finset ℤ) (N n : ℕ)
    (t : FrequencyTree (S × S) n) (A : ℝ)
    (hN : ∀ s ∈ S, s.natAbs ≤ N) (hA : (N : ℝ) ≤ Real.exp A) :
    ((frequencyModelBase S n t ^ (n - 1 + 2) : ℕ) : ℝ) ≤
      Real.exp ((2 * (2 ^ (n + 1) - 1) * (n - 1 + 2) : ℕ) * A) := by
  calc
    _ ≤ (N : ℝ) ^ (2 * (2 ^ (n + 1) - 1) * (n - 1 + 2)) := by
      exact_mod_cast frequencyModelModulus_bound S N n hN t
    _ ≤ (Real.exp A) ^ (2 * (2 ^ (n + 1) - 1) * (n - 1 + 2)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg N) hA _
    _ = _ := (Real.exp_nat_mul _ _).symm


theorem movingPattern_actual_modulus_range (n k : ℕ) (Cfreq : ℝ) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (S : Finset ℤ) (N : ℕ) (t : FrequencyTree (S × S) n)
        (p : Fin m → ℕ) (P : Finset ℕ),
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N) → (N : ℝ) ≤ Real.exp (Cfreq * m) →
      P.card ≤ 4 * n * 2 ^ n →
      (∀ q ∈ P, q.Prime ∧ (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, (p i).Prime ∧ (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      let M := ∏ b, movingArithmeticModuli (frequencyModelBase S n t ^ (n - 1 + 2))
        p P Finset.univ b
      M ≤ giantProgressionCutoff L ∧ Real.log (M : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) := by
  let D : ℕ := 2 * (2 ^ (n + 1) - 1) * (n - 1 + 2)
  filter_upwards [movingArithmeticModuli_giant_range n ((D : ℝ) * Cfreq) ((k : ℝ) ^ 4)
      (by positivity) (by positivity), eventually_ge_atTop (0 : ℝ)] with L hL hL0
  dsimp only
  intro S N t p P hS hN hcard hP hp
  let r := frequencyModelBase S n t ^ (n - 1 + 2)
  have hr : (r : ℝ) ≤ Real.exp (((D : ℝ) * Cfreq) * spectatorBulkCount k L) := by
    simpa only [mul_assoc, D, r] using frequencyModelModulus_exp_bound S N n t
      (Cfreq * spectatorBulkCount k L) (fun s hs => (hS s hs).2) hN
  have hbound := hL (spectatorBulkCount k L) r p P (spectatorBulkCount_upper k L hL0)
    hcard hr (fun q hq => (hP q hq).2) (fun i => (hp i).2)
  refine ⟨hbound, giantProgressionCutoff_log_le ?_ hbound⟩
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro b _
  exact movingArithmeticModuli_ne_zero r p P Finset.univ
    (pow_ne_zero _ (Nat.ne_of_gt (frequencyModelBase_pos S n t (fun s hs => (hS s hs).1))))
    (fun q hq => (hP q hq).1) (fun i _ => (hp i).1) b

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternGiantConditions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem movingPattern_giant_conditions (input : PublishedProgressionInput)
    (n r₀ k : ℕ) (Cfreq : ℝ) (hCfreq : 0 ≤ Cfreq) :
    ∀ᶠ L : ℝ in atTop, let m := spectatorBulkCount k L
      ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (N : ℕ)
        (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
        (tier : A → ℕ) (tierB : B → ℕ)
        (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
        (pattern : Bool × MovingSampleIndex n → C)
        (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
        (S : Finset ℤ) (V : ℕ) (t : FrequencyTree (S × S) n)
        (small : TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
        (p : Fin m → ℕ) (lo cutoff : ℕ) (E : ℝ),
      let R := frequencyModelBase S n t
      let Pi := fun x => movingPatternInternalPrimes e prime x
      let M := fun x => ∏ b, movingArithmeticModuli (R ^ (n - 1 + 2)) p (Pi x) Finset.univ b
      Function.Injective prime → (∀ a, (prime a).Prime) →
      (∀ j a, 0 ≤ μ j a) → (∀ j a, 0 ≤ ν j a) →
      (∀ j a, (prime a : ℝ) * μ j a ≤ E) →
      (∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j) →
      (∀ j a, ν j a ≠ 0 → tier a = tierB j) → (∀ b, n ≤ tierB b) →
      (∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) → (V : ℝ) ≤ Real.exp (Cfreq * m) →
      V ≤ lo → V < cutoff → cutoff ≤ lo →
      (∀ j a, μ j a ≠ 0 → lo < prime a) →
      (∀ j a, ν j a ≠ 0 → lo < prime a) →
      (∀ a, (prime a : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L))) →
      (∀ i, (p i).Prime ∧ cutoff ≤ p i ∧ p i ≤ lo ∧
        (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      MovingLeafLengthLE n small r₀ →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q →
        ∀ j a, μ j a ≠ 0 → prime a ≠ q) →
      (∀ z, selectedPageZero input (giantProgressionCutoff L) = some z → ∀ q,
        deletedConductorPrime z.modulus cutoff = some q → ∀ i, p i ≠ q) →
      ∀ x : Fin (N + 1) → A,
      movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x ≠ 0 →
      (∀ i j, (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) ≠
        (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e j) →
          prime (x i) ≠ prime (x j)) ∧
      (∀ i, V < prime (x i)) ∧
      (∀ i, IsCoprime (prime (x i) : ℤ) (R : ℤ)) ∧
      (∀ i, (R ^ (n - 1 + 2)).Coprime (prime (x i))) ∧
      (∀ i j, (prime (x j) : ZMod (p i)) ≠ 0) ∧
      M x ≤ giantProgressionCutoff L ∧
      pageAtModulus (M x) (selectedPageZero input (giantProgressionCutoff L)) =
        pageAtModulus (R ^ (n - 1 + 2)) (selectedPageZero input (giantProgressionCutoff L)) ∧
      Real.log (M x : ℝ) ≤ Real.exp ((12 / 1000 : ℝ) * L) ∧
      Real.log (MovingSlotReversal.naturalProduct (fun i => prime (x i))
        (flattenMovingSlots n (movingPatternFiniteSmall e n small) ++
          flattenMovingSlots n (bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))) : ℝ) ≤
        Real.exp ((12 / 1000 : ℝ) * L) := by
  filter_upwards [movingPattern_actual_modulus_range n k Cfreq hCfreq,
    movingPattern_regular_giant_log_range n r₀ k] with L hmod hreg
  dsimp only
  intro A B C _ _ _ N e prime tier tierB μ ν pattern rep S V t small slot p lo cutoff E
    hinj hprime hμ hν hbound hμtier hνtier hB hS hV hVlo hVcut hcutlo hμlo hνlo hupper
    hp hsmall hdeleteμ hdeletep x hx
  let m := spectatorBulkCount k L
  let R := frequencyModelBase S n t
  let Pi := movingPatternInternalPrimes e prime x
  have hprior := movingPattern_nonzero_prior e μ ν prime pattern rep E hprime hμ hν hbound
    (fun _ => 1) x hx
  have hlarge := movingPattern_prior_lower e μ ν prime pattern rep lo hμlo hνlo x hprior
  obtain ⟨hsep, hsize, hcop, hrcop, hres⟩ := movingPattern_prior_giant_support e μ ν prime hinj
    hprime pattern rep tier tierB hμtier hνtier hB S V lo t hS hVlo hμlo hνlo p
    (fun i => (hp i).1) (fun i => (hp i).2.2.1) E hμ hν hbound x hx
  have hPi : ∀ q ∈ Pi, q.Prime ∧ (q : ℝ) ≤ Real.exp (Real.exp ((11 / 1000 : ℝ) * L)) := by
    intro q hq
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hprime _, hupper _⟩
  have hcard : Pi.card ≤ 4 * n * 2 ^ n := by
    calc
      Pi.card ≤ (Finset.univ : Finset C).card := Finset.card_image_le
      _ = Fintype.card C := Finset.card_univ
      _ ≤ 4 * n * 2 ^ n := movingPattern_class_card_le n pattern rep
  have hm := hmod S V t p Pi hS hV hcard hPi (fun i => ⟨(hp i).1, (hp i).2.2.2⟩)
  have hpage := frequencyModel_page_projection S n V cutoff t hS hVcut Pi p
    (selectedPageZero input (giantProgressionCutoff L))
    (by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨hprime _, hcutlo.trans (hlarge _).le⟩)
    (fun i => ⟨(hp i).1, (hp i).2.1⟩)
    (by
      intro z hz q hq hmem
      obtain ⟨c, _, hqc⟩ := Finset.mem_image.mp hmem
      have hpc := movingPattern_internal_prior_nonzero e μ ν prime pattern (fun _ => 1) x hx
        (rep c).val
      rw [(rep c).property] at hpc
      exact hdeleteμ z hz q hq _ _ hpc hqc)
    (fun z hz q hq i => (hdeletep z hz q hq i).symm)
  have hr := hreg B C N e small slot (fun i => prime (x i)) hsmall
    (fun i => (hprime _).ne_zero) (fun i => hupper _)
  exact ⟨hsep, hsize, hcop, hrcop, hres, hm.1, hpage, hm.2, hr⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPrimeNorm.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

section
variable {B C Cell I : Type*} [Fintype Cell] [Fintype I] {N n m : ℕ}
  (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
  (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
  (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
  (pattern : Bool × MovingSampleIndex n → C)
  (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), i ∉ Set.range slot)
  (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
  (base : Fin (N + 1) → ℕ) (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
  (hbase : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), (base i).Prime)
  (childBound pivotBound : ℕ → ℕ)
  (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
  (F : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℂ)
  (E : Bool → {k : ℕ} → MovingSlotData (Fin (N + 1)) k → ℤ → ℤ → ℤ → ℝ)
  (outside : List ℕ) (R : ℤ) (r : ℕ) [NeZero r]
  (hR : ∀ b, (movingPatternFinBulkData e n m t small slot perm pattern b).frequencyProduct ∣ R)
  (hr : R ^ (n + 1) ∣ (r : ℤ))
  (p : I → ℕ) [∀ i, Fact (p i).Prime]
  (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
  (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
  (twist : ∀ i, Bool → (ZMod (p i))ˣ)
  (P : PublishedProgressionInput) (Q : ℕ) (y : ℝ)
  (j₀ : TreeLeafIndex n × Fin m) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
  (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
  (hV : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
  (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
  (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
  (hφout : ∀ x, 1 ≤ |x| → φ x = 0) (L U : ℝ)

include hB htier hV hBφ hDφ hφ hlip hφout j₀ in

theorem movingPatternPrimeBulkHaar_norm
    (hy : 0 ≤ y) (Kspec : I → ℝ) (hKspec : ∀ i, 0 ≤ Kspec i)
    (hgnorm : ∀ i z, ‖g i z‖ ≤ Kspec i)
    (x : (TreeLeafIndex n × Fin m) → primes) :
    let data := movingPatternFinBulkData e n m t small slot perm pattern
    let amp := 2 * (‖movingDataWeight (F false) (E false) (data false)‖ *
      ‖movingDataWeight (F true) (E true) (data true)‖)
    let W := (movingFourierVariationBudget ψ V lo hi n *
      (2 * Bφ + Dφ * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2
    ‖movingPatternPrimeBulkHaar e t small slot perm pattern base primes hprimes hbase
      childBound pivotBound hfreq F E outside R r p g twist P Q y ψ X lo hi hlo hhi φ G L U x‖ ≤
        (amp * ∏ i, Kspec i ^ (2 ^ (n + 1))) * W := by
  intro data amp W
  let value := primeBulkValues base (movingPatternBulkEmbedding e slot) x
  have hp := primeBulkValues_prime base (movingPatternBulkEmbedding e slot) x hprimes hbase
  have hv : ∀ i, value i ≠ 0 := fun i => (hp i).ne_zero
  have hf := movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hfreq
  let nodes := fun b => (data b).formulaNodes value hv childBound pivotBound (hf b)
    (.prime false) (.prime true)
  have hk : ‖movingRealKernelPair value data nodes ψ X lo hi hlo hhi φ G L U‖ ≤ W := by
    rw [← realValueKernelPair_nat value hv childBound pivotBound data hf]
    exact movingPattern_kernel_norm_le e tierB tierC t small slot perm pattern hB htier
      (fun i => (value i : ℝ)) childBound pivotBound j₀ ψ X lo hi V hlo hhi hV
      φ G Bφ Dφ hBφ hDφ hφ hlip hφout L U
  have hfr : ‖movingFrequencyPageAverage value outside F E data nodes R r P Q y‖ ≤ amp :=
    movingFrequencyPageAverage_norm_le value outside F E data nodes R r P Q y hy
  have hs : ‖∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data‖ ≤
      ∏ i, Kspec i ^ (2 ^ (n + 1)) := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ =>
      movingSpectatorHaarAverage_norm_le value (p i) (g i) (twist i) data
        (Kspec i) (hKspec i) (hgnorm i))
  change ‖movingRealKernelPair value data nodes ψ X lo hi hlo hhi φ G L U *
    (movingFrequencyPageAverage value outside F E data nodes R r P Q y *
      ∏ i, movingSpectatorHaarAverage value (p i) (g i) (twist i) data)‖ ≤ _
  simp only [norm_mul]
  calc
    _ ≤ W * (amp * ∏ i, Kspec i ^ (2 ^ (n + 1))) :=
      mul_le_mul hk (mul_le_mul hfr hs (norm_nonneg _) (by dsimp only [amp]; positivity))
        (by positivity) (sq_nonneg _)
    _ = _ := mul_comm _ _

end
end Ostmann

end OAI

end
