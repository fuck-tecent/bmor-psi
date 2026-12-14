import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part108Menu
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part046NFLaws
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part111MarkedResult

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Cost Transfer

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)

variable {K I X : Type} [Field K] [NumberField K] [Finite X] [Fintype I] [Nonempty I]

private lemma abv_prod {d : I → ℤ} (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (w : FinPlace K) :
    ∃ i, w.abv (↑(∏ j, d j)) = w.abv (d i) := by

  let p (j : I) := (d j : 𝓞 K) ∈ w.asIdeal
  let i := Classical.epsilon p
  rw [Int.cast_prod, map_prod]
  refine ⟨i, Fintype.prod_eq_single i (fun j hj => ?_)⟩
  rw [← map_intCast (algebraMap (𝓞 K) K)]
  refine (w.abv_eq_one_iff _).mpr (fun h => ?_)
  have hi : p i := Classical.epsilon_spec (p := p) ⟨j, h⟩
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (hd hj).intCast h hi

theorem transfer {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ζ h : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ≤ 1)
    (hsize : 16 + 8 * log (Nat.card X) ≤ ζ * h)
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (U : X → ℤ) (V : I → X → ℤ)
    (habv : ∀ x, |(U x : ℝ)| ≤ exp (5 * h))
    (hgain : ∀ x, |(U x : ℝ)| ≤ exp (log |(↑(∏ i, d i) : ℝ)| - ζ * h / 2))
    (hcongr : ∀ i x, d i ∣ U x - V i x)
    {cost : WithBot ℝ} (hcost : ∀ i, H.val L (Int.castRingHom K ∘ V i) ≤ cost) :
    H.val L (Int.castRingHom K ∘ U) ≤ cost + ↑((Flat.width s + 1) * 300 / (2 * ζ)) := by
  let fee := (Flat.width s + 1) * 300 / (2 * ζ)
  apply WithBot.forall_le_coe_iff_le.mp
  intro a
  rw [← sub_add_cancel a fee]
  intro hstep
  rw [WithBot.coe_add, WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at hstep

  let M := ∏ i, d i

  refine menu (h := h / 2) hs hL (by positivity) hζ' ?_ ?_
    ((Gauge.light_log (M : K)).add (Gauge.light_arch (-(ζ * h / 2)))) ?_ ?_ ?_
  · linarith only [hsize, Real.log_natCast_nonneg (Nat.card X)]
  · linarith only [hsize]
  · rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _),
      Gauge.product_formula, Gauge.mean_arch]
    exact le_of_eq (by ring)
  · intro v x
    change v.abv (U x) ≤ _
    cases v with
    | inf w =>
      rw [Gauge.arch_eq (by simp)]
      change w (U x) ≤ _
      rw [w.map_intCast, Int.norm_eq_abs, show 10 * (h / 2) = 5 * h by ring]
      exact habv x
    | fin w =>
      rw [Gauge.arch_eq_zero (by simp), Real.exp_zero]
      exact (Place.isNonarchimedean _ (by simp)).apply_intCast_le_one (by simp) (by simp) (by simp)
  · intro v
    cases v with
    | inf w =>
      refine ⟨0, by simp, fun x => ?_⟩
      rw [sub_zero, Gauge.arch_eq (by simp)]
      change w (U x) ≤ exp (log (w M) - ζ * h / 2)
      simp only [w.map_intCast, Int.norm_eq_abs]
      exact hgain x
    | fin w =>
      obtain ⟨i, hi⟩ := abv_prod hd w
      refine ⟨_, (hcost i).trans hstep, fun x => ?_⟩
      rw [Gauge.arch_eq_zero (by simp), add_zero]
      obtain ⟨z, hz⟩ := hcongr i x
      refine le_trans ?_ (Real.le_exp_log _)
      change (Place.fin w).abv ((U x : K) - V i x) ≤ w.abv M
      rw [← Int.cast_sub, hz, Int.cast_mul, map_mul, hi]
      exact mul_le_of_le_one_right ((Place.fin w).abv.nonneg _)
        ((Place.isNonarchimedean _ (by simp)).apply_intCast_le_one (by simp) (by simp) (by simp))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

end

-- Congruence Cost

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Real (exp log)

variable {K X : Type} [Field K] [Finite X]
variable {L : Layout Plane X} {M : Plane}

lemma markedTensor_pull
    (H : ColdPrice K) (m : ℕ) (U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = U (f (false, x)))
    (hC : ∀ x, C x = U (f (true, x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ m • H.val L U := by
  by_cases hu : U = 0
  · have : markedTensor m U C = 0 := by
      funext ⟨k, x⟩
      rw [markedTensor_eq_mul_prod_erase, hC, hu, Pi.zero_apply, zero_mul, Pi.zero_apply]
    rw [this, H.val_zero]
    exact bot_le
  rw [H.val_eq_real _ hu, ← WithBot.coe_nsmul, nsmul_eq_mul]
  exact markedTensor_price_le H m L M U U C f hf hU hC

variable [NumberField K]

theorem transfer_markedTensor {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {s : Finset Plane} (hL : L.supp ⊆ s) (hM : M ∈ s)
    {ζ h : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ≤ 1) (hh : 0 ≤ h)
    {m : ℕ} (hsize : 16 + 8 * log (Nat.card (Fin m × (Fin m → X))) ≤ ζ * h)
    (U : X → ℤ)
    {e : ℝ} (he : 0 ≤ e) (hU : ∀ x, |(U x : ℝ)| ≤ exp e) (hme : m * e ≤ ζ * h / 4)
    {I : Type} [Fintype I] [Nonempty I]
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (C : X → ℤ) (V : I → X → ℤ)
    (habv : ∀ x, |(C x : ℝ)| ≤ exp (4 * h))
    (hgain : ∀ x, |(C x : ℝ)| ≤ exp (log |(↑(∏ i, d i) : ℝ)| - 3 * ζ * h / 4))
    (hcongr : ∀ i x, d i ∣ C x - V i x)
    {cost : WithBot ℝ}
    (hcost : ∀ i, H.val (wave L M m) (markedTensor m ((Int.castRingHom K) ∘ U) ((Int.castRingHom K) ∘ V i)) ≤ cost) :
    H.val (wave L M m) (markedTensor m ((Int.castRingHom K) ∘ U) ((Int.castRingHom K) ∘ C)) ≤
      cost + ↑((Flat.width s + 1) * 300 / (2 * ζ)) := by
  have size {c : ℝ} (hC : ∀ x, |(C x : ℝ)| ≤ exp c) (z) :
      |(↑(markedTensor m U C z) : ℝ)| ≤ exp (c + m * e) := by
    change AbsoluteValue.abs ((Int.castRingHom ℝ ∘ markedTensor m U C) z) ≤ _
    rw [markedTensor_map]
    exact markedTensor_abv m he hU hC z
  rw [← markedTensor_map]
  refine transfer menu ⟨_, hM⟩ (wave_supp m hL hM) hζ hζ' hsize d hd
    (markedTensor m U C) (fun i => markedTensor m U (V i)) ?_ ?_ ?_ ?_
  · intro z
    refine (size habv z).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hme, mul_le_mul_of_nonneg_right hζ' hh, hh]
  · intro z
    exact (size hgain z).trans (Real.exp_le_exp.mpr (by linarith only [hme]))
  · rintro i ⟨k, x⟩
    rw [markedTensor_eq_mul_prod_erase, markedTensor_eq_mul_prod_erase, ← sub_mul]
    exact dvd_mul_of_dvd_left (hcongr i _) _
  · intro i
    rw [markedTensor_map]
    exact hcost i

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

end
