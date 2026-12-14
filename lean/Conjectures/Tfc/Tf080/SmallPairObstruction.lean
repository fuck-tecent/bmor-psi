import Conjectures.Tfc.Tf086SmoothTests.Upstream.Mellin
import Conjectures.Tfc.Tf080.SmallPairExtract
import Conjectures.Tfc.Tf080.SmallSecant
import Conjectures.Tfc.Tf080.SmallTangent

/- SPDX-License-Identifier: Apache-2.0
Two-profile variant of TF086compact.obstruction and DotSpherical.no_mellin_sequence
(Tf086SmoothTests.Upstream.Compactness and Mellin, kamyururi, Goldbach Proofs
PR 10170, adapted by mili-ux). -/
open MeasureTheory Filter Topology Set Tf086LocalProof
open TF086compact TF086c DotSpherical
namespace TF085

set_option maxHeartbeats 800000 in
theorem pairObstruction {A B L J H : ℕ → ℝ → ℝ} {a ℓ : ℝ → ℝ} {c cM J₀ d : ℝ} {F τ : ℕ → ℝ} {δ : ℕ → ℝ}
    (hτ : ∀ n, 0 < τ n ∧ τ n ≤ 1) (ht : Tendsto τ atTop (𝓝 0))
    (hA : ∀ n, MemLp (A n) 2 volume)
    (hB : ∀ n, MemLp (B n) 2 volume)
    (hAL : ∀ n, MemLp (fun t => A n t * L n t) 2 volume)
    (hBJ : ∀ n, MemLp (fun t => B n t * J n t) 2 volume)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hAe : ∀ n t, A n t = Real.exp (c + 3/2*t + L n t))
    (hBe : ∀ n t, B n t = Real.exp (c + 3/2*t + J n t))
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hLm : ∀ n, Antitone (L n)) (hJm : ∀ n, Antitone (J n))
    (hLt : ∀ᵐ t ∂volume, Tendsto (fun n => L n t) atTop (𝓝 (ℓ t)))
    (hJt : ∀ᵐ t ∂volume, Tendsto (fun n => J n t) atTop (𝓝 (ℓ t)))
    (hAn : ∀ n, (∫ t, (A n t)^2) = 1)
    (hBn : ∀ n, (∫ t, (B n t)^2) = 1)
    (hEn : ∀ n, (∫ t, (A n t)^2 * L n t) = 0)
    (hFn : ∀ n, (∫ t, (B n t)^2 * J n t) = 0)
    (han : (∫ t, (a t)^2) = 1)
    (hen : (∫ t, (a t)^2 * ℓ t) = 0)
    (hF : ∀ n, J₀ - τ n * (∫ t, (a t * ℓ t)^2) / 2 ≤ F n)
    (hFu : ∀ n, F n ≤ J₀)
    (hM : ∀ n, (∫ t, (A n t * L n t)^2) ≤ ∫ t, (a t * ℓ t)^2)
    (hM' : ∀ n, (∫ t, (B n t * J n t)^2) ≤ ∫ t, (a t * ℓ t)^2)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hK : ∀ n, Integrable (E (H n)) ν)
    (hV : ∀ n, Integrable (fun t => secPot cM (F n) (τ n) (L n) (J n) t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, E (H n) z ∂ν) +
      (∫ t, secPot cM (F n) (τ n) (L n) (J n) t * (H n t)^2) ≤ 0)
    (hd : ∀ n, 0 < δ n)
    (hD : ∀ n t, A n t - B n t = δ n * H n t)
    (hW : ∀ t, a (t+d) = bubbleWeight t)
    (hRow : ∀ᵐ t ∂volume, (∫ u, groundRow t u) =
      (∫ u, groundRow 0 u) + Real.log (rim (Real.exp t)))
    (hTrial : trialValue cM a ≤ J₀) : False := by
  let M := ∫ t, (a t * ℓ t)^2
  have hMn : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  have hf (n : ℕ) : J₀ - M / 2 ≤ F n := by
    refine le_trans ?_ (hF n)
    change J₀ - M / 2 ≤ J₀ - τ n * M / 2
    linarith [mul_le_of_le_one_left hMn (hτ n).2]
  have hft : Tendsto F atTop (𝓝 J₀) := by
    have h0 := ((ht.mul_const M).div_const 2).const_sub J₀
    rw [zero_mul, zero_div, sub_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hF hFu
  obtain ⟨C, R, _, hb⟩ := secPot_confine c cM (J₀ - M / 2) M
  obtain ⟨φ,h,hφ,hh,hHt,hn,hi,hj,he⟩ := pairExtract
    (C := C) (R := R) (I := Icc (-R) R) measurableSet_Icc (fun _ hx => abs_le.mpr hx)
    hH hN hK hV hT (fun n => .of_forall (hb _ _ _ _ _ _ (hAe n) (hLm n)
      (hA n).integrable_sq (hAn n).le (hAL n).integrable_sq (hM n)
      (hBe n) (hJm n) (hB n).integrable_sq (hBn n).le (hBJ n).integrable_sq (hM' n)
      (hf n) (hτ n).1.le (hτ n).2)) (secPot_limit hft ht hLt hJt)
  obtain ⟨h0,h1⟩ := diffTangent (A := A ∘ φ) (B := B ∘ φ) (L := L ∘ φ) (J := J ∘ φ)
    (H := H ∘ φ) (δ := δ ∘ φ) (fun n => hA _) (fun n => hB _) (fun n => hAL _)
    (fun n => hBJ _) ha haL (fun n => hAe _) (fun n => hBe _) hae
    (hLt.mono fun _ hl => hl.comp hφ.tendsto_atTop)
    (hJt.mono fun _ hl => hl.comp hφ.tendsto_atTop)
    (fun n => hAn _) (fun n => hBn _) (fun n => hEn _) (fun n => hFn _) han
    (fun n => hM _) (fun n => hM' _) (fun n => hH _) (fun n => hN _) hh hHt
    (fun n => hd _) (fun n => hD _)
  exact hn (shifted_mellin_zero_of_bound ha haL hW (shifted_log_anti hae hW) hh hi hj he h0 h1
    (defect_bound ha haL hae hW han hen hRow hTrial) (row_defect cM J₀ hae hW hRow))

end TF085
