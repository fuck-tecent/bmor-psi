import Conjectures.Tfc.Tf081.SmallTangentFatou
import Conjectures.Tfc.Tf081.SmallTangentMoment

/- Two-profile counterpart of the tangent step of Tf086SmoothTests/Upstream/Compactness
   (Goldbach Proofs, kamyururi and mili-ux, Apache-2.0). -/
namespace TF085
open MeasureTheory Filter Topology

private lemma parallelogram {A B : ℝ → ℝ} (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) :
    (∫ t, (A t+B t)^2)+(∫ t, (A t-B t)^2) =
    2*((∫ t, (A t)^2)+(∫ t, (B t)^2)) := by
  have hi : Integrable (fun t => (A t+B t)^2) volume := (hA.add hB).integrable_sq
  have hj : Integrable (fun t => (A t-B t)^2) volume := (hA.sub hB).integrable_sq
  rw [← integral_add hi hj,← integral_add hA.integrable_sq hB.integrable_sq,
      ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => by ring)

private lemma doubled {a : ℝ → ℝ} : (∫ t, (a t + a t)^2) = 4*(∫ t, (a t)^2) := by
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t => by ring)

set_option maxHeartbeats 550000 in
theorem diffTangent {A B L J H : ℕ → ℝ → ℝ} {a ℓ h : ℝ → ℝ} {c : ℝ} {δ : ℕ → ℝ}
    (hA : ∀ n, MemLp (A n) 2 volume)
    (hB : ∀ n, MemLp (B n) 2 volume)
    (hAL : ∀ n, MemLp (fun t => A n t * L n t) 2 volume)
    (hBJ : ∀ n, MemLp (fun t => B n t * J n t) 2 volume)
    (ha : MemLp a 2 volume) (haL : MemLp (fun t => a t * ℓ t) 2 volume)
    (hAe : ∀ n t, A n t = Real.exp (c + 3/2*t + L n t))
    (hBe : ∀ n t, B n t = Real.exp (c + 3/2*t + J n t))
    (hae : ∀ t, a t = Real.exp (c + 3/2*t + ℓ t))
    (hLt : ∀ᵐ t ∂volume, Tendsto (fun n => L n t) atTop (𝓝 (ℓ t)))
    (hJt : ∀ᵐ t ∂volume, Tendsto (fun n => J n t) atTop (𝓝 (ℓ t)))
    (hAn : ∀ n, (∫ t, (A n t)^2) = 1)
    (hBn : ∀ n, (∫ t, (B n t)^2) = 1)
    (hEn : ∀ n, (∫ t, (A n t)^2 * L n t) = 0)
    (hFn : ∀ n, (∫ t, (B n t)^2 * J n t) = 0)
    (han : (∫ t, (a t)^2) = 1)
    (hM : ∀ n, (∫ t, (A n t * L n t)^2) ≤ ∫ t, (a t * ℓ t)^2)
    (hM' : ∀ n, (∫ t, (B n t * J n t)^2) ≤ ∫ t, (a t * ℓ t)^2)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hh : MemLp h 2 volume)
    (hHt : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t)))
    (hd : ∀ n, 0 < δ n)
    (hD : ∀ n t, A n t - B n t = δ n * H n t) :
    (∫ t, a t * h t) = 0 ∧ (∫ t, a t * (2 * ℓ t + 1) * h t) = 0 := by
  have L1 n := secant_moments (hd n) (hA n) (hB n) (hH n) (hAL n) (hBJ n)
    (hAn n) (hBn n) (hEn n) (hFn n) (hN n) (hD n) (fun t => c+3/2*t) (hAe n) (hBe n)
  have hat : ∀ᵐ t ∂volume, Tendsto (fun n => A n t) atTop (𝓝 (a t)) := by
    filter_upwards [hLt] with t ht
    simp only [hAe,hae]
    exact (ht.const_add _).rexp
  have hbt : ∀ᵐ t ∂volume, Tendsto (fun n => B n t) atTop (𝓝 (a t)) := by
    filter_upwards [hJt] with t ht
    simp only [hBe,hae]
    exact (ht.const_add _).rexp
  have hsum : ∀ᵐ t ∂volume, Tendsto (fun n => A n t+B n t) atTop (𝓝 (a t+a t)) := by
    filter_upwards [hat,hbt] with t ht ht' using ht.add ht'
  have loss n : (∫ t, (A n t+B n t)^2)+(δ n)^2 ≤ ∫ t, (a t+a t)^2 := by
    have h := parallelogram (hA n) (hB n)
    simp only [hD,mul_pow,integral_const_mul,hN,hAn,hBn] at h
    rw [doubled,han]
    linarith
  have hm : (∫ t, h t*(a t+a t)) = 0 := by
    exact pay_tangent (U := fun n t => A n t+B n t) (V := fun n t => A n t+B n t)
      (u := fun t => a t+a t) (v := fun t => a t+a t) (fun n => (hA n).add (hB n)) (fun n => (hA n).add (hB n)) hH
      (ha.add ha) (ha.add ha) hh hsum hsum hHt loss
      (fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (loss n)) hN
      (fun n => by rw [(L1 n).1,abs_zero];exact (hd n).le)
  have ht : (∫ t, h t*(a t*ℓ t+a t*ℓ t)) = 0 := by
    refine pay_tangent (U := fun n t => A n t+B n t)
      (V := fun n t => A n t*L n t+B n t*J n t)
      (u := fun t => a t+a t) (v := fun t => a t*ℓ t+a t*ℓ t)
      (fun n => (hA n).add (hB n)) (fun n => (hAL n).add (hBJ n)) hH
      (ha.add ha) (haL.add haL) hh hsum ?_ hHt loss ?_ hN (fun n => (L1 n).2)
    · filter_upwards [hat,hbt,hLt,hJt] with t a' b' l' j' using
        (a'.mul l').add (b'.mul j')
    intro n
    rw [doubled (a := fun t => a t*ℓ t)]
    have hpos : 0 ≤ (∫ t, (A n t*L n t-B n t*J n t)^2) :=
      integral_nonneg fun _ => sq_nonneg _
    linarith only [parallelogram (hAL n) (hBJ n),hpos,hM n,hM' n]
  have hm' : (∫ t, a t*h t) = 0 := by
    have he (t) : h t * (a t+a t) = 2*(a t*h t) := by ring
    simp only [he,integral_const_mul] at hm
    linarith
  refine ⟨hm',?_⟩
  have he (t) : a t*(2*ℓ t+1)*h t = h t*(a t*ℓ t+a t*ℓ t)+a t*h t := by ring
  have hi : Integrable (fun t => h t*(a t*ℓ t+a t*ℓ t)) volume := hh.integrable_mul (haL.add haL)
  have hj : Integrable (fun t => a t*h t) volume := ha.integrable_mul hh
  simp only [he,integral_add hi hj,ht,hm',zero_add]

end TF085
