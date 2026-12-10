import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Core
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosModelDiagonalQuotientEnvelope

open scoped Classical
open RegularizedModelCoarseSource.GouMainAnalytic

namespace RegularizedModelBound
noncomputable section

def envelope (η T : ℝ) (q : ℕ) : ℝ :=
  288*(1+2*72^2)*120^28*Real.exp 50*(1+1/(2*η))*(q:ℝ)^6*(4+4*T)^32

theorem pointwise {q : ℕ} [NeZero q] {η T : ℝ} {a b s t : ℂ}
    (hq : 3 ≤ q) (hη : 0 < η) (hT : 0 ≤ T)
    (ha : 1/4 ≤ a.re) (ha' : a.re ≤ 3/4) (hb : 1/4 ≤ b.re) (hb' : b.re ≤ 3/4)
    (hai : |a.im| ≤ T+1/8) (hbi : |b.im| ≤ T+1/8)
    (hZ : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 3/2 → |z.im| ≤ 2*T+1/2 →
      ‖R q z‖ ≤ 2*(q:ℝ)*(4+4*T)^2)
    (hH : ‖H q a b‖ ≤ 2*72^2*(q:ℝ)^2*(4+4*T)^2)
    (hB : ∀ a b : ℂ, 1/4 ≤ a.re → a.re ≤ 3/4 → 1/4 ≤ b.re → b.re ≤ 3/4 →
      |a.im| ≤ T+1/8 → |b.im| ≤ T+1/8 →
      ‖B q a b s t‖ ≤ 144*120^28*Real.exp 50*(1+1/(2*η))*(q:ℝ)^3*(4+4*T)^28) :
    ‖numerator q a b s t‖ ≤ envelope η T q := by
  let Y := 4 + 4*T
  let K := (120:ℝ)^28*Real.exp 50*(1+1/(2*η))
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc : ‖((P q).card:ℂ)‖ ≤ (q:ℝ) := by
    rw [Complex.norm_natCast]
    exact_mod_cast RegularizedModelCoarseSource.GouRatioBounds.prim_card_le q
  have hab := abs_add_le a.im b.im
  have hR1 := hZ (a+b) (by rw [Complex.add_re]; linarith)
    (by rw [Complex.add_re]; linarith) (by rw [Complex.add_im]; linarith)
  have hR2 := hZ (2-a-b) (by norm_num; linarith) (by norm_num; linarith)
    (by rw [show 2-a-b = 2-(a+b) by ring]; rw [Complex.sub_im, Complex.add_im, show (2:ℂ).im = 0 by norm_num, zero_sub, abs_neg]; linarith)
  have hB1 := hB a b ha ha' hb hb' hai hbi
  have hB2 := hB (1-b) (1-a) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith) (by simpa using hbi) (by simpa using hai)
  let W := 144*K*(q:ℝ)^3*Y^28
  have eW : 144*120^28*Real.exp 50*(1+1/(2*η))*(q:ℝ)^3*(4+4*T)^28 = W := by
    dsimp [W,K,Y]; ring
  rw [eW] at hB1 hB2
  change ‖H q a b‖ ≤ 2*72^2*(q:ℝ)^2*Y^2 at hH
  change ‖R q (a+b)‖ ≤ 2*(q:ℝ)*Y^2 at hR1
  change ‖R q (2-a-b)‖ ≤ 2*(q:ℝ)*Y^2 at hR2
  have hfirst : (q:ℝ)^5 * Y^30 ≤ (q:ℝ)^6 * Y^32 := by
    gcongr <;> norm_num
  have hcommon : 288*K*((q:ℝ)^5*Y^30) ≤ 288*K*((q:ℝ)^6*Y^32) :=
    mul_le_mul_of_nonneg_left hfirst (by positivity)
  calc
    _ ≤ ‖((P q).card:ℂ)*R q (a+b)*B q a b s t‖ +
        ‖H q a b*R q (2-a-b)*B q (1-b) (1-a) s t‖ := norm_sub_le _ _
    _ ≤ (q:ℝ)*(2*q*Y^2)*W + (2*72^2*(q:ℝ)^2*Y^2)*(2*q*Y^2)*W := by
      simp only [norm_mul]
      gcongr
    _ = 288*K*((q:ℝ)^5*Y^30) + 2*72^2*(288*K*((q:ℝ)^6*Y^32)) := by
      dsimp [W]; ring
    _ ≤ envelope η T q := by
      unfold envelope
      calc
        _ ≤ 288*K*((q:ℝ)^6*Y^32) + 2*72^2*(288*K*((q:ℝ)^6*Y^32)) := by linarith
        _ = _ := by dsimp [K,Y]; ring

end
end RegularizedModelBound
