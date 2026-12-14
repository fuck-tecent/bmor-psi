import Conjectures.Tfc.Tf081.MomentBridge
import Conjectures.Tfc.Tf086SmoothTests

open MeasureTheory Real Filter Topology Tf086LocalProof.TF086compact Tf086LocalProof.DotSpherical
namespace TF081
noncomputable section

lemma ddLimit (b : Bool) {k t e δ : ℕ → ℝ} {x y H : ℕ → ℝ → ℝ} {s z h : ℝ}
    (hk : ∀ n, 1/2≤k n) (hk' : ∀ n,k n≤2) (he : ∀ n, 0<e n) (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hx : ∀ n, 0<x n s) (hy : ∀ n, 0<y n s) (hz : 0<z)
    (hx0 : Tendsto (fun n=>x n s) atTop (𝓝 z)) (hy0 : Tendsto (fun n=>y n s) atTop (𝓝 z))
    (hh : Tendsto (fun n=>H n s) atTop (𝓝 h))
    (hd : ∀ n, H n s=exp (k n*e n^2*s/2)*(rootRad s*(x n s-y n s))/δ n) :
    Tendsto (fun n => DD b (e n) (t n) (δ n) (x n) (y n) s) atTop
      (𝓝 (rootRad s*endGrad b z*h)) := by
  choose w hw heq using fun n => bridge b (hx n) (hy n) (hd n)
  have hw' : Tendsto w atTop (𝓝 z) := by
    have h1 := hx0.min hy0
    have h2 := hx0.max hy0
    rw [min_self] at h1
    rw [max_self] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => (hw n).1) (fun n => (hw n).2)
  have h1 := gradLimit b he he0 ht0 (fun n => (lt_min (hx n) (hy n)).trans_le (hw n).1) hz hw'
  have hke : Tendsto (fun n => k n*e n^2) atTop (𝓝 0) := by
    have hu := (he0.pow 2).const_mul 2
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => mul_nonneg (by linarith [hk n]) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right (hk' n) (sq_nonneg _))
  have h2 := (((hke.neg.mul_const s).div_const 2).rexp).const_mul (rootRad s)
  simp only [neg_zero,zero_mul,zero_div,
    Real.exp_zero,mul_one] at h2
  exact ((h2.mul h1).mul hh).congr (fun n => (heq n).symm)

def dtan (b : Bool) (h : ℝ → ℝ) (s : ℝ) :=
  rootRad s*endGrad b (trialProfile (exp s))*h s

lemma dtan_int (b : Bool) {h : ℝ → ℝ} (hh : MemLp h 2 volume) :
    Integrable (dtan b h) volume := by
  have h0 := trialBubble_mellin
  obtain ⟨ha,hl,_⟩ := h0
  cases b
  · have eq : dtan false h = fun s => 2*(ampl trialProfile s*h s) := by
      funext s
      simp only [dtan,endGrad,Bool.false_eq_true,ite_false,ampl,rootRad]
      ring
    rw [eq]
    exact (ha.integrable_mul hh).const_mul _
  · have eq : dtan true h = fun s =>
        2*(ampl trialProfile s*logs trialProfile s*h s)+ampl trialProfile s*h s := by
      funext s
      simp only [dtan,endGrad,ite_true,ampl,rootRad,logs]
      ring
    rw [eq]
    exact ((hl.integrable_mul hh).const_mul _).add (ha.integrable_mul hh)

lemma dtan_out {h : ℝ → ℝ} (hd : ∀ b, (∫ s,dtan b h s)=0) :
    (∫ s, ampl trialProfile s*h s)=0 ∧
    (∫ s, ampl trialProfile s*(2*logs trialProfile s+1)*h s)=0 := by
  constructor
  · have eq : dtan false h = fun s => 2*(ampl trialProfile s*h s) := by
      funext s
      simp only [dtan,endGrad,Bool.false_eq_true,ite_false,ampl,rootRad]
      ring
    have hv := hd false
    rw [eq,integral_const_mul] at hv
    linarith
  · rw [← hd true]
    apply integral_congr_ae
    filter_upwards with s
    simp only [dtan,endGrad,ite_true,ampl,rootRad,logs]
    ring

end
end TF081
