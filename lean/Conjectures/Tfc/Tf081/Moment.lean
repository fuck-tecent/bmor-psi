import Conjectures.Tfc.Tf081.MomentLimit
import Conjectures.Tfc.Tf081.MomentPass
import Conjectures.Tfc.Tf081.MomentDV

/- Transfer of the two moving constraints. We use the TF086 Mellin
normalization and pay the two-power difference with its Euler secant. -/
open MeasureTheory Real Filter Topology Tf086LocalProof.TF086compact Tf086LocalProof.DotSpherical
namespace TF081

set_option maxHeartbeats 700000 in
theorem moments {k t e δ : ℕ → ℝ} {x y H : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {C L : ℝ}
    (hk : ∀ n, 1/2≤k n) (hk' : ∀ n,k n≤2)
    (ht : ∀ n, 0<t n) (ht' : ∀ n, t n≤1/100) (he : ∀ n, 0<e n) (he' : ∀ n, e n≤t n/256)
    (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hc : 0 ≤ C) (hx : ∀ n, MM (e n) (t n) C (x n)) (hy : ∀ n, MM (e n) (t n) C (y n))
    (hs : ∀ n s, s ≤ -2/3*log (max (x n s) (y n s)) + 1)
    (hx0 : ∀ᵐ s ∂volume, Tendsto (fun n => x n s) atTop (𝓝 (trialProfile (exp s))))
    (hy0 : ∀ᵐ s ∂volume, Tendsto (fun n => y n s) atTop (𝓝 (trialProfile (exp s))))
    (hd : ∀ n s, H n s=exp (k n*e n^2*s/2)*(rootRad s*(x n s-y n s))/δ n)
    (hi : ∀ n, MemLp (H n) 2 volume) (hn : ∀ n, (∫ s,(H n s)^2)=1)
    (hp : ∀ n, Integrable (paid (k n) (e n) (t n) (x n) (y n) (H n)) volume ∧
      (∫ s,paid (k n) (e n) (t n) (x n) (y n) (H n) s) ≤ 1+L*(e n)^2)
    (hi' : MemLp h 2 volume) (hn' : (∫ s,(h s)^2)=1)
    (hh : ∀ᵐ s ∂volume, Tendsto (fun n => H n s) atTop (𝓝 (h s))) :
    (∫ s, ampl trialProfile s*h s)=0 ∧
    (∫ s, ampl trialProfile s*(2*logs trialProfile s+1)*h s)=0 := by
  obtain ⟨vi,hv⟩ := dvInt (k:=k) (x:=x) (y:=y) (C:=L) ht he he' ht0 he0 hi hn
    (fun n => (hp n).1) (fun n => (hp n).2)
  have h1 n := (hx n).fee_int (he n) (ht n) (by linarith [ht' n]) hc
  have h2 n := (hy n).fee_int (he n) (ht n) (by linarith [ht' n]) hc
  have hz (s : ℝ) : 0<trialProfile (exp s) := bubbleProfile_pos trialC_pos trialR_pos _
  apply dtan_out
  intro b
  refine pass (U := fun n => DU (e n) (t n) (x n) (y n))
    (D:=fun n => DD b (e n) (t n) (δ n) (x n) (y n)) (v:=fun s => 800*(h s)^2)
    (C:=400*((2+2*C)+(2+2*C))) ?_ vi
    (fun n => (DD_int b (hx n) (hy n) (δ n)).1) (hi'.integrable_sq.const_mul _)
    (dtan_int b hi') ?_ ?_ (fun n => (DD_int b (hx n) (hy n) (δ n)).2)
    (fun n s => bridge_bound b (hk n) (hk' n) (ht n) (ht' n) (he n) (he' n) ((hx n).1 s) ((hy n).1 s)
      (hs n s) (hd n s)) ?_ ?_ ?_
  · exact fun n => (((h1 n).1).add (h2 n).1).const_mul _
  · intro n
    unfold DU
    rw [integral_const_mul,integral_add (h1 n).1 (h2 n).1]
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 n).2 (h2 n).2) (by norm_num)
  · rw [integral_const_mul,hn',mul_one]
    exact hv
  · intro n s
    have hx' := fee_nonneg (he n) (ht n) (by linarith [ht' n]) ((hx n).1 s)
    have hy' := fee_nonneg (he n) (ht n) (by linarith [ht' n]) ((hy n).1 s)
    unfold DU rad
    positivity
  · filter_upwards [hh] with s hh'
    exact dvLimit s hk hk' ht ht' he he' ht0 he0 (fun n => (hx n).1 s)
      (fun n => (hy n).1 s) (fun n => hs n s) hh'
  · filter_upwards [hx0,hy0,hh] with s hx' hy' hh'
    exact ddLimit b hk hk' he ht0 he0 (fun n => (hx n).1 s) (fun n => (hy n).1 s) (hz s)
      hx' hy' hh' (fun n => hd n s)

end TF081
