import Conjectures.Tfc.Tf052.Test
import Conjectures.Tfc.Tf052.Prior45Tangent

open TfcTf000 Tf051Proof Filter Topology
namespace TF52

theorem coefficients {N : ℕ} {p : ℝ} {t : ℕ → ℝ} {f g : ℕ → Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (tt : Tendsto t atTop (𝓝 0))
    (ts : Tendsto (fun i => massL2 (f i-g i)) atTop (𝓝 0)) (K : ℝ) :
    let D := TF45.lam N (2/p)*(2/p-1)
    (∀ᶠ i in atTop, 0 ≤ coeff p (t i) K (f i) (g i) ∧ D/2 ≤ strength p (t i) K (f i) (g i)) ∧
    Tendsto (fun i => strength p (t i) K (f i) (g i)) atTop (𝓝 D) ∧
    Tendsto (fun i => liftB N p (t i)) atTop (𝓝 (-TF45.lam N (2/p))) := by
  intro D
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp' := zero_lt_one.trans hp
  have hd : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))
  have hm : 0 < 2/p-1 := sub_pos.mpr ((one_lt_div hp').mpr hu)
  have hD : 0 < D := by unfold D TF45.lam; positivity
  let A := (2/(N:ℝ))/(2-2/p)
  have hA : 0 < A := by unfold A; positivity
  have ta : Tendsto (fun i => liftA N p (t i)) atTop (𝓝 A) := by
    simpa only [liftA,A,zero_add] using (tt.add_const (2/(N:ℝ))).div_const (2-2/p)
  have tc : Tendsto (fun i => coeff p (t i) K (f i) (g i)) atTop (𝓝 A) := by
    simpa only [coeff,zero_div,sub_zero,one_mul,zero_mul] using
      (((tendsto_const_nhds (x:=(1:ℝ))).sub (ts.div_const 4)).mul ta).sub (tt.mul_const K)
  have th : Tendsto (fun i => strength p (t i) K (f i) (g i)) atTop (𝓝 D) := by
    have eq : A*(2/p)*(2/p-1)/2 = D := by
      unfold A D TF45.lam
      field_simp
    rw [← eq]
    exact ((tc.mul_const (2/p)).mul_const (2/p-1)).div_const 2
  refine ⟨?_,th,?_⟩
  · filter_upwards [tc.eventually (lt_mem_nhds hA),
      th.eventually (lt_mem_nhds (show D/2 < D by linarith))] with i hi hj using ⟨hi.le,hj.le⟩
  · have eq : 1/(N:ℝ)-A = -TF45.lam N (2/p) := by
      unfold A TF45.lam
      field_simp
      ring
    rw [← eq]
    exact (tendsto_const_nhds (x:=1/(N:ℝ))).sub ta

end TF52
