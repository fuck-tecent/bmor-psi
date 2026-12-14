import Conjectures.Tfc.Tf022Part01.PowerMomentStrong
open Filter TfcTf000 Topology MeasureTheory
namespace CriticalScale
theorem no_loss {a B e : ℝ} (ha : 0<a) (hB : 0<B) (he : e≤B)
    {M δ U m L S : ℕ → ℝ} (hMt : Tendsto M atTop atTop) (hd : ∀ n, 0≤δ n)
    (hlo : ∀ᶠ n in atTop, L n ≤ m n) (hL : Tendsto L atTop (𝓝 B))
    (hU : ∀ n, 0≤U n ∧ U n≤S n) (hS : Tendsto S atTop (𝓝 e))
    (hm : ∀ n, m n=(M n)^(-a*δ n)*U n) :
    e=B ∧ Tendsto m atTop (𝓝 B) ∧ Tendsto (fun n => δ n*Real.log (M n)) atTop (𝓝 0) := by
  let k := fun n => (M n)^(-a*δ n)
  have hk : ∀ᶠ n in atTop, 0≤k n ∧ k n≤1 := (hMt.eventually_ge_atTop 1).mono fun n h =>
    ⟨Real.rpow_nonneg (zero_le_one.trans h) _,Real.rpow_le_one_of_one_le_of_nonpos h (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (hd n))⟩
  have hms : ∀ᶠ n in atTop, m n≤S n := hk.mono fun n h => by
    rw [hm n]; exact (mul_le_of_le_one_left (hU n).1 h.2).trans (hU n).2
  have heq := le_antisymm he (le_of_tendsto_of_tendsto hL hS (hlo.and hms |>.mono fun _ h => h.1.trans h.2))
  subst e
  have hml := tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hS hlo hms
  have hk₁ : Tendsto k atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n => L n/S n) (h:=fun _ => (1:ℝ))
    · simpa only [Pi.div_def,div_self hB.ne'] using hL.div hS hB.ne'
    · exact tendsto_const_nhds
    · filter_upwards [hk,hlo,hS.eventually (lt_mem_nhds hB)] with n h₁ h₂ h₃
      exact (div_le_iff₀ h₃).2 (h₂.trans ((hm n).le.trans (mul_le_mul_of_nonneg_left (hU n).2 h₁.1)))
    · exact hk.mono fun _ h => h.2
  have ht := (hk₁.log one_ne_zero).div_const (-a)
  refine ⟨rfl,hml,?_⟩
  apply (show Tendsto (fun n => Real.log (k n)/(-a)) atTop (𝓝 0) by simpa using ht).congr'
  filter_upwards [hMt.eventually_gt_atTop 0] with n h
  rw [show Real.log (k n)=(-a*δ n)*Real.log (M n) from Real.log_rpow h _]
  field_simp
end CriticalScale
