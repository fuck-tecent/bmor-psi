import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshCore
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshGridDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasPay
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanCRT

/-! Pass from the smoothed dispersion estimate to the bilinear box bound. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

open TDAP.Complete TDAP.Complete.Frame TDAP.Complete.Bias

private theorem ker_vanish {q t : ℕ} {a : ℤ} (z : ℕ) (hq : 1 ≤ q)
    (ha : q.Coprime a.natAbs) (ht : ¬ t.Coprime q) : ker z a q t = 0 := by
  rw [ker, Mean.hit_eq_atom hq ha]
  simp [low, proj, atom, ht]

theorem kernel_mul {x Q : ℕ} (hQ : 1 ≤ Q) (c b : ℕ) (a : ℤ) (r : ℝ) (l n : ℕ) :
    kernel x Q c b a r (l*n) = Bias.row Q c b n (Z x) a (L x ^ 10000) r l := by
  unfold kernel Bias.row
  have h : Bias.active Q c b n a ⊆ mods a c b Q (2*Q) := by
    intro q h
    obtain ⟨hq,_,hc,ha⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,hQ.trans (mem_Icc.mp hq).1,ha,hc⟩
  symm
  apply sum_subset h
  intro q hq hn
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mem_filter.mp hq
  have ht : ¬ (l*n).Coprime q :=
    fun e => hn (mem_filter.mpr ⟨h₀,e.coprime_mul_left,h₃,h₂⟩)
  rw [ker_vanish _ h₁ h₂ ht, mul_zero]

theorem bi_pay : ∀ᶠ x : ℕ in atTop, ∀ {Q c b : ℕ} {a : ℤ}, Basic x a c b →
    Near x Q → ∀ {r : ℝ}, r ≤ 2 → BiPay x (cop a c) (kernel x Q c b a r) := by
  filter_upwards [smooth_sum, tau_small, tendsto_L.eventually_ge_atTop 100] with x h ht hl
  intro Q c b a p hn r hr M N hB A I β α hA hβ hI hα
  have hw : 1 ≤ L x ^ 10000 := one_le_pow₀ (by linarith)
  have hp : L x ^ 10000 ≤ P x := le_self_pow₀ hw (by decide : (11:ℕ) ≠ 0)
  have hh : Pad x M N Q c b a := ⟨hB,hn,p,hl,ht⟩
  have hs : ∀ n ∈ A, Frame.Short N c a n :=
    fun n h' => ⟨(hA n h').1,(hA n h').2.1,(hA n h').2.2⟩
  simp_rw [kernel_mul (hn.bounds p.hx).1]
  exact h hh hs hβ hI hα hw hp hr


end TDAP.Mesh
end
