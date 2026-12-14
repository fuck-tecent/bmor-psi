import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Regime
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Separation
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Order

/-!
# Two applications of the inverse estimate

The constant is independent of both the progression and the aspect ratio.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

lemma minor_quad (hr : Regime f D X Y Q) (hf : f.ready W) (ht : ¬ major Q X t) :
    ‖quad f X Y t‖ ≤ weylC/(Real.log X)^5 := by
  have h₀ : 0 < f.scaleFactor := by have := hf.1;unfold Profile.scaleFactor; positivity
  have h₁ : 0 < Real.log X := by linarith [hr.log_big]
  have e := quad_weyl (f:=f) (t:=t) hr.ypos hr.height hr.yx hr.largeness.1
    hr.largeness.2 hr.ln (fun hh => ht (promote_major h₀ hr.dpos hr.ypos hr.aspect
      hr.subarc hr.spread hh))
  rwa [show (10:ℕ) = 5 * 2 by decide,pow_mul,Real.sqrt_sq (by positivity)] at e

lemma remote_quad (hr : Regime f D X Y Q) (hf : f.ready W) (hw : 81^16 ≤ W)
    (hn : 0 < n) (hc : f.m.Coprime n) (hr₀ : r ∈ tors K f.m) (hb : b ∈ tors K n)
    (hb' : b ≠ 0) (hq : r+b ∈ centers K Q) (hh : near Q X h) :
    ‖quad f X Y (r+b+h)‖ ≤ weylC/decay (addOrderOf b) := by
  obtain ⟨ha,hd,he⟩ := remote_order hf (by omega) hn hc hr₀ hb hb' hq
  obtain ⟨hs,hj,hk⟩ := decay_scale (hw.trans ha.le)
  have h₁ : ¬ major (addOrderOf b - 1) (Y*Y) (f.scaleFactor • (r+b+h)) :=
    separated hr.ypos hr.yx hr.qpos hr.sf hr.sep (by rw [he];omega) (by rwa [he])
      hh (by rw [he];omega)
  have h₂ : (addOrderOf b : ℝ) ≤ (Q:ℝ) := by exact_mod_cast hd
  have h₃ := quad_weyl hr.ypos hr.height hr.yx hs
    (hj.trans (by linarith [hr.small])) hk h₁
  rwa [Real.sqrt_sq (by unfold decay;positivity)] at h₃

end SLEis
end
