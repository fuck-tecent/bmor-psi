import Conjectures.Goldbach.PcSphericalMeanSquare.Refined
import Conjectures.Goldbach.PcSphericalMeanSquare.Bilateral

namespace SphMS.SpherePC
noncomputable section
open Finset Real CarryGap

namespace Cfg
variable {h : ℕ} (a : Cfg h) (t : Tune)
variable {A C : Finset (Fin h)}

theorem raw_test (hc : a.cutoff = t.T) (hd : t.early a.b a.d h)
    {F} (hf : t.Normal a.b h F) (σ) {U : Finset (Fin h)}
    (hU : U ⊆ a.J) (hu : Uᶜ.card ≤ h/50000) {g} (hg : a.mdl.fixed U g) :
    a.mdl.test (a.both σ F) g ≤ exp (-t.κ*h) := by
  let r := t.norm h
  have hr : 0 < r := exp_pos _
  let G := fun z => g z / r^2
  have hG : a.mdl.fixed U G := by
    intro i hi z hz u hu
    simp only [G,hg i hi z hz u hu]
  have he : a.mdl.test (a.both σ F) g = r^4 *
      a.mdl.test (a.both σ (fun x => F x / r)) G := by
    rw [Model.test,Model.test,← av_mul]
    congr 1
    funext z
    dsimp only [both,G]
    field_simp
    <;> ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (a.refined t hc hd hf σ hU hu hG)
    (pow_nonneg hr.le _)).trans ?_
  dsimp only [r,Tune.norm]
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  nlinarith [mul_nonneg t.pos.le (Nat.cast_nonneg (α:=ℝ) h)]

theorem smooth_low (hc : a.cutoff = t.T) (hd : t.early a.b a.d h)
    (hj : C ⊆ a.J) (hC : Cᶜ.card ≤ h/80000)
    (k : Gate A) (ha : Disjoint A C)
    {F} (hf : t.Normal a.b h F) (σ) :
    a.mdl.low C (h/t.k^2) (exp (-t.κ*h)) (a.mdl.smooth k (a.both σ F)) := by
  intro U hU hcard g hg
  refine (a.mdl.smooth_test k _ _).trans (a.raw_test t hc hd hf σ (hU.trans hj) ?_
    (a.mdl.smooth_fixed _ (ha.mono_right hU) hg))
  rw [card_compl,Fintype.card_fin] at hC ⊢
  have h1 : h / t.k^2 ≤ h/200000 := Nat.div_le_div_left
    (by nlinarith [t.big] : 200000 ≤ t.k^2) (by decide)
  omega

def pace := speed (Params.fee a.b a.K t.T) t.k t.κ

theorem pace_pos : 0 < a.pace t := speed_pos _ t.kp t.pos

theorem walked (hc : a.cutoff = t.T) (hd : t.early a.b a.d h)
    (hh : 2*t.k^2 ≤ h) (hj : C ⊆ a.J) (hC : Cᶜ.card ≤ h/80000)
    (k : Gate A) (ha : Disjoint A C)
    {F} (hf : t.Normal a.b h F) (σ) :
    let f := a.mdl.smooth k (a.both σ F)
    a.mdl.energy (a.mdl.walk C.toList.reverse f) ≤
      exp (-a.pace t * (a.p*h)) * (a.mdl.energy f + 1) := by
  intro f
  let b := Params.fee a.b a.K t.T
  let q := exp (-2 * rate b * a.p)
  have hp := a.hp
  have hq : q ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (rate_pos b).le) hp.le)
  let l := C.toList.reverse
  have he : l.toFinset = C := by simp [l]
  have hn : l.length ≤ h := by simpa [l] using card_le_univ C
  have hq' (i) (_ : i ∈ l) : a.mdl.q i = q := by
    change exp (-2 * rate (Params.fee a.b a.K a.cutoff) * a.p) = q
    rw [hc]
  have hlow := a.smooth_low t hc hd hj hC k ha hf σ
  rw [← he] at hlow
  have ht := a.mdl.tensor (l := l) (fun i hi => hj (by simpa [l] using hi))
    (List.nodup_reverse.mpr C.nodup_toList) (inv_pos.mpr (Nat.cast_pos.mpr t.kp)) t.inv_le (exp_pos _).le hq
    (exp_pos _).le hq' hlow
  rw [mul_add,mul_one]
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (high_decay t.kp hh a.hp) (a.mdl.energy_nn _)) ?_)
  exact low_decay t.kp t.pos t.fit hn (a.hq.trans (by norm_num))

end Cfg
end
end SphMS.SpherePC
