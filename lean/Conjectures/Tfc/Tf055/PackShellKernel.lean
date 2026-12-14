import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf042.Variation
import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf055.PackShellNear

-- Conjectures.Tfc.Tf055.ELCore
section UnitConjecturesTfcTf055ELCore
noncomputable section
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
open Dot042 hiding entropy
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

theorem coeff (N : ℕ) (hp : 1 < p) (t : ℝ) :
    t + 2*liftB N p t = -(2/p)*liftA N p t := by
  have pos : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans hp)).mpr (by linarith))
  have eq : liftA N p t * (2-2/p) = t + 2/(N:ℝ) := div_mul_cancel₀ _ pos.ne'
  unfold liftB
  rw [div_eq_mul_inv 1]
  rw [div_eq_mul_inv 2 (N:ℝ)] at eq
  linarith only [eq]

theorem compareAbs (hn : 1 ≤ N) (hp : 1 < p) (hf : Champion p t f)
    (hh : Domain (2/p) h) (ha : 0 < massL2 h) (hb : 0 < localLq (2/p) h)
    (he : Proper t |h|) :
    criticalForm h - t*entropy |h| ≤ massL2 h *
      (J t f + (liftA N p t * Real.log (localLq (2/p) h) + liftB N p t * Real.log (massL2 h))) := by
  have hp0 := zero_lt_one.trans hp
  have hm : 0 < 2/p := by positivity
  have hu : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hpow : localLq (2/p) |h| = localLq (2/p) h := by simp [localLq,absPow]
  have hr : Raw p |h| :=
    ⟨Eventually.of_forall fun x=>abs_nonneg (h x),hh.abs.lm,hh.abs.l2,
      hpow.symm ▸ hb,(mass_abs h).symm ▸ ha,hh.abs.near⟩
  have hi := hf.win _ hr he
  rw [objective,J,hpow,mass_abs] at hi
  rw [mul_comm (massL2 h),← div_le_iff₀ ha]
  have hc := div_le_div_of_nonneg_right
    (sub_le_sub (energy_abs hn hm hu hh) (le_refl (t*entropy |h|))) ha.le
  linarith only [hi,hc]

theorem eulerCore (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (_ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h)
    (hpr : ∀ s, Proper t |perturb f h s|)
    (hed : HasDerivAt (fun s => entropy |perturb f h s|)
      (2 * (∫ x, f x*Real.log (f x)*h x) + dot f h) 0) :
    mixed f h = (J t f - (2/p)*liftA N p t / 2)*dot f h +
      (2/p)*liftA N p t / 2*testPair (2/p) f h + t*(∫ x, f x*Real.log (f x)*h x) := by
  have hn1 : 1 ≤ N := by omega
  have hp0 := zero_lt_one.trans hp
  have hm : 1 < 2/p := (one_lt_div hp0).mpr hu
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have h0 : perturb f h 0 = f := by ext x; simp [perturb,P2Mass.amplitude]
  let A := fun s => massL2 (perturb f h s)
  let B := fun s => localLq (2/p) (perturb f h s)
  let E := fun s => criticalForm (perturb f h s)
  let D := fun s => entropy |perturb f h s|
  have ha : A 0 = 1 := by unfold A; rw [h0,hf.unit]
  have hb : B 0 = 1 := by unfold B; rw [h0,hf.mass]
  have he : E 0 = criticalForm f := by unfold E; rw [h0]
  have hd : D 0 = entropy f := by simp [D,h0,entropy,ent]
  have hA : HasDerivAt A (2*dot f h) 0 := mass_deriv hf.l2 hh.l2
  have hB : HasDerivAt B (2/p*testPair (2/p) f h) 0 := power_variation hm df hh hf.nn
  have hE : HasDerivAt E (2*mixed f h) 0 := energy_deriv hn1 (zero_lt_one.trans hm) hm' df hh
  have ap : 0 < A 0 := ha.symm ▸ zero_lt_one
  have bp : 0 < B 0 := hb.symm ▸ zero_lt_one
  let L := fun s => E s - t*D s - A s*
    (J t f + (liftA N p t*Real.log (B s) + liftB N p t*Real.log (A s)))
  have hmax : IsLocalMax L 0 := by
    have hl : L 0 = 0 := by simp [L,ha,hb,he,hd,J]
    filter_upwards [hA.continuousAt.eventually (lt_mem_nhds ap),
      hB.continuousAt.eventually (lt_mem_nhds bp)] with s hs hs'
    rw [hl]
    exact sub_nonpos.mpr (compareAbs hn1 hp hf (df.add (hh.scale s)) hs hs' (hpr s))
  have hq := (hE.sub (hed.const_mul t)).sub (hA.mul
    ((((hB.log bp.ne').const_mul (liftA N p t)).add
       ((hA.log ap.ne').const_mul (liftB N p t))).const_add (J t f)))
  have hz := hmax.hasDerivAt_eq_zero hq
  simp only [Pi.add_apply,ha,hb,Real.log_one,mul_zero,add_zero,div_one,one_mul] at hz
  linarith only [hz,congrArg (fun r=>r*dot f h) (coeff N hp t)]
end TF55
end
end UnitConjecturesTfcTf055ELCore

-- Conjectures.Tfc.Tf055.EntropyDerivative
section UnitConjecturesTfcTf055EntropyDerivative
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.CriticalProfile Tf051Proof
open Dot042 (Domain perturb dot)
namespace TF55

variable {N : ℕ} {m B : ℝ} {f h : Profile N}

theorem entDeriv (x : ℝ) :
    HasDerivAt (fun y => ent |y|) (2*(x*Real.log x)+x) x := by
  have he : (fun y => ent |y|) = ent := by
    funext y
    simp only [ent,sq_abs,Real.log_abs]
  rw [he]
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp [ent,smul_eq_mul]
    have h : Tendsto (fun y : ℝ => y*Real.log y) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := 0)).tendsto
    apply (h.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change y * Real.log y = y⁻¹*(y^2*Real.log y)
    have hy' : y ≠ 0 := hy
    field_simp
  · have hd := ((hasDerivAt_id' x).pow 2).mul (Real.hasDerivAt_log hx)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
    rw [show 2*(x*Real.log x)+x = 2*x*Real.log x+x^2*x⁻¹ by field_simp]
    exact hd

private theorem logBound (hm : 1 < m) (hu : m < 2) {z w R : ℝ}
    (hb : |z| ≤ B) (hz : |z| ≤ R) (hw : |w| ≤ R) :
    |z*Real.log z*w| ≤ R^m/(2-m)+B*R^2 := by
  have hB := (abs_nonneg z).trans hb
  have hr := (abs_nonneg z).trans hz
  have hd := sub_pos.mpr hu
  by_cases hzero : z = 0
  · rw [hzero,zero_mul,zero_mul,abs_zero]
    positivity
  have hp := abs_pos.mpr hzero
  rw [abs_mul,abs_mul,← Real.log_abs z]
  rcases le_total |z| 1 with h|h
  · rw [abs_of_nonpos (Real.log_nonpos hp.le h),← Real.log_inv]
    have he := Real.log_le_rpow_div (inv_nonneg.mpr hp.le) hd
    have haux : |z| * Real.log |z|⁻¹ ≤ R^(m-1)/(2-m) := by
      refine (mul_le_mul_of_nonneg_left he hp.le).trans ?_
      rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← mul_div_assoc,mul_comm |z|,
        ← Real.rpow_add_one hp.ne',show -(2-m)+1=m-1 by ring]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hp.le hz (sub_nonneg.mpr hm.le)) hd.le
    refine (mul_le_mul haux hw (abs_nonneg w) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,←Real.rpow_add_one (hp.trans_le hz).ne',sub_add_cancel]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have hl : Real.log |z| ≤ B := by linarith [Real.log_le_sub_one_of_pos hp]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ R^m/(2-m)))
    rw [mul_comm |z|,sq,←mul_assoc B]
    exact mul_le_mul (mul_le_mul hl hz hp.le hB) hw (abs_nonneg w) (by positivity)

private theorem boundInt (hm : 1 < m) (hf : Domain m f) (hh : Domain m h) (B : ℝ) :
    Integrable (fun x => (|f x|+|h x|)^m/(2-m)+B*(|f x|+|h x|)^2) volume := by
  have hm' := zero_lt_one.trans hm
  have hi := finite_power_integrable hm' (hf.lm.abs.add hh.lm.abs)
  have h2 := (hf.l2.abs.add hh.l2.abs).integrable_sq
  apply ((hi.div_const (2-m)).add (h2.const_mul B)).congr
  filter_upwards with x
  simp only [absPow,Pi.add_apply,Pi.abs_apply,abs_of_nonneg
    (add_nonneg (abs_nonneg (f x)) (abs_nonneg (h x)))]

theorem logProdInt (hm : 1 < m) (hu : m < 2) (hf : Domain m f) (hh : Domain m h)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ B) :
    Integrable (fun x => f x*Real.log (f x)*h x) volume := by
  refine (boundInt hm hf hh B).mono' ((Real.continuous_mul_log.comp_aestronglyMeasurable
    hf.l2.aestronglyMeasurable).mul hh.l2.aestronglyMeasurable) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs]
  exact logBound hm hu hx (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _))


theorem entInt (hm : 1 < m) (hu : m < 2) (hf : Domain m f)
    (hb : ∀ᵐ x ∂volume, |f x| ≤ B) :
    Integrable (fun x => ent |f x|) volume := by
  apply (logProdInt hm hu hf hf hb).congr
  filter_upwards with x
  rw [ent,sq_abs,Real.log_abs]
  ring

theorem entropyVariation {A : ℝ} (hm : 1 < m) (hu : m < 2)
    (hf : Domain m f) (hh : Domain m h)
    (ha : ∀ᵐ x ∂volume, |f x| ≤ A) (hb : ∀ᵐ x ∂volume, |h x| ≤ B) :
    (∀ s, Integrable (fun x => ent |perturb f h s x|) volume) ∧
    Integrable (fun x => f x*Real.log (f x)*h x) volume ∧
    HasDerivAt (fun s => entropy |perturb f h s|)
      (2 * (∫ x, f x*Real.log (f x)*h x) + dot f h) 0 := by
  let F := fun t x => ent |perturb f h t x|
  let D := fun t x => (2*((f x + t*h x)*Real.log (f x + t*h x)) + (f x+t*h x))*h x
  let R := fun x => |f x|+|h x|
  have hi (s : ℝ) : Integrable (F s) volume := by
    refine entInt hm hu (hf.add (hh.scale s)) (B:=A+|s| * B) ?_
    filter_upwards [ha,hb] with x ax bx
    change |f x + s*h x| ≤ A+|s| * B
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add ax (mul_le_mul_of_nonneg_left bx (abs_nonneg s))
  have hp := logProdInt hm hu hf hh ha
  have ih : Integrable (fun x => f x*h x) volume := hf.l2.integrable_mul hh.l2
  have ic : Integrable (fun x => 2*((R x)^m/(2-m)+(A+B)*(R x)^2)+(R x)^2) volume :=
    ((boundInt hm hf hh (A+B)).const_mul 2).add (hf.l2.abs.add hh.l2.abs).integrable_sq
  have id0 : D 0 = fun x => 2*(f x*Real.log (f x)*h x)+f x*h x := by
    funext x
    simp only [D,zero_mul,add_zero]
    ring
  have hd : HasDerivAt (fun t => ∫ x, F t x) (∫ x, D 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
      (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
      (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi 0)
      ?_ ?_ ic ?_).2
    · rw [id0]
      exact ((hp.const_mul 2).add ih).aestronglyMeasurable
    · filter_upwards [ha,hb] with x ax bx
      intro t ht
      have hz : |f x+t*h x| ≤ R x := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht))
      have hw : |h x| ≤ R x := le_add_of_nonneg_left (abs_nonneg _)
      have hl := logBound hm hu (hz.trans (add_le_add ax bx)) hz hw
      dsimp only [D]
      rw [Real.norm_eq_abs,add_mul,mul_assoc 2]
      apply (abs_add_le _ _).trans
      rw [abs_mul 2, abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul (f x + _)]
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num))
        (by rw [sq]; exact mul_le_mul hz hw (abs_nonneg _) ((abs_nonneg _).trans hw))
    · refine Eventually.of_forall fun x t _ => ?_
      have h' := (((hasDerivAt_id' t).mul_const (h x)).const_add (f x))
      rw [one_mul] at h'
      exact (entDeriv _).comp t h'
  rw [id0,integral_add (hp.const_mul 2) ih,integral_const_mul] at hd
  exact ⟨hi,hp,hd⟩

theorem entropyDerivative {p t : ℝ} (hp : 1 < p) (hu : p < 2)
    (hf : Champion p t f) (hh : Domain (2/p) h) (hb : ∀ᵐ x ∂volume, |h x| ≤ B) :
    (∀ s, Proper t |perturb f h s|) ∧
    Integrable (fun x => f x*Real.log (f x)*h x) volume ∧
    HasDerivAt (fun s => entropy |perturb f h s|)
      (2 * (∫ x, f x*Real.log (f x)*h x) + dot f h) 0 := by
  have hp' := zero_lt_one.trans hp
  have hm := (one_lt_div hp').mpr hu
  have hm' : 2/p < 2 := (div_lt_iff₀ hp').mpr (by linarith)
  obtain ⟨g,hg,he⟩ := hf.center
  have hb' : ∀ᵐ x ∂volume, |f x| ≤ g 0 := by
    filter_upwards [he,hf.nn] with x hx hx'
    rw [abs_of_nonneg hx',hx]
    exact hg (mem_Ici.mpr le_rfl) (norm_nonneg x) (norm_nonneg x)
  obtain ⟨hi,hh'⟩ := entropyVariation hm hm' ⟨hf.lm,hf.l2,hf.near⟩ hh hb' hb
  exact ⟨fun s _ => hi s,hh'⟩

end TF55
end UnitConjecturesTfcTf055EntropyDerivative

-- Conjectures.Tfc.Tf055.EL
section UnitConjecturesTfcTf055EL
noncomputable section
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
open Dot042 hiding entropy
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

theorem euler (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Domain (2/p) h)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂volume, |h x| ≤ C) :
    mixed f h = (J t f - (2/p)*liftA N p t / 2)*dot f h +
      (2/p)*liftA N p t / 2*testPair (2/p) f h + t*(∫ x, f x*Real.log (f x)*h x) := by
  obtain ⟨_,hb⟩ := hb
  obtain ⟨hpr,_,hed⟩ := entropyDerivative hp hu hf hh hb
  exact eulerCore hn hp hu ht hf hh hpr hed

end TF55
end
end UnitConjecturesTfcTf055EL

-- Conjectures.Tfc.Tf055.ShellEL
section UnitConjecturesTfcTf055ShellEL
noncomputable section
open MeasureTheory Filter TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 hiding entropy Space
namespace TF55

variable {N : ℕ} {p t m R : ℝ} {f : Profile N}

def shell2 (x : Space N) : ℝ := shell ((2:ℝ)⁻¹ • x)

theorem shell2Bound (x : Space N) : 0 ≤ shell2 x ∧ shell2 x ≤ 1 := shellBound _

theorem shell2Pos (x : Space N) : 0 < shell2 x ↔ 2 < ‖x‖ ∧ ‖x‖ < 4 := by
  rw [shell2,shellPos,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr two_pos)]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem shell2Dom (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) :
    Domain m (shell2 (N:=N)) := domainScale (shellDomain hn hm hu) (inv_pos.mpr two_pos)

theorem shell2Int (hn : 2 ≤ N) : 0 < ∫ x : Space N, shell2 x := by
  unfold shell2
  rw [Measure.integral_comp_inv_smul_of_nonneg volume shell two_pos.le,smul_eq_mul]
  exact mul_pos (by positivity) (shellInt hn)

private theorem mainScale (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hR : 0 < R) {w : Profile N} (hw : Domain (2/p) w)
    (hb : ∀ᵐ x ∂volume, |w x| ≤ 1) :
    let fR := fun x => f (R • x)
    let wR := fun x => w (R • x)
    let L := (2/p)*liftA N p t/2
    mixed fR wR = (J t f-L-Real.log R)*dot fR wR + L*testPair (2/p) fR wR +
      t*(∫ x,fR x*Real.log (fR x)*wR x) := by
  have hp0 := zero_lt_one.trans hp
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have e := mixedScale (by omega) (by positivity) ((div_lt_iff₀ hp0).mpr (by linarith)) df hw hR
  intro fR wR L
  have h1 : testPair (2/p) fR wR = R^(-(N:ℝ))*testPair (2/p) f w :=
    dotScale (fun x => f x^(2/p-1)) w hR
  have h2 : (∫ x,fR x*Real.log (fR x)*wR x) = R^(-(N:ℝ))*(∫ x,f x*Real.log (f x)*w x) :=
    dotScale (fun x => f x*Real.log (f x)) w hR
  have h3 : dot fR wR = R^(-(N:ℝ))*dot f w := dotScale f w hR
  rw [h1,h2,h3]
  refine e.trans ?_
  rw [euler hn hp hu ht hf hw ⟨1,hb⟩]
  unfold L
  ring

theorem shellEL (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hR : 0 < R) :
    let fR := fun x => f (R • x)
    let L := (2/p)*liftA N p t/2
    mixed fR shell2 = (J t f-L-Real.log R)*dot fR shell2 + L*testPair (2/p) fR shell2 +
      t*(∫ x,fR x*Real.log (fR x)*shell2 x) := by
  have hp0 := zero_lt_one.trans hp
  have hw := domainScale (shell2Dom hn ((one_lt_div hp0).mpr hu)
    ((div_lt_iff₀ hp0).mpr (by linarith))) (inv_pos.mpr hR)
  have h := mainScale hn hp hu ht hf hR hw (Eventually.of_forall fun x => by
    rw [abs_of_nonneg (shell2Bound _).1]
    exact (shell2Bound _).2)
  simpa only [inv_smul_smul₀ hR.ne'] using h

private theorem combine (a b c : ℝ) (u w z : Profile N)
    (hu : Integrable (fun x => u x * shell2 x) volume)
    (hw : Integrable (fun x => w x * shell2 x) volume)
    (hz : Integrable (fun x => z x * shell2 x) volume) :
    let F := fun x => (a*u x+b*w x+c*z x)*shell2 x
    Integrable F volume ∧ (∫ x,F x) =
      a*(∫ x,u x*shell2 x)+b*(∫ x,w x*shell2 x)+c*(∫ x,z x*shell2 x) := by
  dsimp only
  simp_rw [add_mul,mul_assoc]
  refine ⟨((hu.const_mul a).add (hw.const_mul b)).add (hz.const_mul c),?_⟩
  rw [integral_add (f:=fun x => a*(u x*shell2 x)+b*(w x*shell2 x))
    ((hu.const_mul a).add (hw.const_mul b)) (hz.const_mul c),
    integral_add (hu.const_mul a) (hw.const_mul b)]
  simp only [integral_const_mul]

theorem shellELInt (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hR : 0 < R) :
    let fR := fun x => f (R • x)
    let L := (2/p)*liftA N p t/2
    let F := fun x => ((J t f - L - Real.log R)*fR x + L*(fR x)^(2/p-1) +
      t*(fR x*Real.log (fR x)))*shell2 x
    Integrable F volume ∧ mixed fR shell2 = ∫ x,F x := by
  intro fR L F
  have hp0 := zero_lt_one.trans hp
  have hm := (one_lt_div hp0).mpr hu
  have hw := domainScale (shell2Dom hn hm ((div_lt_iff₀ hp0).mpr (by linarith))) (inv_pos.mpr hR)
  have hb : ∀ᵐ x : Space N ∂volume, |shell2 (R⁻¹ • x)| ≤ 1 := Eventually.of_forall fun x => by
    rw [abs_of_nonneg (shell2Bound _).1]
    exact (shell2Bound _).2
  have lift (u : Profile N) (hi : Integrable (fun x => u x*shell2 (R⁻¹ • x)) volume) :
      Integrable (fun x => u (R • x)*shell2 x) volume := by
    simpa only [inv_smul_smul₀ hR.ne'] using
      (integrable_comp_smul_iff volume (fun x => u x*shell2 (R⁻¹ • x)) hR.ne').mpr hi
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  obtain ⟨hi,he⟩ := combine (J t f - L - Real.log R) L t fR (fun x => fR x^(2/p-1))
    (fun x => fR x*Real.log (fR x)) (lift f (hf.l2.integrable_mul hw.l2))
    (lift (fun x => f x^(2/p-1)) (test_int hm df hw hf.nn))
    (lift (fun x => f x*Real.log (f x)) (entropyDerivative hp hu hf hw hb).2.1)
  exact ⟨hi,(shellEL hn hp hu ht hf hR).trans he.symm⟩

end TF55
end
end UnitConjecturesTfcTf055ShellEL

-- Conjectures.Tfc.Tf055.ShellKernel
section UnitConjecturesTfcTf055ShellKernel
open MeasureTheory TfcTf000 AlphaZero
open Dot042 hiding Space
namespace TF55
variable {N : ℕ} {m q : ℝ}

private theorem shellCalc {a s u l n A B D F Z : ℝ}
    (hs : 0 < s) (hu : 0 < u) (ha : 0 ≤ a) (hn : 0 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : |D| ≤ a*B) (hF : l*A ≤ F) (hG : F ≤ u*(A+B)) (hZ : |Z| ≤ n*B) :
    let C := a+s*(u+n)
    s*l*A-C*B ≤ D+s*(F-(1/2)*Z) ∧ D+s*(F-(1/2)*Z) ≤ C*(A+B) := by
  intro C
  have h1 := mul_le_mul_of_nonneg_left hF hs.le
  have h2 := mul_le_mul_of_nonneg_left hG hs.le
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hZ).1 hs.le
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hZ).2 hs.le
  have h5 := mul_nonneg hs.le (mul_nonneg hu.le hB)
  have h6 := mul_le_mul_of_nonneg_left ((abs_nonneg Z).trans hZ) hs.le
  obtain ⟨hl,hr⟩ := abs_le.mp hD
  dsimp only [C]
  constructor
  · linarith
  · linarith [mul_nonneg ha hA,mul_nonneg hs.le (mul_nonneg hn hA)]

theorem shellKernel (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hq : 0 < q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (g : Profile N) (B : ℝ),
    Domain m g → NonnegativeAE g → 0 ≤ B →
    (∀ᵐ x ∂volume, 1 ≤ ‖x‖ → g x ≤ B*‖x‖^(-q)) →
    let A := ∫ x in Metric.ball (0:Space N) 1,g x
    c*A-C*B ≤ mixed g shell2 ∧ mixed g shell2 ≤ C*(A+B) := by
  obtain ⟨l,lp,lo⟩ := shellLower hn hm hu
  obtain ⟨u,up,hi⟩ := shellUpper hn hm hu hq
  obtain ⟨n,np,hnear⟩ := shellNear hn
  let a := |firstCoefficient N| * ∫ x : Space N,shell2 x
  have ap : 0 ≤ a := mul_nonneg (abs_nonneg _) (shell2Int hn).le
  have sp := inv_pos.mpr (sphereCoefficient_pos (show 1 ≤ N by omega))
  refine ⟨(sphereCoefficient N)⁻¹*l,a+(sphereCoefficient N)⁻¹*(u+n),by positivity,by positivity,?_⟩
  intro g B hg ng hB hb A
  have hA : 0 ≤ A := integral_nonneg_of_ae (ae_restrict_of_ae ng)
  have ub : ∀ᵐ x ∂volume, 1 ≤ ‖x‖ → 0 ≤ g x ∧ g x ≤ B := by
    filter_upwards [hb,ng] with x hx hx'
    exact fun h => ⟨hx',(hx h).trans (mul_le_of_le_one_right hB
      (Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hq.le)))⟩
  have hd : |firstCoefficient N * dot g shell2| ≤ a*B := by
    rw [abs_mul,show a*B = |firstCoefficient N| * ((∫ x : Space N,shell2 x)*B) by unfold a;ring]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [dot,← integral_mul_const,←Real.norm_eq_abs]
    have hsi : Integrable (shell2 (N:=N)) volume := by
      by_contra h
      exact (shell2Int hn).ne' (integral_undef h)
    apply norm_integral_le_of_norm_le (hsi.mul_const B)
    filter_upwards [ub,ng] with x hx hx'
    rw [Real.norm_of_nonneg (mul_nonneg hx' (shell2Bound _).1),mul_comm (g x)]
    rcases (shell2Bound x).1.eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hx (by linarith [(shell2Pos x).mp h |>.1])).2 h.le
  rw [kernel hn hm hu hg (shell2Dom hn hm hu)]
  exact shellCalc sp up ap np.le hA hB hd (lo g hg ng) (hi g B hg ng hB hb) (hnear g B hB ub)

end TF55
end UnitConjecturesTfcTf055ShellKernel
