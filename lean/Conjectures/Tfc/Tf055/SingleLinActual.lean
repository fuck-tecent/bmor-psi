import Conjectures.Tfc.Tf055.PackForceEq
import Conjectures.Tfc.Tf055.PackMomentPass

-- Conjectures.Tfc.Tf055.LinActual
section UnitConjecturesTfcTf055LinActual
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Tf051Proof
open Dot042 (Domain mixed dot testPair)
namespace TF55

variable {N : ℕ} {p t t' : ℝ} {f g : Profile N} {ι : Type} [TopologicalSpace ι]

theorem linActual (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (ht' : 0 < t')
    (hf : Champion p t f) (hg : Champion p t' g) (E : Readout N ι) (w : Bundle ι)
    (hτ : w.1.1 = t'-t) (hj : w.1.2.1=J t' g-J t f) (hs : w.2.1 = entropy g-entropy f)
    (hz : ∀ᵐ x ∂volume, E w.1.2.2 x = g x/f x-1)
    (hb : ∀ᵐ x ∂volume, |E w.1.2.2 x| ≤ 1/2)
    (h1 : ∀ᵐ x ∂volume, E w.2.2.1 x = (E w.1.2.2 x)^2)
    (h2 : ∀ᵐ x ∂volume, E w.2.2.2.1 x = (1+E w.1.2.2 x)^(2/p)-1-(2/p)*E w.1.2.2 x)
    (h3 : ∀ᵐ x ∂volume, E w.2.2.2.2.1 x = (1+E w.1.2.2 x)^2*Real.log (1+E w.1.2.2 x)-E w.1.2.2 x)
    (h4 : ∀ᵐ x ∂volume, E w.2.2.2.2.2 x=rem4 (2/p) t (coef N p t) ((2/p)/(2*(2-2/p)))
      (f x^(2-2/p)) (f x^(2-2/p)*Real.log (f x)) w.1.1 w.1.2.1 (E w.1.2.2 x)) :
    Lin p t f E w := by
  obtain ⟨b,_,hb',_,hbl⟩ := twoSided hn hp hu ht |J t f|
  have hf' := hbl t f ⟨by linarith,by linarith,hf,le_rfl⟩
  have eg : ∀ᵐ x ∂volume, g x=f x*(1+E w.1.2.2 x) := by
    filter_upwards [hf',hz] with x hx he
    have fp := (mul_pos hb' (wt_pos _ x)).trans_le hx.1
    rw [he]
    field_simp
    ring
  have de : delta f E w =ᵐ[volume] g-f := by
    filter_upwards [eg] with x hx
    rw [Pi.sub_apply, hx, delta]
    ring
  have eqInt (a : Profile N) : (∫ x, a x * delta f E w x) = ∫ x,a x*(g-f) x :=
    integral_congr_ae (de.mono fun x hx => congrArg (a x * ·) hx)
  obtain ⟨e1,e2,e3⟩ := momentEq hn hp hu ht hf hg eg hb h1 h2 h3
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨F,_,hF⟩ := hf.center
    obtain ⟨G,_,hG⟩ := hg.center
    refine ⟨fun r => G r - F r,?_⟩
    filter_upwards [de,hF,hG] with x hx fx gx
    rw [hx,Pi.sub_apply,fx,gx]
  · have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
    have dg : Domain (2/p) g := ⟨hg.lm,hg.l2,hg.near⟩
    have dd := dg.sub df
    exact ⟨(memLp_congr_ae de).mpr dd.lm, (memLp_congr_ae de).mpr dd.l2,
      (finiteNearForm_congr_ae de).mpr dd.near⟩
  · have et : t+w.1.1=t' := by linarith
    have heq := forceEq hn hp hu ht (τ:=w.1.1) (j:=w.1.2.1) (r:=E w.2.2.2.2.2)
      (g:=g) (by rwa [et]) hf (by rwa [et]) (by rwa [et]) (by
        filter_upwards [hz,h4] with x hx hx4
        rw [hx4,hx])
    intro v hv
    have em : mixed (delta f E w) v = mixed (g-f) v := by
      unfold mixed
      rw [criticalForm_congr_ae (de.add (EventuallyEq.rfl (f:=v))),criticalForm_congr_ae de]
    rw [em,heq v hv]
    have ep : (∫ x,pot p t f x*delta f E w x*v x) = ∫ x,pot p t f x*(g-f) x*v x := by
      apply integral_congr_ae
      filter_upwards [de] with x hx
      rw [hx]
    rw [ep]
  · have mf : AEMeasurable f volume := hf.l2.aemeasurable
    have mg : AEMeasurable g volume := hg.l2.aemeasurable
    have mz : AEMeasurable (E w.1.2.2) volume :=
      ((mg.div mf).sub (aemeasurable_const (b:= (1:ℝ)))).congr (EventuallyEq.symm hz)
    have mz' : AEMeasurable (fun x => 1+E w.1.2.2 x) volume := aemeasurable_const.add mz
    refine ⟨((mz.pow_const 2).congr (EventuallyEq.symm h1)).aestronglyMeasurable,
      ((((mz'.pow_const (2/p)).sub aemeasurable_const).sub
        (aemeasurable_const.mul mz)).congr (EventuallyEq.symm h2)).aestronglyMeasurable,
      ((((mz'.pow_const 2).mul mz'.log).sub mz).congr (EventuallyEq.symm h3)).aestronglyMeasurable,
      AEMeasurable.aestronglyMeasurable (AEMeasurable.congr ?_ (EventuallyEq.symm h4))⟩
    have mF := mf.pow_const (2-2/p)
    have mG := mF.mul mf.log
    unfold rem4
    exact ((((aemeasurable_const.mul mF).mul mz).add
      (aemeasurable_const.mul (((mz'.pow_const (2/p-1)).sub aemeasurable_const).sub
        (aemeasurable_const.mul mz)))).add (aemeasurable_const.mul mz) |>.add
        ((aemeasurable_const.mul mG).mul mz)).add
        (mF.mul ((aemeasurable_const.mul ((mz'.mul mz'.log).sub mz)).add
          (aemeasurable_const.mul mz)))
  · unfold dot
    rw [eqInt f]
    exact e1
  · unfold testPair
    rw [eqInt (fun x => f x^(2/p-1))]
    exact e2
  · unfold dot
    rw [hs,eqInt f,eqInt (fun x => f x*Real.log (f x))]
    exact e3

end TF55
end UnitConjecturesTfcTf055LinActual
