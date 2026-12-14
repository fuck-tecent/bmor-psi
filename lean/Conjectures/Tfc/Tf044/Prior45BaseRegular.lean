import Conjectures.Tfc.Tf000.ReflectionMass
import Conjectures.Tfc.Tf044.Prior45Radial
import Conjectures.Tfc.Tf044.Prior45BaseChart
import Conjectures.Tfc.Tf044.Prior45BaseCore
import Mathlib

-- Adapted from Goldbach Proofs Tf045.BaseRegular (Apache-2.0).
section Prior45BaseRegular
section PartMovingSlope
open Filter Topology MeasureTheory Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar TfcTf000.Sub45NewtonReaction
open TfcTf000.Sub45NewtonSourceAsymptotics TfcTf000.Sub45NewtonKernelCoefficient TfcTf000.Sub45NewtonPrimitive
noncomputable section
namespace TF45Base
variable {N : ℕ} {α σ p q : ℝ}

private theorem moveGap (h : Domain N α p q) (hs : 0<σ) (hsl : (N:ℝ)*(2-p)/p<σ) :
    α < σ * (sourceDensityExponent ⟨N,α,p,q⟩ - 1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h.adm.1
  have ha : 0 < α := h.adm.2.1
  have hp : 0 < p := zero_lt_one.trans h.adm.p_gt_one
  have he := (div_lt_iff₀ hp).mp hsl
  have hb : (N:ℝ)+α < p*N := (div_lt_iff₀ hn).mp h.adm.2.2.2.1
  change α < σ * (p/(2-p) - 1)
  rw [mul_sub,mul_one,← mul_div_assoc,lt_sub_iff_add_lt,lt_div_iff₀ (sub_pos.mpr h.hp)]
  by_cases h' : σ+α < N
  · nlinarith [mul_lt_mul_of_pos_right h' (sub_pos.mpr h.hp)]
  · have h1 : 1 < p := h.adm.p_gt_one
    nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp h')) (sub_nonneg.mpr h1.le),h.hp]

private theorem movingDerivative {R : Parameters} (h : R.IsAdmissible)
    (hp : R.p < 2) {x : ℝ} (hx : 0<x) : 0 < signedReactionDerivative R x := by
  rw [signedReactionDerivative_of_pos _ hx]
  have h0 := sub_pos.mpr hp
  have h1 := sub_pos.mpr h.q_gt_p
  have h2 := h.p_pos
  have hy := (sourceAmplitude_branch_properties h
    (show sourceLevel R < x by simpa only [sourceLevel,ite_eq_left hp] using hx)).1
  have e := sourceReaction_deriv_scaled_eq h hp hx
  rw [(div_eq_iff (Real.rpow_pos_of_pos hx _).ne').mp e]
  positivity

theorem movingSlope (d : Domain N α p q) (hs : 0<σ) (hs' : (N:ℝ)*(2-p)/p<σ)
    (V : WeightedRadial N σ) (hpos : ∀ x,0<physical σ V x) :
    ∃ (γ C : ℝ) (D : Profile N), α<γ ∧ 0<C ∧ Continuous D ∧ (∀x,0≤D x) ∧
    (∀x,D x≤C*(1+‖x‖)^(-γ)) ∧ ∀x y,physical σ V y < physical σ V x →
    0<source N α p q (physical σ V) x-source N α p q (physical σ V) y ∧
    source N α p q (physical σ V) x-source N α p q (physical σ V) y ≤
    D x*(physical σ V x-physical σ V y) := by
  let R : Parameters := ⟨N,α,p,q⟩
  let k := sourceDensityExponent R
  have hk : 0<k-1 := sub_pos.mpr (densityExponent_gt_one d.adm d.hp)
  have hk' : 0<k := by linarith
  let γ := σ*(k-1)
  let C := (‖V‖+1)^(k-1)*k
  have cp : 0<C := by unfold C;positivity
  refine ⟨γ,C,fun x => C*(1+‖x‖)^(-γ),moveGap d hs hs',cp,?_,fun x => by positivity,
    fun x => le_rfl,?_⟩
  · exact continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
      (fun x => .inl (show (1:ℝ)+‖x‖ ≠ 0 by positivity)))
  intro x y hxy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (signedReaction R)
    (signedReactionDerivative R) hxy (signedReaction_contDiff_one d.adm d.hp).continuous.continuousOn
    (fun t _ => signedReaction_hasDerivAt d.adm d.hp t)
  have hz0 := (hpos y).trans hz.1
  have hd := movingDerivative d.adm d.hp hz0
  have hder : signedReactionDerivative R z ≤ C*(1+‖x‖)^(-γ) := by
    have hf := factorBounds d.adm d.hp z
    have hx : z ≤ (‖V‖+1)*(1+‖x‖)^(-σ) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (show ‖V‖ ≤ ‖V‖+1 by linarith)
        (Real.rpow_nonneg (by positivity) (-σ)))
      exact hz.2.le.trans ((le_abs_self _).trans (physical_abs_le_rpow σ V x))
    rw [signedReactionDerivative_eq_factor d.adm d.hp,max_eq_left hz0.le]
    apply (mul_le_mul (Real.rpow_le_rpow hz0.le hx hk.le) hf.2 hf.1
      (Real.rpow_nonneg (by positivity) _)).trans_eq
    change ((‖V‖+1)*(1+‖x‖)^(-σ))^(k-1)*k=C*(1+‖x‖)^(-γ)
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),neg_mul]
    unfold γ C
    ring
  have e := (eq_div_iff (sub_pos.mpr hxy).ne').mp he
  change 0 < signedReaction R (physical σ V x)-signedReaction R (physical σ V y) ∧
    signedReaction R (physical σ V x)-signedReaction R (physical σ V y) ≤ _
  rw [←e]
  exact ⟨mul_pos hd (sub_pos.mpr hxy),mul_le_mul_of_nonneg_right hder (sub_nonneg.mpr hxy.le)⟩

end TF45Base
end
end PartMovingSlope

section PartPlaneRow
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.HalfspacePolarization
open TfcTf000.PolarizationOrbit TfcTf000.ReflectionMass
variable {N : ℕ} {α γ C : ℝ} {V ρ D : Profile N} {e : Space N} {t : ℝ}


def planeKernel (α : ℝ) (e : Space N) (t : ℝ) (x y : Space N) :=
  rieszKernel N α (x-y) - rieszKernel N α (x-reflection e t y)

def planeBad (e : Space N) (t : ℝ) (V : Profile N) :=
  side e t ∩ {y| V (reflection e t y) < V y}

lemma planePos (ha : 0<α) (han : α<(N:ℝ)) (he : ‖e‖=1)
    {x y : Space N} (hx : x ∈ side e t) (hy : y ∈ side e t) (hne : y≠x) :
    0 < planeKernel α e t x y := by
  have h := same_side_distance_lt_cross he hx hy
  have h1 := sub_ne_zero.mpr (Ne.symm hne)
  have h2 := norm_pos_iff.mpr h1
  have h3 := norm_pos_iff.mp (h2.trans h)
  unfold planeKernel
  rw [rieszKernel_eq_of_ne_zero _ _ h1,rieszKernel_eq_of_ne_zero _ _ h3]
  exact sub_pos.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg h2 h (sub_neg.mpr han))
    (rieszConstant_pos ha han))

lemma planeRow (hi : ∀x, Integrable (fun y=>rieszKernel N α (x-y)*ρ y) volume)
    (he : ∀x, V x=∫ y,rieszKernel N α (x-y)*ρ y) (hn : ‖e‖=1)
    (t : ℝ) (x : Space N) :
    let F := fun y => planeKernel α e t x y * (ρ (reflection e t y)-ρ y)
    IntegrableOn F (side e t) volume ∧
      (∫ y in side e t,F y)=V (reflection e t x)-V x := by
  intro F
  let R := reflection e t
  let G (y : Space N) := rieszKernel N α (R x-y)*ρ y - rieszKernel N α (x-y)*ρ y
  have hG : Integrable G volume := (hi (R x)).sub (hi x)
  have hR : Integrable (G ∘ R) volume :=
    ((reflection_measurePreserving e t).integrable_comp_emb
      (reflection_measurableEmbedding e t)).mpr hG
  have hF : F = fun y => G y+(G ∘ R) y := by
    ext y
    simp only [F,G,R,Function.comp_apply,planeKernel,kernel_reflection_left,reflection_involutive e t y]
    ring
  rw [hF]
  refine ⟨hG.integrableOn.add hR.integrableOn,?_⟩
  rw [integral_add hG.integrableOn hR.integrableOn]
  have hh : (∫ y in side e t,(G ∘ R) y) = (∫ y,G y) - (∫ y in side e t,G y) :=
    reflected_halfspaceMass hG hn t
  rw [hh,add_sub_cancel]
  unfold G R
  rw [integral_sub (hi _) (hi _),he,he]

lemma planeStrict (ha : 0<α) (han : α<(N:ℝ)) (hv : Continuous V)
    (hi : ∀x, Integrable (fun y=>rieszKernel N α (x-y)*ρ y) volume)
    (he : ∀x, V x=∫ y,rieszKernel N α (x-y)*ρ y)
    (hm : ∀x y,V y<V x → 0<ρ x-ρ y ∧ ρ x-ρ y≤D x*(V x-V y))
    (heq : ∀x y,V x=V y → ρ x=ρ y)
    (hn : ‖e‖=1) (h : ∀x ∈ side e t, V x ≤ V (reflection e t x))
    (hneq : ¬∀x ∈ side e t,V x=V (reflection e t x)) :
    ∀x ∈ side e t,V x<V (reflection e t x) := by
  have : NeZero N := ⟨fun hz => by rw [hz,Nat.cast_zero] at han;linarith⟩
  intro x hx
  refine (h x hx).lt_of_ne ?_
  intro hh
  apply hneq
  obtain ⟨hf,heF⟩ := planeRow hi he hn t x
  let R := reflection e t
  let F y := planeKernel α e t x y * (ρ (R y)-ρ y)
  have hpos : 0 ≤ᵐ[volume.restrict (side e t)] F := by
    filter_upwards [ae_restrict_mem (side_measurable e t),ae_restrict_of_ae
      ((volume : Measure (Space N)).ae_ne x)] with y hy hne
    apply mul_nonneg (planePos ha han hn hx hy hne).le
    rcases (h y hy).eq_or_lt with hl|hl
    · exact sub_nonneg.mpr (heq _ _ hl).le
    exact (hm _ _ hl).1.le
  have hz : F =ᵐ[volume.restrict (side e t)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hpos hf).mp (heF.trans (sub_eq_zero.mpr hh.symm))
  have heae : V =ᵐ[volume.restrict (side e t)] V ∘ R := by
    filter_upwards [hz,ae_restrict_mem (side_measurable e t),ae_restrict_of_ae
      ((volume : Measure (Space N)).ae_ne x)] with y hy hys hne
    refine (h y hys).eq_or_lt.resolve_right fun hh' => ?_
    exact (mul_pos (planePos ha han hn hx hys hne) (hm _ _ hh').1).ne' hy
  exact fun y hy => Measure.eqOn_open_of_ae_eq heae (isOpen_lt continuous_const
    (continuous_const.inner continuous_id)) hv.continuousOn
    (hv.comp (reflection_continuous e t)).continuousOn hy

end
end TF45Base
end PartPlaneRow

section PartPlaneSmall
noncomputable section
open TfcTf000 MeasureTheory Filter Topology Set N11
namespace TF45Base
variable {N : ℕ} {α γ C : ℝ}

-- Adapt the near/far Hölder bounds of Tf011SmoothTests, N11.C11.pair and vanish,
-- replacing exhaustion by balls with dominated convergence on moving sets.
private lemma planePair {k u : Profile N} {p q : ℝ} (h : p.HolderConjugate q)
    (K : MemLp k (ENNReal.ofReal p) volume) (U : MemLp u (ENNReal.ofReal q) volume)
    (hn : ∀ x,0≤k x) (hv : ∀ x,0≤u x)
    (S : ℕ→Set (Space N)) (hm : ∀ j,MeasurableSet (S j))
    (he : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∉ S j) :
    ∀ᶠ j in atTop, ∀ x, IntegrableOn (fun y=>k (x-y)*u y) (S j) volume ∧
      (∫ y in S j,k (x-y)*u y) ≤ 1/4 := by
  have Q := h.symm.pos
  have hi : Integrable (fun y => u y^q) volume := by
    simpa only [ENNReal.toReal_ofReal Q.le,Real.norm_of_nonneg (hv _)] using
      U.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr Q) ENNReal.ofReal_ne_top
  have T : Tendsto (fun n => ∫ y in S n,u y^q) atTop (𝓝 0) := by
    simp_rw [← integral_indicator (hm _)]
    rw [← integral_zero (μ:=(volume : Measure (Space N))) (G:=ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun y => ‖u y^q‖)
    · exact fun n => (hi.indicator (hm n)).aestronglyMeasurable
    · exact hi.norm
    · exact fun n => .of_forall fun y => norm_indicator_le_norm_self _ _
    · filter_upwards [he] with y hy
      exact tendsto_const_nhds.congr' (hy.mono fun j hj => (indicator_of_notMem hj _).symm)
  let C := (∫ y,k y^p)^(1/p)
  have L : Tendsto (fun n => C*(∫ y in S n,u y^q)^(1/q)) atTop (𝓝 0) := by
    have hp := one_div_pos.mpr Q
    simpa only [Real.zero_rpow hp.ne',mul_zero] using
      (T.rpow_const (p:=1/q) (Or.inr hp.le)).const_mul C
  filter_upwards [L.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with n hh
  intro x
  have hx := K.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have := h.ennrealOfReal
  refine ⟨(hx.integrable_mul U).integrableOn,le_trans ?_ hh.le⟩
  have G : 0≤ᵐ[volume] (S n).indicator u := ae_of_all _ (indicator_nonneg fun y _ => hv y)
  have B := integral_mul_le_Lp_mul_Lq_of_nonneg h (ae_of_all _ fun y => hn (x-y)) G hx
    (U.indicator (hm n).nullMeasurableSet)
  have e (y) : (S n).indicator u y ^ q = (S n).indicator (fun z=>u z^q) y := by
    by_cases Y : y∈S n <;> simp [Y,Real.zero_rpow Q.ne']
  simp only [← indicator_mul_right (S n) (fun y=>k (x-y)) u,e,integral_indicator (hm n)] at B
  unfold C
  rwa [← integral_sub_left_eq_self (fun y=>k y^p) volume x]

private lemma planeMem {D : Profile N} (hc : 0<C) (hd : Continuous D)
    (hp : ∀ x, 0 ≤ D x) (hD : ∀ x,D x≤C*(1+‖x‖)^(-γ))
    {t : ℝ} (ht : 0<t) (h : (N:ℝ)<γ*t) : MemLp D (ENNReal.ofReal t) volume := by
  have hm : Continuous (fun x : Space N => (1+‖x‖)^(-γ)) :=
    (continuous_const.add continuous_norm).rpow_const (fun x =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne')
  have hl : MemLp (fun x : Space N => (1+‖x‖)^(-γ)) (ENNReal.ofReal t) volume := by
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht.le]
    have hh : (Module.finrank ℝ (Space N) : ℝ) < γ * t := by
      rw [finrank_euclideanSpace_fin]
      exact h
    refine (integrable_one_add_norm hh).congr ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← Real.rpow_mul (by positivity),
      neg_mul]
  refine (hl.const_mul C).mono hd.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (hp _), Real.norm_of_nonneg (by positivity)]
  exact hD x

theorem planeSmall {D : Profile N} (ha : 0<α) (han : α<(N:ℝ)) (hg : α<γ) (hc : 0<C)
    (hd : Continuous D) (hp : ∀x,0≤D x) (hD : ∀x,D x≤C*(1+‖x‖)^(-γ))
    (S : ℕ→Set (Space N)) (hm : ∀ j,MeasurableSet (S j))
    (he : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∉ S j) :
    ∀ᶠ j in atTop, ∀ x, IntegrableOn (fun y=>rieszKernel N α (x-y)*D y) (S j) volume ∧
      (∫ y in S j,rieszKernel N α (x-y)*D y) ≤ 1/2 := by
  have hn : 1≤N := Nat.cast_pos.mp (ha.trans han)
  obtain ⟨t,ht,ht'⟩ := exists_between (show max 1 ((N:ℝ)/γ) < N/α from
    max_lt (by rw [lt_div_iff₀ ha]; linarith) (div_lt_div_of_pos_left (ha.trans han) ha hg))
  obtain ⟨T,ht2⟩ := max_lt_iff.mp ht
  let r := (N:ℝ)/α+1
  have htr : t<r := by dsimp [r]; linarith
  have h1 := (Real.HolderConjugate.conjExponent (T.trans htr)).symm
  have h2 := (Real.HolderConjugate.conjExponent T).symm
  have F : (N:ℝ)<(N-α)*(t/(t-1)) := by
    rw [← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr T)]
    nlinarith [(lt_div_iff₀ ha).mp ht']
  have E : (N-α)*(r/(r-1))<(N:ℝ) := by
    rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (T.trans htr))]
    have L : (N:ℝ)<r*α := (div_lt_iff₀ ha).mp (by dsimp [r];linarith)
    nlinarith
  have hl := (div_lt_iff₀ (ha.trans hg)).mp ht2
  rw [mul_comm] at hl
  have hl' := hl.trans (mul_lt_mul_of_pos_left htr (ha.trans hg))
  have hnear := planePair h1 (rieszNearKernel_memLp hn ha han h1.pos E)
    (planeMem hc hd hp hD (zero_lt_one.trans (T.trans htr)) hl')
    (indicator_nonneg fun x _ => rieszKernel_nonneg ha han x) hp S hm he
  have hfar := planePair h2 (rieszFarKernel_memLp hn ha han h2.pos F)
    (planeMem hc hd hp hD (zero_lt_one.trans T) hl)
    (indicator_nonneg fun x _ => rieszKernel_nonneg ha han x) hp S hm he
  rw [rieszKernel_eq_near_add_far]
  filter_upwards [hnear,hfar] with j hj hj'
  intro x
  obtain ⟨hi,hi'⟩ := hj x
  obtain ⟨hk,hk'⟩ := hj' x
  simp only [add_mul]
  exact ⟨hi.add hk,(integral_add hi hk).trans_le
    ((add_le_add hi' hk').trans (by norm_num))⟩

end TF45Base
end
end PartPlaneSmall

section PartPlaneContract
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.HalfspacePolarization
open TfcTf000.PolarizationOrbit TfcTf000.ReflectionMass
variable {N : ℕ} {α γ C : ℝ} {V ρ D : Profile N} {e : Space N} {t : ℝ}


lemma planeBadMeas (hv : Continuous V) (e : Space N) (t : ℝ) :
    MeasurableSet (planeBad e t V) :=
  (side_measurable e t).inter (measurableSet_lt
    (hv.comp (reflection_continuous e t)).measurable hv.measurable)

set_option maxHeartbeats 750000 in
lemma planeContract (ha : 0<α) (han : α<(N:ℝ))
    (hp : ∀x,0≤D x) (hv : Continuous V) (hvp : ∀x,0<V x)
    (ht : Tendsto V (cocompact (Space N)) (𝓝 0))
    (hi : ∀x, Integrable (fun y=>rieszKernel N α (x-y)*ρ y) volume)
    (he : ∀x, V x=∫ y,rieszKernel N α (x-y)*ρ y)
    (hm : ∀x y,V y<V x → 0<ρ x-ρ y ∧ ρ x-ρ y≤D x*(V x-V y))
    (heq : ∀x y,V x=V y → ρ x=ρ y)
    (hn : ‖e‖=1)
    (hs : ∀ x, IntegrableOn (fun y=>rieszKernel N α (x-y)*D y) (planeBad e t V) volume ∧
      (∫ y in planeBad e t V,rieszKernel N α (x-y)*D y) ≤ 1/2) :
    ∀ x∈side e t,V x ≤ V (reflection e t x) := by
  have : NeZero N := ⟨fun hz => by rw [hz,Nat.cast_zero] at han;linarith⟩
  let R := reflection e t
  let B := planeBad e t V
  let J := (fun x => V x-V (R x)) '' B
  let M := sSup J
  have hB : MeasurableSet B := planeBadMeas hv e t
  have hJ : BddAbove J := by
    let f : ZeroAtInftyContinuousMap (Space N) ℝ := ⟨⟨V,hv⟩,ht⟩
    obtain ⟨c,hc⟩ := f.isBounded_range.bddAbove
    refine ⟨c,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (sub_le_self _ (hvp _).le).trans (hc (mem_range_self (f:=f) x))
  intro x hx
  by_contra! hxx
  have hxB : x ∈ B := ⟨hx,hxx⟩
  have hJx : V x-V (R x) ∈ J := mem_image_of_mem _ hxB
  have hM : 0 < M := (sub_pos.mpr hxx).trans_le (le_csSup hJ hJx)
  suffices h : M ≤ M*(1/2) by linarith
  apply csSup_le ⟨_,hJx⟩
  rintro _ ⟨z,hz,rfl⟩
  let F y := planeKernel α e t z y * (ρ (R y)-ρ y)
  let G y := rieszKernel N α (z-y)*D y
  obtain ⟨hF,hI⟩ := planeRow hi he hn t z
  change (∫ y in side e t,F y) = V (R z)-V z at hI
  have hG : Integrable (B.indicator G) volume := (integrable_indicator_iff hB).mpr (hs z).1
  have hBsub : B ⊆ side e t := fun _ h => h.1
  have hmain : (fun y => -F y) ≤ᵐ[volume.restrict (side e t)] (fun y => M*B.indicator G y) := by
    filter_upwards [ae_restrict_mem (side_measurable e t),ae_restrict_of_ae
      ((volume : Measure (Space N)).ae_ne z)] with y hy hne
    have hpk := planePos ha han hn hz.1 hy hne
    change -(planeKernel α e t z y * (ρ (R y)-ρ y)) ≤ M*B.indicator G y
    by_cases hyb : y ∈ B
    · rw [indicator_of_mem hyb,←mul_neg,neg_sub]
      have hm' := hm y (R y) hyb.2
      have h1 : ρ y-ρ (R y) ≤ D y*M :=
        hm'.2.trans (mul_le_mul_of_nonneg_left (le_csSup hJ (mem_image_of_mem _ hyb)) (hp y))
      have h2 : planeKernel α e t z y ≤ rieszKernel N α (z-y) :=
        sub_le_self _ (rieszKernel_nonneg ha han _)
      exact (mul_le_mul h2 h1 hm'.1.le (rieszKernel_nonneg ha han _)).trans_eq (by unfold G;ring)
    rw [indicator_of_notMem hyb,mul_zero]
    have hly : V y ≤ V (R y) := le_of_not_gt fun h => hyb ⟨hy,h⟩
    apply neg_nonpos.mpr
    apply mul_nonneg hpk.le
    rcases hly.eq_or_lt with h|h
    · exact sub_nonneg.mpr (heq _ _ h).le
    exact (hm _ _ h).1.le
  have hle := integral_mono_ae hF.neg (hG.integrableOn.const_mul M) hmain
  change (∫ y in side e t,-F y) ≤ ∫ y in side e t,M*B.indicator G y at hle
  rw [integral_neg,hI,neg_sub,integral_const_mul,setIntegral_indicator hB,
      inter_eq_right.mpr hBsub] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (hs z).2 hM.le)

theorem planeStart (ha : 0<α) (han : α<(N:ℝ)) (hg : α<γ) (hc : 0<C)
    (hd : Continuous D) (hp : ∀x,0≤D x) (hD : ∀x,D x≤C*(1+‖x‖)^(-γ))
    (hv : Continuous V) (hvp : ∀x,0<V x) (ht : Tendsto V (cocompact (Space N)) (𝓝 0))
    (hi : ∀x, Integrable (fun y=>rieszKernel N α (x-y)*ρ y) volume)
    (he : ∀x, V x=∫ y,rieszKernel N α (x-y)*ρ y)
    (hm : ∀x y,V y<V x → 0<ρ x-ρ y ∧ ρ x-ρ y≤D x*(V x-V y))
    (heq : ∀x y,V x=V y → ρ x=ρ y)
    (hn : ‖e‖=1) (u:ℕ→ℝ)
    (hu : ∀ᵐ x ∂volume,∀ᶠ j in atTop,x ∉ planeBad e (u j) V) :
    ∀ᶠ j in atTop, ∀x∈side e (u j), V x ≤ V (reflection e (u j) x) := by
  filter_upwards [planeSmall ha han hg hc hd hp hD (fun j => planeBad e (u j) V)
    (fun j => planeBadMeas hv e (u j)) hu] with j hj
  exact planeContract ha han hp hv hvp ht hi he hm heq hn hj

end
end TF45Base
end PartPlaneContract

section PartPlaneRadial
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.HalfspacePolarization
variable {N : ℕ} {V : Profile N}

private lemma planeStep {e : Space N} (he : ‖e‖=1) (t r : ℝ) :
    inner ℝ e (r • e) = r ∧ reflection e t (r • e) = (2*t-r) • e := by
  have h : inner ℝ e (r • e) = r := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he];ring
  refine ⟨h,?_⟩
  rw [reflection_apply he,h,← sub_smul, show r-2*(r-t)=2*t-r by ring]

theorem planeNotSym (hvp : ∀ x,0<V x) (ht : Tendsto V (cocompact (Space N)) (𝓝 0))
    (hr : ∀ x y, ‖x‖=‖y‖ → V x=V y) {e : Space N} (hn : ‖e‖=1)
    {t : ℝ} (h : 0<t) : ¬∀ x ∈ side e t,V x=V (reflection e t x) := by
  intro eq
  have same (n : ℕ) : V (((n:ℝ)*(2*t)) • e) = V 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      let r := ((n:ℝ)+1)*(2*t)
      have hp : (0:ℝ) ≤ n := by positivity
      have H : r • e ∈ side e t := by
        change t < inner ℝ e (r • e)
        rw [(planeStep hn t r).1]
        unfold r
        nlinarith
      rw [Nat.cast_succ, eq _ H,(planeStep hn t r).2,←ih]
      apply hr
      rw [show 2*t-r= -((n:ℝ)*(2*t)) by unfold r; ring, neg_smul,norm_neg]
  have tail := ht.eventually (gt_mem_nhds (hvp 0))
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp tail
  obtain ⟨B,hB⟩ := hK.isBounded.subset_ball (0 : Space N)
  obtain ⟨n,hn'⟩ := exists_nat_gt (B / (2*t))
  have out : ((n:ℝ)*(2*t)) • e ∉ K := by
    intro hx
    have hh := mem_ball_zero_iff.mp (hB hx)
    rw [norm_smul,hn,Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)*(2*t)),mul_one] at hh
    exact hh.not_ge ((div_lt_iff₀ (by positivity : 0<2*t)).mp hn').le
  exact (show V (((n:ℝ)*(2*t)) • e) < V 0 from hout out).ne (same n)

theorem planeRadial (hr : ∀ x y, ‖x‖=‖y‖ → V x=V y)
    (hs : ∀ e : Space N, ‖e‖=1 → ∀ t : ℝ,0<t → ∀ x ∈ side e t,V x<V (reflection e t x)) :
    ∀ x y, ‖x‖ < ‖y‖ → V y<V x := by
  intro x y h
  have hy := (norm_nonneg x).trans_lt h
  let e := ‖y‖⁻¹ • y
  have he : ‖e‖=1 := by
    rw [show e = ‖y‖⁻¹ • y from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hy).le,
      inv_mul_cancel₀ hy.ne']
  let t := (‖x‖+‖y‖)/2
  have st := planeStep he t ‖y‖
  have H : ‖y‖ • e ∈ side e t := by
    change t < inner ℝ e (‖y‖ • e)
    rw [st.1]
    unfold t
    linarith
  have lt := hs e he t (by unfold t; positivity) _ H
  rw [st.2,show 2*t-‖y‖=‖x‖ by unfold t;ring] at lt
  have eq (z : Space N) : V (‖z‖ • e)=V z := hr _ _ (by rw [norm_smul,he,norm_norm,mul_one])
  rwa [eq,eq] at lt
end TF45Base
end
end PartPlaneRadial

section PartPlaneLink
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.HalfspacePolarization
open TfcTf000.ReflectionMass
namespace TF45Base

theorem planeLink {N : ℕ} {V : Profile N} {e : Space N} (hn : ‖e‖=1) (hv : Continuous V)
    (small : ∀ u:ℕ→ℝ,(∀ᵐ x ∂volume,∀ᶠ j in atTop,x ∉ planeBad e (u j) V) →
      ∀ᶠ j in atTop, ∀x∈side e (u j), V x ≤ V (reflection e (u j) x))
    (strict : ∀t:ℝ, 0<t → (∀x∈side e t,V x ≤ V (reflection e t x)) →
      ∀x∈side e t,V x < V (reflection e t x)) :
    ∀t:ℝ, 0<t → ∀x∈side e t, V x < V (reflection e t x) := by
  let G := {t : ℝ | ∀ x ∈ side e t, V x ≤ V (reflection e t x)}
  have hc (x : Space N) : Continuous (fun t : ℝ => V (reflection e t x)) := by
    exact hv.comp (((linearReflection e).continuous.comp
      (continuous_const.sub (continuous_id.smul continuous_const))).add
        (continuous_id.smul continuous_const))
  have hg : IsOpen (Ioi 0 ∩ G) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    apply inter_mem (Ioi_mem_nhds ht.1)
    change ∀ᶠ u in 𝓝 t, u ∈ G
    by_contra hh
    rw [not_eventually] at hh
    obtain ⟨u,hu,hu'⟩ := exists_seq_forall_of_frequently hh
    have h : ∀ᵐ x ∂volume, ∀ᶠ j in atTop, x ∉ planeBad e (u j) V := by
      filter_upwards [ae_height_ne hn t] with x hx
      rcases hx.lt_or_gt with h|h
      · filter_upwards [hu.eventually_const_lt h] with j hj
        exact fun hb => hj.not_ge (le_of_lt hb.1)
      · have hh := strict t ht.1 ht.2 x h
        filter_upwards [((hc x).continuousAt.tendsto.comp hu).eventually_const_lt hh] with j hj
        exact fun hb => hj.not_ge hb.2.le
    obtain ⟨j,hj⟩ := (small u h).exists
    exact hu' j hj
  have hb : IsOpen Gᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ¬∀ x ∈ side e t, V x ≤ V (reflection e t x) at ht
    push Not at ht
    obtain ⟨x,hx,hy⟩ := ht
    change t < inner ℝ e x at hx
    change ∀ᶠ u in 𝓝 t, u ∉ G
    filter_upwards [gt_mem_nhds hx, (hc x).continuousAt.tendsto.eventually_lt_const hy] with u hu hu'
    exact fun h => hu'.not_ge (h x hu)
  have he : ∀ᵐ x ∂volume, ∀ᶠ j : ℕ in atTop, x ∉ planeBad e (j:ℝ) V := by
    filter_upwards with x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (inner ℝ e x))]
      with j hj
    exact fun h => hj.not_ge (le_of_lt h.1)
  obtain ⟨j,hj,hp⟩ := ((small (fun j => j) he).and (eventually_gt_atTop 0)).exists
  have hs : Ioi (0:ℝ) ⊆ (Ioi 0 ∩ G) ∪ Gᶜ := by
    intro t ht
    exact (em (t ∈ G)).elim (fun h => Or.inl ⟨ht,h⟩) Or.inr
  have hd : Ioi (0:ℝ) ∩ ((Ioi 0 ∩ G) ∩ Gᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => h.2.2 h.2.1.2
  rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Ioi _ _ hg hb hs hd with h|h
  · exact fun t ht => strict t ht (h ht).2
  · exact False.elim (h (show (j:ℝ) ∈ Ioi 0 from mem_Ioi.mpr (Nat.cast_pos.mpr hp)) hj)
end TF45Base
end PartPlaneLink

section PartPlane
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.HalfspacePolarization
open TfcTf000.PolarizationOrbit TfcTf000.ReflectionMass
variable {N : ℕ} {α γ C : ℝ} {V ρ D : Profile N} {e : Space N} {t : ℝ}


theorem moving (ha : 0<α) (han : α<(N:ℝ)) (hg : α<γ) (hc : 0<C)
    (hd : Continuous D) (hp : ∀x,0≤D x) (hD : ∀x,D x≤C*(1+‖x‖)^(-γ))
    (hv : Continuous V) (hvp : ∀x,0<V x) (ht : Tendsto V (cocompact (Space N)) (𝓝 0))
    (hr : ∀x y, ‖x‖=‖y‖ → V x=V y)
    (hi : ∀x, Integrable (fun y=>rieszKernel N α (x-y)*ρ y) volume)
    (he : ∀x, V x=∫ y,rieszKernel N α (x-y)*ρ y)
    (hm : ∀x y,V y<V x → 0<ρ x-ρ y ∧ ρ x-ρ y≤D x*(V x-V y))
    (heq : ∀x y,V x=V y → ρ x=ρ y) :
    ∀x y, ‖x‖<‖y‖ → V y<V x := by
  apply planeRadial hr
  intro e hn
  apply planeLink hn hv (planeStart ha han hg hc hd hp hD hv hvp ht hi he hm heq hn)
  intro t h hweak
  exact planeStrict ha han hv hi he hm heq hn hweak (planeNotSym hvp ht hr hn h)

end
end TF45Base
end PartPlane

section PartRegularBase
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive
open TfcTf000.Sub45NewtonSourceAsymptotics
variable {N : ℕ} {α p q σ : ℝ}

lemma physicalDecay (hs : 0<σ) (V : WeightedRadial N σ) :
    Tendsto (physical σ V) (cocompact (Space N)) (𝓝 0) := by
  have ht : Tendsto (fun x : Space N => 1 + ‖x‖) (cocompact (Space N)) atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) tendsto_norm_cocompact_atTop
  exact squeeze_zero_norm (fun x => (Real.norm_eq_abs _).trans_le (physical_abs_le_rpow σ V x))
    (by simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop hs).comp ht).const_mul ‖V‖)

lemma regularBase (d : Domain N α p q) {F : Profile N} (hf : Fixed N α p q F)
    (hc : Continuous F) (hp : ∀ x, 0<F x) (hr : ∀ x y, ‖x‖=‖y‖ → F x=F y)
    (ha : ∀ x y, ‖x‖<‖y‖ → F y<F x) (hi : Integrable (source N α p q F) volume)
    (hj : ∀ x, Integrable (fun y => rieszKernel N α (x-y)*source N α p q F y) volume) :
    Regular N α p q F := by
  let _ : NeZero N := ⟨Nat.ne_of_gt d.adm.1⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) one_pos.le
  let v := fun r : ℝ => F (r • e)
  let u := fun r => sourceAmplitude ⟨N,α,p,q⟩ (v r)
  have hn (r : ℝ) (h : 0≤r) : ‖r • e‖=r := by rw [norm_smul,he,mul_one,Real.norm_of_nonneg h]
  have hv (x : Space N) : F x=v ‖x‖ := hr _ _ (hn ‖x‖ (norm_nonneg x)).symm
  have hvc : Continuous v := hc.comp (continuous_id.smul continuous_const)
  have hvs : StrictAntiOn v (Ici 0) := by
    intro r h s h' hrs
    exact ha (r • e) (s • e) (by rw [hn r h,hn s h']; exact hrs)
  have ham (r : ℝ) := sourceAmplitude_branch_properties d.adm
    ((level d).trans_lt (show 0<v r from hp _))
  have hu (r : ℝ) : 0<u r := (ham r).1
  have hc' : Continuous u := (sourceAmplitude_continuousOn d.adm).comp_continuous
    hvc fun _ => ((level d).trans_lt (hp _)).le
  have hus : StrictAntiOn u (Ici 0) := by
    intro r h s h' hrs
    by_contra! hle
    have hg := (boundary_strictMonoOn_le_two d.hp.le d.adm.q_gt_p).monotoneOn
      (show u r ∈ Ici 0 from (hu _).le) (show u s ∈ Ici 0 from (hu _).le) hle
    exact (hvs h h' hrs).not_ge ((ham r).2.1.symm.trans_le (hg.trans_eq (ham s).2.1))
  have eq : source N α p q F = fun x => u ‖x‖ ^ p := by
    ext x
    unfold source
    rw [signedReaction_of_pos _ (hp x),sourceReaction_eq_amplitude_power,hv]
  rw [eq] at hi
  simp only [eq] at hj
  refine ⟨u,v,⟨fun _ _ => hu _,hus,hc'.measurable,hvc.continuousOn,fun _ _ => hp _,hvs,
    fun r _ => (ham r).2.1.symm,?_,?_,hi,hj⟩,hv⟩
  · intro x
    rw [← hv,hf]
    exact integral_congr_ae (.of_forall fun y => congrArg (rieszKernel N α (x-y) * ·) (congrFun eq y))
  · have hcu : Continuous (fun x : Space N => u ‖x‖) := hc'.comp continuous_norm
    rw [memLp_two_iff_integrable_sq hcu.aestronglyMeasurable]
    refine (hi.mul_const (u 0 ^ (2-p))).mono' (hcu.aestronglyMeasurable.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (u ‖x‖)^2 ≤ (u ‖x‖)^p * u 0 ^ (2-p)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu ‖x‖).le
      (hus.antitoneOn (show 0 ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg x)) (norm_nonneg x))
      (sub_nonneg.mpr d.hp.le)) (Real.rpow_pos_of_pos (hu ‖x‖) p).le)
    rw [← Real.rpow_add (hu _),show p+(2-p)=2 by ring,Real.rpow_two]
end TF45Base
end
end PartRegularBase

section PartRegularPos
noncomputable section
namespace TF45Base
open MeasureTheory Filter Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar TfcTf000.Sub45NearNewtonNemytskii
open TfcTf000.Sub45NearNewtonRieszMap TfcTf000.Sub45NearNewtonRieszDecay
open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive TfcTf000.Sub45NewtonSourceAsymptotics
variable {N : ℕ} {α p q σ : ℝ}

theorem regularInt (d : Domain N α p q) (hs : 0<σ) (hs' : (N:ℝ)*(2-p)/p<σ)
    (V : WeightedRadial N σ) :
    Integrable (source N α p q (physical σ V)) volume ∧
    ∀ x, Integrable (fun y => rieszKernel N α (x-y)*source N α p q (physical σ V) y) volume := by
  let P : Parameters := ⟨N,α,p,q⟩
  let b := sourceDensityExponent P * σ
  let Y : WeightedRadial N b := nemytskii P d.adm d.hp σ hs.le V
  have hY : source N α p q (physical σ V) = physical b Y :=
    funext fun x => (physical_nemytskii d.adm d.hp σ hs.le V x).symm
  have hb : (N:ℝ)<b := by
    change (N:ℝ) < p/(2-p)*σ
    rw [div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr d.hp),mul_comm p σ]
    exact (div_lt_iff₀ d.adm.p_pos).mp hs'
  rw [hY]
  refine ⟨density_integrable d.adm.1 hb (physical_continuous b Y).aestronglyMeasurable
    (M:=‖Y‖) ?_,row_integrable d.adm.1 d.adm.alpha_pos d.adm.alpha_lt_N hb Y⟩
  intro y
  simpa only [Real.norm_eq_abs,decay] using physical_abs_le_rpow b Y y

theorem regularPos (d : Domain N α p q) (hs : 0<σ) (hs' : (N:ℝ)*(2-p)/p<σ)
    (V : WeightedRadial N σ) (hf : Fixed N α p q (physical σ V)) (hz : V≠0) :
    (∀ x, 0 < physical σ V x) ∧ Integrable (source N α p q (physical σ V)) volume ∧
    ∀ x, Integrable (fun y => rieszKernel N α (x-y)*source N α p q (physical σ V) y) volume := by
  have hi := regularInt d hs hs' V
  refine ⟨?_,hi⟩
  have hN : 1 ≤ N := d.adm.1
  let _ : NeZero N := ⟨by omega⟩
  let F := source N α p q (physical σ V)
  have nn (y : Space N) : 0 ≤ F y := by
    unfold F source
    rcases le_or_gt (physical σ V y) 0 with h|h
    · rw [signedReaction_of_nonpos _ h]
    · have hsl := (level d).trans_lt h
      rw [signedReaction_of_pos _ h, sourceReaction_eq_amplitude_power]
      exact (Real.rpow_pos_of_pos (sourceAmplitude_branch_properties d.adm hsl).1 _).le
  have eq (x) : physical σ V x = ∫ y, rieszKernel N α (x-y)*F y := hf x
  intro x
  rw [eq x]
  have hnn : 0 ≤ᵐ[volume] fun y => rieszKernel N α (x-y)*F y :=
    .of_forall fun y => mul_nonneg (rieszKernel_nonneg d.adm.alpha_pos d.adm.alpha_lt_N _) (nn y)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun e => hz ?_)
  have e0 := (integral_eq_zero_iff_of_nonneg_ae hnn (hi.2 x)).mp e.symm
  have ef : F =ᵐ[volume] 0 := by
    filter_upwards [e0,volume.ae_ne x] with y hy hne
    exact (mul_eq_zero.mp hy).resolve_left
      (rieszKernel_pos_of_ne_zero d.adm.alpha_pos d.adm.alpha_lt_N (sub_ne_zero.mpr hne.symm)).ne'
  apply physical_injective σ
  funext z
  rw [eq z]
  have h0 : physical σ (0 : WeightedRadial N σ) z = 0 := by simp [physical]
  rw [h0]
  refine (integral_congr_ae ?_).trans (integral_zero (Space N) ℝ)
  filter_upwards [ef] with y hy
  simp [hy]

end TF45Base
end
end PartRegularPos

section PartRegular
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive
open TfcTf000.Sub45NewtonSourceAsymptotics
variable {N : ℕ} {α p q σ : ℝ}

theorem regularFixed (d : Domain N α p q) (hs : 0<σ) (hs' : (N:ℝ)*(2-p)/p<σ)
    (V : WeightedRadial N σ) (hf : Fixed N α p q (physical σ V)) (hz : V≠0) :
    Regular N α p q (physical σ V) := by
  obtain ⟨hpos,hi,hj⟩ := regularPos d hs hs' V hf hz
  obtain ⟨γ,C,D,hg,hc,hd,hp,hD,hm⟩ := movingSlope d hs hs' V hpos
  have hcont := physical_continuous σ V
  have hrad := fun x y : Space N => @physical_radial N σ V x y
  refine regularBase d hf hcont hpos hrad ?_ hi hj
  exact moving d.adm.alpha_pos d.adm.alpha_lt_N hg hc hd hp hD hcont hpos (physicalDecay hs V)
    hrad hj hf hm (fun x y h => by unfold source; rw [h])
end TF45Base
end
end PartRegular
end Prior45BaseRegular
