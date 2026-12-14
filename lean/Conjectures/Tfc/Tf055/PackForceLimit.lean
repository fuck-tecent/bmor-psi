import Conjectures.Tfc.Tf055.PackSGap
import Conjectures.Tfc.Tf055.PackNullEL
import Conjectures.Tfc.Tf055.PackNegative
import Conjectures.Tfc.Tf055.PackKernel
import Conjectures.Tfc.Tf055.PackForceEq
import Conjectures.Tfc.Tf055.PackSApprox

-- Conjectures.Tfc.Tf055.ForceCompact
section UnitConjecturesTfcTf055ForceCompact
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology Tf051Proof
namespace TF55

variable {N : ℕ} {p t : ℝ} {f : Profile N}

private lemma shiftForce {g V : Profile N} (hm : MemLp g 2 volume) (hn : massL2 g = 1)
    (hi : Integrable (fun x => V x*g x^2) volume) (C : ℝ) :
    Integrable (fun x => (V x+C)*g x^2) volume ∧
      (∫ x,(V x+C)*g x^2) = (∫ x,V x*g x^2)+C := by
  simp only [massL2,lebesgue,sq_abs] at hn
  simp only [add_mul]
  refine ⟨hi.add (hm.integrable_sq.const_mul C),?_⟩
  rw [integral_add hi (hm.integrable_sq.const_mul C),integral_const_mul,hn,mul_one]

theorem forceCompact (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) {h : ℕ → Profile N} {e : ℕ → ℝ} (te : Tendsto e atTop (𝓝 0))
    (hh : ∀ i, MemLp (h i) 2 volume ∧ massL2 (h i)=1 ∧
      FiniteNearForm (h i) ∧ Integrable (fun x=>pot p t f x*h i x^2) volume ∧
      (∫ x,pot p t f x*h i x^2) ≤ e i+criticalForm (h i))
    (ho : Tendsto (fun i=>Dot042.dot f (h i)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Profile N,
      TF45.Strong (h ∘ φ) v ∧ Mode p t f v := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  obtain ⟨c,C,hc,_,hg⟩ := potGrowth hn hp hu ht hf
  obtain ⟨hm,hmu⟩ := indices hp hu
  have hq : (N:ℝ) < (N:ℝ)/(2/p-1) :=
    (lt_div_iff₀ (sub_pos.mpr hm)).mpr (by nlinarith)
  let V := fun x => pot p t f x + C
  have hv : ∀ᵐ x ∂volume,c*(1+‖x‖)^((N:ℝ)/(2/p-1)-(N:ℝ)) ≤ V x :=
    hg.mono fun _ hx => sub_le_iff_le_add.mp hx.1
  have step (i : ℕ) : TF45.Test 0 (e i+C) V (h i) := by
    obtain ⟨hh',hh1,hnear,hi,hle⟩ := hh i
    obtain ⟨ii,ie⟩ := shiftForce hh' hh1 hi C
    refine ⟨le_rfl,hN,hh',hh1,ii,fun _ => ⟨hnear,?_⟩,fun h' => (lt_irrefl _ h').elim⟩
    unfold V
    rw [ie]
    linarith
  have te' : Tendsto (fun i => e i+C) atTop (𝓝 C) := by simpa using te.add_const C
  obtain ⟨φ,hφ,v,hs,hnf,hi,hb⟩ := TF45.recover (W:=fun _=>V) (V:=V)
    (show 1 ≤ N by omega) (sub_pos.mpr hq) hc tendsto_const_nhds te' (fun _=>hv)
    (.of_forall fun _ => tendsto_const_nhds) step
  refine ⟨φ,hφ,v,hs,?_⟩
  have hor : Dot042.dot f v=0 :=
    tendsto_nhds_unique (TF45.strongPair hf.l2 (fun i => (hh (φ i)).1) hs)
      (ho.comp hφ.tendsto_atTop)
  have iv : Integrable (fun x=>pot p t f x*v x^2) volume := by
    apply (hi.sub (hs.mem.integrable_sq.const_mul C)).congr
    filter_upwards with x
    simp only [V,Pi.sub_apply]
    ring
  obtain ⟨hd,_,hl⟩ := stable hn hp hu ht hf hs.mem hor hnf iv
  refine ⟨hd,hs.unit,hor,iv,le_antisymm ?_ ?_⟩
  · unfold V at hb
    rw [(shiftForce hs.mem hs.unit iv C).2] at hb
    linarith
  · have cp := coef_pos N hp hu ht
    exact sub_nonneg.mp ((show 0 ≤ 2/p*coef N p t*(Dot042.testPair (2/p) f v)^2
      by positivity).trans hl)
end TF55
end UnitConjecturesTfcTf055ForceCompact

-- Conjectures.Tfc.Tf055.ForceFatou
section UnitConjecturesTfcTf055ForceFatou
open MeasureTheory Filter Topology TfcTf000 AlphaZero CriticalProfile
open Dot042 (Domain)
namespace TF55
variable {N : ℕ} {m L : ℝ} {f g : Profile N} {u : ℕ → Profile N}

private theorem nearFatou {F : ℕ → Profile N} {G : Profile N}
    (hi : ∀ i, Integrable (F i) volume) (hp : ∀ i x, 0 ≤ F i x)
    (mg : AEStronglyMeasurable G volume) (pg : ∀ x, 0 ≤ G x)
    (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (G x)))
    (hl : Tendsto (fun i => ∫ x, F i x) atTop (𝓝 L)) :
    Integrable G volume ∧ (∫ x,G x) ≤ L := by
  let H := fun i x => ENNReal.ofReal (F i x)
  have hm i : AEMeasurable (H i) volume := (hi i).aemeasurable.ennreal_ofReal
  have he (i) : (∫⁻ x, H i x) = ENNReal.ofReal (∫ x, F i x) :=
    (ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall (hp i))).symm
  have hu := lintegral_liminf_le' (u:=atTop) hm
  simp_rw [he,(ENNReal.tendsto_ofReal hl).liminf_eq] at hu
  have hlim : (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal L :=
    le_trans (lintegral_mono fun x => (ENNReal.tendsto_ofReal (ht x)).liminf_eq.ge) hu
  have ig : Integrable G volume :=
    ⟨mg,(hasFiniteIntegral_iff_ofReal (.of_forall pg)).mpr (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  have hL := ge_of_tendsto' hl (fun i => integral_nonneg (hp i))
  refine ⟨ig,(ENNReal.ofReal_le_ofReal_iff hL).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal ig (.of_forall pg)]
  exact hlim

private theorem forceCorr (hf : Domain m f) (hd : ∀ i, Domain m (u i))
    (hb : ∀ i, ∀ᵐ x ∂volume, |u i x| ≤ 3*f x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i=>u i x) atTop (𝓝 (g x))) (z : Space N) :
    Tendsto (fun i => correlation (u i) z) atTop (𝓝 (correlation g z)) ∧
      ∀ i, |correlation (u i) z| ≤ 9*correlation f z := by
  have bound (i : ℕ) : ∀ᵐ x ∂volume, ‖u i x*u i (x-z)‖ ≤ 9*(f x*f (x-z)) := by
    filter_upwards [hb i,(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae (hb i)]
      with x hx hy
    rw [Real.norm_eq_abs,abs_mul,sub_eq_add_neg]
    exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq (by ring)
  have hi : Integrable (fun x => 9*(f x*f (x-z))) volume := (correlation_integrable hf.l2 z).const_mul 9
  constructor
  · unfold correlation lebesgue
    refine tendsto_integral_of_dominated_convergence _ (fun i =>
      (correlation_integrable (hd i).l2 z).aestronglyMeasurable) hi bound ?_
    filter_upwards [ht,(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae ht]
      with x hx hy
    simp only [sub_eq_add_neg]
    exact hx.mul hy
  intro i
  rw [← Real.norm_eq_abs,correlation,correlation,←integral_const_mul]
  exact norm_integral_le_of_norm_le hi (bound i)

private theorem farInt (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hf : Domain m f) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation f z) volume := by
  refine (farPair_int hn hm hu hf hf).congr (.of_forall fun z => ?_)
  change farPair f f z = criticalFarKernel N 0 z * correlation f z
  rw [farPair,correlation,lebesgue,←integral_add_right_eq_self (fun x=> f x*f (x-z)) z]
  simp only [add_sub_cancel_right]

theorem forceFatou (hn : 2 ≤ N) (hm : 1 < m) (hu : m < 2) (hf : Domain m f)
    (hd : ∀ i, Domain m (u i)) (hb : ∀ i, ∀ᵐ x ∂volume, |u i x| ≤ 3*f x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun i=>u i x) atTop (𝓝 (g x))) (hg : MemLp g 2 volume)
    (hl : Tendsto (fun i=>criticalForm (u i)) atTop (𝓝 L)) :
    FiniteNearForm g ∧ L ≤ criticalForm g := by
  have hc := forceCorr hf hd hb ht
  have hm' : Tendsto (fun i => massL2 (u i)) atTop (𝓝 (massL2 g)) := by
    simpa only [correlation_zero] using (hc 0).1
  have he : Tendsto (fun i => farCorrelationIntegral 0 (u i)) atTop (𝓝 (farCorrelationIntegral 0 g)) := by
    unfold farCorrelationIntegral lebesgue
    refine tendsto_integral_of_dominated_convergence _
      (fun i => (farInt hn hm hu (hd i)).aestronglyMeasurable)
      ((farInt hn hm hu hf).const_mul 9) ?_ (.of_forall fun z => (hc z).1.const_mul _)
    intro i
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Dot042.far_nn N z),mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hc z).2 i) (Dot042.far_nn N z)
  have hs := sphereCoefficient_pos (show 1 ≤ N by omega)
  let a := firstCoefficient N
  let b := sphereCoefficient N
  have hl' : Tendsto (fun i => ∫ x,nearIntegrand (u i) x) atTop
      (𝓝 ((a*massL2 g+farCorrelationIntegral 0 g/b-L)*(2*b))) := by
    refine ((((hm'.const_mul a).add (he.div_const b)).sub hl).mul_const (2*b)).congr ?_
    intro i
    change (a*massL2 (u i)+farCorrelationIntegral 0 (u i)/b-criticalForm (u i))*(2*b) =
      nearTranslationIntegral 0 (u i)
    unfold criticalForm a b
    field_simp
    ring
  have hmeas : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  have tm (z : Space N) : Tendsto (fun i => nearIntegrand (u i) z) atTop (𝓝 (nearIntegrand g z)) := by
    simp only [nearIntegrand,translationError_eq hg,translationError_eq (hd _).l2]
    exact ((hm'.const_mul 2).sub ((hc z).1.const_mul 2)).const_mul _
  obtain ⟨h1,h2⟩ := nearFatou (F:=fun i=>nearIntegrand (u i)) (G:=nearIntegrand g)
    (fun i => (hd i).near) (fun i => criticalNearIntegrand_nonneg 0 (u i))
    (hmeas.mul (continuous_translationError hg).measurable).aestronglyMeasurable
    (criticalNearIntegrand_nonneg 0 g) tm hl'
  refine ⟨h1,?_⟩
  have h3 := (div_le_iff₀ (mul_pos two_pos hs)).mpr h2
  change nearTranslationIntegral 0 g/(2*b) ≤ a*massL2 g+farCorrelationIntegral 0 g/b-L at h3
  unfold criticalForm
  unfold a b at h3
  linarith only [h3]
end TF55
end UnitConjecturesTfcTf055ForceFatou

-- Conjectures.Tfc.Tf055.ForceLimit
section UnitConjecturesTfcTf055ForceLimit
open MeasureTheory Filter Topology TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 (Domain mixed)
namespace TF55
variable {N : ℕ} {p t C : ℝ} {f g r z : Profile N} {d u : ℕ → Profile N}

private noncomputable def work (p t : ℝ) (f d u : Profile N) (x : Space N) :=
  evalue p t f x*(f+d) x + pot p t f x*d x*(f+d) x + f x^(2/p-1)*u x*(f+d) x

private theorem workInt {d u : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t) (hf : Champion p t f)
    (hd : Domain (2/p) d) (hb : ∀ᵐ x ∂volume, |d x| ≤ 2*f x)
    (he : Forced p t 0 0 f d u) (hr : ∀ᵐ x ∂volume, |u x| ≤ C)
    (hm : AEStronglyMeasurable u volume) :
    Integrable (work p t f d u) volume ∧ (∫ x, work p t f d u x) = criticalForm (f+d) := by
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  let v := f+d
  have hv : Domain (2/p) v := df.add hd
  obtain ⟨_,i,l⟩ := forceInt hn hp hu ht hf hv
  obtain ⟨iv,ev⟩ := evalueInt hn hp hu ht hf hv i l
  have ic := (forcePot hn hp hu ht hf hv hd.l2 hb).1
  have ik : Integrable (fun x=>f x^(2/p-1)*u x*v x) volume := by
    refine (i.abs.const_mul C).mono' (((hf.l2.aemeasurable.pow_const _).mul
      hm.aemeasurable).mul hv.l2.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hr] with x hx
    simp only [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (abs_nonneg _)).trans_eq (by ring)
  have ij : Integrable (fun x=>evalue p t f x*v x+pot p t f x*d x*v x) volume := iv.add ic
  refine ⟨ij.add ik,?_⟩
  change (∫ x,evalue p t f x*v x+pot p t f x*d x*v x+f x^(2/p-1)*u x*v x) = criticalForm v
  rw [integral_add ij ik,integral_add iv ic,ev]
  obtain ⟨hl,hh⟩ := indices hp hu
  have h := Dot042.mixed_diff (by omega : 1 ≤ N) (zero_lt_one.trans hl) hh hv df
    hd hv (t:=1) (fun x=>by simp [v])
  have e := Dot042.energy_expand (by omega) (zero_lt_one.trans hl) hh hv hv (-1)
  have ez : Dot042.perturb v v (-1) = 0 := by
    ext; simp [Dot042.perturb,P2Mass.amplitude]
  have eq : criticalForm (0 : Profile N) = 0 := by
    simp [criticalForm,nearTranslationIntegral,farCorrelationIntegral,translationError,
      correlation,massL2,TfcTf000.translate]
  rw [ez,eq] at e
  linarith [he v hv]

private theorem workBound {a b c f d u : ℝ} (hf : 0 ≤ f) (hd : |d| ≤ 2*f)
    (hu : |u| ≤ C) :
    |a*(f+d)+b*d*(f+d)+c*u*(f+d)| ≤ 3*|a*f|+6*|b*f*f|+3*C*|c*f| := by
  have hh : |f+d| ≤ 3*f := (abs_add_le _ _).trans (by rw [abs_of_nonneg hf]; linarith)
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg hf]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
  · simp only [abs_mul,abs_of_nonneg hf]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hh
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · simp only [abs_mul,abs_of_nonneg hf]
    have hC := (abs_nonneg _).trans hu
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hh
      (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem workEq (ht : 0 < t) (hf : ∀ᵐ x ∂volume, 0 < f x)
    (hg : ∀ᵐ x ∂volume, 0 < g x) (eg : ∀ᵐ x ∂volume, g x=f x*(1+z x))
    (hrem : ∀ᵐ x ∂volume, r x=rem4 (2/p) t (coef N p t) ((2/p)/(2*(2-2/p)))
      (f x^(2-2/p)) (f x^(2-2/p)*Real.log (f x)) 0 0 (z x))
    (g2 : massL2 g=1) (g1 : (∫ x, g x^(2/p))=1) (gt : Proper t g) :
    (∫ x, work p t f (g-f) r x) = J t f+t*entropy g := by
  let A := J t f-coef N p t
  have eq : (∫ x, work p t f (g-f) r x) =
      ∫ x, A*|g x|^2+coef N p t*g x^(2/p)+t*ent (g x) := by
    apply integral_congr_ae
    filter_upwards [hf,hg,eg,hrem] with x hx hy h e
    have hz : g x/f x-1 = z x := by rw [h]; field_simp; ring
    have h1 := remScalar (2/p) t 0 0 (coef N p t) ((2/p)/(2*(2-2/p))) (J t f) hx hy
    rw [hz,← e] at h1
    have h2 : g x^(2/p-1)*g x=g x^(2/p) := by
      rw [← Real.rpow_add_one hy.ne',sub_add_cancel]
    simp only [work,evalue,pot,Pi.add_apply,Pi.sub_apply,abs_of_pos hy,ent,A]
    linear_combination -(g x)*h1 + coef N p t*h2
  have i1 : Integrable (fun x=>g x^(2/p)) volume := by
    by_contra h
    exact one_ne_zero (g1.symm.trans (integral_undef h))
  change (∫ x, |g x|^2) = 1 at g2
  have i2 : Integrable (fun x=>|g x|^2) volume := by
    by_contra h
    exact one_ne_zero (g2.symm.trans (integral_undef h))
  have i : Integrable (fun x=>A*|g x|^2+coef N p t*g x^(2/p)) volume :=
    (i2.const_mul A).add (i1.const_mul _)
  rw [eq,integral_add i ((gt ht.ne').const_mul t),integral_add (i2.const_mul A)
    (i1.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul,g2,g1]
  unfold entropy A
  ring

set_option maxHeartbeats 800000 in
theorem forceLimit (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hd : ∀ i, Domain (2/p) (d i))
    (hb : ∀ i, ∀ᵐ x ∂volume, |d i x| ≤ 2*f x)
    (he : ∀ i, Forced p t 0 0 f (d i) (u i)) (hr : ∀ i, ∀ᵐ x ∂volume, |u i x| ≤ C)
    (hm : ∀ i, AEStronglyMeasurable (u i) volume)
    (td : ∀ᵐ x ∂volume, Tendsto (fun i=>d i x) atTop (𝓝 (g x-f x)))
    (tr : ∀ᵐ x ∂volume, Tendsto (fun i=>u i x) atTop (𝓝 (r x)))
    (hz : ∀ᵐ x ∂volume, |z x|≤1/2) (hg : ∀ᵐ x ∂volume, g x=f x*(1+z x))
    (hrem : ∀ᵐ x ∂volume, r x=rem4 (2/p) t (coef N p t) ((2/p)/(2*(2-2/p)))
      (f x^(2-2/p)) (f x^(2-2/p)*Real.log (f x)) 0 0 (z x))
    (gm : AEStronglyMeasurable g volume) (g2 : massL2 g=1) (g1 : (∫ x, g x^(2/p))=1)
    (gt : Proper t g) : Base p g ∧ localLq (2/p) g=1 ∧ J t f ≤ J t g := by
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have fp := positive hn hp hu ht hf
  have gp : ∀ᵐ x ∂volume, 0 < g x := by
    filter_upwards [fp,hg,hz] with x hx hy h
    rw [hy]
    exact mul_pos hx (by linarith [(abs_le.mp h).1])
  have gb : ∀ᵐ x ∂volume, ‖g x‖ ≤ 3*f x := by
    filter_upwards [gp,fp,hg,hz] with x hx hy h e
    rw [Real.norm_eq_abs,abs_of_pos hx,h,mul_comm (f x)]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp e).2]) hy.le
  have gl2 : MemLp g 2 volume := (hf.l2.const_mul (3:ℝ)).mono' gm gb
  have glq : MemLp g (ENNReal.ofReal (2/p)) volume := (hf.lm.const_mul (3:ℝ)).mono' gm gb
  have w i := workInt hn hp hu ht hf (hd i) (hb i) (he i) (hr i) (hm i)
  obtain ⟨_,ii,ll⟩ := forceInt hn hp hu ht hf df
  have iv := (evalueInt hn hp hu ht hf df ii ll).1
  have ic := (forcePot hn hp hu ht hf df hf.l2 (C:=1)
    (fp.mono fun x hx=>by simp [abs_of_pos hx])).1
  let H := fun x => 3*|evalue p t f x*f x|+6*|pot p t f x*f x*f x|+3*C*|f x^(2/p-1)*f x|
  have hi : Integrable H volume :=
    ((iv.abs.const_mul 3).add (ic.abs.const_mul 6)).add (ii.abs.const_mul _)
  have hl : Tendsto (fun i=>∫ x, work p t f (d i) (u i) x) atTop
      (𝓝 (∫ x, work p t f (g-f) r x)) := by
    refine tendsto_integral_of_dominated_convergence H
      (fun i=>(w i).1.aestronglyMeasurable) hi ?_ ?_
    · intro i
      filter_upwards [fp,hb i,hr i] with x hx hy h
      rw [Real.norm_eq_abs]
      exact workBound hx.le hy h
    · filter_upwards [td,tr] with x hx hy
      simp only [work,Pi.add_apply,Pi.sub_apply]
      exact ((tendsto_const_nhds.mul (tendsto_const_nhds.add hx)).add
        ((tendsto_const_nhds.mul hx).mul (tendsto_const_nhds.add hx))).add
        ((tendsto_const_nhds.mul hy).mul (tendsto_const_nhds.add hx))
  rw [workEq ht fp gp hg hrem g2 g1 gt] at hl
  have hl' := hl.congr ( fun i=>(w i).2)
  have hv : ∀ i, ∀ᵐ x ∂volume, |(f+d i) x| ≤ 3*f x := by
    intro i
    filter_upwards [fp,hb i] with x hx hy
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hx]
    linarith
  have tv : ∀ᵐ x ∂volume, Tendsto (fun i=>(f+d i) x) atTop (𝓝 (g x)) := by
    filter_upwards [td] with x hx
    simpa using (tendsto_const_nhds (x:=f x)).add hx
  obtain ⟨h₁,h₂⟩ := indices hp hu
  obtain ⟨near,ge⟩ := forceFatou hn h₁ h₂ df (fun i=>df.add (hd i)) hv tv gl2 hl'
  refine ⟨⟨gp.mono fun _ h=>h.le,glq,gl2,g2,near⟩,?_,le_sub_iff_add_le.mpr ge⟩
  refine Eq.trans (integral_congr_ae ?_) g1
  filter_upwards [gp] with x hx
  simp only [absPow,abs_of_pos hx]

end TF55
end UnitConjecturesTfcTf055ForceLimit
