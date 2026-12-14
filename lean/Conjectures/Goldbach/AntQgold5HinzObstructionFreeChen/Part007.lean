import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part006
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section
namespace GoldbachDot.HinzMitsuiUnweightedSector
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
open HinzMitsuiSectorIdeals HinzMitsuiSectorDiscrepancy HinzMitsuiSectorArea
open scoped Classical BigOperators Interval
open Set MeasureTheory

noncomputable def idealDensity (r s : ℝ) := Real.log (r^2)/(r-s)

theorem mem_sector_canonical {r s Y v : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 0≤Y) {J : Ideal GI} (hJ : J∈bounded Y) :
    J∈sectorIdeals r s Y v ↔
      rawAngle r s (canonicalGenerator ht hn hr J ((mem_bounded hY).mp hJ).1)<v := by
  let hJ₀ := ((mem_bounded hY).mp hJ).1
  have hspec := canonical_spec ht hn hr J hJ₀
  constructor
  · rintro h
    obtain ⟨_,a,ha,hap,haa,hav⟩:=Finset.mem_filter.mp h
    have he := (existsUnique_angular_generator ht hn hr J hJ₀).unique ⟨ha,hap,haa⟩ hspec
    rw [←he]
    exact hav
  · intro h
    exact Finset.mem_filter.mpr ⟨hJ,canonicalGenerator ht hn hr J hJ₀,hspec.1,hspec.2.1,hspec.2.2,h⟩

theorem sector_one {r s Y : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hY : 0≤Y) :
    sectorIdeals r s Y 1=bounded Y := by
  apply Finset.filter_eq_self.mpr
  intro J hJ
  let hJ₀ := ((mem_bounded hY).mp hJ).1
  have h := canonical_spec ht hn hr J hJ₀
  exact ⟨_,h.1,h.2.1,h.2.2,h.2.2.2⟩

theorem sector_zero (r s Y : ℝ) : sectorIdeals r s Y 0=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro J hJ
  obtain ⟨_,a,ha,hap,haa,hav⟩ := Finset.mem_filter.mp hJ
  exact not_lt_of_ge haa.1 hav

theorem slope_le {r s v : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hv : v≤1) :
    sectorSlope r v≤15 := by
  have hrr : r*r=1+r := by linear_combination r*ht-hn
  have hrl : r≤2 := by nlinarith
  have hp : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hl : 2*Real.log (r^2)*v≤2*Real.log (r^2) := by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hv)]
  have h2 : 0<r^2 := by positivity
  have hrepr : Real.exp (2*Real.log (r^2))=r^4 := by
    rw [show 2*Real.log (r^2)=Real.log (r^2)+Real.log (r^2) by ring,Real.exp_add,Real.exp_log h2]
    ring
  have hr4 : r^4≤(2:ℝ)^4 := pow_le_pow_left₀ (by linarith) hrl _
  have hev := (Real.exp_le_exp.mpr hl).trans (hrepr ▸ hr4)
  dsimp [sectorSlope]
  linarith

 


theorem sector_prefix_count {r s Y v : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (hv : 0≤v) (hv1 : v≤1) :
    |((sectorIdeals r s Y v).card:ℝ)-idealDensity r s*Y*v|≤17*Real.sqrt Y := by
  rcases eq_or_lt_of_le hv with rfl | hp
  · simp [sector_zero,Real.sqrt_nonneg]
  let P := Real.log (r^2)
  let d := r-s
  let C := sectorSlope r v
  let N := ⌈15*Real.sqrt Y⌉₊
  have hY0 : 0<Y := zero_lt_one.trans_le hY
  have hd1 : 1≤d := by dsimp [d]; linarith
  have hd : 0<d := zero_lt_one.trans_le hd1
  have hP : 0<P := Real.log_pos (by nlinarith)
  have hC : 0<C := slope_pos hr hp
  have hN₁ : 15*Real.sqrt Y≤(N:ℝ) := Nat.le_ceil _
  have hN₂ : (N:ℝ)<15*Real.sqrt Y+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : C*Real.sqrt Y≤d*N :=
    ((mul_le_mul_of_nonneg_right (slope_le ht hn hr hv1) (Real.sqrt_nonneg Y)).trans hN₁).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg N) hd1)
  have hcard := sector_card_eq ht hn hr hY0.le hp hv1 N hN
  have hE := angular_slice_discrepancy hY0.le hC hd (fun b=>s*b) N
  have hArea := integral_slice_area (Y:=Y) (d:=d) (T:=P*v) (U:=(N:ℝ)) hY0 hd
    (mul_pos hP hp) (show (Real.exp (2*(P*v))-1)*Real.sqrt Y≤d*N by
      simpa only [C,sectorSlope,P,mul_assoc] using hN)
  have harea : (∫ b in 0..(N:ℝ), max 0 (HinzMitsuiSectorFibers.sliceTop Y (d*b) - d*b/C))=
      idealDensity r s*Y*v := by
    have hArea' : (∫ b in 0..(N:ℝ), max 0 (HinzMitsuiSectorFibers.sliceTop Y (d*b) - d*b/C))=
        Y*(P*v)/d := by
      simpa only [rawLength,C,sectorSlope,P,mul_assoc] using hArea
    rw [hArea']
    unfold idealDensity P d
    ring
  rw [harea] at hE
  rw [hcard,Nat.cast_sum]
  change |(∑ b∈Finset.range N, ((sectorFiber r s Y v b).card:ℝ)) - _| ≤ _
  have hrhs : (N:ℝ)+Real.sqrt Y≤17*Real.sqrt Y := by
    have hs : 1≤Real.sqrt Y := Real.one_le_sqrt.mpr hY
    linarith
  exact hE.trans hrhs

 

theorem sector_interval_count {r s Y u v : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (hu : 0≤u) (huv : u≤v) (hv : v≤1) :
    |(((sectorIdeals r s Y v) \ (sectorIdeals r s Y u)).card:ℝ)-
      idealDensity r s*Y*(v-u)|≤34*Real.sqrt Y := by
  have hsub : sectorIdeals r s Y u ⊆ sectorIdeals r s Y v := by
    intro J hJ
    obtain ⟨hB,a,ha,hp,haa,hu'⟩ := Finset.mem_filter.mp hJ
    exact Finset.mem_filter.mpr ⟨hB,a,ha,hp,haa,hu'.trans_le huv⟩
  have hN := Finset.card_le_card hsub
  have hc := Finset.card_sdiff_of_subset hsub
  rw [hc,Nat.cast_sub hN]
  have h₁:=sector_prefix_count ht hn hr hY hu (huv.trans hv)
  have h₂:=sector_prefix_count ht hn hr hY (hu.trans huv) hv
  rw [show ((sectorIdeals r s Y v).card:ℝ)-↑(sectorIdeals r s Y u).card-
    idealDensity r s*Y*(v-u) = (((sectorIdeals r s Y v).card:ℝ)-idealDensity r s*Y*v)-
    (((sectorIdeals r s Y u).card:ℝ)-idealDensity r s*Y*u) by ring]
  exact (abs_sub _ _).trans (by linarith)

end GoldbachDot.HinzMitsuiUnweightedSector

end

section
namespace GoldbachDot.HinzAbelContinuation
open Filter Asymptotics MeasureTheory
open scoped BigOperators Topology
open Set

noncomputable def summatory (a : ℕ → ℂ) (x : ℝ) : ℂ :=
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem summatory_locallyIntegrable (a : ℕ → ℂ) :
    LocallyIntegrableOn (summatory a) (Ioi (0:ℝ)) := by
  classical
  apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro K _ hK
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := ∑ n ∈ Finset.Icc 1 ⌊B⌋₊, ‖a n‖
  have hmeas : Measurable (summatory a) := by
    unfold summatory
    exact (measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, a n)).comp Nat.measurable_floor
  refine (integrableOn_const hK.measure_lt_top.ne (C:=M)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hh : ⌊x⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono (hB hx)
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  have h := Finset.mem_Icc.mp hn
  exact Finset.mem_Icc.mpr ⟨h.1,h.2.trans hh⟩

noncomputable def continued (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * mellin (summatory a) (-s)

 

theorem continued_differentiable (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n => (n : ℝ)^r) :
    DifferentiableOn ℂ (continued a) {s | r < s.re} := by
  intro s hs
  change r < s.re at hs
  have htop : summatory a =O[atTop] (· ^ (-(-r))) := by
    simp only [neg_neg]
    exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)
  have hb : summatory a =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx
    have hz : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
    simp [summatory,hz]
  have hbot : summatory a =O[𝓝[>] (0:ℝ)] (· ^ (-((-s).re-1))) :=
    (isBigO_zero _ _).congr' hb.symm (EventuallyEq.rfl)
  have hdiff := mellin_differentiableAt_of_isBigO_rpow (summatory_locallyIntegrable a) htop
    (by simpa using neg_lt_neg hs) hbot (by linarith : (-s).re-1 < (-s).re)
  exact (differentiableAt_id.mul (hdiff.comp s differentiableAt_id.neg)).differentiableWithinAt

theorem continued_as_integral (a : ℕ → ℂ) (s : ℂ) :
    continued a s = s * ∫ t in Ioi (1:ℝ), summatory a t * (t:ℂ)^(-(s+1)) := by
  rw [continued,mellin]
  congr 1
  have hsubset : Ici (1:ℝ) ⊆ Ioi 0 := fun _ hx => mem_Ioi.mpr ((show (0:ℝ)<1 by norm_num).trans_le (mem_Ici.mp hx))
  calc
    _ = ∫ t in Ici (1:ℝ), (t:ℂ)^(-s-1) • summatory a t := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsubset
      intro t ht
      have hlt : t < 1 := lt_of_not_ge ht.2
      have hz : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      simp [summatory,hz]
    _ = _ := by
      rw [integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change (t:ℂ)^(-s-1) • summatory a t = summatory a t * (t:ℂ)^(-(s+1))
      rw [smul_eq_mul, mul_comm, show -s-1 = -(s+1) by ring]

theorem continued_agrees (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hS : LSeriesSummable a s)
    (hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n => (n : ℝ)^r) :
    continued a s = LSeries a s := by
  rw [LSeries_eq_mul_integral a hr hs hS hO,continued_as_integral]
  rfl

theorem continued_bound (a : ℕ → ℂ) {r C : ℝ} {s : ℂ} (hs : r < s.re)
    (hA : ∀ x : ℝ, 1 < x → ‖summatory a x‖ ≤ C * x^r) :
    ‖continued a s‖ ≤ ‖s‖ * (C/(s.re-r)) := by
  rw [continued_as_integral,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let f (x : ℝ) := summatory a x * (x:ℂ)^(-(s+1))
  let g (x : ℝ) := C * x^(r - s.re - 1)
  have hg : IntegrableOn g (Ioi (1:ℝ)) := by
    dsimp [g]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith : r-s.re-1 < -1) zero_lt_one).const_mul C
  have hf (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : ‖f x‖ ≤ g x := by
    have hx' : 0 < x := zero_lt_one.trans hx
    dsimp [f,g]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx']
    calc
      _ ≤ (C*x^r) * x^(-(s+1)).re := mul_le_mul_of_nonneg_right (hA x hx) (by positivity)
      _ = _ := by
        rw [mul_assoc,← Real.rpow_add hx']
        congr 1
        simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
        ring
  have hgi : (∫ x in Ioi (1:ℝ), g x) = C/(s.re-r) := by
    dsimp [g]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : r-s.re-1 < -1) zero_lt_one,
        Real.one_rpow]
    rw [show r-s.re-1+1 = -(s.re-r) by ring]
    simp [div_eq_mul_inv]
    rw [show r-s.re = -(s.re-r) by ring, inv_neg, mul_neg, neg_neg]
  rw [← hgi]
  exact norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hf)

end GoldbachDot.HinzAbelContinuation

end

section
namespace GoldbachDot.HinzMitsuiNormGrouping
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiUnweightedSector
open HinzAbelContinuation
open scoped Classical BigOperators
open Filter Asymptotics

theorem normI_eq_absNorm (J : Ideal GI) : normI J=(Ideal.absNorm J:ℝ) := by
  rw [normI,Ideal.absNorm_eq_natCard]

noncomputable def normFiber (n : ℕ) : Finset (Ideal GI) :=
  (bounded n).filter (fun J=>Ideal.absNorm J=n)

theorem mem_normFiber {n : ℕ} {J : Ideal GI} :
    J∈normFiber n ↔ J≠⊥ ∧ Ideal.absNorm J=n := by
  rw [normFiber,Finset.mem_filter,mem_bounded (Nat.cast_nonneg n),normI_eq_absNorm]
  constructor
  · exact fun ⟨⟨h₀,_⟩,he⟩=>⟨h₀,he⟩
  · rintro ⟨h₀,rfl⟩
    exact ⟨⟨h₀,le_rfl⟩,rfl⟩

 

theorem group_by_norm {X : ℝ} (hX : 0≤X) (f : Ideal GI→ℂ) :
    (∑ n∈Finset.Icc 1 ⌊X⌋₊, ∑ J∈normFiber n,f J) = ∑ J∈bounded X,f J := by
  have hmap (J : Ideal GI) (hJ : J ∈ bounded X) :
      Ideal.absNorm J ∈ Finset.Icc 1 ⌊X⌋₊ := by
    obtain ⟨h₀,hN⟩ := (mem_bounded hX).mp hJ
    have hN₁ := HinzDivisorEnergy.normI_ge_one h₀
    rw [normI_eq_absNorm] at hN hN₁
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hN₁,(Nat.le_floor_iff hX).mpr hN⟩
  have hF (n : ℕ) (hn : n∈Finset.Icc 1 ⌊X⌋₊) :
      normFiber n=(bounded X).filter (fun J=>Ideal.absNorm J=n) := by
    ext J; rw [mem_normFiber,Finset.mem_filter,mem_bounded hX,normI_eq_absNorm]
    constructor
    · rintro ⟨h₀,rfl⟩
      exact ⟨⟨h₀,(Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hn).2⟩,rfl⟩
    · rintro ⟨⟨h₀,_⟩,he⟩
      exact ⟨h₀,he⟩
  calc
    _ = ∑ n∈Finset.Icc 1 ⌊X⌋₊, ∑ J∈(bounded X).filter (fun J=>Ideal.absNorm J=n),f J := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hF n hn]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap f

noncomputable def angularCoeff {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (n : ℕ) : ℂ := ∑ J∈normFiber n,idealMode ht hn hr k J

noncomputable def modeDensity (r s : ℝ) (k : ℤ) : ℝ :=
  if k=0 then idealDensity r s else 0

noncomputable def centeredCoeff {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (n : ℕ) : ℂ := angularCoeff ht hn hr k n - (modeDensity r s k:ℂ)

theorem centered_summatory {r s X : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 0≤X) (k : ℤ) :
    summatory (centeredCoeff ht hn hr k) X =
    (∑ J∈bounded X,idealMode ht hn hr k J) - (⌊X⌋₊:ℂ)*(modeDensity r s k:ℂ) := by
  unfold summatory centeredCoeff
  rw [Finset.sum_sub_distrib,Finset.sum_const,Nat.card_Icc]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,angularCoeff,group_by_norm hX]

end GoldbachDot.HinzMitsuiNormGrouping

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiNormGrouping HinzMitsuiUnweightedSector
open MeasureTheory
open scoped Classical BigOperators Interval

set_option maxHeartbeats 900000 in
noncomputable def idealCountCoeff (n : ℕ) : ℝ := (normFiber n).card
set_option maxHeartbeats 900000 in
noncomputable def idealHarmonic (x : ℝ) : ℝ := ∑ I∈bounded x,(normI I)⁻¹

set_option maxHeartbeats 900000 in
private theorem zero_count_coeff : idealCountCoeff 0=0 := by
  have h : normFiber 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (mem_normFiber.mp hq).1 (Ideal.absNorm_eq_zero_iff.mp (mem_normFiber.mp hq).2)
  simp [idealCountCoeff,h]

set_option maxHeartbeats 900000 in
private theorem count_prefix_group {x : ℝ} (hx : 0≤x) :
    (∑ n∈Finset.Icc 0 ⌊x⌋₊,idealCountCoeff n) = ((bounded x).card:ℝ) := by
  have hcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [hcc,Finset.sum_insert (by simp),zero_count_coeff,zero_add]
  have hh := group_by_norm hx (fun _ => (1:ℂ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  unfold idealCountCoeff
  exact_mod_cast hh

set_option maxHeartbeats 900000 in
private theorem idealHarmonic_grouped {x : ℝ} (hx : 0≤x) :
    idealHarmonic x = ∑ n∈Finset.Icc 1 ⌊x⌋₊,(n:ℝ)⁻¹*idealCountCoeff n := by
  have hh := group_by_norm hx (fun I=>(((normI I)⁻¹:ℝ):ℂ))
  simp only [←Complex.ofReal_sum] at hh
  have hR := Complex.ofReal_injective hh
  unfold idealHarmonic
  rw [←hR]
  refine Finset.sum_congr rfl (fun n hn=> ?_)
  calc
    _ = ∑ _q∈normFiber n,(n:ℝ)⁻¹ := Finset.sum_congr rfl (fun q hq=>by
      rw [normI_eq_absNorm,(mem_normFiber.mp hq).2])
    _ = _ := by simp [idealCountCoeff,mul_comm]

set_option maxHeartbeats 900000 in
theorem idealHarmonic_abel {x : ℝ} (hx : 1≤x) :
    idealHarmonic x = ((bounded x).card:ℝ)/x + ∫ t in (1:ℝ)..x, ((bounded t).card:ℝ)/t^2 := by
  let f (t : ℝ) := t⁻¹
  let P (t : ℝ) := ∑ n∈Finset.Icc 0 ⌊t⌋₊,idealCountCoeff n
  have hd (t : ℝ) (ht : t∈Set.Icc (1:ℝ) x) : HasDerivAt f (-1/t^2) t :=
    by simpa only [neg_div,one_div] using hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne'
  have hc : ContinuousOn (deriv f) (Set.Icc (1:ℝ) x) := by
    have hg : ContinuousOn (fun t : ℝ=>-1/t^2) (Set.Icc 1 x) := by
      intro t ht
      have hh : Continuous (fun t : ℝ=>t^2) := continuous_id.pow 2
      exact (continuousAt_const.div hh.continuousAt
        (pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    exact hg.congr (fun t ht => (hd t ht).deriv)
  have hab := sum_mul_eq_sub_sub_integral_mul (f:=f) idealCountCoeff zero_le_one hx
    (fun t ht=>(hd t ht).differentiableAt) hc.integrableOn_Icc
  rw [←intervalIntegral.integral_of_le hx] at hab
  change (∑ n∈Finset.Ioc ⌊(1:ℝ)⌋₊ ⌊x⌋₊,f n*idealCountCoeff n) =
    f x*P x-f 1*P 1-(∫ t in (1:ℝ)..x, deriv f t*P t) at hab
  rw [Nat.floor_one] at hab
  have hI : (∫ t in (1:ℝ)..x,deriv f t*P t) =
      -(∫ t in (1:ℝ)..x,((bounded t).card:ℝ)/t^2) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    change deriv f t * P t = -(((bounded t).card:ℝ)/t^2)
    rw [(hd t ht).deriv,show P t=((bounded t).card:ℝ) from count_prefix_group (zero_le_one.trans ht.1)]
    ring
  have hPrefix1 : P 1=idealCountCoeff 1 := by
    dsimp [P]
    rw [Nat.floor_one,show Finset.Icc 0 1 = {0,1} by decide, Finset.sum_insert (by simp),zero_count_coeff,
      Finset.sum_singleton,zero_add]
  have hSet : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Ioc 1 ⌊x⌋₊) := by
    have hn : (1:ℕ)≤⌊x⌋₊ := Nat.le_floor hx
    ext n
    simp only [Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [idealHarmonic_grouped (zero_le_one.trans hx),hSet,Finset.sum_insert (by simp)]
  change f 1*idealCountCoeff 1 + (∑ n∈Finset.Ioc 1 ⌊x⌋₊,f n*idealCountCoeff n) = _
  rw [hab,hPrefix1,hI,show P x=((bounded x).card:ℝ) from count_prefix_group (zero_le_one.trans hx)]
  unfold f
  ring

set_option maxHeartbeats 900000 in
theorem idealHarmonic_eval_bound {r s x : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hx : 1≤x) :
    |idealHarmonic x-idealDensity r s*(1+Real.log x)|≤51 := by
  let κ := idealDensity r s
  let R (t : ℝ) := ((bounded t).card:ℝ)/t^2-κ*t⁻¹
  have hx₀ := zero_lt_one.trans_le hx
  have hErr (t : ℝ) (ht : 1≤t) :
      |((bounded t).card:ℝ)-κ*t|≤17*Real.sqrt t := by
    have h := sector_prefix_count htr hnm hr1 ht zero_le_one le_rfl
    rw [sector_one htr hnm hr1 (zero_le_one.trans ht),mul_one] at h
    exact h
  have hRat (t : ℝ) (ht : 1≤t) :
      R t = (((bounded t).card:ℝ)-κ*t)/t^2 := by
    dsimp only [R]
    field_simp [(zero_lt_one.trans_le ht).ne']
  have hInt (t : ℝ) (ht : t∈Set.Icc (1:ℝ) x) :
      |R t|≤17*t^(-3/2:ℝ) := by
    have ht₀ := zero_lt_one.trans_le ht.1
    rw [hRat t ht.1,abs_div,abs_of_pos (sq_pos_of_pos ht₀)]
    calc
      _ ≤ (17*Real.sqrt t)/t^2 := div_le_div_of_nonneg_right (hErr t ht.1) (sq_nonneg _)
      _ = _ := by
        rw [mul_div_assoc,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_sub ht₀]
        congr 1; norm_num
  have hG : ContinuousOn (fun t : ℝ=>(1/t^2)) (Set.Icc (1:ℝ) x) := by
    intro t ht
    have hh : Continuous (fun t : ℝ=>t^2) := continuous_id.pow 2
    exact (continuousAt_const.div hh.continuousAt
      (pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
  let P (t : ℝ) := ∑ n∈Finset.Icc 0 ⌊t⌋₊,idealCountCoeff n
  have hpInt : IntegrableOn (fun t : ℝ => (1/t^2)*P t) (Set.Icc 1 x) :=
    integrableOn_mul_sum_Icc idealCountCoeff zero_le_one hG.integrableOn_Icc
  have hpEq : Set.EqOn (fun t : ℝ=> (1/t^2)*P t) (fun t=>((bounded t).card:ℝ)/t^2) (Set.Icc 1 x) := by
    intro t ht
    change (1/t^2)*P t = ((bounded t).card:ℝ)/t^2
    rw [show P t=((bounded t).card:ℝ) from count_prefix_group (zero_le_one.trans ht.1)]
    ring
  have hpI : IntervalIntegrable (fun t=>((bounded t).card:ℝ)/t^2) volume 1 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (hpInt.congr_fun hpEq measurableSet_Icc)
  have hi : IntervalIntegrable (fun t : ℝ=>t⁻¹) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact (continuousAt_id.inv₀ (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  have hRI : IntervalIntegrable R volume 1 x := hpI.sub (hi.const_mul κ)
  have hILog : (∫ t in (1:ℝ)..x,t⁻¹)=Real.log x := by
    rw [integral_inv (by rw [Set.uIcc_of_le hx]; simp),div_one]
  have hRieq : (∫ t in (1:ℝ)..x,R t) = (∫ t in (1:ℝ)..x,((bounded t).card:ℝ)/t^2)-κ*Real.log x := by
    dsimp only [R]
    rw [intervalIntegral.integral_sub hpI (hi.const_mul κ),intervalIntegral.integral_const_mul,hILog]
  have hRI' : |∫ t in (1:ℝ)..x,R t|≤34 := by
    apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
    have hn : (0:ℝ)∉Set.uIcc (1:ℝ) x := by rw [Set.uIcc_of_le hx]; simp
    have hp : IntervalIntegrable (fun t : ℝ => 17*t^(-3/2:ℝ)) volume 1 x :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _
    refine (intervalIntegral.integral_mono_on hx hRI.abs hp hInt).trans ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (b:=x) (a:=1) (r:=-3/2) (Or.inr ⟨by norm_num,hn⟩)]
    norm_num
    have h := Real.rpow_nonneg hx₀.le (-1/2:ℝ)
    linarith
  have hEndpoint : |(((bounded x).card:ℝ)-κ*x)/x|≤17 := by
    rw [abs_div,abs_of_pos hx₀]
    apply (div_le_iff₀ hx₀).mpr
    exact (hErr x hx).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hx)) (by norm_num))
  have he : idealHarmonic x-κ*(1+Real.log x) =
      (((bounded x).card:ℝ)-κ*x)/x + ∫ t in (1:ℝ)..x,R t := by
    rw [idealHarmonic_abel hx,hRieq]
    field_simp; ring
  change |idealHarmonic x-κ*(1+Real.log x)|≤_
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzMitsuiSectorPartialSummation
open scoped Classical BigOperators Interval
open Set MeasureTheory

noncomputable def prefixCount {α : Type*} (S : Finset α) (a : α→ℝ) (t : ℝ) : ℝ :=
  ((S.filter (fun i=>a i<t)).card:ℝ)

private theorem integral_tail {a : ℝ} (ha : a∈Icc 0 1) (F : ℝ→ℂ) :
    (∫ t in (0:ℝ)..1, (Ioc a 1).indicator F t) = ∫ t in a..1,F t := by
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le ha.2,
    MeasureTheory.integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left ha.1)]

 

theorem compare_sum {α : Type*} (S : Finset α) (a : α→ℝ) (M E D : ℝ)
    (ha : ∀ i∈S, a i∈Ico 0 1)
    (hdis : ∀ t∈Icc (0:ℝ) 1, |prefixCount S a t-M*t|≤E)
    (F F' : ℝ→ℂ) (hd : ∀ t, HasDerivAt F (F' t) t)
    (hc : Continuous F') (hf₁ : ‖F 1‖≤1) (hD : ∀ t∈Icc (0:ℝ) 1, ‖F' t‖≤D) :
    ‖(∑ i∈S,F (a i))-(M:ℂ)*(∫ t in (0:ℝ)..1,F t)‖≤E*(1+D) := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t=>(hd t).continuousAt
  let H (i : α) := (Ioc (a i) 1).indicator F'
  have hH (i : α) : IntervalIntegrable (H i) volume 0 1 :=
    intervalIntegrable_iff.mpr ((hc.intervalIntegrable 0 1).def'.indicator measurableSet_Ioc)
  have hHsum : IntervalIntegrable (fun t=>∑ i∈S,H i t) volume 0 1 := by
    have he : (∑ i∈S,H i)=(fun t=>∑ i∈S,H i t) := by
      funext t; simp only [Finset.sum_apply]
    rw [←he]
    exact IntervalIntegrable.sum S (fun i _=>hH i)
  have htarget (i : α) (hi : i∈S) : (∫ t in (0:ℝ)..1, H i t)=F 1-F (a i) := by
    rw [integral_tail (Ico_subset_Icc_self (ha i hi)) F']
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hc.intervalIntegrable _ _)
  have hDsum (t : ℝ) (ht : t∈Ioc 0 1) :
      (∑ i∈S,H i t)=(prefixCount S a t:ℂ)*F' t := by
    calc
      _ = ∑ i∈S, if a i<t then F' t else 0 := by
        refine Finset.sum_congr rfl (fun i _=>?_); simp [H,Set.indicator,ht.2]
      _ = ∑ i∈S.filter (fun i=>a i<t),F' t := by rw [Finset.sum_filter]
      _ = _ := by simp [prefixCount,nsmul_eq_mul]
  let m (t : ℝ) := (t:ℂ)*F' t
  have hm : Continuous m := by unfold m; fun_prop
  have hparts : (∫ t in (0:ℝ)..1,m t)=F 1-(∫ t in (0:ℝ)..1,F t) := by
    have hh (t : ℝ) :
        HasDerivAt (fun z : ℝ=>(z:ℂ)*F z) (m t+F t) t := by
      have he : HasDerivAt (fun z : ℝ=>(z:ℂ)) (1:ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have hfun : (fun z : ℝ=>(z:ℂ)*F z)=((fun z : ℝ=>(z:ℂ)) * F) := rfl
      rw [hfun]
      simpa only [m,one_mul,add_comm] using he.mul (hd t)
    have hh' := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _=>hh t)
      ((hm.add hf).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (hm.intervalIntegrable 0 1) (hf.intervalIntegrable 0 1)] at hh'
    simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,sub_zero] at hh'
    exact eq_sub_of_add_eq hh'
  have hI : (∫ t in (0:ℝ)..1, ∑ i∈S,H i t) =
      (S.card:ℂ)*F 1-∑ i∈S,F (a i) := by
    rw [intervalIntegral.integral_finsetSum (fun i _=>hH i)]
    rw [show (∑ i∈S,∫ t in (0:ℝ)..1, H i t) = ∑ i∈S,(F 1-F (a i))
      from Finset.sum_congr rfl (fun i hi=>htarget i hi)]
    simp [Finset.sum_sub_distrib,nsmul_eq_mul]
  have hct (t : ℝ) : IntervalIntegrable (fun t=>(M:ℂ)*m t) volume 0 1 :=
    (continuous_const.mul hm).intervalIntegrable _ _
  let R (t : ℝ) := (∑ i∈S,H i t)-(M:ℂ)*m t
  have hR : (∫ t in (0:ℝ)..1,R t)=
      ((S.card:ℂ)-(M:ℂ))*F 1 - ((∑ i∈S,F (a i))-(M:ℂ)*(∫ t in (0:ℝ)..1,F t)) := by
    unfold R
    rw [intervalIntegral.integral_sub hHsum (hct 0),hI,intervalIntegral.integral_const_mul,hparts]
    ring
  have hE0 : 0≤E := (abs_nonneg _).trans (hdis 0 (by simp))
  have hD0 : 0≤D := (norm_nonneg (F' 0)).trans (hD 0 (by simp))
  have hCard : ‖(S.card:ℂ)-(M:ℂ)‖≤E := by
    have ee : prefixCount S a 1=(S.card:ℝ) := by
      unfold prefixCount
      rw [Finset.filter_eq_self.mpr fun i hi=>(ha i hi).2]
    have hh := hdis 1 (by simp)
    rw [ee,mul_one] at hh
    rwa [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hRI : ‖∫ t in (0:ℝ)..1,R t‖≤E*D := by
    have hh (t : ℝ) (ht : t∈Ioc 0 1) : ‖R t‖≤E*D := by
      have he : R t=((prefixCount S a t-M*t:ℝ):ℂ)*F' t := by
        unfold R
        rw [hDsum t ht,Complex.ofReal_sub,Complex.ofReal_mul]
        unfold m
        ring
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hdis t (Ioc_subset_Icc_self ht)) (hD t (Ioc_subset_Icc_self ht))
        (norm_nonneg _) hE0
    have hr := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (by
      rw [uIoc_of_le zero_le_one]; exact hh)
    norm_num at hr
    exact hr
  rw [show (∑ i∈S,F (a i))-(M:ℂ)*(∫ t in (0:ℝ)..1,F t)=
    ((S.card:ℂ)-(M:ℂ))*F 1-(∫ t in (0:ℝ)..1,R t) by rw [hR]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h := add_le_add (mul_le_mul hCard hf₁ (norm_nonneg _) hE0) hRI
  nlinarith only [h]

end GoldbachDot.HinzMitsuiSectorPartialSummation

end
