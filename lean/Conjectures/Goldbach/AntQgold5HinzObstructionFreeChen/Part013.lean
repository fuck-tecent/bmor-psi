import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part012
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part008
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part011
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part000
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

section
namespace GoldbachDot.HinzMitsuiFiniteAngle
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
open HinzMitsuiGridResidue HinzMitsuiGridBundle HinzMitsuiUnweightedSector HinzMitsuiGridIdeals
open HinzMitsuiSectorPartialSummation
open scoped Classical BigOperators Interval
open Set MeasureTheory

noncomputable def realFrequency (t : ℝ) : ℂ := 2*(Real.pi:ℂ)*Complex.I*(t:ℂ)

theorem wave_deriv (t x : ℝ) : HasDerivAt (wave t) (realFrequency t*wave t x) x := by
  have h := ((hasDerivAt_id (x:ℂ)).const_mul (realFrequency t)).cexp
  change HasDerivAt (fun u:ℝ=>Complex.exp (realFrequency t*(u:ℂ))) _ x
  simpa only [id_eq,mul_one,one_mul,mul_comm,wave,realFrequency] using h.comp_ofReal

theorem wave_norm (t x : ℝ) : ‖wave t x‖=1 := by
  have hh : 2*(Real.pi:ℂ)*Complex.I*(t:ℂ)*(x:ℂ) =
      ((2*Real.pi*t*x:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [wave,hh,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero]

theorem realFrequency_norm (t : ℝ) : ‖realFrequency t‖=2*Real.pi*|t| := by
  simp [realFrequency,Real.norm_eq_abs]

theorem mulChar_norm_le {R : Type*} [CommRing R] [Finite R]
    (ψ : MulChar R ℂ) (x : R) : ‖ψ x‖≤1 := by
  by_cases hx : IsUnit x
  · let := Fintype.ofFinite Rˣ
    have hh := Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity (χ:=ψ) hx.unit)
    simpa [hx.unit_spec] using hh.le
  · rw [MulChar.map_nonunit ψ hx,norm_zero]; norm_num

theorem residueGrid_angle_weight {m : ℕ} [NeZero m] {r s Y : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hY : 1≤Y)
    (p : ZMod m × ZMod m) (t : ℝ) :
    let hY₀ := zero_le_one.trans hY
    let G := ((bounded Y).attach).filter (fun J=>residueIndex m (representative ht hn hr hY₀ J)=p)
    let a (J : {J // J∈bounded Y}) := rawAngle r s (representative ht hn hr hY₀ J)
    ‖(∑ J∈G,wave t (a J)) -
      ((idealDensity r s*Y/(m:ℝ)^2:ℝ):ℂ)*(∫ u in (0:ℝ)..1,wave t u)‖≤
      (1+17*Real.sqrt Y/m)*(1+2*Real.pi*|t|) := by
  dsimp only
  let hY₀ := zero_le_one.trans hY
  let G := ((bounded Y).attach).filter (fun J=>residueIndex m (representative ht hn hr hY₀ J)=p)
  let a (J : {J // J∈bounded Y}) := rawAngle r s (representative ht hn hr hY₀ J)
  have hθ (J : {J // J∈bounded Y}) : a J∈Ico 0 1 :=
    (canonical_spec ht hn hr J.1 ((mem_bounded hY₀).mp J.2).1).2.2
  have hw : Continuous (wave t) := continuous_iff_continuousAt.mpr fun x=>(wave_deriv t x).continuousAt
  have hdisc (u : ℝ) (hu : u∈Icc 0 1) :
      |prefixCount G a u-(idealDensity r s*Y/(m:ℝ)^2)*u|≤1+17*Real.sqrt Y/m := by
    have hG : prefixCount G a u=((gridIdeals r s Y u m p.1.val p.2.val).card:ℝ) :=
      bundle_prefix_count ht hn hr hY₀ p
    rw [hG,show idealDensity r s*Y/(m:ℝ)^2*u=idealDensity r s*Y*u/(m:ℝ)^2 by ring]
    exact grid_prefix_count ht hn hr hY hu.1 hu.2 m (Nat.pos_of_ne_zero (NeZero.ne m))
      p.1.val p.2.val p.2.val_lt.le
  exact compare_sum G a _ _ _ (fun J _=>hθ J) hdisc (wave t) (fun x=>realFrequency t * wave t x)
    (wave_deriv t) (continuous_const.mul hw) (by rw [wave_norm])
    (fun x _=>by rw [norm_mul,wave_norm,mul_one,realFrequency_norm])

 


theorem nonprincipal_angular_ideal_estimate {r s Y : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hY : 1≤Y)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) (t : ℝ) :
    let m := (modulusCard Q:ℝ)
    ‖∑ J∈bounded Y,twistedIdeal ht hn hr ψ t J‖≤
      m^2*(1+17*Real.sqrt Y/m)*(1+2*Real.pi*|t|) := by
  dsimp only
  let m := modulusCard Q
  have hm : 0<m := Nat.card_pos
  letI : NeZero m := ⟨hm.ne'⟩
  let P := ZMod m × ZMod m
  let hY₀ := zero_le_one.trans hY
  let S := (bounded Y).attach
  let b (J : {J // J∈bounded Y}) := representative ht hn hr hY₀ J
  let g (J : {J // J∈bounded Y}) : P := residueIndex m (b J)
  let a (J : {J // J∈bounded Y}) := rawAngle r s (b J)
  let χ (p : P) := ψ (gridQuotient Q p)
  let avg : ℂ := ((idealDensity r s*Y/(m:ℝ)^2:ℝ):ℂ)*(∫ u in (0:ℝ)..1,wave t u)
  let W (p : P) := ∑ J∈S.filter (fun J=>g J=p),wave t (a J)
  have hW (p : P) : ‖W p-avg‖≤(1+17*Real.sqrt Y/m)*(1+2*Real.pi*|t|) :=
    residueGrid_angle_weight ht hn hr hY p t
  have hχ : (∑ p : P,χ p)=0 := by
    simp only [χ,gridQuotient_val]
    exact grid_residue_sum_zero Q ψ hψ
  have hactual :
      (∑ J∈S,χ (g J)*wave t (a J)) = ∑ J∈bounded Y, twistedIdeal ht hn hr ψ t J := by
    have he (J : {J // J∈bounded Y}) : χ (g J)*wave t (a J) = twistedIdeal ht hn hr ψ t J.1 := by
      rw [twistedIdeal,dite_eq_left ((mem_bounded hY₀).mp J.2).1]
      unfold χ g a residueIndex
      rw [gridQuotient_int]
      rfl
    simp only [S,he,Finset.sum_attach]
  have hgroup : (∑ J∈S,χ (g J)*wave t (a J)) = ∑ p : P,χ p*W p := by
    calc
      _ = ∑ p : P,∑ J∈S.filter (fun J=>g J=p),χ (g J)*wave t (a J) :=
        (Finset.sum_fiberwise_of_maps_to (g:=g) (s:=S) (t:=Finset.univ)
          (fun _ _=>Finset.mem_univ _) _).symm
      _ = _ := by
        refine Finset.sum_congr rfl (fun p _=>?_)
        unfold W
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun J hJ=>by rw [(Finset.mem_filter.mp hJ).2])
  have hzero : (∑ p : P,χ p*avg)=0 := by rw [←Finset.sum_mul,hχ,zero_mul]
  have hsubtract : (∑ p : P,χ p*W p)=∑ p : P,χ p*(W p-avg) := by
    simp only [mul_sub,Finset.sum_sub_distrib,hzero,sub_zero]
  rw [←hactual,hgroup,hsubtract]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _p : P,(1+17*Real.sqrt Y/m)*(1+2*Real.pi*|t|) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul]
      simpa using mul_le_mul (mulChar_norm_le ψ _) (hW p) (norm_nonneg _) zero_le_one
    _ = _ := by
      simp [P,Fintype.card_prod,ZMod.card,m,nsmul_eq_mul,pow_two,mul_assoc]

end GoldbachDot.HinzMitsuiFiniteAngle

end

section
namespace GoldbachDot.HinzMitsuiFiniteContinuation
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzDivisorMoment
open HinzMitsuiGridResidue HinzMitsuiFiniteAngle HinzMitsuiUnweightedSector
open HinzMitsuiNormGrouping HinzAbelContinuation
open Filter Asymptotics
open scoped Classical BigOperators

noncomputable def twistedCoeff {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ J∈normFiber n,twistedIdeal ht hn hr ψ t J

noncomputable def finiteConstant (Q : Ideal GI) (t : ℝ) : ℝ :=
  let m := (modulusCard Q:ℝ)
  (m^2+17*m)*(1+2*Real.pi*|t|)

theorem summatory_twisted {r s X : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 0≤X) {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (t : ℝ) :
    summatory (twistedCoeff ht hn hr ψ t) X =
      ∑ J∈bounded X,twistedIdeal ht hn hr ψ t J :=
  group_by_norm hX _

theorem twisted_sqrt_bound {r s X : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) (t : ℝ) :
    ‖summatory (twistedCoeff ht hn hr ψ t) X‖≤finiteConstant Q t*Real.sqrt X := by
  rw [summatory_twisted ht hn hr (zero_le_one.trans hX)]
  have hm : 0<(modulusCard Q:ℝ) := by exact_mod_cast (Nat.card_pos : 0<Nat.card (GI ⧸ Q))
  have hs : 1≤Real.sqrt X := Real.one_le_sqrt.mpr hX
  refine (nonprincipal_angular_ideal_estimate ht hn hr hX Q ψ hψ t).trans ?_
  unfold finiteConstant
  dsimp only
  let m : ℝ := modulusCard Q
  change m^2*(1+17*Real.sqrt X/m)*(1+2*Real.pi*|t|) ≤ (m^2+17*m)*(1+2*Real.pi*|t|)*Real.sqrt X
  have he : m^2*(1+17*Real.sqrt X/m)=m^2+17*m*Real.sqrt X := by field_simp [show m≠0 from hm.ne']
  rw [he,show (m^2+17*m)*(1+2*Real.pi*|t|)*Real.sqrt X =
    ((m^2+17*m)*Real.sqrt X)*(1+2*Real.pi*|t|) by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : m^2≤m^2*Real.sqrt X := le_mul_of_one_le_right (sq_nonneg _) hs
  nlinarith only [hh]

theorem twisted_O {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) (t : ℝ) :
    (fun n : ℕ=>∑ j∈Finset.Icc 1 n,twistedCoeff ht hn hr ψ t j)
      =O[atTop] (fun n : ℕ=>(n:ℝ)^((1:ℝ)/2)) := by
  refine IsBigO.of_bound (finiteConstant Q t) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hN
  have hh := twisted_sqrt_bound ht hn hr (X:=(n:ℝ)) (by exact_mod_cast hN) Q ψ hψ t
  simpa [summatory,Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hh

theorem twistedCoeff_summable {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (t : ℝ)
    {z : ℂ} (hz : 1<z.re) : LSeriesSummable (twistedCoeff ht hn hr ψ t) z := by
  apply LSeriesSummable_of_sum_norm_bigO (r:=1) _ zero_le_one hz
  refine IsBigO.of_bound (17+|idealDensity r s|) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hN
  have hN' : (1:ℝ)≤n := by exact_mod_cast hN
  have hN0 : (0:ℝ)≤n := Nat.cast_nonneg _
  have hc : ((bounded n).card:ℝ)≤(17+|idealDensity r s|)*n := by
    have hh:=sector_prefix_count ht hn hr hN' zero_le_one le_rfl
    rw [sector_one ht hn hr hN0,mul_one,abs_le] at hh
    have hsq : Real.sqrt (n:ℝ)≤n := (Real.sqrt_le_iff).mpr ⟨hN0,by nlinarith⟩
    have hx := mul_le_mul_of_nonneg_right (le_abs_self (idealDensity r s)) hN0
    nlinarith
  have hrow (m : ℕ) : ‖twistedCoeff ht hn hr ψ t m‖≤(normFiber m).card := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _J∈normFiber m,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro J hJ
        rw [twistedIdeal,dite_eq_left (mem_normFiber.mp hJ).1,twistedValue,norm_mul,wave_norm,mul_one]
        exact mulChar_norm_le ψ _
      _ = _ := by simp
  have hsum : (∑ m∈Finset.Icc 1 n,((normFiber m).card:ℝ))=((bounded n).card:ℝ) := by
    have hh := group_by_norm hN0 (fun _=>(1:ℂ))
    simp only [Nat.floor_natCast,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  rw [Real.rpow_one,Real.norm_of_nonneg hN0,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _))]
  exact (Finset.sum_le_sum (fun m _=>hrow m)).trans (hsum ▸ hc)

theorem finite_angular_holomorphic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) (t : ℝ) :
    DifferentiableOn ℂ (continued (twistedCoeff ht hn hr ψ t)) {z : ℂ | (1:ℝ)/2<z.re} :=
  continued_differentiable _ (by norm_num) (twisted_O ht hn hr Q ψ hψ t)

theorem finite_angular_agrees {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) (t : ℝ)
    {z : ℂ} (hz : 1<z.re) :
    continued (twistedCoeff ht hn hr ψ t) z=LSeries (twistedCoeff ht hn hr ψ t) z :=
  continued_agrees _ (by norm_num) (by linarith)
    (twistedCoeff_summable ht hn hr ψ t hz) (twisted_O ht hn hr Q ψ hψ t)

theorem finite_angular_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) (t : ℝ)
    {z : ℂ} (hz : (1:ℝ)/2<z.re) :
    ‖continued (twistedCoeff ht hn hr ψ t) z‖≤‖z‖*(finiteConstant Q t/(z.re-1/2)) := by
  apply continued_bound _ hz
  intro x hx
  rw [←Real.sqrt_eq_rpow]
  exact twisted_sqrt_bound ht hn hr hx.le Q ψ hψ t

end GoldbachDot.HinzMitsuiFiniteContinuation

end

section
namespace GoldbachDot.HinzMitsuiFiniteEuler
open HinzGoldenEuler HinzVaughan HinzMitsuiAngle HinzMitsuiShifted
open HinzMitsuiFiniteAngle HinzMitsuiFiniteContinuation HinzMitsuiNormGrouping
open scoped Classical NumberField BigOperators

local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (1:ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩

local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem twistedIdeal_one {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1) :
    twistedIdeal ht hn hr ψ t ⊤=1 := by
  have hp (x : ℝ) : GoldenTypeI.σ x (1:GI)=1 := by
    simp [GoldenTypeI.σ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [twistedIdeal_generator ht hn hr ψ hperiod (a:=1)
    (by simp [hp]) Ideal.span_singleton_one,twistedValue,map_one,map_one,rawAngle,hp,hp]
  simp [wave]

theorem twistedIdeal_norm_le {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (J : Ideal GI) :
    ‖twistedIdeal ht hn hr ψ t J‖≤1 := by
  by_cases hj : J=⊥
  · subst J; simp [twistedIdeal]
  · rw [twistedIdeal,dite_eq_left hj,twistedValue,norm_mul,wave_norm,mul_one]
    exact mulChar_norm_le ψ _

 

theorem weightedTransport (wG : Ideal GI→ℂ)
    (hm : ∀ I J,wG (I*J)=wG I*wG J) (h1 : wG ⊤=1) (h0 : wG ⊥=0)
    (hw : ∀ I, ‖wG I‖≤1) (z : ℂ) (hz : 1<z.re) :
    HasProd (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)=>
      (1-wG (toGoldenIdeals P.asIdeal)*(Ideal.absNorm P.asIdeal:ℂ)^(-z))⁻¹)
      (∑' J : Ideal GI,wG J*(Ideal.absNorm J:ℂ)^(-z)) ∧
    Summable (fun J : Ideal GI=>‖wG J*(Ideal.absNorm J:ℂ)^(-z)‖) := by
  let w (J : Ideal (𝓞 K)) := wG (toGoldenIdeals J)
  have hm' (I J : Ideal (𝓞 K)) : w (I*J)=w I*w J := by
    change wG ((I*J).map ringTransport.symm.toRingHom)=_
    rw [Ideal.map_mul,hm]
    rfl
  have h1' : w ⊤=1 := by
    change wG ((⊤ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom)=1
    rw [Ideal.map_top,h1]
  have h0' : w ⊥=0 := by
    change wG ((⊥ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom)=0
    rw [Ideal.map_bot,h0]
  have hw' (J : Ideal (𝓞 K)) : ‖w J‖≤1 := hw _
  refine ⟨?_,?_⟩
  · have hp := DedekindZetaZeroFree.AbelianQuotient.weightedIdealEulerProduct_hasProd K w hm' h1' h0' hw' z hz
    have he : (∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I:ℂ)^(-z)) =
        ∑' J : Ideal GI,wG J*(Ideal.absNorm J:ℂ)^(-z) := by
      rw [←toGoldenIdeals.tsum_eq]
      simp [w,transport_absNorm]
    exact he ▸ hp
  · apply toGoldenIdeals.summable_iff.mp
    change Summable (fun J : Ideal (𝓞 K) => ‖w J * (Ideal.absNorm (toGoldenIdeals J):ℂ)^(-z)‖)
    simpa only [transport_absNorm] using
      (DedekindZetaZeroFree.AbelianQuotient.weightedIdealSummability K w hm' h1' h0' hw' z hz)

theorem weightedCoeff_tsum (w : Ideal GI→ℂ) (h0 : w ⊥=0) (z : ℂ)
    (hS : Summable (fun J : Ideal GI=>‖w J*(Ideal.absNorm J:ℂ)^(-z)‖)) :
    (∑' J : Ideal GI,w J*(Ideal.absNorm J:ℂ)^(-z))=
      LSeries (fun n=>∑ J∈normFiber n,w J) z := by
  let N := Ideal.absNorm (S := GI)
  let e := Equiv.sigmaFiberEquiv N
  let q (J : Ideal GI) := w J * (Ideal.absNorm J : ℂ)^(-z)
  have hsum : Summable q := hS.of_norm
  have hσ : Summable (fun x : Σ n, {J : Ideal GI // N J = n} => q x.2.1) :=
    hsum.comp_injective e.injective
  rw [← e.tsum_eq]
  change (∑' x : Σ n, {J : Ideal GI // N J = n}, q x.2.1) = _
  rw [hσ.tsum_sigma' (fun n => hsum.comp_injective Subtype.val_injective)]
  apply tsum_congr
  intro n
  by_cases hn0 : n = 0
  · subst n
    rw [LSeries.term_zero]
    have hzero : ∀ J : {J : Ideal GI // N J = 0}, q J.1 = 0 := by
      intro J
      have hj : (J:Ideal GI) = ⊥ := Ideal.absNorm_eq_zero_iff.mp J.2
      simp [q,hj,h0]
    simp [hzero]
  · rw [LSeries.term_of_ne_zero hn0]
    have hN : (↑n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hh (J : {J : Ideal GI // N J = n}) :
        q J.1 = w J.1 * (n:ℂ)^(-z) := by
      dsimp [q]
      rw [show Ideal.absNorm J.1 = n from J.2]
    simp_rw [hh]
    rw [tsum_mul_right]
    have he : (∑' J : {J : Ideal GI // N J = n}, w J.1) =
        ∑ J ∈ normFiber n, w J := by
      have hf : ∀ J : Ideal GI, N J = n ↔ J ∈ normFiber n := by
        intro J
        rw [mem_normFiber]
        refine ⟨fun h => ⟨?_, h⟩, And.right⟩
        intro hj
        exact hn0 (h.symm.trans (by simp [N,hj]))
      let E : {J : Ideal GI // N J = n} ≃ {J // J ∈ normFiber n} :=
        Equiv.subtypeEquivRight hf
      calc
        _ = ∑' J : {J // J ∈ normFiber n}, w J.1 :=
            E.tsum_eq (fun J : {J // J ∈ normFiber n} => w J.1)
        _ = _ := by
          rw [tsum_fintype]
          change (∑ J ∈ (normFiber n).attach, w J.1) = _
          exact Finset.sum_attach _ _
    rw [he, div_eq_mul_inv, Complex.cpow_neg]

 

theorem finiteAngular_hasProd {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1)
    (z : ℂ) (hz : 1<z.re) :
    HasProd (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K)=>
      (1-twistedIdeal ht hn hr ψ t (toGoldenIdeals P.asIdeal)*
        (Ideal.absNorm P.asIdeal:ℂ)^(-z))⁻¹)
      (HinzAbelContinuation.continued (twistedCoeff ht hn hr ψ t) z) := by
  let w := twistedIdeal ht hn hr ψ t
  have h0 : w ⊥=0 := by simp [w,twistedIdeal]
  obtain ⟨hP,hS⟩ := weightedTransport w (twistedIdeal_mul ht hn hr ψ hperiod)
    (twistedIdeal_one ht hn hr ψ hperiod) h0 (twistedIdeal_norm_le ht hn hr ψ) z hz
  rw [weightedCoeff_tsum w h0 z hS] at hP
  rw [finite_angular_agrees ht hn hr Q ψ hψ t hz]
  exact hP

end GoldbachDot.HinzMitsuiFiniteEuler

end

section
namespace GoldbachDot.HinzMitsuiFiniteSquare
open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiModes
open scoped Classical

theorem twistedIdeal_square {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (J : Ideal GI) :
    (twistedIdeal ht hn hr ψ t J)^2=twistedIdeal ht hn hr (ψ^2) (2*t) J := by
  by_cases hJ : J=⊥
  · subst J; simp [twistedIdeal]
  rw [twistedIdeal,dite_eq_left hJ,twistedIdeal,dite_eq_left hJ,twistedValue,twistedValue,
    mul_pow, wave_double,pow_two ψ,MulChar.mul_apply,pow_two (ψ _)]

theorem compatible_squared {t : ℝ} {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (h : ψ (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1) :
    (ψ^2) (Ideal.Quotient.mk Q (periodUnit : GI))*wave (2*t) 1=1 := by
  have hh := congrArg (fun z:ℂ=>z^2) h
  simpa only [mul_pow,wave_double,one_pow,pow_two ψ,MulChar.mul_apply,
    show (ψ (Ideal.Quotient.mk Q (periodUnit:GI)))^2=
      ψ (Ideal.Quotient.mk Q (periodUnit:GI))*ψ (Ideal.Quotient.mk Q (periodUnit:GI)) by ring] using hh

 


theorem principal_compatible_is_integer {t : ℝ} {Q : Ideal GI}
    (h : (1 : MulChar (GI ⧸ Q) ℂ) (Ideal.Quotient.mk Q (periodUnit : GI))*wave t 1=1) :
    ∃ k : ℤ, t=k := by
  have hunit := periodUnit.isUnit.map (Ideal.Quotient.mk Q)
  rw [MulChar.one_apply hunit,one_mul] at h
  obtain ⟨j,hj⟩ := wave_eq_one_iff.mp h
  exact ⟨j,by simpa using hj⟩

theorem principalTwist_generator_eq_angular {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} {k : ℤ} (htk : t=k) {J : Ideal GI} (hJ : J≠⊥)
    (hunit : IsUnit (Ideal.Quotient.mk Q (canonicalGenerator ht hn hr J hJ))) :
    twistedIdeal ht hn hr (1 : MulChar (GI ⧸ Q) ℂ) t J=idealMode ht hn hr k J := by
  rw [twistedIdeal,dite_eq_left hJ,twistedValue,MulChar.one_apply hunit,one_mul,
    idealMode,dite_eq_left hJ]
  simp [htk,wave,phase]

end GoldbachDot.HinzMitsuiFiniteSquare

end

section
namespace GoldbachDot.HinzFiniteConductor
open scoped Classical

 

theorem finite_surjective_units {R S : Type*} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) (hsur : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  classical
  intro u
  obtain ⟨x,hx⟩ := hsur (u:S)
  obtain ⟨m,n,hmn,he⟩ := (Set.finite_univ : (Set.univ : Set R).Finite).exists_lt_map_eq_of_forall_mem
    (f:=fun n : ℕ=>x^n) (fun _=>Set.mem_univ _)
  let k:=n-m
  have hk : 1≤k := by dsimp [k]; omega
  let t:=x^k
  let e:=t^(m+1)
  have ht : x^m*t=x^m := by dsimp [t,k]; rw [←pow_add,Nat.add_sub_of_le hmn.le]; exact he.symm
  have hj : m≤k*(m+1) := by nlinarith [Nat.mul_le_mul_right (m+1) hk]
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hj
  have her : e=x^m*x^l := by dsimp [e,t]; rw [←pow_mul,hl,pow_add]
  have het : e*t=e := by rw [her,show x^m*x^l*t=(x^m*t)*x^l by ring,ht]
  have htp (j:ℕ) : e*t^j=e := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,←mul_assoc,ih,het]
  have hei : e*e=e := htp (m+1)
  have feT : f t=1 := by
    have hh:=congrArg f ht
    simp only [map_mul,map_pow,hx] at hh
    apply ((u.isUnit.pow m).mul_left_cancel)
    simpa only [mul_one] using hh
  have fe : f e=1 := by dsimp [e]; rw [map_pow,feT,one_pow]
  let y:=x^(k-1)
  have hxy : x*y=t := by dsimp [y,t]; rw [←pow_succ']; congr 1; omega
  have hz : e*(1-e)=0 := by rw [mul_sub,mul_one,hei,sub_self]
  have hc : (1-e)*(1-e)=1-e := by linear_combination hei
  have huv : (x*e+(1-e))*(y*e+(1-e))=1 := by
    calc
      _ = (x*y)*(e*e)+(x+y)*(e*(1-e))+(1-e)*(1-e) := by ring
      _ = 1 := by rw [hxy,hei,hz,hc,mul_zero,add_zero,mul_comm t,het]; ring
  let v : Rˣ := ⟨x*e+(1-e),y*e+(1-e),huv,(mul_comm _ _).trans huv⟩
  refine ⟨v,Units.ext ?_⟩
  change f (x*e+(1-e)) = (u:S)
  simp only [map_add,map_mul,map_sub,map_one,fe,hx,mul_one,sub_self,add_zero]

variable {R : Type*} [CommRing R]

noncomputable def ur {q d : Ideal R} (h : q≤d) : (R ⧸ q)ˣ →* (R ⧸ d)ˣ :=
  Units.map (Ideal.Quotient.factor h).toMonoidHom

theorem ur_surj {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d) : Function.Surjective (ur h) :=
  finite_surjective_units _ (Ideal.Quotient.factor_surjective h)

noncomputable def Induces {q d : Ideal R} (h : q≤d)
    (χ : MulChar (R ⧸ q) ℂ) (ψ : MulChar (R ⧸ d) ℂ) : Prop :=
  ψ.toUnitHom.comp (ur h)=χ.toUnitHom

theorem factors_of_ker {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d) (χ : MulChar (R ⧸ q) ℂ)
    (hk : (ur h).ker ≤ χ.toUnitHom.ker) : ∃ ψ : MulChar (R ⧸ d) ℂ, Induces h χ ψ := by
  let E:=MonoidHom.liftOfSurjective _ (ur_surj h) ⟨_,hk⟩
  have he : E.comp (ur h)=χ.toUnitHom := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨MulChar.ofUnitHom E,?_⟩
  unfold Induces
  simpa only [MulChar.toUnitHom_eq,MulChar.ofUnitHom_eq,Equiv.apply_symm_apply] using he

theorem ur_trans {q d e : Ideal R} (h : q≤d) (h' : d≤e) :
    (ur h').comp (ur h)=ur (h.trans h') := by
  ext u
  change Ideal.Quotient.factor h' (Ideal.Quotient.factor h (u:R ⧸ q)) =
    Ideal.Quotient.factor (h.trans h') (u:R ⧸ q)
  exact Ideal.Quotient.factor_comp_apply h h' _

theorem induces_trans {q d e : Ideal R} (h : q≤d) (h' : d≤e)
    {χ : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ} {ρ : MulChar (R ⧸ e) ℂ}
    (hχ : Induces h χ ψ) (hψ : Induces h' ψ ρ) : Induces (h.trans h') χ ρ := by
  unfold Induces at *
  rw [←ur_trans h h',←MonoidHom.comp_assoc,hψ,hχ]

 

theorem induced_unique {q d : Ideal R} (h : q≤d)
    {χ χ' : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ}
    (ha : Induces h χ ψ) (hb : Induces h χ' ψ) : χ=χ' :=
  MulChar.equivToUnitHom.injective (ha.symm.trans hb)
theorem induces_self {q : Ideal R} (χ : MulChar (R ⧸ q) ℂ) : Induces (le_refl q) χ χ := by
  unfold Induces ur
  rw [Ideal.Quotient.factor_eq]
  rfl

 


theorem descend {d : Ideal R} [Finite (R ⧸ d)] (ψ : MulChar (R ⧸ d) ℂ)
    (hp : ¬GoldenGauss.PrimitiveOnCongruenceKernels ψ) :
    ∃ (e : Ideal R) (h : d≤e) (ρ : MulChar (R ⧸ e) ℂ),
      Induces h ψ ρ ∧ Nat.card (R ⧸ e)<Nat.card (R ⧸ d) := by
  unfold GoldenGauss.PrimitiveOnCongruenceKernels at hp
  push_neg at hp
  obtain ⟨J,hJ,htrivial⟩ := hp
  let e:=J.comap (Ideal.Quotient.mk d)
  have hde : d≤e := by
    intro a ha
    change Ideal.Quotient.mk d a∈J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact J.zero_mem
  have hmem (v : R ⧸ d) : v∈J ↔ Ideal.Quotient.factor hde v=0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective v
    change a∈e ↔ _
    rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨ρ,hρ⟩ := factors_of_ker hde ψ (by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    apply Units.ext
    change ψ (u : R ⧸ d) = 1
    apply htrivial u
    apply (hmem _).mpr
    rw [map_sub,map_one]
    have h : Ideal.Quotient.factor hde (u:R ⧸ d)=1 :=
      congrArg (fun v:(R⧸e)ˣ=>(v:R⧸e)) hu
    rw [h,sub_self])
  have hs := Ideal.Quotient.factor_surjective hde
  let : Finite (R ⧸ e) := Finite.of_surjective _ hs
  let : Fintype (R ⧸ d) := Fintype.ofFinite _
  let : Fintype (R ⧸ e) := Fintype.ofFinite _
  refine ⟨e,hde,ρ,hρ,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _ hs
  intro hinj
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  exact hv0 (hinj (((hmem v).mp hv).trans (map_zero _).symm))

 


theorem exists_primitive_inducing (q : Ideal R) [Finite (R ⧸ q)] (χ : MulChar (R ⧸ q) ℂ) :
    ∃ (d : Ideal R) (h : q≤d) (ψ : MulChar (R ⧸ d) ℂ),
      Induces h χ ψ ∧ GoldenGauss.PrimitiveOnCongruenceKernels ψ := by
  classical
  let P (n : ℕ) := ∃ (d : Ideal R) (h : q≤d) (ψ : MulChar (R ⧸ d) ℂ),
      Induces h χ ψ ∧ Nat.card (R ⧸ d)=n
  have hP : ∃ n,P n := ⟨_,q,le_refl q,χ,induces_self χ,rfl⟩
  obtain ⟨d,h,ψ,hχ,heq⟩ := Nat.find_spec hP
  refine ⟨d,h,ψ,hχ,?_⟩
  by_contra hnp
  let : Finite (R ⧸ d) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective h)
  obtain ⟨e,hde,ρ,hρ,hsmall⟩ := descend ψ hnp
  have hmin:= Nat.find_min' hP (show P (Nat.card (R ⧸ e)) from
    ⟨e,h.trans hde,ρ,induces_trans h hde hχ hρ,rfl⟩)
  omega

 

theorem induces_apply_unit {q d : Ideal R} (h : q≤d)
    {χ : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ} (hc : Induces h χ ψ)
    (n : R) (hn : IsUnit (Ideal.Quotient.mk q n)) :
    χ (Ideal.Quotient.mk q n)=ψ (Ideal.Quotient.mk d n) := by
  obtain ⟨u,hu⟩ := hn
  have hh := congrArg (fun f : (R ⧸ q)ˣ →* ℂˣ=>(f u:ℂ)) hc
  change ψ (Ideal.Quotient.factor h (u:R ⧸ q))=χ (u:R ⧸ q) at hh
  rw [hu,Ideal.Quotient.factor_mk] at hh
  exact hh.symm
end GoldbachDot.HinzFiniteConductor

end
