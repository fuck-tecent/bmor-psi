import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part062
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part067
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Complex Set AddCircle
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiAngle HinzMitsuiModes
  HinzMitsuiShifted HinzPerronPrimeOnly
open scoped Classical BigOperators
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem annular_modes_exact {r s t Y X : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (hY : 0≤Y) (hYX : Y≤X) (m : ℤ) :
    (∑ J∈primeAnnulus Y X,
      ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        fourier (T:=1) m (↑(canonicalAngle ht hn hr J):AddCircle (1:ℝ))) =
      weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) X -
      weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) Y := by
  have he (J : Ideal GI) (hJ : J∈primeAnnulus Y X) :
      ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        fourier (T:=1) m (↑(canonicalAngle ht hn hr J):AddCircle (1:ℝ)) =
      (Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ (t+(m:ℝ)) J := by
    have hb : J∈bounded X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hJ).1).1
    have hJ0 := ((mem_bounded (hY.trans hYX)).mp hb).1
    rw [canonicalAngle,dite_eq_left hJ0,mul_assoc,twist_times_integer_mode]
  rw [Finset.sum_congr rfl he,primeAnnulus,Finset.sum_sdiff_eq_sub (primesLE_mono hY hYX)]
  rfl

theorem annular_actual_finite_bound {r s B : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (hB : 0≤B) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ Y X : ℝ, 1≤Y → 1≤Real.log Y → Y≤X →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^B →
      ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
      ∀ t : ℝ, ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ m : ℤ, |t+(m:ℝ)|≤(Real.log Y)^B →
    ‖∑ J∈primeAnnulus Y X,
      ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        fourier (T:=1) m (↑(canonicalAngle ht hn hr J):AddCircle (1:ℝ))‖ ≤
      C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))) := by
  obtain ⟨k,C,hk,hC,hbound⟩ := actual_finite_theta_bound ht hn hr hB
  refine ⟨k,2*C,hk,by positivity,?_⟩
  intro Y X hY hLY hYX Q _ hQ hd ψ hψ t hp m hm
  have hy0 : 0<Y := by linarith
  have hLX : Real.log Y≤Real.log X := Real.log_le_log hy0 hYX
  have hlogpow : (Real.log Y)^B≤(Real.log X)^B :=
    Real.rpow_le_rpow (by linarith) hLX hB
  have hp' := shifted_frequency_compatible ψ hp m
  have h1 := hbound X (hY.trans hYX) (hLY.trans hLX) Q hQ (hd.trans hlogpow)
    ψ hψ (t+(m:ℝ)) (hm.trans hlogpow) hp'
  have h2 := hbound Y hY hLY Q hQ hd ψ hψ (t+(m:ℝ)) hm hp'
  have hX : 0<X := hy0.trans_le hYX
  have hExp : Real.exp (-k*Real.sqrt (Real.log X))≤Real.exp (-k*Real.sqrt (Real.log Y)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hLX) (by linarith)
  have hXL : 0≤X*Real.log X := mul_nonneg hX.le (by linarith)
  have hYY : Y*Real.log Y≤X*Real.log X := mul_le_mul hYX hLX (by linarith) hX.le
  rw [annular_modes_exact ht hn hr ψ hy0.le hYX]
  have h1' : ‖weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) X‖ ≤
      C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hXL) hC.le)
  have h2' : ‖weightedTheta (twistedIdeal ht hn hr ψ (t+(m:ℝ))) Y‖ ≤
      C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))) :=
    h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYY (Real.exp_pos _).le) hC.le)
  exact (norm_sub_le _ _).trans ((add_le_add h1' h2').trans_eq (by ring))

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Complex Set AddCircle
open HinzVaughan HinzDivisorMoment HinzMitsuiFiniteAngle HinzMitsuiModes HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiUnweightedSector HinzFejerArcTaper
open scoped Classical BigOperators
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem actual_annular_sharp_char_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ Y X : ℝ, 1≤Y → 1≤Real.log Y → Y≤X →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (N : ℕ), 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ l u : ℝ, 0≤l → l≤u → u≤1 →
      ∀ η δ : ℝ, 0<η → 0<δ →
      ‖∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        sharpTest l u t (canonicalAngle ht hn hr J)‖ ≤
      (N:ℝ)*(C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))))+
        ((idealDensity r s*(X-Y)+68*Real.sqrt X)*Real.log X)*
          ((taperRate η t/4)*δ+8/((N:ℝ)*δ^2))+
        (2*idealDensity r s*(X-Y)*η+136*Real.sqrt X)*Real.log X := by
  obtain ⟨k,C,hk,hC,hmode⟩ := annular_actual_finite_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro Y X hY hLY hYX Q _ hQ hmod ψ hψ t ht0 ht1 hperiod N hN hND l u hl hlu hu η δ hη hδ
  let w := twistedIdeal ht hn hr ψ t
  let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  have hw := HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t)
  have hx1 : 1≤X := hY.trans hYX
  have hE : 0≤E := by
    unfold E
    exact mul_nonneg hC.le (mul_nonneg (mul_nonneg (zero_le_one.trans hx1) (Real.log_nonneg hx1))
      (Real.exp_pos _).le)
  have hM := prime_arc_log_mass ht hn hr hY hYX (l:=0) (u:=1) le_rfl zero_le_one le_rfl hw
  have he : ((primeAnnulus Y X).filter (fun J=>canonicalAngle ht hn hr J∈Ico 0 1))=primeAnnulus Y X :=
    Finset.filter_eq_self.mpr (fun J hJ=>primeAnnulus_angle ht hn hr (zero_le_one.trans hY) hYX hJ)
  rw [he,sub_zero,mul_one] at hM
  have hB := actual_taper_boundary_mass (l:=l) (u:=u) (η:=η) ht hn hr hY hYX hl hlu hu hη.le hw
  apply angular_sharp_sum (N:=N) (δ:=δ) _ _ _ hN hl hu hη hδ hE
    (fun J hJ => primeAnnulus_angle ht hn hr (zero_le_one.trans hY) hYX hJ) hM ?_ hB
  intro m hm
  have hm' : (|m|:ℤ)≤(N:ℤ)-1 := by omega
  have hmR : |(m:ℝ)|≤(N:ℝ)-1 := by exact_mod_cast hm'
  have htn : |t+(m:ℝ)|≤(Real.log Y)^D := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg ht0]
    linarith
  exact hmode Y X hY hLY hYX Q hQ hmod ψ hψ t hperiod m htn

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators



theorem actual_nonprincipal_shell_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ W H Y X : ℝ, 0<W → 0<H → 1≤Y →
      1≤Real.log Y → Y≤X → X≤W*H →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (N : ℕ), 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ : ℝ, 0<η → 0<δ → ∀ j : ℤ,
      ‖∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        shellTest r W H (normI J) (canonicalAngle ht hn hr J) t j‖ ≤
      (N:ℝ)*(C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))))+
        ((idealDensity r s*(X-Y)+68*Real.sqrt X)*Real.log X)*
          ((taperRate η t/4)*δ+8/((N:ℝ)*δ^2))+
        (idealDensity r s*(X-Y)*(Real.log (X/Y)/Real.log (r^2)+3*η)+272*Real.sqrt X)*Real.log X := by
  obtain ⟨k,C,hk,hC,harc⟩ := actual_annular_sharp_char_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro W H Y X hW hH hY hLY hYX hWH Q _ hQ hmod ψ hψ t ht0 ht1 hp N hN hND η δ hη hδ j
  let l := unitClip (lowerAngle r H X-(j:ℝ))
  let u := unitClip (upperAngle r W X-(j:ℝ))
  let w := twistedIdeal ht hn hr ψ t
  let θ := canonicalAngle ht hn hr
  let F := ∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*w J)*shellTest r W H (normI J) (θ J) t j
  let G := ∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*w J)*sharpTest l u t (θ J)
  have hX : 0<X := zero_lt_one.trans_le (hY.trans hYX)
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hL : 0≤Real.log (W*H/X)/Real.log (r^2) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hX).mpr (by simpa using hWH))) hP.le
  have hwid := box_angle_width (r:=r) hW hH hX
  have hlu : l≤u := unitClip_mono (by linarith)
  have h1 := harc Y X hY hLY hYX Q hQ hmod ψ hψ t ht0 ht1 hp N hN hND
    l u (unitClip_lower _) hlu (unitClip_upper _) η δ hη hδ
  change ‖G‖≤_ at h1
  have h2 := shell_reference_error (W:=W) (H:=H) (t:=t)
    ht hn hr hY hYX hη (HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t)) j
  change ‖F-G‖≤_ at h2
  change ‖F‖≤_
  calc
    _ = ‖(F-G)+G‖ := by rw [sub_add_cancel]
    _ ≤ ‖F-G‖+‖G‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add h2 h1).trans_eq (by ring)

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators

theorem actual_nonprincipal_mesh_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ W H Y X : ℝ, 0<W → 0<H → 1≤Y →
      1≤Real.log Y → Y≤X → X≤W*H →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (M N : ℕ), 0<M → 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ Z : ℝ, 0<η → 0<δ → (X-Y)/(M:ℝ)≤Y*Z → ∀ j : ℤ,
      let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
      let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
      ‖∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        shellTest r W H (normI J) (canonicalAngle ht hn hr J) t j‖ ≤
      (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
        idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y) := by
  obtain ⟨k,C,hk,hC,hshell⟩ := actual_nonprincipal_shell_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro W H Y X hW hH hY hLY hYX hWH Q _ hQ hd ψ hψ t ht0 ht1 hp M N hM hN hND η δ Z hη hδ hZ j
  let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
  let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  let A := (N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X)
  let B := idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)
  change _≤(M:ℝ)*A+B*(X-Y)
  apply radial_partition_bound (zero_le_one.trans hY) hYX hM
  intro i hi
  let a := normMesh Y X M i
  let b := normMesh Y X M (i+1)
  have hinc := normMesh_mono hYX M
  have hym : Y≤a := (normMesh_zero Y X M).symm.le.trans (hinc (Nat.zero_le _))
  have hab : a≤b := hinc (Nat.le_succ _)
  have hbx : b≤X := (hinc (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans (normMesh_last Y X hM).le
  have ha1 := hY.trans hym
  have hb1 := ha1.trans hab
  have hx1 := hb1.trans hbx
  have hylog : Real.log Y≤Real.log a := Real.log_le_log (zero_lt_one.trans_le hY) hym
  have hlog : Real.log b≤Real.log X := Real.log_le_log (zero_lt_one.trans_le hb1) hbx
  have hpow : (Real.log Y)^D≤(Real.log a)^D :=
    Real.rpow_le_rpow (by linarith) hylog hD
  have h := hshell W H a b hW hH ha1 (hLY.trans hylog) hab (hbx.trans hWH)
    Q hQ (hd.trans hpow) ψ hψ t ht0 ht1 hp N hN (hND.trans hpow) η δ hη hδ j
  refine h.trans ?_
  have hS : 0≤S := by unfold S taperRate; positivity [Real.pi_pos]
  have hba : 0≤b-a := sub_nonneg.mpr hab
  have hDen : 0≤ idealDensity r s := by
    unfold idealDensity
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hLz := normMesh_bin_log (zero_lt_one.trans_le hY) hYX hM i hZ
  have hLA : 0≤Real.log (b/a)/Real.log (r^2)+3*η := by
    apply add_nonneg _ (by positivity)
    exact div_nonneg
      (Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le ha1)).mpr (by simpa using hab))) hP.le
  have hLZ : Real.log (b/a)/Real.log (r^2)+3*η≤Z/Real.log (r^2)+3*η :=
    ( add_le_add_left (div_le_div_of_nonneg_right hLz hP.le) _)
  have hLZ0 := hLA.trans hLZ
  have hExp : Real.exp (-k*Real.sqrt (Real.log a))≤Real.exp (-k*Real.sqrt (Real.log Y)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hylog) (neg_nonpos.mpr hk.le))
  have hSqrt := Real.sqrt_le_sqrt hbx
  have hbLog := Real.log_nonneg hb1
  have hxLog := Real.log_nonneg hx1
  have hU : C*(b*Real.log b*Real.exp (-k*Real.sqrt (Real.log a))) ≤ E := by
    unfold E
    gcongr
  have hMain : ((idealDensity r s*(b-a)+68*Real.sqrt b)*Real.log b)*S≤
      ((idealDensity r s*(b-a)+68*Real.sqrt X)*Real.log X)*S := by gcongr
  have hEdge : (idealDensity r s*(b-a)*(Real.log (b/a)/Real.log (r^2)+3*η)+272*Real.sqrt b)*Real.log b≤
      (idealDensity r s*(b-a)*(Z/Real.log (r^2)+3*η)+272*Real.sqrt X)*Real.log X := by
    gcongr
  have hE' := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg N)
  change _≤A+B*(b-a)
  calc
    _ ≤ _ := add_le_add (add_le_add hE' hMain) hEdge
    _ = _ := by unfold A B; ring

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
  HinzMitsuiFiniteAngle HinzFejerArcTaper HinzMitsuiUnweightedSector HinzScalarPrimeInputs
open scoped Classical BigOperators

theorem literal_nonprincipal_box_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ {W H : ℝ} (hW : 0<W) (hH : 0<H) (z : ℝ×ℝ),
      0<clipWidth W z.1 → 0<clipWidth H z.2 →
      ∀ Y : ℝ, 1≤Y → 1≤Real.log Y → Y≤clippedArea W H z →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (M N : ℕ), 0<M → 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ Z : ℝ, 0<η → 0<δ → (clippedArea W H z-Y)/(M:ℝ)≤Y*Z →
      let X := clippedArea W H z
      let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
      let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
      let B := (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
        idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y)
      ‖primeSum ht hn hW hH Q ψ z‖ ≤
        (idealDensity r s*Y+17*Real.sqrt Y)*((1+Real.log X/Real.log (r^2))*Real.log Y)+
        (2+Real.log (X/Y)/Real.log (r^2))*B := by
  obtain ⟨k,C,hk,hC,hmesh⟩ := actual_nonprincipal_mesh_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro W H hW hH z hW' hH' Y hY hLY hYX Q _ hQ hd ψ hψ t ht0 ht1 hp M N hM hN hND η δ Z hη hδ hZ
  let U := clipWidth W z.1
  let V := clipWidth H z.2
  let X := clippedArea W H z
  let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
  let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  let B := (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
    idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y)
  have hy : 0<Y := zero_lt_one.trans_le hY
  have hUV : U*V=X := rfl
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hDh : 0≤ idealDensity r s := by unfold idealDensity; exact div_nonneg hP.le (by linarith)
  have hlogX := Real.log_nonneg (hY.trans hYX)
  have hXY : 0≤X-Y := sub_nonneg.mpr hYX
  have hz : 0≤Z := nonneg_of_mul_nonneg_right ((div_nonneg hXY (Nat.cast_nonneg M)).trans hZ) hy
  have hX₀ : 0≤X := hy.le.trans hYX
  have hN₀ : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hB : 0≤B := by unfold B E S taperRate; positivity [Real.pi_pos]
  have hS₁ := low_primeLift_sum_bound ht hn hr hW' hH' hY (hYX.trans_eq hUV.symm) ψ
  rw [hUV] at hS₁
  have hS₂ : ‖∑ J∈primeAnnulus Y X,idealLiftCharSum ht hn hr U V ψ J‖ ≤
      (2+Real.log (X/Y)/Real.log (r^2))*B := by
    unfold idealLiftCharSum
    rw [lifted_character_shell_rearrange ht hn hr hy hYX ψ hp]
    refine (norm_sum_le _ _).trans ?_
    have hmesh' (j : ℤ) := hmesh U V Y X hW' hH' hY hLY hYX hUV.symm.le
      Q hQ hd ψ hψ t ht0 ht1 hp M N hM hN hND η δ Z hη hδ hZ j
    calc
      _ ≤ ∑ _j∈commonLifts r U V Y,B := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,wave_norm,one_mul]
        exact hmesh' j
      _ = ((commonLifts r U V Y).card:ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((commonLifts_card_bound hr hW' hH' hy (hYX.trans_eq hUV.symm)).trans_eq (by rw [hUV])) hB
  rw [literal_primeSum_split ht hn hr hW hH z hW' hH' hy.le hYX ψ]
  exact (norm_add_le _ _).trans (add_le_add hS₁ hS₂)

end RootTwoDot.HinzPerronBoxCoordinates

end
