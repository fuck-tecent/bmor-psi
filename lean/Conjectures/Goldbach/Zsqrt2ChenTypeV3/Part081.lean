import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part077
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part079
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part080
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part067
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part057
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part068
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part069

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2200000 in
abbrev unitLiftSum {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (W H : ℝ) :=
  idealLiftCharSum ht hn hr W H (1:MulChar (GI⧸(⊤:Ideal GI)) ℂ)

set_option maxHeartbeats 2200000 in
theorem unitLift_shell_rearrange {r s W H Y X : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hY : 0<Y) (hYX : Y≤X) :
    (∑ J∈primeAnnulus Y X,unitLiftSum ht hn hr W H J) =
      ∑ j∈commonLifts r W H Y,principalShell ht hn hr W H Y X j := by
  unfold unitLiftSum idealLiftCharSum
  simp_rw [HinzPrincipalHeatScaling.quotient_top_one, MulChar.map_one,mul_one]
  rw [common_lifts_rearrange ht hn hr hY hYX (fun J _=>((Real.log (normI J):ℝ):ℂ))]
  refine Finset.sum_congr rfl (fun j _=>?_ )
  unfold principalShell
  refine Finset.sum_congr rfl (fun J _=>?_ )
  by_cases h : canonicalAngle ht hn hr J+(j:ℝ)∈shellAngle r W H (normI J) <;>
    simp [shellTest,h,wave]



set_option maxHeartbeats 2200000 in
theorem actual_principal_cell_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k Y₀ : ℝ, 0<k ∧ 1≤Y₀ ∧ ∀ W H Y X : ℝ, 0<W → 0<H → Y₀≤Y →
      Y≤X → X≤W*H → 1≤Real.log X → ∀ (N : ℕ), 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ : ℝ, 0<η → 0<δ →
      let S := (taperRate η 0/4)*δ+8/((N:ℝ)*δ^2)
      ‖(∑ J∈primeAnnulus Y X,unitLiftSum ht hn hr W H J)-
        (angularAreaPrimitive r (W*H) X-angularAreaPrimitive r (W*H) Y:ℝ)‖ ≤
      (2+Real.log (W*H/Y)/Real.log (r^2)) *
        ((N:ℝ)*(2*X*Real.exp (-k*Real.sqrt (Real.log Y)))+
         (68*S+272)*(Real.sqrt X*Real.log X)+
         (idealDensity r s+1)*(X-Y)*Real.log X*(S+Real.log (X/Y)/Real.log (r^2)+3*η)) := by
  obtain ⟨k,Y₀,hk,hY₀,hshell⟩ := actual_principal_shell_bound ht hn hr hD
    ⟨HinzMitsuiPrincipalPerron.principal_theta_norm_decay ht hn hr,
      HinzMitsuiUnitPrimePerron.unit_integer_theta_decay ht hn hr hD⟩
  refine ⟨k,Y₀,hk,hY₀,?_⟩
  intro W H Y X hW hH hY0 hYX hWH hlog N hN hND η δ hη hδ
  let S := (taperRate η 0/4)*δ+8/((N:ℝ)*δ^2)
  let P := Real.log (r^2)
  let c := Real.log (X/Y)/P
  let L := 2+Real.log (W*H/Y)/P
  let d := idealDensity r s
  let A := (N:ℝ)*(2*X*Real.exp (-k*Real.sqrt (Real.log Y)))+(68*S+272)*(Real.sqrt X*Real.log X)
  let B := d*(X-Y)*Real.log X*(S+c+3*η)
  let frozen := (X-Y)*(Real.log (W*H/X)/P)
  let target := angularAreaPrimitive r (W*H) X-angularAreaPrimitive r (W*H) Y
  let F := ∑ J∈primeAnnulus Y X,unitLiftSum ht hn hr W H J
  have hY1 := hY₀.trans hY0
  have hY : 0<Y := zero_lt_one.trans_le hY1
  have hX : 0<X := hY.trans_le hYX
  have hP : 0<P := Real.log_pos (by nlinarith)
  have hlogXY : 0≤c := div_nonneg (Real.log_nonneg ((le_div_iff₀ hY).mpr (by simpa using hYX))) hP.le
  have hS : 0≤S := by unfold S taperRate; positivity [Real.pi_pos]
  have hd : 0≤d := by unfold d idealDensity; exact div_nonneg hP.le (by linarith)
  have hDxy : 0≤X-Y := sub_nonneg.mpr hYX
  have hθL : 1≤L := by
    have h := div_nonneg (Real.log_nonneg ((le_div_iff₀ hY).mpr (by simpa using hYX.trans hWH))) hP.le
    unfold L
    linarith
  have hLoc j : ‖principalShell ht hn hr W H Y X j-((X-Y)*frozenLiftWidth r W H X j:ℝ)‖ ≤
      A+B+(X-Y)*(2*η) := by
    exact (hshell W H Y X hW hH hY0 hYX hWH N hN hND η δ hη hδ j).trans_eq
      (by unfold A B S d c P; ring)
  have hAP : 0≤A+B+(X-Y)*(2*η) := by unfold A B; positivity
  have hF : ‖F-(frozen:ℂ)‖ ≤ L*(A+B+(X-Y)*(2*η)) := by
    unfold F
    rw [unitLift_shell_rearrange ht hn hr hY hYX]
    have he : (frozen:ℂ) =
        ∑ j∈commonLifts r W H Y,Complex.ofReal ((X-Y)*frozenLiftWidth r W H X j) := by
      rw [←Complex.ofReal_sum,←Finset.mul_sum]
      congr 1
      unfold frozen frozenLiftWidth P
      rw [commonLifts_clip_width hr hW hH hY hYX hWH]
    rw [he,←Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _=>hLoc j)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (commonLifts_card_bound hr hW hH hY (hYX.trans hWH)) hAP
  have hGap : ‖(frozen:ℂ)-(target:ℂ)‖≤(X-Y)*c := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    have h := shell_frozen_area_bound hr (mul_pos hW hH) hY hYX
    rw [shellArea_primitive (mul_pos hW hH) hY hYX] at h
    change 0≤target-frozen ∧ target-frozen≤(X-Y)*c at h
    rw [abs_of_nonneg h.1]
    exact h.2
  have hExtra : (X-Y)*(2*η)+(X-Y)*c ≤ (X-Y)*Real.log X*(S+c+3*η) := by
    rw [←mul_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hDxy
    calc
      _ ≤ S+c+3*η := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hlog
  have hAdd : 0 ≤ (X-Y)*c := mul_nonneg hDxy hlogXY
  change ‖F-(target:ℂ)‖≤L*(A+(d+1)*(X-Y)*Real.log X*(S+c+3*η))
  calc
    _ = ‖(F-(frozen:ℂ))+((frozen:ℂ)-(target:ℂ))‖ := by congr 1; ring
    _ ≤ L*(A+B+(X-Y)*(2*η))+(X-Y)*c := (norm_add_le _ _).trans (add_le_add hF hGap)
    _ ≤ L*(A+B+(X-Y)*(2*η))+L*((X-Y)*c) :=
      ( add_le_add_right (le_mul_of_one_le_left hAdd hθL) _)
    _ = L*(A+B+((X-Y)*(2*η)+(X-Y)*c)) := by ring
    _ ≤ L*(A+B+(X-Y)*Real.log X*(S+c+3*η)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hExtra (A+B)) (by linarith)
    _ = _ := by unfold B; ring

end
end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators
noncomputable section



theorem radial_partition_centered_bound {Y X L A B : ℝ}
    (hY : 0≤Y) (hYX : Y≤X) {N : ℕ} (hN : 0<N)
    (f : Ideal GI→ℂ) (F : ℝ→ℂ)
    (hbin : ∀ j∈Finset.range N,
      ‖(∑ J∈primeAnnulus (normMesh Y X N j) (normMesh Y X N (j+1)),f J)-
        (F (normMesh Y X N (j+1))-F (normMesh Y X N j))‖ ≤
        L*(A+B*(normMesh Y X N (j+1)-normMesh Y X N j))) :
    ‖(∑ J∈primeAnnulus Y X,f J)-(F X-F Y)‖≤L*((N:ℝ)*A+B*(X-Y)) := by
  let G (j : ℕ) := F (normMesh Y X N j)
  have ht (n : ℕ) : (∑ j∈Finset.range n,(G (j+1)-G j))=G n-G 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; abel
  have hF : (∑ j∈Finset.range N,(F (normMesh Y X N (j+1))-F (normMesh Y X N j)))=F X-F Y := by
    change (∑ j∈Finset.range N,(G (j+1)-G j))=_
    rw [ht]
    simp [G,normMesh_zero,normMesh_last Y X hN]
  rw [←radial_partition_sum hY hYX hN,←hF,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbin).trans_eq ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,sum_normMesh_bins hN,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end
end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2200000 in
theorem actual_principal_mesh_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k Y₀ : ℝ, 0<k ∧ 1≤Y₀ ∧ ∀ W H Y X : ℝ, 0<W → 0<H → Y₀≤Y → 1≤Real.log Y →
      Y≤X → X≤W*H → ∀ (M N : ℕ), 0<M → 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ Z : ℝ, 0<η → 0<δ → (X-Y)/(M:ℝ)≤Y*Z →
      let S := (taperRate η 0/4)*δ+8/((N:ℝ)*δ^2)
      let E := 2*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
      ‖(∑ J∈primeAnnulus Y X,unitLiftSum ht hn hr W H J)-
        (angularAreaPrimitive r (W*H) X-angularAreaPrimitive r (W*H) Y:ℝ)‖ ≤
      (2+Real.log (W*H/Y)/Real.log (r^2)) *
      ((M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
        (idealDensity r s+1)*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y)) := by
  obtain ⟨k,Y₀,hk,hY₀,hshell⟩ := actual_principal_cell_bound ht hn hr hD
  refine ⟨k,Y₀,hk,hY₀,?_⟩
  intro W H Y X hW hH hYY hLY hYX hWH M N hM hN hND η δ Z hη hδ hZ
  let S := (taperRate η 0/4)*δ+8/((N:ℝ)*δ^2)
  let E := 2*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  let A := (N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X)
  let B := (idealDensity r s+1)*Real.log X*(S+Z/Real.log (r^2)+3*η)
  let L := 2+Real.log (W*H/Y)/Real.log (r^2)
  let p := angularAreaPrimitive r (W*H)
  change ‖(∑ J∈primeAnnulus Y X,unitLiftSum ht hn hr W H J)-
    (p X-p Y:ℝ)‖≤L*((M:ℝ)*A+B*(X-Y))
  rw [Complex.ofReal_sub]
  have hY := hY₀.trans hYY
  apply radial_partition_centered_bound (zero_le_one.trans hY) hYX hM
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
  have hlogab : Real.log a≤Real.log b := Real.log_le_log (zero_lt_one.trans_le ha1) hab
  have hlog : Real.log b≤Real.log X := Real.log_le_log (zero_lt_one.trans_le hb1) hbx
  have hpow : (Real.log Y)^D≤(Real.log a)^D :=
    Real.rpow_le_rpow (by linarith) hylog hD
  rw [←Complex.ofReal_sub]
  have h := hshell W H a b hW hH (hYY.trans hym) hab (hbx.trans hWH) ((hLY.trans hylog).trans hlogab)
    N hN (hND.trans hpow) η δ hη hδ
  refine h.trans ?_
  have hS : 0≤S := by unfold S taperRate; positivity [Real.pi_pos]
  have hba : 0≤b-a := sub_nonneg.mpr hab
  have hDen : 0 ≤ idealDensity r s := by
    unfold idealDensity
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hLz := normMesh_bin_log (zero_lt_one.trans_le hY) hYX hM i hZ
  have hLA : 0≤Real.log (b/a)/Real.log (r^2) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le ha1)).mpr (by simpa using hab))) hP.le
  have hLZ : Real.log (b/a)/Real.log (r^2)≤Z/Real.log (r^2) :=
    div_le_div_of_nonneg_right hLz hP.le
  have hLZ0 := hLA.trans hLZ
  have hExp : Real.exp (-k*Real.sqrt (Real.log a))≤Real.exp (-k*Real.sqrt (Real.log Y)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hylog) (neg_nonpos.mpr hk.le))
  have hSqrt := Real.sqrt_le_sqrt hbx
  have hbLog := Real.log_nonneg hb1
  have hxLog := Real.log_nonneg hx1
  have hE : 2*b*Real.exp (-k*Real.sqrt (Real.log a))≤E := by
    have hLX : 1≤Real.log X := hLY.trans (hylog.trans (hlogab.trans hlog))
    have hx0 : 0≤X := zero_le_one.trans hx1
    have ht' := le_mul_of_one_le_right hx0 hLX
    calc
      _ ≤ 2*X*Real.exp (-k*Real.sqrt (Real.log Y)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hbx (by norm_num)) hExp (Real.exp_pos _).le (by positivity)
      _ = 2*(X*Real.exp (-k*Real.sqrt (Real.log Y))) := by ring
      _ ≤ E := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' (Real.exp_pos _).le)
        (by norm_num)
  have hA' : (N:ℝ)*(2*b*Real.exp (-k*Real.sqrt (Real.log a)))+
    (68*S+272)*(Real.sqrt b*Real.log b)≤A := by
    unfold A
    gcongr
  have hB' : (idealDensity r s+1)*(b-a)*Real.log b*
      (S+Real.log (b/a)/Real.log (r^2)+3*η)≤B*(b-a) := by
    unfold B
    calc
      _ ≤ (idealDensity r s+1)*(b-a)*Real.log X*(S+Z/Real.log (r^2)+3*η) := by gcongr
      _ = _ := by ring
  have hR : 2+Real.log (W*H/a)/Real.log (r^2)≤L := by
    unfold L
    gcongr
  have hL : 0≤L := by
    unfold L
    have hh := Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le hY)).mpr (by simpa using hYX.trans hWH))
    positivity
  exact mul_le_mul hR (add_le_add hA' hB') (by positivity) hL

end
end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
  HinzFejerArcTaper HinzMitsuiUnweightedSector HinzScalarPrimeInputs
open scoped Classical BigOperators
noncomputable section


set_option maxHeartbeats 2200000 in
theorem golden_top_quotient_finite : Finite (GI ⧸ (⊤:Ideal GI)) := by
  let : Subsingleton (GI ⧸ (⊤:Ideal GI)) := ⟨fun a b=>by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [HinzPrincipalHeatScaling.quotient_top_one,HinzPrincipalHeatScaling.quotient_top_one]⟩
  infer_instance


set_option maxHeartbeats 2200000 in
theorem literal_principal_box_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k Y₀ : ℝ, 0<k ∧ 1≤Y₀ ∧ ∀ {W H : ℝ} (hW : 0<W) (hH : 0<H) (z : ℝ×ℝ),
      0<clipWidth W z.1 → 0<clipWidth H z.2 →
      ∀ Y : ℝ, Y₀≤Y → 1≤Real.log Y → Y≤clippedArea W H z →
      ∀ (M N : ℕ), 0<M → 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ Z : ℝ, 0<η → 0<δ → (clippedArea W H z-Y)/(M:ℝ)≤Y*Z →
      let X := clippedArea W H z
      let S := (taperRate η 0/4)*δ+8/((N:ℝ)*δ^2)
      let E := 2*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
      let B := (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
        (idealDensity r s+1)*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y)
      ‖primeSum ht hn hW hH ⊤ 1 z-(X/(2*Real.log r):ℝ)‖ ≤
        (idealDensity r s*Y+17*Real.sqrt Y)*((1+Real.log X/Real.log (r^2))*Real.log Y)+
        angularAreaPrimitive r X Y+(2+Real.log (X/Y)/Real.log (r^2))*B := by
  obtain ⟨k,Y₀,hk,hY₀,hmesh⟩ := actual_principal_mesh_bound ht hn hr hD
  refine ⟨k,Y₀,hk,hY₀,?_⟩
  intro W H hW hH z hU hV Y hY0 hLY hYX M N hM hN hND η δ Z hη hδ hZ
  let : Finite (GI ⧸ (⊤:Ideal GI)) := golden_top_quotient_finite
  let U := clipWidth W z.1
  let V := clipWidth H z.2
  let X := clippedArea W H z
  let S := (taperRate η 0/4)*δ+8/((N:ℝ)*δ^2)
  let E := 2*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  let B := (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
    (idealDensity r s+1)*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y)
  let F := ∑ J∈primesLE Y,unitLiftSum ht hn hr U V J
  let G := ∑ J∈primeAnnulus Y X,unitLiftSum ht hn hr U V J
  let A := angularAreaPrimitive r X Y
  let R := X/(2*Real.log r)
  have hUV : U*V=X := rfl
  have hY := hY₀.trans hY0
  have hy : 0<Y := zero_lt_one.trans_le hY
  have hx := hy.trans_le hYX
  have hAn : 0≤A := by
    have hR := Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hYX))
    have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
    unfold A angularAreaPrimitive
    positivity
  have hS₁ := low_primeLift_sum_bound ht hn hr hU hV hY (hYX.trans_eq hUV.symm)
    (1:MulChar (GI⧸(⊤:Ideal GI)) ℂ)
  rw [hUV] at hS₁
  have hS₂ := hmesh U V Y X hU hV hY0 hLY hYX hUV.symm.le M N hM hN hND η δ Z hη hδ hZ
  rw [hUV,angularAreaPrimitive_top hx] at hS₂
  have he : X/Real.log (r^2)=R := by unfold R; rw [Real.log_pow]; norm_num
  change ‖G-(X/Real.log (r^2)-A:ℝ)‖≤_ at hS₂
  rw [he,Complex.ofReal_sub] at hS₂
  have hsum := literal_primeSum_split ht hn hr hW hH z hU hV hy.le hYX
    (1:MulChar (GI⧸(⊤:Ideal GI)) ℂ)
  change primeSum ht hn hW hH ⊤ 1 z=F+G at hsum
  change _≤_+A+(2+Real.log (X/Y)/Real.log (r^2))*B
  rw [hsum]
  calc
    _ = ‖(F-(A:ℂ))+(G-((R:ℂ)-(A:ℂ)))‖ := by change ‖F+G-(R:ℂ)‖=_; congr 1; ring
    _ ≤ ‖F-(A:ℂ)‖+‖G-((R:ℂ)-(A:ℂ))‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((norm_sub_le _ _).trans (by
      rw [Complex.norm_of_nonneg hAn]
      exact add_le_add_left hS₁ _)) hS₂

end
end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Complex Set Filter
open HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiShifted HinzFejerArcTaper
  HinzMitsuiUnweightedSector HinzScalarPrimeInputs HinzMitsuiNormGrouping
open scoped Classical Topology
noncomputable section



set_option maxHeartbeats 3000000 in
theorem unitPrimePNT_verified : UnitPrimePNT := by
  intro c
  let r0 := 1+Real.sqrt 2
  let s0 := 2-r0
  have he2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have htr : r0+s0=2 := by unfold s0; ring
  have hnm : r0*s0= -1 := by unfold s0; unfold r0; nlinarith
  have hr : 1<r0 := lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by norm_num))
  let p := c+4
  let D := 8*p+1
  let d := idealDensity r0 s0+1
  let a := (Real.log (r0^2))⁻¹
  let L (x : ℝ) := 1+Real.log x
  obtain ⟨k,Y₀,hk,hY₀,hbox⟩ := literal_principal_box_bound htr hnm hr (show 0≤(D:ℝ) by positivity)
  have ha : 0≤a := inv_nonneg.mpr (Real.log_nonneg (by nlinarith))
  have hd' : 0≤ idealDensity r0 s0 := by
    unfold idealDensity
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  have hd : 0≤d := by unfold d; positivity
  let K := (d+17)*(1+a)+2*a+(2+a)*(8+2176+d*(15+a))
  have hK : 0<K := by unfold K; positivity
  let : Finite (GI⧸(⊤:Ideal GI)) := golden_top_quotient_finite
  have hLogs := parent_logs_eventually p
  have hLbig : ∀ᶠ x : ℝ in atTop, 2*(4:ℝ)^D≤L x ∧ 4≤L x ∧ 4*Real.log Y₀≤L x := by
    have he : Tendsto L atTop atTop := tendsto_const_nhds.add_atTop Real.tendsto_log_atTop
    exact (he.eventually (eventually_ge_atTop _)).and
      ((he.eventually (eventually_ge_atTop _)).and (he.eventually (eventually_ge_atTop _)))
  have hExp := eventual_exp_polylog_budget (10*p+2) c hk
  have hSq := eventual_sqrt_polylog_budget (2*p+2) c
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 (hLogs.and (hLbig.and (hExp.and hSq)))
  refine ⟨K,max 1 X₀,hK,le_max_left _ _,?_⟩
  intro r s W H h₁ h₂ hr' hW hH hsize z
  obtain ⟨rfl,rfl⟩ := golden_roots_unique h₁ h₂ hr' htr hnm hr
  let x := W*H
  let X := clippedArea W H z
  let U := clipWidth W z.1
  let V := clipWidth H z.2
  let P := (L x)^p
  have hU0 : 0≤U := le_max_left _ _
  have hV0 : 0≤V := le_max_left _ _
  have hUX : U≤W := max_le hW.le (min_le_left _ _)
  have hVX : V≤H := max_le hH.le (min_le_left _ _)
  have hx1 : 1≤x := (le_max_left _ _).trans hsize
  have hx : 0<x := zero_lt_one.trans_le hx1
  have hX0 : 0≤X := mul_nonneg hU0 hV0
  have hXx : X≤x := mul_le_mul hUX hVX hV0 hW.le
  obtain ⟨⟨hL2,hLogs'⟩,⟨hLarge,hL4,hL0y⟩,hExp',hSq'⟩ := hX₀ x ((le_max_right _ _).trans hsize)
  have hL1 : 1≤L x := by linarith
  have hL0 : 0<L x := by linarith
  have hP : 1≤P := one_le_pow₀ hL1
  have hP0 : 0<P := by linarith
  have hlog : Real.log X≤L x := by
    rcases eq_or_lt_of_le hX0 with he | he
    · rw [←he,Real.log_zero]; linarith
    · have hh := Real.log_le_log he hXx
      unfold L
      linarith
  have hInv : x*(L x)^2/P≤x/(L x)^c := log_div_power_budget hx.le hL1 c
  have hMain : X/(2*Real.log r0)=a*X := by
    unfold a
    rw [Real.log_pow]
    norm_num [div_eq_mul_inv,mul_comm]
  change ‖primeSum htr hnm hW hH ⊤ 1 z-(X/(2*Real.log r0):ℝ)‖ ≤ K*x/(L x)^c
  by_cases hSmall : X≤x/P
  · have hh := primeSum_small_clipped_bound htr hnm hr hW hH z
      (1:MulChar (GI⧸(⊤:Ideal GI)) ℂ) hL1 hlog
    have ht : ‖(X/(2*Real.log r0):ℝ)‖≤a*X*(L x)^2 := by
      rw [hMain,Real.norm_of_nonneg (mul_nonneg ha hX0)]
      exact le_mul_of_one_le_right (mul_nonneg ha hX0) (one_le_pow₀ hL1)
    have h₁ : (idealDensity r0 s0+17)*(1+a)+a≤K := by
      have hnon : 0≤(2+a)*(8+2176+d*(15+a)) := by positivity
      have hdif : idealDensity r0 s0+17≤d+17 := by unfold d; linarith
      have := mul_le_mul_of_nonneg_right hdif (show 0≤1+a by positivity)
      unfold K
      linarith
    have hXX := mul_le_mul_of_nonneg_right hSmall (sq_nonneg (L x))
    have hCo : 0≤(idealDensity r0 s0+17)*(1+a)+a := by positivity
    calc
      _ ≤ ((idealDensity r0 s0+17)*(1+a)+a)*X*(L x)^2 := by
        have hh' : ‖primeSum htr hnm hW hH ⊤ 1 z‖≤(idealDensity r0 s0+17)*(1+a)*X*(L x)^2 := hh
        have ht' : ‖Complex.ofReal (X/(2*Real.log r0))‖≤a*X*(L x)^2 := by
          simpa only [Complex.norm_real] using ht
        exact (norm_sub_le _ _).trans ((add_le_add hh' ht').trans_eq (by ring))
      _ ≤ ((idealDensity r0 s0+17)*(1+a)+a)*(x*(L x)^2/P) := by
        have h := mul_le_mul_of_nonneg_left hXX hCo
        exact (by convert h using 1 <;> ring)
      _ ≤ K*(x/(L x)^c) := mul_le_mul h₁ hInv (by positivity) hK.le
      _ = _ := by ring
  · let Y := X/P
    have hylog : (L x)/4≤Real.log Y :=
      parent_child_log_lower hx hL2 hLogs' (le_of_lt (lt_of_not_ge hSmall))
    have hylog1 : 1≤Real.log Y := by linarith
    have hY0 : 0<Y := div_pos ((div_pos hx hP0).trans_le (le_of_lt (lt_of_not_ge hSmall))) hP0
    have hYbig : Y₀≤Y :=
      (Real.log_le_log_iff (zero_lt_one.trans_le hY₀) hY0).mp (by linarith)
    have hY : 1≤Y := hY₀.trans hYbig
    have hX : 1≤X := hY.trans (div_le_self hX0 hP)
    have hYX : Y≤X := div_le_self hX0 hP
    have hYcut : Y≤x/P := div_le_div_of_nonneg_right hXx hP0.le
    have hU : 0<U := pos_of_mul_pos_left (show 0<U*V from zero_lt_one.trans_le hX) hV0
    have hV : 0<V := pos_of_mul_pos_right (show 0<U*V from zero_lt_one.trans_le hX) hU0
    have hDom := parent_conductor_mode_bounds 0 p (by simpa only [D,zero_add] using hLarge) hylog
    let M := boxStepCount P
    let N := boxModeCount P
    let S := (taperRate (1/P) 0/4)*(1/P^3)+8/((N:ℝ)*(1/P^3)^2)
    let u := Real.exp (-k*Real.sqrt (Real.log Y))
    let v := Real.exp (-(k/2)*Real.sqrt (L x))
    have hS : 0≤S := by unfold S taperRate; have hN : 0<N := boxModeCount_pos hP; positivity [Real.pi_pos]
    have hS' : S≤12/P^2 := box_taper_control hP le_rfl zero_le_one
    have huv : u≤v := by
      have h := Real.sqrt_le_sqrt hylog
      have he : Real.sqrt ((L x)/4)=Real.sqrt (L x)/2 := by rw [Real.sqrt_div hL0.le]; norm_num
      rw [he] at h
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hk.le)])
    have hNrange : (N:ℝ)≤(Real.log Y)^(D:ℝ) := by simpa only [N,P,D,zero_add] using hDom.2
    have hF := hbox hW hH z hU hV Y hYbig hylog1 hYX M N
      (boxStepCount_pos hP) (boxModeCount_pos hP) hNrange (1/P) (1/P^3) (1/P)
      (by positivity) (by positivity) (box_steps_control hP hX0)
    have hEnvelope := box_budget_envelope hx.le hX hXx hY hYX hL1 hP ha hd (by norm_num : (0:ℝ)≤2)
      (Nat.cast_nonneg M) (ceil_power_bounds hP 2).2 (Nat.cast_nonneg N) (ceil_power_bounds hP 8).2
      hS hS' (Real.exp_pos _).le huv hlog hYcut
    let high := (2+Real.log (X/Y)*a)*((M:ℝ)*((N:ℝ)*(2*(X*Real.log X*u))+
      (68*S+272)*(Real.sqrt X*Real.log X))+
      d*Real.log X*(S+(1/P)*a+3*(1/P))*(X-Y))
    let low (e : ℝ) := (e*Y+17*Real.sqrt Y)*((1+Real.log X*a)*Real.log Y)
    have hlow : low (idealDensity r0 s0)≤low d := by
      have hD : idealDensity r0 s0≤d := by unfold d; linarith
      have hlx : 0≤Real.log X := Real.log_nonneg hX
      have hly : 0≤Real.log Y := Real.log_nonneg hY
      unfold low
      gcongr
    have hF' : ‖primeSum htr hnm hW hH ⊤ 1 z-(X/(2*Real.log r0):ℝ)‖ ≤
        (low (idealDensity r0 s0)+high)+angularAreaPrimitive r0 X Y := by
      have haF : ‖primeSum htr hnm hW hH ⊤ 1 z-(X/(2*Real.log r0):ℝ)‖ ≤
          low (idealDensity r0 s0)+angularAreaPrimitive r0 X Y+high := by
        simpa only [low,high,d,a,S,u,div_eq_mul_inv] using hF
      exact haF.trans_eq (by abel)
    have hb := hF'.trans ((add_le_add_left (add_le_add_left hlow high) (angularAreaPrimitive r0 X Y)).trans
      (add_le_add_left hEnvelope (angularAreaPrimitive r0 X Y)))
    have hEt : P^10*x*(L x)^2*v≤x/(L x)^c := by
      calc
        _ = x*((L x)^(10*p+2)*v) := by unfold P; rw [←pow_mul, Nat.mul_comm p 10,pow_add]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hExp' hx.le).trans_eq (by ring)
    have hSt : P^2*Real.sqrt x*(L x)^2≤x/(L x)^c := by
      have he : P^2*Real.sqrt x*(L x)^2=(L x)^(2*p+2)*Real.sqrt x := by
        unfold P
        rw [←pow_mul,Nat.mul_comm p 2,pow_add]
        ring
      rw [he]
      exact hSq'
    have hAr : angularAreaPrimitive r0 X Y ≤ 2*a*(x*(L x)^2/P) := by
      have hR : Real.log (X/Y)≤L x :=
        (Real.log_le_log (div_pos (zero_lt_one.trans_le hX) hY0)
          ((div_le_iff₀ hY0).mpr (le_mul_of_one_le_right hX0 hY))).trans hlog
      have hB : 1+Real.log (X/Y)≤2*(L x)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL1) hL0.le]
      have hC : 0≤1+Real.log (X/Y) := by
        have hl := Real.log_nonneg ((le_div_iff₀ hY0).mpr (by simpa using hYX))
        linarith
      calc
        _ = a*(Y*(1+Real.log (X/Y))) := by unfold angularAreaPrimitive a; ring
        _ ≤ a*((x/P)*(2*(L x)^2)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hYcut hB hC (by positivity)) ha
        _ = _ := by ring
    refine hb.trans ?_
    have hBudget := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hInv (show 0≤(d+17)*(1+a) by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hEt (by norm_num : (0:ℝ)≤4*2))
        (mul_le_mul_of_nonneg_left hSt (by norm_num : (0:ℝ)≤2176)))
        (mul_le_mul_of_nonneg_left hInv (show 0≤d*(15+a) by positivity))) (show 0≤2+a by positivity)))
      (hAr.trans (mul_le_mul_of_nonneg_left hInv (by positivity : 0≤2*a)))
    exact hBudget.trans_eq (by unfold K L x; ring)

end
end RootTwoDot.HinzPerronBoxCoordinates

end
