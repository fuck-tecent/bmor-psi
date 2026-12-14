import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk046

-- FaltArchMixedRightHeight
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection DotFaltRothLeadingCoefficient
set_option maxHeartbeats 1500000 in
theorem raw_mixed_right_height_bound {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (r s : ℝ) (hr : 0<r) (hs : 0<s) (J : Fin 2 →₀ ℕ)
    (L C₀ : ℝ) (hL : 1≤L) (hC : 1≤C₀)
    (x y z t a H δ δ₀ : ℝ) (hz : 1≤|z|)
    (ha : a^2*z=H) (hH : 3/4≤H) (hδ₀ : 0<δ₀) (hδ : δ₀≤δ) (m : ℕ)
    (h : let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
      let q := scaledNestedAffine (2*g+1) 1 (a^(4*g)) ![x,y,z,t]
      let R := C₀*Real.sqrt |z|
      ν (q 0)≤L^2 ∧ ν (q 1)≤L^(2*g+1) ∧
        ν (q 2)≤R^2 ∧ ν (q 3)≤R^(2*g+1)) :
    let K := MvPowerSeries.coeff J (rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    let l := 4*g*(J 1)
    (‖K‖*(r^(J 0)*s^(J 1)))^2 ≤
      (columnMass (freeColumnNumerator w)*L^A*C₀^B)^2 * (4/3)^l *
        |z|^(B+l) * ((δ/δ₀)^m)^2 := by
  intro K l
  let S := Real.sqrt |z|
  let R := C₀*S
  have hS : 1≤S := by
    change 1≤Real.sqrt |z|
    simpa using Real.sqrt_le_sqrt hz
  have hR : 1≤R := by
    exact one_le_mul_of_one_le_of_one_le hC hS
  have hV := raw_scaled_coefficient_mass w r s hr hs J L R hL hR 1 (a^(4*g)) ![x,y,z,t] h
  let V := columnMass (freeColumnNumerator w)*(L^A*R^B)
  have hs₀ : 0≤r^(J 0)*s^(J 1) := mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hs.le _)
  have hfit : |(1:ℝ)^0*a^l*(K*(r^(J 0)*s^(J 1)))|≤V := by
    rw [one_pow,one_mul,←mul_assoc,abs_mul,abs_of_nonneg hs₀,←Real.norm_eq_abs]
    simpa only [K,l,one_pow,one_mul,←pow_mul] using hV
  have hh := reciprocal_raw_norm_squared 1 a 1 z 1 H _ V 0 l (by norm_num) ha (by norm_num) hH hfit
  rw [abs_mul,abs_of_nonneg hs₀,←Real.norm_eq_abs,zero_add,abs_one,pow_zero,mul_one] at hh
  have hV2 : V^2=(columnMass (freeColumnNumerator w)*L^A*C₀^B)^2*|z|^B := by
    dsimp [V,R]
    have e : S^2=|z| := Real.sq_sqrt (abs_nonneg _)
    have hSB : (S^B)^2=|z|^B := by rw [←pow_mul,Nat.mul_comm B 2,pow_mul,e]
    simp only [mul_pow,hSB]
    ring
  have hb : (‖K‖*(r^(J 0)*s^(J 1)))^2≤
      (columnMass (freeColumnNumerator w)*L^A*C₀^B)^2*(4/3)^l*|z|^(B+l) := by
    refine hh.trans_eq ?_
    rw [hV2,pow_add]
    ring
  refine hb.trans (le_mul_of_one_le_right (by positivity) ?_)
  have hd : 1≤δ/δ₀ := (le_div_iff₀ hδ₀).2 (by simpa using hδ)
  exact (one_le_pow₀ (one_le_pow₀ hd))
set_option maxHeartbeats 1500000 in
theorem raw_mixed_left_height_bound {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (r s : ℝ) (hr : 0<r) (hs : 0<s) (J : Fin 2 →₀ ℕ)
    (L C₀ : ℝ) (hL : 1≤L) (hC : 1≤C₀)
    (x y z t a H δ δ₀ : ℝ) (hx : 1≤|x|)
    (ha : a^2*x=H) (hH : 3/4≤H) (hδ₀ : 0<δ₀) (hδ : δ₀≤δ) (m : ℕ)
    (h : let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
      let q := scaledNestedAffine (2*g+1) (a^(4*g)) 1 ![x,y,z,t]
      let R := C₀*Real.sqrt |x|
      ν (q 0)≤R^2 ∧ ν (q 1)≤R^(2*g+1) ∧
        ν (q 2)≤L^2 ∧ ν (q 3)≤L^(2*g+1)) :
    let K := MvPowerSeries.coeff J (rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    let l := 4*g*(J 0)
    (‖K‖*(r^(J 0)*s^(J 1)))^2 ≤
      (columnMass (freeColumnNumerator w)*C₀^A*L^B)^2 * (4/3)^l *
        |x|^(A+l) * ((δ/δ₀)^m)^2 := by
  intro K l
  let S := Real.sqrt |x|
  let R := C₀*S
  have hS : 1≤S := by
    change 1≤Real.sqrt |x|
    simpa using Real.sqrt_le_sqrt hx
  have hR : 1≤R := by
    exact one_le_mul_of_one_le_of_one_le hC hS
  have hV := raw_scaled_coefficient_mass w r s hr hs J R L hR hL (a^(4*g)) 1 ![x,y,z,t] h
  let V := columnMass (freeColumnNumerator w)*(R^A*L^B)
  have hs₀ : 0≤r^(J 0)*s^(J 1) := mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hs.le _)
  have hfit : |a^l*(1:ℝ)^0*(K*(r^(J 0)*s^(J 1)))|≤V := by
    rw [one_pow,mul_one,←mul_assoc,abs_mul,abs_of_nonneg hs₀,←Real.norm_eq_abs]
    simpa only [K,l,one_pow,mul_one,←pow_mul] using hV
  have hh := reciprocal_raw_norm_squared a 1 x 1 H 1 _ V l 0 ha (by norm_num) hH (by norm_num) hfit
  rw [abs_mul,abs_of_nonneg hs₀,←Real.norm_eq_abs,add_zero,abs_one,pow_zero,mul_one] at hh
  have hV2 : V^2=(columnMass (freeColumnNumerator w)*C₀^A*L^B)^2*|x|^A := by
    dsimp [V,R]
    have e : S^2=|x| := Real.sq_sqrt (abs_nonneg _)
    have hSB : (S^A)^2=|x|^A := by rw [←pow_mul,Nat.mul_comm A 2,pow_mul,e]
    simp only [mul_pow,hSB]
    ring
  have hb : (‖K‖*(r^(J 0)*s^(J 1)))^2≤
      (columnMass (freeColumnNumerator w)*C₀^A*L^B)^2*(4/3)^l*|x|^(A+l) := by
    refine hh.trans_eq ?_
    rw [hV2,pow_add]
    ring
  refine hb.trans (le_mul_of_one_le_right (by positivity) ?_)
  have hd : 1≤δ/δ₀ := (le_div_iff₀ hδ₀).2 (by simpa using hδ)
  exact (one_le_pow₀ (one_le_pow₀ hd))
end DotFaltArchRootMass
end

-- FaltArchUniformCompactConstants
section
namespace DotFaltArchRootMass
theorem uniform_compact_real_constants (g : ℕ) (c R : ℝ) (hR : 1≤R) :
    ∃ r H M : ℝ, 0<r ∧ r≤1 ∧ 1≤H ∧ 3*H≤M ∧
      (3*H)^(2*g+1)+|c|≤M^2 ∧ (3*H)^2+|c|≤M^(2*g+1) ∧
      r*((2*g+1:ℕ):ℝ)*H^(2*g)≤1/8 ∧
      ∀ x y : ℝ, |x|≤R → y^2=x^(2*g+1)+c →
        |x|+4*y^2*r≤H ∧ 2*|y|≤H := by
  let B := R^(2*g+1)+|c|
  have hB : 0≤B := add_nonneg (pow_nonneg (zero_le_one.trans hR) _) (abs_nonneg _)
  let H := R+6*B+2
  have hH : 1≤H := by dsimp [H]; linarith
  let M := 3*H+1+(3*H)^(2*g+1)+(3*H)^2+|c|
  have hH0 : 0≤3*H := by linarith
  have hM : 3*H≤M := by
    dsimp only [M]
    linarith only [pow_nonneg hH0 (2*g+1),sq_nonneg (3*H),abs_nonneg c]
  have hM' : 1≤M := by linarith
  let L := 8*((2*g+1:ℕ):ℝ)*H^(2*g)
  have hg : 0 < ((2*g+1:ℕ):ℝ) := by positivity
  have hL : 0<L := by dsimp [L]; positivity
  let r := min 1 L⁻¹
  have hr : 0<r := lt_min zero_lt_one (inv_pos.mpr hL)
  have hr1 : r≤1 := min_le_left _ _
  have hrL : r≤L⁻¹ := min_le_right _ _
  refine ⟨r,H,M,hr,hr1,hH,hM,?_,?_,?_,?_⟩
  · have hcap : (3*H)^(2*g+1)+|c|≤M := by
      dsimp only [M]
      linarith only [sq_nonneg (3*H),hH]
    exact hcap.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hM' (by decide : 1≤2)))
  · have hcap : (3*H)^2+|c|≤M := by
      dsimp only [M]
      linarith only [pow_nonneg hH0 (2*g+1),hH]
    exact hcap.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hM' (by omega : 1≤2*g+1)))
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrL hg.le) (pow_nonneg (by linarith) _)).trans_eq ?_
    change L⁻¹ * ((2*g+1:ℕ):ℝ) * H^(2*g)=_
    have hh : L⁻¹ * L=1 := inv_mul_cancel₀ hL.ne'
    dsimp only [L] at hh
    linarith only [hh]
  · intro x y hx hy
    have hy2 : y^2≤B := calc
      y^2 = x^(2*g+1)+c := hy
      _ ≤ |x^(2*g+1)|+|c| := add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ B := by rw [abs_pow]; exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx _) le_rfl
    have hyy : |y|≤B+1 := by
      have haby : |y|^2≤B := by rwa [←abs_pow,abs_of_nonneg (sq_nonneg y)]
      nlinarith only [haby,sq_nonneg (|y|-1)]
    have hyr : 4*y^2*r≤4*B := by
      have hh := mul_le_mul_of_nonneg_left hr1 (show 0≤4*y^2 by positivity)
      linarith only [hh,hy2]
    constructor <;> dsimp [H] <;> linarith
end DotFaltArchRootMass
end

-- FaltArchReciprocalComplement
section
namespace DotFaltArchSecant
open DotFaltAuxiliarySection DotFaltIntegralJet DotFaltGraphSaturation
theorem reciprocal_complement_real (g : ℕ) (c R u u' : ℝ)
    (hR : 0≤R) (hu : |u|≤R) (hu' : |u'|≤R)
    (hc : |c| * ((2*g+2:ℕ):ℝ)*R^(2*g+1)≤1/4) :
    (3/4:ℝ)≤1+c*secantSum (2*g+2) u u' := by
  have hsec := secant_abs_bound (2*g+2) R u' u hR hu' hu
  rw [show 2*g+2-1=2*g+1 by omega] at hsec
  have hx : |c*secantSum (2*g+2) u u'|≤1/4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hsec (abs_nonneg _)).trans (by simpa only [mul_assoc] using hc)
  have hh := neg_abs_le (c*secantSum (2*g+2) u u')
  linarith
theorem reciprocal_real_distance_is_ordinate (g : ℕ) (c R u a u' a' : ℝ)
    (hR : 0≤R) (hu : |u|≤R) (hu' : |u'|≤R)
    (hc : |c| * ((2*g+2:ℕ):ℝ)*R^(2*g+1)≤1/4)
    (ha : |a|≤1/4) (ha' : |a'|≤1/4)
    (h : a^2=u+c*u^(2*g+2)) (h' : a'^2=u'+c*u'^(2*g+2)) :
    max |u'-u| |a'+a|=|a'+a| := by
  have hsec := reciprocal_complement_real g c R u u' hR hu hu' hc
  have hpos : 0 ≤ 1+c*secantSum (2*g+2) u u' := by linarith
  have he := reciprocal_secant_identity g c u a u' a' h h'
  have he' := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_nonneg hpos] at he'
  have haD : |a'-a|≤1/2 := (abs_sub _ _).trans (by linarith)
  apply max_eq_right
  have hL := mul_le_mul_of_nonneg_right hsec (abs_nonneg (u'-u))
  have hU := mul_le_mul_of_nonneg_right haD (abs_nonneg (a'+a))
  nlinarith only [hL,hU,he',abs_nonneg (a'+a)]
end DotFaltArchSecant
end

-- FaltArchUniformReciprocalRadius
section
namespace DotFaltPowerSeriesMass
open DotFaltIntegralJet DotFaltAuxiliarySection
theorem uniform_reciprocal_real_radius (g : ℕ) (H : ℝ) (hH : 1≤H) :
    ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∀ c u v : ℝ, |recipH g c u|≤H →
      (FiniteMass r (recipArcU g c u) ∧ mass r (recipArcU g c u)≤|u| * (4/3)) ∧
      (FiniteMass r (recipArcV g c u v) ∧ mass r (recipArcV g c u v)≤|v| * 2 * (4/3)^(g+1)) := by
  let L := (16:ℝ)*H^(2*g+1)
  let K := 8*H^(2*g)*((2*g+1:ℕ):ℝ)*(5/4:ℝ)^(2*g)
  have hH' : 0<H := by linarith
  have hg : 0 < ((2*g+1:ℕ):ℝ) := by positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  let r := min 1 (min L⁻¹ K⁻¹)
  have hr : 0<r := lt_min zero_lt_one (lt_min (inv_pos.mpr hL) (inv_pos.mpr hK))
  have hrL : r≤L⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hrK : r≤K⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,min_le_left _ _,fun c u v h => recip_arc_unscaled_mass g c u v r hr ?_ ?_⟩
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_pow]
    have hP := pow_le_pow_left₀ (abs_nonneg _) h (2*g+1)
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ)≤4)) hrL hr.le (by positivity)
    refine hh.trans_eq ?_
    dsimp [L]
    field_simp
    <;> ring
  · rw [abs_pow]
    have hP := pow_le_pow_left₀ (abs_nonneg _) h (2*g)
    have hh := mul_le_mul hrK hP (pow_nonneg (abs_nonneg _) _) (inv_nonneg.mpr hK.le)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hg.le)
      (by positivity : 0≤(5/4:ℝ)^(2*g))
    refine h₁.trans_eq ?_
    dsimp [K]
    field_simp
    <;> ring
end DotFaltPowerSeriesMass
end

-- FaltArchMixedArcMass
section
namespace DotFaltPowerSeriesMass
open PowerSeries DotFaltIntegralJet
theorem real_scaled_affine_arc_mass (g : ℕ) (c u a x y r : ℝ)
    (hr : 0<r) (hx : u*x=1) (hy : y^2=x^(2*g+1)+c) (hyn : y≠0)
    (ha : a^2=u*recipH g c u) (hay : a=y*u^(g+1))
    (hsmall : |4*(recipH g c u)^(2*g+1)| * r≤1/4)
    (hV : FiniteMass r (recipArcV g c u a) ∧
      mass r (recipArcV g c u a)≤|a| * 2 * (4/3)^(g+1)) :
    let lam := a^(4*g)
    let Xr := PowerSeries.rescale lam (jetX x y)
    let Yr := PowerSeries.rescale lam (jetY (2*g+1) x y)
    (FiniteMass r Xr ∧ mass r Xr≤(5/4) * |x|) ∧
    (FiniteMass r Yr ∧ mass r Yr≤2*(5/3)^(g+1) * |y|) := by
  intro lam Xr Yr
  let b := 4*(recipH g c u)^(2*g+1)
  have hsc := (reciprocal_rescale_scalar g c u a x y hx hy ha).2
  have hXr : Xr=C x*(1+C b*X) := by
    change PowerSeries.rescale (a^(4*g)) (jetX x y)=_
    simp only [jetX,map_add,map_mul,rescale_constant,rescale_X,mul_add,mul_one]
    have hq : (C (4*y^2) : PowerSeries ℝ)*C (a^(4*g)) = C x*C b := by
      rw [←map_mul,←map_mul]
      congr 1
      dsimp [b]
      calc
        _ = 4*(a^(4*g)*y^2) := by ring
        _ = _ := by rw [hsc]; ring
    simp only [map_mul] at hq
    rw [←mul_assoc,hq,mul_assoc]
  have hc := finiteMass_C r b
  have hP := finiteMass_X (R:=ℝ) r
  obtain ⟨h₁,h₁m⟩ := mul_bound hr.le _ _ hc.1 hP.1
  rw [hc.2,hP.2,Real.norm_eq_abs] at h₁m
  have Hone : FiniteMass r (1:PowerSeries ℝ) := by simpa only [map_one] using (finiteMass_C r (1:ℝ)).1
  obtain ⟨h₂,h₂m⟩ := add_bound hr.le _ _ Hone h₁
  have HmOne : mass r (1:PowerSeries ℝ)=1 := by simpa only [map_one,norm_one] using (finiteMass_C r (1:ℝ)).2
  rw [HmOne] at h₂m
  have h₂m' : mass r (1+C b*X)≤5/4 := by
    have hsmall' : |b| * r≤1/4 := hsmall
    linarith
  obtain ⟨h₃,h₃m⟩ := mul_bound hr.le _ _ (finiteMass_C r x).1 h₂
  rw [(finiteMass_C r x).2,Real.norm_eq_abs] at h₃m
  have hXm : FiniteMass r Xr ∧ mass r Xr≤(5/4) * |x| := by
    rw [hXr]
    exact ⟨h₃,(h₃m.trans (mul_le_mul_of_nonneg_left h₂m' (abs_nonneg _))).trans_eq (mul_comm _ _)⟩
  have hh := reciprocal_arc_matches (RingHom.id ℝ) g c u a x y hx hy hyn ha hay
  change (recipArcU g c u).map (RingHom.id ℝ)*Xr=1 ∧
    (recipArcV g c u a).map (RingHom.id ℝ)=Yr*((recipArcU g c u).map (RingHom.id ℝ))^(g+1) at hh
  rw [PowerSeries.map_id] at hh
  change recipArcU g c u*Xr=1 ∧ recipArcV g c u a=Yr*(recipArcU g c u)^(g+1) at hh
  have hYr : Yr=recipArcV g c u a*Xr^(g+1) := by
    rw [hh.2,mul_assoc,←mul_pow,hh.1,one_pow,mul_one]
  have hXp := pow_bound hr.le _ hXm.1 (g+1)
  obtain ⟨hY,hYm⟩ := mul_bound hr.le _ _ hV.1 hXp.1
  have habs : |a| * |x|^(g+1)=|y| := by
    have hax : a*x^(g+1)=y := by rw [hay,mul_assoc,←mul_pow,hx,one_pow,mul_one]
    simpa only [abs_mul,abs_pow] using congrArg abs hax
  refine ⟨hXm,⟨by rwa [hYr],?_⟩⟩
  rw [hYr]
  refine hYm.trans ((mul_le_mul hV.2 (hXp.2.trans (pow_le_pow_left₀ (mass_nonneg hr.le _) hXm.2 _))
    (mass_nonneg hr.le _) (by positivity)).trans_eq ?_)
  rw [mul_pow,show (5/3:ℝ)=(4/3)*(5/4) by norm_num,mul_pow,←habs]
  ring
end DotFaltPowerSeriesMass
end

-- FaltArchArcWeights
section
namespace DotFaltPowerSeriesMass
open PowerSeries DotFaltIntegralJet
theorem scaled_real_arc_weighted (g : ℕ) (C₀ x y r : ℝ)
    (hC : 2≤C₀) (hCd : 4*(5/3:ℝ)^(g+1)≤C₀)
    (hY : |y|≤2*(Real.sqrt |x|)^(2*g+1))
    (F G : PowerSeries ℝ)
    (hF : mass r F≤(5/4) * |x|) (hG : mass r G≤2*(5/3)^(g+1) * |y|) :
    mass r F≤(C₀*Real.sqrt |x|)^2 ∧
      mass r G≤(C₀*Real.sqrt |x|)^(2*g+1) := by
  have hC1 : 1≤C₀ := by linarith
  have hCsq : (5/4:ℝ)≤C₀^2 := (by norm_num : (5/4:ℝ)≤2^2).trans
    (pow_le_pow_left₀ (by norm_num) hC _)
  have hCpow : C₀≤C₀^(2*g+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hC1 (show 1≤2*g+1 by omega))
  constructor
  · refine hF.trans ?_
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right hCsq (abs_nonneg _)
  · rw [mul_pow]
    have hS : 0≤(Real.sqrt |x|)^(2*g+1) := pow_nonneg (Real.sqrt_nonneg _) _
    refine hG.trans ((mul_le_mul_of_nonneg_left hY (by positivity)).trans ?_)
    rw [←mul_assoc, show 2*(5/3:ℝ)^(g+1)*2=4*(5/3:ℝ)^(g+1) by ring]
    exact mul_le_mul_of_nonneg_right (hCd.trans hCpow) hS
end DotFaltPowerSeriesMass
end

-- FaltArchScaledRectMass
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection DotFaltRothLeadingCoefficient
open DotFaltPowerSeriesMass
theorem scaled_rect_mass_of_scalar (d : ℕ) (r s a b x y z t M₀ M₁ M₂ M₃ : ℝ)
    (hr : 0<r) (hs : 0<s) (J : Fin 2 →₀ ℕ)
    (hX : FiniteMass r (PowerSeries.rescale a (jetX x y)) ∧
      mass r (PowerSeries.rescale a (jetX x y))≤M₀)
    (hY : FiniteMass r (PowerSeries.rescale a (jetY d x y)) ∧
      mass r (PowerSeries.rescale a (jetY d x y))≤M₁)
    (hZ : FiniteMass s (PowerSeries.rescale b (jetX z t)) ∧
      mass s (PowerSeries.rescale b (jetX z t))≤M₂)
    (hT : FiniteMass s (PowerSeries.rescale b (jetY d z t)) ∧
      mass s (PowerSeries.rescale b (jetY d z t))≤M₃) :
    let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
    let q := scaledNestedAffine d a b ![x,y,z,t]
    ν (q 0)≤M₀ ∧ ν (q 1)≤M₁ ∧ ν (q 2)≤M₂ ∧ ν (q 3)≤M₃ := by
  intro ν q
  have hl (F : PowerSeries ℝ) (H : ℝ) (h : FiniteMass r F ∧ mass r F≤H) :
      ν (PowerSeries.map PowerSeries.C F)≤H :=
    (realRectMass_left ..).le.trans ((truncMass_le_mass hr.le _ _ h.1).trans h.2)
  have hh (F : PowerSeries ℝ) (H : ℝ) (h : FiniteMass s F ∧ mass s F≤H) :
      ν (PowerSeries.C F)≤H :=
    (realRectMass_right ..).le.trans ((truncMass_le_mass hs.le _ _ h.1).trans h.2)
  exact ⟨hl _ _ hX,hl _ _ hY,hh _ _ hZ,hh _ _ hT⟩
theorem compact_scalar_weighted (g : ℕ) (r L x y : ℝ) (hr : 0<r) (hL : 1≤L)
    (hx : |x|+4*y^2*r≤L) (hy : 2*|y|≤L)
    (hsmall : r*((2*g+1:ℕ):ℝ)*L^(2*g)≤1/8) :
    (FiniteMass r (PowerSeries.rescale 1 (jetX x y)) ∧
      mass r (PowerSeries.rescale 1 (jetX x y))≤L^2) ∧
    (FiniteMass r (PowerSeries.rescale 1 (jetY (2*g+1) x y)) ∧
      mass r (PowerSeries.rescale 1 (jetY (2*g+1) x y))≤L^(2*g+1)) := by
  have hX := compact_jetX_mass r x y L hr.le hx
  have hY := compact_jetY_mass (2*g+1) r x y L hr (zero_le_one.trans hL) hx
    (by simpa only [Nat.add_sub_cancel] using hsmall)
  have hl (n : ℕ) (hn : 1≤n) : L≤L^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hL hn
  have h1 (F : PowerSeries ℝ) : PowerSeries.rescale 1 F=F := by
    ext n
    simp [PowerSeries.coeff_rescale]
  simp only [h1]
  exact ⟨⟨hX.1,hX.2.trans (hl 2 (by decide))⟩,
    ⟨hY.1,(hY.2.trans hy).trans (hl _ (by omega))⟩⟩
end DotFaltArchRootMass
end

-- FaltArchReciprocalCutoff
section
namespace DotFaltArchSecant
open DotFaltIntegralJet
theorem exists_real_reciprocal_cutoff (g : ℕ) (c : ℝ) :
    ∃ M L : ℝ, 20≤M ∧ L=M⁻¹ ∧ 0<L ∧ L≤1/20 ∧
      |c| * ((2*g+2:ℕ):ℝ) * L^(2*g+1)≤1/4 := by
  let M := max 20 (4*|c| * ((2*g+2:ℕ):ℝ))
  have hM : 20≤M := le_max_left _ _
  have hM1 : 1≤M := by linarith
  have hM0 : 0<M := by linarith
  let L := M⁻¹
  have hL : 0<L := inv_pos.mpr hM0
  refine ⟨M,L,hM,rfl,hL,?_,?_⟩
  · exact (inv_le_inv₀ hM0 (by norm_num : (0:ℝ)<20)).2 hM |>.trans_eq (by norm_num)
  · have hpow : M≤M^(2*g+1) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hM1 (show 1≤2*g+1 by omega))
    have hc : 4*|c| * ((2*g+2:ℕ):ℝ)≤M := le_max_right _ _
    dsimp only [L]
    rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos hM0 _)]
    linarith only [hc.trans hpow]
theorem reciprocal_real_coordinates (g : ℕ) (c L x y : ℝ)
    (hL : 0≤L) (hL20 : L≤1/20) (hx : x≠0) (hu : |x⁻¹|≤L)
    (hy : y^2=x^(2*g+1)+c)
    (hsmall : |c| * ((2*g+2:ℕ):ℝ) * L^(2*g+1)≤1/4) :
    let u := x⁻¹
    let a := y*u^(g+1)
    u*x=1 ∧ a^2=u*recipH g c u ∧ 3/4≤recipH g c u ∧
      |recipH g c u|≤5/4 ∧ |a|≤1/4 ∧ y≠0 ∧
      |y|≤2*(Real.sqrt |x|)^(2*g+1) := by
  intro u a
  have hxU : u*x=1 := inv_mul_cancel₀ hx
  have hxU' : x*u=1 := mul_comm _ _ |>.trans hxU
  have hu0 : u≠0 := inv_ne_zero hx
  have huv : a^2=u*recipH g c u := by
    change (y*u^(g+1))^2=_
    rw [mul_pow,←pow_mul,show (g+1)*2=2*g+1+1 by omega,hy,add_mul]
    rw [show x^(2*g+1)*u^(2*g+1+1)=u by rw [pow_succ u (2*g+1),←mul_assoc,←mul_pow,hxU',one_pow,one_mul]]
    rw [recipH,mul_add,mul_one,pow_succ u (2*g+1)]
    ring
  have hU : |u|≤L := hu
  have hcoef : (1:ℝ)≤((2*g+2:ℕ):ℝ) := by exact_mod_cast (show 1≤2*g+2 by omega)
  have hcu : |c*u^(2*g+1)|≤1/4 := by
    rw [abs_mul,abs_pow]
    refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hU _) (abs_nonneg _)).trans ?_).trans hsmall
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) hcoef) (pow_nonneg hL _)
  have hHlo : 3/4≤recipH g c u := by unfold recipH; linarith only [(neg_abs_le _).trans' (neg_le_neg hcu)]
  have hHup : |recipH g c u|≤5/4 := by
    rw [abs_of_nonneg (by linarith : 0≤recipH g c u)]
    unfold recipH
    linarith only [(le_abs_self _).trans hcu]
  have hA₀ : |a|^2≤(1/4:ℝ)^2 := by
    rw [←abs_pow,huv,abs_mul]
    exact (mul_le_mul (hU.trans hL20) hHup (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hA : |a|≤1/4 := by nlinarith only [hA₀,abs_nonneg a]
  have hY : y≠0 := by
    intro he
    have hea : a=0 := by dsimp [a]; rw [he,zero_mul]
    rw [hea,zero_pow (by decide)] at huv
    exact (mul_ne_zero hu0 (by linarith)) huv.symm
  have hYY : y^2=x^(2*g+1)*recipH g c u := by
    rw [recipH,mul_add,mul_one,mul_left_comm (x^(2*g+1)) c,←mul_pow,hxU',one_pow,mul_one,hy]
  let b := (Real.sqrt |x|)^(2*g+1)
  have hb₀ : 0≤b := pow_nonneg (Real.sqrt_nonneg _) _
  have hb : b^2=|x|^(2*g+1) := by
    dsimp only [b]
    rw [←pow_mul,Nat.mul_comm _ 2,pow_mul,Real.sq_sqrt (abs_nonneg _)]
  have hYb : |y|≤2*b := by
    have he : |y|^2=|x|^(2*g+1)*|recipH g c u| := by
      simpa only [abs_pow,abs_mul] using congrArg abs hYY
    rw [←hb] at he
    have hbb := mul_le_mul_of_nonneg_left hHup (sq_nonneg b)
    nlinarith only [he,hbb,hb₀,abs_nonneg y]
  exact ⟨hxU,huv,hHlo,hHup,hA,hY,hYb⟩
end DotFaltArchSecant
end

-- FaltArchActualMixed
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection DotFaltRothLeadingCoefficient
open DotFaltPowerSeriesMass DotFaltArchSecant
set_option maxHeartbeats 1500000 in
theorem actual_real_mixed_right {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (c x y z t a u r s L C₀ M : ℝ) (hr : 0<r) (hs : 0<s)
    (hL : 1≤L) (hC : 2≤C₀) (hCd : 4*(5/3:ℝ)^(g+1)≤C₀)
    (hM : 1≤M) (hx : |x|≤M) (hz : 2*M≤|z|)
    (hxJ : |x|+4*y^2*r≤L) (hyJ : 2*|y|≤L)
    (hcJ : r*((2*g+1:ℕ):ℝ)*L^(2*g)≤1/8)
    (hu : u*z=1) (ht : t^2=z^(2*g+1)+c) (htn : t≠0)
    (ha : a^2=u*recipH g c u) (hat : a=t*u^(g+1))
    (hH : 3/4≤recipH g c u) (htB : |t|≤2*(Real.sqrt |z|)^(2*g+1))
    (haJ : |4*(recipH g c u)^(2*g+1)| * s≤1/4)
    (hjJ : s * |(recipH g c u)^(2*g)| * ((2*g+1:ℕ):ℝ) * (5/4:ℝ)^(2*g)≤1/8)
    (J : Fin 2 →₀ ℕ) (m : ℕ) :
    let K := MvPowerSeries.coeff J (rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    let l := 4*g*(J 1)
    let δ := realRothProjectiveDistance g x y z t
    let δ₀ := (1/2:ℝ)/M^(g+1)
    (‖K‖*(r^(J 0)*s^(J 1)))^2 ≤
      (columnMass (freeColumnNumerator w)*L^A*C₀^B)^2 * (4/3)^l * |z|^(B+l) * ((δ/δ₀)^m)^2 := by
  intro K l δ δ₀
  have hc := compact_scalar_weighted g r L x y hr hL hxJ hyJ hcJ
  have haM := (recip_arc_unscaled_mass g c u a s hs haJ hjJ).2
  have hbM := real_scaled_affine_arc_mass g c u a z t s hs hu ht htn ha hat haJ haM
  let F := PowerSeries.rescale (a^(4*g)) (jetX z t)
  let G := PowerSeries.rescale (a^(4*g)) (jetY (2*g+1) z t)
  have hw := scaled_real_arc_weighted g C₀ z t s hC hCd htB F G hbM.1.2 hbM.2.2
  have hq := scaled_rect_mass_of_scalar (2*g+1) r s 1 (a^(4*g)) x y z t
    _ _ _ _ hr hs J hc.1 hc.2 ⟨hbM.1.1,hw.1⟩ ⟨hbM.2.1,hw.2⟩
  have hax : a^2*z=recipH g c u := by rw [ha,mul_right_comm,hu,one_mul]
  have hδ₀ : 0<δ₀ := by
    dsimp [δ₀]
    exact div_pos (by norm_num) (pow_pos (by linarith) _)
  have hδ : δ₀≤δ := mixed_real_projective_distance_lower g x y z t M δ hM hx hz
    (minor_le_realRothProjectiveDistance g x y z t)
  exact raw_mixed_right_height_bound w r s hr hs J L C₀ hL (by linarith) x y z t a
    (recipH g c u) δ δ₀ (by linarith) hax hH hδ₀ hδ m hq
set_option maxHeartbeats 1500000 in
theorem actual_real_mixed_left {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (c x y z t a u r s L C₀ M : ℝ) (hr : 0<r) (hs : 0<s)
    (hL : 1≤L) (hC : 2≤C₀) (hCd : 4*(5/3:ℝ)^(g+1)≤C₀)
    (hM : 1≤M) (hx : 2*M≤|x|) (hz : |z|≤M)
    (hzJ : |z|+4*t^2*s≤L) (htJ : 2*|t|≤L)
    (hcJ : s*((2*g+1:ℕ):ℝ)*L^(2*g)≤1/8)
    (hu : u*x=1) (hy : y^2=x^(2*g+1)+c) (hyn : y≠0)
    (ha : a^2=u*recipH g c u) (hay : a=y*u^(g+1))
    (hH : 3/4≤recipH g c u) (hyB : |y|≤2*(Real.sqrt |x|)^(2*g+1))
    (haJ : |4*(recipH g c u)^(2*g+1)| * r≤1/4)
    (hjJ : r * |(recipH g c u)^(2*g)| * ((2*g+1:ℕ):ℝ) * (5/4:ℝ)^(2*g)≤1/8)
    (J : Fin 2 →₀ ℕ) (m : ℕ) :
    let K := MvPowerSeries.coeff J (rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    let l := 4*g*(J 0)
    let δ := realRothProjectiveDistance g x y z t
    let δ₀ := (1/2:ℝ)/M^(g+1)
    (‖K‖*(r^(J 0)*s^(J 1)))^2 ≤
      (columnMass (freeColumnNumerator w)*C₀^A*L^B)^2 * (4/3)^l * |x|^(A+l) * ((δ/δ₀)^m)^2 := by
  intro K l δ δ₀
  have hc := compact_scalar_weighted g s L z t hs hL hzJ htJ hcJ
  have haM := (recip_arc_unscaled_mass g c u a r hr haJ hjJ).2
  have hbM := real_scaled_affine_arc_mass g c u a x y r hr hu hy hyn ha hay haJ haM
  let F := PowerSeries.rescale (a^(4*g)) (jetX x y)
  let G := PowerSeries.rescale (a^(4*g)) (jetY (2*g+1) x y)
  have hw := scaled_real_arc_weighted g C₀ x y r hC hCd hyB F G hbM.1.2 hbM.2.2
  have hq := scaled_rect_mass_of_scalar (2*g+1) r s (a^(4*g)) 1 x y z t
    _ _ _ _ hr hs J ⟨hbM.1.1,hw.1⟩ ⟨hbM.2.1,hw.2⟩ hc.1 hc.2
  have hax : a^2*x=recipH g c u := by rw [ha,mul_right_comm,hu,one_mul]
  have hδ₀ : 0<δ₀ := by
    dsimp [δ₀]
    exact div_pos (by norm_num) (pow_pos (by linarith) _)
  have hswap (i j : WedgeCoords g) :
      |powOrdinate g z (-t) i * powOrdinate g x y j -
        powOrdinate g z (-t) j * powOrdinate g x y i| =
      |powOrdinate g x (-y) i * powOrdinate g z t j -
        powOrdinate g x (-y) j * powOrdinate g z t i| := by
    cases i <;> cases j <;> simp only [powOrdinate,Sum.elim_inl,Sum.elim_inr]
    · rw [abs_sub_comm]
      congr 1
      ring
    all_goals congr 1 <;> ring
  have hδ : δ₀≤δ := mixed_real_projective_distance_lower g z t x y M δ hM hz hx
    (fun i j => by rw [hswap,mul_comm (realProjectiveScale g z)]; exact minor_le_realRothProjectiveDistance g x y z t i j)
  exact raw_mixed_left_height_bound w r s hr hs J L C₀ hL (by linarith) x y z t a
    (recipH g c u) δ δ₀ (by linarith) hax hH hδ₀ hδ m hq
end DotFaltArchRootMass
end

-- FaltArchRootLinearMass
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem rootMass_monomial_linear_le (μ : RingSeminorm R) {T : ℝ} (hT : 0≤T)
    (q : R[X]) (hq : q.Monic) (d : ℕ) (hd : 1<d) (hdeg : q.natDegree=d)
    (b k : R) (hrel : AdjoinRoot.root q^d=AdjoinRoot.of q b+AdjoinRoot.of q k*AdjoinRoot.root q)
    (hρ : μ b+μ k*T≤T^d) (a : R) (n : ℕ) :
    rootMass μ T q hq (AdjoinRoot.of q a*(AdjoinRoot.root q)^n)≤ μ a*T^n := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hn : n<d
    · let i : Fin q.natDegree := ⟨n,by rwa [hdeg]⟩
      exact (rootMass_small_monomial μ T q hq a i).le
    · have hdn : d≤n := le_of_not_gt hn
      let u := AdjoinRoot.root q
      let f := AdjoinRoot.of q
      have he : f a*u^n =
          f (a*b)*u^(n-d)+f (a*k)*u^(n-d+1) := by
        have h₀ : u^n=u^d*u^(n-d) := by rw [←pow_add, Nat.add_sub_of_le hdn]
        rw [h₀,hrel,map_mul,map_mul,pow_succ]
        ring
      change rootMass μ T q hq (f a*u^n)≤_
      rw [he]
      refine (rootMass_add_le μ T hT _ _ _ _).trans ?_
      have hn0 : n-d<n := by omega
      have hn1 : n-d+1<n := by omega
      have hb := (ih (n-d) hn0 (a*b)).trans
        (mul_le_mul_of_nonneg_right (map_mul_le_mul μ a b) (pow_nonneg hT _))
      have hk := (ih (n-d+1) hn1 (a*k)).trans
        (mul_le_mul_of_nonneg_right (map_mul_le_mul μ a k) (pow_nonneg hT _))
      refine (add_le_add hb hk).trans ?_
      rw [pow_succ T (n-d)]
      calc
        _ = μ a*((μ b+μ k*T)*T^(n-d)) := by ring
        _ ≤ μ a*(T^d*T^(n-d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ (pow_nonneg hT _)) (apply_nonneg _ _)
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le hdn]
theorem rootMass_linear_mul_le (μ : RingSeminorm R) {T : ℝ} (hT : 0≤T)
    (q : R[X]) (hq : q.Monic) (d : ℕ) (hd : 1<d) (hdeg : q.natDegree=d)
    (b k : R) (hrel : AdjoinRoot.root q^d=AdjoinRoot.of q b+AdjoinRoot.of q k*AdjoinRoot.root q)
    (hρ : μ b+μ k*T≤T^d) (x y : AdjoinRoot q) :
    rootMass μ T q hq (x*y)≤rootMass μ T q hq x*rootMass μ T q hq y := by
  let v := AdjoinRoot.root q
  let rx := (AdjoinRoot.powerBasisAux' hq).repr x
  let ry := (AdjoinRoot.powerBasisAux' hq).repr y
  let fv := fun (b : R) (k : ℕ) => AdjoinRoot.of q b*v^k
  have hX : (∑ i : Fin q.natDegree, fv (rx i) i.val)=x := rootMass_repr q hq x
  have hY : (∑ j : Fin q.natDegree, fv (ry j) j.val)=y := rootMass_repr q hq y
  have hmul (i j : Fin q.natDegree) :
      fv (rx i) i.val * fv (ry j) j.val = fv (rx i*ry j) (i.val+j.val) := by
    simp only [fv,map_mul,pow_add]
    ring
  have hxy : x*y=∑ i : Fin q.natDegree, ∑ j : Fin q.natDegree,
      fv (rx i*ry j) (i.val+j.val) := by
    rw [←hX,←hY,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hmul i j
  rw [hxy]
  refine (rootMass_finset_sum_le μ T hT q hq _ _).trans ?_
  change _ ≤ (∑ i : Fin q.natDegree, μ (rx i)*T^i.val)*
    (∑ j : Fin q.natDegree, μ (ry j)*T^j.val)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  refine (rootMass_finset_sum_le μ T hT q hq _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  refine (rootMass_monomial_linear_le μ hT q hq d hd hdeg b k hrel hρ _ _).trans ?_
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right (map_mul_le_mul μ (rx i) (ry j))
    (mul_nonneg (pow_nonneg hT i.val) (pow_nonneg hT j.val))).trans_eq (by ring)
noncomputable def rootLinearSeminorm (μ : RingSeminorm R) (T : ℝ) (hT : 0≤T)
    (q : R[X]) (hq : q.Monic) (d : ℕ) (hd : 1<d) (hdeg : q.natDegree=d)
    (b k : R) (hrel : AdjoinRoot.root q^d=AdjoinRoot.of q b+AdjoinRoot.of q k*AdjoinRoot.root q)
    (hρ : μ b+μ k*T≤T^d) :
    RingSeminorm (AdjoinRoot q) :=
  { add_le' := rootMass_add_le μ T hT _ _,
    toFun := rootMass μ T q hq,
    map_zero' := rootMass_zero _ _ _ _,
    neg' := by intro x; simp [rootMass],
    mul_le' := rootMass_linear_mul_le μ hT q hq d hd hdeg b k hrel hρ
  }
end DotFaltArchRootMass
end

-- FaltArchLinearTowerEval
section
namespace DotFaltArchRootMass
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]
theorem rootMass_of_pos (μ : RingSeminorm R) (T : ℝ)
    (q : R[X]) (hq : q.Monic) (hd : 0 < q.natDegree) (a : R) :
    rootMass μ T q hq (AdjoinRoot.of q a) = μ a := by
  let i : Fin q.natDegree := ⟨0,hd⟩
  simpa only [i,pow_zero,mul_one] using rootMass_small_monomial μ T q hq a i
theorem rootMass_root_pos (μ : RingSeminorm R) (T : ℝ)
    (q : R[X]) (hq : q.Monic) (hd : 1 < q.natDegree) :
    rootMass μ T q hq (AdjoinRoot.root q) = μ 1 * T := by
  let i : Fin q.natDegree := ⟨1,hd⟩
  simpa only [i,pow_one,map_one,one_mul] using rootMass_small_monomial μ T q hq 1 i
theorem tower_mass_eval (μ : RingSeminorm R) (ν : RingSeminorm S)
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) (hν : ν 1 ≤ 1)
    (q : R[X]) (hq : q.Monic) (d : ℕ) (hd : 1 < d) (hdeg : q.natDegree=d)
    (b k : R) (hrel : AdjoinRoot.root q^d=AdjoinRoot.of q b+AdjoinRoot.of q k*AdjoinRoot.root q)
    (hρ : μ b+μ k*r≤r^d)
    (p : (AdjoinRoot q)[X]) (hp : p.Monic)
    (E₁ : AdjoinRoot q →+* S) (E₂ : AdjoinRoot p →+* S)
    (f : R →+* S) (hbase : ∀ a, ν (f a)≤μ a)
    (he₁ : ∀ a, E₁ (AdjoinRoot.of q a)=f a)
    (he₂ : ∀ a, E₂ (AdjoinRoot.of p a)=E₁ a)
    (h₁ : ν (E₁ (AdjoinRoot.root q))≤r)
    (h₂ : ν (E₂ (AdjoinRoot.root p))≤t)
    (v : AdjoinRoot p) :
    ν (E₂ v)≤ rootMass (rootLinearSeminorm μ r hr q hq d hd hdeg b k hrel hρ) t p hp v := by
  let μ₁ := rootLinearSeminorm μ r hr q hq d hd hdeg b k hrel hρ
  have hE₁ : ∀ z, ν (E₁ z)≤μ₁ z :=
    rootMass_eval_bound μ ν hr hν q hq E₁ (fun a => he₁ a ▸ hbase a) h₁
  exact rootMass_eval_bound μ₁ ν ht hν p hp E₂ (fun a => he₂ a ▸ hE₁ a) h₂ v
end DotFaltArchRootMass
end

-- FaltArchGraphLinearRelation
section
namespace DotFaltArchRootMass
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def graphLinearRelation (d : ℕ) (b k : R) : R[X] := X^d - (C k*X + C b)
theorem graphLinearRelation_low (d : ℕ) (hd : 1<d) (b k : R) :
    (C k*X + C b).natDegree<d := by
  have h₁ : (C k*X).natDegree≤1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le k 1
  exact (natDegree_add_le _ _).trans_lt (max_lt (h₁.trans_lt hd)
    (by simpa using (show 0 < d by omega)))
theorem graphLinearRelation_coeff [Nontrivial R] (d : ℕ) (hd : 1<d) (b k : R) :
    (graphLinearRelation d b k).coeff d=1 := by
  rw [graphLinearRelation,coeff_sub,coeff_eq_zero_of_natDegree_lt (graphLinearRelation_low d hd b k),
    coeff_X_pow,if_pos rfl,sub_zero]
theorem graphLinearRelation_degree [Nontrivial R] (d : ℕ) (hd : 1<d) (b k : R) :
    (graphLinearRelation d b k).natDegree=d := by
  apply le_antisymm
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (graphLinearRelation_low d hd b k).le)
  · exact le_natDegree_of_ne_zero (by rw [graphLinearRelation_coeff d hd]; exact one_ne_zero)
theorem graphLinearRelation_monic [Nontrivial R] (d : ℕ) (hd : 1<d) (b k : R) :
    (graphLinearRelation d b k).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one d (graphLinearRelation_degree d hd b k).le
    (graphLinearRelation_coeff d hd b k)
theorem graphLinearRelation_eval (d : ℕ) (b k : R) (E : R →+* S) (z : S) :
    (graphLinearRelation d b k).eval₂ E z = z^d-(E k*z+E b) := by
  simp [graphLinearRelation,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
theorem graphLinearRelation_root (d : ℕ) (b k : R) :
    let P := graphLinearRelation d b k
    AdjoinRoot.root P^d=AdjoinRoot.of P b+AdjoinRoot.of P k*AdjoinRoot.root P := by
  intro P
  have h := AdjoinRoot.eval₂_root P
  rw [graphLinearRelation_eval] at h
  exact (sub_eq_zero.mp h).trans (add_comm _ _)
end DotFaltArchRootMass
end

-- FaltReciprocalRationalSaturation
section
open Polynomial
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {S : Type*} [CommRing S] [Algebra ℚ S]
set_option maxHeartbeats 1800000 in
theorem auxiliary_reciprocal_rational_nilpotent {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (u a u' a' : S)
    (h : a^2=u+(c:S)*u^(2*g+2)) (h' : a'^2=u'+(c:S)*u'^(2*g+2))
    (hn : (a'+a)^m=0) :
    (1+(c:S)*secantSum (2*g+2) u u')^m *
      normalizedRecipNumerator g A B (c:S) u a u' a' (freeColumnNumerator v) = 0 := by
  let d := 2*g+2
  have hd : 1<d := by omega
  let R := OrdBase ℚ m
  let c₀ : R := ordScalar m (c:ℚ)
  let v₀ : R := X
  let w₀ : R := ordW ℚ m-X
  let Q := reciprocalRelation d c₀ v₀
  let f := AdjoinRoot.of Q
  let Q' := reciprocalRelation d (f c₀) (f w₀)
  let D := RecipPair d c₀ v₀ w₀
  let f' : AdjoinRoot Q →+* D := AdjoinRoot.of Q'
  let f₀ : R →+* D := f'.comp f
  let U : D := recipPairU₁ d c₀ v₀ w₀
  let U' : D := recipPairU₂ d c₀ v₀ w₀
  let V : D := f₀ v₀
  let V' : D := f₀ w₀
  have hC : c₀=(c:R) := map_intCast (ordScalar m) c
  have hD : V^2=U+(c:D)*U^d := by
    have hh := reciprocal_relation_eq d c₀ v₀
    change f (v₀^2)=AdjoinRoot.root Q+f c₀*(AdjoinRoot.root Q)^d at hh
    simpa only [hC,map_pow,map_add,map_mul,map_intCast,V,U,recipPairU₁,f₀,RingHom.comp_apply] using congrArg f' hh
  have hD' : V'^2=U'+(c:D)*U'^d := by
    have hh := reciprocal_relation_eq d (f c₀) (f w₀)
    change f' ((f w₀)^2)=U'+f' (f c₀)*U'^d at hh
    simpa only [hC,map_intCast,map_pow,V',f₀,RingHom.comp_apply] using hh
  have hWD : (V'+V)^m=0 := by
    have he : V'+V=f₀ (ordW ℚ m) := by simp [V',V,w₀,v₀,map_sub]
    rw [he,←map_pow,ordW_pow,map_zero]
  let L := Localization.Away (U*U')
  let F := algebraMap D L
  have hc₀ : IsUnit c₀ := by
    have hc' : (c:ℚ)≠0 := by exact_mod_cast hc
    exact (isUnit_iff_ne_zero.mpr hc').map (ordScalar m)
  have hF : Function.Injective F := recip_pair_overlap_injective d hd c₀ v₀ w₀ hc₀
    (ord_left_regular m) (ord_right_regular m)
  have hUU : IsUnit (F U) :=
    IsLocalization.Away.isUnit_of_dvd (S:=L) (U*U') (dvd_mul_right U U')
  have hUU' : IsUnit (F U') :=
    IsLocalization.Away.isUnit_of_dvd (S:=L) (U*U') (dvd_mul_left U' U)
  have hz := normalized_reciprocal_nilpotent_descent F hF c v m hN U V U' V' hUU hUU' hD hD' hWD
  let W := a'+a
  let H := truncLift (algebraMap ℚ S) W m hn
  let E₀ : R →+* S := eval₂RingHom H a
  have ea : E₀ v₀=a := by
    change eval₂ H a X=a
    rw [eval₂_X]
  have ew : E₀ (ordW ℚ m)=W := by
    change eval₂ H a (C (AdjoinRoot.root ((X : ℚ[X])^m)))=W
    rw [eval₂_C]
    exact AdjoinRoot.lift_root _
  have ew' : E₀ w₀=a' := by rw [show w₀=ordW ℚ m-(X:R) from rfl,map_sub,←show v₀=(X:R) from rfl,ew,ea]; dsimp [W]; abel
  have ec : E₀ c₀=(c:S) := by rw [hC,map_intCast]
  have hE₁ : Q.eval₂ E₀ u=0 := by
    simp only [Q,reciprocalRelation,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_C,map_pow,ea,ec]
    change _=0
    linear_combination -h
  let E₁ := AdjoinRoot.lift E₀ u hE₁
  have hE₁of (b : R) : E₁ (f b)=E₀ b := AdjoinRoot.lift_of _
  have hE₂ : Q'.eval₂ E₁ u'=0 := by
    simp only [Q',reciprocalRelation,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_C,map_pow,hE₁of,ec,ew']
    linear_combination -h'
  let E : D →+* S := AdjoinRoot.lift E₁ u' hE₂
  have hEof (b : AdjoinRoot Q) : E (f' b)=E₁ b := AdjoinRoot.lift_of _
  have eU : E U=u := (hEof _).trans (AdjoinRoot.lift_root _)
  have eU' : E U'=u' := AdjoinRoot.lift_root _
  have eV : E V=a := (hEof _).trans ((hE₁of _).trans ea)
  have eV' : E V'=a' := (hEof _).trans ((hE₁of _).trans ew')
  have eS : E (secantSum d U U')=secantSum d u u' := by simp [secantSum,eU,eU']
  have hh := congrArg E hz
  change E ((1+(c:D)*secantSum d U U')^m *
    normalizedRecipNumerator g A B (c:D) U V U' V' (freeColumnNumerator v))=E 0 at hh
  simpa only [map_mul,map_pow,map_add,map_one,map_intCast,map_zero,eS,
    normalizedRecipNumerator_map,eU,eU',eV,eV'] using hh
end DotFaltGraphSaturation
end

-- FaltReciprocalRationalDvd
section
namespace DotFaltGraphSaturation
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {S : Type*} [CommRing S] [Algebra ℚ S]
theorem auxiliary_reciprocal_rational_dvd {g A B : ℕ}
    (c : ℤ) (hc : c ≠ 0)
    (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (u a u' a' : S)
    (h : a^2=u+(c:S)*u^(2*g+2)) (h' : a'^2=u'+(c:S)*u'^(2*g+2)) :
    (a'+a)^m ∣ (1+(c:S)*secantSum (2*g+2) u u')^m *
      normalizedRecipNumerator g A B (c:S) u a u' a' (freeColumnNumerator v) := by
  let I : Ideal S := Ideal.span ({(a'+a)^m} : Set S)
  let f := Ideal.Quotient.mk I
  have hw : (f a'+f a)^m = 0 := by
    rw [←map_add,←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hz := auxiliary_reciprocal_rational_nilpotent c hc v m hN (f u) (f a) (f u') (f a')
    (by simpa only [map_pow,map_add,map_mul,map_intCast] using congrArg f h)
    (by simpa only [map_pow,map_add,map_mul,map_intCast] using congrArg f h') hw
  have hsec : f (secantSum (2*g+2) u u') = secantSum (2*g+2) (f u) (f u') := by simp [secantSum]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f ((1+(c:S)*secantSum (2*g+2) u u')^m *
      normalizedRecipNumerator g A B (c:S) u a u' a' (freeColumnNumerator v))=0
  rw [map_mul,map_pow,map_add,map_one,map_mul,map_intCast,hsec,
    normalizedRecipNumerator_map,map_intCast]
  exact hz
end DotFaltGraphSaturation
end

-- FaltArchReciprocalComparisonDvd
section
namespace DotFaltArchRootMass
open Polynomial DotFaltGraphSaturation DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {R : Type*} [CommRing R]
theorem graph_reciprocal_curve (d : ℕ) (c : ℤ) (k v : R) (hk : (c:R)*k = -1) :
    let P := graphLinearRelation d (-k*v^2) k
    (AdjoinRoot.of P v)^2 =
      AdjoinRoot.root P + (c:AdjoinRoot P)*AdjoinRoot.root P^d := by
  intro P
  have h := graphLinearRelation_root d (-k*v^2) k
  change AdjoinRoot.root P^d =
    AdjoinRoot.of P (-k*v^2) + AdjoinRoot.of P k * AdjoinRoot.root P at h
  have hk' := congrArg (AdjoinRoot.of P) hk
  rw [map_mul,map_intCast,map_neg,map_one] at hk'
  rw [h,map_mul,map_neg,map_pow]
  linear_combination ((AdjoinRoot.of P v)^2 - AdjoinRoot.root P)*hk'
noncomputable abbrev recipComparisonFirst (g : ℕ) (k v : R) : R[X] :=
  graphLinearRelation (2*g+2) (-k*v^2) k
noncomputable abbrev recipComparisonSecond (g : ℕ) (k v W : R) :
    (AdjoinRoot (recipComparisonFirst g k v))[X] :=
  let f := AdjoinRoot.of (recipComparisonFirst g k v)
  graphLinearRelation (2*g+2) (-f k*(f (W-v))^2) (f k)
theorem reciprocal_comparison_dvd [Algebra ℚ R] {g A B : ℕ}
    (c : ℤ) (hc : c ≠ 0) (k v W : R) (hk : (c:R)*k = -1)
    (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m) :
    let P := recipComparisonFirst g k v
    let Q := recipComparisonSecond g k v W
    let f := (AdjoinRoot.of Q).comp (AdjoinRoot.of P)
    let U := AdjoinRoot.of Q (AdjoinRoot.root P)
    let U' := AdjoinRoot.root Q
    let V := f v
    let V' := f (W-v)
    (f W)^m ∣
      (1+(c:AdjoinRoot Q)*secantSum (2*g+2) U U')^m *
        normalizedRecipNumerator g A B (c:AdjoinRoot Q) U V U' V' (freeColumnNumerator w) := by
  intro P Q f U U' V V'
  letI : Algebra ℚ (AdjoinRoot Q) := (f.comp (algebraMap ℚ R)).toAlgebra
  have h₁ : V^2=U+(c:AdjoinRoot Q)*U^(2*g+2) := by
    have h := graph_reciprocal_curve (2*g+2) c k v hk
    change (AdjoinRoot.of P v)^2 = AdjoinRoot.root P + (c:AdjoinRoot P)*AdjoinRoot.root P^(2*g+2) at h
    have hh := congrArg (AdjoinRoot.of Q) h
    change (AdjoinRoot.of Q) ((AdjoinRoot.of P v)^2) = _ at hh
    rw [map_pow,map_add,map_mul,map_intCast,map_pow] at hh
    exact hh
  have hk' : (c:AdjoinRoot P)*AdjoinRoot.of P k = -1 := by
    simpa only [map_mul,map_intCast,map_neg,map_one] using congrArg (AdjoinRoot.of P) hk
  have h₂ : V'^2=U'+(c:AdjoinRoot Q)*U'^(2*g+2) :=
    graph_reciprocal_curve (2*g+2) c (AdjoinRoot.of P k) (AdjoinRoot.of P (W-v)) hk'
  have hv : V'+V=f W := by rw [show V'=f (W-v) from rfl, show V=f v from rfl, ← map_add, sub_add_cancel]
  rw [←hv]
  exact auxiliary_reciprocal_rational_dvd c hc w m hN U V U' V' h₁ h₂
end DotFaltArchRootMass
end

-- FaltArchReciprocalColumnMass
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection DotFaltGraphSaturation
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem reciprocal_columnMass_bound {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (ν : RingSeminorm R) (M : ℝ) (hM : 1≤M)
    (hν : ν 1≤1) (hc : ∀ k : ℤ, ν (k:R)≤|(k:ℝ)|)
    (c u v u' v' : R)
    (hV : ν v≤M) (hV' : ν v'≤M)
    (hH : ν (1+c*u^(2*g+1))≤M) (hH' : ν (1+c*u'^(2*g+1))≤M) :
    ν (normalizedRecipNumerator g A B c u v u' v' (freeColumnNumerator w))≤
      columnMass (freeColumnNumerator w)*M^(2*(A+B)) := by
  classical
  let P := freeColumnNumerator w
  let f := fun (a : Fin 4 →₀ ℕ) =>
    (P.coeff a:R)*v^(A-(2*a 0+(2*g+1)*a 1)) *
    (1+c*u^(2*g+1))^(a 0+(g+1)*a 1) *
    v'^(B-(2*a 2+(2*g+1)*a 3)) *
    (1+c*u'^(2*g+1))^(a 2+(g+1)*a 3)
  change ν (∑ a ∈ P.support, f a) ≤ _
  have hsum (s : Finset (Fin 4 →₀ ℕ)) : ν (∑ a ∈ s, f a)≤ ∑ a ∈ s, ν (f a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h]
      exact (map_add_le_add ν _ _).trans (add_le_add (le_refl _) ih)
  rw [columnMass,Finset.sum_mul]
  refine (hsum P.support).trans (Finset.sum_le_sum ?_)
  intro a ha
  obtain ⟨hA,hB⟩ := freeColumnNumerator_support w
  have h₁ := hA a ha
  have h₂ := hB a ha
  rw [exponentWeight,Fin.sum_univ_four] at h₁ h₂
  change 2*a 0+(2*g+1)*a 1+0*a 2+0*a 3≤A at h₁
  change 0*a 0+0*a 1+2*a 2+(2*g+1)*a 3≤B at h₂
  simp only [zero_mul,zero_add,add_zero] at h₁ h₂
  have hleft := Nat.mul_le_mul_right (a 1) (show g+1≤2*g+1 by omega)
  have hright := Nat.mul_le_mul_right (a 3) (show g+1≤2*g+1 by omega)
  let a₁ := A-(2*a 0+(2*g+1)*a 1)
  let a₂ := a 0+(g+1)*a 1
  let a₃ := B-(2*a 2+(2*g+1)*a 3)
  let a₄ := a 2+(g+1)*a 3
  have hdeg : a₁+a₂+a₃+a₄≤2*(A+B) := by dsimp [a₁,a₂,a₃,a₄]; omega
  have hp (z : R) (hz : ν z≤M) (n : ℕ) : ν (z^n)≤M^n :=
    (map_pow_le_pow' hν _ _).trans (pow_le_pow_left₀ (apply_nonneg _ _) hz _)
  have hm (a b : R) (C D : ℝ) (ha : ν a≤C) (hb : ν b≤D) : ν (a*b)≤C*D :=
    (map_mul_le_mul ν _ _).trans (mul_le_mul ha hb (apply_nonneg _ _) ((apply_nonneg _ _).trans ha))
  have h := hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ (hm _ _ _ _ (hc (P.coeff a)) (hp v hV a₁))
    (hp _ hH a₂)) (hp v' hV' a₃)) (hp _ hH' a₄)
  refine h.trans ?_
  rw [mul_assoc, mul_assoc, mul_assoc, ←pow_add, ←pow_add, ←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega)) (abs_nonneg _)
end DotFaltArchRootMass
end
