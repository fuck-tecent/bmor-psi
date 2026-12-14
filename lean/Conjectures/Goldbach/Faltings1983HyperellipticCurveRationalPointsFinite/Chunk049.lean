import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk048

-- FaltArchRealReciprocalRaw
section
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries DotFaltIntegralJet DotFaltGraphSaturation
open DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
set_option maxHeartbeats 2500000 in
private theorem flatten_evalFour_eq (g : ℕ) (l r : ℝ) (Z : Fin 4 → ℝ)
    (f : FourPoly) :
    evalFour (fun i => flattenTwo (scaledNestedAffine (2*g+1) l r Z i)) f =
      flattenTwo (evalFour (scaledNestedAffine (2*g+1) l r Z) f) := by
  have h := DFunLike.congr_fun (evalFour_comp (flattenTwo (R:=ℝ))
    (scaledNestedAffine (2*g+1) l r Z)) f
  exact h.symm
set_option maxHeartbeats 2500000 in
noncomputable def nestedRecipArcs (g : ℕ) (c u a u' a' : ℝ) :
    Fin 4 → PowerSeries (PowerSeries ℝ) :=
  ![PowerSeries.map PowerSeries.C (recipArcU g c u),
    PowerSeries.map PowerSeries.C (recipArcV g c u a),
    PowerSeries.C (recipArcU g c u'), PowerSeries.C (recipArcV g c u' a')]
set_option maxHeartbeats 2500000 in
theorem flatten_nestedRecipArcs (g : ℕ) (c u a u' a' : ℝ) (i : Fin 4) :
    flattenTwo (nestedRecipArcs g c u a u' a' i) = twoRecipArcs g c u a u' a' i := by
  fin_cases i <;> rfl
set_option maxHeartbeats 2500000 in
theorem real_reciprocal_raw_coefficient {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ)
    (u a u' a' x y z t : ℝ)
    (hx : u*x=1) (hz : u'*z=1)
    (hy : y^2=x^(2*g+1)+(c:ℝ)) (ht : t^2=z^(2*g+1)+(c:ℝ))
    (hyn : y≠0) (htn : t≠0)
    (h : a^2=u*recipH g (c:ℝ) u) (h' : a'^2=u'*recipH g (c:ℝ) u')
    (ha : a=y*u^(g+1)) (ha' : a'=t*u'^(g+1))
    (J : Fin 2 →₀ ℕ) (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator v))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    let q := nestedRecipArcs g (c:ℝ) u a u' a'
    let N' := flattenTwo (normalizedRecipNumerator g A B (c:PowerSeries (PowerSeries ℝ))
      (q 0) (q 1) (q 2) (q 3) (freeColumnNumerator v))
    coeff J N'≠0 ∧ (∀ I ≤ J, I≠J → coeff I N'=0) ∧
      coeff J N' = a^(A+4*g*(J 0))*a'^(B+4*g*(J 1))*coeff J P := by
  intro q' N'
  let e : ℝ →+* ℝ := RingHom.id ℝ
  let M := MvPowerSeries.map (σ:=Fin 2) e
  let q := twoRecipArcs g (c:ℝ) u a u' a'
  let f := freeColumnNumerator v
  let N := normalizedRecipNumerator g A B (c:MvPowerSeries (Fin 2) ℝ)
    (q 0) (q 1) (q 2) (q 3) f
  let l := (a:ℝ)^(4*g)
  let r := (a':ℝ)^(4*g)
  let Z : Fin 4 → ℝ := ![x,y,z,t]
  let b := fun i => flattenTwo (scaledNestedAffine (2*g+1) l r Z i)
  let S := flattenTwo (evalFour (scaledNestedAffine (2*g+1) l r Z) f)
  let U := (M (q 1))^A*(M (q 3))^B
  have hmatch := twoRecipArcs_matches e g (c:ℝ) u a u' a' x y z t hx hz
    (by simpa only [map_intCast] using hy) (by simpa only [map_intCast] using ht)
    hyn htn h h' (by simpa only [e,RingHom.id_apply] using ha) (by simpa only [e,RingHom.id_apply] using ha')
  change M (q 0)*b 0=1 ∧ M (q 2)*b 2=1 ∧ b 1=M (q 1)*(b 0)^(g+1) ∧
    b 3=M (q 3)*(b 2)^(g+1) at hmatch
  obtain ⟨hx1,hx2,hy1,hy2⟩ := hmatch
  have hcurve := twoRecipArcs_curve g (c:ℝ) u a u' a' h h'
  change (q 1)^2=q 0*(1+MvPowerSeries.C (c:ℝ)*(q 0)^(2*g+1)) ∧
    (q 3)^2=q 2*(1+MvPowerSeries.C (c:ℝ)*(q 2)^(2*g+1)) at hcurve
  have hci : (MvPowerSeries.C (c:ℝ) : MvPowerSeries (Fin 2) ℝ) =
      (c:MvPowerSeries (Fin 2) ℝ) := map_intCast _ _
  rw [hci] at hcurve
  have hL₀ : (M (q 1))^2=M (q 0)*(1+(c:MvPowerSeries (Fin 2) ℝ)*(M (q 0))^(2*g+1)) := by
    simpa only [map_pow,map_mul,map_add,map_one,map_intCast] using congrArg M hcurve.1
  have hR₀ : (M (q 3))^2=M (q 2)*(1+(c:MvPowerSeries (Fin 2) ℝ)*(M (q 2))^(2*g+1)) := by
    simpa only [map_pow,map_mul,map_add,map_one,map_intCast] using congrArg M hcurve.2
  have hmap : M N=U*S := by
    change M (normalizedRecipNumerator g A B _ _ _ _ _ _) = _
    rw [normalizedRecipNumerator_map,map_intCast,
      normalizedRecip_eq_evalFour v _ _ _ _ _ (b 0) (b 2) hx1 hx2 hL₀ hR₀]
    have hv : (![b 0,M (q 1)*(b 0)^(g+1),b 2,M (q 3)*(b 2)^(g+1)] : Fin 4 → _) = b := by
      funext j
      fin_cases j
      · rfl
      · exact hy1.symm
      · rfl
      · exact hy2.symm
    rw [hv]
    change U*evalFour (fun i => flattenTwo (scaledNestedAffine (2*g+1) l r Z i)) f =
      U*flattenTwo (evalFour (scaledNestedAffine (2*g+1) l r Z) f)
    exact congrArg (fun s : MvPowerSeries (Fin 2) ℝ => U*s)
      (flatten_evalFour_eq g l r Z f)
  have hconst (i : Fin 4) : constantCoeff (q i) = (![u,a,u',a'] : Fin 4 → ℝ) i :=
    twoRecipArcs_const _ _ _ _ _ _ _
  have hbL : (u : ℝ) ≠ 0 := by intro hc; rw [hc,zero_mul] at hx; exact zero_ne_one hx
  have hbR : (u' : ℝ) ≠ 0 := by intro hc; rw [hc,zero_mul] at hz; exact zero_ne_one hz
  have han : (a:ℝ)≠0 := by rw [ha]; exact mul_ne_zero hyn (pow_ne_zero _ hbL)
  have han' : (a':ℝ)≠0 := by rw [ha']; exact mul_ne_zero htn (pow_ne_zero _ hbR)
  have hU : constantCoeff U=(a:ℝ)^A*(a':ℝ)^B := by
    change constantCoeff ((MvPowerSeries.map e (q 1))^A*(MvPowerSeries.map e (q 3))^B)=_
    rw [map_mul,map_pow,map_pow,constantCoeff_map,constantCoeff_map,hconst,hconst]
    rfl
  have hscale (I : Fin 2 →₀ ℕ) : coeff I S=l^(I 0)*r^(I 1)*coeff I P := by
    rw [hP]
    exact scaledNestedAffine_coeff _ _ _ _ _ _
  have hSk := normalized_rescaled_minimal_coeff e (fun _ _ hh => hh) P S U N l r
    (pow_ne_zero _ han) (pow_ne_zero _ han')
    (by rw [hU]; exact mul_ne_zero (pow_ne_zero _ han) (pow_ne_zero _ han')) hscale hmap J hne hmin
  have hn : N'=N := by
    change flattenTwo (normalizedRecipNumerator g A B _ _ _ _ _ _) = _
    rw [normalizedRecipNumerator_map,map_intCast]
    simp only [q',flatten_nestedRecipArcs]
    rfl
  rw [hn]
  refine ⟨hSk.1,hSk.2.1,?_⟩
  simpa only [e,RingHom.id_apply,hU,l,r,←pow_mul,pow_add,mul_assoc,mul_left_comm,mul_comm] using hSk.2.2
end DotFaltRothLeadingCoefficient
end

-- FaltArchActualBothReciprocal
section
namespace DotFaltArchRootMass
open DotFaltGraphSaturation DotFaltIntegralJet DotFaltActualTensorJet
open DotFaltActualAntidiagonal DotFaltAuxiliarySection DotFaltRothLeadingCoefficient
open DotFaltPowerSeriesMass DotFaltArchSecant
set_option maxHeartbeats 2500000 in
theorem real_both_reciprocal_raw_bound {g A B : ℕ} (c : ℤ) (hc : c≠0)
    (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (r R₀ T M L : ℝ) (hr : 0<r) (hR : 0<R₀) (hT : 0≤T)
    (hM : 1≤M) (hVM : 3*R₀≤M) (hHM : 1+|(c:ℝ)| * T^(2*g+1)≤M)
    (hcap : |(c:ℝ)⁻¹| * (3*R₀)^2+|(c:ℝ)⁻¹| * T≤T^(2*g+2))
    (hArc : ∀ u v : ℝ, |recipH g (c:ℝ) u|≤5/4 →
      (FiniteMass r (recipArcU g (c:ℝ) u) ∧ mass r (recipArcU g (c:ℝ) u)≤|u| * (4/3)) ∧
      (FiniteMass r (recipArcV g (c:ℝ) u v) ∧ mass r (recipArcV g (c:ℝ) u v)≤|v| * 2 * (4/3)^(g+1)))
    (u a u' a' x y z t : ℝ)
    (hx : u*x=1) (hz : u'*z=1)
    (hy : y^2=x^(2*g+1)+(c:ℝ)) (ht : t^2=z^(2*g+1)+(c:ℝ))
    (hyn : y≠0) (htn : t≠0)
    (h : a^2=u*recipH g (c:ℝ) u) (h' : a'^2=u'*recipH g (c:ℝ) u')
    (ha : a=y*u^(g+1)) (ha' : a'=t*u'^(g+1))
    (hH : 3/4≤recipH g (c:ℝ) u) (hH' : 3/4≤recipH g (c:ℝ) u')
    (hHup : |recipH g (c:ℝ) u|≤5/4) (hHup' : |recipH g (c:ℝ) u'|≤5/4)
    (hu : |u|≤L) (hu' : |u'|≤L) (hL : 0≤L) (hLT : L*(4/3)≤T)
    (hR₁ : |a| * 2*(4/3)^(g+1)≤R₀) (hR₂ : |a'| * 2*(4/3)^(g+1)≤R₀)
    (hsmall : |(c:ℝ)| * ((2*g+2:ℕ):ℝ) * L^(2*g+1)≤1/4)
    (hδ : a'+a≠0)
    (J : Fin 2 →₀ ℕ) (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : MvPowerSeries.coeff J P≠0)
    (hmin : ∀ I≤J, I≠J → MvPowerSeries.coeff I P=0) :
    let k := A+4*g*(J 0)
    let l := B+4*g*(J 1)
    let V := |a'+a|^m *
      (((1+|(c:ℝ)| * (2*g+2)*T^(2*g+1))^m*
        (columnMass (freeColumnNumerator w)*M^(2*(A+B))))/(2*R₀)^m)/(3/4)^m
    (‖MvPowerSeries.coeff J P‖*(r^(J 0)*r^(J 1)))^2≤
      V^2*(4/3)^(k+l)*|x|^k*|z|^l := by
  intro k l V
  let q := nestedRecipArcs g (c:ℝ) u a u' a'
  let Q := flattenTwo (normalizedRecipNumerator g A B (c:PowerSeries (PowerSeries ℝ))
    (q 0) (q 1) (q 2) (q 3) (freeColumnNumerator w))
  let ν := realRectMass r r hr.le hr.le (J 0) (J 1)
  obtain ⟨huM,haM⟩ := hArc u a hHup
  obtain ⟨huM',haM'⟩ := hArc u' a' hHup'
  have hν₀ : ν (q 0)≤T := by
    change ν (PowerSeries.map PowerSeries.C (recipArcU g (c:ℝ) u))≤T
    rw [show ν (PowerSeries.map PowerSeries.C (recipArcU g (c:ℝ) u)) = _ from realRectMass_left ..]
    exact ((truncMass_le_mass hr.le _ _ huM.1).trans huM.2).trans
      ((mul_le_mul_of_nonneg_right hu (by norm_num)).trans hLT)
  have hν₁ : ν (q 1)≤R₀ := by
    change ν (PowerSeries.map PowerSeries.C (recipArcV g (c:ℝ) u a))≤R₀
    rw [show ν (PowerSeries.map PowerSeries.C (recipArcV g (c:ℝ) u a)) = _ from realRectMass_left ..]
    exact ((truncMass_le_mass hr.le _ _ haM.1).trans haM.2).trans hR₁
  have hν₂ : ν (q 2)≤T := by
    change ν (PowerSeries.C (recipArcU g (c:ℝ) u'))≤T
    rw [show ν (PowerSeries.C (recipArcU g (c:ℝ) u')) = _ from realRectMass_right ..]
    exact ((truncMass_le_mass hr.le _ _ huM'.1).trans huM'.2).trans
      ((mul_le_mul_of_nonneg_right hu' (by norm_num)).trans hLT)
  have hν₃ : ν (q 3)≤R₀ := by
    change ν (PowerSeries.C (recipArcV g (c:ℝ) u' a'))≤R₀
    rw [show ν (PowerSeries.C (recipArcV g (c:ℝ) u' a')) = _ from realRectMass_right ..]
    exact ((truncMass_le_mass hr.le _ _ haM'.1).trans haM'.2).trans hR₂
  have hνW : ν (q 3+q 1)≤2*R₀ :=
    (map_add_le_add ν _ _).trans (by linarith only [hν₃,hν₁])
  have hcur {S : Type} [CommRing S] (U Y : S)
      (hY : Y^2=U*(1+(c:S)*U^(2*g+1))) : Y^2=U+(c:S)*U^(2*g+2) := by
    rw [hY,pow_succ]
    ring
  have hB : (q 1)^2=q 0+(c:PowerSeries (PowerSeries ℝ))*(q 0)^(2*g+2) := by
    have hh := congrArg (PowerSeries.map (PowerSeries.C : ℝ →+* PowerSeries ℝ))
      (hcur (recipArcU g (c:ℝ) u) (recipArcV g (c:ℝ) u a)
        (by simpa only [map_intCast] using recipArc_curve g (c:ℝ) u a h))
    change (PowerSeries.map PowerSeries.C (recipArcV g (c:ℝ) u a))^2 =
      PowerSeries.map PowerSeries.C (recipArcU g (c:ℝ) u) +
      (c:PowerSeries (PowerSeries ℝ))*(PowerSeries.map PowerSeries.C (recipArcU g (c:ℝ) u))^(2*g+2)
    simpa only [map_pow,map_add,map_mul,map_intCast] using hh
  have hB' : (q 3)^2=q 2+(c:PowerSeries (PowerSeries ℝ))*(q 2)^(2*g+2) := by
    have hh := congrArg (PowerSeries.C : PowerSeries ℝ →+* PowerSeries (PowerSeries ℝ))
      (hcur (recipArcU g (c:ℝ) u') (recipArcV g (c:ℝ) u' a')
        (by simpa only [map_intCast] using recipArc_curve g (c:ℝ) u' a' h'))
    change (PowerSeries.C (recipArcV g (c:ℝ) u' a'))^2 =
      PowerSeries.C (recipArcU g (c:ℝ) u') +
      (c:PowerSeries (PowerSeries ℝ))*(PowerSeries.C (recipArcU g (c:ℝ) u'))^(2*g+2)
    simpa only [map_pow,map_add,map_mul,map_intCast] using hh
  have hconst (i : Fin 4) : MvPowerSeries.constantCoeff (flattenTwo (q i)) =
      (![u,a,u',a'] : Fin 4 → ℝ) i := by
    rw [show flattenTwo (q i)=twoRecipArcs g (c:ℝ) u a u' a' i from flatten_nestedRecipArcs ..]
    exact twoRecipArcs_const ..
  have hWc : MvPowerSeries.constantCoeff (flattenTwo (q 3+q 1))=a'+a := by
    rw [map_add,map_add,hconst,hconst]
    rfl
  have hS (i j : Fin 4) : MvPowerSeries.constantCoeff (flattenTwo (secantSum (2*g+2) (q i) (q j))) =
      secantSum (2*g+2) ((![u,a,u',a'] : Fin 4 → ℝ) i) ((![u,a,u',a'] : Fin 4 → ℝ) j) := by
    simp only [secantSum,map_sum,map_mul,map_pow,hconst]
  have hCc : MvPowerSeries.constantCoeff
      (flattenTwo (1+(c:PowerSeries (PowerSeries ℝ))*secantSum (2*g+2) (q 0) (q 2))) =
        1+(c:ℝ)*secantSum (2*g+2) u u' := by
    simp only [map_add,map_one,map_mul,map_intCast,hS]
    rfl
  have hCpos := reciprocal_complement_real g (c:ℝ) L u u' hL hu hu' hsmall
  obtain ⟨hneQ,hminQ,hcoef⟩ :=
    real_reciprocal_raw_coefficient c w u a u' a' x y z t hx hz hy ht hyn htn h h' ha ha' J P hP hne hmin
  change MvPowerSeries.coeff J Q=_ at hcoef
  have hb := real_reciprocal_pivot c hc w m hN r r R₀ (2*R₀) T M hr hr hR.le (by positivity) hT hM
    (by linarith) hHM (by convert hcap using 2 <;> ring) J (q 0) (q 1) (q 2) (q 3) hB hB'
    hν₀ hν₂ hν₁ hνW Q rfl (by rwa [hWc]) (by rw [hCc]; linarith) hneQ hminQ
  rw [hWc,hCc,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1+(c:ℝ)*secantSum (2*g+2) u u'),
    Real.norm_eq_abs,hcoef,Real.norm_eq_abs] at hb
  have hrpow : 0≤r^(J 0)*r^(J 1) := mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hr.le _)
  have hbd : |a^k*a'^l*(MvPowerSeries.coeff J P*(r^(J 0)*r^(J 1)))|≤V := by
    have hrw : |a^k*a'^l*(MvPowerSeries.coeff J P*(r^(J 0)*r^(J 1)))|=
        |a^k*a'^l*MvPowerSeries.coeff J P| * (r^(J 0)*r^(J 1)) := by
      rw [show a^k*a'^l*(MvPowerSeries.coeff J P*(r^(J 0)*r^(J 1))) =
        (a^k*a'^l*MvPowerSeries.coeff J P)*(r^(J 0)*r^(J 1)) by ring,
        abs_mul,abs_of_nonneg hrpow]
    rw [hrw]
    apply (le_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<3/4) _)).2
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hCpos _) (by positivity)).trans ?_
    simpa only [k,l,mul_assoc] using hb
  have hax : a^2*x=recipH g (c:ℝ) u := by rw [h,mul_right_comm,hx,one_mul]
  have haz : a'^2*z=recipH g (c:ℝ) u' := by rw [h',mul_right_comm,hz,one_mul]
  have hfinal := reciprocal_raw_norm_squared a a' x z _ _ _ V k l hax haz hH hH' hbd
  rwa [abs_mul,abs_of_nonneg hrpow,←Real.norm_eq_abs] at hfinal
end DotFaltArchRootMass
end

-- FaltArchUniformReciprocalSmall
section
namespace DotFaltPowerSeriesMass
open DotFaltIntegralJet DotFaltAuxiliarySection
theorem uniform_reciprocal_small_arguments (g : ℕ) (H : ℝ) (hH : 1≤H) :
    ∃ r : ℝ, 0<r ∧ r≤1 ∧ ∀ c u : ℝ, |recipH g c u|≤H →
      |4*(recipH g c u)^(2*g+1)| * r≤1/4 ∧
      r * |(recipH g c u)^(2*g)| * ((2*g+1:ℕ):ℝ) * (5/4:ℝ)^(2*g)≤1/8 := by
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
  refine ⟨r,hr,min_le_left _ _,fun c u h => ⟨?_,?_⟩⟩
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

-- FaltArchChartConstants
section
namespace DotFaltArchRootMass
open DotFaltGraphSaturation DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection DotFaltArchSecant
theorem real_arch_chart_cases (M x z : ℝ) (hM : 0≤M) :
    (|x|≤2*M ∧ |z|≤2*M) ∨ (M≤|x| ∧ M≤|z|) ∨
      (|x|≤M ∧ 2*M≤|z|) ∨ (2*M≤|x| ∧ |z|≤M) := by
  by_cases hx : |x|≤2*M <;> by_cases hz : |z|≤2*M
  · exact Or.inl ⟨hx,hz⟩
  · by_cases hX : M≤|x|
    · exact Or.inr (Or.inl ⟨hX,by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_ge hX,le_of_not_ge hz⟩))
  · by_cases hZ : M≤|z|
    · exact Or.inr (Or.inl ⟨by linarith,hZ⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨le_of_not_ge hx,le_of_not_ge hZ⟩))
  · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
theorem real_reciprocal_comparison_constants (g : ℕ) (c L : ℝ) (hL : 0≤L) :
    ∃ R T M : ℝ, 0<R ∧ 0≤T ∧ 1≤M ∧ 2*(4/3:ℝ)^(g+1)≤R ∧
      L*(4/3)≤T ∧ 3*R≤M ∧ 1+|c| * T^(2*g+1)≤M ∧
      |c⁻¹| * (3*R)^2+|c⁻¹| * T≤T^(2*g+2) := by
  let R := 2*(4/3:ℝ)^(g+1)
  let U := |c⁻¹| * ((3*R)^2+1)
  let T := max (1+L*(4/3)) (1+U)
  have hT : 1≤T := (by linarith : 1≤1+L*(4/3)).trans (le_max_left _ _)
  have hU : U≤T := (le_add_of_nonneg_left zero_le_one).trans (le_max_right _ _)
  let M := max (3*R) (1+|c| * T^(2*g+1))
  have hT₀ : 0≤T := zero_le_one.trans hT
  have hM : 1≤M := (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (pow_nonneg hT₀ _))).trans (le_max_right _ _)
  refine ⟨R,T,M,by dsimp [R]; positivity,hT₀,hM,le_rfl,
    (le_add_of_nonneg_left zero_le_one).trans (le_max_left _ _),
    le_max_left _ _,le_max_right _ _,?_⟩
  have hRT : (3*R)^2≤(3*R)^2*T := le_mul_of_one_le_right (sq_nonneg _) hT
  have hProd := mul_le_mul_of_nonneg_left hRT (abs_nonneg c⁻¹)
  calc
    _ ≤ U*T := by dsimp [U]; linarith only [hProd]
    _ ≤ T^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hU hT₀
    _ ≤ _ := pow_le_pow_right₀ hT (by omega)
theorem reciprocal_ordinate_ne_of_distinct (g : ℕ) (c L u a u' a' x z : ℝ)
    (hL : 0≤L) (hu : |u|≤L) (hu' : |u'|≤L)
    (hsmall : |c| * ((2*g+2:ℕ):ℝ) * L^(2*g+1)≤1/4)
    (hx : u*x=1) (hz : u'*z=1) (hxz : x≠z)
    (ha : a^2=u*recipH g c u) (ha' : a'^2=u'*recipH g c u') : a'+a≠0 := by
  have hcur (q b : ℝ) (h : b^2=q*recipH g c q) : b^2=q+c*q^(2*g+2) := by
    rw [h,recipH,pow_succ]
    ring
  have h := reciprocal_secant_identity g c u a u' a' (hcur _ _ ha) (hcur _ _ ha')
  have hS := reciprocal_complement_real g c L u u' hL hu hu' hsmall
  intro hzero
  rw [hzero,mul_zero] at h
  have huEq : u'=u := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by linarith))
  rw [huEq] at hz
  apply hxz
  exact mul_left_cancel₀ (show u≠0 from fun hu₀ => by simp [hu₀] at hx) (hx.trans hz.symm)
end DotFaltArchRootMass
end

-- FaltArchCompactProjectiveBound
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection DotFaltRothLeadingCoefficient DotFaltActualAntidiagonal
theorem raw_square_normalize (F R A H₁ H₂ δ : ℝ) (m : ℕ)
    (hR : 0<R) (h₁ : 0≤H₁) (h₂ : 0≤H₂)
    (h : (F*R)^2≤(δ^m*A)^2*H₁*H₂) :
    F^2≤(A/R)^2*(H₁*H₂)*(δ^m)^2 := by
  have hR₂ : 0 < R^2 := pow_pos hR _
  have hs : F^2*R^2≤(δ^m*A)^2*H₁*H₂ := by
    rwa [←mul_pow]
  apply le_of_mul_le_mul_right _ hR₂
  refine hs.trans_eq ?_
  rw [div_pow]
  field_simp
  <;> ring
theorem arch_compact_coeff_projective {g A B : ℕ} (hg : 0<g)
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t R r H M : ℝ)
    (hxz : x≠z) (hy : y^2=x^(2*g+1)+(c:ℝ)) (ht : t^2=z^(2*g+1)+(c:ℝ))
    (hR : 1≤R) (hx : |x|≤R) (hz : |z|≤R)
    (hr : 0<r) (hH : 1≤H) (hM : 3*H≤M)
    (hcap₁ : (3*H)^(2*g+1)+|(c:ℝ)|≤M^2)
    (hcap₂ : (3*H)^2+|(c:ℝ)|≤M^(2*g+1))
    (hyx : |x|+4*y^2*r≤H) (htz : |z|+4*t^2*r≤H)
    (hyb : 2*|y|≤H) (htb : 2*|t|≤H)
    (hsmall : r*((2*g+1:ℕ):ℝ)*H^(2*g)≤1/8)
    (J : Fin 2 →₀ ℕ) (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : MvPowerSeries.coeff J P≠0)
    (hmin : ∀ I≤J,I≠J → MvPowerSeries.coeff I P=0) :
    let d : ℕ := 2*g+1
    let ε := |2*(d:ℝ)*(c:ℝ)|/(2*(d:ℝ)*H+2*H*(1+(d:ℝ)^2*H^d))
    let C₀ := max (2*M) ((d:ℝ)*M^(2*g))
    let Q := ((C₀*R^(2*g+2))/ε)^m*(columnMass (freeColumnNumerator w)*M^(A+B))
    ‖MvPowerSeries.coeff J P‖^2 ≤
      (Q/(r^(J 0)*r^(J 1)))^2 *
      ((max 1 |x|)^(A+4*g*(J 0))*(max 1 |z|)^(B+4*g*(J 1))) *
      (realRothProjectiveDistance g x y z t ^m)^2 := by
  intro d ε C₀ Q
  let δ := realRothProjectiveDistance g x y z t
  have hδ := realRothProjectiveDistance_pos g x y z t hxz
  have hΔ := affine_distance_le_real_projective g x y z t R δ hR hx hz
    (minor_le_realRothProjectiveDistance g x y z t)
  have h₀ := actual_real_compact_full_bound hg c hc w m hN x y z t hxz hy ht r H M hr hH hM
    hcap₁ hcap₂ hyx htz hyb htb hsmall J P hP hne hmin
  change _ ≤ (C₀*(max |z-x| |t+y|)/ε)^m*(columnMass (freeColumnNumerator w)*M^(A+B)) at h₀
  have hε : 0<ε := by
    have hh : (c:ℝ)≠0 := by exact_mod_cast hc
    have hd : (0:ℝ)<(d:ℝ) := by dsimp [d]; positivity
    dsimp [ε]
    apply div_pos
    · exact abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hd.ne') hh)
    · positivity
  have hC : 0≤C₀ := (show 0≤2*M by linarith).trans (le_max_left _ _)
  have hM0 : 0≤M := by linarith
  have hcm : 0≤columnMass (freeColumnNumerator w) := by unfold columnMass; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hscaled := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hC) hε.le)
  have hn := pow_le_pow_left₀ (div_nonneg (mul_nonneg hC (le_trans (abs_nonneg _) (le_max_left _ _))) hε.le) hscaled m
  have hb : ‖MvPowerSeries.coeff J P‖*(r^(J 0)*r^(J 1))≤δ^m*Q := by
    refine h₀.trans ((mul_le_mul_of_nonneg_right hn (mul_nonneg hcm (pow_nonneg hM0 _))).trans_eq ?_)
    dsimp only [Q]
    rw [show C₀*(R^(2*g+2)*δ)/ε=δ*((C₀*R^(2*g+2))/ε) by ring,mul_pow]
    ring
  have h₁ := pow_le_pow_left₀ (by positivity : 0≤‖MvPowerSeries.coeff J P‖*(r^(J 0)*r^(J 1))) hb 2
  let X := (max 1 |x|)^(A+4*g*(J 0))
  let Z := (max 1 |z|)^(B+4*g*(J 1))
  have hX : 1≤X := one_le_pow₀ (le_max_left _ _)
  have hZ : 1≤Z := one_le_pow₀ (le_max_left _ _)
  exact raw_square_normalize _ _ Q X Z δ m (by positivity)
    (zero_le_one.trans hX) (zero_le_one.trans hZ)
    (h₁.trans ((le_mul_of_one_le_right (sq_nonneg _) hX).trans
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (zero_le_one.trans hX)) hZ)))
end DotFaltArchRootMass
end

-- FaltArchReciprocalProjectiveBound
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection
open DotFaltActualAntidiagonal DotFaltRothLeadingCoefficient DotFaltArchSecant DotFaltPowerSeriesMass
set_option maxHeartbeats 1500000 in
theorem arch_reciprocal_coeff_projective {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t r R T M L : ℝ) (hr : 0<r) (hR : 0<R) (hT : 0≤T) (hM : 1≤M)
    (hVM : 3*R≤M) (hHM : 1+|(c:ℝ)| * T^(2*g+1)≤M)
    (hcap : |(c:ℝ)⁻¹| * (3*R)^2+|(c:ℝ)⁻¹| * T≤T^(2*g+2))
    (hR₀ : 2*(4/3:ℝ)^(g+1)≤R)
    (hArc : ∀ u v : ℝ, |recipH g (c:ℝ) u|≤5/4 →
      (FiniteMass r (recipArcU g (c:ℝ) u) ∧ mass r (recipArcU g (c:ℝ) u)≤|u| * (4/3)) ∧
      (FiniteMass r (recipArcV g (c:ℝ) u v) ∧ mass r (recipArcV g (c:ℝ) u v)≤|v| * 2 * (4/3)^(g+1)))
    (hX : 1≤|x|) (hZ : 1≤|z|) (hxz : x≠z)
    (hu : |x⁻¹|≤L) (hu' : |z⁻¹|≤L) (hL : 0≤L) (hL20 : L≤1/20) (hLT : L*(4/3)≤T)
    (hsmall : |(c:ℝ)| * ((2*g+2:ℕ):ℝ) * L^(2*g+1)≤1/4)
    (hy : y^2=x^(2*g+1)+(c:ℝ)) (ht : t^2=z^(2*g+1)+(c:ℝ))
    (J : Fin 2 →₀ ℕ) (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : MvPowerSeries.coeff J P≠0) (hmin : ∀ I≤J,I≠J → MvPowerSeries.coeff I P=0) :
    let k := A+4*g*(J 0)
    let l := B+4*g*(J 1)
    let Q := (((1+|(c:ℝ)| * (2*g+2)*T^(2*g+1))^m*
       (columnMass (freeColumnNumerator w)*M^(2*(A+B))))/(2*R)^m)/(3/4)^m
    ‖MvPowerSeries.coeff J P‖^2 ≤
      (Q/(r^(J 0)*r^(J 1)))^2*(4/3)^(k+l)*((max 1 |x|)^k*(max 1 |z|)^l)*
        (realRothProjectiveDistance g x y z t^m)^2 := by
  intro k l Q
  let u := x⁻¹
  let v := z⁻¹
  let a := y*u^(g+1)
  let b := t*v^(g+1)
  obtain ⟨hx,ha,hH,hHup,hA,hyn,_⟩ :=
    reciprocal_real_coordinates g (c:ℝ) L x y hL hL20 (by intro h; norm_num [h] at hX) hu hy hsmall
  obtain ⟨hz,hb,hK,hKup,hB,htn,_⟩ :=
    reciprocal_real_coordinates g (c:ℝ) L z t hL hL20 (by intro h; norm_num [h] at hZ) hu' ht hsmall
  have hδ₀ := reciprocal_ordinate_ne_of_distinct g (c:ℝ) L u a v b x z hL hu hu' hsmall hx hz hxz ha hb
  have hδ := reciprocal_ordinate_le_real_projective g x y z t u v a b _ hx hz rfl rfl hX hZ
    (minor_le_realRothProjectiveDistance g x y z t)
  have hR₁ : |a| * 2*(4/3)^(g+1)≤R := by
    have hAu : |a|≤1 := hA.trans (by norm_num)
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hAu).trans hR₀
  have hR₂ : |b| * 2*(4/3)^(g+1)≤R := by
    have hBu : |b|≤1 := hB.trans (by norm_num)
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hBu).trans hR₀
  have hh := real_both_reciprocal_raw_bound c hc w m hN r R T M L hr hR hT hM hVM hHM hcap
    hArc u a v b x y z t hx hz hy ht hyn htn ha hb rfl rfl hH hK hHup hKup hu hu' hL hLT hR₁ hR₂
    hsmall hδ₀ J P hP hne hmin
  let ρ := r^(J 0)*r^(J 1)
  let δ := realRothProjectiveDistance g x y z t
  let D := (4/3:ℝ)^(k+l)
  have hD : 0≤D := by positivity
  have hcm : 0≤columnMass (freeColumnNumerator w) := by unfold columnMass; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hQ : 0≤Q := by
    dsimp [Q]
    positivity
  have hform : |b+a|^m * (((1+|(c:ℝ)| * (2*g+2)*T^(2*g+1))^m*
       (columnMass (freeColumnNumerator w)*M^(2*(A+B))))/(2*R)^m)/(3/4)^m = |b+a|^m*Q := by
    dsimp only [Q]
    ring
  rw [hform] at hh
  change (‖MvPowerSeries.coeff J P‖*ρ)^2 ≤
    (|b+a|^m*Q)^2*D*|x|^k*|z|^l at hh
  have hW := pow_le_pow_left₀ (by positivity :
    0≤|b+a|^m*Q) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hδ m) hQ) 2
  have hh' : (‖MvPowerSeries.coeff J P‖*ρ)^2 ≤
    (δ^m*Q)^2*(D*|x|^k)*|z|^l := by
    refine hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hD) (pow_nonneg (abs_nonneg _) _))
        (pow_nonneg (abs_nonneg _) _)).trans_eq ?_)
    ring
  have h := raw_square_normalize _ ρ Q (D*|x|^k) (|z|^l) δ m (by dsimp [ρ]; positivity)
    (mul_nonneg hD (pow_nonneg (abs_nonneg _) _)) (pow_nonneg (abs_nonneg _) _) hh'
  rw [max_eq_right hX,max_eq_right hZ]
  exact h.trans_eq (by dsimp [D,ρ,δ]; ring)
end DotFaltArchRootMass
end

-- FaltArchFullUniform
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection
open DotFaltActualAntidiagonal DotFaltRothLeadingCoefficient DotFaltArchSecant DotFaltPowerSeriesMass
open MvPowerSeries
set_option maxHeartbeats 4000000 in
theorem arch_full_coefficient_uniform {g A B : ℕ} (hg : 0<g)
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (J : Fin 2 →₀ ℕ) :
    ∃ K : ℝ, 0<K ∧ ∀ x y z t : ℝ, x≠z →
      y^2=x^(2*g+1)+(c:ℝ) → t^2=z^(2*g+1)+(c:ℝ) →
      ∀ P : MvPowerSeries (Fin 2) ℝ,
        P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w) →
        coeff J P≠0 → (∀ I≤J,I≠J → coeff I P=0) →
        ‖coeff J P‖^2 ≤ K *
          ((max 1 |x|)^(A+4*g*(J 0))*(max 1 |z|)^(B+4*g*(J 1))) *
          (realRothProjectiveDistance g x y z t^m)^2 := by
  obtain ⟨N,L,hN20,hLinv,hL,hL20,hsmall⟩ := exists_real_reciprocal_cutoff g (c:ℝ)
  have hN1 : 1≤N := by linarith
  have hN0 : 0<N := by linarith
  obtain ⟨r,H,M,hr,_,hH,hM,hcap₁,hcap₂,hsC,hcomp⟩ :=
    uniform_compact_real_constants g (c:ℝ) (2*N) (by linarith)
  obtain ⟨s,hs,_,hsA⟩ := uniform_reciprocal_small_arguments g (5/4) (by norm_num)
  obtain ⟨R,T,M',hR,hT,hM',hR₀,hLT,hVM,hHM,hcap⟩ :=
    real_reciprocal_comparison_constants g (c:ℝ) L hL.le
  have hArc (u v : ℝ) (hU : |recipH g (c:ℝ) u|≤5/4) :=
    recip_arc_unscaled_mass g (c:ℝ) u v s hs (hsA _ _ hU).1 (hsA _ _ hU).2
  let E := max 2 (4*(5/3:ℝ)^(g+1))
  have hE : 2≤E := le_max_left _ _
  have hE' : 4*(5/3:ℝ)^(g+1)≤E := le_max_right _ _
  have δ₀pos : 0 < (1/2:ℝ)/N^(g+1) := div_pos (by norm_num) (pow_pos hN0 _)
  let δ₀ := (1/2:ℝ)/N^(g+1)
  let F := columnMass (freeColumnNumerator w)
  let d := 2*g+1
  let ε := |2*(d:ℝ)*(c:ℝ)|/(2*(d:ℝ)*H+2*H*(1+(d:ℝ)^2*H^d))
  let C₀ := max (2*M) ((d:ℝ)*M^(2*g))
  let Qc := ((C₀*(2*N)^(2*g+2))/ε)^m*(F*M^(A+B))
  let Qr := (((1+|(c:ℝ)| * (2*g+2)*T^(2*g+1))^m*(F*M'^(2*(A+B))))/(2*R)^m)/(3/4)^m
  let i := J 0
  let j := J 1
  let k := A+4*g*i
  let l := B+4*g*j
  let Kc := (Qc/(r^i*r^j))^2
  let Kr := (Qr/(s^i*s^j))^2*(4/3)^(k+l)
  let KmL := (F*E^A*H^B/(δ₀^m*(s^i*r^j)))^2*(4/3)^(4*g*i)
  let KmR := (F*H^A*E^B/(δ₀^m*(r^i*s^j)))^2*(4/3)^(4*g*j)
  let K := 1+Kc+Kr+KmL+KmR
  have hKc : 0≤Kc := sq_nonneg _
  have hKr : 0≤Kr := by dsimp only [Kr]; positivity
  have hKL : 0≤KmL := by dsimp only [KmL]; positivity
  have hKR : 0≤KmR := by dsimp only [KmR]; positivity
  have hbnd (U : ℝ) (h : U=Kc ∨ U=Kr ∨ U=KmL ∨ U=KmR) : U≤K := by
    rcases h with rfl | rfl | rfl | rfl <;> dsimp only [K] <;> linarith
  have Kpos : 0<K := by dsimp only [K]; linarith
  have hinv (x : ℝ) (hx : N≤ |x|) : |x⁻¹|≤L := by
    rw [hLinv,abs_inv]
    exact (inv_le_inv₀ (hN0.trans_le hx) hN0).2 hx
  have hneX (x : ℝ) (hx : N≤ |x|) : x≠0 := by
    intro he
    rw [he,abs_zero] at hx
    linarith
  refine ⟨K,Kpos,fun x y z t hxz hy ht P hP hne hmin => ?_⟩
  let δ := realRothProjectiveDistance g x y z t
  let X := (max 1 |x|)^k
  let Z := (max 1 |z|)^l
  have hX : 1≤X := one_le_pow₀ (le_max_left _ _)
  have hZ : 1≤Z := one_le_pow₀ (le_max_left _ _)
  have hadd (U : ℝ) (h : U≤K) : U*(X*Z)*(δ^m)^2≤K*(X*Z)*(δ^m)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (mul_nonneg (zero_le_one.trans hX) (zero_le_one.trans hZ))) (sq_nonneg _)
  rcases real_arch_chart_cases N x z hN0.le with hC | hB | hRight | hLeft
  · obtain ⟨hxC,hyC⟩ := hcomp x y hC.1 hy
    obtain ⟨hzC,htC⟩ := hcomp z t hC.2 ht
    have hh := arch_compact_coeff_projective hg c hc w m hN x y z t (2*N) r H M hxz hy ht
      (by linarith) hC.1 hC.2 hr hH hM hcap₁ hcap₂ hxC hzC hyC htC hsC J P hP hne hmin
    exact hh.trans (hadd Kc (hbnd Kc (Or.inl rfl)))
  · have hh := arch_reciprocal_coeff_projective c hc w m hN x y z t s R T M' L hs hR hT hM'
      hVM hHM hcap hR₀ hArc (hN1.trans hB.1) (hN1.trans hB.2) hxz (hinv x hB.1) (hinv z hB.2)
      hL.le hL20 hLT hsmall hy ht J P hP hne hmin
    exact hh.trans (hadd Kr (hbnd Kr (Or.inr (Or.inl rfl))))
  · have hZL : N≤ |z| := by linarith only [hN0,hRight.2]
    obtain ⟨hz,ha,hHlo,hHup,_,htn,htB⟩ :=
      reciprocal_real_coordinates g (c:ℝ) L z t hL.le hL20 (hneX z hZL) (hinv z hZL) ht hsmall
    obtain ⟨hxC,hyC⟩ := hcomp x y (by linarith only [hN0,hRight.1]) hy
    let a := t*(z⁻¹)^(g+1)
    have hm := actual_real_mixed_right w (c:ℝ) x y z t a (z⁻¹) r s H E N hr hs hH hE hE'
      hN1 hRight.1 hRight.2 hxC hyC hsC hz ht htn ha rfl hHlo htB
      (hsA _ _ hHup).1 (hsA _ _ hHup).2 J m
    rw [←hP] at hm
    have hpow : 0<(r^i*s^j)^2 := by positivity
    have hv : ‖coeff J P‖^2 ≤ KmR*(X*Z)*(δ^m)^2 := by
      apply le_of_mul_le_mul_right _ hpow
      rw [←mul_pow]
      have hz1 : 1≤ |z| := hN1.trans hZL
      change _ ≤ (F*H^A*E^B/(δ₀^m*(r^i*s^j)))^2*(4/3)^(4*g*j)*(X*Z)*(δ^m)^2*(r^i*s^j)^2
      have hEq : (F*H^A*E^B/(δ₀^m*(r^i*s^j)))^2*(4/3)^(4*g*j)*(X*Z)*(δ^m)^2*(r^i*s^j)^2 =
          X*((F*H^A*E^B)^2*(4/3)^(4*g*j)*|z|^l*((δ/δ₀)^m)^2) := by
        dsimp only [Z]
        rw [max_eq_right hz1,div_pow]
        field_simp [δ₀pos.ne',hr.ne',hs.ne']
        <;> ring
      rw [hEq]
      exact hm.trans (le_mul_of_one_le_left (by positivity) hX)
    exact hv.trans (hadd KmR (hbnd KmR (Or.inr (Or.inr (Or.inr rfl)))))
  · have hXL : N≤ |x| := by linarith only [hN0,hLeft.1]
    obtain ⟨hx,ha,hHlo,hHup,_,hyn,hyB⟩ :=
      reciprocal_real_coordinates g (c:ℝ) L x y hL.le hL20 (hneX x hXL) (hinv x hXL) hy hsmall
    obtain ⟨hzC,htC⟩ := hcomp z t (by linarith only [hN0,hLeft.2]) ht
    let a := y*(x⁻¹)^(g+1)
    have hm := actual_real_mixed_left w (c:ℝ) x y z t a (x⁻¹) s r H E N hs hr hH hE hE'
      hN1 hLeft.1 hLeft.2 hzC htC hsC hx hy hyn ha rfl hHlo hyB
      (hsA _ _ hHup).1 (hsA _ _ hHup).2 J m
    rw [←hP] at hm
    have hpow : 0<(s^i*r^j)^2 := by positivity
    have hv : ‖coeff J P‖^2 ≤ KmL*(X*Z)*(δ^m)^2 := by
      apply le_of_mul_le_mul_right _ hpow
      rw [←mul_pow]
      have hx1 : 1≤ |x| := hN1.trans hXL
      change _ ≤ (F*E^A*H^B/(δ₀^m*(s^i*r^j)))^2*(4/3)^(4*g*i)*(X*Z)*(δ^m)^2*(s^i*r^j)^2
      have hEq : (F*E^A*H^B/(δ₀^m*(s^i*r^j)))^2*(4/3)^(4*g*i)*(X*Z)*(δ^m)^2*(s^i*r^j)^2 =
          Z*((F*E^A*H^B)^2*(4/3)^(4*g*i)*|x|^k*((δ/δ₀)^m)^2) := by
        dsimp only [X]
        rw [max_eq_right hx1,div_pow]
        field_simp [δ₀pos.ne',hr.ne',hs.ne']
        <;> ring
      rw [hEq]
      exact hm.trans (le_mul_of_one_le_left (by positivity) hZ)
    exact hv.trans (hadd KmL (hbnd KmL (Or.inr (Or.inr (Or.inl rfl)))))
end DotFaltArchRootMass
end

-- FaltArchFactorGrowth
section
namespace DotFaltArchRootMass
theorem real_arch_factor_growth (g A B i j m : ℕ)
    (F Cc Mc Cr Mr E H q r s : ℝ)
    (hF : 0≤F) (hCc : 0≤Cc) (hMc : 0≤Mc) (hCr : 0≤Cr) (hMr : 0≤Mr)
    (hE : 0≤E) (hH : 0≤H) (hq : 0≤q) (hr : 0≤r) (hs : 0≤s) :
    let W := 2+Cc+Mc+Cr+Mr+E+H+q+r+s+(4/3)
    let L := (max 1 F)^2*W^(2*m+5*(A+B)+(4*g+2)*(i+j))
    1+(F*Cc^m*Mc^(A+B)*r^i*r^j)^2 +
      (F*Cr^m*Mr^(2*(A+B))*s^i*s^j)^2*(4/3)^(A+B+4*g*(i+j)) +
      (F*E^A*H^B*q^m*s^i*r^j)^2*(4/3)^(4*g*i) +
      (F*H^A*E^B*q^m*r^i*s^j)^2*(4/3)^(4*g*j) ≤ 5*L := by
  intro W L
  let n := 2*m+5*(A+B)+(4*g+2)*(i+j)
  let F' := max 1 F
  have hW : 1≤W := by dsimp only [W]; linarith
  have hF' : 1≤F' := le_max_left _ _
  have hW' : 0≤W := zero_le_one.trans hW
  have h4 : 0≤(4/3:ℝ) := by norm_num
  have h4W : (4/3:ℝ)≤W := by dsimp only [W]; linarith
  have b₁ : 0≤F' := zero_le_one.trans hF'
  have hfW : F≤F' := le_max_right _ _
  have mulLE {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) (hc : 0≤c) (hb : 0≤b) : a*c≤b*d :=
    mul_le_mul hab hcd hc hb
  have hp (x : ℝ) (hx : 0≤x) (h : x≤W) (n : ℕ) : x^n≤W^n := pow_le_pow_left₀ hx h _
  have basic (a b c d : ℝ) (na nb nc nd : ℕ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
      (aW : a≤W) (bW : b≤W) (cW : c≤W) (dW : d≤W) :
      F*a^na*b^nb*c^nc*d^nd≤F'*W^(na+nb+nc+nd) := by
    simp only [pow_add]
    calc
      _ ≤ (((F'*W^na)*W^nb)*W^nc)*W^nd := by
        gcongr
      _ = _ := by ring
  have pack (X : ℝ) (hX : 0≤X) (e t : ℕ)
      (h : X≤F'*W^e) (hn : 2*e+t≤n) : X^2*(4/3)^t≤L := by
    have hs := pow_le_pow_left₀ hX h 2
    refine (mulLE hs (hp _ h4 h4W _) (pow_nonneg h4 _) (sq_nonneg _)).trans ?_
    rw [mul_pow,←pow_mul,Nat.mul_comm e 2,mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hn) (sq_nonneg _)
  have hbase : 1≤L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hF') (one_le_pow₀ hW)
  have h1 : (F*Cc^m*Mc^(A+B)*r^i*r^j)^2≤L := by
    have h := basic Cc Mc r r m (A+B) i j hCc hMc hr hr
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
    simpa only [pow_zero,mul_one] using pack _ (by positivity) _ 0 h (by simp only [n,Nat.add_mul,Nat.mul_add]; omega)
  have h2 : (F*Cr^m*Mr^(2*(A+B))*s^i*s^j)^2*(4/3)^(A+B+4*g*(i+j))≤L := by
    have h := basic Cr Mr s s m (2*(A+B)) i j hCr hMr hs hs
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
    exact pack _ (by positivity) _ _ h (by simp only [n,Nat.add_mul,Nat.mul_add]; omega)
  have mpack (a b u v : ℝ) (ha : 0≤a) (hb : 0≤b) (hu : 0≤u) (hv : 0≤v)
      (aW : a≤W) (bW : b≤W) (uW : u≤W) (vW : v≤W) :
      F*a^A*b^B*q^m*u^i*v^j≤F'*W^(A+B+m+i+j) := by
    have h := basic a b q u A B m i ha hb hq hu aW bW (by dsimp only [W]; linarith) uW
    have hh := mulLE h (hp _ hv vW j) (pow_nonneg hv j) (mul_nonneg b₁ (pow_nonneg hW' _))
    simpa only [pow_add,mul_assoc] using hh
  have hi : 4*g*i≤4*g*(i+j) := Nat.mul_le_mul_left _ (by omega)
  have hj : 4*g*j≤4*g*(i+j) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (F*E^A*H^B*q^m*s^i*r^j)^2*(4/3)^(4*g*i)≤L := by
    have h := mpack E H s r hE hH hs hr
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
    exact pack _ (by positivity) _ _ h (by simp only [n,Nat.add_mul,Nat.mul_add] at hi hj ⊢; omega)
  have h4' : (F*H^A*E^B*q^m*r^i*s^j)^2*(4/3)^(4*g*j)≤L := by
    have h := mpack H E r s hH hE hr hs
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
      (by dsimp only [W]; linarith) (by dsimp only [W]; linarith)
    exact pack _ (by positivity) _ _ h (by simp only [n,Nat.add_mul,Nat.mul_add] at hi hj ⊢; omega)
  linarith only [hbase,h1,h2,h3,h4']
end DotFaltArchRootMass
end

-- FaltArchFullUniformQuantitative
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection
open DotFaltActualAntidiagonal DotFaltRothLeadingCoefficient DotFaltArchSecant DotFaltPowerSeriesMass
open MvPowerSeries
set_option maxHeartbeats 4000000 in
theorem arch_full_coefficient_uniform_quantitative {g : ℕ} (hg : 0<g)
    (c : ℤ) (hc : c≠0) :
    ∃ W : ℝ, 1≤W ∧ ∀ (A B : ℕ) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
      (_hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
      (J : Fin 2 →₀ ℕ), ∃ K : ℝ, 0<K ∧
      K≤5*(max 1 (columnMass (freeColumnNumerator w)))^2*
        W^(2*m+5*(A+B)+(4*g+2)*(J 0+J 1)) ∧
      ∀ x y z t : ℝ, x≠z →
      y^2=x^(2*g+1)+(c:ℝ) → t^2=z^(2*g+1)+(c:ℝ) →
      ∀ P : MvPowerSeries (Fin 2) ℝ,
        P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w) →
        coeff J P≠0 → (∀ I≤J,I≠J → coeff I P=0) →
        ‖coeff J P‖^2 ≤ K *
          ((max 1 |x|)^(A+4*g*(J 0))*(max 1 |z|)^(B+4*g*(J 1))) *
          (realRothProjectiveDistance g x y z t^m)^2 := by
  obtain ⟨N,L,hN20,hLinv,hL,hL20,hsmall⟩ := exists_real_reciprocal_cutoff g (c:ℝ)
  have hN1 : 1≤N := by linarith
  have hN0 : 0<N := by linarith
  obtain ⟨r,H,M,hr,_,hH,hM,hcap₁,hcap₂,hsC,hcomp⟩ :=
    uniform_compact_real_constants g (c:ℝ) (2*N) (by linarith)
  obtain ⟨s,hs,_,hsA⟩ := uniform_reciprocal_small_arguments g (5/4) (by norm_num)
  obtain ⟨R,T,M',hR,hT,hM',hR₀,hLT,hVM,hHM,hcap⟩ :=
    real_reciprocal_comparison_constants g (c:ℝ) L hL.le
  have hArc (u v : ℝ) (hU : |recipH g (c:ℝ) u|≤5/4) :=
    recip_arc_unscaled_mass g (c:ℝ) u v s hs (hsA _ _ hU).1 (hsA _ _ hU).2
  let E := max 2 (4*(5/3:ℝ)^(g+1))
  have hE : 2≤E := le_max_left _ _
  have hE' : 4*(5/3:ℝ)^(g+1)≤E := le_max_right _ _
  have δ₀pos : 0 < (1/2:ℝ)/N^(g+1) := div_pos (by norm_num) (pow_pos hN0 _)
  let δ₀ := (1/2:ℝ)/N^(g+1)
  let d := 2*g+1
  let ε := |2*(d:ℝ)*(c:ℝ)|/(2*(d:ℝ)*H+2*H*(1+(d:ℝ)^2*H^d))
  let C₀ := max (2*M) ((d:ℝ)*M^(2*g))
  let Cc := (C₀*(2*N)^(2*g+2))/ε
  let Cr := (1+|(c:ℝ)| * (2*g+2)*T^(2*g+1))/(2*R*(3/4))
  let W := 2+Cc+M+Cr+M'+E+H+δ₀⁻¹+r⁻¹+s⁻¹+(4/3)
  have hε : 0<ε := by
    have hh : (c:ℝ)≠0 := by exact_mod_cast hc
    have hd : (0:ℝ)<(d:ℝ) := by dsimp [d]; positivity
    dsimp only [ε]
    exact div_pos (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hd.ne') hh)) (by positivity)
  have hCc : 0≤Cc := by
    have hC₀ : 0≤C₀ := (show 0≤2*M by linarith).trans (le_max_left _ _)
    exact div_nonneg (mul_nonneg hC₀ (pow_nonneg (by positivity) _)) hε.le
  have hCr : 0≤Cr := by dsimp only [Cr]; positivity
  have hMr : 0≤M := by linarith
  have hW : 1≤W := by
    dsimp only [W]
    linarith only [hCc,hCr,hMr,hM',hE,hH,inv_nonneg.mpr δ₀pos.le,inv_nonneg.mpr hr.le,inv_nonneg.mpr hs.le]
  refine ⟨W,hW,fun A B w m hN J => ?_⟩
  let F := columnMass (freeColumnNumerator w)
  let Qc := ((C₀*(2*N)^(2*g+2))/ε)^m*(F*M^(A+B))
  let Qr := (((1+|(c:ℝ)| * (2*g+2)*T^(2*g+1))^m*(F*M'^(2*(A+B))))/(2*R)^m)/(3/4)^m
  let i := J 0
  let j := J 1
  let k := A+4*g*i
  let l := B+4*g*j
  let Kc := (Qc/(r^i*r^j))^2
  let Kr := (Qr/(s^i*s^j))^2*(4/3)^(k+l)
  let KmL := (F*E^A*H^B/(δ₀^m*(s^i*r^j)))^2*(4/3)^(4*g*i)
  let KmR := (F*H^A*E^B/(δ₀^m*(r^i*s^j)))^2*(4/3)^(4*g*j)
  let K := 1+Kc+Kr+KmL+KmR
  have hKc : 0≤Kc := sq_nonneg _
  have hKr : 0≤Kr := by dsimp only [Kr]; positivity
  have hKL : 0≤KmL := by dsimp only [KmL]; positivity
  have hKR : 0≤KmR := by dsimp only [KmR]; positivity
  have hbnd (U : ℝ) (h : U=Kc ∨ U=Kr ∨ U=KmL ∨ U=KmR) : U≤K := by
    rcases h with rfl | rfl | rfl | rfl <;> dsimp only [K] <;> linarith
  have Kpos : 0<K := by dsimp only [K]; linarith
  have hinv (x : ℝ) (hx : N≤ |x|) : |x⁻¹|≤L := by
    rw [hLinv,abs_inv]
    exact (inv_le_inv₀ (hN0.trans_le hx) hN0).2 hx
  have hneX (x : ℝ) (hx : N≤ |x|) : x≠0 := by
    intro he
    rw [he,abs_zero] at hx
    linarith
  have hF : 0≤F := by unfold F columnMass; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hGrowth := real_arch_factor_growth g A B i j m F Cc M Cr M' E H δ₀⁻¹ r⁻¹ s⁻¹ hF hCc hMr hCr
    (by linarith) (by linarith) (by linarith) (inv_nonneg.mpr δ₀pos.le) (inv_nonneg.mpr hr.le) (inv_nonneg.mpr hs.le)
  have ec : Kc=(F*Cc^m*M^(A+B)*(r⁻¹)^i*(r⁻¹)^j)^2 := by
    dsimp only [Kc,Qc,Cc]
    simp only [div_eq_mul_inv,mul_inv,inv_pow]
    ring
  have er : Kr=(F*Cr^m*M'^(2*(A+B))*(s⁻¹)^i*(s⁻¹)^j)^2*(4/3)^(A+B+4*g*(i+j)) := by
    dsimp only [Kr,Qr,Cr,k,l]
    simp only [div_eq_mul_inv,mul_inv,inv_pow,mul_pow]
    rw [show A+4*g*i+(B+4*g*j)=A+B+4*g*(i+j) by rw [Nat.mul_add]; omega]
    ring
  have eL : KmL=(F*E^A*H^B*(δ₀⁻¹)^m*(s⁻¹)^i*(r⁻¹)^j)^2*(4/3)^(4*g*i) := by
    dsimp only [KmL]
    simp only [div_eq_mul_inv,mul_inv,inv_pow]
    ring
  have eR : KmR=(F*H^A*E^B*(δ₀⁻¹)^m*(r⁻¹)^i*(s⁻¹)^j)^2*(4/3)^(4*g*j) := by
    dsimp only [KmR]
    simp only [div_eq_mul_inv,mul_inv,inv_pow]
    ring
  have hKK : K≤5*(max 1 F)^2*W^(2*m+5*(A+B)+(4*g+2)*(i+j)) := by
    dsimp only [K]
    rw [ec,er,eL,eR]
    convert hGrowth using 1 <;> ring
  refine ⟨K,Kpos,hKK,fun x y z t hxz hy ht P hP hne hmin => ?_⟩
  let δ := realRothProjectiveDistance g x y z t
  let X := (max 1 |x|)^k
  let Z := (max 1 |z|)^l
  have hX : 1≤X := one_le_pow₀ (le_max_left _ _)
  have hZ : 1≤Z := one_le_pow₀ (le_max_left _ _)
  have hadd (U : ℝ) (h : U≤K) : U*(X*Z)*(δ^m)^2≤K*(X*Z)*(δ^m)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (mul_nonneg (zero_le_one.trans hX) (zero_le_one.trans hZ))) (sq_nonneg _)
  rcases real_arch_chart_cases N x z hN0.le with hC | hB | hRight | hLeft
  · obtain ⟨hxC,hyC⟩ := hcomp x y hC.1 hy
    obtain ⟨hzC,htC⟩ := hcomp z t hC.2 ht
    have hh := arch_compact_coeff_projective hg c hc w m hN x y z t (2*N) r H M hxz hy ht
      (by linarith) hC.1 hC.2 hr hH hM hcap₁ hcap₂ hxC hzC hyC htC hsC J P hP hne hmin
    exact hh.trans (hadd Kc (hbnd Kc (Or.inl rfl)))
  · have hh := arch_reciprocal_coeff_projective c hc w m hN x y z t s R T M' L hs hR hT hM'
      hVM hHM hcap hR₀ hArc (hN1.trans hB.1) (hN1.trans hB.2) hxz (hinv x hB.1) (hinv z hB.2)
      hL.le hL20 hLT hsmall hy ht J P hP hne hmin
    exact hh.trans (hadd Kr (hbnd Kr (Or.inr (Or.inl rfl))))
  · have hZL : N≤ |z| := by linarith only [hN0,hRight.2]
    obtain ⟨hz,ha,hHlo,hHup,_,htn,htB⟩ :=
      reciprocal_real_coordinates g (c:ℝ) L z t hL.le hL20 (hneX z hZL) (hinv z hZL) ht hsmall
    obtain ⟨hxC,hyC⟩ := hcomp x y (by linarith only [hN0,hRight.1]) hy
    let a := t*(z⁻¹)^(g+1)
    have hm := actual_real_mixed_right w (c:ℝ) x y z t a (z⁻¹) r s H E N hr hs hH hE hE'
      hN1 hRight.1 hRight.2 hxC hyC hsC hz ht htn ha rfl hHlo htB
      (hsA _ _ hHup).1 (hsA _ _ hHup).2 J m
    rw [←hP] at hm
    have hpow : 0<(r^i*s^j)^2 := by positivity
    have hv : ‖coeff J P‖^2 ≤ KmR*(X*Z)*(δ^m)^2 := by
      apply le_of_mul_le_mul_right _ hpow
      rw [←mul_pow]
      have hz1 : 1≤ |z| := hN1.trans hZL
      change _ ≤ (F*H^A*E^B/(δ₀^m*(r^i*s^j)))^2*(4/3)^(4*g*j)*(X*Z)*(δ^m)^2*(r^i*s^j)^2
      have hEq : (F*H^A*E^B/(δ₀^m*(r^i*s^j)))^2*(4/3)^(4*g*j)*(X*Z)*(δ^m)^2*(r^i*s^j)^2 =
          X*((F*H^A*E^B)^2*(4/3)^(4*g*j)*|z|^l*((δ/δ₀)^m)^2) := by
        dsimp only [Z]
        rw [max_eq_right hz1,div_pow]
        field_simp [δ₀pos.ne',hr.ne',hs.ne']
        <;> ring
      rw [hEq]
      exact hm.trans (le_mul_of_one_le_left (by positivity) hX)
    exact hv.trans (hadd KmR (hbnd KmR (Or.inr (Or.inr (Or.inr rfl)))))
  · have hXL : N≤ |x| := by linarith only [hN0,hLeft.1]
    obtain ⟨hx,ha,hHlo,hHup,_,hyn,hyB⟩ :=
      reciprocal_real_coordinates g (c:ℝ) L x y hL.le hL20 (hneX x hXL) (hinv x hXL) hy hsmall
    obtain ⟨hzC,htC⟩ := hcomp z t (by linarith only [hN0,hLeft.2]) ht
    let a := y*(x⁻¹)^(g+1)
    have hm := actual_real_mixed_left w (c:ℝ) x y z t a (x⁻¹) s r H E N hs hr hH hE hE'
      hN1 hLeft.1 hLeft.2 hzC htC hsC hx hy hyn ha rfl hHlo hyB
      (hsA _ _ hHup).1 (hsA _ _ hHup).2 J m
    rw [←hP] at hm
    have hpow : 0<(s^i*r^j)^2 := by positivity
    have hv : ‖coeff J P‖^2 ≤ KmL*(X*Z)*(δ^m)^2 := by
      apply le_of_mul_le_mul_right _ hpow
      rw [←mul_pow]
      have hx1 : 1≤ |x| := hN1.trans hXL
      change _ ≤ (F*E^A*H^B/(δ₀^m*(s^i*r^j)))^2*(4/3)^(4*g*i)*(X*Z)*(δ^m)^2*(s^i*r^j)^2
      have hEq : (F*E^A*H^B/(δ₀^m*(s^i*r^j)))^2*(4/3)^(4*g*i)*(X*Z)*(δ^m)^2*(s^i*r^j)^2 =
          Z*((F*E^A*H^B)^2*(4/3)^(4*g*i)*|x|^k*((δ/δ₀)^m)^2) := by
        dsimp only [X]
        rw [max_eq_right hx1,div_pow]
        field_simp [δ₀pos.ne',hr.ne',hs.ne']
        <;> ring
      rw [hEq]
      exact hm.trans (le_mul_of_one_le_left (by positivity) hZ)
    exact hv.trans (hadd KmL (hbnd KmL (Or.inr (Or.inr (Or.inl rfl)))))
end DotFaltArchRootMass
end

-- FaltPadicDistanceSupport
section
namespace DotFaltChordal
open scoped Padic BigOperators
open MvPowerSeries DotFaltRothLeadingCoefficient DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_reflected_distance_pos_of_abscissa_ne (g : ℕ) (x y z t : ℚ_[p])
    (hxz : x≠z) : 0<padicRothDistance g x y z t := by
  unfold padicRothDistance
  by_cases hx : ‖x‖≤1 <;> by_cases hz : ‖z‖≤1
  · simp only [ite_eq_left hx,ite_eq_left hz]
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxz))).trans_le (le_max_left _ _)
  · simp [hx,hz]
  · simp [hx,hz]
  · simp only [ite_eq_right hx,ite_eq_right hz]
    have h : z⁻¹≠x⁻¹ := fun e => hxz (inv_injective e.symm)
    exact (norm_pos_iff.mpr (sub_ne_zero.mpr h)).trans_le (le_max_left _ _)
theorem padic_reflected_distance_le_one (g : ℕ) (c : ℤ) (x y z t : ℚ_[p])
    (hy : y^2=x^(2*g+1)+(c:ℚ_[p])) (ht : t^2=z^(2*g+1)+(c:ℚ_[p])) :
    padicRothDistance g x y z t ≤ 1 := by
  unfold padicRothDistance
  have ha (a b : ℚ_[p]) (ha : ‖a‖≤1) (hb : ‖b‖≤1) :
      ‖a+b‖≤1 := (Padic.nonarchimedean a b).trans (max_le ha hb)
  have hs (a b : ℚ_[p]) (ha₀ : ‖a‖≤1) (hb : ‖b‖≤1) :
      ‖a-b‖≤1 := by rw [sub_eq_add_neg]; exact ha _ _ ha₀ (by rwa [norm_neg])
  by_cases hx : ‖x‖≤1 <;> by_cases hz : ‖z‖≤1
  · simp only [ite_eq_left hx,ite_eq_left hz]
    exact max_le (hs _ _ hz hx)
      (ha _ _ (padic_affine_ordinate_integral g c z t ht hz) (padic_affine_ordinate_integral g c x y hy hx))
  · simp [hx,hz]
  · simp [hx,hz]
  · simp only [ite_eq_right hx,ite_eq_right hz]
    obtain ⟨hu,hv,_,_,_,_,_⟩ := padic_reciprocal_density g c x y hy (lt_of_not_ge hx)
    obtain ⟨hu',hv',_,_,_,_,_⟩ := padic_reciprocal_density g c z t ht (lt_of_not_ge hz)
    exact max_le (hs _ _ hu'.le hu.le) (ha _ _ hv'.le hv.le)
theorem full_padic_distance_eq_one_of_log_zeros (g : ℕ) (c : ℤ) (a b m : ℕ)
    (x y z t E : ℚ_[p]) (hm : 0<m)
    (hy : y^2=x^(2*g+1)+(c:ℚ_[p])) (ht : t^2=z^(2*g+1)+(c:ℚ_[p]))
    (hE : E≠0) (hδ : 0<padicRothDistance g x y z t)
    (hu : Real.log ‖E‖=0) (hx : Real.log (max 1 ‖x‖)=0)
    (hz : Real.log (max 1 ‖z‖)=0) (hD : facLog (2*(2*(g:ℤ)+1)*c).natAbs p=0)
    (h : ‖padicRothScaleAt g x y‖^a * ‖padicRothScaleAt g z t‖^b * ‖E‖ ≤
      (padicFullLoss (p:=p) g c*padicRothDistance g x y z t)^m) :
    padicRothDistance g x y z t=1 := by
  have hl := full_padic_log_of_weighted g c a b m x y z t E hy ht hE hδ h
  rw [hu,hx,hz,hD,mul_zero,mul_zero,zero_add,zero_add,zero_add] at hl
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hlog : 0≤Real.log (padicRothDistance g x y z t) :=
    nonneg_of_mul_nonneg_right hl hm'
  have hge := (Real.log_nonneg_iff hδ).mp hlog
  exact le_antisymm (padic_reflected_distance_le_one g c x y z t hy ht) hge
end DotFaltChordal
end

-- FaltRationalFullFiniteSupport
section
namespace DotFaltChordal
open scoped Padic BigOperators
open MvPowerSeries DotFaltRothLeadingCoefficient DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
def fullFiniteSupport (e x z : ℚ) (D : ℕ) : Finset ℕ :=
  e.num.natAbs.factorization.support ∪ e.den.factorization.support ∪
    x.den.factorization.support ∪ z.den.factorization.support ∪ D.factorization.support
theorem fullFiniteSupport_prime (e x z : ℚ) (D p : ℕ) (hp : p ∈ fullFiniteSupport e x z D) :
    p.Prime := by
  simp only [fullFiniteSupport,Finset.mem_union] at hp
  rcases hp with ((((ha | hb) | hx) | hz) | hD) <;> exact Nat.prime_of_mem_primeFactors ‹_›
theorem rational_full_finite_bound_canonical {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℚ) (hxz : x≠z)
    (hy : y^2=x^(2*g+1)+(c:ℚ)) (ht : t^2=z^(2*g+1)+(c:ℚ))
    (J : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℚ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    let D := (2*(2*(g:ℤ)+1)*c).natAbs;
    let S := fullFiniteSupport (coeff J P) x z D;
    -signedFiniteOrder (coeff J P) ≤
      ((A+4*g*(J 0):ℕ):ℝ)/2*finitePart x +
      ((B+4*g*(J 1):ℕ):ℝ)/2*finitePart z +
      (m:ℝ)*(Real.log D+∑ p ∈ S,finitePadicDistanceLog g x y z t p) := by
  intro D S
  apply rational_full_finite_place_bound c hc w m hN x y z t hy ht J P hP hne hmin S
    (fun p hp => fullFiniteSupport_prime _ _ _ _ _ hp)
  · intro p hp; simp only [S,fullFiniteSupport,Finset.mem_union,hp,true_or,or_true]
  · intro p hp; simp only [S,fullFiniteSupport,Finset.mem_union,hp,true_or,or_true]
  · intro p hp; simp only [S,fullFiniteSupport,Finset.mem_union,hp,true_or,or_true]
  · intro p hp; simp only [S,fullFiniteSupport,Finset.mem_union,hp,true_or,or_true]
  · intro p hp
    have h : p ∈ D.factorization.support := hp
    simp only [S,fullFiniteSupport,Finset.mem_union,h,or_true]
  · intro p _ hFact
    exact padic_reflected_distance_pos_of_abscissa_ne g _ _ _ _ (by exact_mod_cast hxz)
theorem rational_full_distance_one_outside {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ) (hm : 0<m)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℚ) (hxz : x≠z)
    (hy : y^2=x^(2*g+1)+(c:ℚ)) (ht : t^2=z^(2*g+1)+(c:ℚ))
    (J : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℚ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0)
    (p : ℕ) [Fact (Nat.Prime p)]
    (hp : p ∉ fullFiniteSupport (coeff J P) x z (2*(2*(g:ℤ)+1)*c).natAbs) :
    padicRothDistance g (x:ℚ_[p]) (y:ℚ_[p]) (z:ℚ_[p]) (t:ℚ_[p])=1 := by
  simp only [fullFiniteSupport,Finset.mem_union,not_or] at hp
  obtain ⟨⟨⟨⟨hn,hd⟩,hx⟩,hz⟩,hD⟩ := hp
  let f := algebraMap ℚ ℚ_[p]
  let Q := MvPowerSeries.map f P
  have hMap : Q = rawMixedSeries (2*g+1)
      ![(x:ℚ_[p]),(y:ℚ_[p]),(z:ℚ_[p]),(t:ℚ_[p])] (freeColumnNumerator w) := by
    rw [show Q = MvPowerSeries.map f P from rfl, hP, rawMixedSeries_map]
    have hvec : f ∘ (![x,y,z,t] : Fin 4 → ℚ) =
      ![(x:ℚ_[p]),(y:ℚ_[p]),(z:ℚ_[p]),(t:ℚ_[p])] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
  have hcoef (I : Fin 2 →₀ ℕ) : coeff I Q = ((coeff I P : ℚ):ℚ_[p]) := coeff_map _ _ _
  have hf : ((coeff J P : ℚ):ℚ_[p]) ≠ 0 := by exact_mod_cast hne
  have hQne : coeff J Q ≠ 0 := by rwa [hcoef]
  have hQmin (I : Fin 2 →₀ ℕ) (hi : I ≤ J) (hij : I≠J) : coeff I Q=0 := by
    rw [hcoef,hmin I hi hij,Rat.cast_zero]
  have hcurve : (y:ℚ_[p])^2=(x:ℚ_[p])^(2*g+1)+(c:ℚ_[p]) := by exact_mod_cast hy
  have hcurve' : (t:ℚ_[p])^2=(z:ℚ_[p])^(2*g+1)+(c:ℚ_[p]) := by exact_mod_cast ht
  have hδ : 0 < padicRothDistance g (x:ℚ_[p]) (y:ℚ_[p]) (z:ℚ_[p]) (t:ℚ_[p]) :=
    padic_reflected_distance_pos_of_abscissa_ne g _ _ _ _ (by exact_mod_cast hxz)
  have hw := actual_padic_full_all_charts c hc w m hN _ _ _ _ hcurve hcurve' hδ J Q hMap hQne hQmin
  rw [hcoef] at hw
  apply full_padic_distance_eq_one_of_log_zeros g c (A+4*g*(J 0)) (B+4*g*(J 1)) m
    _ _ _ _ _ hm hcurve hcurve' hf hδ _ _ _ _ hw
  · rw [padic_rat_log_norm hne,Finsupp.notMem_support_iff.mp hn,Finsupp.notMem_support_iff.mp hd]
    simp
  · rw [padic_rat_log_max_one,Finsupp.notMem_support_iff.mp hx]
    simp
  · rw [padic_rat_log_max_one,Finsupp.notMem_support_iff.mp hz]
    simp
  · rw [facLog,Finsupp.notMem_support_iff.mp hD]
    simp
end DotFaltChordal
end

-- FaltFullCoefficientProduct
section
namespace DotFaltChordal
open MvPowerSeries DotFaltRothLeadingCoefficient DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
open scoped BigOperators
theorem rational_full_product_of_arch {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℚ) (hxz : x≠z)
    (hy : y^2=x^(2*g+1)+(c:ℚ)) (ht : t^2=z^(2*g+1)+(c:ℚ))
    (J : Fin 2 →₀ ℕ) (P : MvPowerSeries (Fin 2) ℚ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I≤J,I≠J → coeff I P=0)
    (K δ : ℝ) (hK : 0<K) (hδ : 0<δ)
    (hArch :
      |((coeff J P : ℚ):ℝ)|^2 ≤ K *
        ((max 1 |(x:ℝ)|)^(A+4*g*(J 0))*(max 1 |(z:ℝ)|)^(B+4*g*(J 1))) *
        (δ^m)^2) :
    let D := (2*(2*(g:ℤ)+1)*c).natAbs
    let S := fullFiniteSupport (coeff J P) x z D
    0 ≤ Real.log K/2 +
      ((A+4*g*(J 0):ℕ):ℝ)/2*Height.logHeight₁ x +
      ((B+4*g*(J 1):ℕ):ℝ)/2*Height.logHeight₁ z +
      (m:ℝ)*(Real.log D+Real.log δ+∑ p ∈ S,finitePadicDistanceLog g x y z t p) := by
  intro D S
  let e := coeff J P
  let k := A+4*g*(J 0)
  let l := B+4*g*(J 1)
  let X := max 1 |(x:ℝ)|
  let Z := max 1 |(z:ℝ)|
  have hX : 0<X := zero_lt_one.trans_le (le_max_left _ _)
  have hZ : 0<Z := zero_lt_one.trans_le (le_max_left _ _)
  have he : 0 < |(e:ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
  have hp : Real.log (|(e:ℝ)|^2)≤Real.log (K*(X^k*Z^l)*(δ^m)^2) :=
    Real.log_le_log (pow_pos he _) hArch
  rw [Real.log_mul (by positivity : K*(X^k*Z^l)≠0) (by positivity : (δ^m)^2≠0),
    Real.log_mul hK.ne' (by positivity : X^k*Z^l≠0),
    Real.log_mul (pow_pos hX _).ne' (pow_pos hZ _).ne',
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at hp
  have hfin := rational_full_finite_bound_canonical c hc w m hN x y z t hxz hy ht J P hP hne hmin
  change -signedFiniteOrder e≤(k:ℝ)/2*finitePart x+(l:ℝ)/2*finitePart z+
    (m:ℝ)*(Real.log D+∑ p∈S,finitePadicDistanceLog g x y z t p) at hfin
  rw [signed_finite_order_eq_real_log e hne] at hfin
  rw [weighted_point_x_height g hy,weighted_point_x_height g ht]
  change 0≤Real.log K/2+(k:ℝ)/2*(Real.log X+finitePart x)+(l:ℝ)/2*(Real.log Z+finitePart z)+_
  norm_num at hp
  rw [Real.log_abs] at hfin
  nlinarith only [hp,hfin]
end DotFaltChordal
end
