import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk028

-- FaltActualRawFullReciprocal
section
open scoped Padic
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries DotFaltIntegralJet DotFaltGraphSaturation
open DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)]
set_option maxHeartbeats 2500000 in
private theorem flatten_evalFour_eq (g : ℕ) (l r : ℚ_[p]) (Z : Fin 4 → ℚ_[p])
    (f : FourPoly) :
    evalFour (fun i => flattenTwo (scaledNestedAffine (2*g+1) l r Z i)) f =
      flattenTwo (evalFour (scaledNestedAffine (2*g+1) l r Z) f) := by
  have h := DFunLike.congr_fun (evalFour_comp (flattenTwo (R:=ℚ_[p]))
    (scaledNestedAffine (2*g+1) l r Z)) f
  exact h.symm
set_option maxHeartbeats 2500000 in
theorem actual_raw_full_padic_reciprocal {g A B : ℕ}
    (c : ℤ) (hc : (c:ℤ_[p]) ≠ 0)
    (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (u a u' a' : ℤ_[p]) (x y z t : ℚ_[p])
    (hx : (u:ℚ_[p])*x=1) (hz : (u':ℚ_[p])*z=1)
    (hy : y^2=x^(2*g+1)+(c:ℚ_[p])) (ht : t^2=z^(2*g+1)+(c:ℚ_[p]))
    (hyn : y≠0) (htn : t≠0)
    (h : a^2=u*recipH g (c:ℤ_[p]) u) (h' : a'^2=u'*recipH g (c:ℤ_[p]) u')
    (ha : (a:ℚ_[p])=y*(u:ℚ_[p])^(g+1)) (ha' : (a':ℚ_[p])=t*(u':ℚ_[p])^(g+1))
    (hu : ‖u‖<1) (hu' : ‖u'‖<1) (hδ : a'+a≠0)
    (J : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℚ_[p])
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator v))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    ‖a‖^(A+4*g*(J 0))*‖a'‖^(B+4*g*(J 1))*‖coeff J P‖ ≤ ‖a'+a‖^m := by
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  let M := MvPowerSeries.map (σ:=Fin 2) e
  let q := twoRecipArcs g (c:ℤ_[p]) u a u' a'
  let f := freeColumnNumerator v
  let N := normalizedRecipNumerator g A B (c:MvPowerSeries (Fin 2) ℤ_[p])
    (q 0) (q 1) (q 2) (q 3) f
  let l := (a:ℚ_[p])^(4*g)
  let r := (a':ℚ_[p])^(4*g)
  let Z : Fin 4 → ℚ_[p] := ![x,y,z,t]
  let b := fun i => flattenTwo (scaledNestedAffine (2*g+1) l r Z i)
  let S := flattenTwo (evalFour (scaledNestedAffine (2*g+1) l r Z) f)
  let U := (M (q 1))^A*(M (q 3))^B
  have hmatch := twoRecipArcs_matches e g (c:ℤ_[p]) u a u' a' x y z t hx hz
    (by simpa only [map_intCast] using hy) (by simpa only [map_intCast] using ht)
    hyn htn h h' ha ha'
  change M (q 0)*b 0=1 ∧ M (q 2)*b 2=1 ∧ b 1=M (q 1)*(b 0)^(g+1) ∧
    b 3=M (q 3)*(b 2)^(g+1) at hmatch
  obtain ⟨hx1,hx2,hy1,hy2⟩ := hmatch
  have hcurve := twoRecipArcs_curve g (c:ℤ_[p]) u a u' a' h h'
  change (q 1)^2=q 0*(1+MvPowerSeries.C (c:ℤ_[p])*(q 0)^(2*g+1)) ∧
    (q 3)^2=q 2*(1+MvPowerSeries.C (c:ℤ_[p])*(q 2)^(2*g+1)) at hcurve
  have hci : (MvPowerSeries.C (c:ℤ_[p]) : MvPowerSeries (Fin 2) ℤ_[p]) =
      (c:MvPowerSeries (Fin 2) ℤ_[p]) := map_intCast _ _
  rw [hci] at hcurve
  have hL₀ : (M (q 1))^2=M (q 0)*(1+(c:MvPowerSeries (Fin 2) ℚ_[p])*(M (q 0))^(2*g+1)) := by
    simpa only [map_pow,map_mul,map_add,map_one,map_intCast] using congrArg M hcurve.1
  have hR₀ : (M (q 3))^2=M (q 2)*(1+(c:MvPowerSeries (Fin 2) ℚ_[p])*(M (q 2))^(2*g+1)) := by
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
    exact congrArg (fun s : MvPowerSeries (Fin 2) ℚ_[p] => U*s)
      (flatten_evalFour_eq g l r Z f)
  have hconst (i : Fin 4) : constantCoeff (q i) = (![u,a,u',a'] : Fin 4 → ℤ_[p]) i :=
    twoRecipArcs_const _ _ _ _ _ _ _
  have hbL : (u : ℚ_[p]) ≠ 0 := by intro hc; rw [hc,zero_mul] at hx; exact zero_ne_one hx
  have hbR : (u' : ℚ_[p]) ≠ 0 := by intro hc; rw [hc,zero_mul] at hz; exact zero_ne_one hz
  have han : (a:ℚ_[p])≠0 := by rw [ha]; exact mul_ne_zero hyn (pow_ne_zero _ hbL)
  have han' : (a':ℚ_[p])≠0 := by rw [ha']; exact mul_ne_zero htn (pow_ne_zero _ hbR)
  have hU : constantCoeff U=(a:ℚ_[p])^A*(a':ℚ_[p])^B := by
    change constantCoeff ((MvPowerSeries.map e (q 1))^A*(MvPowerSeries.map e (q 3))^B)=_
    rw [map_mul,map_pow,map_pow,constantCoeff_map,constantCoeff_map,hconst,hconst]
    rfl
  have hscale (I : Fin 2 →₀ ℕ) : coeff I S=l^(I 0)*r^(I 1)*coeff I P := by
    rw [hP]
    exact scaledNestedAffine_coeff _ _ _ _ _ _
  have hSk := normalized_rescaled_minimal_coeff e Subtype.coe_injective P S U N l r
    (pow_ne_zero _ han) (pow_ne_zero _ han')
    (by rw [hU]; exact mul_ne_zero (pow_ne_zero _ han) (pow_ne_zero _ han')) hscale hmap J hne hmin
  have hOrdL : (q 1)^2=q 0+(c:MvPowerSeries (Fin 2) ℤ_[p])*(q 0)^(2*g+2) := by
    rw [hcurve.1,pow_succ]
    ring
  have hOrdR : (q 3)^2=q 2+(c:MvPowerSeries (Fin 2) ℤ_[p])*(q 2)^(2*g+2) := by
    rw [hcurve.2,pow_succ]
    ring
  have hbd := padic_full_recip_norm c hc v m hN (q 0) (q 1) (q 2) (q 3) hOrdL hOrdR
    (by rw [hconst]; exact hu) (by rw [hconst]; exact hu')
    (by rw [map_add,hconst,hconst]; exact hδ) N rfl J hSk.1 hSk.2.1
  rw [map_add,hconst,hconst] at hbd
  have hn := congrArg (fun w : ℚ_[p] => ‖w‖) hSk.2.2
  rw [hU] at hn
  change ‖(((coeff J N):ℤ_[p]):ℚ_[p])‖ =
    ‖((a:ℚ_[p])^A*(a':ℚ_[p])^B)*((a:ℚ_[p])^(4*g))^(J 0)*
      ((a':ℚ_[p])^(4*g))^(J 1)*coeff J P‖ at hn
  simp only [PadicInt.norm_coe,norm_mul,norm_pow,←pow_mul] at hn
  rw [hn] at hbd
  change _ ≤ ‖a'+a‖^m at hbd
  simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using hbd
end DotFaltRothLeadingCoefficient
end

-- FaltReciprocalDistanceExact
section
open scoped Padic
namespace DotFaltGraphSaturation
open DotFaltRothLeadingCoefficient DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem reciprocal_distance_is_ordinate (g : ℕ) (c u a u' a' : ℤ_[p])
    (h : a^2=u*recipH g c u) (h' : a'^2=u'*recipH g c u')
    (hu : ‖u‖<1) (hu' : ‖u'‖<1) :
    max ‖u'-u‖ ‖a'+a‖ = ‖a'+a‖ := by
  have hL : a^2=u+c*u^(2*g+2) := by rw [h,recipH,pow_succ]; ring
  have hR : a'^2=u'+c*u'^(2*g+2) := by rw [h',recipH,pow_succ]; ring
  have hEq := reciprocal_secant_identity g c u a u' a' hL hR
  have hunit := reciprocal_complement_unit (2*g+2) (by omega) c u u' hu hu'
  obtain ⟨k,hk⟩ := hunit
  have hn := congrArg (fun x : ℤ_[p] => ‖x‖) hEq
  rw [←hk,norm_mul,norm_mul,PadicInt.norm_units,one_mul] at hn
  exact max_eq_right (hn.trans_le
    (mul_le_of_le_one_left (norm_nonneg (a'+a)) (PadicInt.norm_le_one (a'-a))))
end DotFaltGraphSaturation
end

-- FaltPadicFullAffineGraphBound
section
open scoped Padic
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries DotFaltIntegralJet DotFaltGraphSaturation
open DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_full_first_affine {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : (MvPowerSeries (Fin 2) ℤ_[p])) (hL : y^2 = x^(2*g+1)+(c:(MvPowerSeries (Fin 2) ℤ_[p])))
    (hR : t^2 = z^(2*g+1)+(c:(MvPowerSeries (Fin 2) ℤ_[p]))) (J : Fin 2 →₀ ℕ)
    (N : (MvPowerSeries (Fin 2) ℤ_[p])) (hDef : N = evalFour (![x,y,z,t] : Fin 4 → (MvPowerSeries (Fin 2) ℤ_[p])) (freeColumnNumerator v))
    (hU : constantCoeff (t-y) ≠ 0) (hτ : constantCoeff (z-x) ≠ 0)
    (hS : coeff J N ≠ 0) (hJ : ∀ I ≤ J, I ≠ J → coeff I N = 0) :
    ‖constantCoeff (t-y)‖^m * ‖coeff J N‖ ≤ ‖constantCoeff (z-x)‖^m := by
  apply padic_integral_full_graph_bound _ _ _ J m hU hτ hS hJ
  rw [hDef]
  exact auxiliary_first_pivot_dvd c v m hN x y z t hL hR
theorem padic_full_second_affine {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : (MvPowerSeries (Fin 2) ℤ_[p])) (hL : y^2 = x^(2*g+1)+(c:(MvPowerSeries (Fin 2) ℤ_[p])))
    (hR : t^2 = z^(2*g+1)+(c:(MvPowerSeries (Fin 2) ℤ_[p]))) (J : Fin 2 →₀ ℕ)
    (N : (MvPowerSeries (Fin 2) ℤ_[p])) (hDef : N = evalFour (![x,y,z,t] : Fin 4 → (MvPowerSeries (Fin 2) ℤ_[p])) (freeColumnNumerator v))
    (hU : constantCoeff (secantSum (2*g+1) x z) ≠ 0) (hτ : constantCoeff (t+y) ≠ 0)
    (hS : coeff J N ≠ 0) (hJ : ∀ I ≤ J, I ≠ J → coeff I N = 0) :
    ‖constantCoeff (secantSum (2*g+1) x z)‖^m * ‖coeff J N‖ ≤ ‖constantCoeff (t+y)‖^m := by
  apply padic_integral_full_graph_bound _ _ _ J m hU hτ hS hJ
  rw [hDef]
  exact auxiliary_second_pivot_dvd c v m hN x y z t hL hR
end DotFaltRothLeadingCoefficient
end

-- FaltActualRawFullAffine
section
open scoped Padic
namespace DotFaltRothLeadingCoefficient
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 1000000 in
private noncomputable def twoArcs (d : ℕ) (z : Fin 4 → R) :
    Fin 4 → MvPowerSeries (Fin 2) R :=
  fun i => flattenTwo (leftVariables d (rightVariables d z) i)
set_option maxHeartbeats 1000000 in
private theorem twoArcs_const (d : ℕ) (z : Fin 4 → R) (i : Fin 4) :
    MvPowerSeries.constantCoeff (twoArcs d z i) = z i := by
  fin_cases i <;> simp [twoArcs,flattenTwo_constant,leftVariables,rightVariables,
    jetX_constant,jetY_constant]
set_option maxHeartbeats 1000000 in
private theorem twoArcs_eval (d : ℕ) (z : Fin 4 → R) (P : FourPoly) :
    evalFour (twoArcs d z) P = rawMixedSeries d z P := by
  have h := DFunLike.congr_fun
    (evalFour_comp (flattenTwo (R:=R)) (leftVariables d (rightVariables d z))) P
  change flattenTwo (evalFour (leftVariables d (rightVariables d z)) P) =
    evalFour (twoArcs d z) P at h
  exact h.symm.trans (flatten_eval_nested d z P)
set_option maxHeartbeats 1000000 in
private theorem twoArcs_curve (d : ℕ) (c : ℤ) (z : Fin 4 → R)
    (hL : (z 1)^2 = (z 0)^d+(c:R)) (hR : (z 3)^2 = (z 2)^d+(c:R)) :
    (twoArcs d z 1)^2 = (twoArcs d z 0)^d+(c:MvPowerSeries (Fin 2) R) ∧
    (twoArcs d z 3)^2 = (twoArcs d z 2)^d+(c:MvPowerSeries (Fin 2) R) := by
  have h₁ : (PowerSeries.C (z 1))^2 = (PowerSeries.C (z 0))^d+(c:PowerSeries R) := by
    simpa only [map_pow,map_add,map_intCast] using congrArg (PowerSeries.C (R:=R)) hL
  have h₂ := jet_curve d (c:PowerSeries R) (PowerSeries.C (z 0)) (PowerSeries.C (z 1)) h₁
  have h₃ := jet_curve d (c:R) (z 2) (z 3) hR
  constructor
  · have hh := congrArg (flattenTwo (R:=R)) h₂
    simpa [twoArcs,leftVariables,rightVariables,map_pow,map_add,map_intCast] using hh
  · have h₄ := congrArg (PowerSeries.C (R:=PowerSeries R)) h₃
    have hh := congrArg (flattenTwo (R:=R)) h₄
    simpa [twoArcs,leftVariables,rightVariables,map_pow,map_add,map_intCast] using hh
set_option maxHeartbeats 1000000 in
theorem actual_raw_full_padic_affine {p : ℕ} [Fact (Nat.Prime p)] {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (z : Fin 4 → ℤ_[p]) (hL : (z 1)^2 = (z 0)^(2*g+1)+(c:ℤ_[p]))
    (hR : (z 3)^2 = (z 2)^(2*g+1)+(c:ℤ_[p]))
    (J : Fin 2 →₀ ℕ)
    (N : MvPowerSeries (Fin 2) ℤ_[p])
    (hDef : N = rawMixedSeries (2*g+1) z (freeColumnNumerator v))
    (hne : MvPowerSeries.coeff J N ≠ 0)
    (hmin : ∀ I ≤ J, I ≠ J → MvPowerSeries.coeff I N = 0) :
    (z 3-z 1 ≠ 0 → z 2-z 0 ≠ 0 →
      ‖z 3-z 1‖^m * ‖MvPowerSeries.coeff J N‖ ≤ ‖z 2-z 0‖^m) ∧
    (secantSum (2*g+1) (z 0) (z 2) ≠ 0 → z 3+z 1 ≠ 0 →
      ‖secantSum (2*g+1) (z 0) (z 2)‖^m * ‖MvPowerSeries.coeff J N‖ ≤ ‖z 3+z 1‖^m) := by
  let f := twoArcs (2*g+1) z
  have hc := twoArcs_curve (2*g+1) c z hL hR
  have hs (i : Fin 4) : MvPowerSeries.constantCoeff (f i) = z i := twoArcs_const _ _ _
  have hf : f = ![f 0,f 1,f 2,f 3] := by
    funext i
    fin_cases i <;> rfl
  have hval : N = evalFour (![f 0,f 1,f 2,f 3] : Fin 4 → _) (freeColumnNumerator v) := by
    rw [←hf]
    exact hDef.trans (twoArcs_eval _ _ _).symm
  have hdX : MvPowerSeries.constantCoeff (f 2-f 0) = z 2-z 0 := by simp only [map_sub,hs]
  have hdY : MvPowerSeries.constantCoeff (f 3-f 1) = z 3-z 1 := by simp only [map_sub,hs]
  have ha : MvPowerSeries.constantCoeff (f 3+f 1) = z 3+z 1 := by simp only [map_add,hs]
  have hsec : MvPowerSeries.constantCoeff (secantSum (2*g+1) (f 0) (f 2)) =
      secantSum (2*g+1) (z 0) (z 2) := by simp [secantSum,hs]
  refine ⟨?_,?_⟩
  · intro hy hx
    have h := padic_full_first_affine c v m hN (f 0) (f 1) (f 2) (f 3)
      hc.1 hc.2 J N hval (by rwa [hdY]) (by rwa [hdX]) hne hmin
    rwa [hdY,hdX] at h
  · intro hq hy
    have h := padic_full_second_affine c v m hN (f 0) (f 1) (f 2) (f 3)
      hc.1 hc.2 J N hval (by rwa [hsec]) (by rwa [ha]) hne hmin
    rwa [hsec,ha] at h
end DotFaltRothLeadingCoefficient
end

-- FaltPadicFullAffineNearFar
section
open scoped Padic BigOperators
namespace DotFaltRothLeadingCoefficient
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
open DotFaltBadPrimeScale
variable {p : ℕ} [Fact (Nat.Prime p)]
private theorem secant_self (d : ℕ) (x : ℤ_[p]) :
    secantSum (d+1) x x = ((d:ℤ_[p])+1)*x^d := by
  unfold secantSum
  calc
    _ = ∑ _i ∈ Finset.range (d+1), x^d := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Nat.add_sub_cancel, ← pow_add]
      rw [Nat.add_sub_of_le (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)]
    _ = _ := by simp [nsmul_eq_mul]
private theorem secant_lipschitz (d : ℕ) (x z : ℤ_[p]) :
    ‖secantSum d x z - secantSum d x x‖ ≤ ‖z-x‖ := by
  have hd : z-x ∣ secantSum d x z - secantSum d x x := by
    unfold secantSum
    rw [←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [←sub_mul]
    have h := Polynomial.sub_dvd_eval_sub z x ((Polynomial.X:Polynomial (ℤ_[p]))^i)
    have h' : z-x ∣ z^i-x^i := by simpa using h
    exact dvd_mul_of_dvd_left h' _
  obtain ⟨u,hu⟩ := hd
  rw [hu,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
private theorem near_nonzero {x y : ℤ_[p]} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h' : ‖-x+y‖ < ‖y‖ := by
    have hn : -x+y = -(x-y) := by abel
    rwa [hn,norm_neg]
  simpa only [norm_neg] using PadicInt.norm_eq_of_norm_add_lt_right h'
theorem raw_full_affine_near_far {g A B : ℕ}
    (c : ℤ) (v : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) v ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℤ_[p]) (hc : (c:ℤ_[p]) ≠ 0)
    (hL : y^2 = x^(2*g+1)+(c:ℤ_[p])) (hR : t^2 = z^(2*g+1)+(c:ℤ_[p]))
    (hδ : 0 < max ‖z-x‖ ‖t+y‖)
    (J : Fin 2 →₀ ℕ)
    (N : MvPowerSeries (Fin 2) ℤ_[p])
    (hDef : N = rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator v))
    (hne : MvPowerSeries.coeff J N ≠ 0)
    (hmin : ∀ I ≤ J, I ≠ J → MvPowerSeries.coeff I N = 0) :
    let C₀ := (2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation
    ‖MvPowerSeries.coeff J N‖ ≤ ((p:ℝ)^C₀ * max ‖z-x‖ ‖t+y‖)^m := by
  let C₀ := (2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation
  let δ := max ‖z-x‖ ‖t+y‖
  let H := ‖MvPowerSeries.coeff J N‖
  change H ≤ ((p:ℝ)^C₀ * δ)^m
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hpos : 0 < (p:ℝ)^C₀ := by positivity
  have hbd : H ≤ 1 := PadicInt.norm_le_one _
  by_cases hfar : (p:ℝ)^C₀ * δ ≥ 1
  · exact hbd.trans (one_le_pow₀ hfar)
  have hnear : δ < ((p:ℝ)^C₀)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hpos,mul_comm]
    exact lt_of_not_ge hfar
  have hunit (a : ℕ) (u : ℤ_[p]ˣ) (ha : a ≤ C₀) :
      ((p:ℝ)^C₀)⁻¹ ≤ ‖(p:ℤ_[p])^a*(u:ℤ_[p])‖ := by
    rw [norm_mul,norm_pow,PadicInt.norm_p,PadicInt.norm_units u,mul_one,inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hp ha)
  have hs := actual_raw_full_padic_affine c v m hN (![x,y,z,t] : Fin 4 → ℤ_[p])
    hL hR J N hDef hne hmin
  have hsec := secant_identity (2*g+1) (c:ℤ_[p]) x y z t hL hR
  have conclude (s w : ℤ_[p]) (hs : ((p:ℝ)^C₀)⁻¹ ≤ ‖s‖)
      (hw : ‖w‖ ≤ δ) (h : ‖s‖^m * H ≤ ‖w‖^m) :
      H ≤ ((p:ℝ)^C₀*δ)^m := by
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hs m)
      (norm_nonneg (MvPowerSeries.coeff J N))
    have hh := (hb.trans h).trans (pow_le_pow_left₀ (norm_nonneg _) hw m)
    have hh' := (mul_le_mul_of_nonneg_left hh (pow_nonneg hpos.le m))
    rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ hpos.ne',one_pow,one_mul,←mul_pow] at hh'
    exact hh'
  rcases affine_reflected_derivative_small (2*g) (c:ℤ_[p]) x y hL hc with
    ⟨a,u,ha,hu⟩ | ⟨a,u,ha,hu⟩
  · have hb : ((p:ℝ)^C₀)⁻¹ ≤ ‖2*(-y)‖ := by rw [hu]; exact hunit a u ha
    have he : t-y-2*(-y)=t+y := by ring
    have hh := near_nonzero (x:=t-y) (y:=2*(-y)) (by rw [he]; exact ((le_max_right _ _).trans_lt hnear).trans_le hb)
    have hs' : ((p:ℝ)^C₀)⁻¹ ≤ ‖t-y‖ := by rwa [hh]
    have hsn : t-y ≠ 0 := by intro h; rw [h,norm_zero] at hs'; exact (not_le_of_gt (inv_pos.mpr hpos)) hs'
    have hx : z-x ≠ 0 := by
      intro hz'
      have hzy : t+y = 0 := by
        rw [hz',mul_zero] at hsec
        exact (mul_eq_zero.mp hsec).resolve_left hsn
      have : δ = 0 := by simp [δ,hz',hzy]
      exact (ne_of_gt hδ) this
    exact conclude (t-y) (z-x) hs' (le_max_left _ _) (hs.1 hsn hx)
  · let s := secantSum (2*g+1) x z
    have hb : ((p:ℝ)^C₀)⁻¹ ≤ ‖secantSum (2*g+1) x x‖ := by
      rw [secant_self]
      have := hunit a u ha
      rw [←hu,norm_neg] at this
      exact this
    have hh := near_nonzero (x:=s) (y:=secantSum (2*g+1) x x)
      ((secant_lipschitz _ _ _).trans_lt (((le_max_left _ _).trans_lt hnear).trans_le hb))
    have hs' : ((p:ℝ)^C₀)⁻¹ ≤ ‖s‖ := by rwa [hh]
    have hsn : s ≠ 0 := by intro h; rw [h,norm_zero] at hs'; exact (not_le_of_gt (inv_pos.mpr hpos)) hs'
    have hy : t+y ≠ 0 := by
      intro hy'
      rw [hy',mul_zero] at hsec
      have hz' := (mul_eq_zero.mp hsec.symm).resolve_left hsn
      have : δ = 0 := by simp [δ,hz',hy']
      exact (ne_of_gt hδ) this
    exact conclude s (t+y) hs' (le_max_right _ _) (hs.2 hsn hy)
end DotFaltRothLeadingCoefficient
end

-- FaltActualPadicFullAllCharts
section
open scoped Padic
namespace DotFaltRothLeadingCoefficient
open MvPowerSeries DotFaltIntegralJet DotFaltGraphSaturation
open DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
variable {p : ℕ} [Fact (Nat.Prime p)]
set_option maxHeartbeats 1800000 in
noncomputable def padicFullLoss (g : ℕ) (c : ℤ) : ℝ :=
  (p:ℝ)^((2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation)
set_option maxHeartbeats 1800000 in
theorem one_le_padicFullLoss (g : ℕ) (c : ℤ) : 1 ≤ padicFullLoss (p:=p) g c :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_le)
set_option maxHeartbeats 1800000 in
private theorem full_affine_from_field {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℚ_[p]) (hx : ‖x‖≤1) (hz : ‖z‖≤1)
    (hy : y^2=x^(2*g+1)+(c:ℚ_[p])) (ht : t^2=z^(2*g+1)+(c:ℚ_[p]))
    (hδ : 0 < max ‖z-x‖ ‖t+y‖) (J : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℚ_[p])
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    ‖coeff J P‖ ≤ (padicFullLoss (p:=p) g c*max ‖z-x‖ ‖t+y‖)^m := by
  let X : ℤ_[p] := ⟨x,hx⟩
  let Y : ℤ_[p] := ⟨y,padic_affine_ordinate_integral g c x y hy hx⟩
  let Z : ℤ_[p] := ⟨z,hz⟩
  let T : ℤ_[p] := ⟨t,padic_affine_ordinate_integral g c z t ht hz⟩
  let Q := rawMixedSeries (2*g+1) (![X,Y,Z,T] : Fin 4 → ℤ_[p]) (freeColumnNumerator w)
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hv : e ∘ (![X,Y,Z,T] : Fin 4 → ℤ_[p]) = ![x,y,z,t] := by
    funext i
    fin_cases i <;> rfl
  have hMap : MvPowerSeries.map e Q = P := by
    change MvPowerSeries.map e (rawMixedSeries (2*g+1) _ _) = P
    rw [rawMixedSeries_map,hv,←hP]
  have hI (I : Fin 2 →₀ ℕ) : e (coeff I Q)=coeff I P := by rw [←coeff_map,hMap]
  have hneQ : coeff J Q≠0 := by
    intro h₀
    have hh := hI J
    rw [h₀,map_zero] at hh
    exact hne hh.symm
  have hminQ (I : Fin 2 →₀ ℕ) (hIJ : I ≤ J) (hi : I≠J) : coeff I Q=0 := by
    apply (Subtype.coe_injective : Function.Injective e)
    change e (coeff I Q) = e 0
    rw [hI,map_zero,hmin I hIJ hi]
  have hδ' : 0 < max ‖Z-X‖ ‖T+Y‖ := by
    rw [←PadicInt.norm_coe (Z-X),←PadicInt.norm_coe (T+Y)]
    exact hδ
  have hb := raw_full_affine_near_far c w m hN X Y Z T (by exact_mod_cast hc)
    (Subtype.ext hy) (Subtype.ext ht) hδ' J Q rfl hneQ hminQ
  change ‖coeff J Q‖ ≤ (padicFullLoss (p:=p) g c*max ‖Z-X‖ ‖T+Y‖)^m at hb
  rw [←PadicInt.norm_coe (coeff J Q),←PadicInt.norm_coe (Z-X),←PadicInt.norm_coe (T+Y)] at hb
  exact (congrArg (fun w : ℚ_[p] => ‖w‖) (hI J)).symm.le.trans hb
set_option maxHeartbeats 1800000 in
theorem actual_padic_full_all_charts {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℚ_[p])
    (hy : y^2=x^(2*g+1)+(c:ℚ_[p])) (ht : t^2=z^(2*g+1)+(c:ℚ_[p]))
    (hδ : 0 < padicRothDistance g x y z t) (J : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℚ_[p])
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0) :
    ‖padicRothScaleAt g x y‖^(A+4*g*(J 0))*‖padicRothScaleAt g z t‖^(B+4*g*(J 1))*‖coeff J P‖ ≤
      (padicFullLoss (p:=p) g c*padicRothDistance g x y z t)^m := by
  let L := padicFullLoss (p:=p) g c
  have hL : 1≤L := one_le_padicFullLoss _ _
  let Q := freeMixed (2*g+1) (J 0) (J 1) (freeColumnNumerator w)
  have hQ : coeff J P=evalFour (![x,y,z,t] : Fin 4 → ℚ_[p]) Q := by rw [hP,coeff_rawMixedSeries_index]
  obtain ⟨hA,hB⟩ := freeColumnNumerator_support w
  obtain ⟨ha,hb⟩ := freeMixed_support (d:=2*g+1) (by omega) (J 0) (J 1) _ hA hB
  by_cases hx : ‖x‖≤1 <;> by_cases hz : ‖z‖≤1
  · have hδ₀ : 0<max ‖z-x‖ ‖t+y‖ := by simpa [padicRothDistance,hx,hz] using hδ
    simpa [padicRothScaleAt,padicRothDistance,hx,hz] using
      full_affine_from_field c hc w m hN x y z t hx hz hy ht hδ₀ J P hP hne hmin
  · let X : ℤ_[p] := ⟨x,hx⟩
    let Y : ℤ_[p] := ⟨y,padic_affine_ordinate_integral g c x y hy hx⟩
    have H : ‖(t*(z⁻¹)^(g+1))^(B+4*g*(J 1))*evalFour (![x,y,z,t] : Fin 4 → ℚ_[p]) Q‖ ≤ 1 :=
      padic_mixed_field_bound (g:=g) m c Q (by rw [show 4*g=2*(2*g) by omega]; exact hb) X Y z t (lt_of_not_ge hz) ht
    simp only [norm_mul,norm_pow,←hQ] at H
    simpa only [padicRothScaleAt,padicRothDistance,ite_eq_left hx,ite_eq_right hz,norm_one,one_pow,one_mul,mul_one,norm_mul,norm_pow,L]
      using H.trans (show 1 ≤ L^m from one_le_pow₀ hL)
  · let Z' : ℤ_[p] := ⟨z,hz⟩
    let T' : ℤ_[p] := ⟨t,padic_affine_ordinate_integral g c z t ht hz⟩
    have H : ‖(y*(x⁻¹)^(g+1))^(A+4*g*(J 0))*evalFour (![x,y,z,t] : Fin 4 → ℚ_[p]) Q‖ ≤ 1 :=
      padic_mixed_field_bound_left (g:=g) c Q (by rw [show 4*g=2*(2*g) by omega]; exact ha) Z' T' x y (lt_of_not_ge hx) hy
    simp only [norm_mul,norm_pow,←hQ] at H
    simpa only [padicRothScaleAt,padicRothDistance,ite_eq_right hx,ite_eq_left hz,norm_one,one_pow,one_mul,mul_one,norm_mul,norm_pow,L]
      using H.trans (show 1 ≤ L^m from one_le_pow₀ hL)
  · obtain ⟨hu,hv,hu0,hy0,heq,_,_⟩ := padic_reciprocal_density g c x y hy (lt_of_not_ge hx)
    obtain ⟨hu',hv',hu0',ht0,heq',_,_⟩ := padic_reciprocal_density g c z t ht (lt_of_not_ge hz)
    let U : ℤ_[p] := ⟨x⁻¹,hu.le⟩
    let V : ℤ_[p] := ⟨y*(x⁻¹)^(g+1),hv.le⟩
    let U' : ℤ_[p] := ⟨z⁻¹,hu'.le⟩
    let V' : ℤ_[p] := ⟨t*(z⁻¹)^(g+1),hv'.le⟩
    have h₁ : V^2=U*recipH g (c:ℤ_[p]) U := Subtype.ext heq
    have h₂ : V'^2=U'*recipH g (c:ℤ_[p]) U' := Subtype.ext heq'
    have huI : ‖U‖<1 := by rw [←PadicInt.norm_coe U]; exact hu
    have huI' : ‖U'‖<1 := by rw [←PadicInt.norm_coe U']; exact hu'
    have hdist : padicRothDistance g x y z t = ‖V'+V‖ := by
      simp only [padicRothDistance,ite_eq_right hx,ite_eq_right hz]
      change max ‖((U'-U : ℤ_[p]):ℚ_[p])‖ ‖((V'+V : ℤ_[p]):ℚ_[p])‖ = _
      rw [PadicInt.norm_coe,PadicInt.norm_coe,reciprocal_distance_is_ordinate g _ _ _ _ _ h₁ h₂ huI huI']
    have hV : V'+V≠0 := by
      have hp : 0<‖V'+V‖ := hdist ▸ hδ
      exact norm_pos_iff.mp hp
    have hB := actual_raw_full_padic_reciprocal c (by exact_mod_cast hc) w m hN U V U' V' x y z t
      (inv_mul_cancel₀ (fun h => hu0 (by simp [h]))) (inv_mul_cancel₀ (fun h => hu0' (by simp [h])))
      hy ht hy0 ht0 h₁ h₂ rfl rfl huI huI' hV J P hP hne hmin
    have hbd := hB.trans (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hL) m)
    rw [hdist,padicRothScaleAt,padicRothScaleAt,ite_eq_right hx,ite_eq_right hz]
    simpa only [←PadicInt.norm_coe V,←PadicInt.norm_coe V'] using hbd
end DotFaltRothLeadingCoefficient
end

-- FaltFullPadicLog
section
namespace DotFaltChordal
open DotFaltRothLeadingCoefficient DotFaltActualTensorJet
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padicFullLoss_log (g : ℕ) (c : ℤ) :
    Real.log (padicFullLoss (p:=p) g c) = facLog (2*(2*(g:ℤ)+1)*c).natAbs p := by
  let D : ℤ := 2*(2*(g:ℤ)+1)*c
  have hD : (D:ℤ_[p]) = 2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p]) := by
    dsimp [D]
    push_cast
    norm_num
  have hval : (D:ℤ_[p]).valuation = D.natAbs.factorization p := by
    have hh : (((D:ℤ_[p]):ℚ_[p])).valuation = (D.natAbs.factorization p:ℤ) := by
      rw [PadicInt.coe_intCast,Padic.valuation_intCast,padicValInt,
        Nat.multiplicity_eq_factorization (Fact.out : Nat.Prime p)]
    rw [PadicInt.valuation_coe] at hh
    exact_mod_cast hh
  rw [padicFullLoss,←hD,hval,Real.log_pow]
  rfl
theorem full_padic_log_of_weighted (g : ℕ) (c : ℤ) (a b m : ℕ)
    (x y z t E : ℚ_[p])
    (hy : y^2=x^(2*g+1)+(c:ℚ_[p])) (ht : t^2=z^(2*g+1)+(c:ℚ_[p]))
    (hE : E≠0) (hδ : 0<padicRothDistance g x y z t)
    (h : ‖padicRothScaleAt g x y‖^a * ‖padicRothScaleAt g z t‖^b * ‖E‖ ≤
      (padicFullLoss (p:=p) g c*padicRothDistance g x y z t)^m) :
    Real.log ‖E‖ ≤ (a:ℝ)/2*Real.log (max 1 ‖x‖) +
      (b:ℝ)/2*Real.log (max 1 ‖z‖) +
      (m:ℝ)*(facLog (2*(2*(g:ℤ)+1)*c).natAbs p+Real.log (padicRothDistance g x y z t)) := by
  let u := ‖padicRothScaleAt g x y‖
  let v := ‖padicRothScaleAt g z t‖
  have hU : u^2 = (max 1 ‖x‖)⁻¹ := padicRothScaleAt_norm_sq g c x y hy
  have hV : v^2 = (max 1 ‖z‖)⁻¹ := padicRothScaleAt_norm_sq g c z t ht
  have hu : 0<u := by
    have hp : 0 < u^2 := by rw [hU]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (by intro hh; simp [←hh] at hp)
  have hv : 0<v := by
    have hp : 0 < v^2 := by rw [hV]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (by intro hh; simp [←hh] at hp)
  have hL : 0<padicFullLoss (p:=p) g c := zero_lt_one.trans_le (one_le_padicFullLoss _ _)
  have hh := Real.log_le_log (mul_pos (mul_pos (pow_pos hu _) (pow_pos hv _)) (norm_pos_iff.mpr hE)) h
  change Real.log (u^a*v^b*‖E‖) ≤ Real.log (_^m) at hh
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hu.ne') (pow_ne_zero _ hv.ne'))
    (norm_ne_zero_iff.mpr hE),
    Real.log_mul (pow_ne_zero _ hu.ne') (pow_ne_zero _ hv.ne'),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_mul hL.ne' hδ.ne',padicFullLoss_log] at hh
  have hlogU := congrArg Real.log hU
  have hlogV := congrArg Real.log hV
  rw [Real.log_pow,Real.log_inv] at hlogU hlogV
  norm_num at hlogU hlogV
  have hu' : Real.log u = -Real.log (max 1 ‖x‖)/2 := by linarith only [hlogU]
  have hv' : Real.log v = -Real.log (max 1 ‖z‖)/2 := by linarith only [hlogV]
  calc
    _ ≤ (m:ℝ)*(facLog (2*(2*(g:ℤ)+1)*c).natAbs p+
        Real.log (padicRothDistance g x y z t)) - (a:ℝ)*Real.log u - (b:ℝ)*Real.log v :=
      by linarith only [hh]
    _ = _ := by rw [hu',hv']; ring
end DotFaltChordal
end

-- FaltRationalFullFinitePlace
section
namespace DotFaltChordal
open scoped Padic BigOperators
open MvPowerSeries DotFaltRothLeadingCoefficient DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
noncomputable def finitePadicDistanceLog (g : ℕ) (x y z t : ℚ) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact (p.Prime) := ⟨hp⟩
    Real.log (padicRothDistance g (x:ℚ_[p]) (y:ℚ_[p]) (z:ℚ_[p]) (t:ℚ_[p]))
  else 0
theorem finite_graph_log_sum_exact (e x z : ℚ) (D : ℕ) (hD : D ≠ 0)
    (a b k : ℝ) (S : Finset ℕ)
    (heN : e.num.natAbs.factorization.support ⊆ S) (heD : e.den.factorization.support ⊆ S)
    (hx : x.den.factorization.support ⊆ S) (hz : z.den.factorization.support ⊆ S)
    (hS : D.factorization.support ⊆ S) (δ : ℕ → ℝ)
    (hlocal : ∀ p ∈ S, facLog e.den p - facLog e.num.natAbs p ≤
      a*facLog x.den p + b*facLog z.den p + k*(facLog D p+δ p)) :
    -signedFiniteOrder e ≤ a*finitePart x+b*finitePart z+k*(Real.log D+∑ p ∈ S,δ p) := by
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [sum_facLog_extend _ _ heN,sum_facLog_extend _ _ heD,
    sum_facLog_extend _ _ hx,sum_facLog_extend _ _ hz,sum_facLog_extend _ _ hS] at h
  have hD' : (∑ p ∈ D.factorization.support, facLog D p) = Real.log D := by
    simpa [facLog] using (log_factorization D hD).symm
  rw [hD'] at h
  unfold signedFiniteOrder finitePart
  simp only [facLog] at h
  linarith only [h]
theorem rational_full_finite_place_bound {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℚ)
    (hy : y^2=x^(2*g+1)+(c:ℚ)) (ht : t^2=z^(2*g+1)+(c:ℚ))
    (J : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℚ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I ≤ J, I≠J → coeff I P=0)
    (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (heN : (coeff J P).num.natAbs.factorization.support ⊆ S)
    (heD : (coeff J P).den.factorization.support ⊆ S)
    (hx : x.den.factorization.support ⊆ S) (hz : z.den.factorization.support ⊆ S)
    (hD : (2*(2*(g:ℤ)+1)*c).natAbs.factorization.support ⊆ S)
    (hδ : ∀ p ∈ S, ∀ [Fact (Nat.Prime p)],
      0<padicRothDistance g (x:ℚ_[p]) (y:ℚ_[p]) (z:ℚ_[p]) (t:ℚ_[p])) :
    -signedFiniteOrder (coeff J P) ≤
      ((A+4*g*(J 0):ℕ):ℝ)/2*finitePart x +
      ((B+4*g*(J 1):ℕ):ℝ)/2*finitePart z +
      (m:ℝ)*(Real.log ((2*(2*(g:ℤ)+1)*c).natAbs:ℕ)+∑ p ∈ S,finitePadicDistanceLog g x y z t p) := by
  let D := 2*(2*(g:ℤ)+1)*c
  have hDn : D.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hc)
  apply finite_graph_log_sum_exact _ _ _ _ hDn _ _ _ S heN heD hx hz hD
  intro p hp
  letI : Fact (Nat.Prime p) := ⟨hprime p hp⟩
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
  have hf : ((coeff J P : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hne
  have hQne : coeff J Q ≠ 0 := by rwa [hcoef]
  have hQmin (I : Fin 2 →₀ ℕ) (hi : I ≤ J) (hij : I≠J) : coeff I Q=0 := by
    rw [hcoef,hmin I hi hij,Rat.cast_zero]
  have hcurve : (y:ℚ_[p])^2=(x:ℚ_[p])^(2*g+1)+(c:ℚ_[p]) := by exact_mod_cast hy
  have hcurve' : (t:ℚ_[p])^2=(z:ℚ_[p])^(2*g+1)+(c:ℚ_[p]) := by exact_mod_cast ht
  have hw := actual_padic_full_all_charts c hc w m hN _ _ _ _ hcurve hcurve' (hδ p hp)
    J Q hMap hQne hQmin
  rw [hcoef] at hw
  have hb := full_padic_log_of_weighted g c (A+4*g*(J 0)) (B+4*g*(J 1)) m _ _ _ _
    ((coeff J P : ℚ):ℚ_[p]) hcurve hcurve' hf (hδ p hp) hw
  rw [padic_rat_log_norm hne,padic_rat_log_max_one,padic_rat_log_max_one,sub_mul] at hb
  simpa only [facLog,finitePadicDistanceLog,dif_pos (hprime p hp)] using hb
end DotFaltChordal
end

-- FaltRationalSelfReflectionHeight
section
namespace DotFaltChordal
open DotFaltActualTensorJet DotFaltReciprocity
open scoped Padic BigOperators
theorem finite_self_reflected_log (g : ℕ) (c : ℤ) (x y : ℚ) (hy0 : y≠0)
    (hxy : y^2=x^(2*g+1)+(c:ℚ)) (p : ℕ) :
    finitePadicDistanceLog g x y x y p=
      ratFiniteLog (2*y) p-(g+1:ℕ)*facLog x.den p := by
  by_cases hp : p.Prime
  · letI : Fact (p.Prime) := ⟨hp⟩
    unfold finitePadicDistanceLog
    rw [dif_pos hp,padic_self_reflected_distance_exact p g c _ _ (by exact_mod_cast hxy)]
    have hne : 2*y≠0 := mul_ne_zero (by norm_num) hy0
    have hpne : ((2*y:ℚ):ℚ_[p])≠0 := by exact_mod_cast hne
    rw [show (2:ℚ_[p])*(y:ℚ_[p])=((2*y:ℚ):ℚ_[p]) by push_cast; ring]
    rw [Real.log_div (norm_ne_zero_iff.mpr hpne)
      (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne'),
      Real.log_pow,←ratFiniteLog_eq_padic _ hne, padic_rat_log_max_one]
    rfl
  · unfold finitePadicDistanceLog
    rw [dif_neg hp]
    have hn (n : ℕ) : n.factorization p=0 :=
      Finsupp.notMem_support_iff.mp (fun hz => hp (Nat.prime_of_mem_primeFactors hz))
    simp only [ratFiniteLog,facLog,hn,Nat.cast_zero,zero_mul,sub_zero,mul_zero]
theorem rational_centered_self_reflection_height
    (g : ℕ) (c : ℤ) (x y : ℚ) (hy0 : y≠0)
    (hxy : y^2=x^(2*g+1)+(c:ℚ)) (S : Finset ℕ)
    (hS₁ : (2*y:ℚ).num.natAbs.factorization.support ⊆ S)
    (hS₂ : (2*y:ℚ).den.factorization.support ⊆ S)
    (hS₃ : x.den.factorization.support ⊆ S) :
    -(Real.log (realRothProjectiveDistance g (x:ℝ) (y:ℝ) (x:ℝ) (y:ℝ))+
       ∑ p ∈ S,finitePadicDistanceLog g x y x y p)-Height.logHeight₁ x =
      (g:ℝ)*Height.logHeight₁ x := by
  have hyR : (y:ℝ)≠0 := by exact_mod_cast hy0
  have hreal : |(2:ℝ)*(y:ℝ)|≠0 := abs_ne_zero.mpr (mul_ne_zero (by norm_num) hyR)
  have hsum := rational_orbit_norm_log_cancellation (2*y) (mul_ne_zero (by norm_num) hy0) S hS₁ hS₂
  push_cast at hsum
  simp only [finite_self_reflected_log g c x y hy0 hxy,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [real_self_reflected_distance_exact,Real.log_div hreal (realProjectiveScale_pos _ _).ne',
    realProjectiveScale,Real.log_pow,sum_facLog_extend _ _ hS₃,weighted_point_x_height g hxy]
  unfold finitePart facLog
  push_cast
  nlinarith only [hsum]
end DotFaltChordal
end

-- FaltFiniteSupportProjectiveSeparation
section
open Polynomial Set
open scoped BigOperators
namespace DotFaltReciprocity
theorem exists_ground_linear_form_nonzero_on_finite_family
    {K L I : Type*} [Field K] [Infinite K] [Field L]
    (e : K →+* L) (s : Finset I) (n : ℕ) (m : I → Fin n → L)
    (h : ∀ i∈s,∃ j,m i j≠0) :
    ∃ t : K, ∀ i∈s, (∑ j:Fin n,m i j*(e t)^j.val)≠0 := by
  classical
  let P : I → L[X] := fun i => ∑ j:Fin n,monomial j.val (m i j)
  have hCoeff (i : I) (j : Fin n) : (P i).coeff j.val=m i j := by
    dsimp [P]
    rw [finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have kk : k.val≠j.val := fun hv => hk (Fin.ext hv)
      simp [coeff_monomial,kk]
    · simp
  have hP (i : I) (hi : i∈s) : P i≠0 := by
    obtain ⟨j,hj⟩ := h i hi
    intro hz
    exact hj (by rw [←hCoeff,hz,coeff_zero])
  let bad (i : I) : Set K := e ⁻¹' {t : L | (P i).IsRoot t}
  have hbad : (⋃ i ∈ (↑s:Set I),bad i).Finite :=
    s.finite_toSet.biUnion fun i hi => (finite_setOfPred_isRoot (hP i hi)).preimage e.injective.injOn
  obtain ⟨t,ht⟩ := Finset.exists_notMem hbad.toFinset
  refine ⟨t,fun i hi hzero => ?_⟩
  apply ht
  apply hbad.mem_toFinset.mpr
  apply Set.mem_iUnion.mpr
  refine ⟨i,Set.mem_iUnion.mpr ⟨hi,?_⟩⟩
  change (P i).eval (e t)=0
  rw [show (P i).eval (e t)=(∑ j:Fin n,m i j*(e t)^j.val) by
    simp only [P,eval_finsetSum,eval_monomial]]
  exact hzero
theorem each_factor_one_of_unit_product {I : Type*} (s : Multiset I) (f : I → ℝ)
    (h₀ : ∀ x∈s,0≤f x) (h₁ : ∀ x∈s,f x≤1) (hP : (s.map f).prod=1) :
    ∀ x ∈ s,f x=1 := by
  have prodBound (t : Multiset I) (ht₀ : ∀ z∈t,0≤f z) (ht₁ : ∀ z∈t,f z≤1) :
      (t.map f).prod≤1 := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.map_cons,Multiset.prod_cons]
      exact (mul_le_of_le_one_right (ht₀ z (by simp))
        (ih (fun w hw => ht₀ w (Multiset.mem_cons_of_mem hw))
          (fun w hw => ht₁ w (Multiset.mem_cons_of_mem hw)))).trans (ht₁ z (by simp))
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have htail (x : I) (hx : x∈s) : x∈a::ₘ s := Multiset.mem_cons_of_mem hx
    have hd := prodBound s (fun x hx => h₀ x (htail x hx)) (fun x hx => h₁ x (htail x hx))
    rw [Multiset.map_cons,Multiset.prod_cons] at hP
    have ha₀ := h₀ a (by simp)
    have ha₁ := h₁ a (by simp)
    have ha : f a=1 := by
      have hb : f a*(s.map f).prod≤f a := mul_le_of_le_one_right ha₀ hd
      exact le_antisymm ha₁ (by rwa [hP] at hb)
    rw [ha,one_mul] at hP
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl|hx
    · exact ha
    · exact ih (fun z hz => h₀ z (htail z hz)) (fun z hz => h₁ z (htail z hz)) hP x hx
end DotFaltReciprocity
end

-- FaltIteratedGroundNormForClosedPairs
section
open Polynomial
namespace DotFaltReciprocity
variable {K L : Type*} [Field K] [Field L]
theorem iterated_rational_norm_eq_root_pairs (e : K →+* L)
    (p q : K[X]) (hp : p.Monic) (hq : q.Monic)
    [Nontrivial (AdjoinRoot p)]
    (hps : (p.map e).Splits) (hqs : (q.map e).Splits)
    (S : (K[X])[X]) :
    let q' := q.map (AdjoinRoot.of p)
    let S' := S.map (AdjoinRoot.mk p)
    let N := Algebra.norm (AdjoinRoot p) (AdjoinRoot.mk q' S')
    e (Algebra.norm K N) =
      ((p.map e).roots.map fun a => rootEval (q.map e) (S.map (eval₂RingHom e a))).prod := by
  intro q' S' N
  obtain ⟨w,hw⟩ := AdjoinRoot.mk_surjective N
  rw [←hw,map_norm_mk e p w hp,norm_mk_eq_rootEval_of_split _ _ (hp.map e) hps]
  unfold rootEval
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have hpm : p.map e≠0 := (hp.map e).ne_zero
  have ha0 : p.eval₂ e a=0 := by
    rw [←eval_map]
    exact (mem_roots hpm).mp ha
  let f : AdjoinRoot p →+* L := AdjoinRoot.lift e a ha0
  have hf : f.comp (AdjoinRoot.of p)=e := AdjoinRoot.lift_comp_of ha0
  have hf' : f.comp (AdjoinRoot.mk p)=eval₂RingHom e a := by
    apply RingHom.ext
    intro z
    exact AdjoinRoot.lift_mk ha0 z
  have hfw : (w.map e).eval a=f N := by
    rw [eval_map,←hw]
    exact (AdjoinRoot.lift_mk ha0 w).symm
  rw [hfw]
  have hn := map_norm_mk_ring f q' S' (hq.map (AdjoinRoot.of p))
  rw [show f N=f (Algebra.norm (AdjoinRoot p) (AdjoinRoot.mk q' S')) from rfl,hn]
  have hqmap : q'.map f=q.map e := by simp only [q',Polynomial.map_map,hf]
  have hSmap : S'.map f=S.map (eval₂RingHom e a) := by simp only [S',Polynomial.map_map,hf']
  rw [hqmap,hSmap]
  exact norm_mk_eq_rootEval_of_split _ _ (hq.map e) hqs
end DotFaltReciprocity
end

-- FaltClosedPointGeometricDefectAverage
section
open Polynomial
namespace DotFaltGraphHomogenize
open DotFaltReciprocity
theorem closed_point_log_defect_of_geometric_root_bound
    {L : Type*} [NormedField L] (e : ℚ →+* L) (r a b : ℚ[X])
    (hr : r.Monic) (hs : (r.map e).Splits)
    (F : L → ℝ) (Ω E : ℝ)
    (hp : ∀ z∈(r.map e).roots,(a.map e).eval z≠0)
    (hq : ∀ z∈(r.map e).roots,(b.map e).eval z≠0)
    (hlocal : ∀ z∈(r.map e).roots,
      |F z-Real.log ‖(a.map e).eval z/(b.map e).eval z‖-Ω|≤E) :
    |((r.map e).roots.map F).sum -
      Real.log ‖e ((Algebra.norm ℚ (AdjoinRoot.mk r a))/(Algebra.norm ℚ (AdjoinRoot.mk r b)))‖ -
      (((r.map e).roots.card:ℕ):ℝ)*Ω|≤((r.map e).roots.card:ℕ)*E := by
  let p := fun z : L => (a.map e).eval z
  let q := fun z : L => (b.map e).eval z
  let S := (r.map e).roots
  rw [←local_orbit_ratio_of_rational_norm e r a b hr hs]
  unfold rootEval
  change |(S.map F).sum-Real.log ‖(S.map p).prod/(S.map q).prod‖-(S.card:ℝ)*Ω|≤(S.card:ℝ)*E
  have hsumbound (T : Multiset L) (h₁ : ∀ z∈T,p z≠0) (h₂ : ∀ z∈T,q z≠0)
      (he : ∀ z∈T, |F z-Real.log ‖p z/q z‖-Ω|≤E) :
      |(T.map F).sum-Real.log ‖(T.map p).prod/(T.map q).prod‖-(T.card:ℝ)*Ω|≤(T.card:ℝ)*E := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons z T ih =>
      have hm (f : L → L) (hf : ∀ z∈T,f z≠0) : (T.map f).prod≠0 := by
        apply Multiset.prod_ne_zero
        intro hw
        obtain ⟨z,hz,hzz⟩ := Multiset.mem_map.mp hw
        exact hf z hz hzz
      have hpn := hm p (fun z hz => h₁ z (Multiset.mem_cons_of_mem hz))
      have hqn := hm q (fun z hz => h₂ z (Multiset.mem_cons_of_mem hz))
      have ih' := ih (fun z hz => h₁ z (Multiset.mem_cons_of_mem hz))
        (fun z hz => h₂ z (Multiset.mem_cons_of_mem hz)) (fun z hz => he z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,Multiset.card_cons,Nat.cast_succ]
      rw [mul_div_mul_comm,norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero (h₁ z (by simp)) (h₂ z (by simp))))
        (norm_ne_zero_iff.mpr (div_ne_zero hpn hqn))]
      have ht := (abs_add_le (F z-Real.log ‖p z/q z‖-Ω)
        ((T.map F).sum-Real.log ‖(T.map p).prod/(T.map q).prod‖-(T.card:ℝ)*Ω)).trans
        (add_le_add (he z (by simp)) ih')
      convert ht using 1 <;> ring
  exact hsumbound S hp hq hlocal
end DotFaltGraphHomogenize
end

-- FaltSignedGraphDefectNormalizedScales
section
namespace DotFaltGraphHomogenize
theorem signed_graph_log_defect_of_two_sections_with_scalars
    (P₁ P₀ h₁ h₀ A a₁ a₀ f E₁ E₀ : ℝ)
    (hh₁ : 0<h₁) (hh₀ : 0<h₀) (ha₁ : 0<a₁) (ha₀ : 0<a₀) (hf : 0<f)
    (heval : h₁*a₁=f*h₀*a₀)
    (hP₁ : |Real.log P₁-Real.log h₁-Real.log A|≤E₁)
    (hP₀ : |Real.log P₀-Real.log h₀-Real.log A|≤E₀) :
    |(-Real.log P₁+Real.log P₀)-(-Real.log f+Real.log a₁-Real.log a₀)|≤E₁+E₀ := by
  have h := congrArg Real.log heval
  rw [Real.log_mul hh₁.ne' ha₁.ne',
    Real.log_mul (mul_pos hf hh₀).ne' ha₀.ne',Real.log_mul hf.ne' hh₀.ne'] at h
  rw [show (-Real.log P₁+Real.log P₀)-(-Real.log f+Real.log a₁-Real.log a₀) =
      (Real.log P₀-Real.log h₀-Real.log A)-(Real.log P₁-Real.log h₁-Real.log A) by
        linarith only [h]]
  exact (abs_sub _ _).trans (by simpa only [add_comm E₀ E₁] using add_le_add hP₀ hP₁)
end DotFaltGraphHomogenize
end

-- FaltSignedLocalFieldRatio
section
open Polynomial
namespace DotFaltIncidence
open DotFaltGraphHomogenize
variable {K : Type*} [NormedField K]
theorem reflected_section_value_ratio
    (g k : ℕ) (hk : g+1≤k) (A₁ B₁ A₀ B₀ : K[X])
    (hA₁ : A₁.natDegree≤k) (hB₁ : B₁.natDegree≤k-(g+1))
    (hA₀ : A₀.natDegree≤k) (hB₀ : B₀.natDegree≤k-(g+1))
    (a b u₁ u₀ h : K) (ha : a≠0)
    (he : (A₁.eval a+B₁.eval a*b)*u₁=h*(A₀.eval a+B₀.eval a*b)*u₀) :
    let v := (a⁻¹)^(g+1)*b
    let t₁ := (A₁.reflect k).eval a⁻¹+(B₁.reflect (k-(g+1))).eval a⁻¹*v
    let t₀ := (A₀.reflect k).eval a⁻¹+(B₀.reflect (k-(g+1))).eval a⁻¹*v
    t₁*u₁=h*t₀*u₀ := by
  intro v t₁ t₀
  have h₁ : t₁*a^k=A₁.eval a+B₁.eval a*b := by
    simpa only [t₁,v,mul_comm b ((a⁻¹)^(g+1))] using
      even_pole_section_reciprocal_eval g k hk A₁ B₁ hA₁ hB₁ a b ha
  have h₀ : t₀*a^k=A₀.eval a+B₀.eval a*b := by
    simpa only [t₀,v,mul_comm b ((a⁻¹)^(g+1))] using
      even_pole_section_reciprocal_eval g k hk A₀ B₀ hA₀ hB₀ a b ha
  apply mul_right_cancel₀ (pow_ne_zero k ha)
  calc
    (t₁*u₁)*a^k=(t₁*a^k)*u₁ := by ring
    _ = h*(t₀*a^k)*u₀ := by rw [h₁,h₀,he]
    _ = (h*t₀*u₀)*a^k := by ring
theorem signed_local_graph_error_of_field_ratio
    (P₁ P₀ S E₁ E₀ : ℝ) (t₁ t₀ u₁ u₀ h : K)
    (ht₁ : t₁≠0) (ht₀ : t₀≠0) (hu₁ : u₁≠0) (hu₀ : u₀≠0) (hh : h≠0)
    (he : t₁*u₁=h*t₀*u₀)
    (hP₁ : |Real.log P₁-Real.log ‖t₁‖-Real.log S|≤E₁)
    (hP₀ : |Real.log P₀-Real.log ‖t₀‖-Real.log S|≤E₀) :
    |(-Real.log P₁+Real.log P₀)-(-Real.log ‖h‖+Real.log ‖u₁‖-Real.log ‖u₀‖)|≤E₁+E₀ := by
  apply signed_graph_log_defect_of_two_sections_with_scalars P₁ P₀
    ‖t₁‖ ‖t₀‖ S ‖u₁‖ ‖u₀‖ ‖h‖ E₁ E₀
    (norm_pos_iff.mpr ht₁) (norm_pos_iff.mpr ht₀) (norm_pos_iff.mpr hu₁)
    (norm_pos_iff.mpr hu₀) (norm_pos_iff.mpr hh) _ hP₁ hP₀
  simpa only [norm_mul] using congrArg norm he
end DotFaltIncidence
end

-- FaltReciprocalParamRelationProperties
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
theorem reciprocal_parameter_relation_properties
    (g : ℕ) (hg : 0<g) (c a b : K) (hc : c≠0) :
    let α : K[X] := C b-C a*X
    let q : (K[X])[X] := C α*X^(g+1)+C (X:K[X])*X^g
    let r : (K[X])[X] := X^(g+1)+C (X:K[X])
    let f : (K[X])[X] := X^(2*g+1)+C (C c)
    let Q := q^2-f
    let G := C (C (-c⁻¹))*Q.reflect (2*g+2)
    let R := r^2-f
    Q.natDegree≤2*g+2 ∧ Q.eval 0=C (-c) ∧
      G.Monic ∧ G.natDegree=2*g+2 ∧ R.Monic ∧ R.natDegree=2*(g+1) := by
  intro α q r f Q G R
  have hq : q.natDegree≤g+1 := (natDegree_add_le _ _).trans
    (max_le (natDegree_C_mul_X_pow_le _ _) (by exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  have hfd : f.natDegree=2*g+1 := by dsimp [f]; rw [natDegree_X_pow_add_C]
  have hQd : Q.natDegree≤2*g+2 := by
    change (q^2-f).natDegree≤_
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    rw [natDegree_pow]
    omega
  have hQ0 : Q.eval 0=C (-c) := by
    have hq0 : q.eval 0=0 := by
      simp [q,zero_pow (by omega : g≠0),zero_pow (by omega : g+1≠0)]
    simp [Q,f,hq0,zero_pow (by omega : 2*g+1≠0)]
  have hGmap := high_reciprocal_line_reflect_ring g (C c) α (X:K[X])
  let V : (K[X])[X] := C α+C (X:K[X])*X
  let F : (K[X])[X] := X+C (C c)*X^(2*g+2)
  change Q.reflect (2*g+2)=V^2-F at hGmap
  have hfL : F.natDegree = 2*g+2 := by
    unfold F
    have htop := natDegree_C_mul_X_pow (2*g+2) (C c : K[X]) (C_ne_zero.mpr hc)
    have hlt : (X:(K[X])[X]).natDegree < (C (C c)*X^(2*g+2):(K[X])[X]).natDegree := by
      rw [htop,natDegree_X]; omega
    exact (natDegree_add_eq_right_of_natDegree_lt hlt).trans htop
  have hfC : F.leadingCoeff=C c := by
    have hlo : (X:(K[X])[X]).natDegree < (C (C c)*X^(2*g+2):(K[X])[X]).natDegree := by
      rw [natDegree_C_mul_X_pow _ _ (C_ne_zero.mpr hc),natDegree_X]; omega
    unfold F
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlo),leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
  have hVl : V.natDegree≤1 := (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))
  have hvF : (V^2).natDegree<F.natDegree := by rw [natDegree_pow,hfL]; omega
  have hGE : G=C (C c⁻¹)*(F-V^2) := by
    dsimp [G]
    rw [hGmap,map_neg,map_neg]
    ring
  have hGM : G.Monic := by
    rw [hGE]
    unfold Monic
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_sub_of_degree_lt (degree_lt_degree hvF),hfC,
      ←C_mul,inv_mul_cancel₀ hc,C_1]
  have hGD : G.natDegree=2*g+2 := by
    rw [hGE,natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hc)),
      natDegree_sub_eq_left_of_natDegree_lt hvF,hfL]
  have hRm : r.Monic := monic_X_pow_add_C _ (by omega)
  have hRd : r.natDegree=g+1 := natDegree_X_pow_add_C
  have hRf : f.natDegree<(r^2).natDegree := by rw [hfd,hRm.natDegree_pow,hRd]; omega
  refine ⟨hQd,hQ0,hGM,hGD,?_,?_⟩
  · exact (leadingCoeff_sub_of_degree_lt (degree_lt_degree hRf)).trans (hRm.pow 2)
  · dsimp only [R]
    rw [natDegree_sub_eq_left_of_natDegree_lt hRf,hRm.natDegree_pow,hRd]
end DotFaltReciprocity
end

-- FaltPrincipalContentPencil
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem principal_content_pencil_factor (F P : K[X]) (hF : F≠0)
    (hsF : F.Splits) (hsP : P.Splits) (d : ℕ) (hd : F.natDegree=2*d)
    (l : K) (hl : F.leadingCoeff=l^2) :
    l^(2*P.natDegree)*pencilDet F P =
      P.leadingCoeff^(2*d)*rootEval P F := by
  have h := rootEval_swap F P hsF hsP
  rw [hd,hl,←pow_mul,Nat.mul_assoc,pow_mul (-1:K) 2 (d*P.natDegree),neg_one_sq,one_pow,one_mul] at h
  rw [pencilDet_eq_rootEval _ _ hF hsF]
  exact h
end DotFaltReciprocity
end

-- FaltAffineScalarContentParamNorm
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem affine_scalar_content_param_norm (n : ℕ) (F : (K[X])[X])
    (hm : F.Monic) (hn : F.natDegree=2*n) (D : K[X]) (hD : D.Splits) :
    Algebra.norm (K[X]) (AdjoinRoot.mk F (D.map C)) =
      (C D.leadingCoeff)^(2*n)*paramScalarProduct D F := by
  let M := FractionRing K[X]
  let L := AlgebraicClosure M
  let e : K[X] →+* L := (algebraMap M L).comp (algebraMap K[X] M)
  let j : K →+* L := e.comp C
  have he : Function.Injective e := (algebraMap M L).injective.comp
    (IsFractionRing.injective K[X] M)
  have hb : (F.map e).natDegree=2*n := (hm.natDegree_map e).trans hn
  have hswap := rootEval_swap (D.map j) (F.map e) (hD.map j) (IsAlgClosed.splits _)
  rw [hb,(hm.map e).leadingCoeff,one_pow, ←Nat.mul_assoc,
    pow_mul (-1:L) _ n] at hswap
  have hsign : (-1:L)^((D.map j).natDegree*2)=1 := by
    rw [Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  rw [hsign,one_pow,one_mul,one_mul] at hswap
  apply he
  rw [map_norm_mk_ring e _ _ hm,Polynomial.map_map,norm_mk_eq_rootEval_of_split _ _ (hm.map e)
    (IsAlgClosed.splits _),map_mul,map_pow,map_param_scalar_product e D F hD]
  rw [leadingCoeff_map_of_injective j.injective] at hswap
  exact hswap.symm
end DotFaltReciprocity
end

-- FaltReflectedSectionContent
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem reflect_pencil_section_content
    (g k s : ℕ) (hk : g+1≤k) (D A B : K[X])
    (hD : D.natDegree≤s) (hA : A.natDegree≤k) (hB : B.natDegree≤k-(g+1))
    (Q : (K[X])[X]) :
    ((D*A).map C).reflect (s+k)+((D*B).map C).reflect (s+k-(g+1))*Q =
      (D.map C).reflect s*((A.map C).reflect k+(B.map C).reflect (k-(g+1))*Q) := by
  have ha : (A.map (C:K →+* K[X])).natDegree≤k := natDegree_map_le.trans hA
  have hb : (B.map (C:K →+* K[X])).natDegree≤k-(g+1) := natDegree_map_le.trans hB
  have hd : (D.map (C:K →+* K[X])).natDegree≤s := natDegree_map_le.trans hD
  rw [Polynomial.map_mul,Polynomial.map_mul,
    reflect_mul _ _ hd ha,show s+k-(g+1)=s+(k-(g+1)) by omega,reflect_mul _ _ hd hb]
  ring
theorem norm_mk_affine_pencil_content (R Q : (K[X])[X]) (D A B : K[X]) :
    Algebra.norm (K[X]) (AdjoinRoot.mk R ((D*A).map C+(D*B).map C*Q)) =
      Algebra.norm (K[X]) (AdjoinRoot.mk R (D.map C)) *
      Algebra.norm (K[X]) (AdjoinRoot.mk R (A.map C+B.map C*Q)) := by
  rw [Polynomial.map_mul,Polynomial.map_mul,
    show (D.map C)*A.map C+(D.map C)*B.map C*Q=D.map C*(A.map C+B.map C*Q) by ring,map_mul,map_mul]
end DotFaltReciprocity
end

-- FaltCappedReciprocityWithContent
section
namespace DotFaltReciprocity
theorem add_content_to_capped_reciprocity {R : Type*} [CommMonoid R]
    (c L DpQ DpR DsQ DsR Pq Pr Sq Sr α : R) (k s e : ℕ)
    (hp : c^k*DpQ*Pr=DpR*(α^e*Pq))
    (hq : c^s*DsQ=L*Sq)
    (hr : DsR=L*Sr) :
    c^(s+k)*(DsQ*DpQ)*(Sr*Pr) = (DsR*DpR)*(α^e*(Sq*Pq)) := by
  calc
    _ = (c^s*DsQ*Sr)*(c^k*DpQ*Pr) := by rw [pow_add]; ac_rfl
    _ = (L*Sq*Sr)*(DpR*(α^e*Pq)) := by rw [hq,hp]
    _ = _ := by rw [hr]; ac_rfl
end DotFaltReciprocity
end

-- FaltAffineFullReciprocityWithContent
section
open Polynomial
namespace DotFaltReciprocity
open DotFaltIncidence
variable {K : Type*} [Field K]
theorem affine_param_reciprocity_with_content
    (g : ℕ) (hg : 0<g) (c a b : K) (A B D : K[X])
    (hBn : B≠0) (hcop : IsCoprime A B) (hDs : D.Splits)
    (hNn : A^2-B^2*(X^(2*g+1)+C c)≠0)
    (hNs : (A^2-B^2*(X^(2*g+1)+C c)).Splits) :
    let N := A^2-B^2*(X^(2*g+1)+C c)
    let q : (K[X])[X] := C (C b)+(X-C (C a))*(X^g+C (X:K[X]))
    let r : (K[X])[X] := X^(g+1)+C (X:K[X])
    let f : (K[X])[X] := X^(2*g+1)+C (C c)
    let Q := q^2-f
    let R := r^2-f
    let W := (D*A).map C+(D*B).map C*q
    let J := (D*A).map C+(D*B).map C*r
    ∃ V : K[X], (∀ z : K, N.eval z=0 → B.eval z≠0 ∧ V.eval z=A.eval z/B.eval z)
      ∧ (Algebra.norm (K[X]) (AdjoinRoot.mk Q W))*
            (paramScalarProduct D R*paramPrincipalProduct N V r) =
        (Algebra.norm (K[X]) (AdjoinRoot.mk R J))*
            (paramScalarProduct D Q*paramPrincipalProduct N V q) := by
  intro N q r f Q R W J
  obtain ⟨V,hV,hEq⟩ := affine_principal_parameter_at_closed_point g hg c a b A B hBn hcop hNn hNs
  refine ⟨V,hV,?_⟩
  obtain ⟨hq,hqd,_⟩ := high_pencil_section_ring g hg (C a) (C b) (X:K[X])
  have hr : r.Monic := monic_X_pow_add_C _ (by omega)
  have hrd : r.natDegree=g+1 := natDegree_X_pow_add_C
  have hfd : f.natDegree=2*g+1 := by dsimp [f]; rw [natDegree_X_pow_add_C]
  have hm (S : (K[X])[X]) (hs : S.Monic) (hd : S.natDegree=g+1) :
      (S^2-f).Monic ∧ (S^2-f).natDegree=2*(g+1) := by
    have hle : f.natDegree<(S^2).natDegree := by rw [hfd,hs.natDegree_pow,hd]; omega
    refine ⟨(leadingCoeff_sub_of_degree_lt (degree_lt_degree hle)).trans (hs.pow 2),?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt hle,hs.natDegree_pow,hd]
  obtain ⟨hQM,hQD⟩ := hm q hq hqd
  obtain ⟨hRM,hRD⟩ := hm r hr hrd
  have hCQ := affine_scalar_content_param_norm (g+1) Q hQM hQD D hDs
  have hCR := affine_scalar_content_param_norm (g+1) R hRM hRD D hDs
  have huQ : Algebra.norm (K[X]) (AdjoinRoot.mk Q W) =
      (C D.leadingCoeff)^(2*(g+1))*paramScalarProduct D Q*
        Algebra.norm (K[X]) (AdjoinRoot.mk Q (A.map C+B.map C*q)) := by
    dsimp only [W]
    rw [norm_mk_affine_pencil_content,hCQ]
  have huR : Algebra.norm (K[X]) (AdjoinRoot.mk R J) =
      (C D.leadingCoeff)^(2*(g+1))*paramScalarProduct D R*
        Algebra.norm (K[X]) (AdjoinRoot.mk R (A.map C+B.map C*r)) := by
    dsimp only [J]
    rw [norm_mk_affine_pencil_content,hCR]
  rw [huQ,huR]
  linear_combination ((C D.leadingCoeff)^(2*(g+1))*paramScalarProduct D Q*paramScalarProduct D R)*hEq
end DotFaltReciprocity
end
