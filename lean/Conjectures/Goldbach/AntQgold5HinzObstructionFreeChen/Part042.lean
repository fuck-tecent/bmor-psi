import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part041
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part031
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part033
import Mathlib.Algebra.Ring.GeomSum

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
private theorem centered_combined {R : Type*} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
    {α : Type*} (S : Finset α) (a : Rˣ) (f : α→R) (w : α→ℂ) (M : ℂ) :
    ‖(∑ n∈S with f n=(a:R),w n)-M/(Fintype.card Rˣ:ℂ)‖ ≤
      (‖(∑ n∈S,w n*(1:MulChar R ℂ) (f n))-M‖ +
        ‖∑ χ∈(Finset.univ.erase (1:MulChar R ℂ)),χ⁻¹ (a:R)*(∑ n∈S,w n*χ (f n))‖)/(Fintype.card Rˣ:ℝ) := by
  let T (χ : MulChar R ℂ):=∑ n∈S,w n*χ (f n)
  let V:=(∑ n∈S with f n=(a:R),w n)
  let D:=(Fintype.card Rˣ:ℝ)
  have hd : 0<D := by dsimp [D]; exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Rˣ))
  have hd' : (D:ℂ)≠0 := by exact_mod_cast hd.ne'
  have H:=HinzAPOrthogonality.ap_inversion S a f w
  change (D:ℂ)*V=∑ χ : MulChar R ℂ,χ⁻¹ (a:R)*T χ at H
  let U:=Finset.univ.erase (1:MulChar R ℂ)
  have he : (D:ℂ)*V=T 1+∑ χ∈U,χ⁻¹ (a:R)*T χ := by
    rw [H,←Finset.sum_erase_add _ _ (Finset.mem_univ (1:MulChar R ℂ))]
    simp only [inv_one,MulChar.one_apply a.isUnit,one_mul]; rw [add_comm]
  have he' : V-M/(D:ℂ)=((T 1-M)+(∑ χ∈U,χ⁻¹ (a:R)*T χ))/(D:ℂ) := by
    apply (eq_div_iff hd').mpr; rw [sub_mul,div_mul_cancel₀ _ hd',mul_comm V,he]; ring
  change ‖V-M/(D:ℂ)‖ ≤ (‖T 1-M‖+‖∑ χ∈U,χ⁻¹ (a:R)*T χ‖)/D
  rw [he',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) hd.le

set_option maxHeartbeats 900000 in
noncomputable def nonprincipalCombinedMass {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  if hq : q≠⊥ then
    letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
    letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
    letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
    ‖∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ),
      χ⁻¹ (Ideal.Quotient.mk q ξ)*switchedCharSum ht hn ξ hr hs x χ‖
  else 0

set_option maxHeartbeats 900000 in
theorem switched_centered_combined_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {q : Id} {z : ℝ} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox ht hn hr hs, paperA₀ ξ x β
    |switchedProgression ht hn ξ hr hs x q-M/(phi q:ℝ)| ≤
      (principalNonunitMass ht hn ξ hr hs x q+nonprincipalCombinedMass ht hn ξ hr hs x q)/(phi q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox ht hn hr hs
  let M := ∑ b∈B,paperA₀ ξ x b
  have hq₀ := (selberg_big_squarefree hq).1
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
  let f := Ideal.Quotient.mk q
  obtain ⟨a,ha⟩ := switched_modulus_unit (mem_selbergBigLevel.mp hq).1
  have hAP := centered_combined B a f (fun b => (paperA₀ ξ x b:ℂ)) (M:ℂ)
  have hbf : B.filter (fun b => f b = (a:GI ⧸ q)) = B.filter (fun b => q∣prin (ξ-b)) := by
    ext b
    simp only [Finset.mem_filter,dvd_complement_iff_residue]
    change (_ ∧ f b=(a:GI ⧸ q)) ↔ _ ∧ f ξ=f b
    rw [show (a:GI ⧸ q)=f ξ from ha]
    exact and_congr_right (fun _ => eq_comm)
  have hphi : Fintype.card (GI ⧸ q)ˣ = phi q := (Nat.card_eq_fintype_card (α:=(GI ⧸ q)ˣ)).symm
  rw [hbf,hphi,←Complex.ofReal_sum,show (a:GI ⧸ q)=f ξ from ha] at hAP
  change ‖(switchedProgression ht hn ξ hr hs x q:ℂ)-(M:ℂ)/(phi q:ℂ)‖ ≤
    (‖switchedCharSum ht hn ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖+
      ‖∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ),
        χ⁻¹ (Ideal.Quotient.mk q ξ)*switchedCharSum ht hn ξ hr hs x χ‖)/(phi q:ℝ) at hAP
  rw [←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    switched_principal_deviation ht hn ξ hr hs hx q hq₀] at hAP
  simpa only [nonprincipalCombinedMass,dite_eq_left hq₀] using hAP

set_option maxHeartbeats 900000 in
noncomputable def paperSigmaFourCombined {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    nonprincipalCombinedMass ht hn ξ hr hs x q

set_option maxHeartbeats 900000 in
theorem paperSigmaFourCombined_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaFourCombined ht hn ξ hr hs x z =
      ∑ q∈selbergBigLevel ξ z, weight 3 q/(phi q:ℝ) *
        nonprincipalCombinedMass ht hn ξ hr hs x q := by
  unfold paperSigmaFourCombined
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hsq : (normalizedFactors q).Nodup := (selberg_big_squarefree hq).2
  have ha : |muI q|=1 := by simp [muI,hsq,abs_pow]
  have hs : (muI q)^2=1 := by rw [←sq_abs,ha,one_pow]
  rw [hs,one_mul]

set_option maxHeartbeats 900000 in
theorem switched_paperRho_sigma_combined_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1≤z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
      paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
        paperSigmaThree ht hn ξ hr hs x z+paperSigmaFourCombined ht hn ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := paperSwitchM ht hn ξ hr hs
  let Nu := principalNonunitMass ht hn ξ hr hs x
  let Nc := nonprincipalCombinedMass ht hn ξ hr hs x
  let B := selbergBigLevel ξ z
  let E (q : Id) := |switchedProgression ht hn ξ hr hs x q-M/(phi q:ℝ)|
  have hErr : (∑ q∈B,weight 3 q * E q) ≤
      paperSigmaThree ht hn ξ hr hs x z + paperSigmaFourCombined ht hn ξ hr hs x z := by
    rw [paperSigmaThree_eq,paperSigmaFourCombined_eq,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have h := switched_centered_combined_bound ht hn ξ hr hs hx hq
    calc
      _ ≤ weight 3 q*((Nu q+Nc q)/(phi q:ℝ)) :=
        mul_le_mul_of_nonneg_left h (by unfold weight; positivity)
      _ = _ := by ring
  exact (switched_paperRho_optimal_bound ht hn ξ hr hs z hz hzN hx).trans
    ((add_le_add_right hErr (M/paperG ξ ⊤ z)).trans_eq (add_assoc _ _ _).symm)

set_option maxHeartbeats 900000 in
theorem switched_formula_thirteen_exact_sigma {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ a z : ℝ, 0≤a → a≤1/2000 → 1≤z → paperSwitchThreshold x a-1<z →
      z≤paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
          paperSigmaFourCombined ht hn ξ hr hs x z := by
  obtain ⟨X,hX,hM⟩ := paperSwitchM_over_G_upper ht hn hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs x hx a z ha ha' hz₁ hzₗ hzᵤ hzN
  have hx₁ := hX.trans_le hx
  have hz₃ := hzᵤ.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have hz₂ := (paperSwitchThreshold_sq_le_sqrt hx₁.le ha (zero_le_one.trans hz₁) hzᵤ).2
  have hsqrt : Real.sqrt x≤x := Real.sqrt_le_self_iff.mpr (Or.inr hx₁.le)
  have h := switched_paperRho_sigma_combined_bound ht hn ξ hr hs z hz₁ hzN hx₁
  have h₃ := paper_sigma_three_bound ht hn hr1 ξ hr hs hx₁ hz₃ (hz₂.trans hsqrt)
  have hM' := hM ξ hr hs hx a z ha' hzₗ
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
      paperSigmaThree ht hn ξ hr hs x z + paperSigmaFourCombined ht hn ξ hr hs x z at h
  change paperSigmaThree ht hn ξ hr hs x z≤paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 at h₃
  change paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤switchPrincipalCap r s ξ x at hM'
  linarith only [h,h₃,hM']


set_option maxHeartbeats 900000 in
theorem nonprincipalCombinedMass_printed {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) {q : Id}
    (hq : q≠⊥) (hu : IsUnit (Ideal.Quotient.mk q ξ)) :
    nonprincipalCombinedMass ht hn ξ hr hs x q =
    (letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
     letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
     letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
     ‖∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ),
       (starRingEnd ℂ) (χ (Ideal.Quotient.mk q ξ))*switchedCharSum ht hn ξ hr hs x χ‖) := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  rw [nonprincipalCombinedMass,dite_eq_left hq]
  congr 1
  refine Finset.sum_congr rfl (fun χ _=>?_ )
  obtain ⟨v,hv⟩ := hu
  have h := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)
  rw [MulChar.coe_equivToUnitHom,hv] at h
  rw [MulChar.inv_apply_eq_inv',Complex.inv_eq_conj h]

set_option maxHeartbeats 900000 in
theorem paperSigmaFourCombined_le_majorant {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaFourCombined ht hn ξ hr hs x z ≤ paperSigmaFour ht hn ξ hr hs x z := by
  rw [paperSigmaFourCombined_eq,paperSigmaFour_eq]
  apply Finset.sum_le_sum
  intro q hq
  have hq₀ := (selberg_big_squarefree hq).1
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  rw [nonprincipalCombinedMass,dite_eq_left hq₀,nonprincipalCharMass,dite_eq_left hq₀]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun χ _=>?_ ))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (HinzImprimitiveError.norm_char_le_one (χ⁻¹) _)


end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open MeasureTheory intervalIntegral
open scoped Interval

 
noncomputable def directJ (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, Real.log (1+y)/(2+y)

 
noncomputable def directKernel (x : ℝ) : ℝ := (2+4*x)/(6-x-x^2)

noncomputable def directCorrection : ℝ := ∫ x in (0:ℝ)..1, directKernel x * directJ x

private noncomputable def logPoly (x : ℝ) : ℝ := x - x^2/2 + x^3/3
private noncomputable def recipPoly (x : ℝ) : ℝ := 1/2 - x/4 + x^2/8
private noncomputable def jPoly (x : ℝ) : ℝ := x^6/144 - 7*x^5/240 + 5*x^4/48 - x^3/6 + x^2/4
private noncomputable def kPoly (x : ℝ) : ℝ := x^3/6 + x^2/4 + 3*x/4 + 1/3
private noncomputable def outerPrimitive (x : ℝ) : ℝ :=
  x^10/8640 - x^9/2880 + 11*x^8/5760 - 23*x^7/7560 + 197*x^6/17280 -
    x^5/180 + 19*x^4/576 + x^3/36

private theorem jIntegrand_cont (a : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (fun y : ℝ => Real.log (1+y)/(2+y)) (Set.uIcc 0 a) := by
  intro y hy
  rw [Set.uIcc_of_le ha] at hy
  have h₁ : (1:ℝ)+y ≠ 0 := by linarith [hy.1]
  have h₂ : (2:ℝ)+y ≠ 0 := by linarith [hy.1]
  have hl := (Real.continuousAt_log h₁).comp (continuousAt_const.add continuousAt_id)
  exact (hl.div (continuousAt_const.add continuousAt_id) h₂).continuousWithinAt

private theorem log_le_cubic (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1+x) ≤ logPoly x := by
  have hC : ContinuousOn (fun y : ℝ => (1+y)⁻¹) (Set.uIcc 0 x) := by
    intro y hy
    rw [Set.uIcc_of_le hx] at hy
    have h₀ : (1:ℝ)+y ≠ 0 := by linarith [hy.1]
    exact ((continuousAt_const.add continuousAt_id).inv₀ h₀).continuousWithinAt
  have hP : Continuous (fun y : ℝ => 1-y+y^2) := by fun_prop
  have hI : (∫ y in (0:ℝ)..x, (1+y)⁻¹) = Real.log (1+x) := by
    rw [show (∫ y in (0:ℝ)..x, (1+y)⁻¹) = ∫ y in (1:ℝ)..(1+x), y⁻¹ from by
      simp]
    rw [integral_inv,div_one]
    rw [Set.uIcc_of_le (by linarith)]
    simp
  have hI' : (∫ y in (0:ℝ)..x, (1-y+y^2)) = logPoly x := by
    have h' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) x) : HasDerivAt logPoly (1-y+y^2) y := by
      have hd := hasDerivAt_id y
      unfold logPoly
      convert (hd.sub ((hd.pow 2).div_const 2)).add ((hd.pow 3).div_const 3) using 1 <;> norm_num <;> first | (funext u <;> simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring) | ring
    simpa [logPoly] using intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hP.intervalIntegrable _ _)
  rw [←hI,←hI']
  refine intervalIntegral.integral_mono_on hx hC.intervalIntegrable (hP.intervalIntegrable _ _) (fun y hy => ?_)
  have hy0 : 0≤y := hy.1
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hy0 3]

private theorem inv_le_recipPoly (x : ℝ) (hx : 0 ≤ x) : (2+x)⁻¹ ≤ recipPoly x := by
  rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
  unfold recipPoly
  nlinarith [pow_nonneg hx 3]

private theorem directJ_le_poly (x : ℝ) (hx : 0 ≤ x) :
    directJ x ≤ jPoly x := by
  have hp : Continuous (fun x => logPoly x * recipPoly x) := by unfold logPoly recipPoly; fun_prop
  have hI : (∫ y in (0:ℝ)..x, logPoly y * recipPoly y) = jPoly x := by
    have h' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) x) : HasDerivAt jPoly (logPoly y * recipPoly y) y := by
      have hd := hasDerivAt_id y
      unfold jPoly logPoly recipPoly
      convert (((((hd.pow 6).div_const 144).sub (((hd.pow 5).const_mul 7).div_const 240)).add
        (((hd.pow 4).const_mul 5).div_const 48)).sub ((hd.pow 3).div_const 6)).add
          ((hd.pow 2).div_const 4) using 1 <;> norm_num <;> first | (funext u <;> simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring) | ring
    simpa [jPoly] using intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hp.intervalIntegrable _ _)
  rw [directJ,←hI]
  refine intervalIntegral.integral_mono_on hx (jIntegrand_cont _ hx).intervalIntegrable (hp.intervalIntegrable _ _)
    (fun y hy => ?_)
  have hL : 0 ≤ logPoly y := (Real.log_nonneg (by linarith [hy.1])).trans (log_le_cubic y hy.1)
  rw [div_eq_mul_inv]
  exact mul_le_mul (log_le_cubic y hy.1) (inv_le_recipPoly y hy.1) (by positivity [hy.1]) hL

private theorem directJ_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ directJ x := by
  apply intervalIntegral.integral_nonneg hx
  intro y hy
  exact div_nonneg (Real.log_nonneg (by linarith [hy.1])) (by linarith [hy.1])

private theorem kernel_denom_pos {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0<6-x-x^2 := by
  have hh := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  nlinarith [hx.2]

private theorem directKernel_le_poly {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    directKernel x ≤ kPoly x := by
  rw [directKernel,div_le_iff₀ (kernel_denom_pos hx)]
  have h : 0 ≤ x*(1-x)*(x+1)*(x+2)*(2*x+1)/12 := by
    have h₁ : 0 ≤ 1-x := by linarith [hx.2]
    positivity [hx.1]
  unfold kPoly
  nlinarith

 

theorem directCorrection_le : directCorrection ≤ 1973/30240 := by
  have hJ : ContinuousOn directJ (Set.Icc (0:ℝ) 1) := by
    rw [←Set.uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval' ((jIntegrand_cont 1 zero_le_one).intervalIntegrable)
      Set.left_mem_uIcc
  have hK : ContinuousOn directKernel (Set.Icc (0:ℝ) 1) := by
    intro y hy
    have h₁ : Continuous (fun x : ℝ => 2+4*x) := by fun_prop
    have h₂ : Continuous (fun x : ℝ => 6-x-x^2) := by fun_prop
    exact (h₁.continuousAt.div h₂.continuousAt (kernel_denom_pos hy).ne').continuousWithinAt
  have hP : Continuous (fun x => kPoly x * jPoly x) := by unfold kPoly jPoly; fun_prop
  have hI : (∫ x in (0:ℝ)..1, kPoly x*jPoly x) = 1973/30240 := by
    have h' (y : ℝ) (_ : y ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt outerPrimitive (kPoly y*jPoly y) y := by
      have hd := hasDerivAt_id y
      unfold outerPrimitive kPoly jPoly
      convert ((((((((hd.pow 10).div_const 8640).sub ((hd.pow 9).div_const 2880)).add
        (((hd.pow 8).const_mul 11).div_const 5760)).sub (((hd.pow 7).const_mul 23).div_const 7560)).add
        (((hd.pow 6).const_mul 197).div_const 17280)).sub ((hd.pow 5).div_const 180)).add
        (((hd.pow 4).const_mul 19).div_const 576)).add ((hd.pow 3).div_const 36) using 1 <;> norm_num <;> first | (funext u <;> simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring) | ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt h' (hP.intervalIntegrable _ _)
    norm_num [outerPrimitive] at h
    exact h
  rw [directCorrection,←hI]
  have hKI : IntervalIntegrable (fun x => directKernel x*directJ x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact hK.mul hJ
  refine intervalIntegral.integral_mono_on zero_le_one hKI (hP.intervalIntegrable _ _) (fun x hx => ?_)
  have hk0 : 0 ≤ directKernel x := div_nonneg (by positivity [hx.1]) (kernel_denom_pos hx).le
  have hP0 : 0 ≤ kPoly x := hk0.trans (directKernel_le_poly hx)
  exact mul_le_mul (directKernel_le_poly hx) (directJ_le_poly x hx.1) (directJ_nonneg x hx.1) hP0

 

theorem direct_normalized_constant_gt :
    (132028/100000:ℝ) < 2*Real.log 2 - directCorrection := by
  have h := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  linarith [directCorrection_le]

 

noncomputable def p350_five_integral : ℝ :=
  (2/5) * (Real.log 4 + ∫ x in (0:ℝ)..1, directJ x/(3+x))

 

noncomputable def p350_edge_integral : ℝ :=
  (2/5)*Real.log 8 + 2*(∫ x in (0:ℝ)..1, directJ x/((3+x)*(2-x)))

 

theorem p350_integral_reduction :
    10*(p350_five_integral - p350_edge_integral/2) =
      2*Real.log 2 - directCorrection := by
  have hJ : ContinuousOn directJ (Set.uIcc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive_interval' ((jIntegrand_cont 1 zero_le_one).intervalIntegrable)
      Set.left_mem_uIcc
  let A (x : ℝ) := directJ x/(3+x)
  let B (x : ℝ) := directJ x/((3+x)*(2-x))
  have h₁ : Continuous (fun x : ℝ => 3+x) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => (3+x)*(2-x)) := by fun_prop
  have hA : ContinuousOn A (Set.uIcc (0:ℝ) 1) := by
    apply hJ.div h₁.continuousOn
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    change (3:ℝ)+x ≠ 0
    linarith [hx.1]
  have hB : ContinuousOn B (Set.uIcc (0:ℝ) 1) := by
    apply hJ.div h₂.continuousOn
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    change ((3:ℝ)+x)*(2-x) ≠ 0
    exact mul_ne_zero (by linarith [hx.1]) (by linarith [hx.2])
  have hcomb :
      directCorrection = 10*(∫ x in (0:ℝ)..1,B x) - 4*(∫ x in (0:ℝ)..1,A x) := by
    have hIB : IntervalIntegrable (fun x => 10*B x) volume 0 1 :=
      (continuousOn_const.mul hB).intervalIntegrable
    have hIA : IntervalIntegrable (fun x => 4*A x) volume 0 1 :=
      (continuousOn_const.mul hA).intervalIntegrable
    have he : directCorrection = ∫ x in (0:ℝ)..1, 10*B x-4*A x := by
      unfold directCorrection
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have h₁x : (3:ℝ)+x ≠ 0 := by linarith [hx.1]
      have h₂x : (2:ℝ)-x ≠ 0 := by linarith [hx.2]
      have hK : 6-x-x^2 = (3+x)*(2-x) := by ring
      dsimp only [directKernel,A,B]
      rw [hK]
      field_simp [h₁x,h₂x]
      ring
    rw [he,intervalIntegral.integral_sub hIB hIA,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num, Real.log_pow]
    norm_num
  change 10*((2/5)*(Real.log 4+∫ x in (0:ℝ)..1,A x) -
    ((2/5)*Real.log 8+2*(∫ x in (0:ℝ)..1,B x))/2) = _
  rw [h4,h8,hcomb]
  ring

 

theorem p350_corrected_direct_integrals_gt :
    (132028/100000:ℝ) < 10*(p350_five_integral - p350_edge_integral/2) := by
  rw [p350_integral_reduction]
  exact direct_normalized_constant_gt

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open HinzDirectSwitchLink HinzDirectEligibleBox HinzDirectChenExactWeight
open HinzDirectIdealWeight HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem prime_or_two_primes_of_factor_count {q : Id} (hq : q≠⊥)
    (h1 : 1≤(normalizedFactors q).card) (h2 : (normalizedFactors q).card≤2) :
    q.IsPrime ∨ ∃ a b : Id,a.IsPrime ∧ a≠⊥ ∧ b.IsPrime ∧ b≠⊥ ∧ q=a*b := by
  obtain ⟨L,hL,_,hprod,hp⟩ := sorted_prime_factors q hq
  have hc : L.length=(normalizedFactors q).card := by
    simpa using congrArg Multiset.card hL
  match L with
  | [] => simp at hc; omega
  | [p] =>
    simp at hprod
    exact Or.inl (hprod ▸ Ideal.isPrime_of_prime (hp p (by simp)))
  | [a,b] =>
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    simp at hprod
    exact Or.inr ⟨a,b,Ideal.isPrime_of_prime ha,ha.ne_zero,Ideal.isPrime_of_prime hb,hb.ne_zero,hprod.symm⟩
  | a::b::c::L => simp at hc; omega

def positiveTraceNorm (p : GZ) : Prop := 0<2*p.re+p.im ∧ 0<QuadraticAlgebra.norm p

theorem good_box_gives_representation {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hg : (directGoodComplement ht hn ξ hr hs).Nonempty) :
    ∃ p q : GZ, positiveTraceNorm p ∧ positiveTraceNorm q ∧ (prin p).IsPrime ∧
      ((prin q).IsPrime ∨ ∃ a b : Id,a.IsPrime ∧ a≠⊥ ∧ b.IsPrime ∧ b≠⊥ ∧ prin q=a*b) ∧
      p+q=ξ := by
  obtain ⟨β,hβ⟩ := hg
  obtain ⟨hb,hPrime,hl,hu⟩ := Finset.mem_filter.mp hβ
  obtain ⟨hbr,_,hbs,_⟩ := (mem_strictBox ht hn hr hs).mp hb
  have hb0 : β≠0 := by rintro rfl; simp [σ] at hbr
  obtain ⟨hpr,_,hps,_⟩ := (mem_strictBox ht hn hr hs).mp
     ((complement_mem_strictBox ht hn hr hs).mpr hb)
  have tp (p : GZ) (h1 : 0<σ r p) (h2 : 0<σ s p) : positiveTraceNorm p :=
    by
      have hT : ((2*p.re+p.im:ℤ):ℝ)=σ r p+σ s p := by
        push_cast; unfold σ; linear_combination -(p.im:ℝ)*ht
      refine ⟨?_,?_⟩
      · exact_mod_cast (show (0:ℝ)<((2*p.re+p.im:ℤ):ℝ) by rw [hT]; positivity)
      · exact_mod_cast (show (0:ℝ)<((QuadraticAlgebra.norm p:ℤ):ℝ) by
          rw [σ_norm ht hn]; exact mul_pos h1 h2)
  exact ⟨ξ-β,β,tp _ hpr hps,tp _ hbr hbs,Ideal.isPrime_of_prime hPrime,
    prime_or_two_primes_of_factor_count (prin_ne hb0) hl hu,by ring⟩

 


theorem direct_count_from_actual_switch {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      let z := lemma2PaperZ x
      let S := directComplementSifted ht hn ξ hr hs z
      let δ := paperThirdSlack x
      X≤x → ∀ a u : ℝ, 0≤a → a≤1/2000 → 1≤u → paperSwitchThreshold x a-1<u →
        u≤paperSwitchThreshold x a → (∀ I : Id,normI I≠u) →
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=>p∣prin β)).card):ℝ))/2
      - ((1+2*δ)*(switchPrincipalCap r s ξ x
        +paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5+
          paperSigmaFourCombined ht hn ξ hr hs x u)+2*x^(1-δ/4))/2
      - directExceptionBudget x z (Real.sqrt x) ≤ (directGoodComplement ht hn ξ hr hs).card := by
  obtain ⟨X,hX,hSwitch⟩ := switched_formula_thirteen_exact_sigma ht hn hr1
  obtain ⟨Y,hY,hSigma⟩ := paper_sigma_one_full_eventual ht hn hr1
  refine ⟨max X Y,hX.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x z S δ hx a u ha ha' hu hul huu huN
  have hX' := (le_max_left X Y).trans hx
  have hY' := (le_max_right X Y).trans hx
  have hx₁ := hX.trans_le hX'
  have hU := huu.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have h₁ := direct_box_weighted_bound ht hn hr1 ξ hr hs hx₁
  dsimp only at h₁
  rw [small_rows_transpose] at h₁
  have h₂ := triple_rows_le_sigma_one ht hn ξ hr hs (z:=z) hx₁
  have h₃ := hSigma ξ hr hs u hY' hu hU
  have h₄ := hSwitch ξ hr hs hX' a u ha ha' hu hul huu huN
  have hδ : 0≤δ := by dsimp [δ,paperThirdSlack]; positivity
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0≤1+2*δ by linarith)
  dsimp [x,z,S,δ] at *
  linarith only [h₁,h₂,h₃,h₅]

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzFejerKernel
open Complex MeasureTheory AddCircle
open scoped Classical BigOperators NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
abbrev T := AddCircle (1:ℝ)

noncomputable def geom (N : ℕ) (z : T) : ℂ :=
  ∑ j ∈ Finset.range N, (fourier 1 z)^j

noncomputable def kernel (N : ℕ) (z : T) : ℝ := ‖geom N z‖^2/(N:ℝ)

theorem kernel_nonneg (N : ℕ) (z : T) : 0≤kernel N z := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem fourier_norm_at (m : ℤ) (z : T) : ‖fourier m z‖=1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

theorem geom_bound (N : ℕ) (z : T) (hz : fourier 1 z≠1) :
    ‖geom N z‖≤2/‖fourier 1 z-1‖ := by
  have h : geom N z*(fourier 1 z-1)=(fourier 1 z)^N-1 := geom_sum_mul _ _
  have hn : 0<‖fourier 1 z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  apply (le_div_iff₀ hn).mpr
  rw [←norm_mul,h]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,fourier_norm_at,one_pow,norm_one]; norm_num)

theorem kernel_bound {N : ℕ} (hN : 0<N) (z : T) (hz : fourier 1 z≠1) :
    kernel N z≤4/((N:ℝ)*‖fourier 1 z-1‖^2) := by
  have hn : 0<‖fourier 1 z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have h := geom_bound N z hz
  unfold kernel
  calc
    _ ≤ (2/‖fourier 1 z-1‖)^2/(N:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (Nat.cast_nonneg _)
    _ = _ := by field_simp [hn.ne',show (N:ℝ)≠0 by exact_mod_cast hN.ne']; ring

theorem fourier_nat_power (j : ℕ) (z : T) : (fourier 1 z)^j=fourier (j:ℤ) z := by
  induction j with
  | zero => simp [fourier_zero]
  | succ j ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

theorem kernel_expand {N : ℕ} (hN : 0<N) (z : T) :
    (kernel N z:ℂ)=(∑ j∈Finset.range N,∑ k∈Finset.range N,fourier ((j:ℤ)-(k:ℤ)) z)/(N:ℂ) := by
  unfold kernel geom
  push_cast
  congr 1
  rw [←Complex.ofReal_pow,Complex.sq_norm,←Complex.mul_conj]
  simp_rw [fourier_nat_power, map_sum, ←fourier_neg, Finset.sum_mul, Finset.mul_sum, ←fourier_add,sub_eq_add_neg]

theorem integral_fourier_zero_mode (k : ℤ) :
    (∫ z:T,fourier k z ∂(haarAddCircle (T:=1))) = if k=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=1) k) 0
  rw [fourierCoeff,neg_zero] at h
  simpa [fourier_zero,Pi.single_apply,eq_comm] using h

theorem kernel_mass {N : ℕ} (hN : 0<N) :
    (∫ z:T,(kernel N z:ℂ) ∂(haarAddCircle (T:=1))) = 1 := by
  simp_rw [kernel_expand hN,div_eq_mul_inv]
  rw [integral_mul_const]
  have hi (j k : ℕ) : Integrable (fun z:T=>fourier ((j:ℤ)-(k:ℤ)) z) (haarAddCircle (T:=1)) :=
    (map_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun k _=>hi j k))]
  simp_rw [integral_finsetSum _ (fun k _=>hi _ k),integral_fourier_zero_mode, sub_eq_zero, Nat.cast_inj]
  have h : (∑ j ∈ Finset.range N,∑ k ∈ Finset.range N,if j=k then (1:ℂ) else 0)=(N:ℂ) := by
    calc
      _ = ∑ _j ∈ Finset.range N,(1:ℂ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [hj]
      _ = _ := by simp
  rw [h]
  rw [mul_inv_cancel₀ (show (N:ℂ)≠0 by exact_mod_cast hN.ne')]

end GoldbachDot.HinzFejerKernel

end

section
namespace GoldbachDot.HinzFejerKernel
open Complex MeasureTheory AddCircle
open scoped Classical BigOperators NNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem continuous_kernel (N : ℕ) : Continuous (kernel N) := by
  unfold kernel geom
  fun_prop

theorem kernel_mass_real {N : ℕ} (hN : 0<N) :
    (∫ z:T,kernel N z ∂(haarAddCircle (T:=1))) = 1 := by
  apply Complex.ofReal_injective
  change Complex.ofReal (∫ z:T,kernel N z ∂(haarAddCircle (T:=1)))=1
  rw [←integral_complex_ofReal]
  exact kernel_mass hN

noncomputable def approx (N : ℕ) (f : C(T,ℂ)) (x : T) : ℂ :=
  ∫ z:T,(kernel N z:ℂ)*f (x-z) ∂(haarAddCircle (T:=1))

 


theorem approx_error {N : ℕ} (hN : 0<N) (f : C(T,ℂ)) (x : T)
    {δ R ε : ℝ} (hδ : 0<δ) (hR : 0≤R) (hε : 0≤ε)
    (hf : ∀ z,‖f z‖≤R)
    (hlocal : ∀ z,‖fourier 1 z-1‖<δ → ‖f (x-z)-f x‖≤ε) :
    ‖approx N f x-f x‖≤ε+8*R/((N:ℝ)*δ^2) := by
  let μ := haarAddCircle (T:=1)
  let A := 8*R/((N:ℝ)*δ^2)
  let g : T→ℂ := fun z => (kernel N z:ℂ)*f (x-z)
  let j : T→ℂ := fun z => (kernel N z:ℂ)*f x
  let b : T→ℝ := fun z => ε*kernel N z+A
  have hK := continuous_kernel N
  have hG : Continuous g := (Complex.continuous_ofReal.comp hK).mul
    (f.continuous.comp (continuous_const.sub continuous_id))
  have hJ : Continuous j := (Complex.continuous_ofReal.comp hK).mul continuous_const
  have hb : Continuous b := (continuous_const.mul hK).add continuous_const
  have hcompact (u : T→ℂ) (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBg : Integrable b μ := hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : (∫ z,j z ∂μ)=f x := by
    change (∫ z:T,(kernel N z:ℂ)*f x ∂μ)=_
    rw [integral_mul_const,kernel_mass hN,one_mul]
  have hrow (z : T) : ‖g z-j z‖≤b z := by
    change ‖(kernel N z:ℂ)*f (x-z)-(kernel N z:ℂ)*f x‖≤_
    rw [←mul_sub,norm_mul,Complex.norm_of_nonneg (kernel_nonneg N z)]
    by_cases hz : ‖fourier 1 z-1‖<δ
    · exact (mul_le_mul_of_nonneg_left (hlocal z hz) (kernel_nonneg _ _)).trans
        (by unfold b A; linarith [show 0≤8*R/((N:ℝ)*δ^2) by positivity])
    · have hdist : δ≤‖fourier 1 z-1‖ := le_of_not_gt hz
      have hne : fourier 1 z≠1 := by intro h; rw [h,sub_self,norm_zero] at hdist; linarith
      have hKz := kernel_bound hN z hne
      have hk' : kernel N z≤4/((N:ℝ)*δ^2) := hKz.trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hdist _) (Nat.cast_nonneg _)))
      have hf' : ‖f (x-z)-f x‖≤2*R := (norm_sub_le _ _).trans (by linarith [hf (x-z),hf x])
      calc
        _ ≤ (4/((N:ℝ)*δ^2))*(2*R) := mul_le_mul hk' hf' (norm_nonneg _) (by positivity)
        _ = A := by unfold A; ring
        _ ≤ _ := by unfold b; linarith [mul_nonneg hε (kernel_nonneg N z)]
  have hh := norm_integral_le_of_norm_le hBg (Filter.Eventually.of_forall hrow)
  rw [integral_sub (hcompact g hG) (hcompact j hJ),hI] at hh
  have hbI : (∫ z,b z ∂μ)=ε+A := by
    unfold b
    rw [integral_add ((hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
      (integrable_const _),integral_const_mul,kernel_mass_real hN,mul_one,integral_const]
    simp [μ,measureReal_def]
  rw [hbI] at hh
  exact hh

end GoldbachDot.HinzFejerKernel

end
