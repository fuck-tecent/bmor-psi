import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk049

-- FaltQuantitativeFullCoefficientProduct
section
namespace DotFaltChordal
open MvPowerSeries DotFaltActualTensorJet DotFaltRothLeadingCoefficient
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection DotFaltArchRootMass
open scoped BigOperators
theorem rational_quantitative_full_coefficient_product {g : ℕ} (hg : 0<g)
    (c : ℤ) (hc : c≠0) :
    ∃ W : ℝ, 1≤W ∧ ∀ (A B : ℕ) (w : NumeratorColumn g A B → ℤ) (m : ℕ)
      (_hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
      (J : Fin 2 →₀ ℕ) (x y z t : ℚ), x≠z →
      y^2=x^(2*g+1)+(c:ℚ) → t^2=z^(2*g+1)+(c:ℚ) →
      ∀ P : MvPowerSeries (Fin 2) ℚ,
        P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w) →
        coeff J P≠0 → (∀ I≤J,I≠J → coeff I P=0) →
        let D := (2*(2*(g:ℤ)+1)*c).natAbs
        let S := fullFiniteSupport (coeff J P) x z D
        0 ≤ Real.log 5/2 + Real.log (max 1 (columnMass (freeColumnNumerator w))) +
          ((2*m+5*(A+B)+(4*g+2)*(J 0+J 1):ℕ):ℝ)/2*Real.log W +
          ((A+4*g*(J 0):ℕ):ℝ)/2*Height.logHeight₁ x +
          ((B+4*g*(J 1):ℕ):ℝ)/2*Height.logHeight₁ z +
          (m:ℝ)*(Real.log D+Real.log (realRothProjectiveDistance g x y z t)+
            ∑ p ∈ S,finitePadicDistanceLog g x y z t p) := by
  obtain ⟨W,hW,hA⟩ := arch_full_coefficient_uniform_quantitative hg c hc
  refine ⟨W,hW,fun A B w m hN J x y z t hxz hy ht P hP hne hmin => ?_⟩
  obtain ⟨K,hK,hKK,hA⟩ := hA A B w m hN J
  let F := max 1 (columnMass (freeColumnNumerator w))
  let n := 2*m+5*(A+B)+(4*g+2)*(J 0+J 1)
  have hF : 0<F := zero_lt_one.trans_le (le_max_left _ _)
  have hW' : 0<W := zero_lt_one.trans_le hW
  have hlog : Real.log K≤Real.log (5*F^2*W^n) := Real.log_le_log hK hKK
  rw [Real.log_mul (by positivity : (5:ℝ)*F^2≠0) (pow_pos hW' _).ne',
    Real.log_mul (by norm_num : (5:ℝ)≠0) (pow_pos hF _).ne',Real.log_pow,Real.log_pow] at hlog
  norm_num at hlog
  let f := algebraMap ℚ ℝ
  let Q := MvPowerSeries.map f P
  have hhx : (x:ℝ)≠(z:ℝ) := by exact_mod_cast hxz
  have hhy : (y:ℝ)^2=(x:ℝ)^(2*g+1)+(c:ℝ) := by exact_mod_cast hy
  have hht : (t:ℝ)^2=(z:ℝ)^(2*g+1)+(c:ℝ) := by exact_mod_cast ht
  have qcoeff (I : Fin 2 →₀ ℕ) : coeff I Q=((coeff I P:ℚ):ℝ) := MvPowerSeries.coeff_map ..
  have qP : Q=rawMixedSeries (2*g+1) ![(x:ℝ),(y:ℝ),(z:ℝ),(t:ℝ)] (freeColumnNumerator w) := by
    rw [show Q=MvPowerSeries.map f P from rfl,hP,rawMixedSeries_map]
    congr 1
    funext i
    fin_cases i <;> rfl
  have qne : coeff J Q≠0 := by rw [qcoeff]; exact_mod_cast hne
  have qmin : ∀ I≤J,I≠J → coeff I Q=0 := by
    intro I hIJ hI
    rw [qcoeff,hmin I hIJ hI,Rat.cast_zero]
  have h := hA x y z t hhx hhy hht Q qP qne qmin
  rw [qcoeff,Real.norm_eq_abs] at h
  have hh := rational_full_product_of_arch c hc w m hN x y z t hxz hy ht J P hP hne hmin K
    (realRothProjectiveDistance g x y z t) hK (realRothProjectiveDistance_pos g x y z t hhx) h
  intro D S
  dsimp only [F,n] at hlog
  dsimp only at hh
  nlinarith only [hh,hlog]
end DotFaltChordal
end

-- FaltQuantitativeProductToAngle
section
namespace DotFaltMumford
open DotFaltOneWitness
set_option maxHeartbeats 1100000 in
theorem quantitative_product_to_angle
    {g a t dL dS m iL iS Kx Kp K₀ η C₁ C₄ C₁₇ Hx Hz E P : ℝ}
    (hg : 0<g) (ha : 1≤a) (hat : a≤t)
    (hL : 0≤dL) (hS : 0≤dS) (hSL : dS≤dL)
    (hm : 0<m) (hmL : m≤dL) (hiL : 0 ≤ iL) (hiS : 0 ≤ iS)
    (hKx : 0≤Kx) (hKp : 0≤Kp) (hK₀ : 0≤K₀)
    (hη : 0≤η) (hC₁ : C₁=Kx/2+Kp) (hC₄ : C₄=2*g*(1/g+Kx)) (hC₁₇ : C₁₇=K₀)
    (hi₁ : iL≤η*dL) (hi₂ : iS≤η*dS)
    (hX : Hx≤a^2/g+Kx*a) (hZ : Hz≤t^2/g+Kx*t)
    (hBal : dL*a^2+dS*t^2≤(23/16)*g*(m*a*t))
    (hBgt : C₄*η+C₁/a+C₁₇*(1+2*η+1)/a^2≤1/(46*g))
    (hΓ : P-Kp≤E)
    (hProd : 0≤K₀*(dL+iL+iS)+
      (dL+4*g*iL)/2*Hx+(dS+4*g*iS)/2*Hz-m*E) :
    P≤(3/4)*a*t := by
  have ha₀ : 0≤a := by linarith
  have ht₁ := ha.trans hat
  have ht₀ : 0≤t := ha₀.trans hat
  have hXq : Hx≤(1/g+Kx)*a^2 := by
    have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ha₀ ha) hKx
    nlinarith only [hX,h,show (1/g+Kx)*a^2=a^2/g+Kx*a^2 by ring]
  have hZq : Hz≤(1/g+Kx)*t^2 := by
    have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht₀ ht₁) hKx
    nlinarith only [hZ,h,show (1/g+Kx)*t^2=t^2/g+Kx*t^2 by ring]
  have h1 := mul_le_mul_of_nonneg_left hX (show 0≤dL/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hZ (show 0≤dS/2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hXq (show 0≤2*g*iL by positivity)
  have h4 := mul_le_mul_of_nonneg_left hZq (show 0≤2*g*iS by positivity)
  have h5 := mul_le_mul_of_nonneg_left hΓ hm.le
  have h6 : m*Kp≤Kp*(dL*a+dS*t) := by
    have hl := le_mul_of_one_le_right hL ha
    have hr : 0≤dS*t := by positivity
    rw [mul_comm m Kp]
    exact mul_le_mul_of_nonneg_left (hmL.trans (hl.trans (le_add_of_nonneg_right hr))) hKp
  have hMain : -C₄*(iL*a^2+iS*t^2)-C₁₇*(dL+iL+iS)-C₁₇*dL/1≤
      dL/(2*g)*a^2+dS/(2*g)*t^2-m*P+C₁*(dL*a+dS*t) := by
    rw [hC₄,hC₁₇,hC₁]
    have hcost : 0≤K₀*dL := by positivity
    have he₁ : dL/(2*g)*a^2=dL/2*(a^2/g) := by ring
    have he₂ : dS/(2*g)*t^2=dS/2*(t^2/g) := by ring
    rw [he₁,he₂]
    nlinarith only [hProd,h1,h2,h3,h4,h5,h6,hcost]
  exact angle_of_one_witness hg (by linarith) hat hm hL hS hη
    (by rw [hC₄]; positivity) (by rwa [hC₁₇]) (by rw [hC₁]; positivity)
    (by norm_num : (0:ℝ)<1) hi₁ hi₂ hSL hBal (by simpa only [div_one] using hBgt) hMain
end DotFaltMumford
end

-- FaltUniformRothAngleThreshold
section
namespace DotFaltMumford
set_option maxHeartbeats 1500000 in
theorem exists_uniform_roth_angle_threshold (g base C₁ C₄ C₁₇ H : ℝ)
    (hg : 0<g) (hb : 1<base) (h₁ : 0≤C₁) (h₄ : 0≤C₄) (h₁₇ : 0≤C₁₇) :
    ∃ ε γ : ℝ,0<ε ∧ 1<γ ∧ base≤γ ∧
      ∀ a t : ℝ,γ≤a → γ*a≤t →
        a^2≤ε^2*t^2 ∧ 6*g*(H+8)≤ε^2*2*a^2 ∧
        C₄*(8*ε)+C₁/a+C₁₇*(1+2*(8*ε)+1)/a^2≤1/(46*g) := by
  let R := 138*g
  have hR : 0<R := by positivity
  let ε := 1/(8*R*(C₄+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  let T := 6*g*(H+8)/(ε^2*2)
  let U := R*C₁₇*(1+2*(8*ε)+1)
  have hU : 0≤U := by dsimp [U]; positivity
  let γ := max (max base (1/ε)) (max (Real.sqrt (max 0 T)) (max (R*C₁) (Real.sqrt U)))
  have hbase : base≤γ := (le_max_left _ _).trans (le_max_left _ _)
  have hinv : 1/ε≤γ := (le_max_right _ _).trans (le_max_left _ _)
  have ht : Real.sqrt (max 0 T)≤γ := (le_max_left _ _).trans (le_max_right _ _)
  have hc : R*C₁≤γ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu : Real.sqrt U≤γ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ε,γ,hε,hb.trans_le hbase,hbase,?_⟩
  intro a t ha hta
  have ha₀ : 0<a := zero_lt_one.trans (hb.trans_le (hbase.trans ha))
  have hsep : a≤ε*t := by
    have hεγ : 1≤ε*γ := by
      have h := (div_le_iff₀ hε).mp hinv
      linarith only [h]
    calc
      a ≤ (ε*γ)*a := le_mul_of_one_le_left ha₀.le hεγ
      _ = ε*(γ*a) := by ring
      _ ≤ ε*t := mul_le_mul_of_nonneg_left hta hε.le
  refine ⟨?_,?_,?_⟩
  · have h := pow_le_pow_left₀ ha₀.le hsep 2
    rwa [mul_pow] at h
  · have H := pow_le_pow_left₀ (Real.sqrt_nonneg (max 0 T)) (ht.trans ha) 2
    rw [Real.sq_sqrt (le_max_left _ _)] at H
    have H' : T≤a^2 := (le_max_right _ _).trans H
    exact ((div_le_iff₀ (by positivity : 0<ε^2*2)).mp H').trans_eq (by ring)
  · have h1 : C₄*(8*ε)≤1/R := by
      dsimp [ε]
      have hR' : R≠0 := hR.ne'
      have hC' : C₄+1≠0 := by positivity
      rw [show C₄*(8*(1/(8*R*(C₄+1))))=(C₄/(C₄+1))/R by field_simp <;> ring]
      exact div_le_div_of_nonneg_right ((div_le_one (by positivity : 0<C₄+1)).mpr (by linarith)) hR.le
    have h2 : C₁/a≤1/R := by
      rw [div_le_div_iff₀ ha₀ hR,one_mul,mul_comm C₁ R]
      exact hc.trans ha
    have h3 : C₁₇*(1+2*(8*ε)+1)/a^2≤1/R := by
      have H := pow_le_pow_left₀ (Real.sqrt_nonneg U) (hu.trans ha) 2
      rw [Real.sq_sqrt hU] at H
      rw [div_le_div_iff₀ (sq_pos_of_pos ha₀) hR,one_mul]
      dsimp only [U] at H
      nlinarith only [H]
    have he : 1/R+1/R+1/R=1/(46*g) := by
      dsimp [R]
      field_simp <;> ring
    linarith only [h1,h2,h3,he]
end DotFaltMumford
end

-- FaltWeightedColumnCoefficientMass
section
namespace DotFaltArchRootMass
open MvPolynomial DotFaltIntegralJet DotFaltAuxiliarySection
open scoped BigOperators
theorem columnMass_sum_monomials_le {ι : Type*} [Fintype ι]
    (a : ι → Fin 4 →₀ ℕ) (w : ι → ℤ) :
    columnMass (∑ j,monomial (a j) (w j))≤∑ j,|(w j:ℝ)| := by
  classical
  let P : FourPoly := ∑ j,monomial (a j) (w j)
  unfold columnMass
  change (∑ i ∈ P.support,|(P.coeff i:ℝ)|)≤_
  calc
    _ ≤ ∑ i ∈ P.support,∑ j,|((ite (a j=i) (w j) 0 : ℤ):ℝ)| := by
      apply Finset.sum_le_sum
      intro i _
      have hc : P.coeff i=∑ j,ite (a j=i) (w j) 0 := by
        simp only [P,coeff_sum,coeff_monomial]
      rw [hc,Int.cast_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : a j∈P.support
      · rw [Finset.sum_eq_single (a j)]
        · simp
        · intro b hb hne
          simp [Ne.symm hne]
        · exact fun hu => False.elim (hu hj)
      · have hz : (∑ i∈P.support,|((ite (a j=i) (w j) 0 : ℤ):ℝ)|)=0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hn : a j≠i := fun he => hj (he.symm ▸ hi)
          simp [hn]
        rw [hz]
        exact abs_nonneg _
end DotFaltArchRootMass
end

-- FaltActualArchNumerator
section
namespace DotFaltAuxiliarySection
open MvPolynomial
open scoped BigOperators
variable {K : Type*} [NormedField K]
noncomputable def actualArchNumerator {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) (x : Fin 2 → K) (yL yS : K) : K :=
  eval₂ (Int.castRingHom K) x (intNumeratorComponent w 0 0) +
  eval₂ (Int.castRingHom K) x (intNumeratorComponent w 1 0)*yL +
  eval₂ (Int.castRingHom K) x (intNumeratorComponent w 0 1)*yS +
  eval₂ (Int.castRingHom K) x (intNumeratorComponent w 1 1)*yL*yS
theorem actualArchNumerator_eq_sum {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) (x : Fin 2 → K) (yL yS : K) :
    actualArchNumerator w x yL yS =
      ∑ j : NumeratorColumn g A B,
        (w j : K) * x 1^(monoXPow j.1) * yL^(monoYPow j.1) *
          x 0^(monoXPow j.2) * yS^(monoYPow j.2) := by
  classical
  let E := eval₂Hom (Int.castRingHom K) x
  change E _ + E _ * yL + E _ * yS + E _ * yL * yS = _
  simp only [intNumeratorComponent, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : monoYPow j.1 = 0 ∨ monoYPow j.1 = 1 := by
    have := monoYPow_le_one j.1
    omega
  have hf : monoYPow j.2 = 0 ∨ monoYPow j.2 = 1 := by
    have := monoYPow_le_one j.2
    omega
  rcases he with h₀|h₁ <;> rcases hf with h₂|h₃ <;>
    simp [*, E, columnXPowers, MvPolynomial.monomial_single_add, eval₂Hom_monomial] <;> ring <;> simp
theorem actualArchNumerator_norm_le {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) (x : Fin 2 → K) (yL yS : K)
    (RL RS : ℝ) (hL : 1 ≤ RL) (hS : 1 ≤ RS)
    (hxL : ‖x 1‖ ≤ RL^2) (hxS : ‖x 0‖ ≤ RS^2)
    (hyL : ‖yL‖ ≤ RL^(2*g+1)) (hyS : ‖yS‖ ≤ RS^(2*g+1)) :
    ‖actualArchNumerator w x yL yS‖ ≤
      (Fintype.card (NumeratorColumn g A B) * ‖w‖)*(RL^A*RS^B) := by
  classical
  rw [actualArchNumerator_eq_sum]
  have hL0 : 0 ≤ RL := zero_le_one.trans hL
  have hS0 : 0 ≤ RS := zero_le_one.trans hS
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j : NumeratorColumn g A B, ‖w j‖*(RL^A*RS^B) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul,norm_pow]
      have hc : ‖(w j:K)‖ ≤ ‖w j‖ := by
        have hn (n : ℕ) : ‖(n:K)‖ ≤ (n:ℝ) := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Nat.cast_succ, Nat.cast_succ]
            exact (norm_add_le _ _).trans (by simpa using add_le_add_right ih 1)
        rw [← norm_natAbs]
        simpa only [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs] using hn (w j).natAbs
      calc
        _ ≤ ‖w j‖ * (RL^2)^monoXPow j.1 * (RL^(2*g+1))^monoYPow j.1 *
            (RS^2)^monoXPow j.2 * (RS^(2*g+1))^monoYPow j.2 := by
          gcongr
        _ = ‖w j‖ * (RL^(2*monoXPow j.1+(2*g+1)*monoYPow j.1) *
            RS^(2*monoXPow j.2+(2*g+1)*monoYPow j.2)) := by
          simp only [pow_add,pow_mul]
          ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_right₀ hL (mono_weight j.1))
              (pow_le_pow_right₀ hS (mono_weight j.2)) (by positivity) (by positivity))
            (norm_nonneg _)
    _ = (∑ j : NumeratorColumn g A B, ‖w j‖) * (RL^A*RS^B) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [nsmul_eq_mul] using Pi.sum_norm_apply_le_norm w) (by positivity)
theorem actualArchNumerator_log_le {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) (x : Fin 2 → K) (yL yS : K)
    (RL RS : ℝ) (hL : 1 ≤ RL) (hS : 1 ≤ RS)
    (hxL : ‖x 1‖ ≤ RL^2) (hxS : ‖x 0‖ ≤ RS^2)
    (hyL : ‖yL‖ ≤ RL^(2*g+1)) (hyS : ‖yS‖ ≤ RS^(2*g+1))
    (hw : w ≠ 0) (hN : 0 < Fintype.card (NumeratorColumn g A B))
    (hz : actualArchNumerator w x yL yS ≠ 0) :
    Real.log ‖actualArchNumerator w x yL yS‖ ≤
      Real.log (Fintype.card (NumeratorColumn g A B)) + Real.log ‖w‖ +
        ((A:ℝ)*Real.log RL + (B:ℝ)*Real.log RS) := by
  have hL0 : 0 < RL := zero_lt_one.trans_le hL
  have hS0 : 0 < RS := zero_lt_one.trans_le hS
  have hN0 : (0:ℝ) < Fintype.card (NumeratorColumn g A B) := by exact_mod_cast hN
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hz0 : 0 < ‖actualArchNumerator w x yL yS‖ := norm_pos_iff.mpr hz
  have h := Real.log_le_log hz0
    (actualArchNumerator_norm_le w x yL yS RL RS hL hS hxL hxS hyL hyS)
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul hN0.ne' hw0.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow] at h
end DotFaltAuxiliarySection
end

-- FaltFreeColumnMassNorm
section
namespace DotFaltArchRootMass
open MvPolynomial DotFaltIntegralJet DotFaltAuxiliarySection DotFaltActualTensorJet
open scoped BigOperators
theorem free_column_mass_le_card_mul_norm {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) :
    columnMass (freeColumnNumerator w)≤(Fintype.card (NumeratorColumn g A B):ℝ)*‖w‖ := by
  classical
  let a : NumeratorColumn g A B → Fin 4 →₀ ℕ := fun j =>
    Finsupp.single 0 (monoXPow j.1)+Finsupp.single 1 (monoYPow j.1)+
      Finsupp.single 2 (monoXPow j.2)+Finsupp.single 3 (monoYPow j.2)
  have hP : freeColumnNumerator w=∑ j,monomial (a j) (w j) := by
    unfold freeColumnNumerator
    apply Finset.sum_congr rfl
    intro j _
    simp only [MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_apply,MvPolynomial.monomial_mul,
      zero_add,mul_one,a]
  rw [hP]
  refine (columnMass_sum_monomials_le a w).trans ?_
  simpa only [nsmul_eq_mul,Int.norm_eq_abs] using Pi.sum_norm_apply_le_norm w
end DotFaltArchRootMass
end

-- FaltWeightedRothTotalCost
section
open DotFaltAuxiliarySection DotFaltIntegralJet DotFaltActualTensorJet DotFaltArchRootMass
namespace DotFaltMumford
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem weighted_roth_log_column_mass_upper {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) (hw : w≠0)
    (hA : 2*g≤A+1) (hB : 2*g≤B+1) :
    Real.log (max 1 (columnMass (freeColumnNumerator w)))≤(A:ℝ)+B+Real.log ‖w‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  let N := Fintype.card (NumeratorColumn g A B)
  have hN : 1≤N := Fintype.card_pos_iff.mpr ⟨i⟩
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN
  have hi₀ : w i≠0 := hi
  have hI : (1:ℤ)≤|w i| := by have h := abs_pos.mpr hi₀; omega
  have hW : 1≤‖w‖ := by
    apply le_trans _ (norm_le_pi_norm w i)
    rw [Int.norm_eq_abs,←Int.cast_abs]
    exact_mod_cast hI
  have hM : max 1 (columnMass (freeColumnNumerator w))≤(N:ℝ)*‖w‖ :=
    max_le (one_le_mul_of_one_le_of_one_le hNr hW) (free_column_mass_le_card_mul_norm w)
  have hlog := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hM
  rw [Real.log_mul (ne_of_gt (zero_lt_one.trans_le hNr)) (ne_of_gt (zero_lt_one.trans_le hW))] at hlog
  have hCard : N≤(A+1)*(B+1) := by
    unfold N
    rw [numerator_column_count g A B hA hB]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hCardR : (N:ℝ)≤((A:ℝ)+1)*((B:ℝ)+1) := by exact_mod_cast hCard
  have hR := Real.log_le_log (zero_lt_one.trans_le hNr) hCardR
  rw [Real.log_mul (by positivity) (by positivity)] at hR
  have ha := Real.log_le_sub_one_of_pos (show 0<(A:ℝ)+1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0<(B:ℝ)+1 by positivity)
  linarith only [hlog,hR,ha,hb]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem weighted_roth_total_cost (g : ℕ) (W D Cv : ℝ) (hW : 1≤W) (hD : 1≤D) :
    ∃ C : ℝ,0≤C ∧ ∀ dL dS m iL iS : ℕ,0<dL → dS≤dL → m≤dL →
      2*g≤(dL+m)+1 → 2*g≤(dS+m)+1 →
      ∀ w : NumeratorColumn g (dL+m) (dS+m) → ℤ,w≠0 → Real.log ‖w‖≤Cv*dL →
        Real.log 5/2+Real.log (max 1 (columnMass (freeColumnNumerator w)))+
          ((2*m+5*((dL+m)+(dS+m))+(4*g+2)*(iL+iS):ℕ):ℝ)/2*Real.log W+
          (m:ℝ)*Real.log D≤C*(dL+iL+iS) := by
  let C := Real.log 5/2+4+max 0 Cv+(2*(g:ℝ)+12)*Real.log W+Real.log D
  have ha : 0≤Real.log 5/2 := by positivity
  have hw' : 0≤Real.log W := Real.log_nonneg hW
  have hd' : 0≤Real.log D := Real.log_nonneg hD
  have hcv : 0≤max 0 Cv := le_max_left _ _
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro dL dS m iL iS hdL hdS hm hA hB w hw hlog
  have hL : (1:ℝ)≤dL := by exact_mod_cast hdL
  have hSr : (dS:ℝ)≤dL := by exact_mod_cast hdS
  have hmr : (m:ℝ)≤dL := by exact_mod_cast hm
  have hLm := weighted_roth_log_column_mass_upper w hw hA hB
  push_cast at hLm ⊢
  have hsmall : Real.log (max 1 (columnMass (freeColumnNumerator w)))≤(4+max 0 Cv)*dL := by
    linarith only [hLm,hlog,hSr,hmr,mul_le_mul_of_nonneg_right (le_max_right 0 Cv) (show 0≤(dL:ℝ) by positivity)]
  have hi : 0 ≤ (iL:ℝ)+iS := by positivity
  have hf : ((2:ℝ)*m+5*(dL+m+(dS+m))+(4*g+2)*(iL+iS))/2 ≤
      (2*(g:ℝ)+12)*(dL+iL+iS) := by
    nlinarith only [hSr,hmr,hi,mul_nonneg (show 0≤(g:ℝ) by positivity) (show 0≤(dL:ℝ) by positivity)]
  have hN := mul_le_mul_of_nonneg_right hf hw'
  have hbad := mul_le_mul_of_nonneg_right hmr hd'
  have htot : (dL:ℝ)≤dL+iL+iS := by linarith
  have hconst := mul_le_mul_of_nonneg_left (hL.trans htot) ha
  have hsmall' := mul_le_mul_of_nonneg_left htot (show 0≤4+max 0 Cv by positivity)
  have hbad' := mul_le_mul_of_nonneg_left htot hd'
  dsimp only [C]
  nlinarith only [hsmall,hN,hbad,hconst,hsmall',hbad']
end DotFaltMumford
end

-- FaltWeightedRothKernelMembership
section
open Matrix
open scoped BigOperators
namespace DotFaltActualTensorJet
open DotFaltAuxiliarySection DotFaltActualAntidiagonal DotFaltAffineCatalan DotFaltOverlap DotFaltActualInfinityJet
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 230000 in
theorem weighted_roth_kernel_membership (g A B m : ℕ) (c : ℤ)
    (hc : (c:ℚ)≠0) (w : NumeratorColumn g A B → ℤ) (hw : w≠0)
    (hM : weightedNumeratorMatrix g A B m c *ᵥ w=0) :
    affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m := by
  classical
  obtain ⟨V,_,hV,hK⟩ := actual_lower_of_integer_solution (2*g+1) m c
    leftXPow leftYPow rightXPow rightYPow w hw hM
  let α : actualLowerKernels (2*g+1) m (c:ℚ) leftXPow leftYPow rightXPow rightYPow m := ⟨V,hK⟩
  have h := actual_lower_kernel_global_antidiagonal g m (c:ℚ) hc
    leftXPow leftYPow rightXPow rightYPow α
  dsimp only at h
  let P := DotFaltOverlap.affine g (c:ℚ)
  let L := affinePairLeft g (c:ℚ)
  let R := affinePairRight g (c:ℚ)
  let F := fun j : NumeratorColumn g A B => L (k P (V j)) *
    (L (x P))^(leftXPow j)*(L (y P))^(leftYPow j) *
    (R (x P))^(rightXPow j)*(R (y P))^(rightYPow j)
  have hEq : (∑ j ∈ V.support,F j) = affineColumnNumerator (c:ℚ) w := by
    calc
      _ = ∑ j,F j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hz : V j=0 := Finsupp.notMem_support_iff.mp hj
        simp [F,hz]
      _ = _ := by
        unfold affineColumnNumerator
        dsimp only
        apply Finset.sum_congr rfl
        intro j _
        simp only [F,P,L,R,hV,leftXPow,leftYPow,rightXPow,rightYPow] <;> rfl
  change (∑ j ∈ V.support,F j) ∈ (affineAntidiagonalIdeal g (c:ℚ))^m at h
  rwa [hEq] at h
end DotFaltActualTensorJet
namespace DotFaltChordal
open scoped Padic
open MvPowerSeries DotFaltRothLeadingCoefficient DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection DotFaltIntegralJet
theorem weighted_roth_graph_support {g A B : ℕ}
    (c : ℤ) (hc : c≠0) (w : NumeratorColumn g A B → ℤ) (m : ℕ) (hm : 0<m)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y z t : ℚ) (hxz : x≠z)
    (hy : y^2=x^(2*g+1)+(c:ℚ)) (ht : t^2=z^(2*g+1)+(c:ℚ))
    (J : Fin 2 →₀ ℕ) (P : MvPowerSeries (Fin 2) ℚ)
    (hP : P=rawMixedSeries (2*g+1) ![x,y,z,t] (freeColumnNumerator w))
    (hne : coeff J P≠0) (hmin : ∀ I≤J,I≠J → coeff I P=0) :
    Function.support (finitePadicDistanceLog g x y z t) ⊆
      ↑(fullFiniteSupport (coeff J P) x z (2*(2*(g:ℤ)+1)*c).natAbs) := by
  intro p hp
  by_contra hnot
  apply hp
  by_cases hp' : p.Prime
  · letI : Fact (Nat.Prime p) := ⟨hp'⟩
    have H := rational_full_distance_one_outside c hc w m hm hN x y z t hxz hy ht J P hP hne hmin p hnot
    simp only [finitePadicDistanceLog,dif_pos hp',H,Real.log_one]
  · simp only [finitePadicDistanceLog,dif_neg hp']
end DotFaltChordal
end

-- FaltActualTensorRootGenerators
section
namespace DotFaltActualTensorJet
open DotFaltAffineCatalan DotFaltOverlap DotFaltActualAntidiagonal
open DotFaltAuxiliarySection DotFaltRothActualChart DotFaltRothNormalizedActualRoot
open MvPowerSeries
open scoped TensorProduct
noncomputable def atRationalPoint (g : ℕ) (c a b : ℚ)
    (hab : b^2 = a^(2*g+1)+c) : Chart g c →ₐ[ℚ] ℚ where
  toRingHom := rationalPoint (2*g+1) c a b hab
  commutes' r := by
    change rationalPoint (2*g+1) c a b hab (k (equation (2*g+1) c) r) = r
    exact mapChart_k _ _ _ _ _ r
theorem specializedPair_left (g : ℕ) (c : ℚ) (evL evR : Chart g c →ₐ[ℚ] ℚ)
    (z : Chart g c) :
    specializedPair g c evL evR (affinePairLeft g c z) = specializedFactor g c evL 1 z := by
  change specializedPair g c evL evR (z ⊗ₜ[ℚ] (1 : Chart g c)) = _
  have H := liftQ_tmul (A := Chart g c) (B := Chart g c)
    (specializedFactor g c evL 1) (specializedFactor g c evR 0) z 1
  exact H.trans (by rw [map_one,mul_one])
theorem specializedPair_right (g : ℕ) (c : ℚ) (evL evR : Chart g c →ₐ[ℚ] ℚ)
    (z : Chart g c) :
    specializedPair g c evL evR (affinePairRight g c z) = specializedFactor g c evR 0 z := by
  change specializedPair g c evL evR ((1 : Chart g c) ⊗ₜ[ℚ] z) = _
  have H := liftQ_tmul (A := Chart g c) (B := Chart g c)
    (specializedFactor g c evL 1) (specializedFactor g c evR 0) 1 z
  exact H.trans (by rw [map_one,one_mul])
theorem specializedFactor_x (g : ℕ) (c a b : ℚ) (hab : b^2 = a^(2*g+1)+c) (i : Fin 2) :
    specializedFactor g c (atRationalPoint g c a b hab) i (x (equation (2*g+1) c)) =
      C a+C (4*b^2)*X i := by
  change pointJetMap hab i (chartHom (2*g+1) c (x (equation (2*g+1) c))) = _
  rw [chartHom,mapChart_x]
  have h4 : rationalPoint (2*g+1) c a b hab (4 : Chart g c) = (4 : ℚ) :=
    map_ofNat (rationalPoint (2*g+1) c a b hab) 4
  have hx0 : rationalPoint (2*g+1) c a b hab (x (equation (2*g+1) c)) = a :=
    mapChart_x _ _ _ _ _
  have hy0 : rationalPoint (2*g+1) c a b hab (y (equation (2*g+1) c)) = b :=
    mapChart_y _ _ _ _ _
  simp only [xJet,map_add,map_mul,pointJetMap_C,pointJetMap_X,map_pow,hx0,hy0,h4]
theorem specializedFactor_y (g : ℕ) (c a b : ℚ) (hab : b^2 = a^(2*g+1)+c) (i : Fin 2) :
    specializedFactor g c (atRationalPoint g c a b hab) i (y (equation (2*g+1) c)) =
      pointJetMap hab i (yJet (2*g+1) c) := by
  change pointJetMap hab i (chartHom (2*g+1) c (y (equation (2*g+1) c))) = _
  rw [chartHom,mapChart_y]
theorem eval_int_at_scaled_X (a r : Fin 2 → ℚ) :
    MvPolynomial.eval₂Hom (Int.castRingHom (MvPowerSeries (Fin 2) ℚ))
      (fun i => C (a i)+C (r i)*X i) =
    ((rescale r).comp (translated a)).comp (MvPolynomial.map (Int.castRingHom ℚ)) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [MvPolynomial.eval₂Hom_C,RingHom.comp_apply,MvPolynomial.map_C,
      translated_C,DotFaltRothNormalizedActualRoot.rescale_C]
    exact (map_intCast (C : ℚ →+* MvPowerSeries (Fin 2) ℚ) z).symm
  · intro i
    simp only [MvPolynomial.eval₂Hom_X',RingHom.comp_apply,MvPolynomial.map_X,
      translated_X,map_add,DotFaltRothNormalizedActualRoot.rescale_C,
      DotFaltRothNormalizedActualRoot.rescale_X]
end DotFaltActualTensorJet
end

-- FaltActualColumnRothDerivative
section
namespace DotFaltActualTensorJet
open DotFaltAffineCatalan DotFaltOverlap DotFaltActualAntidiagonal
open DotFaltAuxiliarySection DotFaltRothActualChart DotFaltRothNormalizedActualRoot
open DotFaltReducedNorm DotFaltRothLeadingCoefficient MvPowerSeries
open scoped TensorProduct
theorem actual_column_nonzero_mixed_jet {g A B : ℕ} (c : ℤ)
    (w : NumeratorColumn g A B → ℤ)
    (a : Fin 2 → ℚ) (bL bS : ℚ) (hbL : bL ≠ 0) (hbS : bS ≠ 0)
    (hL : bL^2 = a 1^(2*g+1)+(c:ℚ)) (hS : bS^2 = a 0^(2*g+1)+(c:ℚ))
    (U V : MvPowerSeries (Fin 2) ℚ)
    (hU : U^2 = translated a (MvPolynomial.X 1^(2*g+1)+MvPolynomial.C (c:ℚ)))
    (hV : V^2 = translated a (MvPolynomial.X 0^(2*g+1)+MvPolynomial.C (c:ℚ)))
    (hUc : constantCoeff U = bL) (hVc : constantCoeff V = bS)
    (J : Fin 2 →₀ ℕ) :
    let F := (translated a).comp (MvPolynomial.map (Int.castRingHom ℚ))
    coeff J (F (intNumeratorComponent w 0 0) + F (intNumeratorComponent w 1 0)*U +
      F (intNumeratorComponent w 0 1)*V + F (intNumeratorComponent w 1 1)*U*V) ≠ 0 →
    let evL := atRationalPoint g c (a 1) bL hL
    let evR := atRationalPoint g c (a 0) bS hS
    let N := affineColumnNumerator (c:ℚ) w
    ∃ I ≤ J, rationalPairEvaluation g c evL evR (PowerSeries.coeff (I 0) (rightJet g c
      (PowerSeries.coeff (I 1) (leftJet g c N)))) ≠ 0 ∧
      ∀ K ≤ I, K ≠ I → coeff K (specializedPair g c evL evR N) = 0 := by
  intro F hJ evL evR N
  let r : Fin 2 → ℚ := ![4*bS^2,4*bL^2]
  let ρ := rescale r
  let P := equation (2*g+1) (c:ℚ)
  let E := specializedPair g c evL evR
  let l := affinePairLeft g c
  let s := affinePairRight g c
  have hxL : E (l (x P)) = C (a 1)+C (r 1)*X 1 := by
    rw [specializedPair_left]
    exact specializedFactor_x g c (a 1) bL hL 1
  have hxS : E (s (x P)) = C (a 0)+C (r 0)*X 0 := by
    rw [specializedPair_right]
    exact specializedFactor_x g c (a 0) bS hS 0
  have hyL : E (l (y P)) = ρ U := by
    rw [specializedPair_left]
    exact (specializedFactor_y g c (a 1) bL hL 1).trans
      (rescale_root_eq_point_chart (2*g+1) c a 1 bL hbL hL r rfl U hU hUc).symm
  have hyS : E (s (y P)) = ρ V := by
    rw [specializedPair_right]
    exact (specializedFactor_y g c (a 0) bS hS 0).trans
      (rescale_root_eq_point_chart (2*g+1) c a 0 bS hbS hS r rfl V hV hVc).symm
  have hx : (![E (s (x P)), E (l (x P))] : Fin 2 → MvPowerSeries (Fin 2) ℚ) =
      (fun i => C (a i)+C (r i)*X i) := by
    funext i
    fin_cases i
    · exact hxS
    · exact hxL
  let S := F (intNumeratorComponent w 0 0)+F (intNumeratorComponent w 1 0)*U+
      F (intNumeratorComponent w 0 1)*V+F (intNumeratorComponent w 1 1)*U*V
  have hN : E N = ρ S := by
    have H := affineColumnNumerator_map (c:ℚ) w E.toRingHom
    let B₀ := MvPolynomial.eval₂Hom (Int.castRingHom (MvPowerSeries (Fin 2) ℚ))
      (![E (s (x P)), E (l (x P))] : Fin 2 → MvPowerSeries (Fin 2) ℚ)
    change E N = B₀ (intNumeratorComponent w 0 0) + B₀ (intNumeratorComponent w 1 0)*E (l (y P)) +
      B₀ (intNumeratorComponent w 0 1)*E (s (y P)) +
      B₀ (intNumeratorComponent w 1 1)*E (l (y P))*E (s (y P)) at H
    have hB : B₀ = ρ.comp F := by
      dsimp only [B₀]
      rw [hx, eval_int_at_scaled_X]
      rfl
    rw [H,hB,hyL,hyS]
    simp only [S,RingHom.comp_apply,map_add,map_mul]
  have hJ' : coeff J (E N) ≠ 0 := by
    rw [hN]
    exact normalized_taylor_nonzero hbL hbS hJ
  obtain ⟨I,hIJ,hIN,hmin⟩ := exists_rectangular_minimal (E N) J hJ'
  refine ⟨I,hIJ,?_,hmin⟩
  rw [eval_mixed_eq_specialized_coeff]
  have H : Finsupp.single (1 : Fin 2) (I 1)+Finsupp.single 0 (I 0) = I := by
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp
  rw [H]
  exact hIN
end DotFaltActualTensorJet
end

-- FaltActualRothWitnessIndexBridge
section
namespace DotFaltActualTensorJet
open DotFaltAffineCatalan DotFaltOverlap DotFaltActualAntidiagonal
open DotFaltAuxiliarySection DotFaltRothActualChart DotFaltRothNormalizedActualRoot
open DotFaltReducedNorm DotFaltRothLeadingCoefficient DotFaltIntegralJet MvPowerSeries
open scoped TensorProduct
theorem raw_mixed_rational_specialized_swap {g A B : ℕ} (c : ℤ)
    (w : NumeratorColumn g A B → ℤ) (xL yL xR yR : ℚ)
    (hL : yL^2=xL^(2*g+1)+(c:ℚ)) (hR : yR^2=xR^(2*g+1)+(c:ℚ))
    (I : Fin 2 →₀ ℕ) :
    let evL := atRationalPoint g c xL yL hL
    let evR := atRationalPoint g c xR yR hR
    coeff (pairIndex (I 1) (I 0))
      (rawMixedSeries (2*g+1) ![xL,yL,xR,yR] (freeColumnNumerator w)) =
    coeff I (specializedPair g c evL evR (affineColumnNumerator (c:ℚ) w)) := by
  intro evL evR
  let ev := rationalPairEvaluation g c evL evR
  have hleft (a : Chart g c) : ev (affinePairLeft g c a)=evL a := by
    change liftQ evL evR (a ⊗ₜ[ℚ] (1:Chart g c))=_
    rw [liftQ_tmul,map_one,mul_one]
  have hright (a : Chart g c) : ev (affinePairRight g c a)=evR a := by
    change liftQ evL evR ((1:Chart g c) ⊗ₜ[ℚ] a)=_
    rw [liftQ_tmul,map_one,one_mul]
  have hvars (i : Fin 4) : ev (actualVariables g c i)=(![xL,yL,xR,yR] : Fin 4 → ℚ) i := by
    fin_cases i
    · change ev (affinePairLeft g c (x (equation (2*g+1) (c:ℚ))))=xL
      rw [hleft]
      exact mapChart_x _ _ _ _ (by simpa [equation, Polynomial.eval₂_add, Polynomial.eval₂_pow] using hL)
    · change ev (affinePairLeft g c (y (equation (2*g+1) (c:ℚ))))=yL
      rw [hleft]
      exact mapChart_y _ _ _ _ (by simpa [equation, Polynomial.eval₂_add, Polynomial.eval₂_pow] using hL)
    · change ev (affinePairRight g c (x (equation (2*g+1) (c:ℚ))))=xR
      rw [hright]
      exact mapChart_x _ _ _ _ (by simpa [equation, Polynomial.eval₂_add, Polynomial.eval₂_pow] using hR)
    · change ev (affinePairRight g c (y (equation (2*g+1) (c:ℚ))))=yR
      rw [hright]
      exact mapChart_y _ _ _ _ (by simpa [equation, Polynomial.eval₂_add, Polynomial.eval₂_pow] using hR)
  have hEval : ev.toRingHom.comp (evalFour (actualVariables g c)) =
      evalFour (![xL,yL,xR,yR] : Fin 4 → ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalFour,RingHom.comp_apply]
    · intro i
      simp only [evalFour,RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
      exact hvars i
  rw [coeff_rawMixedSeries]
  rw [← DFunLike.congr_fun hEval (freeMixed (2*g+1) (I 1) (I 0) (freeColumnNumerator w))]
  change ev (evalFour (actualVariables g c)
    (freeMixed (2*g+1) (I 1) (I 0) (freeColumnNumerator w)))=_
  rw [eval_freeColumnMixed,eval_mixed_eq_specialized_coeff]
  rw [add_comm]
  exact congrArg (fun k => coeff k (specializedPair g c evL evR (affineColumnNumerator (c:ℚ) w)))
    (pairIndex_eta I)
theorem actual_branch_raw_mixed_index {g A B : ℕ} (c : ℤ)
    (w : NumeratorColumn g A B → ℤ)
    (a : Fin 2 → ℚ) (bL bS : ℚ) (hbL : bL≠0) (hbS : bS≠0)
    (hL : bL^2=a 1^(2*g+1)+(c:ℚ)) (hS : bS^2=a 0^(2*g+1)+(c:ℚ))
    (U V : MvPowerSeries (Fin 2) ℚ)
    (hU : U^2=translated a (MvPolynomial.X 1^(2*g+1)+MvPolynomial.C (c:ℚ)))
    (hV : V^2=translated a (MvPolynomial.X 0^(2*g+1)+MvPolynomial.C (c:ℚ)))
    (hUc : constantCoeff U=bL) (hVc : constantCoeff V=bS)
    (J : Fin 2 →₀ ℕ)
    (hJ : let F := (translated a).comp (MvPolynomial.map (Int.castRingHom ℚ))
      coeff J (F (intNumeratorComponent w 0 0)+F (intNumeratorComponent w 1 0)*U+
        F (intNumeratorComponent w 0 1)*V+F (intNumeratorComponent w 1 1)*U*V)≠0) :
    let P := rawMixedSeries (2*g+1) ![a 1,bL,a 0,bS] (freeColumnNumerator w)
    ∃ K : Fin 2 →₀ ℕ, K 0≤J 1 ∧ K 1≤J 0 ∧ coeff K P≠0 ∧
      ∀ L≤K,L≠K → coeff L P=0 := by
  intro P
  obtain ⟨I,hIJ,hI,hmin⟩ := actual_column_nonzero_mixed_jet c w a bL bS hbL hbS
    hL hS U V hU hV hUc hVc J hJ
  let evL := atRationalPoint g c (a 1) bL hL
  let evR := atRationalPoint g c (a 0) bS hS
  let N := affineColumnNumerator (c:ℚ) w
  let K := pairIndex (I 1) (I 0)
  have hI' : coeff I (specializedPair g c evL evR N)≠0 := by
    change rationalPairEvaluation g c evL evR
      (PowerSeries.coeff (I 0) (rightJet g c
        (PowerSeries.coeff (I 1) (leftJet g c N))))≠0 at hI
    rw [eval_mixed_eq_specialized_coeff] at hI
    have hidx : Finsupp.single (1 : Fin 2) (I 1)+Finsupp.single 0 (I 0)=I := by
      ext i
      fin_cases i <;> simp
    rwa [hidx] at hI
  refine ⟨K,?_,?_,?_,?_⟩
  · simpa only [K,pairIndex_zero] using hIJ 1
  · simpa only [K,pairIndex_one] using hIJ 0
  · change coeff (pairIndex (I 1) (I 0)) P≠0
    dsimp only [P]
    rw [raw_mixed_rational_specialized_swap c w (a 1) bL (a 0) bS hL hS I]
    exact hI'
  · intro L hLK hLne
    let T := pairIndex (L 1) (L 0)
    have hTI : T≤I := by
      intro i
      fin_cases i
      · change T 0≤I 0
        simpa only [T,K,pairIndex_one,pairIndex_zero] using hLK 1
      · change T 1≤I 1
        simpa only [T,K,pairIndex_zero,pairIndex_one] using hLK 0
    have hTne : T≠I := by
      intro he
      apply hLne
      ext i
      fin_cases i
      · change L 0=K 0
        simpa only [T,K,pairIndex_one,pairIndex_zero] using congrArg (fun M : Fin 2 →₀ ℕ => M 1) he
      · change L 1=K 1
        simpa only [T,K,pairIndex_one,pairIndex_zero] using congrArg (fun M : Fin 2 →₀ ℕ => M 0) he
    have he : pairIndex (T 1) (T 0)=L := by simp only [T,pairIndex_one,pairIndex_zero,pairIndex_eta]
    rw [←he]
    dsimp only [P]
    rw [raw_mixed_rational_specialized_swap c w (a 1) bL (a 0) bS hL hS T]
    exact hmin T hTI hTne
end DotFaltActualTensorJet
end

-- FaltActualRationalFarShellAngle
section
open MvPolynomial Matrix
open scoped BigOperators Padic
namespace DotFaltMumford
open DotFaltActualTensorJet DotFaltChordal DotFaltChosenRoth DotFaltAuxiliarySection
open DotFaltReducedNormScalar DotFaltIntegralJet DotFaltRothLeadingCoefficient DotFaltArchRootMass
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem actual_point_same_abscissa_norm (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ)
    (p q : (ActualRationalCurvePoints g c)) (h : p.val.1=q.val.1) :
    b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)=b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q) := by
  have hp : p.val.2^2=p.val.1^(2*g+1)+(c:ℚ) := p.property
  have hq : q.val.2^2=q.val.1^(2*g+1)+(c:ℚ) := q.property
  have he : p.val.2^2=q.val.2^2 := by rw [hp,hq,h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hY|hY
  · have hh : p=q := Subtype.ext (Prod.ext h hY)
    rw [hh]
  · have hr : actualRationalReflectPoint g c p=q := Subtype.ext (Prod.ext h (by change -p.val.2=q.val.2; linarith only [hY]))
    rw [←hr,actual_rational_reflected_point_class]
    simp only [map_neg,AddMonoidHom.neg_apply,neg_neg]
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem actual_rational_far_shell_angle (hg : 2≤g) (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ)
    (hPSD : ∀ x,0≤b x x) (hM : ModelsActualRawPairing g c (-b)) :
    ∃ γ : ℝ,1<γ ∧ ∀ (p q : (ActualRationalCurvePoints g c)),p.val.2≠0 → q.val.2≠0 →
      actualRationalReflectPoint g c p≠q →
      let a := Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))
      let t := Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q))
      γ≤a → γ*a≤t → b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q)≤(3/4:ℝ)*a*t := by
  have hg₀ : 0<g := by omega
  have hgR : 0<(g:ℝ) := by exact_mod_cast hg₀
  have hc : c≠0 := by exact_mod_cast (Fact.out : (c:ℚ)≠0)
  obtain ⟨base,Kx,_,hbase,hKx,_,hNumeric⟩ :=
    rational_roth_numeric_height_comparisons g c hg b hPSD hM
  obtain ⟨Kp,hKp,hPair⟩ := modeled_rational_roth_distance_close g c hg₀ b hM
  obtain ⟨W,hW,hProd⟩ := rational_quantitative_full_coefficient_product hg₀ c hc
  let D := (2*(2*(g:ℤ)+1)*c).natAbs
  have hD : 1≤D := by
    unfold D
    exact Int.natAbs_pos.mpr (mul_ne_zero (by positivity) hc)
  let Cv := chosenJetVectorLogConstant g 400 399 c
  obtain ⟨K₀,hK₀,hCost⟩ := weighted_roth_total_cost g W D Cv hW (by exact_mod_cast hD)
  let C₁ := Kx/2+Kp
  let C₄ := 2*(g:ℝ)*(1/(g:ℝ)+Kx)
  let f : MvPolynomial (Fin 2) ℤ := X 1^(2*g+1)+C c
  let h : MvPolynomial (Fin 2) ℤ := X 0^(2*g+1)+C c
  let H := reducedRothHeightConstant f h Cv
  obtain ⟨ε,γ,hε,hγ,hγB,hThr⟩ :=
    exists_uniform_roth_angle_threshold g base C₁ C₄ K₀ H hgR hbase
      (by dsimp [C₁]; positivity) (by dsimp [C₄]; positivity) hK₀
  refine ⟨γ,hγ,?_⟩
  intro p q hp hq hne
  let a := Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))
  let t := Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q))
  change γ≤a → γ*a≤t → _
  intro ha ht
  have ha₁ : 1≤a := hγ.le.trans ha
  have ha₀ : 0<a := zero_lt_one.trans_le ha₁
  have hat : a≤t := (le_mul_of_one_le_left ha₀.le hγ.le).trans ht
  have ht₀ : 0<t := ha₀.trans_le hat
  have hB : base*a≤t := (mul_le_mul_of_nonneg_right hγB ha₀.le).trans ht
  obtain ⟨hXL,hXS,hXU,hZU,hsep,_⟩ := hNumeric p q hp hq hne (hγB.trans ha) hB
  obtain ⟨S₀,hPa⟩ := hPair p q hp hq hne
  obtain ⟨hSep,hThreshold,hBudget⟩ := hThr a t ha ht
  have hxz : p.val.1≠q.val.1 := by
    intro he
    have hEq : a=t := congrArg Real.sqrt (actual_point_same_abscissa_norm g c b p q he)
    have hh := mul_lt_mul_of_pos_right hγ ha₀
    linarith only [hEq,ht,hh]
  obtain ⟨u,v,n,hu,hv,hn,hsm,hlg,hdS,hSL,hmL,hA,hB',hbal₁,hbal₂,hBal⟩ :=
    exists_fixed_multiplicity_roth_parameters g hg a t ha₀ ht₀ hsep
  let dL := chosenJetFirst g u 400 n
  let dS := chosenJetSecond g v 400 n
  let m := chosenJetMultiplicity u v 399 n
  have hm : 0<m := by
    have hn₀ : 0<n := hg₀.trans_le hn
    dsimp [m,chosenJetMultiplicity]
    positivity
  let x : Fin 2 → ℚ := ![q.val.1,p.val.1]
  have hpE : p.val.2^2=p.val.1^(2*g+1)+(c:ℚ) := p.property
  have hqE : q.val.2^2=q.val.1^(2*g+1)+(c:ℚ) := q.property
  obtain ⟨w,hw,hwm,hwlog,Q,hQ,hNorm,U,V,hU,hV,hUc,hVc,J,hJ,hJb⟩ :=
    chosen_weighted_vector_has_roth_branch g u v 400 399 n c hc (by omega) hu hv
      (by decide) (by decide) hn hsm hlg x (Ne.symm hxz) p.val.2 q.val.2 hp hq
      hpE.symm hqE.symm a t ε ha₀ ht₀ hε hXL hXS hSep
      hdS hSL hmL hA hB' hbal₁ hbal₂ hThreshold
  have hN := weighted_roth_kernel_membership g (dL+m) (dS+m) m c (Fact.out : (c:ℚ)≠0) w hw hwm
  change U^2=DotFaltRothNormalizedActualRoot.translated x
    (MvPolynomial.map (Int.castRingHom ℚ) (X 1^(2*g+1)+C c)) at hU
  change V^2=DotFaltRothNormalizedActualRoot.translated x
    (MvPolynomial.map (Int.castRingHom ℚ) (X 0^(2*g+1)+C c)) at hV
  simp only [map_add,map_pow,MvPolynomial.map_X,MvPolynomial.map_C,
    Int.coe_castRingHom] at hU hV
  obtain ⟨I,hI₀,hI₁,hIN,hIm⟩ := actual_branch_raw_mixed_index c w x p.val.2 q.val.2 hp hq
    hpE hqE U V (by simpa only [map_add,map_pow] using hU) (by simpa only [map_add,map_pow] using hV) hUc hVc J hJ
  let P := rawMixedSeries (2*g+1) ![p.val.1,p.val.2,q.val.1,q.val.2] (freeColumnNumerator w)
  let S := fullFiniteSupport (MvPowerSeries.coeff I P) p.val.1 q.val.1 D
  have hs : Function.support (finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2)⊆↑S :=
    weighted_roth_graph_support c hc w m hm hN p.val.1 p.val.2 q.val.1 q.val.2 hxz hpE hqE I P rfl hIN hIm
  have hLogSum : (∑ k∈S,finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 k)=
      ∑ k∈S₀∪S,finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 k := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i hi hin
    by_contra hd
    exact hin (hs hd)
  have hΓ := (abs_le.mp (hPa (S₀∪S) Finset.subset_union_left)).1
  rw [←hLogSum] at hΓ
  let E := -(Real.log (realRothProjectiveDistance g (p.val.1:ℝ) (p.val.2:ℝ) (q.val.1:ℝ) (q.val.2:ℝ))+
      ∑ k∈S,finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 k)-
    (Height.logHeight₁ p.val.1+Height.logHeight₁ q.val.1)/2
  have hΓ' : b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q)-Kp≤E := by change -Kp≤E-b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q) at hΓ; linarith only [hΓ]
  have hRaw := hProd (dL+m) (dS+m) w m hN I p.val.1 p.val.2 q.val.1 q.val.2
    hxz hpE hqE P rfl hIN hIm
  dsimp only at hRaw
  have hCost' := hCost dL dS m (I 0) (I 1) (hdS.trans_le hSL) hSL hmL
    (by omega) (by omega) w hw hwlog
  have hRaw' : 0≤K₀*((dL:ℝ)+I 0+I 1)+
      ((dL:ℝ)+4*(g:ℝ)*(I 0))/2*Height.logHeight₁ p.val.1+
      ((dS:ℝ)+4*(g:ℝ)*(I 1))/2*Height.logHeight₁ q.val.1-(m:ℝ)*E := by
    change 0≤Real.log 5/2+Real.log (max 1 (columnMass (freeColumnNumerator w)))+
      ((2*m+5*((dL+m)+(dS+m))+(4*g+2)*(I 0+I 1):ℕ):ℝ)/2*Real.log W+
      ((dL+m+4*g*(I 0):ℕ):ℝ)/2*Height.logHeight₁ p.val.1+
      ((dS+m+4*g*(I 1):ℕ):ℝ)/2*Height.logHeight₁ q.val.1+
      (m:ℝ)*(Real.log D+Real.log (realRothProjectiveDistance g (p.val.1:ℝ) (p.val.2:ℝ) (q.val.1:ℝ) (q.val.2:ℝ))+
        ∑ k∈S,finitePadicDistanceLog g p.val.1 p.val.2 q.val.1 q.val.2 k) at hRaw
    dsimp only [E]
    push_cast at hRaw hCost'
    nlinarith only [hRaw,hCost']
  have hL : (0:ℝ)<(2*dL:ℕ) := by exact_mod_cast (show 0<2*dL from by have := hdS.trans_le hSL; positivity)
  have hS : (0:ℝ)<(2*dS:ℕ) := by exact_mod_cast (show 0<2*dS from by positivity)
  have hIL : (I 0:ℝ)≤(8*ε)*(dL:ℝ) := by
    have hh : (J 1:ℝ)/(2*dL:ℕ)≤4*ε := by
      linarith only [hJb,show 0≤(J 0:ℝ)/(2*dS:ℕ) from div_nonneg (by positivity) hS.le]
    have hn := (div_le_iff₀ hL).mp hh
    have hi : (I 0:ℝ)≤J 1 := by exact_mod_cast hI₀
    push_cast at hn
    nlinarith only [hn,hi]
  have hIS : (I 1:ℝ)≤(8*ε)*(dS:ℝ) := by
    have hh : (J 0:ℝ)/(2*dS:ℕ)≤4*ε := by
      linarith only [hJb,show 0≤(J 1:ℝ)/(2*dL:ℕ) from div_nonneg (by positivity) hL.le]
    have hn := (div_le_iff₀ hS).mp hh
    have hi : (I 1:ℝ)≤J 0 := by exact_mod_cast hI₁
    push_cast at hn
    nlinarith only [hn,hi]
  exact quantitative_product_to_angle hgR ha₁ hat (by positivity) (by positivity)
    (by exact_mod_cast hSL) (by exact_mod_cast hm) (by exact_mod_cast hmL)
    (by positivity) (by positivity) hKx hKp hK₀ (by positivity)
    (show C₁=Kx/2+Kp from rfl) (show C₄=2*(g:ℝ)*(1/(g:ℝ)+Kx) from rfl) rfl
    hIL hIS hXU hZU (by simpa only [dL,dS,m,a,t,mul_assoc] using hBal) hBudget hΓ' hRaw'
end DotFaltMumford
end

-- FaltFixedModeledFarAngleConsumer
section
open Polynomial
open scoped RealInnerProductSpace
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem actual_rational_points_finite_of_fixed_modeled_far_angle (hg : 0<g) (γ : ℝ) (hγ : 1<γ)
    (b : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) →+ ℝ) (hsym : ∀ x y,b x y=b y x) (hPSD : ∀ x,0≤b x x)
    (hN : ∀ a : ℝ,{x : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) | b x x≤a}.Finite)
    (hFar : ∀ p q : (ActualRationalCurvePoints g c),p.val.2≠0 → q.val.2≠0 → actualRationalReflectPoint g c p≠q →
        γ≤Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)) →
        γ*Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))≤Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q)) →
        b ((actualPointAddClass g c) p) ((actualPointAddClass g c) q)≤(3/4:ℝ)*Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p))*Real.sqrt (b ((actualPointAddClass g c) q) ((actualPointAddClass g c) q))) :
    Set.Finite {p : ℚ × ℚ | p.2^2=p.1^(2*g+1)+(c:ℚ)} := by
  letI := actual_affine_class_group_finite_generation g c hg
  obtain ⟨s,f,hf⟩ := FaltTrimPSD.exists_euclidean_of_finite b hsym hPSD
  let Z : Set (ActualRationalCurvePoints g c) := {p | p.val.2≠0}
  let v : (ActualRationalCurvePoints g c) → EuclideanSpace ℝ s := f ∘ (actualPointAddClass g c)
  have hs (p : (ActualRationalCurvePoints g c)) : ‖v p‖=Real.sqrt (b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)) := by
    change ‖f ((actualPointAddClass g c) p)‖=_
    rw [←hf,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have hNZ (a : ℝ) (ha : 0<a) : {p∈Z | ‖v p‖<a}.Finite := by
    have hF : ((actualPointAddClass g c) ⁻¹' {x : (Additive (ClassGroup (CurveAffineIntegers g (c:ℚ)))) | b x x≤a^2}).Finite :=
      (hN _).preimage ((actual_point_add_class_injective g c hg).injOn)
    apply hF.subset
    intro p hp
    change b ((actualPointAddClass g c) p) ((actualPointAddClass g c) p)≤a^2
    rw [←hf,real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hp.2.le 2
  have hfar (p : (ActualRationalCurvePoints g c)) (hp : p∈Z) (q : (ActualRationalCurvePoints g c)) (hq : q∈Z)
      (ha : γ≤‖v p‖) (hab : γ*‖v p‖≤‖v q‖) :
      ⟪v p,v q⟫≤(3/4:ℝ)*‖v p‖*‖v q‖ := by
    change ⟪f ((actualPointAddClass g c) p),f ((actualPointAddClass g c) q)⟫≤_
    rw [hf,hs,hs]
    by_cases he : actualRationalReflectPoint g c p=q
    · subst q
      rw [actual_rational_reflected_point_class,map_neg]
      exact (neg_nonpos.mpr (hPSD _)).trans (by positivity)
    · rw [hs] at ha
      rw [hs,hs] at hab
      exact hFar p q hp hq he ha hab
  have hZ := DotFaltTrim.finite_of_northcott_far_shell_angle v Z γ hγ hNZ hfar
  have hFull := hZ.union (actual_rational_branch_points_finite g c)
  have huniv : (Set.univ : Set (ActualRationalCurvePoints g c)).Finite := hFull.subset (fun p _ => by
    by_cases he : p.val.2=0
    · exact Or.inr he
    · exact Or.inl he)
  apply (huniv.image Subtype.val).subset
  intro p hp
  exact ⟨⟨p,hp⟩,Set.mem_univ _,rfl⟩
end DotFaltMumford
end

-- FaltRewrite
section
open scoped RealInnerProductSpace
namespace DotFaltRewrite
abbrev Curve (d : ℕ) (c : ℚ) : Set (ℚ × ℚ) := {p | p.2 ^ 2 = p.1 ^ d + c}
theorem finite_of_finite_x (d : ℕ) (c : ℚ) (S : Set (ℚ × ℚ))
    (hS : S ⊆ Curve d c) (hX : (Prod.fst '' S).Finite) : S.Finite := by
  apply Set.Finite.of_finite_fibers Prod.fst hX
  intro x _
  by_cases hex : (S ∩ Prod.fst ⁻¹' {x}).Nonempty
  · obtain ⟨p, hp⟩ := hex
    apply (Set.finite_singleton (x, p.2) |>.insert (x, -p.2)).subset
    intro q hq
    have hpx : p.1 = x := hp.2
    have hqx : q.1 = x := hq.2
    have hpy : p.2 ^ 2 = x ^ d + c := by simpa only [hpx] using (show p.2 ^ 2 = p.1 ^ d + c from hS hp.1)
    have hqy : q.2 ^ 2 = x ^ d + c := by simpa only [hqx] using (show q.2 ^ 2 = q.1 ^ d + c from hS hq.1)
    have hdiff : (q.2 - p.2) * (q.2 + p.2) = 0 := by nlinarith [hqy.trans hpy.symm]
    rcases mul_eq_zero.mp hdiff with h | h
    · have heq : q.2 = p.2 := sub_eq_zero.mp h
      exact Set.mem_insert_of_mem _ (show q = (x, p.2) from Prod.ext hqx heq)
    · apply Set.mem_insert_iff.mpr
      exact Or.inl (Prod.ext hqx (eq_neg_of_add_eq_zero_left h))
  · rw [Set.not_nonempty_iff_eq_empty.mp hex]
    exact Set.finite_empty
theorem finite_of_x_height (d : ℕ) (c : ℚ) (S : Set (ℚ × ℚ))
    (hS : S ⊆ Curve d c) (B : ℝ)
    (hB : ∀ p ∈ S, Height.logHeight₁ p.1 ≤ B) : S.Finite := by
  apply finite_of_finite_x d c S hS
  exact (NumberField.finite_setOfPred_logHeight₁_le ℚ B).subset
    (by rintro _ ⟨p, hp, rfl⟩; exact hB p hp)
theorem finite_of_divisor {d m : ℕ} (c : ℚ) (h : m ∣ d) (hd : Odd d)
    (hm : (Curve m c).Finite) : (Curve d c).Finite := by
  obtain ⟨k, hk⟩ := h
  have hkOdd : Odd k := (Nat.odd_mul.mp (hk ▸ hd)).2
  let f : ℚ × ℚ → ℚ × ℚ := fun p => (p.1 ^ k, p.2)
  have hi : Function.Injective f := by
    intro p q hpq
    have hx : p.1 ^ k = q.1 ^ k := congrArg Prod.fst hpq
    have hh := congrArg (fun z : ℚ × ℚ => z.2) hpq
    have hy : p.2 = q.2 := hh
    exact Prod.ext (hkOdd.pow_injective hx) hy
  apply Set.Finite.of_finite_image _ hi.injOn
  apply hm.subset
  rintro _ ⟨p, hp, rfl⟩
  change p.2 ^ 2 = (p.1 ^ k) ^ m + c
  rw [← pow_mul, mul_comm k m, ← hk]
  exact hp
theorem nine_or_large_prime_dvd (d : ℕ) (hd : 5 ≤ d) (ho : Odd d) :
    9 ∣ d ∨ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hodd : Odd p ∧ Odd k := Nat.odd_mul.mp (hk ▸ ho)
    by_cases hbig : 5 ≤ p
    · exact Or.inr ⟨p, hp, hbig, k, hk⟩
    · have hp2 : 2 ≤ p := hp.two_le
      have hp3 : p = 3 := by rcases hodd.1 with ⟨n, hn⟩; omega
      subst p
      have hkp : 0 < k := by omega
      have hkd : k < d := by omega
      by_cases hkbig : 5 ≤ k
      · rcases ih k hkd hkbig hodd.2 with hnine | ⟨q, hq, hq5, hqk⟩
        · exact Or.inl (hk ▸ dvd_mul_of_dvd_right hnine 3)
        · exact Or.inr ⟨q, hq, hq5, hk ▸ dvd_mul_of_dvd_right hqk 3⟩
      · have hk3 : k = 3 := by rcases hodd.2 with ⟨n, hn⟩; omega
        exact Or.inl (by omega)
theorem reduce_exponents
    (hprime : ∀ d : ℕ, d.Prime → 5 ≤ d → ∀ c : ℚ, c ≠ 0 → (Curve d c).Finite)
    (hnine : ∀ c : ℚ, c ≠ 0 → (Curve 9 c).Finite) :
    ∀ (d : ℕ) (c : ℚ), 5 ≤ d → Odd d → c ≠ 0 → (Curve d c).Finite := by
  intro d c hd ho hc
  rcases nine_or_large_prime_dvd d hd ho with h | ⟨p, hp, h5, hp'⟩
  · exact finite_of_divisor c h ho (hnine c hc)
  · exact finite_of_divisor c hp' ho (hprime p hp h5 c hc)
theorem finite_of_integer_coefficients (d : ℕ) (hd : 0 < d) (c : ℚ) (hc : c ≠ 0)
    (hInt : ∀ C : ℤ, C ≠ 0 → (Curve d (C : ℚ)).Finite) : (Curve d c).Finite := by
  let a : ℚ := c.den
  let C : ℤ := c.num * (c.den : ℤ) ^ (2 * d - 1)
  have ha : a ≠ 0 := by
    change (c.den : ℚ) ≠ 0
    exact_mod_cast c.den_ne_zero
  have hcd : c * a = (c.num : ℚ) := (eq_div_iff ha).mp c.num_div_den.symm
  have hcoef : (C : ℚ) = a ^ (2 * d) * c := by
    change ((c.num * (c.den : ℤ) ^ (2 * d - 1) : ℤ) : ℚ) = _
    push_cast
    change (c.num : ℚ) * a ^ (2 * d - 1) = _
    conv_rhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ]
    rw [mul_assoc, mul_comm a c, hcd, mul_comm]
  have hC : C ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hcoef
    exact mul_ne_zero (pow_ne_zero _ ha) hc hcoef.symm
  let f : ℚ × ℚ → ℚ × ℚ := fun p => (a ^ 2 * p.1, a ^ d * p.2)
  have hi : Function.Injective f := by
    intro p q hpq
    have hx := congrArg (fun z : ℚ × ℚ => z.1) hpq
    have hy := congrArg (fun z : ℚ × ℚ => z.2) hpq
    apply Prod.ext
    · exact mul_left_cancel₀ (pow_ne_zero 2 ha) hx
    · exact mul_left_cancel₀ (pow_ne_zero d ha) hy
  refine Set.Finite.of_finite_image (f := f) ((hInt C hC).subset ?_) hi.injOn
  rintro _ ⟨p, hp, rfl⟩
  change p.2 ^ 2 = p.1 ^ d + c at hp
  change (a ^ d * p.2) ^ 2 = (a ^ 2 * p.1) ^ d + (C : ℚ)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2, hp, hcoef, mul_add]
theorem reduce_integer_exponents
    (hprime : ∀ d : ℕ, d.Prime → 5 ≤ d → ∀ C : ℤ, C ≠ 0 → (Curve d (C : ℚ)).Finite)
    (hnine : ∀ C : ℤ, C ≠ 0 → (Curve 9 (C : ℚ)).Finite) :
    ∀ (d : ℕ) (c : ℚ), 5 ≤ d → Odd d → c ≠ 0 → (Curve d c).Finite := by
  apply reduce_exponents
  · intro d hP hd c hc
    exact finite_of_integer_coefficients d (by omega) c hc (hprime d hP hd)
  · intro c hc
    exact finite_of_integer_coefficients 9 (by omega) c hc hnine
theorem curves_coordinate_height_comparison (d : ℕ) (c : ℚ) (p : ℚ × ℚ)
    (hp : p ∈ Curve d c) :
    |2 * Height.logHeight₁ p.2 - (d : ℝ) * Height.logHeight₁ p.1| ≤
      Height.totalWeight ℚ * Real.log 2 + Height.logHeight₁ c := by
  change p.2 ^ 2 = p.1 ^ d + c at hp
  have hu := Height.logHeight₁_add_le (p.1 ^ d) c
  have hl := Height.logHeight₁_sub_le (p.2 ^ 2) c
  have hsub : p.2 ^ 2 - c = p.1 ^ d := sub_eq_of_eq_add hp
  rw [← hp, Height.logHeight₁_pow, Height.logHeight₁_pow] at hu
  rw [hsub, Height.logHeight₁_pow, Height.logHeight₁_pow] at hl
  norm_num at hu hl
  apply abs_le.mpr
  constructor
  · linarith
  · linarith
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem finite_of_bombieri_x_height (d : ℕ) (c : ℚ) (v : (ℚ × ℚ) → E)
    (A B γ : ℝ) (hA : 0 ≤ A) (hγ : 1 < γ)
    (hheight : ∀ p ∈ Curve d c, Height.logHeight₁ p.1 ≤ A * ‖v p‖ ^ 2 + B)
    (hfar : ∀ p ∈ Curve d c, ∀ q ∈ Curve d c, γ ≤ ‖v p‖ →
      γ * ‖v p‖ ≤ ‖v q‖ → ⟪v p, v q⟫ ≤ (3 / 4 : ℝ) * ‖v p‖ * ‖v q‖) :
    (Curve d c).Finite := by
  apply DotFaltTrim.finite_of_northcott_far_shell_angle v (Curve d c) γ hγ _ hfar
  intro C hC
  refine finite_of_x_height d c {p ∈ Curve d c | ‖v p‖ < C} (fun _ hp => hp.1) (A * C ^ 2 + B) ?_
  intro p hp
  have hpow : ‖v p‖ ^ 2 ≤ C ^ 2 := by
    have hnorm : 0 ≤ ‖v p‖ := norm_nonneg _
    have hlt : ‖v p‖ < C := hp.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (add_nonneg hC.le hnorm)]
  exact (hheight p hp.1).trans (add_le_add_left (mul_le_mul_of_nonneg_left hpow hA) B)
end DotFaltRewrite
end

-- FaltHyperellipticRationalPointsFinite
section
namespace DotFaltMumford
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem finite_integral_hyperelliptic_rational_points (g : ℕ) [Fact (Odd (2*g+1))]
    (c : ℤ) (hc : c≠0) (hg : 2≤g) :
    Set.Finite {p : ℚ × ℚ | p.2^2=p.1^(2*g+1)+(c:ℚ)} := by
  letI : Fact ((c:ℚ)≠0) := ⟨by exact_mod_cast hc⟩
  obtain ⟨b,hSym,hPSD,hMatch,hN⟩ := actual_class_graph_height_northcott g c (by omega)
  obtain ⟨γ,hγ,hFar⟩ := actual_rational_far_shell_angle g c hg b hPSD hMatch
  exact actual_rational_points_finite_of_fixed_modeled_far_angle g c (by omega) γ hγ b hSym hPSD hN hFar
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem hyperelliptic_curve_rational_points_finite (d : ℕ) (c : ℚ)
    (hd : 5≤d) (ho : Odd d) (hc : c≠0) :
    Set.Finite {p : ℚ × ℚ | p.2^2=p.1^d+c} := by
  obtain ⟨g,hg⟩ := ho
  have he : d=2*g+1 := by omega
  have hG : 2≤g := by omega
  rw [he]
  letI : Fact (Odd (2*g+1)) := ⟨⟨g,by omega⟩⟩
  apply DotFaltRewrite.finite_of_integer_coefficients (2*g+1) (by omega) c hc
  intro C hC
  exact finite_integral_hyperelliptic_rational_points g C hC hG
end DotFaltMumford
end
