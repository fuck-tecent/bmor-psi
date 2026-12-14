import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part041
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part036

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen
(614d6d9b1, Apache-2.0).

The combined character error keeps the phases before taking the norm.
The target stays safe in the application of the switched upper bound. -/

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMitsuiUnweightedSector
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1200000 in
noncomputable def switchPrincipalCap (r s : ℝ) (ξ : GZ) (x : ℝ) : ℝ :=
  ((1972/1000:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log (r^2))) *
    (x/(Real.log x)^2)

set_option maxHeartbeats 1200000 in
theorem paperSwitchM_over_G_upper {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ a z : ℝ, a≤1/2000 → paperSwitchThreshold x a-1<z →
        paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤switchPrincipalCap r s ξ x := by
  let P := Real.log (r^2)
  have hP : 0<P := Real.log_pos (by nlinarith)
  let κ := idealDensity r s
  have hκ : 0<κ := switch_idealDensity_pos hn hr1
  let δ : ℝ := 1/10000
  have hδ : 0<δ := by norm_num [δ]
  let c : ℝ := 2497/10000
  have hc : 0<c := by norm_num [c]
  let e : ℝ := 49201/100000
  have he : 0<e := by norm_num [e]
  obtain ⟨A,hA,hBox⟩ := lambda_box_eventually_upper ht hn hr1 (div_pos hδ hP)
  obtain ⟨B,hB,hInv⟩ := paperG_inv_uniform_upper ht hn hr1 hc hδ
  obtain ⟨C,hC,hPair⟩ := paper_lemma_five_tight ht hn hr1
  let D := Real.exp (20000*Real.log 2)
  let X := max B (max C (max (A^3) D))
  refine ⟨X,hB.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x hx a z ha hz
  have hBx : B≤x := (le_max_left _ _).trans hx
  have hCx : C≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hAx : A^3≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hDx : D≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 := hB.trans_le hBx
  have hx0 := zero_lt_one.trans hx1
  let L := Real.log x
  have hL : 0<L := Real.log_pos hx1
  have hξ0 : ξ≠0 := by rintro rfl; simp [σ] at hr
  have hN : normI (prin ξ)≤x := (norm_prin ht hn hr.le hs.le).le
  have hAA : A≤x^(1/3:ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hA) 3) hAx
      (show 0≤(1:ℝ)/3 by norm_num)
    rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans hA)] at h
    norm_num [Real.rpow_one] at h
    exact h
  have hUpper := paperSwitchM_le_pair_sum ht hn hr1 ξ hr hs hx1 hAA
    (fun hW hH harea _=>hBox hW hH harea)
  change paperSwitchM ht hn ξ hr hs≤(1/P+δ/P)*x*paperPairNormSum ξ x at hUpper
  have hM : paperSwitchM ht hn ξ hr hs≤((1+δ)/P)*x*(e/L) := by
    rw [add_div]
    exact hUpper.trans (mul_le_mul_of_nonneg_left (hPair x hCx ξ).le (by positivity))
  have hL0 : 20000*Real.log 2≤L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hDx
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hα : (999/4000:ℝ)≤1/4-a/2 := by linarith
  have hE : 2≤paperSwitchThreshold x a := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),paperSwitchThreshold,Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hα hL.le
    linarith only [h,hL0,h2]
  have hz1 : 1≤z := by linarith
  have hZ : c*L≤Real.log z := by
    have h := paperSwitchThreshold_repair_log hx0 hE hz
    have hh := mul_le_mul_of_nonneg_right hα hL.le
    dsimp [c]
    linarith only [h,hh,hL0]
  have hZ0 : 0<Real.log z := (mul_pos hc hL).trans_le hZ
  have hhInv := hInv x hBx ξ hξ0 hN z hz1 hZ
  let F := paperSwitchSingularFactor ξ
  have hF : 0<F := paperSwitchSingularFactor_pos ξ
  have hInv' : (paperG ξ ⊤ z)⁻¹≤(1+δ)*F/(κ*(c*L)) :=
    hhInv.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hκ (mul_pos hc hL))
      (mul_le_mul_of_nonneg_left hZ hκ.le))
  have hM0 := paperSwitchM_nonneg ht hn ξ hr hs hx1
  have hG0 := paperG_nonneg ξ ⊤ z
  rw [div_eq_mul_inv]
  calc
    _ ≤ ((1+δ)/P*x*(e/L))*((1+δ)*F/(κ*(c*L))) :=
      mul_le_mul hM hInv' (inv_nonneg.mpr hG0) (by positivity)
    _ = (((1+δ)^2*e/c)*F/(κ*P))*(x/L^2) := by ring
    _ ≤ _ := by
      have hh : (1+δ)^2*e/c≤(1972/1000:ℝ) := by norm_num [δ,e,c]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hF.le) (mul_nonneg hκ.le hP.le)) (by positivity)



set_option maxHeartbeats 1200000 in
theorem switched_formula_thirteen_principal_cap {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : RootTwoDot.Safe ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ a z : ℝ, 0≤a → a≤1/2000 → 1≤z → paperSwitchThreshold x a-1<z →
      z≤paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
          paperSigmaFour ht hn ξ hr hs x z := by
  obtain ⟨X,hX,hM⟩ := paperSwitchM_over_G_upper ht hn hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs hSafe x hx a z ha ha' hz₁ hzₗ hzᵤ hzN
  have hx₁ := hX.trans_le hx
  have hz₃ := hzᵤ.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have hz₂ := (paperSwitchThreshold_sq_le_sqrt hx₁.le ha (zero_le_one.trans hz₁) hzᵤ).2
  have hsqrt : Real.sqrt x≤x := Real.sqrt_le_self_iff.mpr (Or.inr hx₁.le)
  have h := switched_paperRho_sigma_three_closed ht hn hr1 ξ hr hs hSafe z hz₁ hzN hx₁ hz₃ (hz₂.trans hsqrt)
  have hMain := hM ξ hr hs hx a z ha' hzₗ
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
      paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 + paperSigmaFour ht hn ξ hr hs x z at h
  change paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤switchPrincipalCap r s ξ x at hMain
  linarith only [h,hMain]

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem switched_formula_thirteen_exact_sigma {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : RootTwoDot.Safe ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ a z : ℝ, 0≤a → a≤1/2000 → 1≤z → paperSwitchThreshold x a-1<z →
      z≤paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
          paperSigmaFourCombined ht hn ξ hr hs x z := by
  obtain ⟨X,hX,hM⟩ := paperSwitchM_over_G_upper ht hn hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs hSafe x hx a z ha ha' hz₁ hzₗ hzᵤ hzN
  have hx₁ := hX.trans_le hx
  have hz₃ := hzᵤ.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have hz₂ := (paperSwitchThreshold_sq_le_sqrt hx₁.le ha (zero_le_one.trans hz₁) hzᵤ).2
  have hsqrt : Real.sqrt x≤x := Real.sqrt_le_self_iff.mpr (Or.inr hx₁.le)
  have h := switched_paperRho_sigma_combined_bound ht hn ξ hr hs hSafe z hz₁ hzN hx₁
  have h₃ := paper_sigma_three_bound ht hn hr1 ξ hr hs hx₁ hz₃ (hz₂.trans hsqrt)
  have hM' := hM ξ hr hs hx a z ha' hzₗ
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
      paperSigmaThree ht hn ξ hr hs x z + paperSigmaFourCombined ht hn ξ hr hs x z at h
  change paperSigmaThree ht hn ξ hr hs x z≤paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 at h₃
  change paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤switchPrincipalCap r s ξ x at hM'
  linarith only [h,h₃,hM']

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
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

def positiveTraceNorm (p : GZ) : Prop := 0<2 * p.re + 2 * p.im ∧ 0<QuadraticAlgebra.norm p

theorem good_box_gives_representation {r s : ℝ} (ht : r+s=2) (hn : r*s= -1)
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
      have hT : ((2 * p.re + 2 * p.im:ℤ):ℝ)=σ r p+σ s p := by
        push_cast; unfold σ; linear_combination -(p.im:ℝ)*ht
      refine ⟨?_,?_⟩
      · exact_mod_cast (show (0:ℝ)<((2 * p.re + 2 * p.im:ℤ):ℝ) by rw [hT]; positivity)
      · exact_mod_cast (show (0:ℝ)<((QuadraticAlgebra.norm p:ℤ):ℝ) by
          rw [σ_norm ht hn]; exact mul_pos h1 h2)
  exact ⟨ξ-β,β,tp _ hpr hps,tp _ hbr hbs,Ideal.isPrime_of_prime hPrime,
    prime_or_two_primes_of_factor_count (prin_ne hb0) hl hu,by ring⟩




theorem direct_count_from_actual_switch {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (_hSafe : RootTwoDot.Safe ξ),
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
  intro ξ hr hs hSafe x z S δ hx a u ha ha' hu hul huu huN
  have hX' := (le_max_left X Y).trans hx
  have hY' := (le_max_right X Y).trans hx
  have hx₁ := hX.trans_le hX'
  have hU := huu.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have h₁ := direct_box_weighted_bound ht hn hr1 ξ hr hs hx₁
  dsimp only at h₁
  rw [small_rows_transpose] at h₁
  have h₂ := triple_rows_le_sigma_one ht hn ξ hr hs (z:=z) hx₁
  have h₃ := hSigma ξ hr hs u hY' hu hU
  have h₄ := hSwitch ξ hr hs hSafe hX' a u ha ha' hu hul huu huN
  have hδ : 0≤δ := by dsimp [δ,paperThirdSlack]; positivity
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0≤1+2*δ by linarith)
  dsimp [x,z,S,δ] at *
  linarith only [h₁,h₂,h₃,h₅]

end RootTwoDot.HinzWeightedFinalBridge

end
