import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part042

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part069.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzDirectErrorsAsymptotic
open Filter Asymptotics HinzVaughan HinzDivisorMoment GoldenTypeI GoldenDirectSieve
open HinzDirectEligibleBox HinzSwitch
open scoped Topology

theorem switch_third_error_tends_zero :
    Tendsto (fun x : ℝ => (Real.log x)^2/x * x^(1-paperThirdSlack x/4)) atTop (𝓝 0) := by
  have hL : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hE := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) (1/4:ℝ) (by norm_num)).comp hL
  refine hE.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hS := Real.sqrt_pos.mpr hl
  have he : x^(1-paperThirdSlack x/4) =
      x * Real.exp (-(1/4:ℝ)*Real.sqrt (Real.log x)) := by
    rw [Real.rpow_sub hx₀,Real.rpow_one,Real.rpow_def_of_pos hx₀]
    unfold paperThirdSlack
    rw [div_eq_mul_inv,←Real.exp_neg]
    congr 2
    field_simp [hS.ne']
    nlinarith [Real.sq_sqrt hl.le]
  change (Real.sqrt (Real.log x))^(4:ℝ)*Real.exp (-(1/4:ℝ)*Real.sqrt (Real.log x)) =
    (Real.log x)^2/x*x^(1-paperThirdSlack x/4)
  rw [he]
  have hn : (Real.sqrt (Real.log x))^(4:ℝ)=(Real.log x)^2 := by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    nlinarith [congrArg (fun u:ℝ=> u^2) (Real.sq_sqrt hl.le)]
  rw [hn]
  field_simp

theorem log_pow_mul_x_rpow_tends_zero (k : ℕ) {a : ℝ} (ha : a<1) :
    Tendsto (fun x : ℝ => (1+Real.log x)^k/x * x^a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (1-a) (sub_pos.mpr ha)).comp
    (show Tendsto (fun x : ℝ => 1+Real.log x) atTop atTop from tendsto_const_nhds.add_atTop Real.tendsto_log_atTop)
  have h' := h.const_mul (Real.exp (1-a))
  simp only [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx₀ := zero_lt_one.trans hx
  change Real.exp (1-a)*((1+Real.log x)^((k:ℕ):ℝ)*Real.exp (-(1-a)*(1+Real.log x))) =
    (1+Real.log x)^k/x*x^a
  rw [Real.rpow_natCast,show (1+Real.log x)^k/x*x^a=(1+Real.log x)^k*(x^a/x^((1:ℝ))) by rw [Real.rpow_one]; ring,
    ←Real.rpow_sub hx₀,Real.rpow_def_of_pos hx₀]
  rw [show Real.exp (1-a)*((1+Real.log x)^k*Real.exp (-(1-a)*(1+Real.log x))) =
    (1+Real.log x)^k*(Real.exp (1-a)*Real.exp (-(1-a)*(1+Real.log x))) by ring,←Real.exp_add]
  congr 2
  ring

end Zsqrt3Chen.HinzDirectErrorsAsymptotic

end

section
namespace Zsqrt3Chen.HinzPrimitivePrimeConditional
open HinzHighConductor HinzVaughan HinzDivisorMoment HinzHighPrimeMean HinzScalarPrimeInputs GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators


theorem all_primitive_prime_mean (sw : NonprincipalPrimeSW) (A : ℕ) :
    ∃ C X₀ : ℝ, 0< C ∧ 1≤ X₀ ∧
    ∀ {r s W H Q : ℝ} (tr : r+s=6) (nm : r*s= -2), 3<r →
    ∀ (hw : 0< W) (hh : 0< H), X₀≤ W*H → 2≤1+Real.log (W*H) → 1≤ Q →
      Q≤ Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37) →
    ∀ (D : Finset GI), (∀ d∈D,d≠0 ∧ 1< normI (prin d) ∧ normI (prin d)≤ Q) →
      (D:Set GI).InjOn prin → ∀ (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ)),
      (∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ) →
      (∑ d∈D,(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)) ≤
      C*(W*H)/(1+Real.log (W*H))^A := by
  let T:=A+8
  obtain ⟨K,X₀,hK,hX₀,hsw⟩:=sw T (A+T)
  let HC:=highConstant A+16*c₀
  refine ⟨4*K+|HC|,X₀,by positivity,hX₀,?_⟩
  intro r s W H Q tr nm hr hw hh hx hL hQ hQ' D hd hi J hJ
  let x:=W*H
  let L:=1+Real.log x
  let small (d : GI):=normI (prin d)<2*L^(A+7)
  let S:=D.filter small
  let B:=D.filter (fun d=>¬small d)
  let f (d : GI):=(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)
  have hl : 1≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  have hx1 : 1≤ x := hX₀.trans hx
  have hpow : 2*L^(A+7)≤ L^T := by
    have h:=mul_le_mul_of_nonneg_right hL (pow_nonneg hp.le (A+7))
    change _≤ L^(A+7+1)
    rw [pow_succ L (A+7),mul_comm (L^(A+7)) L]; exact h
  have P {d} (hm : d∈S) : d∈D ∧ normI (prin d)≤ L^T :=
    ⟨(Finset.mem_filter.mp hm).1,le_trans (le_of_lt (Finset.mem_filter.mp hm).2) hpow⟩
  have hmax (d) (hm : d∈S) (χ) (hχ : χ∈J d) : pmax tr nm hw hh χ≤ K*x/L^(A+T) := by
    apply ciSup_le; intro z
    have hpr:=hJ d (P hm).1 χ hχ
    have hne : χ≠1 := by
      intro he
      have hd' : prin d=⊤:= (HinzConductorCases.primitive_principal_iff_top hpr).mp he
      have htop : normI (prin d)=1 := by simp [hd',normI]
      have ht:=(hd d (P hm).1).2.1; linarith
    exact hsw tr nm hr hw hh hx (prin d) χ (prin_ne (hd d (P hm).1).1) (hd d (P hm).1).2.1 (P hm).2 hne hpr z
  have hsingle (d) (hm : d∈S) : f d ≤ K*x/L^(A+T) :=
    mean_bounded (hd d (P hm).1).1 _ _ (by have hx':=zero_lt_one.trans_le hx1; positivity) (hmax d hm)
  have hsCard:=(count_moduli tr nm hr (pow_pos hp T) S (fun d hm=>⟨(hd d (P hm).1).1,(P hm).2⟩)
    (hi.mono (Finset.filter_subset _ _)))
  have hsCard' : (S.card:ℝ) ≤ 4*L^T := hsCard.trans (by linarith [one_le_pow₀ (n:=T) hl])
  have hsMean : ∑ d∈S,f d ≤ 4*K*x/L^A := by
    calc
      _ ≤ ∑ _d∈S,K*x/L^(A+T) := Finset.sum_le_sum hsingle
      _ = (S.card:ℝ)*(K*x/L^(A+T)) := by simp
      _ ≤ 4*L^T*(K*x/L^(A+T)) := mul_le_mul_of_nonneg_right hsCard' (by have hx':=zero_lt_one.trans_le hx1; positivity)
      _ = _ := by rw [pow_add]; field_simp [hp.ne']; ring
  have hbMean : ∑ d∈B,f d ≤ HC*x/L^A := by
    apply high_prime_mean tr nm hr hw hh hx1 hL hQ A hQ' B
    · intro d hm; obtain ⟨hd',hlow⟩:=Finset.mem_filter.mp hm
      exact ⟨(hd d hd').1,le_of_not_gt hlow,(hd d hd').2.2⟩
    · exact hi.mono (Finset.filter_subset _ _)
    · exact fun d hm=> hJ d (Finset.mem_filter.mp hm).1
  change ∑ d∈D,f d ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not D small]
  calc
    _ ≤ 4*K*x/L^A + HC*x/L^A := add_le_add hsMean hbMean
    _ ≤ 4*K*x/L^A + |HC| *x/L^A := add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans hx1)) (pow_nonneg hp.le _))
    _ = _ := by dsimp [x,L]; ring
end Zsqrt3Chen.HinzPrimitivePrimeConditional

end

section
namespace Zsqrt3Chen.HinzConductorGrouping
open HinzConductorMultiplicity HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzFiniteConductor
open HinzConductorCases GoldenDirectSieve GoldenTypeI
open scoped Classical BigOperators

abbrev Id:=Ideal GI
abbrev Ch (d : Id):=MulChar (GI ⧸ d) ℂ
noncomputable def prim (d : Id) : Finset (Ch d) := if h : d≠⊥ then by
  let : Finite (GI ⧸ d):=Ring.HasFiniteQuotients.finiteQuotient h
  let : Fintype (Ch d):=Fintype.ofFinite _
  exact Finset.univ.filter GoldenGauss.PrimitiveOnCongruenceKernels
  else ∅
theorem mem_prim {d : Id} (hd : d≠⊥) (c : Ch d) :
    c∈prim d ↔ GoldenGauss.PrimitiveOnCongruenceKernels c := by
  unfold prim; simp [hd]

theorem norm_gt_one {d : Id} (h0 : d≠⊥) (h1 : d≠⊤) : 1< normI d := by
  have h0' := Ideal.absNorm_eq_zero_iff.not.mpr h0
  have h1' := Ideal.absNorm_eq_one_iff.not.mpr h1
  simp only [normI,←Ideal.absNorm_eq_natCard]
  exact_mod_cast (show 1< Ideal.absNorm d by omega)

noncomputable def conductors (Q : ℝ) := (bounded Q).filter (fun d=>1< normI d)

theorem nat_mean_bounded (q : Id) (hq : q≠⊥) (J : Finset (Ch q)) {e : ℝ} (he : 0≤ e) :
    (∑ _χ∈J,e)/(phi q:ℝ)≤ e := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (Ch q) := Fintype.ofFinite _
  have hcard : J.card≤ phi q := by
    unfold phi; rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact Finset.card_le_univ J
  apply (div_le_iff₀ (by exact_mod_cast phi_pos hq)).mpr
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) he).trans_eq (mul_comm _ _)

theorem induction_injective {q : Id} {c c' : Ch q} {a b : (d : Id) × Ch d}
    (ha : q≤ a.1) (hb : q≤ b.1) (hca : Induces ha c a.2) (hcb : Induces hb c' b.2)
    (he : a=b) : c=c' := by
  subst b; exact induced_unique ha hca hcb


theorem row {q : Id} (hq : q≠⊥) {Q : ℝ} (hQ : 0≤ Q) (hqQ : normI q≤ Q)
    (J : Finset (Ch q)) (hJ : ∀ c∈J,c≠1) (f : Ch q→ℝ)
    (g : ∀ d:Id,Ch d→ℝ) (hg : ∀ d ψ,0≤ g d ψ) {e : ℝ} (he : 0≤ e)
    (hcomp : ∀ c∈J,∀ (d : Id) (h : q≤ d) (ψ : Ch d), Induces h c ψ →
      GoldenGauss.PrimitiveOnCongruenceKernels ψ → f c≤ g d ψ+e) :
    (∑ c∈J,f c)/(phi q:ℝ) ≤
      (∑ d∈conductors Q with d∣q,∑ ψ∈prim d,g d ψ)/(phi q:ℝ)+e := by
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
  choose D H C Hc Hp using exists_primitive_inducing q
  let F (c : Ch q) : (d : Id) × Ch d := ⟨D c,C c⟩
  let S:=(conductors Q).filter (·∣q)
  let T:=S.sigma prim
  let G (p : (d : Id) × Ch d):=g p.1 p.2
  have hsub : J.image F⊆T := by
    intro p hp; obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hp
    have hd0 : D c≠⊥ := by rintro h; exact hq (le_bot_iff.mp (h ▸ H c))
    have hd1 : D c≠⊤ := fun h=> hJ c hc ((induces_principal_iff (H c) (Hc c)).mpr
        ((primitive_principal_iff_top (Hp c)).mpr h))
    have hdv : D c∣q := Ideal.dvd_iff_le.mpr (H c)
    have hmem : D c∈conductors Q := Finset.mem_filter.mpr ⟨(mem_bounded hQ).mpr
      ⟨hd0,(normI_le_of_dvd hq hdv).trans hqQ⟩,norm_gt_one hd0 hd1⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hmem,hdv⟩,(mem_prim hd0 _).mpr (Hp c)⟩
  have hinj : Set.InjOn F J := fun a _ b _ hh=> induction_injective (a:=F a) (b:=F b) (H a) (H b) (Hc a) (Hc b) hh
  have hsum : ∑ c∈J,G (F c) ≤ ∑ d∈S,∑ ψ∈prim d,g d ψ := by
    rw [←Finset.sum_image hinj]; calc
      _ ≤ ∑ p∈T,G p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=> hg _ _)
      _ = _ := Finset.sum_sigma S prim G
  have hbound : ∑ c∈J,f c ≤ (∑ d∈S,∑ ψ∈prim d,g d ψ)+(∑ _c∈J,e) := by
    calc
      _ ≤ ∑ c∈J,(G (F c)+e) := Finset.sum_le_sum (fun c hc=> hcomp c hc _ (H c) _ (Hc c) (Hp c))
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hsum le_rfl
  calc
    _ ≤ ((∑ d∈S,∑ ψ∈prim d,g d ψ)+(∑ _c∈J,e))/(phi q:ℝ) :=
      div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)
    _ ≤ _ := by rw [add_div]; exact add_le_add le_rfl (nat_mean_bounded q hq J he)

theorem exchange_conductors {r s Q : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3<r) (hQ : 1≤ Q)
    (S : Finset Id) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤ Q)
    (a : Id→ℝ) (ha : ∀ d,0≤ a d) :
    (∑ q∈S,(∑ d∈conductors Q with d∣q,a d)/(phi q:ℝ)) ≤
    (CΦ*(1+Real.log Q))*(∑ d∈conductors Q,a d/(phi d:ℝ)) := by
  let B:=conductors Q
  have swap (q : Id) : (∑ d∈B with d∣q,a d)/(phi q:ℝ) =
      ∑ d∈B,if d∣q then a d*(phi q:ℝ)⁻¹ else 0 := by
    rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_filter]
  have hrow (d) (hm : d∈B) : (∑ q∈S,if d∣q then a d*(phi q:ℝ)⁻¹ else 0) ≤
      (CΦ*(1+Real.log Q))*(a d/(phi d:ℝ)) := by
    have hd := ((mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hm).1).1
    have H:=conductor_multiples tr nm hr hQ d hd (S.filter (d∣·)) (by
      intro q hq; obtain ⟨hq',hdv⟩:=Finset.mem_filter.mp hq; exact ⟨(hS q hq').1,(hS q hq').2,hdv⟩)
    rw [←Finset.sum_filter,←Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left H (ha d)).trans_eq (by ring)
  change (∑ q∈S,(∑ d∈B with d∣q,a d)/(phi q:ℝ)) ≤ _
  simp_rw [swap]; rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum hrow
end Zsqrt3Chen.HinzConductorGrouping

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open HinzConductorGrouping HinzConductorMultiplicity HinzGeneralTotient HinzFiniteConductor
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem switched_imprimitive_nonunit {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {q d : Ideal GI} (hq : q≠⊥) (h : q≤ d) {χ : Ch q} {ψ : Ch d}
    (hc : Induces h χ ψ) :
    let x := σ r ξ*σ s ξ
    ‖switchedCharSum ht hn ξ hr hs x χ-switchedCharSum ht hn ξ hr hs x ψ‖ ≤
      principalNonunitMass ht hn ξ hr hs x q := by
  let x := σ r ξ*σ s ξ
  let A := paperA₀ ξ x
  let B := strictBox ht hn hr hs
  have hd : d≠⊥ := by rintro rfl; exact hq (le_bot_iff.mp h)
  let : Finite (GI ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  have hA (b : GZ) : 0≤ A b := Finset.sum_nonneg (fun m hm=> rowWeight_nonneg hx hm b)
  dsimp only
  unfold switchedCharSum principalNonunitMass
  rw [←Finset.sum_sub_distrib,Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb=>?_ ))
  by_cases hu : IsUnit (Ideal.Quotient.mk q b)
  · have he := induces_apply_unit h hc b hu
    simp [he,(quotient_unit_iff_ideal_coprime b q).mp hu]
  · have hnot := fun h => hu ((quotient_unit_iff_ideal_coprime b q).mpr h)
    simp only [ite_eq_left hnot,MulChar.map_nonunit χ hu,mul_zero,zero_sub,norm_neg,norm_mul]
    change ‖(A b:ℂ)‖ * ‖ψ (Ideal.Quotient.mk d b)‖≤ A b
    rw [Complex.norm_of_nonneg (hA b)]
    exact mul_le_of_le_one_right (hA b) (HinzImprimitiveError.norm_char_le_one ψ _)


set_option maxHeartbeats 900000 in
noncomputable def switchedRestrictedCharSum {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (e : Ideal GI)
    {d : Ideal GI} (ψ : Ch d) : ℂ :=
  ∑ β∈strictBox ht hn hr hs with ¬IsCoprime (prin β) e,
    (paperA₀ ξ x β:ℂ)*ψ (Ideal.Quotient.mk d β)


set_option maxHeartbeats 900000 in
theorem switched_induction_subtract {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ)
    {q d : Ideal GI} (h : q≤ d) {χ : Ch q} {ψ : Ch d} (hc : Induces h χ ψ) :
    switchedCharSum ht hn ξ hr hs x χ = switchedCharSum ht hn ξ hr hs x ψ -
      switchedRestrictedCharSum ht hn ξ hr hs x (quotI q d) ψ := by
  unfold switchedCharSum switchedRestrictedCharSum
  rw [Finset.sum_filter,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _=>?_ )
  have hq := quotI_spec h
  have htest : IsUnit (Ideal.Quotient.mk q b) ↔
      IsCoprime (prin b) d ∧ IsCoprime (prin b) (quotI q d) := by
    rw [quotient_unit_iff_ideal_coprime]
    exact (congrArg (IsCoprime (prin b)) hq).to_iff.trans IsCoprime.mul_right_iff
  by_cases hd : IsCoprime (prin b) d
  · by_cases he : IsCoprime (prin b) (quotI q d)
    · simp [he,induces_apply_unit h hc b (htest.mpr ⟨hd,he⟩)]
    · rw [MulChar.map_nonunit χ (fun h=> he (htest.mp h).2),mul_zero,ite_eq_left he,sub_self]
  · have hd' : ¬IsUnit (Ideal.Quotient.mk d b) := fun hu=> hd ((quotient_unit_iff_ideal_coprime b d).mp hu)
    have hq' : ¬IsUnit (Ideal.Quotient.mk q b) := fun hu=> hd (htest.mp hu).1
    rw [MulChar.map_nonunit χ hq',MulChar.map_nonunit ψ hd',mul_zero]
    simp

set_option maxHeartbeats 900000 in
theorem squarefree_conductor_weight_lift_to {Q : ℝ} (d : Ideal GI) (hd : d≠⊥)
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤ Q ∧ sf q ∧ d∣q)
    (E : Finset (Ideal GI)) (hE : S.image (fun q=> quotI q d) ⊆ E)
    (g : Ideal GI→ℝ) (hg : ∀ e,0≤ g e) :
    ∑ q∈S,(weight 3 q/(phi q:ℝ))*g (quotI q d) ≤
      (weight 3 d/(phi d:ℝ))*(∑ e∈E,(weight 3 e/(phi e:ℝ))*g e) := by
  let F (q : Ideal GI) := quotI q d
  let a (q : Ideal GI) := weight 3 q/(phi q:ℝ)
  have ha (q : Ideal GI) : 0≤ a q := by dsimp [a,weight]; positivity
  have he (q : Ideal GI) (hq : q∈S) : q=d*F q :=
    quotI_spec (Ideal.dvd_iff_le.mp (hS q hq).2.2.2)
  have hdv (q : Ideal GI) (hq : q∈S) : F q∣q := ⟨d,(he q hq).trans (mul_comm _ _)⟩
  have hf₀ (q : Ideal GI) (hq : q∈S) : F q≠⊥ := by
    intro hh
    exact (hS q hq).1 ((he q hq).trans (by rw [hh,←Ideal.zero_eq_bot,mul_zero]))
  have hi : Set.InjOn F S := fun q hq e he' hh =>
    (he q hq).trans ((congrArg (d*·) hh).trans (he e he').symm)
  have hrow (q : Ideal GI) (hq : q∈S) : a q≤ a d*a (F q) := by
    have hf := hf₀ q hq
    have hφd : 0<(phi d:ℝ) := by exact_mod_cast phi_pos hd
    have hφf : 0<(phi (F q):ℝ) := by exact_mod_cast phi_pos hf
    have hφ := phi_supermultiplicative hd hf
    rw [show (phi (d*F q):ℝ)=(phi q:ℝ) from congrArg (fun I : Ideal GI=>(phi I:ℝ)) (he q hq).symm] at hφ
    have hw : weight 3 q = weight 3 d*weight 3 (F q) := by
      conv_lhs => rw [he q hq]
      simp only [weight,omegaI,normalizedFactors_mul hd hf,Multiset.card_add,pow_add]
    dsimp only [a]
    rw [hw]
    calc
      _ ≤ (weight 3 d*weight 3 (F q))/((phi d:ℝ)*(phi (F q):ℝ)) :=
        div_le_div_of_nonneg_left (by unfold weight; positivity) (mul_pos hφd hφf)
          hφ
      _ = _ := by ring
  calc
    _ ≤ ∑ q∈S,a d*(a (F q)*g (F q)) := Finset.sum_le_sum (fun q hq =>
      (mul_le_mul_of_nonneg_right (hrow q hq) (hg _)).trans_eq (mul_assoc _ _ _))
    _ = a d*(∑ e∈S.image F,a e*g e) := by rw [Finset.sum_image hi,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _=> mul_nonneg (ha e) (hg e))) (ha d)

set_option maxHeartbeats 900000 in
theorem squarefree_conductor_weight_lift {Q : ℝ} (hQ : 1≤ Q) (d : Ideal GI) (hd : d≠⊥)
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤ Q ∧ sf q ∧ d∣q)
    (g : Ideal GI→ℝ) (hg : ∀ e,0≤ g e) :
    ∑ q∈S,(weight 3 q/(phi q:ℝ))*g (quotI q d) ≤
      (weight 3 d/(phi d:ℝ))*(∑ e∈sfBounded Q,(weight 3 e/(phi e:ℝ))*g e) := by
  let F (q : Ideal GI) := quotI q d
  let a (q : Ideal GI) := weight 3 q/(phi q:ℝ)
  have ha (q : Ideal GI) : 0≤ a q := by dsimp [a,weight]; positivity
  have he (q : Ideal GI) (hq : q∈S) : q=d*F q :=
    quotI_spec (Ideal.dvd_iff_le.mp (hS q hq).2.2.2)
  have hdv (q : Ideal GI) (hq : q∈S) : F q∣q := ⟨d,(he q hq).trans (mul_comm _ _)⟩
  have hf₀ (q : Ideal GI) (hq : q∈S) : F q≠⊥ := by
    intro hh
    exact (hS q hq).1 ((he q hq).trans (by rw [hh,←Ideal.zero_eq_bot,mul_zero]))
  have hF : S.image F⊆sfBounded Q := by
    intro e he'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he'
    have hq' := hS q hq
    exact Finset.mem_filter.mpr
      ⟨(mem_bounded (zero_le_one.trans hQ)).mpr
        ⟨hf₀ q hq,(normI_le_of_dvd hq'.1 (hdv q hq)).trans hq'.2.1⟩,
        Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors (hf₀ q hq) hq'.1).mp
          (hdv q hq)) hq'.2.2.1⟩
  have hi : Set.InjOn F S := fun q hq e he' hh =>
    (he q hq).trans ((congrArg (d*·) hh).trans (he e he').symm)
  have hrow (q : Ideal GI) (hq : q∈S) : a q≤ a d*a (F q) := by
    have hf := hf₀ q hq
    have hφd : 0<(phi d:ℝ) := by exact_mod_cast phi_pos hd
    have hφf : 0<(phi (F q):ℝ) := by exact_mod_cast phi_pos hf
    have hφ := phi_supermultiplicative hd hf
    rw [show (phi (d*F q):ℝ)=(phi q:ℝ) from congrArg (fun I : Ideal GI=>(phi I:ℝ)) (he q hq).symm] at hφ
    have hw : weight 3 q = weight 3 d*weight 3 (F q) := by
      conv_lhs => rw [he q hq]
      simp only [weight,omegaI,normalizedFactors_mul hd hf,Multiset.card_add,pow_add]
    dsimp only [a]
    rw [hw]
    calc
      _ ≤ (weight 3 d*weight 3 (F q))/((phi d:ℝ)*(phi (F q):ℝ)) :=
        div_le_div_of_nonneg_left (by unfold weight; positivity) (mul_pos hφd hφf)
          hφ
      _ = _ := by ring
  calc
    _ ≤ ∑ q∈S,a d*(a (F q)*g (F q)) := Finset.sum_le_sum (fun q hq =>
      (mul_le_mul_of_nonneg_right (hrow q hq) (hg _)).trans_eq (mul_assoc _ _ _))
    _ = a d*(∑ e∈S.image F,a e*g e) := by rw [Finset.sum_image hi,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hF (fun e _ _=> mul_nonneg (ha e) (hg e))) (ha d)

set_option maxHeartbeats 900000 in
theorem squarefree_conductor_weight_multiples {r s Q : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr : 3<r) (hQ : 1≤ Q) (d : Ideal GI) (hd : d≠⊥)
    (S : Finset (Ideal GI)) (hS : ∀ q∈S,q≠⊥ ∧ normI q≤ Q ∧ sf q ∧ d∣q) :
    ∑ q∈S,weight 3 q/(phi q:ℝ) ≤
      (CΦ*(1+Real.log Q))^3*(weight 3 d/(phi d:ℝ)) := by
  have h := squarefree_conductor_weight_lift hQ d hd S hS (fun _=>1) (fun _=> zero_le_one)
  simp only [mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (sf_totient_color_log ht hn hr hQ (m:=3) (by norm_num))
    (show 0≤ weight 3 d/(phi d:ℝ) by unfold weight; positivity)).trans_eq (mul_comm _ _))

set_option maxHeartbeats 900000 in
noncomputable def switchedPrimitiveMean {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x Q : ℝ) : ℝ :=
  ∑ d∈((conductors Q).filter sf), (weight 3 d/(phi d:ℝ))*(∑ ψ∈prim d,‖switchedCharSum ht hn ξ hr hs x ψ‖)


set_option maxHeartbeats 900000 in
noncomputable def switchedRestrictedPrimitiveMean {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x Q : ℝ) (e : Ideal GI) : ℝ :=
  ∑ d∈((conductors Q).filter sf),(weight 3 d/(phi d:ℝ))*(∑ ψ∈prim d,‖switchedRestrictedCharSum ht hn ξ hr hs x e ψ‖)


set_option maxHeartbeats 900000 in
theorem switched_sigma_four_primitive_reduction {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hr1 : 3<r) (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (z : ℝ) (hz : 1≤ z) :
    let x := σ r ξ*σ s ξ
    let Q := z^2
    paperSigmaFourCombined ht hn ξ hr hs x z ≤
      (CΦ*(1+Real.log Q))^3 * switchedPrimitiveMean ht hn ξ hr hs x Q +
        ∑ e∈selbergBigLevel ξ z,(weight 3 e/(phi e:ℝ))*switchedRestrictedPrimitiveMean ht hn ξ hr hs x Q e := by
  let x := σ r ξ*σ s ξ
  let Q := z^2
  let S := selbergBigLevel ξ z
  let T := (conductors Q).filter sf
  let a (q : Ideal GI) := weight 3 q/(phi q:ℝ)
  let g0 (d : Ideal GI) := ∑ ψ∈prim d,‖switchedCharSum ht hn ξ hr hs x ψ‖
  let g1 (d e : Ideal GI) := ∑ ψ∈prim d,‖switchedRestrictedCharSum ht hn ξ hr hs x e ψ‖
  let H := (CΦ*(1+Real.log Q))^3
  have ha (q : Ideal GI) : 0≤ a q := by dsimp [a,weight]; positivity
  have h0 (d : Ideal GI) : 0≤ g0 d := Finset.sum_nonneg (fun ψ _=> norm_nonneg _)
  have h1 (d e : Ideal GI) : 0≤ g1 d e := Finset.sum_nonneg (fun ψ _=> norm_nonneg _)
  have hQ : 1≤ Q := one_le_pow₀ hz
  have hS (q : Ideal GI) (hq : q∈S) : q≠⊥ ∧ normI q≤ Q ∧ sf q :=
    ⟨(selberg_big_squarefree hq).1,(mem_selbergBigLevel.mp hq).2,(selberg_big_squarefree hq).2⟩
  have hrow (q : Ideal GI) (hq : q∈S) :
      nonprincipalCharMass ht hn ξ hr hs x q/(phi q:ℝ) ≤
      (∑ d∈T with d∣q,(g0 d+g1 d (quotI q d)))/(phi q:ℝ) := by
    obtain ⟨hq₀,hqN,_⟩ := hS q hq
    let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
    let : Fintype (GI ⧸ q) := Fintype.ofFinite _
    let : Fintype (Ch q) := Fintype.ofFinite _
    let J := Finset.univ.erase (1:Ch q)
    let f (χ : Ch q) := ‖switchedCharSum ht hn ξ hr hs x χ‖
    let g (d : Ideal GI) (ψ : Ch d) := ‖switchedCharSum ht hn ξ hr hs x ψ‖+
      ‖switchedRestrictedCharSum ht hn ξ hr hs x (quotI q d) ψ‖
    have hf : ∀ c∈J,∀ d : Ideal GI,∀ h:q≤ d,∀ ψ:Ch d, Induces h c ψ →
        GoldenGauss.PrimitiveOnCongruenceKernels ψ → f c≤ g d ψ+0 := by
      intro c hc d h ψ he hp
      dsimp only [f,g]
      rw [switched_induction_subtract ht hn ξ hr hs x h he,add_zero]
      exact norm_sub_le _ _
    have h := HinzConductorGrouping.row hq₀ (zero_le_one.trans hQ) hqN J
      (fun χ hχ => (Finset.mem_erase.mp hχ).1) f g
      (fun d ψ=> add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_refl (0:ℝ)) hf
    rw [nonprincipalCharMass,dite_eq_left hq₀]
    have hEq : ((conductors Q).filter (fun d=> d∣q)) = (T.filter (fun d=> d∣q)) := by
      ext d
      simp only [T,Finset.mem_filter]
      refine ⟨fun ⟨hm,hd⟩ => ⟨⟨hm,?_⟩,hd⟩,fun ⟨⟨hm,_⟩,hd⟩=>⟨hm,hd⟩⟩
      have hd₀ := ((mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hm).1).1
      exact Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hd₀ hq₀).mp hd) (hS q hq).2.2
    rw [hEq] at h
    simpa only [f,g,J,g0,g1,Finset.sum_add_distrib,add_zero] using h
  have hCol (d : Ideal GI) (hd : d∈T) :
      (∑ q∈S with d∣q,a q*(g0 d+g1 d (quotI q d))) ≤
      H*(a d*g0 d)+a d*(∑ e∈S,a e*g1 d e) := by
    have hd' : d∈conductors Q := (Finset.mem_filter.mp hd).1
    have hd₀ := ((mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hd').1).1
    let R := S.filter (d∣·)
    have hR (q : Ideal GI) (hq : q∈R) : q≠⊥ ∧ normI q≤ Q ∧ sf q ∧ d∣q := by
      obtain ⟨hq,hqd⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0,hN,hsf⟩ := hS q hq
      exact ⟨h0,hN,hsf,hqd⟩
    have hm := squarefree_conductor_weight_multiples ht hn hr1 hQ d hd₀ R hR
    have hE : R.image (fun q=> quotI q d) ⊆ S := by
      intro e he
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      have hh := hR q hq
      have hq' : q∈S := (Finset.mem_filter.mp hq).1
      have hdv : quotI q d ∣ q :=
        ⟨d,(quotI_spec (Ideal.dvd_iff_le.mp hh.2.2.2)).trans (mul_comm _ _)⟩
      exact mem_selbergBigLevel.mpr
        ⟨hdv.trans (mem_selbergBigLevel.mp hq').1,(normI_le_of_dvd hh.1 hdv).trans hh.2.1⟩
    have hlift := squarefree_conductor_weight_lift_to d hd₀ R hR S hE (g1 d) (h1 d)
    change (∑ q∈R,a q)≤ H*a d at hm
    change (∑ q∈R,a q*g1 d (quotI q d))≤ a d*(∑ e∈S,a e*g1 d e) at hlift
    change (∑ q∈R,a q*(g0 d+g1 d (quotI q d)))≤_
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [←Finset.sum_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right hm (h0 d)).trans_eq (mul_assoc _ _ _)) hlift
  apply (paperSigmaFourCombined_le_majorant ht hn ξ hr hs x z).trans
  rw [paperSigmaFour_eq]
  change (∑ q∈S,a q*nonprincipalCharMass ht hn ξ hr hs x q)≤_
  calc
    _ ≤ ∑ q∈S,a q*(∑ d∈T with d∣q,(g0 d+g1 d (quotI q d))) := by
      refine Finset.sum_le_sum (fun q hq=>?_ )
      have h := mul_le_mul_of_nonneg_left (hrow q hq) (show 0≤ weight 3 q by unfold weight; positivity)
      dsimp only [a]
      rwa [←mul_div_assoc,←mul_div_assoc,mul_div_right_comm,mul_div_right_comm] at h
    _ = ∑ d∈T,∑ q∈S with d∣q,a q*(g0 d+g1 d (quotI q d)) := by
      simp_rw [Finset.sum_filter,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun d _=> Finset.sum_congr rfl (fun q _=> by split_ifs <;> simp))
    _ ≤ ∑ d∈T,(H*(a d*g0 d)+a d*(∑ e∈S,a e*g1 d e)) :=
      Finset.sum_le_sum hCol
    _ = _ := by
      change _=H*(∑ d∈T,a d*g0 d)+∑ e∈S,a e*(∑ d∈T,a d*g1 d e)
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e _=> Finset.sum_congr rfl (fun d _=> by ring))


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem pairIdeal_injOn {ξ : GZ} {x : ℝ} (hx : 1< x) :
    Set.InjOn pairIdeal (paperPairs ξ x) := by
  intro a ha b hb he
  have ha' := (mem_paperPairs hx).mp ha
  have hb' := (mem_paperPairs hx).mp hb
  have hp : a.1∣b.1*b.2 := ⟨a.2,he.symm⟩
  rcases (ha'.1.dvd_mul.mp hp) with h | h
  · have h₁ : a.1=b.1 := associated_iff_eq.mp ((ha'.1.dvd_prime_iff_associated hb'.1).mp h)
    exact Prod.ext h₁ (mul_left_cancel₀ hb'.1.ne_zero (by simpa only [pairIdeal,h₁] using he))
  · have h₁ : a.1=b.2 := associated_iff_eq.mp ((ha'.1.dvd_prime_iff_associated hb'.2.1).mp h)
    have h₂ := ha'.2.2.2.1
    rw [h₁] at h₂
    exact False.elim ((not_lt_of_ge hb'.2.2.2.2.1) h₂)

set_option maxHeartbeats 900000 in
theorem paperPair_norm_power_band {ξ : GZ} {x : ℝ} (hx : 1< x) {m : Pair} (hm : m∈paperPairs ξ x) :
    x^(13/30:ℝ)≤ normI (pairIdeal m) ∧ normI (pairIdeal m)< x^(2/3:ℝ) := by
  have hx0 := zero_lt_one.trans hx
  have ha := (mem_paperPairs hx).mp hm
  have hp := zero_lt_one.trans_le (normI_ge_one ha.1.ne_zero)
  have hq := zero_lt_one.trans_le (normI_ge_one ha.2.1.ne_zero)
  have h₀ : x^(1/10:ℝ)*x^(1/3:ℝ)=x^(13/30:ℝ) := by
    rw [←Real.rpow_add hx0]; congr 1; norm_num
  have hN : normI (pairIdeal m)=normI m.1*normI m.2 := normI_mul _ _
  constructor
  · rw [←h₀,hN]
    exact mul_le_mul ha.2.2.1 ha.2.2.2.2.1 (Real.rpow_nonneg hx0.le _) hp.le
  · have hY := paperPair_quotient_area_lower hx hm
    have hN0 := mul_pos hp hq
    have hh : (x^(1/3:ℝ))*normI (pairIdeal m)< x := (lt_div_iff₀ (hN ▸ hN0)).mp hY
    have hpow : x^(1/3:ℝ)*x^(2/3:ℝ)=x := by rw [←Real.rpow_add hx0,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one]
    exact lt_of_mul_lt_mul_left (hh.trans_eq hpow.symm) (Real.rpow_nonneg hx0.le _)

set_option maxHeartbeats 900000 in
theorem paperPair_log_third {ξ : GZ} {x : ℝ} (hx : 1< x) {m : Pair} (hm : m∈paperPairs ξ x) :
    Real.log x/3< Real.log (x/normI (pairIdeal m)) := by
  have hN := normI_ge_one (pair_norm_lt hx hm).1
  have h := Real.log_lt_log (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    (paperPair_quotient_area_lower hx hm)
  rw [Real.log_rpow (zero_lt_one.trans hx)] at h
  linarith


end Zsqrt3Chen.HinzSwitch

end
