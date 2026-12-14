import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part040
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part036
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part032

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part042.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzConductorMultiplicity
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzTotientCharge HinzGeneralTotient
open HinzIdealConvergence GoldenDirectSieve GoldenTypeI
open scoped Classical BigOperators
set_option maxHeartbeats 800000 in
noncomputable def CΦ : ℝ := 480*(3+1/Real.log 2)

set_option maxHeartbeats 800000 in
theorem harmonic_totient {r s Y : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3<r)
    (hy : 1≤ Y) (S : Finset (Ideal GI)) (hS : ∀ I∈S,I≠⊥ ∧ normI I≤ Y) :
    ∑ I∈S,(phi I:ℝ)⁻¹≤ CΦ*(1+Real.log Y) := by
  let B:=bounded Y
  let T:=S.sigma divs
  let F (j : (i : Ideal GI) × Ideal GI):Ideal GI×Ideal GI := (j.2,quotI j.1 j.2)
  let cost (b : Ideal GI×Ideal GI):=v b.1*(normI b.2)⁻¹
  have h0 : 0≤ Y := zero_le_one.trans hy
  have hb {j : (i : Ideal GI) × Ideal GI} (hj : j∈T) :
      j.1=j.2*(F j).2 ∧ j.2∈B ∧ (F j).2∈B := by
    obtain ⟨hi,hd'⟩:=Finset.mem_sigma.mp hj
    have hq:=hS j.1 hi
    have hdv:=(mem_divs hq.1).mp hd'
    have he:=quotI_spec (Ideal.dvd_iff_le.mp hdv)
    change j.1=j.2*(F j).2 at he
    have hfac (a : Ideal GI) (ha : a∣j.1) : a∈B := (mem_bounded h0).mpr ⟨by
      rintro rfl; exact hq.1 (zero_dvd_iff.mp ha),(normI_le_of_dvd hq.1 ha).trans hq.2⟩
    have hh : (F j).2∣j.1 := ⟨j.2,he.trans (mul_comm _ _)⟩
    exact ⟨he,hfac _ hdv,hfac _ hh⟩
  have hinj : Set.InjOn F T := by
    intro u hu v hv he
    have h1 : u.2=v.2:= congrArg Prod.fst he
    have ha : u.1=v.1 := (hb hu).1.trans ((congrArg (fun p : Ideal GI×Ideal GI=> p.1*p.2) he).trans (hb hv).1.symm)
    exact Sigma.ext ha (heq_of_eq h1)
  have hsub : T.image F⊆B ×ˢ B := by
    intro b hb'; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb'; exact Finset.mem_product.mpr (hb hj).2
  have hcost (j : (i : Ideal GI) × Ideal GI) (hj : j∈T) : w j.2/normI j.1=cost (F j) := by
    have hn:=congrArg normI (hb hj).1
    rw [normI_mul] at hn
    dsimp [cost,F,v] at hn ⊢; rw [hn]; ring
  have hrow (I) (hi : I∈S) : (phi I:ℝ)⁻¹≤2*(∑ d∈divs I,w d/normI I) := by
    rw [←Finset.sum_div,←mul_div_assoc]
    have h:=totient_charge I (hS I hi).1
    have den:=zero_lt_one.trans_le (normI_ge_one (hS I hi).1)
    apply (le_div_iff₀ den).mpr
    simpa only [div_eq_mul_inv,mul_comm] using h
  have hB (i) (h : i∈B) := (mem_bounded h0).mp h
  calc
    _ ≤ 2*(∑ i∈S,∑ d∈divs i,w d/normI i) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hrow
    _ ≤ 2*(30*(8*(3+1/Real.log 2)*(1+Real.log Y))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ = ∑ j∈T,w j.2/normI j.1 := (Finset.sum_sigma S divs (fun j=> w j.2/normI j.1)).symm
        _ = ∑ j∈T,cost (F j) := Finset.sum_congr rfl hcost
        _ = ∑ b∈T.image F,cost b := (Finset.sum_image hinj).symm
        _ ≤ ∑ b∈B ×ˢ B,cost b := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b hb' _=>
          mul_nonneg (v_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB b.2 (Finset.mem_product.mp hb').2).1))))
        _ = (∑ d∈B,v d)*(∑ h∈B,(normI h)⁻¹) := by rw [Finset.sum_product,Finset.sum_mul]; exact Finset.sum_congr rfl (by intro d _; simp [cost,Finset.mul_sum])
        _ ≤ 30*(8*(3+1/Real.log 2)*(1+Real.log Y)) := mul_le_mul (sum_le_thirty tr nm hr hy B hB)
          (harmonic_ideal tr nm hr hy B hB) (Finset.sum_nonneg (fun h hh=> inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB h hh).1)))) (by norm_num)
    _ = _ := by dsimp [CΦ]; ring


set_option maxHeartbeats 800000 in
theorem conductor_multiples {r s Q : ℝ} (tr : r+s=6) (nm : r*s= -2) (hr : 3<r)
    (hQ : 1≤ Q) (d : Ideal GI) (hd : d≠⊥) (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥ ∧ normI q≤ Q ∧ d∣q) :
    ∑ q∈S,(phi q:ℝ)⁻¹≤ (CΦ*(1+Real.log Q))/(phi d:ℝ) := by
  let f (q : Ideal GI):=quotI q d
  have hs (q) (hm : q∈S) : q=d*f q := quotI_spec (Ideal.dvd_iff_le.mp (hS q hm).2.2)
  have hspec (q) (hm : q∈S) : f q≠⊥ ∧ normI (f q)≤ Q := by
    have hq:=hS q hm; have hdv : f q∣q := ⟨d,(hs q hm).trans (mul_comm _ _)⟩
    exact ⟨fun he=> hq.1 ((hs q hm).trans (by rw [he]; exact mul_zero d)),(normI_le_of_dvd hq.1 hdv).trans hq.2.1⟩
  have hinj : Set.InjOn f S := fun q h a ha he=>(hs q h).trans ((congrArg (d*·) he).trans (hs a ha).symm)
  have hφ : 0<(phi d:ℝ) := by exact_mod_cast phi_pos hd
  have hrow (q) (hm : q∈S) : (phi q:ℝ)⁻¹ ≤ (phi (f q):ℝ)⁻¹/(phi d:ℝ) := by
    have he:=phi_supermultiplicative hd (hspec q hm).1
    rw [←hs q hm] at he
    have hφ' : 0<(phi (f q):ℝ) := by exact_mod_cast phi_pos (hspec q hm).1
    simpa [div_eq_mul_inv,mul_comm] using inv_anti₀ (mul_pos hφ hφ') he
  calc
    _ ≤ ∑ q∈S,(phi (f q):ℝ)⁻¹/(phi d:ℝ) := Finset.sum_le_sum hrow
    _ = (∑ h∈S.image f,(phi h:ℝ)⁻¹)/(phi d:ℝ) := by rw [←Finset.sum_div,Finset.sum_image hinj]
    _ ≤ _ := div_le_div_of_nonneg_right (harmonic_totient tr nm hr hQ _ (by
      intro h hm; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hm; exact hspec q hq)) hφ.le
end Zsqrt3Chen.HinzConductorMultiplicity

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve
open HinzConductorMultiplicity UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem mem_sfBounded_of_dvd {X : ℝ} (hX : 0≤ X) {d q : Id}
    (hq : q∈sfBounded X) (hd : d∣q) : d∈sfBounded X := by
  obtain ⟨hqB,hqsf⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq₀,hqN⟩ := (mem_bounded hX).mp hqB
  have hd₀ : d≠⊥ := by
    intro h
    rw [h,←Ideal.zero_eq_bot] at hd
    exact hq₀ (zero_dvd_iff.mp hd)
  have hds : sf d := Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hd₀ hq₀).mp hd) hqsf
  exact Finset.mem_filter.mpr ⟨(mem_bounded hX).mpr ⟨hd₀,(normI_le_of_dvd hq₀ hd).trans hqN⟩,hds⟩

theorem sf_totient_color_step {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hX : 1≤ X) (m : ℕ) :
    (∑ q ∈ sfBounded X, weight (m+1) q / (phi q:ℝ)) ≤
      (CΦ*(1+Real.log X)) * (∑ q ∈ sfBounded X,weight m q / (phi q:ℝ)) := by
  let S := sfBounded X
  let A := CΦ*(1+Real.log X)
  have hX₀ := zero_le_one.trans hX
  have hS (q : Id) (hq : q∈S) : q≠⊥ ∧ normI q≤ X :=
    (mem_bounded hX₀).mp (Finset.mem_filter.mp hq).1
  have hRow (q : Id) (hq : q∈S) :
      weight (m+1) q / (phi q:ℝ) =
        ∑ d∈S with d∣q, weight m d / (phi q:ℝ) := by
    rw [←sf_weight_succ (hS q hq).1 (Finset.mem_filter.mp hq).2,Finset.sum_div]
    congr 1
    ext d
    rw [mem_divs (hS q hq).1,Finset.mem_filter]
    exact ⟨fun hd => ⟨mem_sfBounded_of_dvd hX₀ hq hd,hd⟩,And.right⟩
  have hCol (d : Id) (hd : d∈S) :
      (∑ q∈S with d∣q, weight m d / (phi q:ℝ)) ≤ A*(weight m d / (phi d:ℝ)) := by
    have hh := conductor_multiples htr hnm hr1 hX d (hS d hd).1
      (S.filter (fun q=> d∣q)) (by
        intro q hq
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
        exact ⟨(hS q ha).1,(hS q ha).2,hb⟩)
    have hw : 0≤ weight m d := by unfold weight; positivity
    calc
      _ = weight m d * (∑ q∈S with d∣q,(phi q:ℝ)⁻¹) := by simp only [div_eq_mul_inv,Finset.mul_sum]
      _ ≤ weight m d * (A/(phi d:ℝ)) := mul_le_mul_of_nonneg_left hh hw
      _ = _ := by ring
  change (∑ q∈S,weight (m+1) q / (phi q:ℝ)) ≤ A*(∑ q∈S,weight m q / (phi q:ℝ))
  calc
    _ = ∑ q∈S, ∑ d∈S with d∣q, weight m d / (phi q:ℝ) :=
      Finset.sum_congr rfl hRow
    _ = ∑ d∈S, ∑ q∈S with d∣q, weight m d / (phi q:ℝ) := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ d∈S,A*(weight m d / (phi d:ℝ)) := Finset.sum_le_sum hCol
    _ = _ := (Finset.mul_sum ..).symm

theorem sf_totient_color_log {r s X : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hX : 1≤ X) {m : ℕ} (hm : 1≤ m) :
    (∑ q ∈ sfBounded X, weight m q / (phi q:ℝ)) ≤ (CΦ*(1+Real.log X))^m := by
  have hlog2 : 0< Real.log 2 := Real.log_pos (by norm_num)
  have hlogX := Real.log_nonneg hX
  have hA : 0≤ CΦ*(1+Real.log X) := by unfold CΦ; positivity
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simpa [weight,one_div] using harmonic_totient htr hnm hr1 hX (sfBounded X)
        (fun q hq => (mem_bounded (zero_le_one.trans hX)).mp (Finset.mem_filter.mp hq).1)
    | succ n =>
      refine (sf_totient_color_step htr hnm hr1 hX _).trans ?_
      rw [pow_succ,mul_comm _ (CΦ*(1+Real.log X))]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) hA

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid HinzConductorMultiplicity
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem squarefree_omega_log_le {q : Id} (hq : q≠⊥) (hs : sf q) :
    (omegaI q:ℝ) ≤ Real.log (normI q)/Real.log 2 := by
  let F := (normalizedFactors q).toFinset
  have hc : F.card = omegaI q := Multiset.toFinset_card_of_nodup hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hlog2).mpr
  calc
    _ = ∑ _p∈F, Real.log 2 := by simp [hc]
    _ ≤ ∑ p∈F, Real.log (normI p) := Finset.sum_le_sum (by
      intro p hp
      exact Real.log_le_log (by norm_num) (HinzBadPrimePowers.two_le_prime_norm
        (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp))))
    _ ≤ _ := HinzImprimitiveError.prime_log_sum hq


noncomputable def paperSigmaThree {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    principalNonunitMass htr hnm ξ hr hs x q

theorem paperSigmaThree_eq {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaThree htr hnm ξ hr hs x z =
      ∑ q∈selbergBigLevel ξ z, weight 3 q/(phi q:ℝ) *
        principalNonunitMass htr hnm ξ hr hs x q := by
  unfold paperSigmaThree
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hsq : (normalizedFactors q).Nodup := (selberg_big_squarefree hq).2
  have ha : |muI q|=1 := by simp [muI,hsq,abs_pow]
  have hs : (muI q)^2=1 := by rw [←sq_abs,ha,one_pow]
  rw [hs,one_mul]

noncomputable def paperSigmaThreeConstant : ℝ :=
  20*(3+1/Real.log 2)*CΦ^3/Real.log 2

theorem paper_sigma_three_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {z : ℝ} (hz : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hz₂ : z^2≤σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    paperSigmaThree htr hnm ξ hr hs x z ≤
      paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 := by
  let x := σ r ξ*σ s ξ
  let B := selbergBigLevel ξ z
  let C := 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ)
  let W := (1+Real.log x)/Real.log 2
  let A := (CΦ*(1+Real.log x))^3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hx.le
  have hC : 0≤ C := by dsimp [C]; positivity
  have hW : 0≤ W := by dsimp [W]; positivity
  have hqN (q : Id) (hq : q∈B) : normI q≤ x := (mem_selbergBigLevel.mp hq).2.trans hz₂
  have hsub : B⊆sfBounded x := by
    intro q hq
    have hq' := selberg_big_squarefree hq
    exact Finset.mem_filter.mpr
      ⟨(mem_bounded (zero_le_one.trans hx.le)).mpr ⟨hq'.1,hqN q hq⟩,hq'.2⟩
  have hΩ (q : Id) (hq : q∈B) : (omegaI q:ℝ) ≤ W := by
    have hq' := selberg_big_squarefree hq
    apply (squarefree_omega_log_le hq'.1 hq'.2).trans
    apply div_le_div_of_nonneg_right _ hlog2.le
    exact (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hq'.1)) (hqN q hq)).trans
      (by dsimp only [x]; linarith)
  have hTot : (∑ q∈B,weight 3 q / (phi q:ℝ)) ≤ A := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans
      (sf_totient_color_log htr hnm hr1 hx.le (m:=3) (by norm_num))
    intro q hq _
    unfold weight
    positivity
  change paperSigmaThree htr hnm ξ hr hs x z ≤ _
  rw [paperSigmaThree_eq]
  calc
    _ ≤ ∑ q∈B, weight 3 q/(phi q:ℝ)*(C*W) := Finset.sum_le_sum (by
      intro q hq
      have hM := principalNonunitMass_le htr hnm hr1 ξ hr hs hx hz hq
      exact mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left (hΩ q hq) hC))
        (by unfold weight; positivity))
    _ = (∑ q∈B,weight 3 q/(phi q:ℝ))*(C*W) := (Finset.sum_mul ..).symm
    _ ≤ A*(C*W) := mul_le_mul_of_nonneg_right hTot (mul_nonneg hC hW)
    _ = _ := by dsimp only [A,C,W,paperSigmaThreeConstant]; ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem quotient_unit_iff_ideal_coprime (β : GZ) (q : Id) :
    IsUnit (Ideal.Quotient.mk q β) ↔ IsCoprime (prin β) q := by
  let f := Ideal.Quotient.mk q
  constructor
  · intro h
    obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp h
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hh : f (1-β*c) = 0 := by
      change 1 = f β * f c at hb
      rw [map_sub,map_one,map_mul,←hb,sub_self]
    exact Ideal.isCoprime_iff_exists.mpr ⟨β*c,Ideal.mem_span_singleton.mpr ⟨c,rfl⟩,
      1-β*c,Ideal.Quotient.eq_zero_iff_mem.mp hh,by ring⟩
  · intro h
    obtain ⟨a,ha,b,hb,hab⟩ := Ideal.isCoprime_iff_exists.mp h
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hh := congrArg f hab
    rw [map_add,map_mul,show f b=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,map_one] at hh
    exact isUnit_iff_dvd_one.mpr ⟨f c,hh.symm⟩

noncomputable def switchedCharSum {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) {q : Id}
    (χ : MulChar (GI ⧸ q) ℂ) : ℂ :=
  ∑ β∈strictBox htr hnm hr hs, (paperA₀ ξ x β:ℂ)*χ (Ideal.Quotient.mk q β)

noncomputable def nonprincipalCharMass {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  if hq : q≠⊥ then
    letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
    letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
    letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
    ∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ), ‖switchedCharSum htr hnm ξ hr hs x χ‖
  else 0

theorem switched_principal_deviation {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    (q : Id) (_hq : q≠⊥) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    ‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖ =
      principalNonunitMass htr hnm ξ hr hs x q := by
  let x := σ r ξ*σ s ξ
  let A := paperA₀ ξ x
  let B := strictBox htr hnm hr hs
  let M := ∑ β∈B,A β
  let N := principalNonunitMass htr hnm ξ hr hs x q
  have hA (b : GZ) : 0≤ A b := Finset.sum_nonneg (fun m hm => rowWeight_nonneg hx hm b)
  have hN : 0≤ N := Finset.sum_nonneg (fun b _ => hA b)
  have hsplit : (∑ b∈B with IsCoprime (prin b) q,A b)+N=M :=
    Finset.sum_filter_add_sum_filter_not B (fun b=> IsCoprime (prin b) q) A
  have hP : switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ) =
      (∑ b∈B with IsCoprime (prin b) q,(A b:ℂ)) := by
    unfold switchedCharSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : IsCoprime (prin b) q
    · rw [MulChar.one_apply ((quotient_unit_iff_ideal_coprime b q).mpr hb),mul_one,ite_eq_left hb]
    · rw [MulChar.map_nonunit _ (fun he => hb ((quotient_unit_iff_ideal_coprime b q).mp he)),
        mul_zero,ite_eq_right hb]
  change ‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖=N
  rw [hP,←Complex.ofReal_sum,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [show (∑ b∈B with IsCoprime (prin b) q,A b)-M = -N by linarith only [hsplit]]
  rw [abs_neg,abs_of_nonneg hN]

theorem switched_centered_char_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {q : Id} {z : ℝ} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    |switchedProgression htr hnm ξ hr hs x q-M/(phi q:ℝ)| ≤
      (principalNonunitMass htr hnm ξ hr hs x q+nonprincipalCharMass htr hnm ξ hr hs x q)/(phi q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox htr hnm hr hs
  let M := ∑ b∈B,paperA₀ ξ x b
  have hq₀ := (selberg_big_squarefree hq).1
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
  let f := Ideal.Quotient.mk q
  obtain ⟨a,ha⟩ := switched_modulus_unit (mem_selbergBigLevel.mp hq).1
  have hAP := HinzAPOrthogonality.ap_centered B a f (fun b => (paperA₀ ξ x b:ℂ)) (M:ℂ)
  have hbf : B.filter (fun b => f b = (a:GI ⧸ q)) = B.filter (fun b => q∣prin (ξ-b)) := by
    ext b
    simp only [Finset.mem_filter,dvd_complement_iff_residue]
    change (_ ∧ f b=(a:GI ⧸ q)) ↔ _ ∧ f ξ=f b
    rw [show (a:GI ⧸ q)=f ξ from ha]
    exact and_congr_right (fun _ => eq_comm)
  have hphi : Fintype.card (GI ⧸ q)ˣ = phi q := (Nat.card_eq_fintype_card (α:=(GI ⧸ q)ˣ)).symm
  rw [hbf,hphi,←Complex.ofReal_sum] at hAP
  have herase : @Finset.erase (MulChar (GI ⧸ q) ℂ)
      (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 =
      Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ) := by
    ext χ
    simp only [Finset.mem_erase]
  rw [herase] at hAP
  change ‖(switchedProgression htr hnm ξ hr hs x q:ℂ)-(M:ℂ)/(phi q:ℂ)‖ ≤
    (‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖+
      ∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ), ‖switchedCharSum htr hnm ξ hr hs x χ‖)/(phi q:ℝ) at hAP
  rw [←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    switched_principal_deviation htr hnm ξ hr hs hx q hq₀] at hAP
  simpa only [nonprincipalCharMass,dite_eq_left hq₀] using hAP


noncomputable def paperSigmaFour {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    nonprincipalCharMass htr hnm ξ hr hs x q

theorem paperSigmaFour_eq {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaFour htr hnm ξ hr hs x z =
      ∑ q∈selbergBigLevel ξ z, weight 3 q/(phi q:ℝ) *
        nonprincipalCharMass htr hnm ξ hr hs x q := by
  unfold paperSigmaFour
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hsq : (normalizedFactors q).Nodup := (selberg_big_squarefree hq).2
  have ha : |muI q|=1 := by simp [muI,hsq,abs_pow]
  have hs : (muI q)^2=1 := by rw [←sq_abs,ha,one_pow]
  rw [hs,one_mul]

theorem switched_paperRho_sigma_split_bound {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1≤ z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z + paperSigmaThree htr hnm ξ hr hs x z + paperSigmaFour htr hnm ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
  let Nu := principalNonunitMass htr hnm ξ hr hs x
  let Nc := nonprincipalCharMass htr hnm ξ hr hs x
  let B := selbergBigLevel ξ z
  let E (q : Id) := |switchedProgression htr hnm ξ hr hs x q-M/(phi q:ℝ)|
  have hErr : (∑ q∈B,weight 3 q * E q) ≤
      paperSigmaThree htr hnm ξ hr hs x z + paperSigmaFour htr hnm ξ hr hs x z := by
    rw [paperSigmaThree_eq,paperSigmaFour_eq,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have h := switched_centered_char_bound htr hnm ξ hr hs hx hq
    calc
      _ ≤ weight 3 q*((Nu q+Nc q)/(phi q:ℝ)) :=
        mul_le_mul_of_nonneg_left h (by unfold weight; positivity)
      _ = _ := by ring
  exact (switched_paperRho_optimal_bound htr hnm ξ hParity hr hs z hz hzN hx).trans
    ((add_le_add_right hErr (M / paperG ξ ⊤ z)).trans_eq (add_assoc _ _ _).symm)

theorem switched_paperRho_sigma_three_closed {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1≤ z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ)
    (hz₁ : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hz₂ : z^2≤σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
      paperSigmaFour htr hnm ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
  exact (switched_paperRho_sigma_split_bound htr hnm ξ hParity hr hs z hz hzN hx).trans
    (add_le_add_left (add_le_add_right (paper_sigma_three_bound htr hnm hr1 ξ hr hs hx hz₁ hz₂)
      (M/paperG ξ ⊤ z)) (paperSigmaFour htr hnm ξ hr hs x z))

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMitsuiUnweightedSector
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1200000 in
noncomputable def switchPrincipalCap (r s : ℝ) (ξ : GZ) (x : ℝ) : ℝ :=
  ((1972/1000:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log ((1+3*r)^2))) *
    (x/(Real.log x)^2)

set_option maxHeartbeats 1200000 in
theorem paperSwitchM_over_G_upper {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤ x → ∀ a z : ℝ, a≤1/2000 → paperSwitchThreshold x a-1< z →
        paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤ switchPrincipalCap r s ξ x := by
  let P := Real.log ((1+3*r)^2)
  have hP : 0< P := Real.log_pos (by nlinarith)
  let κ := idealDensity r s
  have hκ : 0<κ := switch_idealDensity_pos hn hr1
  let δ : ℝ := 1/10000
  have hδ : 0<δ := by norm_num [δ]
  let c : ℝ := 2497/10000
  have hc : 0< c := by norm_num [c]
  let e : ℝ := 49201/100000
  have he : 0< e := by norm_num [e]
  obtain ⟨A,hA,hBox⟩ := lambda_box_eventually_upper ht hn hr1 (div_pos hδ hP)
  obtain ⟨B,hB,hInv⟩ := paperG_inv_uniform_upper ht hn hr1 hc hδ
  obtain ⟨C,hC,hPair⟩ := paper_lemma_five_tight ht hn hr1
  let D := Real.exp (20000*Real.log 2)
  let X := max B (max C (max (A^3) D))
  refine ⟨X,hB.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x hx a z ha hz
  have hBx : B≤ x := (le_max_left _ _).trans hx
  have hCx : C≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hAx : A^3≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hDx : D≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 := hB.trans_le hBx
  have hx0 := zero_lt_one.trans hx1
  let L := Real.log x
  have hL : 0< L := Real.log_pos hx1
  have hξ0 : ξ≠0 := by rintro rfl; simp [σ] at hr
  have hN : normI (prin ξ)≤ x := (norm_prin ht hn hr.le hs.le).le
  have hAA : A≤ x^(1/3:ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hA) 3) hAx
      (show 0≤(1:ℝ)/3 by norm_num)
    rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans hA)] at h
    norm_num [Real.rpow_one] at h
    exact h
  have hUpper := paperSwitchM_le_pair_sum ht hn hr1 ξ hr hs hx1 hAA
    (fun {_ _ o} hW hH harea _=> hBox (o:=o) hW hH harea)
  change paperSwitchM ht hn ξ hr hs≤(1/P+δ/P)*x*paperPairNormSum ξ x at hUpper
  have hM : paperSwitchM ht hn ξ hr hs≤((1+δ)/P)*x*(e/L) := by
    rw [add_div]
    exact hUpper.trans (mul_le_mul_of_nonneg_left (hPair x hCx ξ).le (by positivity))
  have hL0 : 20000*Real.log 2≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hDx
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hα : (999/4000:ℝ)≤1/4-a/2 := by linarith
  have hE : 2≤ paperSwitchThreshold x a := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),paperSwitchThreshold,Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hα hL.le
    linarith only [h,hL0,h2]
  have hz1 : 1≤ z := by linarith
  have hZ : c*L≤ Real.log z := by
    have h := paperSwitchThreshold_repair_log hx0 hE hz
    have hh := mul_le_mul_of_nonneg_right hα hL.le
    dsimp [c]
    linarith only [h,hh,hL0]
  have hZ0 : 0< Real.log z := (mul_pos hc hL).trans_le hZ
  have hhInv := hInv x hBx ξ hξ0 hN z hz1 hZ
  let F := paperSwitchSingularFactor ξ
  have hF : 0< F := paperSwitchSingularFactor_pos ξ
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
theorem switched_formula_thirteen_principal_cap {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤ x → ∀ a z : ℝ, 0≤ a → a≤1/2000 → 1≤ z → paperSwitchThreshold x a-1< z →
      z≤ paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
          paperSigmaFour ht hn ξ hr hs x z := by
  obtain ⟨X,hX,hM⟩ := paperSwitchM_over_G_upper ht hn hr1
  refine ⟨X,hX,?_⟩
  intro ξ hParity hr hs x hx a z ha ha' hz₁ hzₗ hzᵤ hzN
  have hx₁ := hX.trans_le hx
  have hz₃ := hzᵤ.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have hz₂ := (paperSwitchThreshold_sq_le_sqrt hx₁.le ha (zero_le_one.trans hz₁) hzᵤ).2
  have hsqrt : Real.sqrt x≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hx₁.le)
  have h := switched_paperRho_sigma_three_closed ht hn hr1 ξ hParity hr hs z hz₁ hzN hx₁ hz₃ (hz₂.trans hsqrt)
  have hMain := hM ξ hr hs hx a z ha' hzₗ
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
      paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 + paperSigmaFour ht hn ξ hr hs x z at h
  change paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤ switchPrincipalCap r s ξ x at hMain
  linarith only [h,hMain]

end Zsqrt3Chen.HinzSwitch

end
section
namespace Zsqrt3Chen.HinzSwitch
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
  have hd : 0< D := by dsimp [D]; exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Rˣ))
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
noncomputable def nonprincipalCombinedMass {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  if hq : q≠⊥ then
    letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
    letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
    letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
    ‖∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ),
      χ⁻¹ (Ideal.Quotient.mk q ξ)*switchedCharSum ht hn ξ hr hs x χ‖
  else 0

set_option maxHeartbeats 900000 in
theorem switched_centered_combined_bound {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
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
noncomputable def paperSigmaFourCombined {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    nonprincipalCombinedMass ht hn ξ hr hs x q

set_option maxHeartbeats 900000 in
theorem paperSigmaFourCombined_eq {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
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
theorem switched_paperRho_sigma_combined_bound {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1≤ z)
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
  exact (switched_paperRho_optimal_bound ht hn ξ hParity hr hs z hz hzN hx).trans
    ((add_le_add_right hErr (M/paperG ξ ⊤ z)).trans_eq (add_assoc _ _ _).symm)

set_option maxHeartbeats 900000 in
theorem switched_formula_thirteen_exact_sigma {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤ x → ∀ a z : ℝ, 0≤ a → a≤1/2000 → 1≤ z → paperSwitchThreshold x a-1< z →
      z≤ paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
          paperSigmaFourCombined ht hn ξ hr hs x z := by
  obtain ⟨X,hX,hM⟩ := paperSwitchM_over_G_upper ht hn hr1
  refine ⟨X,hX,?_⟩
  intro ξ hParity hr hs x hx a z ha ha' hz₁ hzₗ hzᵤ hzN
  have hx₁ := hX.trans_le hx
  have hz₃ := hzᵤ.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have hz₂ := (paperSwitchThreshold_sq_le_sqrt hx₁.le ha (zero_le_one.trans hz₁) hzᵤ).2
  have hsqrt : Real.sqrt x≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hx₁.le)
  have h := switched_paperRho_sigma_combined_bound ht hn ξ hParity hr hs z hz₁ hzN hx₁
  have h₃ := paper_sigma_three_bound ht hn hr1 ξ hr hs hx₁ hz₃ (hz₂.trans hsqrt)
  have hM' := hM ξ hr hs hx a z ha' hzₗ
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
      paperSigmaThree ht hn ξ hr hs x z + paperSigmaFourCombined ht hn ξ hr hs x z at h
  change paperSigmaThree ht hn ξ hr hs x z≤ paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 at h₃
  change paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤ switchPrincipalCap r s ξ x at hM'
  linarith only [h,h₃,hM']


set_option maxHeartbeats 900000 in
theorem nonprincipalCombinedMass_printed {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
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
theorem paperSigmaFourCombined_le_majorant {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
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


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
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
  have hy0 : 0≤ y := hy.1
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

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzWeightedFinalBridge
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

def positiveTraceNorm (p : GZ) : Prop := 0<2*p.re+6 * p.im ∧ 0< QuadraticAlgebra.norm p

theorem good_box_gives_representation {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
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
      have hT : ((2*p.re+6 * p.im:ℤ):ℝ)=σ r p+σ s p := by
        push_cast; unfold σ; linear_combination -(p.im:ℝ)*ht
      refine ⟨?_,?_⟩
      · exact_mod_cast (show (0:ℝ)<((2*p.re+6 * p.im:ℤ):ℝ) by rw [hT]; positivity)
      · exact_mod_cast (show (0:ℝ)<((QuadraticAlgebra.norm p:ℤ):ℝ) by
          rw [σ_norm ht hn]; exact mul_pos h1 h2)
  exact ⟨ξ-β,β,tp _ hpr hps,tp _ hbr hbs,Ideal.isPrime_of_prime hPrime,
    prime_or_two_primes_of_factor_count (prin_ne hb0) hl hu,by ring⟩


theorem direct_count_from_actual_switch {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r) :
    ∃ X : ℝ, 1< X ∧ ∀ (ξ : GZ) (hParity : (⟨0,1⟩ : GZ) ∣ ξ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      let z := lemma2PaperZ x
      let S := directComplementSifted ht hn ξ hr hs z
      let δ := paperThirdSlack x
      X≤ x → ∀ a u : ℝ, 0≤ a → a≤1/2000 → 1≤ u → paperSwitchThreshold x a-1< u →
        u≤ paperSwitchThreshold x a → (∀ I : Id,normI I≠u) →
      (S.card:ℝ) - (∑ p∈lemma2PaperPrimes ξ x,(((S.filter (fun β=> p∣prin β)).card):ℝ))/2
      - ((1+2*δ)*(switchPrincipalCap r s ξ x
        +paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5+
          paperSigmaFourCombined ht hn ξ hr hs x u)+2*x^(1-δ/4))/2
      - directExceptionBudget x z (Real.sqrt x) ≤ (directGoodComplement ht hn ξ hr hs).card := by
  obtain ⟨X,hX,hSwitch⟩ := switched_formula_thirteen_exact_sigma ht hn hr1
  obtain ⟨Y,hY,hSigma⟩ := paper_sigma_one_full_eventual ht hn hr1
  refine ⟨max X Y,hX.trans_le (le_max_left _ _),?_⟩
  intro ξ hParity hr hs x z S δ hx a u ha ha' hu hul huu huN
  have hX' := (le_max_left X Y).trans hx
  have hY' := (le_max_right X Y).trans hx
  have hx₁ := hX.trans_le hX'
  have hU := huu.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have h₁ := direct_box_weighted_bound ht hn hr1 ξ hr hs hx₁
  dsimp only at h₁
  rw [small_rows_transpose] at h₁
  have h₂ := triple_rows_le_sigma_one ht hn ξ hr hs (z:=z) hx₁
  have h₃ := hSigma ξ hr hs u hY' hu hU
  have h₄ := hSwitch ξ hParity hr hs hX' a u ha ha' hu hul huu huN
  have hδ : 0≤δ := by dsimp [δ,paperThirdSlack]; positivity
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0≤1+2*δ by linarith)
  dsimp [x,z,S,δ] at *
  linarith only [h₁,h₂,h₃,h₅]

end Zsqrt3Chen.HinzWeightedFinalBridge

end
