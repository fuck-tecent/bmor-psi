import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part027
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part022
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part015
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part037
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part014

section
namespace GoldbachDot.HinzConductorMultiplicity
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzTotientCharge HinzGeneralTotient
open HinzIdealConvergence GoldenDirectSieve GoldenTypeI
open scoped Classical BigOperators
set_option maxHeartbeats 800000 in
noncomputable def CΦ : ℝ := 240*(3+1/Real.log 2)

set_option maxHeartbeats 800000 in
theorem harmonic_totient {r s Y : ℝ} (tr : r+s=1) (nm : r*s= -1) (hr : 1<r)
    (hy : 1≤Y) (S : Finset (Ideal GI)) (hS : ∀ I∈S,I≠⊥ ∧ normI I≤Y) :
    ∑ I∈S,(phi I:ℝ)⁻¹≤CΦ*(1+Real.log Y) := by
  let B:=bounded Y
  let T:=S.sigma divs
  let F (j : (i : Ideal GI) × Ideal GI):Ideal GI×Ideal GI := (j.2,quotI j.1 j.2)
  let cost (b : Ideal GI×Ideal GI):=v b.1*(normI b.2)⁻¹
  have h0 : 0≤Y := zero_le_one.trans hy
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
    have ha : u.1=v.1 := (hb hu).1.trans ((congrArg (fun p : Ideal GI×Ideal GI=>p.1*p.2) he).trans (hb hv).1.symm)
    exact Sigma.ext ha (heq_of_eq h1)
  have hsub : T.image F⊆B ×ˢ B := by
    intro b hb'; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb'; exact Finset.mem_product.mpr (hb hj).2
  have hcost (j : (i : Ideal GI) × Ideal GI) (hj : j∈T) : w j.2/normI j.1=cost (F j) := by
    have hn:=congrArg normI (hb hj).1
    rw [normI_mul] at hn
    dsimp [cost,F,v] at hn ⊢; rw [hn]; ring
  have hrow (I) (hi : I∈S) : (phi I:ℝ)⁻¹≤∑ d∈divs I,w d/normI I := by
    rw [←Finset.sum_div]
    have h:=totient_charge I (hS I hi).1
    have den:=zero_lt_one.trans_le (normI_ge_one (hS I hi).1)
    apply (le_div_iff₀ den).mpr
    simpa only [div_eq_mul_inv,mul_comm] using h
  have hB (i) (h : i∈B) := (mem_bounded h0).mp h
  calc
    _ ≤ ∑ i∈S,∑ d∈divs i,w d/normI i := Finset.sum_le_sum hrow
    _ = ∑ j∈T,w j.2/normI j.1 := (Finset.sum_sigma S divs (fun j=>w j.2/normI j.1)).symm
    _ = ∑ j∈T,cost (F j) := Finset.sum_congr rfl hcost
    _ = ∑ b∈T.image F,cost b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b∈B ×ˢ B,cost b := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b hb' _=>
      mul_nonneg (v_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB b.2 (Finset.mem_product.mp hb').2).1))))
    _ = (∑ d∈B,v d)*(∑ h∈B,(normI h)⁻¹) := by rw [Finset.sum_product,Finset.sum_mul]; exact Finset.sum_congr rfl (by intro d _; simp [cost,Finset.mul_sum])
    _ ≤ 30*(8*(3+1/Real.log 2)*(1+Real.log Y)) := mul_le_mul (sum_le_thirty tr nm hr hy B hB)
      (harmonic_ideal tr nm hr hy B hB) (Finset.sum_nonneg (fun h hh=>inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB h hh).1)))) (by norm_num)
    _ = _ := by dsimp [CΦ]; ring

 

set_option maxHeartbeats 800000 in
theorem conductor_multiples {r s Q : ℝ} (tr : r+s=1) (nm : r*s= -1) (hr : 1<r)
    (hQ : 1≤Q) (d : Ideal GI) (hd : d≠⊥) (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥ ∧ normI q≤Q ∧ d∣q) :
    ∑ q∈S,(phi q:ℝ)⁻¹≤ (CΦ*(1+Real.log Q))/(phi d:ℝ) := by
  let f (q : Ideal GI):=quotI q d
  have hs (q) (hm : q∈S) : q=d*f q := quotI_spec (Ideal.dvd_iff_le.mp (hS q hm).2.2)
  have hspec (q) (hm : q∈S) : f q≠⊥ ∧ normI (f q)≤Q := by
    have hq:=hS q hm; have hdv : f q∣q := ⟨d,(hs q hm).trans (mul_comm _ _)⟩
    exact ⟨fun he=>hq.1 ((hs q hm).trans (by rw [he]; exact mul_zero d)),(normI_le_of_dvd hq.1 hdv).trans hq.2.1⟩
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
end GoldbachDot.HinzConductorMultiplicity

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve
open HinzConductorMultiplicity UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem mem_sfBounded_of_dvd {X : ℝ} (hX : 0≤X) {d q : Id}
    (hq : q∈sfBounded X) (hd : d∣q) : d∈sfBounded X := by
  obtain ⟨hqB,hqsf⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq₀,hqN⟩ := (mem_bounded hX).mp hqB
  have hd₀ : d≠⊥ := by
    intro h
    rw [h,←Ideal.zero_eq_bot] at hd
    exact hq₀ (zero_dvd_iff.mp hd)
  have hds : sf d := Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hd₀ hq₀).mp hd) hqsf
  exact Finset.mem_filter.mpr ⟨(mem_bounded hX).mpr ⟨hd₀,(normI_le_of_dvd hq₀ hd).trans hqN⟩,hds⟩

theorem sf_totient_color_step {r s X : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hX : 1≤X) (m : ℕ) :
    (∑ q ∈ sfBounded X, weight (m+1) q / (phi q:ℝ)) ≤
      (CΦ*(1+Real.log X)) * (∑ q ∈ sfBounded X,weight m q / (phi q:ℝ)) := by
  let S := sfBounded X
  let A := CΦ*(1+Real.log X)
  have hX₀ := zero_le_one.trans hX
  have hS (q : Id) (hq : q∈S) : q≠⊥ ∧ normI q≤X :=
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
      (S.filter (fun q=>d∣q)) (by
        intro q hq
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
        exact ⟨(hS q ha).1,(hS q ha).2,hb⟩)
    have hw : 0≤weight m d := by unfold weight; positivity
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

theorem sf_totient_color_log {r s X : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hX : 1≤X) {m : ℕ} (hm : 1≤m) :
    (∑ q ∈ sfBounded X, weight m q / (phi q:ℝ)) ≤ (CΦ*(1+Real.log X))^m := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogX := Real.log_nonneg hX
  have hA : 0≤CΦ*(1+Real.log X) := by unfold CΦ; positivity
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzImprimitiveError
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzBadPrimePowers HinzFiniteConductor GoldenTypeI
open UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable def powers (A : Finset GI) (p : Ideal GI) :=
  A.filter fun n=> ∃ k : ℕ, prin n=p^(k+1)

theorem prime_log_sum {q : Ideal GI} (hq : q≠⊥) :
    ∑ p∈(normalizedFactors q).toFinset,Real.log (normI p) ≤ Real.log (normI q) := by
  rw [log_norm_prime_powers q hq]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Multiset.mem_toFinset.mp hp
  have hlog:=Real.log_nonneg (normI_ge_one (prime_of_normalized_factor p hp').ne_zero)
  have hc : 1≤(normalizedFactors q).count p := Multiset.count_pos.mpr hp'
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_mul_of_one_le_left hlog (by exact_mod_cast hc)

theorem norm_char_le_one {R : Type*} [CommRing R] [Finite R] (χ : MulChar R ℂ) (x : R) :
    ‖χ x‖≤1 := by
  let : Fintype R := Fintype.ofFinite R
  by_cases h : IsUnit x
  · obtain ⟨v,hv⟩ := h
    have hh := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity v)
    rw [MulChar.coe_equivToUnitHom,hv] at hh
    exact hh.le
  · simp [MulChar.map_nonunit χ h]

 


theorem imprimitive_error {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hH : 0<H)
    (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI)
    (hA : ∀ n∈A,0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H)
    {q d : Ideal GI} (hq : q≠⊥) (h : q≤d) {χ : MulChar (GI ⧸ q) ℂ}
    {ψ : MulChar (GI ⧸ d) ℂ} (hc : Induces h χ ψ) :
    ‖(∑ n∈A,(lambdaI (prin n):ℂ)*χ (Ideal.Quotient.mk q n))-
      (∑ n∈A,(lambdaI (prin n):ℂ)*ψ (Ideal.Quotient.mk d n))‖ ≤ (K:ℝ)^2*Real.log (normI q) := by
  let P:=(normalizedFactors q).toFinset
  have hp {p : Ideal GI} (hm : p∈P) : Prime p := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hm)
  have hl {p : Ideal GI} (hm : p∈P) := Real.log_nonneg (normI_ge_one (hp hm).ne_zero)
  have hd : d≠⊥ := by rintro rfl; exact hq (le_bot_iff.mp h)
  letI : Finite (GI ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let cost (n : GI) (p : Ideal GI) := if n∈powers A p then Real.log (normI p) else 0
  have hcost (n : GI) {p : Ideal GI} (hm : p∈P) : 0≤cost n p := by dsimp [cost]; split <;> simp [hl hm]
  let diff (n : GI) : ℂ := (lambdaI (prin n):ℂ)*χ (Ideal.Quotient.mk q n)-
    (lambdaI (prin n):ℂ)*ψ (Ideal.Quotient.mk d n)
  have hpoint (n : GI) (hn : n∈A) : ‖diff n‖ ≤ ∑ p∈P,cost n p := by
    by_cases hu : IsUnit (Ideal.Quotient.mk q n)
    · simp [diff,induces_apply_unit h hc n hu,Finset.sum_nonneg (fun p hm=>hcost n hm)]
    by_cases hpow : ∃ p : Ideal GI, Prime p ∧ ∃ k : ℕ, prin n=p^(k+1)
    · obtain ⟨p,hp',k,he⟩:=hpow
      have hdvd := nonunit_prime_support hq hp' he hu
      have hmem : p∈P := Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hq).mpr
        ⟨(Ideal.prime_iff_isPrime hp'.ne_zero).mp hp', Ideal.dvd_iff_le.mp hdvd⟩)
      have hpow' : n∈powers A p := Finset.mem_filter.mpr ⟨hn,k,he⟩
      have H:=Finset.single_le_sum (f:=cost n) (fun p hm=>hcost n hm) hmem
      simp only [cost,if_pos hpow'] at H
      dsimp only [diff]
      rw [he,lambdaI_power p hp' k,MulChar.map_nonunit χ hu,mul_zero,zero_sub,norm_neg,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hl hmem)]
      exact (mul_le_of_le_one_right (hl hmem) (norm_char_le_one ψ _)).trans H
    · have hv : lambdaI (prin n)=0 := by rw [lambdaI,dif_neg hpow]
      simp [diff,hv,Finset.sum_nonneg (fun p hm=>hcost n hm)]
  have hrow (p) (hm : p∈P) : ∑ n∈A,cost n p ≤ (K:ℝ)^2*Real.log (normI p) := by
    have hsub : powers A p ⊆ A := Finset.filter_subset _ _
    have hh:=fixed_prime_box_count tr nm hH K hK (powers A p) p (hp hm) (by
      intro n hn; obtain ⟨ha,he⟩:= Finset.mem_filter.mp hn; exact ⟨he,hA n ha⟩)
    have heq : ∑ n∈A,cost n p=∑ n∈powers A p,cost n p := (Finset.sum_subset hsub (by
      intro n hn hno; simp [cost,hno])).symm
    rw [heq]
    calc
      _ = ∑ _n∈powers A p,Real.log (normI p) := Finset.sum_congr rfl (fun n hn=>if_pos hn)
      _ = ((powers A p).card:ℝ)*Real.log (normI p) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show (powers A p).card ≤ K^2 by simpa [pow_two] using hh)) (hl hm)
  rw [←Finset.sum_sub_distrib]
  calc
    ‖∑ n∈A,diff n‖ ≤ ∑ n∈A,‖diff n‖ := norm_sum_le _ _
    _ ≤ ∑ n∈A,∑ p∈P,cost n p := Finset.sum_le_sum hpoint
    _ = ∑ p∈P,∑ n∈A,cost n p := Finset.sum_comm
    _ ≤ ∑ p∈P,(K:ℝ)^2*Real.log (normI p) := Finset.sum_le_sum hrow
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (prime_log_sum hq) (sq_nonneg _)
end GoldbachDot.HinzImprimitiveError

end

section
namespace GoldbachDot.HinzSwitch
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

 
noncomputable def paperSigmaThree {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    principalNonunitMass htr hnm ξ hr hs x q

theorem paperSigmaThree_eq {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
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

theorem paper_sigma_three_bound {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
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
  have hC : 0≤C := by dsimp [C]; positivity
  have hW : 0≤W := by dsimp [W]; positivity
  have hqN (q : Id) (hq : q∈B) : normI q≤x := (mem_selbergBigLevel.mp hq).2.trans hz₂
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

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzTypeIIReindex
open HinzVaughan HinzDivisorMoment HinzTypeIICoefficient HinzTypeIIBlock GoldenTypeI HinzBilinearIdeal
open scoped Classical BigOperators

noncomputable def aSupport {r s M : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr : 1<r)
    (hM : 0<M) (I : Finset (Ideal GI)) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M) :
    Support r s where
  I := ⊤
  hI := top_ne_bot
  S := I.image (rep htr hnm hr)
  hmem := by simp
  X := 3*Real.sqrt M
  Y := Real.sqrt M
  hx := by positivity
  hy := Real.sqrt_pos.mpr hM
  inside := by
    intro a ha; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have h := rep_spec htr hnm hr (hI j hj).1
    have h' := rep_band htr hnm hr hM (hI j hj).1 (hI j hj).2.1 (hI j hj).2.2
    exact ⟨h.2.1,h.2.2.1,h'.2.1,h'.2.2.2⟩

noncomputable def bSupport {r s M W H : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hM : 0<M) (hW : 0<W) (hH : 0<H) : Support r s where
  I := ⊤
  hI := top_ne_bot
  S := cellPoints htr hnm 0 0 (W:=2*W/Real.sqrt M) (H:=6*H/Real.sqrt M) (by positivity) (by positivity)
  hmem := by simp
  X := 2*W/Real.sqrt M
  Y := 6*H/Real.sqrt M
  hx := by positivity
  hy := by positivity
  inside := by
    intro b hb
    have h := (mem_cellPoints ..).mp hb
    simp only [inCell,zero_add] at h
    exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

theorem raw_fiber {r s M W H ξ η : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr : 1<r)
    (hM : 0<M) (hW : 0<W) (hH : 0<H) {i : Ideal GI}
    (hi : i≠⊥) (hlo : M/2≤normI i) (hhi : normI i≤M)
    (hξ : ξ≤W) (hη : η≤H) (F : GI→ℂ) :
    (∑ n∈(cutoffPoints htr hnm 0 0 hW hH ξ η).filter (·∈i),F n) =
    ∑ b∈(bSupport htr hnm hM hW hH).S,
      if σ r (rep htr hnm hr i*b)≤ξ ∧ σ s (rep htr hnm hr i*b)≤η then
        F (rep htr hnm hr i*b) else 0 := by
  let a := rep htr hnm hr i
  let B := bSupport htr hnm hM hW hH
  let C := B.S.filter (fun b=>σ r (a*b)≤ξ ∧ σ s (a*b)≤η)
  let T := (cutoffPoints htr hnm 0 0 hW hH ξ η).filter (·∈i)
  have hspec := rep_spec htr hnm hr hi
  have hpr : prin a=i := hspec.1
  have har : 0<σ r a := hspec.2.1
  have has : 0<σ s a := hspec.2.2.1
  have hband := rep_band htr hnm hr hM hi hlo hhi
  have ha1 : Real.sqrt M/2≤σ r a := hband.1
  have ha2 : Real.sqrt M/6≤σ s a := hband.2.2.1
  have hsM : 0<Real.sqrt M := Real.sqrt_pos.mpr hM
  have hr' : r*r=1+r := by linear_combination r*htr-hnm
  have hs' : s*s=1+s := by linear_combination s*htr-hnm
  have hcut (n : GI) : n∈T ↔ (0<σ r n ∧ σ r n≤ξ ∧ 0<σ s n ∧ σ s n≤η) ∧ n∈i := by
    simp only [T,cutoffPoints,Finset.mem_filter,mem_cellPoints,inCell,zero_add]
    constructor
    · rintro ⟨⟨⟨a,_,b,_⟩,c,d⟩,e⟩; exact ⟨⟨a,c,b,d⟩,e⟩
    · rintro ⟨⟨a,c,b,d⟩,e⟩; exact ⟨⟨⟨a,c.trans hξ,b,d.trans hη⟩,c,d⟩,e⟩
  have hmaps : C.image (a*·)=T := by
    ext n; rw [Finset.mem_image,hcut]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hb,hx,hy⟩ := Finset.mem_filter.mp hb
      have H := B.inside b hb
      refine ⟨⟨?_,hx,?_,hy⟩,?_⟩
      · rw [σ_mul hr']; exact mul_pos har H.1
      · rw [σ_mul hs']; exact mul_pos has H.2.1
      · rw [←hpr]; exact Ideal.mem_span_singleton.mpr (dvd_mul_right a b)
    · rintro ⟨⟨hx,hx',hy,hy'⟩,hni⟩
      have hdiv : a∣n := Ideal.mem_span_singleton.mp (show n∈prin a from hpr.symm ▸ hni)
      obtain ⟨b,hba⟩ := hdiv
      subst n
      have hbr : 0<σ r b := pos_of_mul_pos_right (by rwa [←σ_mul hr']) har.le
      have hbs : 0<σ s b := pos_of_mul_pos_right (by rwa [←σ_mul hs']) has.le
      have hbr' : σ r b≤2*W/Real.sqrt M := by
        apply (le_div_iff₀ hsM).mpr
        rw [σ_mul hr'] at hx'
        nlinarith [mul_le_mul_of_nonneg_right ha1 hbr.le]
      have hbs' : σ s b≤6*H/Real.sqrt M := by
        apply (le_div_iff₀ hsM).mpr
        rw [σ_mul hs'] at hy'
        nlinarith [mul_le_mul_of_nonneg_right ha2 hbs.le]
      refine ⟨b,Finset.mem_filter.mpr ⟨?_,hx',hy'⟩,rfl⟩
      apply (mem_cellPoints (L:=0) (V:=0) htr hnm (W:=2*W/Real.sqrt M) (H:=6*H/Real.sqrt M) (by positivity) (by positivity) b).mpr
      simpa only [inCell,zero_add] using And.intro hbr (And.intro hbr' (And.intro hbs hbs'))
  have ha0 : a≠0 := by rintro hzero; rw [hzero] at har; simp [σ] at har
  change (∑ n∈T,F n) = _
  rw [←hmaps,Finset.sum_image (fun _ _ _ _ he=>mul_left_cancel₀ ha0 he)]
  exact Finset.sum_filter ..

theorem quotient_prin {a b : GI} (ha : a≠0) : quotI (prin (a*b)) (prin a)=prin b := by
  have h : prin (a*b)=prin a*prin b := (Ideal.span_singleton_mul_span_singleton ..).symm
  have hd : prin (a*b)≤prin a := h ▸ Ideal.mul_le_left
  exact mul_left_cancel₀ (prin_ne ha) ((quotI_spec hd).symm.trans h)

 
noncomputable def rawBlock {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (I : Finset (Ideal GI)) (U ξ η : ℝ) (χ : GI→ℂ) :=
  ∑ n∈cutoffPoints htr hnm 0 0 hW hH ξ η,
    ∑ j∈I,if n∈j then
      (lambdaI j:ℂ)*(betaCoeff U (quotI (prin n) j):ℂ)*χ n else 0

theorem factor_raw {ι : Type*} [Fintype ι] (F : Family ι) {r s W H M : ℝ}
    (htr : r+s=1) (hnm : r*s= -1) (hr : 1<r) (hM : 0<M) (hW : 0<W) (hH : 0<H)
    (I : Finset (Ideal GI)) (hI : ∀ j∈I,j≠⊥ ∧ M/2≤normI j ∧ normI j≤M)
    (U ξ η : ℝ) (hξ : ξ≤W) (hη : η≤H) (p : Index F) :
    rawBlock htr hnm hW hH I U ξ η (char F p) =
    hypSum F (aSupport htr hnm hr hM I hI) (bSupport htr hnm hM hW hH) aCoeff (bCoeff U) p (ξ,η) := by
  have hinj : Set.InjOn (rep htr hnm hr) I := by
    intro a ha b hb he
    rw [←(rep_spec htr hnm hr (hI a ha).1).1,←(rep_spec htr hnm hr (hI b hb).1).1,he]
  unfold rawBlock hypSum HinzBilinearAux.boxSum
  rw [Finset.sum_comm]
  change _ = ∑ a∈I.image (rep htr hnm hr), _
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.sum_filter]
  rw [raw_fiber htr hnm hr hM hW hH (hI j hj).1 (hI j hj).2.1 (hI j hj).2.2 hξ hη]
  apply Finset.sum_congr rfl
  intro b hb
  let a := rep htr hnm hr j
  have hpr : prin a=j := (rep_spec htr hnm hr (hI j hj).1).1
  have ha0 : a≠0 := by
    have ha : 0<σ r a := (rep_spec htr hnm hr (hI j hj).1).2.1
    rintro h; rw [h] at ha; simp [σ] at ha
  have hq : quotI (prin (a*b)) j=prin b := by rw [←hpr,quotient_prin ha0]
  change (if σ r (a*b)≤ξ ∧ σ s (a*b)≤η then _ else _) =
    (if σ r (a*b)≤ξ ∧ σ s (a*b)≤η then _ else _)
  change (if σ r (a*b)≤ξ ∧ σ s (a*b)≤η then (lambdaI j:ℂ)*(betaCoeff U (quotI (prin (a*b)) j):ℂ)*char F p (a*b) else 0) =
    (if σ r (a*b)≤ξ ∧ σ s (a*b)≤η then aCoeff a*bCoeff U b*char F p (a*b) else 0)
  simp only [aCoeff,bCoeff,hq,hpr]
end GoldbachDot.HinzTypeIIReindex

end
