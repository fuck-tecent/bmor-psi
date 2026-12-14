import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part015
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part023
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part026
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part025

section
namespace RootTwoDot.HinzGeneralTotient
open HinzVaughan HinzDivisorEnergy HinzBadPrimePowers GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators

theorem phi_prime_power_density {p : Ideal GI} (hp : Prime p) {k : ℕ} (hk : k≠0) :
    (phi (p^k):ℝ)/normI (p^k)=1-(normI p)⁻¹ := by
  let A:=GI ⧸ p^k
  let B:=GI ⧸ p
  let red : A →+* B :=Ideal.Quotient.factor (Ideal.pow_le_self hk)
  let : p.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let : Finite A := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero k hp.ne_zero)
  let : Finite B := Ring.HasFiniteQuotients.finiteQuotient hp.ne_zero
  have hunit (a : A) : IsUnit a ↔ red a≠0 := by
    obtain ⟨n,rfl⟩:=Ideal.Quotient.mk_surjective a
    exact (Ideal.Quotient.isUnit_mk_pow_iff_notMem p hk).trans Ideal.Quotient.eq_zero_iff_mem.not.symm
  let e : Aˣ ≃ {a:A // red a≠0} := Equiv.ofBijective
    (fun u=>⟨(u:A),(hunit u).mp u.isUnit⟩) ⟨fun _ _ he=>Units.ext (congrArg Subtype.val he),
    fun a=>by obtain ⟨u,hu⟩:=(hunit a).mpr a.2; exact ⟨u,Subtype.ext hu⟩⟩
  let M:=red.toAddMonoidHom.ker
  have hf : Nat.card M * Nat.card B=Nat.card A :=
    AddSubgroup.card_ker_mul_card_of_surjective (f:=red.toAddMonoidHom) (Ideal.Quotient.factor_surjective (Ideal.pow_le_self hk))
  have htt := Nat.card_congr (Equiv.sumCompl (fun a : A=>red a=0))
  rw [Nat.card_sum,←Nat.card_congr e] at htt
  change Nat.card M+phi (p^k)=Nat.card A at htt
  have H1 : (Nat.card M:ℝ)*normI p=normI (p^k) := by unfold normI; exact_mod_cast hf
  have H2 : (Nat.card M:ℝ)+(phi (p^k):ℝ)=normI (p^k) := by unfold normI; exact_mod_cast htt
  have hN := zero_lt_one.trans_le (normI_ge_one (pow_ne_zero k hp.ne_zero))
  have hpN:=zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  field_simp [hN.ne',hpN.ne']
  linear_combination (normI p)*H2-H1

noncomputable def support (I : Ideal GI) := (normalizedFactors I).toFinset
theorem support_prime {p I : Ideal GI} (h : p∈support I) : Prime p :=
  prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)

theorem phi_density (I : Ideal GI) (hi : I≠⊥) :
    (phi I:ℝ)/normI I=∏ p∈support I,(1-(normI p)⁻¹) := by
  let m:=normalizedFactors I
  let S:=support I
  let k (p : S):=m.count p.val
  have he : ∏ p:S,p.val^k p=I := by
    rw [Finset.prod_coe_sort S (fun p=>p^m.count p)]
    exact (Finset.prod_multiset_count m).symm.trans (Ideal.prod_normalizedFactors_eq_self hi)
  let F := IsDedekindDomain.quotientEquivPiOfProdEq I (fun p:S=>p.val) k (fun p=>support_prime p.2)
    (fun _ _ h=>Subtype.coe_injective.ne h) he
  let E := (Units.mapEquiv F.toMulEquiv).trans
    (@MulEquiv.piUnits S (fun p=>GI ⧸ p.val^(k p)) (fun _=>inferInstance))
  have h1 : phi I=∏ p:S,phi (p.val^k p) := (Nat.card_congr E.toEquiv).trans Nat.card_pi
  have h2 : Nat.card (GI ⧸ I)=∏ p:S,Nat.card (GI ⧸ p.val^k p) := (Nat.card_congr F.toEquiv).trans Nat.card_pi
  dsimp only [normI]
  rw [h1,h2,Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib]
  rw [←Finset.prod_coe_sort S (fun p=>1-(Nat.card (GI ⧸ p):ℝ)⁻¹)]
  apply Finset.prod_congr rfl; intro p _
  exact phi_prime_power_density (support_prime p.2) (Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp p.2)))

theorem phi_supermultiplicative {d h : Ideal GI} (hd : d≠⊥) (hh : h≠⊥) :
    (phi d:ℝ)*(phi h:ℝ)≤(phi (d*h):ℝ) := by
  let f (p : Ideal GI):=1-(normI p)⁻¹
  have hs : support (d*h)=support d ∪ support h := by
    simp only [support,normalizedFactors_mul hd hh,Multiset.toFinset_add]
  have h0 (p : Ideal GI) (hp : Prime p) : 0≤f p := sub_nonneg.mpr (inv_le_one_of_one_le₀ (normI_ge_one hp.ne_zero))
  have hi0 : 0≤∏ p∈support (d*h),f p := Finset.prod_nonneg (fun p hm=>h0 p (support_prime hm))
  have hi1 : ∏ p∈support d∩support h,f p ≤ 1 := by
    have H := Finset.prod_le_prod₀ (s:=support d∩support h) (fun p hm=>h0 p
      (support_prime (Finset.mem_inter.mp hm).1)) (g:=fun _=>1) (fun p hm=>sub_le_self _ (inv_nonneg.mpr
      (zero_le_one.trans (normI_ge_one (support_prime (Finset.mem_inter.mp hm).1).ne_zero))))
    simpa using H
  have he:=(Finset.prod_union_inter (s₁:=support d) (s₂:=support h) (f:=f))
  have hprod : (∏ p∈support d,f p)*(∏ p∈support h,f p)≤∏ p∈support (d*h),f p := by
    rw [←he,←hs]; exact mul_le_of_le_one_right hi0 hi1
  change (∏ p∈support d,(1-(normI p)⁻¹))*(∏ p∈support h,(1-(normI p)⁻¹))≤∏ p∈support (d*h),(1-(normI p)⁻¹) at hprod
  rw [←phi_density d hd,←phi_density h hh,←phi_density (d*h) (mul_ne_zero hd hh),normI_mul,div_mul_div_comm] at hprod
  exact (div_le_div_iff_of_pos_right (mul_pos (zero_lt_one.trans_le (normI_ge_one hd))
    (zero_lt_one.trans_le (normI_ge_one hh)))).mp hprod
end RootTwoDot.HinzGeneralTotient

end

section
namespace RootTwoDot.HinzTotientCharge
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzBadPrimePowers HinzGeneralTotient GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable def w (I : Ideal GI) := (Real.sqrt (normI I))⁻¹
theorem w_nonneg (I : Ideal GI) : 0≤w I := inv_nonneg.mpr (Real.sqrt_nonneg _)
theorem w_mul (I J : Ideal GI) : w (I*J)=w I*w J := by
  rw [w,normI_mul,Real.sqrt_mul (by unfold normI; positivity),mul_inv]; rfl
theorem w_prod (U : Finset (Ideal GI)) : w U.val.prod = ∏ p∈U,w p := by
  induction U using Finset.induction_on with
  | empty => simp [w,normI,←Ideal.absNorm_eq_natCard]
  | insert a U h ih => simp only [Finset.insert_val_of_notMem h, Multiset.prod_cons, Finset.prod_insert h,w_mul,ih]
theorem local_charge {p : Ideal GI} (hp : Prime p) (hne : p ≠ P₂) : (1-(normI p)⁻¹)⁻¹≤1+w p := by
  let n:=normI p
  have hn : 3≤n := three_le_norm_of_ne_P₂ hp hne
  have hn' : 0<n := by linarith
  have hsu : Real.sqrt n≤n-1 := by
    apply (Real.sqrt_le_iff).mpr ⟨by linarith,?_⟩
    nlinarith [mul_nonneg (by linarith : 0≤n-3) (by linarith : 0≤n)]
  have e : (1-n⁻¹)⁻¹=1+(n-1)⁻¹ := by field_simp [(by linarith : n-1≠0),hn'.ne']; ring
  change (1-n⁻¹)⁻¹≤1+(Real.sqrt n)⁻¹
  rw [e]
  exact add_le_add le_rfl (inv_anti₀ (Real.sqrt_pos.mpr hn') hsu)



theorem totient_charge (I : Ideal GI) (hi : I≠⊥) : normI I/(phi I:ℝ) ≤ 2 * ∑ d∈divs I,w d := by
  let P:=support I
  let F (U : Finset (Ideal GI)):=U.val.prod
  have spec (U : Finset (Ideal GI)) (hu : U∈P.powerset) : normalizedFactors (F U)=U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=I); intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hu (show p∈U from hp))
  have inj : Set.InjOn F (P.powerset : Finset (Finset (Ideal GI))) := by
    intro u hu v hv he; apply Finset.val_inj.mp; rw [←spec u hu,←spec v hv,he]
  have hsub : P.powerset.image F ⊆ divs I := by
    intro j hj; obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hj
    apply (mem_divs hi).mpr
    have hnon : F U≠0 := by
      apply Multiset.prod_ne_zero
      intro hzero
      exact (support_prime (Finset.mem_powerset.mp hU (show (0:Ideal GI)∈U from hzero))).ne_zero rfl
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hnon hi,spec U hU]
    exact (Multiset.le_iff_subset U.nodup).mpr (fun p hp=>Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp)))
  calc
    _ = (∏ p∈P,(1-(normI p)⁻¹))⁻¹ := by rw [←phi_density I hi,inv_div]
    _ = ∏ p∈P,(1-(normI p)⁻¹)⁻¹ := by rw [Finset.prod_inv_distrib]
    _ ≤ 2 * ∏ p∈P,(1+w p) := by
      refine prod_le_prod_one_exception P (fun p => (1-(normI p)⁻¹)⁻¹) (fun p => 1+w p)
        (by norm_num : (1:ℝ) ≤ 2)
        (fun p h => inv_nonneg.mpr (sub_nonneg.mpr
          (inv_le_one_of_one_le₀ (normI_ge_one (support_prime h).ne_zero))))
        (fun p => p = P₂) (fun _ _ _ _ ha hb => ha.trans hb.symm)
        (fun _ h he => local_charge (support_prime h) he) ?_
      intro p _ he
      rw [normI_eq_two_iff.mpr he, show (1-(2:ℝ)⁻¹)⁻¹ = 2 by norm_num]
      linarith [w_nonneg p]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ = ∑ U∈P.powerset,w (F U) := by
          rw [Finset.prod_one_add]
          exact Finset.sum_congr rfl (fun U _ => (w_prod U).symm)
        _ = ∑ d∈P.powerset.image F,w d := (Finset.sum_image inj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => w_nonneg d)
end RootTwoDot.HinzTotientCharge

end

section
namespace RootTwoDot.HinzIdealConvergence
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzTotientCharge GoldenTypeI
open scoped Classical BigOperators

noncomputable def v (I : Ideal GI) := w I / normI I
theorem v_nonneg (I : Ideal GI) : 0≤v I := div_nonneg (w_nonneg _) (by unfold normI; positivity)



theorem geometric_shell {r s : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r) (k : ℕ)
    (S : Finset (Ideal GI)) (hS : ∀ I∈S,I≠⊥ ∧ normI I≤((2:ℝ)^k)^2) :
    ∑ I∈S,v I ≤ 30-26/(2:ℝ)^k := by
  induction k generalizing S with
  | zero =>
    have hc:=card_real tr nm hr (by norm_num : (0:ℝ)<1) S (by simpa using hS)
    have hb (i) (hi : i∈S) : v i≤1 := by
      have hN:=normI_ge_one (hS i hi).1
      have h1 : 1≤Real.sqrt (normI i) := by simpa using Real.sqrt_le_sqrt hN
      apply (div_le_iff₀ (zero_lt_one.trans_le hN)).mpr
      exact (inv_le_one_of_one_le₀ h1).trans (by simpa using hN)
    calc
      _ ≤ ∑ _i∈S,(1:ℝ) := Finset.sum_le_sum hb
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one,pow_zero,div_one]; linarith
  | succ k ih =>
    let m:=(2:ℝ)^k
    have hm : 1≤m := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have hmp:=zero_lt_one.trans_le hm
    let P (i : Ideal GI):=normI i≤m^2
    let T:=S.filter (fun i=>¬P i)
    have hc:=(card_real tr nm hr (by positivity : 0<(m*2)^2) T (by
      intro i hi; simpa only [m,pow_succ (2:ℝ) k] using hS i (Finset.mem_filter.mp hi).1))
    have hc' : (T.card:ℝ)≤13*m^2 := by nlinarith [one_le_pow₀ (n:=2) hm]
    have hv (i) (hi : i∈T) : v i≤1/(m^2*m) := by
      have hN : m^2≤normI i := le_of_not_ge (Finset.mem_filter.mp hi).2
      have hn : 0<normI i := (sq_pos_of_pos hmp).trans_le hN
      have hs : m≤Real.sqrt (normI i) := Real.le_sqrt_of_sq_le hN
      have hsp:=Real.sqrt_pos.mpr hn
      change (Real.sqrt (normI i))⁻¹/normI i≤_
      rw [div_eq_mul_inv,←mul_inv,one_div]
      exact inv_anti₀ (by positivity) (by simpa [mul_comm] using mul_le_mul hN hs hmp.le hn.le)
    have htail : ∑ i∈T,v i≤13/m := by
      calc
        _ ≤ ∑ _i∈T,1/(m^2*m) := Finset.sum_le_sum hv
        _ = (T.card:ℝ)/(m^2*m) := by simp [div_eq_mul_inv]
        _ ≤ (13*m^2)/(m^2*m) := div_le_div_of_nonneg_right hc' (by positivity)
        _ = _ := by field_simp [hmp.ne']
    have hhead:=ih (S.filter P) (fun i hi=>⟨(hS i (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
    rw [←Finset.sum_filter_add_sum_filter_not S P]
    calc
      _ ≤ (30-26/m)+13/m := add_le_add hhead htail
      _ = _ := by rw [pow_succ]; change _=30-26/(m*2); field_simp [hmp.ne']; ring

theorem sum_le_thirty {r s X : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (S : Finset (Ideal GI)) (hS : ∀ I∈S,I≠⊥ ∧ normI I≤X) :
    ∑ I∈S,v I ≤ 30 := by
  obtain ⟨k,hk,_⟩:=choose_dyadic_depth X hX
  have hp : 1≤(2:ℝ)^k := one_le_pow₀ (by norm_num)
  have he:=geometric_shell tr nm hr k S (by
    intro i hi; exact ⟨(hS i hi).1,((hS i hi).2.trans hk.le).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (by positivity : 0≤(2:ℝ)^k)])⟩)
  exact he.trans (sub_le_self _ (by positivity))
end RootTwoDot.HinzIdealConvergence

end

section
namespace RootTwoDot.HinzSieveDimensionOne
open HinzMertensSecond HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch
open Filter
open scoped Classical BigOperators Topology
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def localRatio (q : Id) : ℝ := (1-(sieveNorm q-1)⁻¹)⁻¹

theorem local_log_bound {p : Id} (hp : Prime p) :
    0≤Real.log (localRatio p) ∧ Real.log (localRatio p)≤(normI p)⁻¹+6/(normI p)^2 := by
  let n := sieveNorm p
  have hn3 : 3≤n := three_le_sieveNorm p
  have h0 : 0<n := by linarith
  have h2 : 0<n-2 := by linarith
  have h1 : 0<n-1 := by linarith
  have he : localRatio p=1+(n-2)⁻¹ := by
    unfold localRatio
    change (1-(n-1)⁻¹)⁻¹=_
    have hd : 1-(n-1)⁻¹=(n-2)/(n-1) := by field_simp; ring
    rw [hd,inv_div]
    field_simp; ring
  rw [he]
  refine ⟨Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr h2.le)),?_⟩
  have hp0 : 0 < normI p := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  have hpn : normI p ≤ n := normI_le_sieveNorm p
  refine le_trans (b := n⁻¹+6/n^2) ?_ (add_le_add (inv_anti₀ hp0 hpn)
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp0) (pow_le_pow_left₀ hp0.le hpn 2)))
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have hh : n^2≤3*(n*(n-2)) := by nlinarith [mul_nonneg h0.le (show 0≤n-3 by linarith)]
  have hj : 1/(n*(n-2))≤3/n^2 := by
    exact (div_le_div_iff₀ (mul_pos h0 h2) (sq_pos_of_pos h0)).mpr (by linarith)
  have he' : (n-2)⁻¹=n⁻¹+2*(1/(n*(n-2))) := by field_simp; ring
  rw [add_sub_cancel_left,he']
  calc
    _ ≤ n⁻¹+2*(3/n^2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hj (by norm_num))
    _ = _ := by ring

theorem localRatio_pos {p : Id} (_hp : Prime p) : 0<localRatio p := by
  have h := three_le_sieveNorm p
  unfold localRatio
  apply inv_pos.mpr
  apply sub_pos.mpr
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem window_reciprocal_sum {x y : ℝ} (hy : 0≤y) (hyx : y≤x) :
    (∑ q∈bounded x with Prime q ∧ y<normI q,(normI q)⁻¹) =
      primeReciprocal x-primeReciprocal y := by
  unfold primeReciprocal
  let P := (bounded x).filter Prime
  have h : P.filter (fun q => normI q≤y)=(bounded y).filter Prime := by
    ext q
    simp only [P,Finset.mem_filter,mem_bounded hy,mem_bounded (hy.trans hyx)]
    constructor
    · rintro ⟨⟨⟨h0,_⟩,hP⟩,hN⟩; exact ⟨⟨h0,hN⟩,hP⟩
    · rintro ⟨⟨h0,hN⟩,hP⟩; exact ⟨⟨⟨h0,hN.trans hyx⟩,hP⟩,hN⟩
  have he : P.filter (fun q => ¬normI q≤y)=(bounded x).filter (fun q => Prime q ∧ y<normI q) := by
    ext q
    simp [P,and_assoc]
  change _ = (∑ q∈P,(normI q)⁻¹)-_
  rw [←h,←he,←Finset.sum_filter_add_sum_filter_not P (fun q => normI q≤y),add_sub_cancel_left]

theorem reciprocal_sq_tail {r s y x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hy : 1<y) (hyx : y≤x) (S : Finset Id)
    (hS : ∀ p∈S, Prime p ∧ y<normI p ∧ normI p≤x) :
    (∑ p∈S,1/(normI p)^2)≤60/Real.log y := by
  have hy₀ := zero_lt_one.trans hy
  have hlog := Real.log_pos hy
  have hlogS : Real.log y≤2*Real.sqrt y := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy₀)
    rw [Real.log_sqrt hy₀.le] at h
    linarith
  have hrow (p : Id) (hp : p∈S) : 1/(normI p)^2≤(2/Real.log y)*HinzIdealConvergence.v p := by
    let n := normI p
    have hn : 0<n := hy₀.trans (hS p hp).2.1
    have hSqrt : 0<Real.sqrt n := Real.sqrt_pos.mpr hn
    unfold HinzIdealConvergence.v HinzTotientCharge.w
    change 1/n^2≤(2/Real.log y)*((Real.sqrt n)⁻¹/n)
    have hh : Real.log y≤2*Real.sqrt n :=
      hlogS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS p hp).2.1.le) (by norm_num))
    field_simp [hn.ne',hSqrt.ne',hlog.ne']
    have hh' := mul_le_mul_of_nonneg_right hh hSqrt.le
    calc
      _ ≤ (2*Real.sqrt n)*Real.sqrt n := hh'
      _ = _ := by nlinarith only [Real.sq_sqrt hn.le]
  calc
    _ ≤ ∑ p∈S,(2/Real.log y)*HinzIdealConvergence.v p := Finset.sum_le_sum hrow
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have h := HinzIdealConvergence.sum_le_thirty ht hn hr (hy.le.trans hyx) S
        (fun p hp=>⟨(hS p hp).1.ne_zero,(hS p hp).2.2⟩)
      have hh := mul_le_mul_of_nonneg_left h (show 0≤2/Real.log y by positivity)
      calc
        _ ≤ (2/Real.log y)*30 := hh
        _ = 60/Real.log y := by ring

theorem sieve_dimension_log_bound {r s y x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hy : 1<y) (hyx : y≤x) (S : Finset Id)
    (hS : ∀ p∈S,Prime p ∧ y<normI p ∧ normI p≤x) :
    Real.log (∏ p∈S,localRatio p) ≤
      Real.log (Real.log x)-Real.log (Real.log y)+(2*mertensC r s+360)/Real.log y := by
  rw [Real.log_prod (fun p hp => (localRatio_pos (hS p hp).1).ne')]
  have hrec : (∑ p∈S,(normI p)⁻¹)≤primeReciprocal x-primeReciprocal y := by
    rw [←window_reciprocal_sum (zero_lt_one.trans hy).le hyx]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _=>inv_nonneg.mpr (Nat.cast_nonneg _))
    intro p hp
    exact Finset.mem_filter.mpr ⟨(mem_bounded ((zero_lt_one.trans hy).le.trans hyx)).mpr
      ⟨(hS p hp).1.ne_zero,(hS p hp).2.2⟩,(hS p hp).1,(hS p hp).2.1⟩
  have hE := (abs_le.mp (reciprocal_interval_mertens ht hn hr hy hyx)).2
  have hs := reciprocal_sq_tail ht hn hr hy hyx S hS
  calc
    _ ≤ ∑ p∈S,((normI p)⁻¹+6/(normI p)^2) :=
      Finset.sum_le_sum (fun p hp=>(local_log_bound (hS p hp).1).2)
    _ = (∑ p∈S,(normI p)⁻¹)+6*(∑ p∈S,1/(normI p)^2) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ _ := by
      have hs' : 6*(∑ p∈S,1/(normI p)^2)≤360/Real.log y :=
        (mul_le_mul_of_nonneg_left hs (by norm_num : 0≤(6:ℝ))).trans_eq (by ring)
      rw [add_div]
      linarith only [hrec,hE,hs']

theorem sieve_dimension_ratio_bound {r s y x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hy : 1<y) (hyx : y≤x)
    (hybig : 2*(2*mertensC r s+360)≤Real.log y)
    (S : Finset Id) (hS : ∀ p∈S,Prime p ∧ y<normI p ∧ normI p≤x) :
    (∏ p∈S,localRatio p)≤(Real.log x/Real.log y)*
      (1+(4*mertensC r s+720)/Real.log y) := by
  let u := (2*mertensC r s+360)/Real.log y
  have h0 : 0≤u := div_nonneg (by linarith [mertensC_nonneg ht hr]) (Real.log_pos hy).le
  have hu : u≤1/2 := (div_le_iff₀ (Real.log_pos hy)).mpr (by linarith)
  have hpos : 0<1+2*u := by linarith
  have hlog : u≤Real.log (1+2*u) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
    have hh : u*(1+2*u)≤2*u := by nlinarith [mul_le_mul_of_nonneg_left hu h0]
    refine le_trans ((le_div_iff₀ hpos).mpr hh) ?_
    field_simp; ring_nf; linarith
  have hL := sieve_dimension_log_bound ht hn hr hy hyx S hS
  have hp := Finset.prod_pos (fun p hp=>localRatio_pos (hS p hp).1)
  have hx := hy.trans_le hyx
  have hR : 0<Real.log x/Real.log y := div_pos (Real.log_pos hx) (Real.log_pos hy)
  have hh : Real.log (∏ p∈S,localRatio p) ≤
      Real.log ((Real.log x/Real.log y)*(1+2*u)) := by
    rw [Real.log_mul hR.ne' hpos.ne',Real.log_div (Real.log_pos hx).ne' (Real.log_pos hy).ne']
    linarith only [hL,hlog,show u=(2*mertensC r s+360)/Real.log y from rfl]
  refine ((Real.log_le_log_iff hp (mul_pos hR hpos)).mp hh).trans_eq ?_
  unfold u
  ring

noncomputable def sieveDensityConstant (r s : ℝ) : ℝ :=
  Real.log 2*(Real.exp ((2*mertensC r s+360)/Real.log 2)-1)

theorem sieve_dimension_ratio_all_sizes {r s y x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hy : 2≤y) (hyx : y≤x)
    (S : Finset Id) (hS : ∀ p∈S,Prime p ∧ y<normI p ∧ normI p≤x) :
    (∏ p∈S,localRatio p)≤(Real.log x/Real.log y)*
      (1+sieveDensityConstant r s/Real.log y) := by
  let A := 2*mertensC r s+360
  let u := A/Real.log y
  let U := A/Real.log 2
  let t := Real.log 2/Real.log y
  have hy1 : 1<y := (by norm_num : (1:ℝ)<2).trans_le hy
  have hx := hy1.trans_le hyx
  have hyL := Real.log_pos hy1
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hA : 0<A := by unfold A; linarith [mertensC_nonneg ht hr]
  have hU : 0<U := div_pos hA h2
  have ht0 : 0≤t := (div_pos h2 hyL).le
  have ht1 : t≤1 := (div_le_one hyL).mpr (Real.log_le_log (by norm_num) hy)
  have hlin : (1-t)*(0:ℝ)+t*U=u := by
    unfold t U u
    field_simp; ring
  have hs := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ U)
    (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1)
  have hExp : Real.exp u≤1+sieveDensityConstant r s/Real.log y := by
    rw [smul_eq_mul,smul_eq_mul,hlin,Real.exp_zero] at hs
    refine hs.trans_eq ?_
    unfold sieveDensityConstant t U A
    ring
  have hL := sieve_dimension_log_bound ht hn hr hy1 hyx S hS
  change Real.log (∏ p∈S,localRatio p)≤Real.log (Real.log x)-Real.log (Real.log y)+u at hL
  have hprod := Finset.prod_pos (fun p hp=>localRatio_pos (hS p hp).1)
  calc
    _ ≤ Real.exp (Real.log (Real.log x)-Real.log (Real.log y)+u) := by
      rw [←Real.exp_log hprod]; exact Real.exp_le_exp.mpr hL
    _ = (Real.log x/Real.log y)*Real.exp u := by
      rw [Real.exp_add,Real.exp_sub,Real.exp_log (Real.log_pos hx),Real.exp_log hyL]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (div_nonneg (Real.log_pos hx).le hyL.le)



theorem sieve_dimension_ratio_inclusive {r s y x : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (hy : 2<y) (hyx : y≤x)
    (S : Finset Id) (hS : ∀ p∈S,Prime p ∧ y≤normI p ∧ normI p≤x) :
    (∏ p∈S,localRatio p)≤(Real.log x/Real.log y)*
      (1+sieveDensityConstant r s/Real.log y) := by
  let C := sieveDensityConstant r s
  let F (b : ℝ) := (Real.log x/Real.log b)*(1+C/Real.log b)
  have hLog := Real.log_pos ((by norm_num : (1:ℝ)<2).trans hy)
  have hLc := Real.continuousAt_log (zero_lt_one.trans ((by norm_num : (1:ℝ)<2).trans hy)).ne'
  have hF : ContinuousAt F y :=
    (continuousAt_const.div hLc hLog.ne').mul
      (continuousAt_const.add (continuousAt_const.div hLc hLog.ne'))
  change (∏ p∈S,localRatio p)≤F y
  have hL : Tendsto F (𝓝[<] y) (𝓝 (F y)) := hF.continuousWithinAt
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
  have hlt : ∀ᶠ b : ℝ in 𝓝[<] y,b<y := self_mem_nhdsWithin
  have hgt : ∀ᶠ b : ℝ in 𝓝[<] y,2<b := nhdsWithin_le_nhds (lt_mem_nhds hy)
  filter_upwards [hlt,hgt] with b hbl hbg
  exact sieve_dimension_ratio_all_sizes ht hn hr hbg.le (hbl.le.trans hyx) S
    (fun p hp=>⟨(hS p hp).1,hbl.trans_le (hS p hp).2.1,(hS p hp).2.2⟩)

/-- Uniform dimension bound with no lower cut on the prime norms. -/
noncomputable def allLevelConstant (r s : ℝ) : ℝ :=
  Real.exp ((2*mertensC r s+360)/Real.log (3/2))/Real.log (3/2)

theorem allLevelConstant_pos (r s : ℝ) : 0 < allLevelConstant r s :=
  div_pos (Real.exp_pos _) (Real.log_pos (by norm_num))

theorem sieve_dimension_all {r s x : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (hx : 2≤x) (S : Finset Id) (hS : ∀ p∈S,Prime p ∧ normI p≤x) :
    (∏ p∈S, localRatio p) ≤ allLevelConstant r s * Real.log x := by
  have hy : (1:ℝ) < 3/2 := by norm_num
  have hyx : 3/2 ≤ x := by linarith
  have hL := sieve_dimension_log_bound ht hn hr hy hyx S (fun p hp =>
    ⟨(hS p hp).1, (by norm_num : (3:ℝ)/2 < 2).trans_le
      (HinzBadPrimePowers.two_le_prime_norm (hS p hp).1), (hS p hp).2⟩)
  have hprod := Finset.prod_pos (fun p hp => localRatio_pos (hS p hp).1)
  rw [←Real.exp_log hprod]
  refine (Real.exp_le_exp.mpr hL).trans_eq ?_
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (Real.log_pos (hy.trans_le hyx)),
    Real.exp_log (Real.log_pos hy)]
  unfold allLevelConstant
  ring

end RootTwoDot.HinzSieveDimensionOne

end

section
namespace RootTwoDot.HinzRosserFirstBreach
open HinzRosserPruning
variable {M : Type*} [Monoid M]



def firstBreaches (stop : M→M→Bool) (even : Bool) (d : M) : List M→List (List M × List M)
  | [] => []
  | p::rest =>
    firstBreaches stop even d rest ++
      if even || !(stop (d*p) p) then
        (firstBreaches stop (!even) (d*p) rest).map (fun s => (p::s.1,s.2))
      else [([p],rest)]

def breachTerm (hits : M→Bool) (P : List M × List M) : ℤ :=
  signedHit hits P.1 * exactIndicator hits P.2

omit [Monoid M] in
private theorem signed_cons (hits : M→Bool) (p : M) (P : List M) :
    signedHit hits (p::P) = if hits p then -signedHit hits P else 0 := by
  cases h : hits p <;> cases hp : P.all hits <;> simp [signedHit,h,hp,pow_succ]

private theorem sum_neg {α : Type*} (f : α→ℤ) (L : List α) :
    (L.map (fun t=>-f t)).sum=-(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,add_comm]




theorem first_breach_identity (hits : M→Bool) (stop : M→M→Bool) (even : Bool) (d : M) (L : List M) :
    exactIndicator hits L-prunedLower hits stop even d L =
      ((firstBreaches stop even d L).map (breachTerm hits)).sum := by
  induction L generalizing even d with
  | nil => simp [exactIndicator,prunedLower,firstBreaches]
  | cons p L ih =>
    simp only [exactIndicator,prunedLower,firstBreaches,List.map_append,List.sum_append]
    cases he : even || !(stop (d*p) p) <;> cases hh : hits p
    · simp [hh,ih,breachTerm,signedHit]
    · simp [hh,←ih,breachTerm,signedHit,sub_eq_add_neg]
    · simp [hh,ih,breachTerm,List.map_map,Function.comp_def,signed_cons]
    · simp [hh,breachTerm,List.map_map,Function.comp_def,signed_cons,neg_mul,sum_neg,←ih]
      have hchild := ih (!even) (d*p)
      unfold breachTerm at hchild
      omega

end RootTwoDot.HinzRosserFirstBreach

end
