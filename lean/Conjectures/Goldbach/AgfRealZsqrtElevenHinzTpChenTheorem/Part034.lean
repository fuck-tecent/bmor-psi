import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part030
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part006
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part014A
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part015
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part026
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part025

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part034.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve HinzTypeIICoefficient IncidenceAlgebra
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
noncomputable def idealMobiusTransform (F : Id→ℝ) (I : Id) : ℝ :=
  ∑ d∈divs I,muI d * F (quotI I d)

set_option maxHeartbeats 900000 in
private theorem scalarKernel_mobius_mul (F : Id→ℝ) (t : GI) [NeZero t] :
    (mu ℝ : IA (DivWindow t))*scalarKernel F t = scalarKernel (idealMobiusTransform F) t := by
  rw [incidence_mu_eq_scalar]
  apply IncidenceAlgebra.ext
  intro a b hab
  let D := quotI a.1 b.1
  have ha := window_ne_zero t a
  have hb := window_ne_zero t b
  have hD : a.1 = b.1*D := quotI_spec hab
  rw [IncidenceAlgebra.mul_apply]
  have hR : scalarKernel (idealMobiusTransform F) t a b=idealMobiusTransform F D := by
    simp only [scalarKernel,IncidenceAlgebra.coe_mk,ite_eq_left hab,D]
  rw [hR,idealMobiusTransform]
  rw [←left_divisor_sum t hab (fun d => muI d * F (quotI D d))]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
  let u := quotI a.1 k.1
  let v := quotI k.1 b.1
  have hu : a.1=k.1*u := quotI_spec hak
  have hv : k.1=b.1*v := quotI_spec hkb
  have hu₀ : u≠⊥ := by
    intro h
    exact ha (hu.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
  have he : D=u*v := mul_left_cancel₀ hb (calc
    b.1*D = a.1 := hD.symm
    _ = k.1*u := hu
    _ = b.1*(u*v) := by rw [hv]; ring)
  have hd : u∣D := ⟨v,he⟩
  have hQ : quotI D u=v := mul_left_cancel₀ hu₀ ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans he)
  simp only [scalarKernel,IncidenceAlgebra.coe_mk,ite_eq_left hak,ite_eq_left hkb]
  change muI u*F v=muI u*F (quotI D u)
  rw [hQ]


set_option maxHeartbeats 900000 in
theorem sum_idealMobiusTransform (F : Id→ℝ) (I : Id) (hI : I≠⊥) :
    ∑ d∈divs I,idealMobiusTransform F d = F I := by
  obtain ⟨t,ht⟩ := (inferInstance : I.IsPrincipal).principal
  change I=Ideal.span ({t}:Set GZ) at ht
  have ht₀ : t≠0 := fun h => hI (ht.trans (Ideal.span_singleton_eq_bot.mpr h))
  let : NeZero t := ⟨ht₀⟩
  let a : DivWindow t := ⟨I,by rw [ht]; exact Ideal.mem_span_singleton_self _⟩
  let b : DivWindow t := ⟨⊤,by simp⟩
  have hab : a≤ b := show I≤⊤ from le_top
  have hQ : quotI a.1 b.1=I := by
    have h := quotI_spec (show a.1≤ b.1 from hab)
    change I = (⊤:Id)*quotI a.1 b.1 at h
    simpa only [←Ideal.one_eq_top,one_mul] using h.symm
  have he : (zeta ℝ : IA (DivWindow t))*scalarKernel (idealMobiusTransform F) t =
      scalarKernel F t := by
    rw [←scalarKernel_mobius_mul F t,←mul_assoc,zeta_mul_mu,one_mul]
  have h := congrArg (fun K : IA (DivWindow t) => K a b) he
  rw [zeta_scalar t hab (idealMobiusTransform F)
      (fun I=>∑ d∈divs I,idealMobiusTransform F d) (by
    intro I hI S hS
    have hEq : S=divs I := by ext q; rw [hS,mem_divs hI]
    rw [hEq]),
    scalarKernel,IncidenceAlgebra.coe_mk,ite_eq_left hab,hQ] at h
  exact h

set_option maxHeartbeats 900000 in
noncomputable def sieveMassCoeff (ξ : GZ) (I : Id) : ℝ :=
  if sf I ∧ IsCoprime I (prin ξ) then sieveG I else 0

set_option maxHeartbeats 900000 in
noncomputable def sieveGCorrection (ξ : GZ) (I : Id) : ℝ :=
  idealMobiusTransform (fun q=> normI q*sieveMassCoeff ξ q) I / normI I

set_option maxHeartbeats 900000 in
theorem paperG_top_mass_sum (ξ : GZ) (y : ℝ) :
    paperG ξ ⊤ y = ∑ I∈bounded y,sieveMassCoeff ξ I := by
  unfold paperG paperGSupport sieveMassCoeff
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun I _=> ?_)
  have h : IsCoprime I (⊤:Id) := Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq _)
  simp [h]

set_option maxHeartbeats 900000 in
theorem sieveMassCoeff_factorization (ξ : GZ) {I : Id} (hI : I≠⊥) :
    sieveMassCoeff ξ I = ∑ d∈divs I,sieveGCorrection ξ d / normI (quotI I d) := by
  let F (q : Id) := normI q*sieveMassCoeff ξ q
  have hi : 0< normI I := zero_lt_one.trans_le (normI_ge_one hI)
  calc
    _ = F I / normI I := by dsimp [F]; field_simp
    _ = (∑ d∈divs I,idealMobiusTransform F d)/normI I := by rw [sum_idealMobiusTransform F I hI]
    _ = _ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun d hd=> ?_)
      have he := quotI_spec (Ideal.dvd_iff_le.mp ((mem_divs hI).mp hd))
      have hen : normI I = normI d*normI (quotI I d) := (congrArg normI he).trans (normI_mul _ _)
      rw [hen]
      change idealMobiusTransform F d/(normI d*normI (quotI I d)) =
        idealMobiusTransform F d / normI d / normI (quotI I d)
      rw [div_div]


set_option maxHeartbeats 900000 in
theorem paperG_top_convolution (ξ : GZ) {y : ℝ} (hy : 0≤ y) :
    paperG ξ ⊤ y = ∑ d∈bounded y,sieveGCorrection ξ d * idealHarmonic (y/normI d) := by
  let B := bounded y
  let S := B.sigma divs
  let T := B.sigma (fun d=> bounded (y/normI d))
  let f (r : (_:Id)×Id) : (_:Id)×Id := ⟨r.2,quotI r.1 r.2⟩
  let c (r : (_:Id)×Id) : ℝ := sieveGCorrection ξ r.1 * (normI r.2)⁻¹
  have hs (r : (_:Id)×Id) (hr : r∈S) :
      r.1=r.2*(f r).2 ∧ r.2∈B ∧ (f r).2∈bounded (y/normI r.2) := by
    obtain ⟨hI,hd⟩ := Finset.mem_sigma.mp hr
    obtain ⟨hI₀,hIN⟩ := (mem_bounded hy).mp hI
    have hD := (mem_divs hI₀).mp hd
    have he : r.1=r.2*(f r).2 := quotI_spec (Ideal.dvd_iff_le.mp hD)
    have hd₀ : r.2≠⊥ := by
      intro h
      rw [h,←Ideal.zero_eq_bot] at hD
      exact hI₀ (zero_dvd_iff.mp hD)
    have hb₀ : (f r).2≠⊥ := by
      intro h
      exact hI₀ (he.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
    have hp := zero_lt_one.trans_le (normI_ge_one hd₀)
    have hB : r.2∈B := (mem_bounded hy).mpr ⟨hd₀,(normI_le_of_dvd hI₀ hD).trans hIN⟩
    have hC : (f r).2∈bounded (y/normI r.2) := by
      apply (mem_bounded (div_nonneg hy hp.le)).mpr
      refine ⟨hb₀,(le_div_iff₀ hp).mpr ?_⟩
      rw [mul_comm,←normI_mul,←he]
      exact hIN
    exact ⟨he,hB,hC⟩
  have hf : S.image f = T := by
    ext r
    rw [Finset.mem_image,Finset.mem_sigma]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(hs a ha).2.1,(hs a ha).2.2⟩
    · intro hr
      obtain ⟨hd,hb⟩ := hr
      obtain ⟨hd₀,hdN⟩ := (mem_bounded hy).mp hd
      have hp := zero_lt_one.trans_le (normI_ge_one hd₀)
      obtain ⟨hb₀,hbN⟩ := (mem_bounded (div_nonneg hy hp.le)).mp hb
      let I := r.1*r.2
      have hI₀ : I≠⊥ := mul_ne_zero hd₀ hb₀
      have hIN : normI I≤ y := by
        rw [show I=r.1*r.2 from rfl,normI_mul,mul_comm]
        exact (le_div_iff₀ hp).mp hbN
      have hdvd : r.1∣I := ⟨r.2,rfl⟩
      have hQ : quotI I r.1 = r.2 :=
        mul_left_cancel₀ hd₀ (quotI_spec (Ideal.dvd_iff_le.mp hdvd)).symm
      exact ⟨⟨I,r.1⟩,Finset.mem_sigma.mpr
        ⟨(mem_bounded hy).mpr ⟨hI₀,hIN⟩,(mem_divs hI₀).mpr hdvd⟩,
        Sigma.ext rfl (heq_of_eq hQ)⟩
  have hinj : Set.InjOn f S := by
    intro a ha b hb he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun g : (_ : Id)×Id => g.2) he
    have h : a.1=b.1 := (hs a ha).1.trans ((congrArg₂ (·*·) h₁ h₂).trans (hs b hb).1.symm)
    exact Sigma.ext h (heq_of_eq h₁)
  rw [paperG_top_mass_sum]
  calc
    _ = ∑ I∈B,∑ d∈divs I,sieveGCorrection ξ d/normI (quotI I d) := by
      exact Finset.sum_congr rfl (fun I hI => sieveMassCoeff_factorization ξ ((mem_bounded hy).mp hI).1)
    _ = ∑ r∈S,c (f r) := by
      exact (Finset.sum_sigma B divs (fun r : (_:Id)×Id =>
        sieveGCorrection ξ r.2/normI (quotI r.1 r.2))).symm
    _ = ∑ r∈T,c r := by rw [←hf,Finset.sum_image hinj]
    _ = _ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun d _=>?_ )
      unfold idealHarmonic
      rw [Finset.mul_sum]


set_option maxHeartbeats 900000 in
theorem paperG_harmonic_main_error {r s y : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hy : 1≤ y) :
    let κ := HinzMitsuiUnweightedSector.idealDensity r s
    |paperG ξ ⊤ y - κ*(1+Real.log y)*(∑ d∈bounded y,sieveGCorrection ξ d)| ≤
      306*(∑ d∈bounded y, |sieveGCorrection ξ d|) +
      |κ| *(∑ d∈bounded y, |sieveGCorrection ξ d| *Real.log (normI d)) := by
  let κ := HinzMitsuiUnweightedSector.idealDensity r s
  let S := bounded y
  let c := sieveGCorrection ξ
  let M := κ*(1+Real.log y)
  have hy₀ := zero_lt_one.trans_le hy
  have h (d : Id) (hd : d∈S) :
      |idealHarmonic (y/normI d)-M|≤ 306+|κ| *Real.log (normI d) := by
    obtain ⟨hd₀,hN⟩ := (mem_bounded hy₀.le).mp hd
    have hdN := normI_ge_one hd₀
    have hdN₀ := zero_lt_one.trans_le hdN
    have hY : 1≤ y/normI d := (le_div_iff₀ hdN₀).mpr (by simpa using hN)
    have hh := idealHarmonic_eval_bound htr hnm hr1 hY
    have he : idealHarmonic (y/normI d)-M =
        (idealHarmonic (y/normI d)-κ*(1+Real.log (y/normI d)))-κ*Real.log (normI d) := by
      rw [Real.log_div hy₀.ne' hdN₀.ne']
      dsimp only [M]
      ring
    rw [he]
    have htri := norm_sub_le (idealHarmonic (y/normI d)-κ*(1+Real.log (y/normI d))) (κ*Real.log (normI d))
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.log_nonneg hdN)] at htri
    linarith only [htri,hh]
  change |paperG ξ ⊤ y - M*(∑ d∈S,c d)| ≤ _
  rw [paperG_top_convolution ξ hy₀.le,Finset.mul_sum,←Finset.sum_sub_distrib]
  calc
    _ = |∑ d∈S,c d*(idealHarmonic (y/normI d)-M)| := by
      congr 1
      exact Finset.sum_congr rfl (fun d _=> by ring)
    _ ≤ ∑ d∈S,|c d*(idealHarmonic (y/normI d)-M)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d∈S, |c d| *(306+|κ| *Real.log (normI d)) := Finset.sum_le_sum (fun d hd => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h d hd) (abs_nonneg _))
    _ = _ := by
      simp_rw [mul_add,Finset.sum_add_distrib, mul_comm (|c _|) 306]
      rw [←Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d _=> by ring)


open UniqueFactorizationMonoid

set_option maxHeartbeats 900000 in
private theorem divs_prime_pow (p : Id) (hp : Prime p) (k : ℕ) :
    divs (p^k) = (Finset.range (k+1)).image (fun i=> p^i) := by
  ext q
  rw [mem_divs (pow_ne_zero k hp.ne_zero),Finset.mem_image,dvd_prime_pow hp k]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),(associated_iff_eq.mp he).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),Associated.refl _⟩

set_option maxHeartbeats 900000 in
private theorem quotient_prime_pow (p : Id) (hp : Prime p) {i k : ℕ} (h : i≤ k) :
    quotI (p^k) (p^i) = p^(k-i) := by
  have hd : p^i∣p^k := pow_dvd_pow p h
  refine mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans ?_)
  rw [←pow_add,show i+(k-i)=k by omega]

set_option maxHeartbeats 900000 in
private theorem normalizedFactors_prime_pow {p : Id} (hp : Prime p) (k : ℕ) :
    normalizedFactors (p^k) = Multiset.replicate k p := by
  rw [normalizedFactors_of_irreducible_pow hp.irreducible,normalize_eq]

set_option maxHeartbeats 900000 in
private theorem sf_prime_pow {p : Id} (hp : Prime p) (k : ℕ) :
    sf (p^k) ↔ k≤1 := by
  unfold sf
  rw [normalizedFactors_prime_pow hp k]
  cases k with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [Multiset.replicate_succ,Multiset.nodup_cons]
      simp

set_option maxHeartbeats 900000 in
theorem idealMobiusTransform_prime_pow_succ (F : Id→ℝ) (p : Id) (hp : Prime p) (k : ℕ) :
    idealMobiusTransform F (p^(k+1)) = F (p^(k+1))-F (p^k) := by
  have hpow : Function.Injective (fun i : ℕ => p^i) :=
    fun _ _ h => (pow_inj_of_not_isUnit hp.not_isUnit hp.ne_zero).mp h
  unfold idealMobiusTransform
  rw [divs_prime_pow p hp,Finset.sum_image hpow.injOn]
  let f (i : ℕ) := muI (p^i)*F (quotI (p^(k+1)) (p^i))
  change (∑ i∈Finset.range (k+1+1),f i)=_
  have hS : ({0,1}:Finset ℕ) ⊆ Finset.range (k+1+1) := by
    intro i hi
    have hh := Finset.mem_insert.mp hi
    simp only [Finset.mem_singleton] at hh
    exact Finset.mem_range.mpr (by omega)
  have hzero (i : ℕ) (_ : i∈Finset.range (k+1+1)) (hi : i∉({0,1}:Finset ℕ)) :
      f i=0 := by
    have hh : ¬i≤1 := by
      intro h; apply hi
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have hm : muI (p^i)=0 := by
      unfold muI
      exact ite_eq_right (fun h => hh ((sf_prime_pow hp i).mp h))
    simp [f,hm]
  rw [←Finset.sum_subset hS hzero,Finset.sum_insert (by simp),Finset.sum_singleton]
  have hm₀ : muI (p^0)=1 := by unfold muI; rw [normalizedFactors_prime_pow hp 0]; simp
  have hm₁ : muI (p^1) = -1 := by unfold muI; rw [normalizedFactors_prime_pow hp 1]; simp
  dsimp only [f]
  rw [hm₀,hm₁,quotient_prime_pow p hp (by omega : 0≤ k+1),
    quotient_prime_pow p hp (by omega : 1≤ k+1),Nat.sub_zero,Nat.add_sub_cancel,one_mul,neg_one_mul,sub_eq_add_neg]


set_option maxHeartbeats 900000 in
theorem sieveGCorrection_prime_pow_succ (ξ : GZ) (p : Id) (hp : Prime p) (k : ℕ) :
    sieveGCorrection ξ (p^(k+1)) =
      sieveMassCoeff ξ (p^(k+1))-sieveMassCoeff ξ (p^k)/normI p := by
  have hpN : normI p≠0 := (zero_lt_one.trans_le (normI_ge_one hp.ne_zero)).ne'
  unfold sieveGCorrection
  rw [idealMobiusTransform_prime_pow_succ _ p hp]
  rw [HinzBadPrimePowers.normI_pow,HinzBadPrimePowers.normI_pow,pow_succ]
  field_simp [hpN]

set_option maxHeartbeats 900000 in
private theorem sieveMassCoeff_one (ξ : GZ) : sieveMassCoeff ξ (1:Id)=1 := by
  have hc : IsCoprime (1:Id) (prin ξ) := isCoprime_one_left
  unfold sieveMassCoeff sf sieveG
  simp only [normalizedFactors_one, Multiset.nodup_zero, hc, and_self, ite_true,
    Multiset.toFinset_zero,Finset.prod_empty]

set_option maxHeartbeats 900000 in
private theorem sieveMassCoeff_prime (ξ : GZ) {p : Id} (hp : Prime p) :
    sieveMassCoeff ξ p = if IsCoprime p (prin ξ) then localG p else 0 := by
  have hs : sf p := by
    unfold sf
    rw [normalizedFactors_irreducible hp.irreducible,normalize_eq]
    simp
  unfold sieveMassCoeff sieveG
  simp [hs,normalizedFactors_irreducible hp.irreducible,normalize_eq]

set_option maxHeartbeats 900000 in
private theorem sieveMassCoeff_prime_high (ξ : GZ) {p : Id} (hp : Prime p) {k : ℕ} (hk : 2≤ k) :
    sieveMassCoeff ξ (p^k)=0 := by
  unfold sieveMassCoeff
  refine ite_eq_right (fun h => ?_)
  have hh := (sf_prime_pow hp k).mp h.1
  omega


set_option maxHeartbeats 900000 in
theorem sieveGCorrection_prime_profile (ξ : GZ) (p : Id) (hp : Prime p) :
    sieveGCorrection ξ p =
        (if IsCoprime p (prin ξ) then localG p else 0)-(normI p)⁻¹ ∧
    sieveGCorrection ξ (p^2) =
        -(if IsCoprime p (prin ξ) then localG p else 0)/normI p ∧
    (∀ k : ℕ, 3≤ k → sieveGCorrection ξ (p^k)=0) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.zero_add,pow_one,pow_zero,sieveMassCoeff_one,one_div,sieveMassCoeff_prime ξ hp]
      using sieveGCorrection_prime_pow_succ ξ p hp 0
  · have h := sieveGCorrection_prime_pow_succ ξ p hp 1
    rw [sieveMassCoeff_prime_high ξ hp (k:=2) (by decide),pow_one,sieveMassCoeff_prime ξ hp,zero_sub,←neg_div] at h
    exact h
  · intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [sieveGCorrection_prime_pow_succ ξ p hp j, sieveMassCoeff_prime_high ξ hp (by omega),
      sieveMassCoeff_prime_high ξ hp (by omega),zero_div,sub_zero]


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 800000 in
private theorem ideal_coprime_down {a b d e : Id} (h : IsCoprime a b) (hd : d∣a) (he : e∣b) :
    IsCoprime d e := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  rw [←h.sup_eq]
  exact sup_le_sup (Ideal.dvd_iff_le.mp hd) (Ideal.dvd_iff_le.mp he)

set_option maxHeartbeats 800000 in
private theorem coprime_normalizedFactors_disjoint {a b : Id} (h : IsCoprime a b) :
    Disjoint (normalizedFactors a) (normalizedFactors b) := by
  apply Multiset.disjoint_left.mpr
  intro p hp hq
  have hP := prime_of_normalized_factor p hp
  have ht := sup_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hp))
    (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hq))
  rw [h.sup_eq] at ht
  exact (Ideal.isPrime_of_prime hP).ne_top (top_le_iff.mp ht)

set_option maxHeartbeats 800000 in
private theorem mobius_mul_coprime {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    muI (a*b)=muI a*muI b := by
  unfold muI
  rw [normalizedFactors_mul ha hb]
  have hd := coprime_normalizedFactors_disjoint hc
  by_cases ha' : (normalizedFactors a).Nodup <;> by_cases hb' : (normalizedFactors b).Nodup <;>
    simp [Multiset.nodup_add,Multiset.card_add,ha',hb',hd,pow_add]

set_option maxHeartbeats 800000 in
theorem sieveMassCoeff_mul_coprime (ξ : GZ) {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    sieveMassCoeff ξ (a*b)=sieveMassCoeff ξ a*sieveMassCoeff ξ b := by
  have hdis := coprime_normalizedFactors_disjoint hc
  have hf : sf (a*b) ↔ sf a ∧ sf b := by
    unfold sf
    rw [normalizedFactors_mul ha hb,Multiset.nodup_add]
    simp [hdis]
  have hD : Disjoint (normalizedFactors a).toFinset (normalizedFactors b).toFinset := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Multiset.disjoint_left.mp hdis) (Multiset.mem_toFinset.mp hp) (Multiset.mem_toFinset.mp hq)
  have hG : sieveG (a*b)=sieveG a*sieveG b := by
    unfold sieveG
    rw [normalizedFactors_mul ha hb,Multiset.toFinset_add,Finset.prod_union hD]
  unfold sieveMassCoeff
  rw [hf,IsCoprime.mul_left_iff,hG]
  by_cases ha' : sf a ∧ IsCoprime a (prin ξ)
  · by_cases hb' : sf b ∧ IsCoprime b (prin ξ)
    · simp [ha'.1,ha'.2,hb'.1,hb'.2]
    · rw [ite_eq_right hb',mul_zero]
      exact ite_eq_right (fun h => hb' ⟨h.1.2,h.2.2⟩)
  · rw [ite_eq_right ha',zero_mul]
    exact ite_eq_right (fun h => ha' ⟨h.1.1,h.2.1⟩)

set_option maxHeartbeats 800000 in
private theorem divs_mul_coprime {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    divs (a*b) = ((divs a).product (divs b)).image (fun p=> p.1*p.2) ∧
    Set.InjOn (fun p : Id×Id => p.1*p.2) ((divs a).product (divs b)) := by
  constructor
  · ext q
    rw [mem_divs (mul_ne_zero ha hb),Finset.mem_image]
    constructor
    · intro hd
      obtain ⟨d,e,hd,he,hq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      exact ⟨(d,e),Finset.mem_product.mpr ⟨(mem_divs ha).mpr hd,(mem_divs hb).mpr he⟩,hq.symm⟩
    · rintro ⟨⟨d,e⟩,h,rfl⟩
      obtain ⟨hd,he⟩ := Finset.mem_product.mp h
      exact mul_dvd_mul ((mem_divs ha).mp hd) ((mem_divs hb).mp he)
  · intro d hd e he hh
    obtain ⟨hda,hdb⟩ := Finset.mem_product.mp hd
    obtain ⟨hea,heb⟩ := Finset.mem_product.mp he
    have h1 := ideal_coprime_down hc ((mem_divs ha).mp hda) ((mem_divs hb).mp heb)
    have h2 := ideal_coprime_down hc ((mem_divs ha).mp hea) ((mem_divs hb).mp hdb)
    have hh' : d.1*d.2=e.1*e.2 := hh
    have hD : d.1∣e.1*e.2 := by rw [←hh']; exact ⟨_,rfl⟩
    have hE : e.1∣d.1*d.2 := by rw [hh']; exact ⟨_,rfl⟩
    have heq : d.1=e.1 := associated_iff_eq.mp (associated_of_dvd_dvd
      (h1.dvd_of_dvd_mul_right hD) (h2.dvd_of_dvd_mul_right hE))
    have h0 := ((mem_bounded (zero_le_one.trans (normI_ge_one ha))).mp (Finset.mem_filter.mp hda).1).1
    exact Prod.ext heq (mul_left_cancel₀ h0 (by simpa only [←heq] using hh))

set_option maxHeartbeats 800000 in
theorem idealMobiusTransform_mul_coprime (F : Id→ℝ)
    (hF : ∀ a b : Id, a≠⊥ → b≠⊥ → IsCoprime a b → F (a*b)=F a*F b)
    {a b : Id} (ha : a≠⊥) (hb : b≠⊥) (hc : IsCoprime a b) :
    idealMobiusTransform F (a*b)=idealMobiusTransform F a*idealMobiusTransform F b := by
  obtain ⟨hs,hinj⟩ := divs_mul_coprime ha hb hc
  unfold idealMobiusTransform
  rw [hs,Finset.sum_image hinj]
  have hp := Finset.sum_product (divs a) (divs b)
    (fun j : Id×Id => muI (j.1*j.2)*F (quotI (a*b) (j.1*j.2)))
  change (∑ j∈(divs a).product (divs b),muI (j.1*j.2)*F (quotI (a*b) (j.1*j.2))) = _ at hp
  rw [hp,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  have hdv := (mem_divs ha).mp hd
  have hev := (mem_divs hb).mp he
  have heqD := quotI_spec (Ideal.dvd_iff_le.mp hdv)
  have heqE := quotI_spec (Ideal.dvd_iff_le.mp hev)
  have hd₀ : d≠⊥ := fun h => ha (heqD.trans (by rw [h,←Ideal.zero_eq_bot,zero_mul]))
  have he₀ : e≠⊥ := fun h => hb (heqE.trans (by rw [h,←Ideal.zero_eq_bot,zero_mul]))
  have hD₀ : quotI a d≠⊥ := fun h => ha (heqD.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
  have hE₀ : quotI b e≠⊥ := fun h => hb (heqE.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero]))
  have heq : quotI (a*b) (d*e) = quotI a d * quotI b e := by
    apply mul_left_cancel₀ (mul_ne_zero hd₀ he₀)
    rw [←quotI_spec (Ideal.dvd_iff_le.mp (mul_dvd_mul hdv hev))]
    exact (congrArg₂ (·*·) heqD heqE).trans (by ring)
  have hda : quotI a d ∣ a := ⟨d,heqD.trans (mul_comm _ _)⟩
  have heb : quotI b e ∣ b := ⟨e,heqE.trans (mul_comm _ _)⟩
  rw [heq,mobius_mul_coprime hd₀ he₀ (ideal_coprime_down hc hdv hev),hF _ _ hD₀ hE₀
    (ideal_coprime_down hc hda heb)]
  ring

set_option maxHeartbeats 800000 in
theorem sieveGCorrection_mul_coprime (ξ : GZ) {a b : Id} (ha : a≠⊥) (hb : b≠⊥)
    (hc : IsCoprime a b) :
    sieveGCorrection ξ (a*b)=sieveGCorrection ξ a*sieveGCorrection ξ b := by
  unfold sieveGCorrection
  rw [idealMobiusTransform_mul_coprime _ (fun d e hd he h => by
    rw [normI_mul,sieveMassCoeff_mul_coprime ξ hd he h]; ring) ha hb hc,normI_mul]
  ring

set_option maxHeartbeats 800000 in
theorem sieveGCorrection_local_mass (ξ : GZ) (p : Id) (hp : Prime p) :
    1+sieveGCorrection ξ p+sieveGCorrection ξ (p^2) =
      (1-(normI p)⁻¹)*(1+(if IsCoprime p (prin ξ) then localG p else 0)) := by
  obtain ⟨h₁,h₂,_⟩ := sieveGCorrection_prime_profile ξ p hp
  rw [h₁,h₂,div_eq_mul_inv]
  ring


set_option maxHeartbeats 800000 in
theorem sieveGCorrection_local_singular (ξ : GZ) (p : Id) (hp : Prime p) :
    (1+sieveGCorrection ξ p+sieveGCorrection ξ (p^2))*
      (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹) =
      if IsCoprime p (prin ξ) then 1 else (sieveN p-2)/(sieveN p-1) := by
  rw [sieveGCorrection_local_mass ξ p hp]
  by_cases he : normI p = 2
  · by_cases h : IsCoprime p (prin ξ) <;> norm_num [h,localG,sieveN_at_two he,he]
  rw [if_neg he,sieveN_eq hp he]
  have hn := ge_three_norm hp he
  have h0 : normI p≠0 := by linarith
  have h1 : normI p-1≠0 := by linarith
  have h2 : normI p-2≠0 := by linarith
  by_cases h : IsCoprime p (prin ξ)
  · rw [ite_eq_left h,ite_eq_left h]
    rw [localG,sieveN_eq hp he]
    field_simp [h0,h1,h2]; ring
  · rw [ite_eq_right h,ite_eq_right h]
    field_simp [h0,h1]; ring


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
private theorem distinct_prime_coprime {p q : Id} (hp : Prime p) (hq : Prime q) (hne : p≠q) :
    IsCoprime p q := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra h
  have h₁ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have h₂ := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  exact hne ((h₁.eq_of_le h le_sup_left).trans (h₂.eq_of_le h le_sup_right).symm)

set_option maxHeartbeats 900000 in
theorem correction_one (ξ : GZ) : sieveGCorrection ξ (1:Id)=1 := by
  have ht : normI (1:Id)=1 := by
    rw [Ideal.one_eq_top,normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]
  have h : divs (1:Id)={1} := by
    ext q
    rw [mem_divs one_ne_zero,Finset.mem_singleton]
    exact ⟨fun hq => (isUnit_of_dvd_one hq).eq_one,fun hq => hq ▸ dvd_rfl⟩
  have hc : IsCoprime (1:Id) (prin ξ) := by
    rw [Ideal.one_eq_top,Ideal.isCoprime_iff_sup_eq,top_sup_eq]
  have hq : quotI (1:Id) 1=1 := by
    simpa only [one_mul] using (quotI_spec (show (1:Id)≤1 from le_rfl)).symm
  rw [sieveGCorrection,idealMobiusTransform,h,Finset.sum_singleton,hq,ht,sieveMassCoeff]
  simp only [muI,sf,sieveG,normalizedFactors_one,Multiset.nodup_zero,Multiset.card_zero,
    pow_zero,Multiset.toFinset_zero,Finset.prod_empty,hc,and_self,ite_true,mul_one,div_one]

set_option maxHeartbeats 900000 in
noncomputable def primePowerProd (S : Finset Id) (k : Id→ℕ) : Id := ∏ p∈S,p^(k p)

set_option maxHeartbeats 900000 in
theorem primePowerProd_ne_bot (S : Finset Id) (hS : ∀ p∈S, Prime p) (k : Id→ℕ) :
    primePowerProd S k≠⊥ := by
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)

set_option maxHeartbeats 900000 in
theorem primePowerProd_count (S : Finset Id) (hS : ∀ p∈S, Prime p) (k : Id→ℕ) (q : Id) :
    (normalizedFactors (primePowerProd S k)).count q = if q∈S then k q else 0 := by
  induction S using Finset.induction_on with
  | empty => simp only [primePowerProd,Finset.prod_empty,normalizedFactors_one,Multiset.count_zero,
      Finset.notMem_empty,ite_false]
  | insert p S hp ih =>
    have h := hS p (Finset.mem_insert_self _ _)
    have hS' (r : Id) (hr : r∈S) := hS r (Finset.mem_insert_of_mem hr)
    rw [show primePowerProd (insert p S) k=p^(k p)*primePowerProd S k from Finset.prod_insert hp,
      normalizedFactors_mul (pow_ne_zero _ h.ne_zero) (primePowerProd_ne_bot S hS' k),
      Multiset.count_add,h.irreducible.normalizedFactors_pow,normalize_eq,ih hS']
    by_cases he : q=p
    · subst q
      simp [hp]
    · simp [Multiset.count_replicate,he,Ne.symm he]

set_option maxHeartbeats 900000 in
theorem correction_primePowerProd (ξ : GZ) (S : Finset Id) (hS : ∀ p∈S, Prime p) (k : Id→ℕ) :
    sieveGCorrection ξ (primePowerProd S k) = ∏ p∈S,sieveGCorrection ξ (p^(k p)) := by
  induction S using Finset.induction_on with
  | empty => simpa [primePowerProd] using correction_one ξ
  | insert p S hp ih =>
    have h := hS p (Finset.mem_insert_self _ _)
    have hS' (r : Id) (hr : r∈S) := hS r (Finset.mem_insert_of_mem hr)
    have hc : IsCoprime (p^(k p)) (primePowerProd S k) := by
      apply IsCoprime.prod_right
      intro q hq
      exact (distinct_prime_coprime h (hS' q hq) (fun e => hp (e ▸ hq))).pow_left.pow_right
    rw [show primePowerProd (insert p S) k=p^(k p)*primePowerProd S k from Finset.prod_insert hp,
      sieveGCorrection_mul_coprime ξ (pow_ne_zero _ h.ne_zero) (primePowerProd_ne_bot S hS' k) hc,
      ih hS',Finset.prod_insert hp]

set_option maxHeartbeats 900000 in
theorem primePowerProd_normalizedFactors (q : Id) (hq : q≠⊥) :
    primePowerProd (normalizedFactors q).toFinset (fun p => (normalizedFactors q).count p) = q :=
  (Finset.prod_multiset_count _).symm.trans (Ideal.prod_normalizedFactors_eq_self hq)

set_option maxHeartbeats 900000 in
theorem correction_count_le_two (ξ : GZ) {q : Id} (hq : q≠⊥) (hξ : sieveGCorrection ξ q≠0) :
    ∀ p : Id, (normalizedFactors q).count p≤2 := by
  intro p
  by_contra! hn
  have hp := Multiset.count_pos.mp (lt_trans (by decide : 0<2) hn)
  have hP := prime_of_normalized_factor p hp
  have hm : ∀ u∈(normalizedFactors q).toFinset, Prime u :=
    fun u hu => prime_of_normalized_factor u (Multiset.mem_toFinset.mp hu)
  apply hξ
  rw [←primePowerProd_normalizedFactors q hq,correction_primePowerProd ξ _ hm]
  by_contra h
  exact (Finset.prod_ne_zero_iff.mp h p (Multiset.mem_toFinset.mpr hp))
    ((sieveGCorrection_prime_profile ξ p hP).2.2 _ (by omega))


set_option maxHeartbeats 900000 in
private noncomputable def extendExp (S : Finset Id) (k : ↥S→Fin 3) (p : Id) : ℕ :=
  if hp : p∈S then k ⟨p,hp⟩ else 0

set_option maxHeartbeats 900000 in
noncomputable def eulerGridIdeal (S : Finset Id) (k : ↥S→Fin 3) : Id :=
  primePowerProd S (extendExp S k)

set_option maxHeartbeats 900000 in
noncomputable def eulerGrid (S : Finset Id) : Finset Id :=
  Finset.univ.image (eulerGridIdeal S)

set_option maxHeartbeats 900000 in
theorem eulerGridIdeal_injective (S : Finset Id) (hS : ∀ p∈S, Prime p) :
    Function.Injective (eulerGridIdeal S) := by
  intro k l he
  funext p
  apply Fin.ext
  have h := congrArg (fun q => (normalizedFactors q).count p.1) he
  simp only [eulerGridIdeal,primePowerProd_count S hS,extendExp,p.2,ite_true,dite_true] at h
  exact h

set_option maxHeartbeats 900000 in
theorem mem_eulerGrid_of_correction (ξ : GZ) (S : Finset Id) (hS : ∀ p∈S, Prime p)
    {q : Id} (hq : q≠⊥) (hξ : sieveGCorrection ξ q≠0)
    (hsub : (normalizedFactors q).toFinset ⊆ S) :
    q∈eulerGrid S := by
  let k : ↥S→Fin 3 := fun p => ⟨(normalizedFactors q).count p.1,by
    have h := correction_count_le_two ξ hq hξ p.1
    omega⟩
  have hEq : normalizedFactors (eulerGridIdeal S k)=normalizedFactors q := by
    ext p
    rw [eulerGridIdeal,primePowerProd_count S hS,extendExp]
    by_cases hp : p∈S
    · simp only [hp,ite_true,dite_true,k]
    · simp only [hp,ite_false,dite_false]
      exact (Multiset.count_eq_zero_of_notMem (fun h => hp (hsub (Multiset.mem_toFinset.mpr h)))).symm
  refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
  exact (Ideal.prod_normalizedFactors_eq_self (primePowerProd_ne_bot S hS (extendExp S k))).symm.trans
    ((congrArg Multiset.prod hEq).trans (Ideal.prod_normalizedFactors_eq_self hq))

set_option maxHeartbeats 900000 in
noncomputable def primesThrough (y : ℝ) : Finset Id := (bounded y).filter Prime

set_option maxHeartbeats 900000 in
theorem mem_eulerGrid_of_norm (ξ : GZ) {y : ℝ} (hy : 0≤ y)
    {q : Id} (hq : q∈bounded y) (hξ : sieveGCorrection ξ q≠0) :
    q∈eulerGrid (primesThrough y) := by
  have hq' := (mem_bounded hy).mp hq
  refine mem_eulerGrid_of_correction ξ _ (fun p hp => (Finset.mem_filter.mp hp).2)
    hq'.1 hξ ?_
  intro p hp
  have hp' := Multiset.mem_toFinset.mp hp
  have hP := prime_of_normalized_factor p hp'
  exact Finset.mem_filter.mpr ⟨(mem_bounded hy).mpr ⟨hP.ne_zero,
    (normI_le_of_dvd hq'.1 (dvd_of_mem_normalizedFactors hp')).trans hq'.2⟩,hP⟩


set_option maxHeartbeats 900000 in
theorem eulerGrid_sum_factor (S : Finset Id) (hS : ∀ p∈S, Prime p) (F : Id→ℝ)
    (h1 : F 1=1) (hF : ∀ a b : Id, a≠⊥ → b≠⊥ → IsCoprime a b → F (a*b)=F a*F b) :
    (∑ q∈eulerGrid S,F q) = ∏ p∈S,(1+F p+F (p^2)) := by
  have hprod (U : Finset Id) (hu : ∀ p∈U, Prime p) (k : Id→ℕ) :
      F (primePowerProd U k)=∏ p∈U,F (p^(k p)) := by
    induction U using Finset.induction_on with
    | empty => simpa only [primePowerProd,Finset.prod_empty] using h1
    | insert p U hp ih =>
      have h := hu p (Finset.mem_insert_self _ _)
      have hu' (r : Id) (hr : r∈U) := hu r (Finset.mem_insert_of_mem hr)
      have hc : IsCoprime (p^(k p)) (primePowerProd U k) := by
        apply IsCoprime.prod_right
        intro q hq
        exact (distinct_prime_coprime h (hu' q hq) (fun e => hp (e ▸ hq))).pow_left.pow_right
      rw [show primePowerProd (insert p U) k=p^(k p)*primePowerProd U k from Finset.prod_insert hp,
        hF _ _ (pow_ne_zero _ h.ne_zero) (primePowerProd_ne_bot U hu' k) hc,
        ih hu',Finset.prod_insert hp]
  rw [eulerGrid,Finset.sum_image (eulerGridIdeal_injective S hS).injOn]
  calc
    _ = ∑ k : (↥S→Fin 3), ∏ p : ↥S,F (p.1^(k p:ℕ)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [eulerGridIdeal,hprod S hS,←Finset.prod_attach (s:=S),Finset.attach_eq_univ]
      exact Finset.prod_congr rfl (fun p _ => by simp only [extendExp,p.2,dite_true])
    _ = ∏ p : ↥S,∑ j : Fin 3,F (p.1^(j:ℕ)) :=
      (Fintype.prod_sum (fun (p : ↥S) (j : Fin 3) => F (p.1^(j:ℕ)))).symm
    _ = _ := by
      simp_rw [Fin.sum_univ_three]
      change (∏ p : ↥S,(F (p.1^0)+F (p.1^1)+F (p.1^2)))=_
      simp only [pow_zero,h1,pow_one]
      exact Finset.prod_attach S (fun p => 1+F p+F (p^2))


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def localAbsTilt (ξ : GZ) (δ : ℝ) (p : Id) : ℝ :=
  |sieveGCorrection ξ p| * (normI p)^δ + |sieveGCorrection ξ (p^2)| * ((normI p)^2)^δ

theorem localAbsTilt_nonneg (ξ : GZ) (δ : ℝ) {p : Id} (hp : Prime p) : 0≤ localAbsTilt ξ δ p := by
  have h := (normI_ge_one hp.ne_zero).trans' zero_le_one
  exact add_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg h _))
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _))

theorem localAbsTilt_bad (ξ : GZ) (δ : ℝ) {p : Id} (hp : Prime p)
    (hbad : ¬IsCoprime p (prin ξ)) : localAbsTilt ξ δ p = (normI p)^(δ-1) := by
  obtain ⟨h₁,h₂,_⟩ := sieveGCorrection_prime_profile ξ p hp
  unfold localAbsTilt
  have h := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  rw [h₁,h₂,ite_eq_right hbad,neg_zero,zero_div,abs_zero,zero_mul,add_zero,zero_sub,abs_neg,
    abs_of_nonneg (inv_nonneg.mpr h.le),Real.rpow_sub h,Real.rpow_one,div_eq_mul_inv,mul_comm]

theorem localAbsTilt_good (ξ : GZ) {δ : ℝ} (hδ : δ≤1/4) {p : Id} (hp : Prime p)
    (hgood : IsCoprime p (prin ξ)) : localAbsTilt ξ δ p≤9*HinzIdealConvergence.v p := by
  let n := normI p
  by_cases he : normI p = 2
  · obtain ⟨h₁,h₂,_⟩ := sieveGCorrection_prime_profile ξ p hp
    have hpow : (2:ℝ)^δ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith : δ≤1)
    have hpow' : ((2:ℝ)^2)^δ ≤ 2 := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by push_cast; linarith : ((2:ℕ):ℝ)*δ≤1)
    have hs : (2:ℝ)⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
      inv_anti₀ (by positivity) ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩)
    have hg : localG p = 1 := by norm_num [localG,sieveN_at_two he]
    rw [localAbsTilt,h₁,h₂,if_pos hgood,hg,HinzIdealConvergence.v,HinzTotientCharge.w,he]
    norm_num at hpow hpow' hs ⊢
    linarith
  have hn3 : 3≤ n := ge_three_norm hp he
  have hn : 1≤ n := by linarith
  have hn0 : 0< n := by linarith
  have hn2 : 0< n-2 := by linarith
  have hk : 0< n*(n-2) := mul_pos hn0 hn2
  have hK : n^2≤3*(n*(n-2)) := by nlinarith [mul_nonneg hn0.le (show 0≤ n-3 by linarith)]
  have hj : 1/(n*(n-2))≤3/n^2 := by
    apply (div_le_div_iff₀ hk (sq_pos_of_pos hn0)).mpr
    linarith
  obtain ⟨h₁,h₂,_⟩ := sieveGCorrection_prime_profile ξ p hp
  have e₁ : sieveGCorrection ξ p=2/(n*(n-2)) := by
    rw [h₁,ite_eq_left hgood,localG,sieveN_eq hp he]
    change (n-2)⁻¹-n⁻¹=_
    field_simp [hn0.ne',hn2.ne']; ring
  have e₂ : sieveGCorrection ξ (p^2)= -(1/(n*(n-2))) := by
    rw [h₂,ite_eq_left hgood,localG,sieveN_eq hp he]
    change -(n-2)⁻¹/n=_
    field_simp [hn0.ne',hn2.ne']
  have hs : n^δ ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have ht : (n^2)^δ ≤ Real.sqrt n := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hn
    push_cast
    linarith
  have hD : 2/(n*(n-2))≤6/n^2 := by
    convert mul_le_mul_of_nonneg_left hj (show 0≤(2:ℝ) by norm_num) using 1 <;> ring
  have hS := Real.sqrt_pos.mpr hn0
  have hQ : Real.sqrt n^2=n := Real.sq_sqrt hn0.le
  unfold localAbsTilt
  rw [e₁,e₂,abs_of_nonneg (div_nonneg (by norm_num) hk.le),abs_neg,
    abs_of_nonneg (div_nonneg (by norm_num) hk.le)]
  change 2/(n*(n-2))*n^δ+1/(n*(n-2))*(n^2)^δ≤9*((Real.sqrt n)⁻¹/n)
  calc
    _ ≤ (6/n^2)*Real.sqrt n + (3/n^2)*Real.sqrt n :=
      ( add_le_add (mul_le_mul hD hs (Real.rpow_nonneg hn0.le _) (by positivity)))
        (mul_le_mul hj ht (Real.rpow_nonneg (sq_nonneg _) _) (by positivity))
    _ = _ := by
      field_simp [hn0.ne',hS.ne']
      nlinarith [congrArg (fun u : ℝ => n*u) hQ]

theorem correction_good_tilt_total {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (ξ : GZ) {δ : ℝ} (hδ : δ≤1/4)
    (S : Finset Id) (hS : ∀ p∈S, Prime p ∧ IsCoprime p (prin ξ)) :
    ∑ p∈S,localAbsTilt ξ δ p≤270 := by
  let Y := max 1 (∑ p∈S,normI p)
  have hy (p : Id) (hp : p∈S) : normI p≤ Y :=
    (Finset.single_le_sum (fun q hq=> zero_le_one.trans (normI_ge_one (hS q hq).1.ne_zero)) hp).trans
      (le_max_right _ _)
  calc
    _ ≤ ∑ p∈S,9*HinzIdealConvergence.v p :=
      Finset.sum_le_sum (fun p hp => localAbsTilt_good ξ hδ (hS p hp).1 (hS p hp).2)
    _ = 9*(∑ p∈S,HinzIdealConvergence.v p) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have h := HinzIdealConvergence.sum_le_thirty (X:=Y) ht hn hr (le_max_left 1 _) S
        (fun p hp=>⟨(hS p hp).1.ne_zero,hy p hp⟩)
      linarith
end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem primesThrough_mono {x y : ℝ} (hx : 0≤ x) (h : x≤ y) :
    primesThrough x ⊆ primesThrough y := by
  intro p hp
  have he := (mem_bounded hx).mp (Finset.mem_filter.mp hp).1
  exact Finset.mem_filter.mpr ⟨(mem_bounded (hx.trans h)).mpr ⟨he.1,he.2.trans h⟩,(Finset.mem_filter.mp hp).2⟩

set_option maxHeartbeats 900000 in
theorem golden_prime_reciprocal_upper {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    ∃ C : ℝ, 0≤ C ∧ ∀ B≥ Real.exp 1,
      (∑ p∈primesThrough B,(normI p)⁻¹) ≤ C+2*Real.log (Real.log B) := by
  obtain ⟨T,hT,hPrime⟩ := HinzPrimePsiBridge.golden_primeIdealThetaPNT ht hn hr 1 zero_lt_one
  let A := max T (Real.exp 1)
  have hA' : Real.exp 1≤ A := le_max_right _ _
  have hA : 1< A := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hA'
  have hAlog : 1≤ Real.log A := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hA'
  let H := ∑ p∈primesThrough A,(normI p)⁻¹
  have hnon : ∀ p : Id, 0≤(normI p)⁻¹ := by intro p; unfold normI; positivity
  have hH : 0≤ H := Finset.sum_nonneg (fun p _=> hnon p)
  refine ⟨H+2,by linarith,?_⟩
  intro B hB
  have hB0 : 0≤ B := (Real.exp_pos 1).le.trans hB
  have hBlog : 1≤ Real.log B := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hB
  by_cases h : A≤ B
  · have hE := prime_ideal_harmonic_interval_error hA h zero_le_one
      (fun t ht' => hPrime t ((le_max_left _ _).trans ht'.1))
    have hu := le_of_abs_le hE
    have hr : Real.log (Real.log B/Real.log A)≤ Real.log (Real.log B) := by
      apply Real.log_le_log
      · exact div_pos (zero_lt_one.trans_le hBlog) (zero_lt_one.trans_le hAlog)
      · exact div_le_self (zero_le_one.trans hBlog) hAlog
    have hc : 2/Real.log A≤2 := div_le_self (by norm_num) hAlog
    have hsum : (∑ p∈primesThrough B,(normI p)⁻¹)=H+primeIdealHarmonic A B := by
      rw [←Finset.sum_filter_add_sum_filter_not (primesThrough B) (fun p=> normI p≤ A)]
      congr 1
      · apply Finset.sum_congr _ (fun _ _=> rfl)
        ext p
        simp only [primesThrough,Finset.mem_filter,mem_bounded hB0,
          mem_bounded (zero_le_one.trans hA.le)]
        constructor
        · rintro ⟨⟨⟨hn₀, _⟩, hP⟩, hnA⟩
          exact ⟨⟨hn₀,hnA⟩,hP⟩
        · rintro ⟨⟨hn₀,hnA⟩,hP⟩
          exact ⟨⟨⟨hn₀,hnA.trans h⟩,hP⟩,hnA⟩
      · unfold primeIdealHarmonic
        apply Finset.sum_congr _ (fun _ _=> rfl)
        ext p
        simp [primesThrough,and_assoc]
    rw [hsum]
    linarith
  · have he : (∑ p∈primesThrough B,(normI p)⁻¹)≤ H :=
      Finset.sum_le_sum_of_subset_of_nonneg (primesThrough_mono hB0 (le_of_not_ge h)) (fun p _ _=> hnon p)
    linarith [Real.log_nonneg hBlog]


set_option maxHeartbeats 900000 in
noncomputable def excludedPrimeIdeals (ξ : GZ) : Finset Id :=
  (normalizedFactors (prin ξ)).toFinset

set_option maxHeartbeats 900000 in
theorem mem_excludedPrimeIdeals {ξ : GZ} (hξ : ξ≠0) {p : Id} (hp : Prime p) :
    p∈excludedPrimeIdeals ξ ↔ ¬IsCoprime p (prin ξ) := by
  have hQ := HinzDivisorMoment.prin_ne hξ
  have hm := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  rw [excludedPrimeIdeals,Multiset.mem_toFinset,Ideal.mem_normalizedFactors_iff hQ]
  rw [Ideal.isCoprime_iff_sup_eq]
  refine ⟨fun h hc => (Ideal.isPrime_of_prime hp).ne_top ((sup_eq_left.mpr h.2).symm.trans hc),?_⟩
  intro h
  exact ⟨Ideal.isPrime_of_prime hp,le_sup_right.trans (hm.eq_of_le h le_sup_left).symm.le⟩

set_option maxHeartbeats 900000 in
private theorem normI_finset_prod (S : Finset Id) :
    normI (∏ q∈S,q) = ∏ q∈S,normI q := by
  have h1 : normI (1:Id)=1 := by
    rw [Ideal.one_eq_top,normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,h1]
  | insert q S hq ih => rw [Finset.prod_insert hq,normI_mul,ih,Finset.prod_insert hq]

set_option maxHeartbeats 900000 in
theorem excludedPrimeIdeals_card {ξ : GZ} (hξ : ξ≠0) :
    ((excludedPrimeIdeals ξ).card:ℝ)*Real.log 2≤ Real.log (normI (prin ξ)) := by
  let S := excludedPrimeIdeals ξ
  have hQ := HinzDivisorMoment.prin_ne hξ
  have hp (p : Id) (hp : p∈S) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hD : (∏ q∈S,q) ∣ prin ξ :=
    (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hQ).dvd
  have hN : normI (∏ q∈S,q)≤ normI (prin ξ) := normI_le_of_dvd hQ hD
  have hP : 0< normI (∏ q∈S,q) := by
    rw [normI_finset_prod]
    exact Finset.prod_pos (fun p h => zero_lt_one.trans_le (normI_ge_one (hp p h).ne_zero))
  have he := Real.log_le_log hP hN
  rw [normI_finset_prod,Real.log_prod (fun p h => (zero_lt_one.trans_le (normI_ge_one (hp p h).ne_zero)).ne')] at he
  calc
    _ = ∑ _p∈S,Real.log 2 := by simp [S]
    _ ≤ ∑ p∈S,Real.log (normI p) := Finset.sum_le_sum
      (fun p h => Real.log_le_log (by norm_num) (ge_two_norm (hp p h)))
    _ ≤ _ := he

set_option maxHeartbeats 900000 in
theorem bad_prime_tilt_sum {ξ : GZ} (hξ : ξ≠0) {B : ℝ} (hB : Real.exp 4≤ B)
    (S : Finset Id) (hS : ∀ p∈S, Prime p ∧ ¬IsCoprime p (prin ξ)) :
    let δ := (Real.log B)⁻¹
    (∑ p∈S,localAbsTilt ξ δ p) ≤
      Real.exp 1 * ((∑ p∈primesThrough B,(normI p)⁻¹) +
        Real.log (normI (prin ξ))/(Real.log 2*B)) := by
  dsimp only
  let δ := (Real.log B)⁻¹
  have hB0 : 0< B := (Real.exp_pos 4).trans_le hB
  have hL : 4≤ Real.log B := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hB
  have hL0 : 0< Real.log B := by linarith
  have hδ : 0<δ := inv_pos.mpr hL0
  have hδ₁ : δ≤1/4 := by simpa only [δ,one_div] using one_div_le_one_div_of_le (by norm_num) hL
  have hExp : B^δ=Real.exp 1 := by
    rw [Real.rpow_def_of_pos hB0,show Real.log B*δ=1 from mul_inv_cancel₀ hL0.ne']
  have hL3 := Real.log_pos (by norm_num : (1:ℝ)<2)
  let T := S.filter (fun p=> normI p≤ B)
  let U := S.filter (fun p=>¬normI p≤ B)
  have hT : T⊆primesThrough B := by
    intro p hp
    obtain ⟨hp,hN⟩ := Finset.mem_filter.mp hp
    have hP := (hS p hp).1
    exact Finset.mem_filter.mpr ⟨(mem_bounded hB0.le).mpr ⟨hP.ne_zero,hN⟩,hP⟩
  have hU : U⊆excludedPrimeIdeals ξ := by
    intro p hp
    obtain ⟨hP,hbad⟩ := hS p (Finset.mem_filter.mp hp).1
    exact (mem_excludedPrimeIdeals hξ hP).mpr hbad
  have hsmall : (∑ p∈T,localAbsTilt ξ δ p) ≤ Real.exp 1*(∑ p∈primesThrough B,(normI p)⁻¹) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p∈T,Real.exp 1*(normI p)⁻¹ := Finset.sum_le_sum (fun p hp=> by
        obtain ⟨hp,hN⟩ := Finset.mem_filter.mp hp
        obtain ⟨hP,hbad⟩ := hS p hp
        have hN0 := zero_lt_one.trans_le (normI_ge_one hP.ne_zero)
        rw [localAbsTilt_bad ξ δ hP hbad,Real.rpow_sub hN0,Real.rpow_one,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hExp ▸ Real.rpow_le_rpow hN0.le hN hδ.le)
          (inv_nonneg.mpr hN0.le))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT (fun p hp _=> by
        have hP := (Finset.mem_filter.mp hp).2
        exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one hP.ne_zero))))
  have hlarge : (∑ p∈U,localAbsTilt ξ δ p) ≤ Real.exp 1*(Real.log (normI (prin ξ))/(Real.log 2*B)) := by
    have hCard := (mul_le_mul_of_nonneg_right
      (show (U.card:ℝ)≤(excludedPrimeIdeals ξ).card from by exact_mod_cast Finset.card_le_card hU)
      hL3.le).trans (excludedPrimeIdeals_card hξ)
    calc
      _ ≤ ∑ p∈U,Real.exp 1/B := Finset.sum_le_sum (fun p hp => by
        obtain ⟨hp,hnB⟩ := Finset.mem_filter.mp hp
        have hP := (hS p hp).1
        rw [localAbsTilt_bad ξ δ hP (hS p hp).2]
        calc
          _ ≤ B^(δ-1) := Real.rpow_le_rpow_of_nonpos hB0 (le_of_not_ge hnB) (by linarith)
          _ = _ := by rw [Real.rpow_sub hB0,Real.rpow_one,hExp])
      _ = (U.card:ℝ)*(Real.exp 1/B) := by simp
      _ ≤ _ := by
        rw [show (U.card:ℝ)*(Real.exp 1/B)=Real.exp 1*((U.card:ℝ)/B) by ring]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have h := (div_le_div_iff₀ hB0 (mul_pos hL3 hB0)).mpr
          (show (U.card:ℝ)*(Real.log 2*B)≤ Real.log (normI (prin ξ))*B by
            rw [←mul_assoc]
            exact mul_le_mul_of_nonneg_right hCard hB0.le)
        exact h
  change (∑ p∈S,localAbsTilt ξ δ p)≤_
  rw [←Finset.sum_filter_add_sum_filter_not S (fun p=> normI p≤ B)]
  dsimp only [T] at hsmall
  dsimp only [U] at hlarge
  linarith


end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiUnweightedSector HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
noncomputable def tiltedCorrection (ξ : GZ) (δ : ℝ) (q : Id) : ℝ :=
  |sieveGCorrection ξ q| * (normI q)^δ

set_option maxHeartbeats 900000 in
theorem tiltedCorrection_nonneg (ξ : GZ) (δ : ℝ) (q : Id) :
    0≤ tiltedCorrection ξ δ q := by
  unfold tiltedCorrection
  exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by unfold normI; positivity) _)

set_option maxHeartbeats 900000 in
noncomputable def signedEulerFinite (ξ : GZ) (S : Finset Id) : ℝ :=
  ∏ p∈S,(1+sieveGCorrection ξ p+sieveGCorrection ξ (p^2))

set_option maxHeartbeats 900000 in
theorem eulerGrid_tilted_sum (ξ : GZ) (δ : ℝ) (S : Finset Id) (hS : ∀ p∈S, Prime p) :
    ∑ q∈eulerGrid S,tiltedCorrection ξ δ q ≤ Real.exp (∑ p∈S,localAbsTilt ξ δ p) := by
  have hN : normI (1:Id)=1 := by
    rw [Ideal.one_eq_top,normI,←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]
  rw [eulerGrid_sum_factor S hS (tiltedCorrection ξ δ) (by
      simp only [tiltedCorrection,correction_one,hN,abs_one,Real.one_rpow,mul_one]) (by
      intro a b ha hb h
      rw [tiltedCorrection,sieveGCorrection_mul_coprime ξ ha hb h,abs_mul,normI_mul,
        Real.mul_rpow (zero_le_one.trans (normI_ge_one ha)) (zero_le_one.trans (normI_ge_one hb))]
      unfold tiltedCorrection
      ring)]
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have h := (tiltedCorrection_nonneg ξ δ p)
    have h' := (tiltedCorrection_nonneg ξ δ (p^2))
    linarith
  · intro p hp
    unfold tiltedCorrection
    rw [HinzBadPrimePowers.normI_pow]
    have hh := Real.add_one_le_exp (localAbsTilt ξ δ p)
    unfold localAbsTilt at hh ⊢
    linarith

set_option maxHeartbeats 900000 in
private theorem tiltedCorrection_le_grid (ξ : GZ) {y δ : ℝ} (hy : 0≤ y) :
    (∑ d∈bounded y,tiltedCorrection ξ δ d) ≤
      ∑ d∈eulerGrid (primesThrough y),tiltedCorrection ξ δ d := by
  let S := eulerGrid (primesThrough y)
  have he : (∑ d∈(bounded y)∩S,tiltedCorrection ξ δ d) =
      ∑ d∈bounded y,tiltedCorrection ξ δ d := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro d hd h
    have hh : sieveGCorrection ξ d=0 := not_ne_iff.mp
      (fun hc => h (Finset.mem_inter.mpr ⟨hd,mem_eulerGrid_of_norm ξ hy hd hc⟩))
    simp only [tiltedCorrection,hh,abs_zero,zero_mul]
  rw [←he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun d _ _=> tiltedCorrection_nonneg ξ δ d)

set_option maxHeartbeats 900000 in
theorem paperG_finite_euler_error {r s y δ : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (ξ : GZ) (hy : Real.exp 1≤ y) (hδ : 0<δ) :
    let κ := idealDensity r s
    let S := primesThrough y
    |paperG ξ ⊤ y-κ*(1+Real.log y)*signedEulerFinite ξ S| ≤
      (306+3*|κ|/δ)*Real.exp (∑ p∈S,localAbsTilt ξ δ p) := by
  let κ := idealDensity r s
  let S := primesThrough y
  let E := eulerGrid S
  let M := Real.exp (∑ p∈S,localAbsTilt ξ δ p)
  let c := sieveGCorrection ξ
  let L := Real.log y
  let w := tiltedCorrection ξ δ
  have hy1 : 1≤ y := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hy
  have hy0 := zero_lt_one.trans_le hy1
  have hL : 1≤ L := by
    simpa only [L,Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy
  have hS : ∀ p∈S, Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hGrid : ∑ d∈E,w d≤ M := eulerGrid_tilted_sum ξ δ S hS
  have hNorm : ∑ d∈bounded y,w d≤ M := (tiltedCorrection_le_grid ξ hy0.le).trans hGrid
  have hw (d : Id) (hd : d≠⊥) : |c d|≤ w d := by
    have h := normI_ge_one hd
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow h hδ.le)
  have hw' (d : Id) (hd : d≠⊥) : |c d| * Real.log (normI d)≤ w d/δ := by
    dsimp only [w,tiltedCorrection]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_rpow_div (zero_le_one.trans (normI_ge_one hd)) hδ) (abs_nonneg _)
  have hAbs : ∑ d∈bounded y,|c d|≤ M :=
    (Finset.sum_le_sum (fun d hd => hw d ((mem_bounded hy0.le).mp hd).1)).trans hNorm
  have hLog : ∑ d∈bounded y,|c d| * Real.log (normI d)≤ M/δ := by
    exact (Finset.sum_le_sum (fun d hd=> hw' d ((mem_bounded hy0.le).mp hd).1)).trans
      (by rw [←Finset.sum_div]; exact div_le_div_of_nonneg_right hNorm hδ.le)
  have hFinite : (∑ d∈E,c d)=signedEulerFinite ξ S :=
    eulerGrid_sum_factor S hS c (correction_one ξ)
      (fun _ _ ha hb hc=> sieveGCorrection_mul_coprime ξ ha hb hc)
  have he : (∑ d∈bounded y,c d) = ∑ d∈E∩bounded y,c d := by
    rw [Finset.inter_comm]
    symm
    exact Finset.sum_subset Finset.inter_subset_left (fun d hd hh =>
      not_ne_iff.mp (fun hc => hh (Finset.mem_inter.mpr ⟨hd,mem_eulerGrid_of_norm ξ hy0.le hd hc⟩)))
  have hTail : |(∑ d∈bounded y,c d)-signedEulerFinite ξ S|≤ M/δ/L := by
    rw [he,←hFinite,←Finset.sum_inter_add_sum_sdiff E (bounded y),sub_add_cancel_left,abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ d∈E\bounded y,w d/δ/L := Finset.sum_le_sum (fun d hd=> by
        obtain ⟨he,hnB⟩ := Finset.mem_sdiff.mp hd
        have hd0 : d≠⊥ := by
          obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
          exact primePowerProd_ne_bot S hS _
        have hN : y< normI d := lt_of_not_ge (fun h=> hnB ((mem_bounded hy0.le).mpr ⟨hd0,h⟩))
        apply (le_div_iff₀ (zero_lt_one.trans_le hL)).mpr
        exact (mul_le_mul_of_nonneg_left (Real.log_le_log hy0 hN.le) (abs_nonneg _)).trans (hw' d hd0))
      _ ≤ _ := by
        rw [←Finset.sum_div,←Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (zero_le_one.trans hL)
        apply div_le_div_of_nonneg_right _ hδ.le
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun d _ _=> tiltedCorrection_nonneg ξ δ d)).trans hGrid
  have hMaster := paperG_harmonic_main_error ht hn hr ξ hy1
  change |paperG ξ ⊤ y - κ*(1+L)*(∑ d∈bounded y,c d)| ≤
    306*(∑ d∈bounded y,|c d|)+|κ| * (∑ d∈bounded y,|c d| * Real.log (normI d)) at hMaster
  have hM : |paperG ξ ⊤ y - κ*(1+L)*(∑ d∈bounded y,c d)|≤306*M+|κ| * (M/δ) :=
    hMaster.trans (add_le_add (mul_le_mul_of_nonneg_left hAbs (by norm_num))
      (mul_le_mul_of_nonneg_left hLog (abs_nonneg _)))
  have hErr : |κ*(1+L)*((∑ d∈bounded y,c d)-signedEulerFinite ξ S)|≤2*|κ| * (M/δ) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0≤1+L)]
    have hh : (1+L)*(M/δ/L)≤2*(M/δ) := by
      have hd : 0< L := zero_lt_one.trans_le hL
      calc
        _ = (M/δ)*((1+L)/L) := by ring
        _ ≤ (M/δ)*2 := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.exp_nonneg _) hδ.le)
          exact (div_le_iff₀ hd).mpr (by linarith)
        _ = _ := by ring
    calc
      _ ≤ |κ| * (1+L)*(M/δ/L) := mul_le_mul_of_nonneg_left hTail (mul_nonneg (abs_nonneg _) (by linarith))
      _ = |κ| * ((1+L)*(M/δ/L)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by ring_nf; rfl)
  change |paperG ξ ⊤ y-κ*(1+L)*signedEulerFinite ξ S| ≤ (306+3*|κ|/δ)*M
  rw [show paperG ξ ⊤ y-κ*(1+L)*signedEulerFinite ξ S =
      (paperG ξ ⊤ y-κ*(1+L)*(∑ d∈bounded y,c d))+
      κ*(1+L)*((∑ d∈bounded y,c d)-signedEulerFinite ξ S) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hM hErr).trans (by ring_nf; rfl))

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiUnweightedSector HinzMobius GoldenDirectSieve UniqueFactorizationMonoid Filter
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
noncomputable def neutralEulerFactor (p : Id) : ℝ :=
  if Prime p then (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹)⁻¹ else 1

set_option maxHeartbeats 900000 in
noncomputable def badEulerFactor (p : Id) : ℝ := (sieveN p-2)/(sieveN p-1)

set_option maxHeartbeats 900000 in
noncomputable def badEulerProduct (ξ : GZ) : ℝ := ∏ p∈excludedPrimeIdeals ξ,badEulerFactor p

set_option maxHeartbeats 900000 in
theorem prime_neutralEulerFactor (p : Id) (hp : Prime p) :
    1≤ neutralEulerFactor p := by
  by_cases he : normI p = 2
  · simp [neutralEulerFactor,hp,he]
  have hn := ge_three_norm hp he
  have hN : 4≤(normI p-1)^2 := by nlinarith [sq_nonneg (normI p-3)]
  have hd : 0<1-((normI p-1)^2)⁻¹ := by
    have he : ((normI p-1)^2)⁻¹≤(4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
    linarith
  unfold neutralEulerFactor
  rw [ite_eq_left hp,if_neg he]
  exact (one_le_inv₀ hd).mpr (sub_le_self _ (inv_nonneg.mpr (sq_nonneg _)))

set_option maxHeartbeats 900000 in
theorem one_le_neutralEulerFactor (p : Id) : 1≤ neutralEulerFactor p := by
  by_cases h : Prime p
  · exact prime_neutralEulerFactor p h
  · simp [neutralEulerFactor,h]

set_option maxHeartbeats 900000 in
theorem badEulerFactor_pos {p : Id} (hp : Prime p) : 0< badEulerFactor p := by
  have hn := sieveN_ge p
  exact div_pos (by linarith) (by linarith)

set_option maxHeartbeats 900000 in
theorem badEulerFactor_le_one {p : Id} (hp : Prime p) : badEulerFactor p≤1 := by
  have hn := sieveN_ge p
  exact (div_le_one (by linarith : 0< sieveN p-1)).mpr (by linarith)

set_option maxHeartbeats 900000 in
theorem log_badEulerFactor_lower {p : Id} (hp : Prime p) :
    -(3/(normI p))≤ Real.log (badEulerFactor p) := by
  by_cases hev : normI p = 2
  · have hB : badEulerFactor p = (2:ℝ)⁻¹ := by norm_num [badEulerFactor,sieveN_at_two hev]
    rw [hB,hev,Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hn := ge_three_norm hp hev
  have hn0 : 0< normI p := by linarith
  have h1 : 0< normI p-1 := by linarith
  have h2 : 0< normI p-2 := by linarith
  have hP := badEulerFactor_pos hp
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hP)
  rw [Real.log_inv] at he
  have hEx : (badEulerFactor p)⁻¹-1 = 1/(normI p-2) := by
    rw [badEulerFactor,sieveN_eq hp hev,inv_div]
    field_simp [h2.ne']; ring
  rw [hEx] at he
  have hM : 1/(normI p-2)≤3/(normI p) := (div_le_div_iff₀ h2 hn0).mpr (by linarith)
  linarith

set_option maxHeartbeats 900000 in
theorem signedEulerFinite_factor {ξ : GZ} (hξ : ξ≠0) (S : Finset Id) (hS : ∀ p∈S, Prime p) :
    signedEulerFinite ξ S =
      (∏ p∈S,neutralEulerFactor p)*(∏ p∈S∩excludedPrimeIdeals ξ,badEulerFactor p) := by
  have hpoint (p : Id) (hp : p∈S) :
      1+sieveGCorrection ξ p+sieveGCorrection ξ (p^2) =
        neutralEulerFactor p*(if p∈excludedPrimeIdeals ξ then badEulerFactor p else 1) := by
    have hP := hS p hp
    have h := sieveGCorrection_local_singular ξ p hP
    have hn : 0< neutralEulerFactor p := zero_lt_one.trans_le (prime_neutralEulerFactor p hP)
    have he : neutralEulerFactor p = (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹)⁻¹ := ite_eq_left hP
    have hz : (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹)≠0 := by
      intro hz; rw [he,hz,inv_zero] at hn; exact lt_irrefl _ hn
    have hx := congrArg (fun t : ℝ=> t*neutralEulerFactor p) h
    rw [mul_assoc,show (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹)*neutralEulerFactor p=1 by rw [he,mul_inv_cancel₀ hz],mul_one] at hx
    rw [hx,mul_comm]
    by_cases hC : IsCoprime p (prin ξ)
    · rw [ite_eq_left hC,ite_eq_right (fun h=>((mem_excludedPrimeIdeals hξ hP).mp h) hC)]
    · rw [ite_eq_right hC,ite_eq_left ((mem_excludedPrimeIdeals hξ hP).mpr hC),badEulerFactor]
  unfold signedEulerFinite
  rw [Finset.prod_congr rfl hpoint,Finset.prod_mul_distrib]
  congr 1
  rw [←Finset.prod_filter]
  congr 1

set_option maxHeartbeats 900000 in
theorem signedEulerFinite_lower {ξ : GZ} (hξ : ξ≠0) (S : Finset Id) (hS : ∀ p∈S, Prime p) :
    (∏ p∈S,neutralEulerFactor p)*badEulerProduct ξ≤ signedEulerFinite ξ S := by
  rw [signedEulerFinite_factor hξ S hS,badEulerProduct]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun p _=>(zero_le_one.trans (one_le_neutralEulerFactor p))))
  have hp (p : Id) (hp : p∈excludedPrimeIdeals ξ) : Prime p :=
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  rw [←Finset.prod_sdiff (Finset.inter_subset_right : S∩excludedPrimeIdeals ξ ⊆ excludedPrimeIdeals ξ)]
  have hprod : ∏ p∈excludedPrimeIdeals ξ\(S∩excludedPrimeIdeals ξ),badEulerFactor p≤1 := by
    calc
      _ ≤ ∏ _p∈excludedPrimeIdeals ξ\(S∩excludedPrimeIdeals ξ),(1:ℝ) :=
        Finset.prod_le_prod₀
          (fun p h => (badEulerFactor_pos (hp p (Finset.mem_sdiff.mp h).1)).le)
          (fun p h => badEulerFactor_le_one (hp p (Finset.mem_sdiff.mp h).1))
      _ = _ := Finset.prod_const_one
  exact (mul_le_mul_of_nonneg_right hprod
    (Finset.prod_nonneg (fun p h => (badEulerFactor_pos (hS p (Finset.mem_inter.mp h).1)).le))).trans_eq (one_mul _)

set_option maxHeartbeats 900000 in
theorem badEulerProduct_lower (ξ : GZ) :
    Real.exp (-3*(∑ p∈excludedPrimeIdeals ξ,(normI p)⁻¹))≤ badEulerProduct ξ := by
  let S := excludedPrimeIdeals ξ
  have hP (p : Id) (hp : p∈S) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hp : 0< badEulerProduct ξ := Finset.prod_pos (fun p h => badEulerFactor_pos (hP p h))
  rw [←Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  rw [badEulerProduct,Real.log_prod (fun p h => (badEulerFactor_pos (hP p h)).ne'),Finset.mul_sum]
  exact Finset.sum_le_sum (fun p h => by
    simpa only [neg_mul,div_eq_mul_inv] using log_badEulerFactor_lower (hP p h))

set_option maxHeartbeats 900000 in
noncomputable def neutralEulerConstant : ℝ :=
  Real.exp (∑' p : Id,Real.log (neutralEulerFactor p))

set_option maxHeartbeats 900000 in
theorem neutralEulerConstant_pos : 0< neutralEulerConstant := Real.exp_pos _

set_option maxHeartbeats 900000 in
theorem neutralEuler_log_summable {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    Summable (fun p : Id => Real.log (neutralEulerFactor p)) := by
  apply summable_of_sum_le (c:=270) (fun p=> Real.log_nonneg (one_le_neutralEulerFactor p))
  intro S
  let T := S.filter Prime
  have heq : (∑ p∈T, Real.log (neutralEulerFactor p)) = ∑ p∈S, Real.log (neutralEulerFactor p) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hp' : ¬Prime p := fun h=> hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [neutralEulerFactor,hp']
  rw [←heq]
  refine (Finset.sum_le_sum (fun p hp=>?_)).trans (correction_good_tilt_total ht hn hr 1 (δ:=0) (by norm_num)
    T (fun p hp=>⟨(Finset.mem_filter.mp hp).2,?_⟩))
  · have hP := (Finset.mem_filter.mp hp).2
    have hu : IsCoprime p (prin (1:GZ)) := by
      rw [prin,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.isCoprime_iff_sup_eq,sup_top_eq]
    have h := sieveGCorrection_local_singular 1 p hP
    rw [ite_eq_left hu] at h
    have hne : (if normI p = 2 then 1 else 1-((normI p-1)^2)⁻¹)≠0 := by
      intro hz; rw [hz,mul_zero] at h; exact zero_ne_one h
    have he : neutralEulerFactor p = 1+sieveGCorrection 1 p+sieveGCorrection 1 (p^2) := by
      unfold neutralEulerFactor
      rw [ite_eq_left hP,eq_comm,←one_div,eq_div_iff hne]
      exact h
    have hU := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (prime_neutralEulerFactor p hP))
    rw [he] at hU ⊢
    unfold localAbsTilt
    simp only [Real.rpow_zero,mul_one]
    linarith [le_abs_self (sieveGCorrection 1 p),le_abs_self (sieveGCorrection 1 (p^2))]
  · rw [prin,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.isCoprime_iff_sup_eq,sup_top_eq]

set_option maxHeartbeats 900000 in
theorem neutralEuler_hasProd {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    HasProd neutralEulerFactor neutralEulerConstant := by
  have hs := (neutralEuler_log_summable ht hn hr).hasSum
  unfold HasSum at hs
  unfold HasProd neutralEulerConstant
  exact (Real.continuous_exp.continuousAt.tendsto.comp hs).congr (fun S=> by
    simp only [Function.comp_apply,Real.exp_sum]
    exact Finset.prod_congr rfl (fun p _=> Real.exp_log (zero_lt_one.trans_le (one_le_neutralEulerFactor p))))

set_option maxHeartbeats 900000 in
theorem neutralEuler_tendsto_norm {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r) :
    Tendsto (fun y : ℝ => ∏ p∈primesThrough y,neutralEulerFactor p) atTop (nhds neutralEulerConstant) := by
  let U (y : ℝ) := insert (⊥:Id) (bounded y)
  have hU : Tendsto U atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro S
    let Y := max 0 (∑ p∈S,normI p)
    filter_upwards [eventually_ge_atTop Y] with y hy
    intro p hp
    by_cases hp0 : p=⊥
    · subst p
      exact Finset.mem_insert_self _ _
    · have hN : normI p≤∑ p∈S,normI p :=
        Finset.single_le_sum (fun q _=> by unfold normI; positivity) hp
      apply Finset.mem_insert_of_mem
      exact (mem_bounded ((le_max_left _ _).trans hy)).mpr ⟨hp0,hN.trans ((le_max_right _ _).trans hy)⟩
  have h := neutralEuler_hasProd ht hn hr
  unfold HasProd at h
  apply (h.comp hU).congr
  intro y
  change ∏ p∈U y,neutralEulerFactor p=_
  rw [primesThrough,Finset.prod_filter]
  have h0 : ¬Prime (⊥:Id) := fun h => h.ne_zero rfl
  have hbot : (⊥:Id)∉bounded y := by
    by_cases hy : 0≤ y
    · exact fun h => ((mem_bounded hy).mp h).1 rfl
    · exact fun h => by simp [bounded] at h
  dsimp only [U]
  rw [Finset.prod_insert hbot,neutralEulerFactor,ite_eq_right h0,one_mul]
  refine Finset.prod_congr rfl (fun p _=>?_ )
  by_cases hp : Prime p
  · rw [ite_eq_left hp]
  · simp [neutralEulerFactor,hp]

end Zsqrt3Chen.HinzSwitch

end
