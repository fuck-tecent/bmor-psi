import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part024
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part021
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part007
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def primeIdealPsi (x : ℝ) : ℝ :=
  ∑ q∈bounded x,lambdaI q

private theorem lambda_ideal_nonneg (q : Id) : 0≤lambdaI q := by
  unfold lambdaI
  split_ifs with h
  · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
  · exact le_rfl

theorem primeIdealPsi_sub_theta (x : ℝ) :
    primeIdealPsi x-primeIdealTheta x =
      ∑ q∈bounded x with ¬Prime q,lambdaI q := by
  let B := bounded x
  have ht : (∑ q∈B with Prime q,lambdaI q) = primeIdealTheta x := by
    unfold primeIdealTheta
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hp : Prime q := (Finset.mem_filter.mp hq).2
    have h := lambdaI_power q hp 0
    simpa only [Nat.zero_add,pow_one] using h
  change (∑ q∈B,lambdaI q)-primeIdealTheta x = _
  rw [←Finset.sum_filter_add_sum_filter_not B (fun q => Prime q) lambdaI,ht,add_sub_cancel_left]

 

theorem primeIdealPsi_theta_error {r s x : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hx : 1≤x) :
    0≤primeIdealPsi x-primeIdealTheta x ∧
      primeIdealPsi x-primeIdealTheta x≤(3*Real.sqrt x+1)*Real.log x := by
  rw [primeIdealPsi_sub_theta]
  refine ⟨Finset.sum_nonneg (fun q _ => lambda_ideal_nonneg q),?_⟩
  let B := (bounded x).filter (fun q => ¬Prime q)
  let P := (bounded (Real.sqrt x)).filter (fun p => Prime p)
  let E (p : Id) := Finset.range ⌊Real.log x/Real.log (normI p)⌋₊
  let W (p : Id) (k : ℕ) (q : Id) : ℝ :=
    if q=p^(k+1) then Real.log (normI p) else 0
  have hx₀ := zero_lt_one.trans_le hx
  have hL := Real.log_nonneg hx
  have hpn (p : Id) (hp : p∈P) : 0<Real.log (normI p) := by
    have hp' : Prime p := (Finset.mem_filter.mp hp).2
    exact Real.log_pos (lt_of_lt_of_le (by norm_num) (HinzBadPrimePowers.two_le_prime_norm hp'))
  have hW (p : Id) (hp : p∈P) (k : ℕ) (q : Id) : 0≤W p k q := by
    unfold W
    split
    · exact (hpn p hp).le
    · exact le_rfl
  have hpoint (q : Id) (hq : q∈B) :
      lambdaI q ≤ ∑ p∈P,∑ k∈E p,W p k q := by
    by_cases hP' : ∃ p : Id, Prime p ∧ ∃ k : ℕ, q=p^(k+1)
    · obtain ⟨p,hp,k,he⟩ := hP'
      obtain ⟨hqB,hqnp⟩ := Finset.mem_filter.mp hq
      have hk₀ : k≠0 := by
        intro hk
        apply hqnp
        simpa [hk,he] using hp
      have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
      have hlogP : 0<Real.log (normI p) :=
        Real.log_pos (lt_of_lt_of_le (by norm_num) (HinzBadPrimePowers.two_le_prime_norm hp))
      have hN := (mem_bounded hx₀.le).mp hqB
      have hY : (normI p)^(k+1)≤x := by
        have h := hN.2
        rwa [he,HinzBadPrimePowers.normI_pow] at h
      have hN₂ : normI p ≤ Real.sqrt x :=
        Real.le_sqrt_of_sq_le ((pow_le_pow_right₀ (normI_ge_one hp.ne_zero)
          (show (2:ℕ)≤k+1 by omega)).trans hY)
      have hpP : p∈P := Finset.mem_filter.mpr
        ⟨(mem_bounded (Real.sqrt_nonneg x)).mpr ⟨hp.ne_zero,hN₂⟩,hp⟩
      have hl := Real.log_le_log (pow_pos hp₀ _) hY
      rw [Real.log_pow] at hl
      have heIdx : k+1≤⌊Real.log x/Real.log (normI p)⌋₊ :=
        (Nat.le_floor_iff (div_nonneg hL hlogP.le)).mpr ((le_div_iff₀ hlogP).mpr hl)
      have hkE : k∈E p := Finset.mem_range.mpr (by omega)
      have hh := Finset.single_le_sum (f:=fun j=>W p j q) (fun j _=>hW p hpP j q) hkE
      have hW_eq : W p k q=Real.log (normI p) := ite_eq_left he
      rw [hW_eq] at hh
      rw [(congrArg lambdaI he).trans (lambdaI_power p hp k)]
      exact hh.trans (Finset.single_le_sum
        (f:=fun a=> ∑ j∈E a,W a j q) (fun a ha=>Finset.sum_nonneg (fun j _=>hW a ha j q)) hpP)
    · rw [lambdaI,dite_eq_right hP']
      exact Finset.sum_nonneg (fun p hp=>Finset.sum_nonneg (fun k _=>hW p hp k q))
  have hcol (p : Id) (hp : p∈P) :
      (∑ k∈E p, ∑ q∈B,W p k q) ≤ Real.log x := by
    calc
      _ ≤ ∑ _k∈E p,Real.log (normI p) := Finset.sum_le_sum (fun k _=> by
        dsimp only [W]
        rw [Finset.sum_ite_eq']
        split
        · exact le_rfl
        · exact (hpn p hp).le)
      _ = (⌊Real.log x/Real.log (normI p)⌋₊:ℝ)*Real.log (normI p) := by simp [E]
      _ ≤ (Real.log x/Real.log (normI p))*Real.log (normI p) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hL (hpn p hp).le)) (hpn p hp).le
      _ = _ := div_mul_cancel₀ _ (hpn p hp).ne'
  have hcard : (P.card:ℝ)≤3*Real.sqrt x+1 :=
    card_real htr hnm hr1 (Real.sqrt_pos.mpr hx₀) P
      (fun p hp => (mem_bounded (Real.sqrt_nonneg x)).mp (Finset.mem_filter.mp hp).1)
  change (∑ q∈B,lambdaI q)≤ _
  calc
    _ ≤ ∑ q∈B,∑ p∈P,∑ k∈E p,W p k q := Finset.sum_le_sum hpoint
    _ = ∑ p∈P,∑ k∈E p,∑ q∈B,W p k q := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun p _=>Finset.sum_comm)
    _ ≤ ∑ _p∈P,Real.log x := Finset.sum_le_sum hcol
    _ = (P.card:ℝ)*Real.log x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hL


def PrimeIdealPsiPNT : Prop :=
  ∀ η : ℝ, 0<η → ∃ T : ℝ, 1<T ∧ ∀ x≥T, |primeIdealPsi x-x|≤η*x

private theorem prime_power_error_eventual {η : ℝ} (hη : 0<η) :
    ∃ X : ℝ, 1<X ∧ ∀ x≥X, (3*Real.sqrt x+1)*Real.log x≤η*x := by
  let T := max 1 (32/η)
  let X := Real.exp T
  have hT : 1≤T := le_max_left _ _
  have hX : 1<X := Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le hT)
  refine ⟨X,hX,?_⟩
  intro x hx
  have hx₁ := hX.trans_le hx
  have hx₀ := zero_lt_one.trans hx₁
  have hlog : T≤Real.log x := by
    have h := Real.log_le_log (Real.exp_pos T) hx
    rwa [Real.log_exp] at h
  have hL := Real.log_pos hx₁
  have hS : 1≤Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hx₁.le
    rwa [Real.sqrt_one] at h
  have he : Real.sqrt x = Real.exp (Real.log x/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx₀]
    congr 1
    ring
  have hp : (Real.log x)^2/8≤Real.sqrt x := by
    have hm := Real.pow_div_factorial_le_exp (Real.log x/2) (by positivity) 2
    rw [he]
    convert hm using 1
    norm_num [Nat.factorial]; ring
  have hη' : 32≤η*Real.log x := by
    have hh : 32/η≤Real.log x := (le_max_right _ _).trans hlog
    simpa [mul_comm] using (div_le_iff₀ hη).mp hh
  have hR : 4*Real.log x≤η*Real.sqrt x := calc
    _ ≤ η*((Real.log x)^2/8) := by
      nlinarith only [mul_le_mul_of_nonneg_right hη' hL.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hη.le
  calc
    _ ≤ (4*Real.sqrt x)*Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith) hL.le
    _ = Real.sqrt x*(4*Real.log x) := by ring
    _ ≤ Real.sqrt x*(η*Real.sqrt x) := mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg x)
    _ = _ := by rw [←mul_assoc,mul_comm (Real.sqrt x) η,mul_assoc,Real.mul_self_sqrt hx₀.le]

theorem primeIdealThetaPNT_of_psi {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hPNT : PrimeIdealPsiPNT) : PrimeIdealThetaPNT := by
  intro η hη
  obtain ⟨T,hT,hΨ⟩ := hPNT (η/2) (by positivity)
  obtain ⟨X,hX,hE⟩ := prime_power_error_eventual (η:=η/2) (by positivity)
  refine ⟨max T X,hT.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hxT := (le_max_left T X).trans hx
  have hxX := (le_max_right T X).trans hx
  obtain ⟨h₁,h₂⟩ := primeIdealPsi_theta_error htr hnm hr1 (hT.trans_le hxT).le
  have hψ := hΨ x hxT
  have htail := h₂.trans (hE x hxX)
  have hEq : primeIdealTheta x-x=(primeIdealPsi x-x)-(primeIdealPsi x-primeIdealTheta x) := by ring
  rw [hEq]
  have hh := norm_sub_le (primeIdealPsi x-x) (primeIdealPsi x-primeIdealTheta x)
  simp only [Real.norm_eq_abs,abs_of_nonneg h₁] at hh
  linarith only [hh,hψ,htail]


end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzPrimePsiBridge
open HinzGoldenEuler HinzGoldenSlope HinzPrincipalMangoldt HinzPrincipalIdealPNT Filter
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzSwitch
open scoped Classical NumberField BigOperators
noncomputable section
set_option maxHeartbeats 2200000 in
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 2200000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 2200000 in
private theorem transport_bot : toGoldenIdeals ⊥ = ⊥ := by
  change (⊥ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom = ⊥
  exact Ideal.map_bot
set_option maxHeartbeats 2200000 in
private theorem transport_prime (p : PS) : Prime (toGoldenIdeals p.asIdeal) := by
  have hn : toGoldenIdeals p.asIdeal ≠ ⊥ := by
    intro h
    exact p.ne_bot (toGoldenIdeals.injective (h.trans transport_bot.symm))
  apply (Ideal.prime_iff_isPrime hn).mpr
  change (p.asIdeal.map ringTransport.symm.toRingHom).IsPrime
  have he : p.asIdeal.map ringTransport.symm.toRingHom = p.asIdeal.comap ringTransport.toRingHom :=
    Ideal.map_comap_of_equiv ringTransport.symm
  rw [he]
  exact Ideal.comap_isPrime _ _

set_option maxHeartbeats 2200000 in
private theorem inverse_transport_prime {p : Id} (hp : Prime p) : Prime (toGoldenIdeals.symm p) := by
  have hn : toGoldenIdeals.symm p ≠ ⊥ := by
    intro h
    have h' := congrArg toGoldenIdeals h
    rw [Equiv.apply_symm_apply,transport_bot] at h'
    exact hp.ne_zero h'
  apply (Ideal.prime_iff_isPrime hn).mpr
  change (p.map ringTransport.toRingHom).IsPrime
  have he : p.map ringTransport.toRingHom = p.comap ringTransport.symm.toRingHom :=
    Ideal.map_comap_of_equiv ringTransport
  rw [he]
  let : p.IsPrime := Ideal.isPrime_of_prime hp
  exact Ideal.comap_isPrime _ _

set_option maxHeartbeats 2200000 in
noncomputable def goldenPrimePower (j : PP) : Id := (toGoldenIdeals j.1.asIdeal)^(j.2+1)

set_option maxHeartbeats 2200000 in
theorem goldenPrimePower_norm (j : PP) : idealNatNorm (goldenPrimePower j)=ppNorm j := by
  unfold idealNatNorm goldenPrimePower ppNorm
  rw [←Ideal.absNorm_eq_natCard,map_pow,transport_absNorm]

set_option maxHeartbeats 2200000 in
theorem goldenPrimePower_weight (j : PP) : lambdaI (goldenPrimePower j)=ppLog j := by
  rw [goldenPrimePower,lambdaI_power _ (transport_prime j.1),ppLog,N,normI,
    ←Ideal.absNorm_eq_natCard,transport_absNorm]

set_option maxHeartbeats 2200000 in
theorem goldenPrimePower_injective : Function.Injective goldenPrimePower := by
  intro j k h
  have h' := prime_power_unique (transport_prime j.1) (transport_prime k.1) h
  exact Sigma.ext (IsDedekindDomain.HeightOneSpectrum.ext (toGoldenIdeals.injective h'.1))
    (heq_of_eq h'.2)

set_option maxHeartbeats 2200000 in
noncomputable def normPrimePowerIdeals (n : ℕ) : Finset Id :=
  (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n ∧ ∃ p:Id, Prime p ∧ ∃ j:ℕ, q=p^(j+1))

set_option maxHeartbeats 2200000 in
noncomputable def primePowerFiberEquiv (n : ℕ) :
    {j : PP // ppNorm j=n} ≃ {q : Id // q∈normPrimePowerIdeals n} := by
  let f (j : {j : PP // ppNorm j=n}) : {q : Id // q∈normPrimePowerIdeals n} :=
    ⟨goldenPrimePower j.val,by
      have hp := transport_prime j.val.1
      have hn : idealNatNorm (goldenPrimePower j.val)=n := (goldenPrimePower_norm j.val).trans j.property
      refine Finset.mem_filter.mpr ⟨(mem_bounded (Nat.cast_nonneg n)).mpr
        ⟨pow_ne_zero _ hp.ne_zero,?_⟩,hn,_,hp,j.val.2,rfl⟩
      change (idealNatNorm (goldenPrimePower j.val):ℝ) ≤ n
      rw [hn]⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro j k h
    exact Subtype.ext (goldenPrimePower_injective (congrArg Subtype.val h))
  · intro q
    obtain ⟨_,hn,p,hp,j,hq⟩ := Finset.mem_filter.mp q.property
    let P : PS := IsDedekindDomain.HeightOneSpectrum.ofPrime (inverse_transport_prime hp)
    have hP : toGoldenIdeals P.asIdeal=p := toGoldenIdeals.apply_symm_apply p
    have he : goldenPrimePower ⟨P,j⟩ = q.val := by
      change (toGoldenIdeals P.asIdeal)^(j+1)=_
      rw [hP,←hq]
    have hN : ppNorm ⟨P,j⟩=n := (goldenPrimePower_norm _).symm.trans ((congrArg idealNatNorm he).trans hn)
    exact ⟨⟨⟨P,j⟩,hN⟩,Subtype.ext he⟩

set_option maxHeartbeats 2200000 in
theorem mangoldtCoeff_normFiber (n : ℕ) :
    mangoldtCoeff n = ∑ q∈bounded (n:ℝ) with idealNatNorm q=n, lambdaI q := by
  let I := (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n)
  let J := normPrimePowerIdeals n
  let e : {j : PP // ppNorm j=n} ≃ {q : Id // q∈J} := primePowerFiberEquiv n
  have hJ (j : {j : PP // ppNorm j=n}) : lambdaI (e j).val = ppLog j.val := goldenPrimePower_weight j.val
  have hF : (∑' j : {j : PP // ppNorm j=n}, ppLog j.val) = ∑ q∈J,lambdaI q := by
    calc
      _ = ∑' j : {j : PP // ppNorm j=n},lambdaI (e j).val := tsum_congr (fun j=>(hJ j).symm)
      _ = ∑' q : {q : Id // q∈J},lambdaI q.val := e.tsum_eq (fun q : {q : Id // q∈J} => lambdaI q.val)
      _ = _ := by rw [tsum_fintype]; exact Finset.sum_attach J lambdaI
  have hS : J⊆I := by
    intro q hq
    obtain ⟨hB,hN,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hB,hN⟩
  change (∑' j : {j : PP // ppNorm j=n}, ppLog j.val) = ∑ q∈I,lambdaI q
  rw [hF]
  refine Finset.sum_subset hS (fun q hq hnot => ?_)
  have hq' := Finset.mem_filter.mp hq
  have hN : ¬∃ p:Id, Prime p ∧ ∃ j:ℕ, q=p^(j+1) := fun h => hnot
    (Finset.mem_filter.mpr ⟨hq'.1,hq'.2,h⟩)
  rw [lambdaI,dite_eq_right hN]

 

set_option maxHeartbeats 2200000 in
theorem mangoldtCoeff_prefix_eq_primeIdealPsi {x : ℝ} (hx : 0≤x) :
    (∑ n∈Finset.Icc 0 ⌊x⌋₊,mangoldtCoeff n) = primeIdealPsi x := by
  let I := bounded x
  let T := Finset.Icc 0 ⌊x⌋₊
  have hmap (q : Id) (hq : q∈I) : idealNatNorm q∈T := by
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _,(Nat.le_floor_iff hx).mpr ?_⟩
    exact (mem_bounded hx).mp hq |>.2
  have hf (n : ℕ) (hn : n∈T) :
      (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n) = I.filter (fun q=>idealNatNorm q=n) := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter,mem_bounded (Nat.cast_nonneg n),mem_bounded hx]
    constructor
    · rintro ⟨⟨h₀,hN⟩,he⟩
      exact ⟨⟨h₀,hN.trans ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2)⟩,he⟩
    · rintro ⟨⟨h₀,hN⟩,he⟩
      refine ⟨⟨h₀,?_⟩,he⟩
      change (idealNatNorm q:ℝ)≤n
      rw [he]
  change (∑ n∈T,mangoldtCoeff n) = ∑ q∈I,lambdaI q
  calc
    _ = ∑ n∈T,∑ q∈I with idealNatNorm q=n,lambdaI q := by
      refine Finset.sum_congr rfl (fun n hn=>?_); rw [mangoldtCoeff_normFiber,hf n hn]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap _


 

set_option maxHeartbeats 2200000 in
theorem golden_primeIdealPsiPNT {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    PrimeIdealPsiPNT := by
  have hlim : Tendsto (fun x : ℝ => primeIdealPsi x/x) atTop (nhds 1) := by
    apply (principal_ideal_psi_PNT ht hn hr).congr'
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with x hx
    rw [mangoldtCoeff_prefix_eq_primeIdealPsi hx]
  intro ε hε
  obtain ⟨T,h⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.mp hlim) ε hε)
  refine ⟨max 2 T,(by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _),?_⟩
  intro x hx
  have hx₀ : 0<x := (by norm_num : (0:ℝ)<2).trans_le ((le_max_left _ _).trans hx)
  have hd : primeIdealPsi x/x-1 = (primeIdealPsi x-x)/x := by field_simp
  have hh := h x ((le_max_right _ _).trans hx)
  rw [Real.dist_eq,hd,abs_div,abs_of_pos hx₀] at hh
  exact ((div_lt_iff₀ hx₀).mp hh).le

set_option maxHeartbeats 2200000 in
theorem golden_primeIdealThetaPNT {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    PrimeIdealThetaPNT := primeIdealThetaPNT_of_psi ht hn hr (golden_primeIdealPsiPNT ht hn hr)

set_option maxHeartbeats 2200000 in
theorem golden_prime_ideal_harmonic_Ico_uniform {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∀ η>0, ∃ X : ℝ, Real.exp 10≤X ∧
      ∀ x≥X, ∀ a b : ℝ, 1/10≤a → a≤b → b≤1/2 →
        |primeIdealHarmonicIco (x^a) (x^b)-Real.log (b/a)|≤η :=
  prime_ideal_harmonic_Ico_uniform_of_PNT (golden_primeIdealThetaPNT ht hn hr)


end
end GoldbachDot.HinzPrimePsiBridge

end

section
namespace GoldbachDot.HinzIdealMertens
open HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open GoldenTypeI GoldenDirectSieve HinzSwitch
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem logNorm_double_sum {y : ℝ} (hy : 0≤y) :
    (∑ I∈bounded y,Real.log (normI I)) =
      ∑ d∈bounded y,lambdaI d*((bounded (y/normI d)).card:ℝ) := by
  let B := bounded y
  let S := B.sigma divs
  let T := B.sigma (fun d=>bounded (y/normI d))
  let f (r : (_:Id)×Id) : (_:Id)×Id := ⟨r.2,quotI r.1 r.2⟩
  let c (r : (_:Id)×Id) : ℝ := lambdaI r.1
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
      have hIN : normI I≤y := by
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
  calc
    _ = ∑ I∈B,∑ d∈divs I,lambdaI d := by
      refine Finset.sum_congr rfl (fun I hI => ?_)
      exact (lambdaI_divisor_sum I ((mem_bounded hy).mp hI).1 (divs I)
        (fun p => mem_divs ((mem_bounded hy).mp hI).1)).symm
    _ = ∑ r∈S,c (f r) := by exact (Finset.sum_sigma B divs (fun r : (_:Id)×Id => lambdaI r.2)).symm
    _ = ∑ r∈T,c r := by rw [←hf,Finset.sum_image hinj]
    _ = _ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun d _=>?_ )
      simp [c,mul_comm]


open MeasureTheory
open HinzMitsuiNormGrouping HinzMitsuiUnweightedSector HinzPrincipalMangoldt
open HinzPrimeNormArithmetic HinzPrimePsiBridge
open scoped Interval

noncomputable def realPrefix (a : ℕ→ℝ) (x : ℝ) := ∑ n∈Finset.Icc 0 ⌊x⌋₊,a n

theorem abel_from_one {a : ℕ→ℝ} (ha0 : a 0=0) {x : ℝ} (hx : 1≤x) {f : ℝ→ℝ}
    (hd : ∀ t∈Set.Icc 1 x,DifferentiableAt ℝ f t)
    (hi : IntegrableOn (deriv f) (Set.Icc 1 x)) :
    (∑ n∈Finset.Icc 1 ⌊x⌋₊,f n*a n) =
      f x*realPrefix a x-∫ t in (1:ℝ)..x,deriv f t*realPrefix a t := by
  have hab := sum_mul_eq_sub_sub_integral_mul (f:=f) a zero_le_one hx hd hi
  rw [←intervalIntegral.integral_of_le hx] at hab
  change (∑ n∈Finset.Ioc ⌊(1:ℝ)⌋₊ ⌊x⌋₊,f n*a n) =
    f x*realPrefix a x-f 1*realPrefix a 1-(∫ t in (1:ℝ)..x, deriv f t*realPrefix a t) at hab
  rw [Nat.floor_one] at hab
  have hPrefix1 : realPrefix a 1=a 1 := by
    dsimp [realPrefix]
    rw [Nat.floor_one,show Finset.Icc 0 1 = {0,1} by decide,Finset.sum_insert (by simp),ha0,
      Finset.sum_singleton,zero_add]
  have hSet : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Ioc 1 ⌊x⌋₊) := by
    have hn : (1:ℕ)≤⌊x⌋₊ := Nat.le_floor hx
    ext n
    simp only [Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [hSet,Finset.sum_insert (by simp)]
  change f 1*a 1 + (∑ n∈Finset.Ioc 1 ⌊x⌋₊,f n*a n) = _
  rw [hab,hPrefix1]
  ring

theorem countCoeff_zero : idealCountCoeff 0=0 := by
  have h : normFiber 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (mem_normFiber.mp hq).1 (Ideal.absNorm_eq_zero_iff.mp (mem_normFiber.mp hq).2)
  simp [idealCountCoeff,h]

theorem countCoeff_prefix {x : ℝ} (hx : 0≤x) :
    realPrefix idealCountCoeff x = ((bounded x).card:ℝ) := by
  have hcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [realPrefix,hcc,Finset.sum_insert (by simp),countCoeff_zero,zero_add]
  have hh := group_by_norm hx (fun _ => (1:ℂ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  unfold idealCountCoeff
  exact_mod_cast hh

theorem logNorm_prefix {x : ℝ} (hx : 1≤x) :
    (∑ I∈bounded x,Real.log (normI I)) =
      Real.log x * ((bounded x).card:ℝ) - ∫ t in (1:ℝ)..x, ((bounded t).card:ℝ)/t := by
  have hh := group_by_norm (zero_le_one.trans hx) (fun I => ((Real.log (normI I):ℝ):ℂ))
  simp only [←Complex.ofReal_sum] at hh
  have hR := Complex.ofReal_injective hh
  have hsum : (∑ n∈Finset.Icc 1 ⌊x⌋₊,Real.log n * idealCountCoeff n) =
      ∑ I∈bounded x, Real.log (normI I) := by
    rw [←hR]
    refine Finset.sum_congr rfl (fun n hn=>?_ )
    calc
      _ = ∑ _q∈normFiber n,Real.log n := by simp [idealCountCoeff,mul_comm]
      _ = _ := Finset.sum_congr rfl (fun q hq=>by
        rw [normI_eq_absNorm,(mem_normFiber.mp hq).2])
  have hc : ContinuousOn (deriv Real.log) (Set.Icc (1:ℝ) x) := by
    intro t ht
    rw [show deriv Real.log = fun v => v⁻¹ from funext Real.deriv_log]
    exact (continuousAt_id.inv₀ (zero_lt_one.trans_le ht.1).ne').continuousWithinAt
  rw [←hsum,abel_from_one countCoeff_zero hx (fun t ht => Real.differentiableAt_log
    (zero_lt_one.trans_le ht.1).ne') hc.integrableOn_Icc,countCoeff_prefix (zero_le_one.trans hx)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  change deriv Real.log t * realPrefix idealCountCoeff t = ((bounded t).card:ℝ)/t
  rw [countCoeff_prefix (zero_le_one.trans ht.1),Real.deriv_log]
  ring

theorem count_error {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hx : 1≤x) :
    |((bounded x).card:ℝ)-idealDensity r s*x| ≤ 17*Real.sqrt x := by
  have h := sector_prefix_count ht hn hr hx zero_le_one le_rfl
  rw [sector_one ht hn hr (zero_le_one.trans hx),mul_one] at h
  exact h

theorem logNorm_main_error {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hx : 1≤x) :
    |(∑ I∈bounded x,Real.log (normI I))-idealDensity r s*x*Real.log x|
      ≤ (|idealDensity r s|+51)*x := by
  let κ := idealDensity r s
  let F (t : ℝ) := ((bounded t).card:ℝ)/t
  have hx₀ := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  have hlogS : Real.log x ≤ 2*Real.sqrt x := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx₀)
    rw [Real.log_sqrt hx₀.le] at h
    linarith
  have herr : |Real.log x * (((bounded x).card:ℝ)-κ*x)|≤34*x := by
    rw [abs_mul,abs_of_nonneg hlog]
    calc
      _ ≤ Real.log x*(17*Real.sqrt x) := mul_le_mul_of_nonneg_left (count_error ht hn hr hx) hlog
      _ ≤ (2*Real.sqrt x)*(17*Real.sqrt x) := mul_le_mul_of_nonneg_right hlogS (by positivity)
      _ = _ := by nlinarith [Real.sq_sqrt hx₀.le]
  have hF (t : ℝ) (ht' : t∈Set.Icc 1 x) : ‖F t‖≤|κ|+17 := by
    have htp := zero_lt_one.trans_le ht'.1
    have hN : ((bounded t).card:ℝ)≤(|κ|+17)*t := calc
      _ ≤ κ*t+17*Real.sqrt t := by linarith [(abs_le.mp (count_error ht hn hr ht'.1)).2]
      _ ≤ |κ| * t+17*t := add_le_add
        (mul_le_mul_of_nonneg_right (le_abs_self κ) htp.le)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr ht'.1)) (by norm_num))
      _ = _ := by ring
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) htp.le)]
    exact (div_le_iff₀ htp).mpr hN
  have hInt : |∫ t in (1:ℝ)..x,F t|≤(|κ|+17)*x := by
    rw [←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=|κ|+17) ?_).trans ?_
    · intro t ht
      rw [Set.uIoc_of_le hx] at ht
      exact hF t ⟨ht.1.le,ht.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
  rw [logNorm_prefix hx]
  have he : Real.log x * ((bounded x).card:ℝ) - (∫ t in (1:ℝ)..x,F t) - κ*x*Real.log x =
      Real.log x*(((bounded x).card:ℝ)-κ*x) - ∫ t in (1:ℝ)..x,F t := by ring
  change |Real.log x * ((bounded x).card:ℝ) - (∫ t in (1:ℝ)..x,F t) - κ*x*Real.log x|≤_
  rw [he]
  exact (abs_sub _ _).trans (by linarith only [herr,hInt])

theorem mangoldtCoeff_zero : mangoldtCoeff 0=0 := by
  letI : IsEmpty {j : PP // ppNorm j=0} := ⟨fun j=>ppNorm_ne_zero j.1 j.2⟩
  simp [mangoldtCoeff]

theorem mangoldt_prefix_bound {x : ℝ} (hx : 1≤x) :
    realPrefix mangoldtCoeff x ≤ (2*(Real.log 4+4))*x := by
  have hs := Finset.sum_le_sum (s:=Finset.Icc 0 ⌊x⌋₊)
    (fun n _=>mangoldtCoeff_le_two_vonMangoldt n)
  rw [←Finset.mul_sum] at hs
  have he : (∑ n∈Finset.Icc 0 ⌊x⌋₊,ArithmeticFunction.vonMangoldt n)=Chebyshev.psi x := by
    rw [←Finset.insert_left_Ioc (Nat.zero_le ⌊x⌋₊), Finset.sum_insert (by simp),
      ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [he] at hs
  unfold realPrefix
  exact hs.trans (by linarith [Chebyshev.psi_le_const_mul_self (zero_le_one.trans hx)])

theorem abel_sqrt_weight {a : ℕ→ℝ} (ha0 : a 0=0) (ha : ∀ n, 0≤a n) {C x : ℝ} (hC : 0≤C)
    (hx : 1≤x) (hp : ∀ t≥1,realPrefix a t≤C*t) :
    (∑ n∈Finset.Icc 1 ⌊x⌋₊,(n:ℝ)^(-1/2:ℝ)*a n) ≤ 2*C*Real.sqrt x := by
  let f (t : ℝ) := t^(-1/2:ℝ)
  let g (t : ℝ) := (1/2:ℝ)*t^(-3/2:ℝ)*realPrefix a t
  let G (t : ℝ) := (C/2)*t^(-1/2:ℝ)
  have d0 (t : ℝ) (ht : t∈Set.Icc 1 x) : 0<t := zero_lt_one.trans_le ht.1
  have hf (t : ℝ) (ht : t∈Set.Icc 1 x) :
      HasDerivAt f ((-1/2:ℝ)*t^(-3/2:ℝ)) t := by
    convert Real.hasDerivAt_rpow_const (p:=(-1/2:ℝ)) (Or.inl (d0 t ht).ne') using 2 <;> norm_num
  have hd : ContinuousOn (deriv f) (Set.Icc 1 x) := by
    have hc : ContinuousOn (fun t : ℝ => (-1/2:ℝ)*t^(-3/2:ℝ)) (Set.Icc 1 x) := by
      intro t ht
      exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl (d0 t ht).ne'))).continuousWithinAt
    exact hc.congr (fun t ht=>(hf t ht).deriv)
  have hn0 : (0:ℝ)∉Set.uIcc 1 x := by rw [Set.uIcc_of_le hx]; simp
  have hG : IntervalIntegrable G volume 1 x :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hn0)).const_mul _
  have hg : IntervalIntegrable g volume 1 x := by
    have hi := integrableOn_mul_sum_Icc (m:=0) (g:=deriv f) a zero_le_one hd.integrableOn_Icc
    have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hi
    apply hj.neg.congr
    intro t ht
    rw [Set.uIoc_of_le hx] at ht
    have ht' : t∈Set.Icc 1 x := ⟨ht.1.le,ht.2⟩
    change -(deriv f t * realPrefix a t) = g t
    rw [(hf t ht').deriv]
    unfold g
    ring
  have hmono (t : ℝ) (ht : t∈Set.Icc 1 x) : g t≤G t := by
    dsimp [g,G]
    calc
      _ ≤ (1/2:ℝ)*t^(-3/2:ℝ)*(C*t) :=
        mul_le_mul_of_nonneg_left (hp t ht.1) (mul_nonneg (by norm_num) (Real.rpow_nonneg (d0 t ht).le _))
      _ = _ := by
        rw [show (1/2:ℝ)*t^(-3/2:ℝ)*(C*t) = C/2*(t^(-3/2:ℝ)*t) by ring,
          ←Real.rpow_add_one (d0 t ht).ne']
        norm_num
  have hgI : (∫ t in (1:ℝ)..x,g t) ≤ C*Real.sqrt x := by
    refine (intervalIntegral.integral_mono_on hx hg hG hmono).trans ?_
    unfold G
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (b:=x) (a:=1) (r:=(-1/2:ℝ)) (Or.inr ⟨by norm_num,hn0⟩)]
    norm_num
    rw [←Real.sqrt_eq_rpow]
    nlinarith only [hC]
  have hI : (∫ t in (1:ℝ)..x,deriv f t*realPrefix a t) = -(∫ t in (1:ℝ)..x,g t) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    change deriv f t * realPrefix a t = -g t
    rw [(hf t ht).deriv]
    unfold g
    ring
  have hE : f x * realPrefix a x ≤ C*Real.sqrt x := calc
    _ ≤ f x*(C*x) := mul_le_mul_of_nonneg_left (hp x hx) (by dsimp [f]; positivity)
    _ = _ := by
      rw [show f x*(C*x)=C*(f x*x) by ring,show f x*x=Real.sqrt x by
        unfold f; rw [←Real.rpow_add_one (zero_lt_one.trans_le hx).ne', Real.sqrt_eq_rpow]; norm_num]
  change (∑ n∈Finset.Icc 1 ⌊x⌋₊,f n*a n) ≤ _
  rw [abel_from_one ha0 hx (fun t ht=>(hf t ht).differentiableAt) hd.integrableOn_Icc,hI]
  linarith only [hE,hgI]

theorem mangoldtCoeff_weighted_group {x : ℝ} (hx : 0≤x) (f : ℝ→ℝ) :
    (∑ n∈Finset.Icc 0 ⌊x⌋₊,mangoldtCoeff n*f n) = ∑ q∈bounded x,lambdaI q*f (normI q) := by
  let I := bounded x
  let T := Finset.Icc 0 ⌊x⌋₊
  have hmap (q : Id) (hq : q∈I) : idealNatNorm q∈T := by
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _,(Nat.le_floor_iff hx).mpr ?_⟩
    exact (mem_bounded hx).mp hq |>.2
  have hf (n : ℕ) (hn : n∈T) :
      (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n) = I.filter (fun q=>idealNatNorm q=n) := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter,mem_bounded (Nat.cast_nonneg n),mem_bounded hx]
    constructor
    · rintro ⟨⟨h₀,hN⟩,he⟩
      exact ⟨⟨h₀,hN.trans ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2)⟩,he⟩
    · rintro ⟨⟨h₀,hN⟩,he⟩
      refine ⟨⟨h₀,?_⟩,he⟩
      change (idealNatNorm q:ℝ)≤n
      rw [he]
  change (∑ n∈T,mangoldtCoeff n*f n) = ∑ q∈I,lambdaI q*f (normI q)
  calc
    _ = ∑ n∈T,∑ q∈I with idealNatNorm q=n,lambdaI q*f (normI q) := by
      refine Finset.sum_congr rfl (fun n hn=>?_ )
      rw [mangoldtCoeff_normFiber,hf n hn,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      have he := (Finset.mem_filter.mp hq).2
      rw [normI_eq_absNorm]
      rw [Ideal.absNorm_eq_natCard,show Nat.card (GI ⧸ q)=n from he]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap _
 
theorem idealLambda_sqrt_sum {x : ℝ} (hx : 1≤x) :
    (∑ d∈bounded x,lambdaI d*(normI d)^(-1/2:ℝ)) ≤ 4*(Real.log 4+4)*Real.sqrt x := by
  have h := abel_sqrt_weight mangoldtCoeff_zero mangoldtCoeff_nonneg
    (by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ)≤4)] : 0≤2*(Real.log 4+4)) hx
    (fun t ht=>mangoldt_prefix_bound ht)
  rw [←mangoldtCoeff_weighted_group (zero_le_one.trans hx) (fun t=>t^(-1/2:ℝ)),
    ←Finset.insert_left_Ioc (Nat.zero_le ⌊x⌋₊),
    Finset.sum_insert (by simp),mangoldtCoeff_zero,zero_mul,zero_add]
  have he : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_Icc]
    omega
  rw [he]
  convert h using 1
  · apply Finset.sum_congr rfl; intro n _; ring
  · ring

noncomputable def lambdaHarmonic (x : ℝ) : ℝ :=
  ∑ d∈bounded x,lambdaI d / normI d

private theorem lambdaI_ge_zero (d : Id) : 0≤lambdaI d := by
  unfold lambdaI
  split_ifs with h
  · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
  · exact le_rfl

 

theorem lambdaHarmonic_mertens {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hx : 1≤x) :
    |lambdaHarmonic x-Real.log x| ≤
      (|idealDensity r s|+51+68*(Real.log 4+4))/idealDensity r s := by
  let κ := idealDensity r s
  let L := ∑ I∈bounded x,Real.log (normI I)
  have hκ : 0<κ := by
    unfold κ idealDensity
    apply div_pos (Real.log_pos (by nlinarith)) (by linarith)
  have hx₀ := zero_lt_one.trans_le hx
  have hE : |L-κ*x*lambdaHarmonic x|≤68*(Real.log 4+4)*x := by
    have hdiff : L-κ*x*lambdaHarmonic x =
        ∑ d∈bounded x,lambdaI d*(((bounded (x/normI d)).card:ℝ)-κ*(x/normI d)) := by
      dsimp only [L]
      rw [logNorm_double_sum hx₀.le]
      unfold lambdaHarmonic
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _=>by ring)
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow (d : Id) (hd : d∈bounded x) :
        |lambdaI d*(((bounded (x/normI d)).card:ℝ)-κ*(x/normI d))|≤
          (17*Real.sqrt x)*(lambdaI d*(normI d)^(-1/2:ℝ)) := by
      obtain ⟨hd₀,hdN⟩ := (mem_bounded hx₀.le).mp hd
      have hp := zero_lt_one.trans_le (normI_ge_one hd₀)
      have hX : 1≤x/normI d := (one_le_div hp).mpr hdN
      rw [abs_mul,abs_of_nonneg (lambdaI_ge_zero d)]
      calc
        _ ≤ lambdaI d*(17*Real.sqrt (x/normI d)) :=
          mul_le_mul_of_nonneg_left (count_error ht hn hr hX) (lambdaI_ge_zero d)
        _ = _ := by
          rw [Real.sqrt_div hx₀.le,Real.sqrt_eq_rpow (x:=normI d),
            show (-1/2:ℝ)= -(1/2:ℝ) by ring, Real.rpow_neg hp.le,div_eq_mul_inv]
          ring
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [←Finset.mul_sum]
    calc
      _ ≤ (17*Real.sqrt x)*(4*(Real.log 4+4)*Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (idealLambda_sqrt_sum hx) (by positivity)
      _ = _ := by
        rw [show (17*Real.sqrt x)*(4*(Real.log 4+4)*Real.sqrt x)=
          68*(Real.log 4+4)*(Real.sqrt x)^2 by ring,Real.sq_sqrt hx₀.le]
  have hB : |L-κ*x*Real.log x|≤(|κ|+51)*x := logNorm_main_error ht hn hr hx
  have hF := abs_sub_le (κ*x*lambdaHarmonic x) L (κ*x*Real.log x)
  rw [abs_sub_comm (κ*x*lambdaHarmonic x) L,←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hκ.le hx₀.le)] at hF
  apply (le_div_iff₀ hκ).mpr
  refine (le_of_mul_le_mul_right ?_ hx₀)
  calc
    |lambdaHarmonic x-Real.log x| * κ*x = κ*x*|lambdaHarmonic x-Real.log x| := by ring
    _ ≤ _ := by linarith only [hF,hB,hE]

noncomputable def nonprimeCoeff (n : ℕ) : ℝ :=
  ∑ d∈normFiber n,if Prime d then 0 else lambdaI d

theorem nonprimeCoeff_zero : nonprimeCoeff 0=0 := by
  have h : normFiber 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (mem_normFiber.mp hq).1 (Ideal.absNorm_eq_zero_iff.mp (mem_normFiber.mp hq).2)
  simp [nonprimeCoeff,h]

theorem nonprimeCoeff_group {x : ℝ} (hx : 0≤x) (f : ℝ→ℝ) :
    (∑ n∈Finset.Icc 1 ⌊x⌋₊, f n*nonprimeCoeff n) =
      ∑ q∈bounded x with ¬Prime q,f (normI q)*lambdaI q := by
  have hh := group_by_norm hx (fun q => (((if Prime q then 0 else f (normI q)*lambdaI q):ℝ):ℂ))
  simp only [←Complex.ofReal_sum] at hh
  rw [Finset.sum_filter]
  simp only [ite_not]
  refine Eq.trans ?_ (Complex.ofReal_injective hh)
  refine Finset.sum_congr rfl (fun n hn=>?_ )
  rw [nonprimeCoeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [normI_eq_absNorm,(mem_normFiber.mp hq).2]
  by_cases h : Prime q <;> simp [h]

theorem nonprimeCoeff_prefix {x : ℝ} (hx : 0≤x) :
    realPrefix nonprimeCoeff x=primeIdealPsi x-primeIdealTheta x := by
  have hcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [realPrefix,hcc,Finset.sum_insert (by simp),nonprimeCoeff_zero,zero_add,primeIdealPsi_sub_theta]
  simpa using nonprimeCoeff_group hx (fun _ => 1)

theorem nonprime_harmonic_abel {x : ℝ} (hx : 1≤x) :
    (∑ d∈bounded x with ¬Prime d,lambdaI d / normI d) =
      realPrefix nonprimeCoeff x/x +
        ∫ t in (1:ℝ)..x, realPrefix nonprimeCoeff t/t^2 := by
  let f (t : ℝ) := t⁻¹
  have hd (t : ℝ) (ht : t∈Set.Icc (1:ℝ) x) : HasDerivAt f (-1/t^2) t :=
    by simpa only [neg_div,one_div] using hasDerivAt_inv (zero_lt_one.trans_le ht.1).ne'
  have hc : ContinuousOn (deriv f) (Set.Icc (1:ℝ) x) := by
    have hg : ContinuousOn (fun t : ℝ=>-1/t^2) (Set.Icc 1 x) := by
      intro t ht
      have hh : Continuous (fun t : ℝ=>t^2) := continuous_id.pow 2
      exact (continuousAt_const.div hh.continuousAt
        (pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    exact hg.congr (fun t ht => (hd t ht).deriv)
  have h := abel_from_one nonprimeCoeff_zero hx (fun t ht => (hd t ht).differentiableAt) hc.integrableOn_Icc
  have hE := nonprimeCoeff_group (zero_le_one.trans hx) f
  rw [hE] at h
  simp only [f,←div_eq_inv_mul] at h
  have he : (∫ t in (1:ℝ)..x,deriv f t*realPrefix nonprimeCoeff t) =
      -(∫ t in (1:ℝ)..x,realPrefix nonprimeCoeff t/t^2) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    change deriv f t*realPrefix nonprimeCoeff t = -(realPrefix nonprimeCoeff t/t^2)
    rw [(hd t ht).deriv]
    ring
  rw [he] at h
  linarith only [h]

private theorem nonprime_prefix_pow_bound {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hx : 1≤x) : realPrefix nonprimeCoeff x ≤ 16*x^(3/4:ℝ) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hR : 1≤Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hlog : Real.log x≤4*x^(1/4:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ (1/4:ℝ))
    rw [Real.log_rpow hx₀] at h
    linarith
  rw [nonprimeCoeff_prefix hx₀.le]
  calc
    _ ≤ (3*Real.sqrt x+1)*Real.log x := (primeIdealPsi_theta_error ht hn hr hx).2
    _ ≤ (4*Real.sqrt x)*(4*x^(1/4:ℝ)) :=
      mul_le_mul (by linarith) hlog (Real.log_nonneg hx) (by positivity)
    _ = _ := by
      rw [show (4*Real.sqrt x)*(4*x^(1/4:ℝ)) = 16*(Real.sqrt x*x^(1/4:ℝ)) by ring,
        Real.sqrt_eq_rpow,←Real.rpow_add hx₀]
      norm_num

theorem nonprime_harmonic_bounded {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hx : 1≤x) : (∑ d∈bounded x with ¬Prime d,lambdaI d/normI d)≤80 := by
  let F (t : ℝ) := realPrefix nonprimeCoeff t/t^2
  let G (t : ℝ) := 16*t^(-5/4:ℝ)
  have hx₀ := zero_lt_one.trans_le hx
  have hE : realPrefix nonprimeCoeff x/x≤16 := by
    apply (div_le_iff₀ hx₀).mpr
    refine (nonprime_prefix_pow_bound ht hn hr hx).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (3/4:ℝ)≤1 by norm_num)
  have hmono (t : ℝ) (h : t∈Set.Icc 1 x) : F t≤G t := by
    have hp := zero_lt_one.trans_le h.1
    unfold F G
    calc
      _ ≤ (16*t^(3/4:ℝ))/t^2 := div_le_div_of_nonneg_right
        (nonprime_prefix_pow_bound ht hn hr h.1) (sq_nonneg _)
      _ = _ := by
        rw [mul_div_assoc,←Real.rpow_natCast,←Real.rpow_sub hp]
        norm_num
  have hF : IntervalIntegrable F volume 1 x := by
    have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc 1 x) := by
      intro t h
      exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ (zero_lt_one.trans_le h.1).ne'))).continuousWithinAt
    have hi := integrableOn_mul_sum_Icc (m:=0) nonprimeCoeff zero_le_one hc.integrableOn_Icc
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    apply hi.congr_fun _ measurableSet_Icc
    intro t h
    change (t^2)⁻¹*realPrefix nonprimeCoeff t=F t
    unfold F
    ring
  have hno : (0:ℝ)∉Set.uIcc 1 x := by rw [Set.uIcc_of_le hx]; simp
  have hG : IntervalIntegrable G volume 1 x :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hno)).const_mul _
  have hi : (∫ t in (1:ℝ)..x,F t)≤64 := by
    refine (intervalIntegral.integral_mono_on hx hF hG hmono).trans ?_
    unfold G
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (b:=x) (a:=1) (r:=(-5/4:ℝ)) (Or.inr ⟨by norm_num,hno⟩)]
    norm_num
    linarith [Real.rpow_nonneg hx₀.le (-1/4:ℝ)]
  rw [nonprime_harmonic_abel hx]
  change realPrefix nonprimeCoeff x/x+(∫ t in (1:ℝ)..x,F t) ≤ _
  linarith only [hi,hE]

noncomputable def primeLambdaHarmonic (x : ℝ) : ℝ :=
  ∑ p∈bounded x with Prime p,Real.log (normI p)/normI p

theorem primeLambdaHarmonic_mertens {r s x : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hx : 1≤x) :
    |primeLambdaHarmonic x-Real.log x| ≤
      (|idealDensity r s|+51+68*(Real.log 4+4))/idealDensity r s+80 := by
  have he : lambdaHarmonic x = primeLambdaHarmonic x +
      ∑ d∈bounded x with ¬Prime d,lambdaI d/normI d := by
    unfold lambdaHarmonic
    rw [←Finset.sum_filter_add_sum_filter_not (bounded x) (fun d => Prime d)]
    congr 1
    unfold primeLambdaHarmonic
    refine Finset.sum_congr rfl (fun d hd=>?_ )
    have h := lambdaI_power d (Finset.mem_filter.mp hd).2 0
    simpa only [Nat.zero_add,pow_one] using congrArg (fun a : ℝ=>a/normI d) h
  have hn' : 0≤∑ d∈bounded x with ¬Prime d,lambdaI d/normI d := by
    apply Finset.sum_nonneg
    intro d _
    exact div_nonneg (lambdaI_ge_zero d) (Nat.cast_nonneg _)
  rw [show primeLambdaHarmonic x-Real.log x =
    (lambdaHarmonic x-Real.log x)-(∑ d∈bounded x with ¬Prime d,lambdaI d/normI d) by rw [he]; ring]
  refine (abs_sub _ _).trans (add_le_add (lambdaHarmonic_mertens ht hn hr hx) ?_)
  rw [abs_of_nonneg hn']
  exact nonprime_harmonic_bounded ht hn hr hx

end GoldbachDot.HinzIdealMertens

end

section
namespace GoldbachDot.HinzRosserPruning
variable {M : Type*} [Monoid M]

def exactIndicator (hits : M→Bool) : List M→ℤ
  | [] => 1
  | p::rest => if hits p then 0 else exactIndicator hits rest

def prunedLower (hits : M→Bool) (stop : M→M→Bool) (even : Bool) (d : M) : List M→ℤ
  | [] => 1
  | p::rest =>
    prunedLower hits stop even d rest -
      (if hits p && (even || !(stop (d*p) p)) then
        prunedLower hits stop (!even) (d*p) rest else 0)

theorem indicator_nonneg (hits : M→Bool) (L : List M) :
    0≤exactIndicator hits L := by
  induction L with
  | nil => simp [exactIndicator]
  | cons p L ih => cases h : hits p <;> simp [exactIndicator,h,ih]

theorem pruning_comparison (hits : M→Bool) (stop : M→M→Bool) (L : List M) :
    (∀ d, prunedLower hits stop true d L≤exactIndicator hits L) ∧
    (∀ d, exactIndicator hits L≤prunedLower hits stop false d L) := by
  induction L with
  | nil => simp [prunedLower,exactIndicator]
  | cons p L ih =>
    constructor
    · intro d
      cases h : hits p
      · simpa [prunedLower,exactIndicator,h] using ih.1 d
      · simp [prunedLower,exactIndicator,h]
        exact (ih.1 d).trans (ih.2 (d*p))
    · intro d
      cases h : hits p
      · simpa [prunedLower,exactIndicator,h] using ih.2 d
      · cases hp : stop (d*p) p
        · simp [prunedLower,exactIndicator,h,hp]
          exact (ih.1 (d*p)).trans (ih.2 d)
        · simp [prunedLower,exactIndicator,h,hp]
          exact (indicator_nonneg hits L).trans (ih.2 d)

theorem lower_at_root (hits : M→Bool) (stop : M→M→Bool) (L : List M) :
    prunedLower hits stop true 1 L≤exactIndicator hits L :=
  (pruning_comparison hits stop L).1 1

 

def retainedPaths (stop : M→M→Bool) (even : Bool) (d : M) : List M→List (List M)
  | [] => [[]]
  | p::rest => retainedPaths stop even d rest ++
    (if even || !(stop (d*p) p) then
      (retainedPaths stop (!even) (d*p) rest).map (p::·) else [])

def signedHit (hits : M→Bool) (P : List M) : ℤ :=
  if P.all hits then (-1)^P.length else 0

private theorem signedHit_cons (hits : M→Bool) (p : M) (P : List M) :
    signedHit hits (p::P) = if hits p then -signedHit hits P else 0 := by
  cases h : hits p <;> cases hP : P.all hits <;>
    simp [signedHit,h,hP,pow_succ]

private theorem sum_map_int_neg {α : Type*} (f : α→ℤ) (L : List α) :
    (L.map (fun t => -f t)).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih,add_comm]

theorem pruned_eq_path_sum (hits : M→Bool) (stop : M→M→Bool)
    (even : Bool) (d : M) (L : List M) :
    prunedLower hits stop even d L =
      ((retainedPaths stop even d L).map (signedHit hits)).sum := by
  induction L generalizing even d with
  | nil => simp [prunedLower,retainedPaths,signedHit]
  | cons p L ih =>
    simp only [prunedLower,retainedPaths,List.map_append,List.sum_append]
    cases h : even || !(stop (d*p) p) <;> cases hh : hits p
    · simp [h,hh,ih]
    · simp [h,hh,ih]
    · simp [h,hh,ih,List.map_map,Function.comp_def,signedHit_cons]
    · simp [h,hh,ih,List.map_map,Function.comp_def,signedHit_cons,sum_map_int_neg,sub_eq_add_neg]

theorem retained_sublist (stop : M→M→Bool) (even : Bool) (d : M)
    {L P : List M} (h : P∈retainedPaths stop even d L) : P.Sublist L := by
  induction L generalizing P even d with
  | nil =>
    have h' : P=[] := by simpa [retainedPaths] using h
    simp [h']
  | cons p L ih =>
    simp only [retainedPaths,List.mem_append] at h
    rcases h with hs | hb
    · exact (ih even d hs).cons _
    split at hb
    · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hb
      exact (ih (!even) (d*p) hQ).cons_cons _
    · simp at hb

theorem nodup_retained (stop : M→M→Bool) (even : Bool) (d : M)
    {L : List M} (h : L.Nodup) : (retainedPaths stop even d L).Nodup := by
  induction L generalizing even d with
  | nil => simp [retainedPaths]
  | cons p L ih =>
    obtain ⟨hp,hL⟩ := List.nodup_cons.mp h
    rw [retainedPaths]
    split
    · apply List.Nodup.append (ih even d hL)
      · exact (ih (!even) (d*p) hL).map (fun _ _ e => (List.cons.inj e).2)
      · intro Q hQ hm
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hm
        exact hp ((retained_sublist stop even d hQ).subset List.mem_cons_self)
    · simpa using ih even d hL

theorem sublist_eq_of_mem_iff {α : Type*} {L P Q : List α} (hn : L.Nodup)
    (hp : P.Sublist L) (hq : Q.Sublist L) (h : ∀ a, a∈P ↔ a∈Q) : P=Q := by
  induction L generalizing P Q with
  | nil => simp_all
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp hn
    rcases List.sublist_cons_iff.mp hp with hp' | ⟨P',rfl,hp'⟩ <;>
      rcases List.sublist_cons_iff.mp hq with hq' | ⟨Q',rfl,hq'⟩
    · exact ih hL hp' hq' h
    · exact False.elim (ha (hp'.subset ((h a).mpr (by simp))))
    · exact False.elim (ha (hq'.subset ((h a).mp (by simp))))
    · congr 1
      apply ih hL hp' hq'
      intro w
      by_cases hw : w=a
      · subst w
        exact iff_of_false (fun hpW => ha (hp'.subset hpW)) (fun hqW => ha (hq'.subset hqW))
      · simpa [hw] using h w

section Level
variable (size : M→*ℝ) (D : ℝ)

noncomputable def normStop (d p : M) : Bool := decide (D < size d * (size p)^2)

 


theorem retained_level (hsize : ∀ p, 0≤size p) (L : List M)
    (hord : L.Pairwise (fun p q => size q≤size p))
    (hlarge : ∀ p∈L,1≤size p)
    (even : Bool) (d : M) (hd : size d≤D)
    (hbuffer : even=true → ∀ p∈L,size d*size p≤D)
    {P : List M} (hp : P∈retainedPaths (normStop size D) even d L) :
    size (d*P.prod)≤D := by
  induction L generalizing even d P with
  | nil =>
    have h : P=[] := by simpa [retainedPaths] using hp
    simpa [h] using hd
  | cons p T ih =>
    obtain ⟨hpT,hordT⟩ := List.pairwise_cons.mp hord
    simp only [retainedPaths,List.mem_append] at hp
    have hlT (q : M) (hq : q∈T) : 1≤size q := hlarge q (by simp [hq])
    rcases hp with hskip | ht
    · exact ih hordT hlT even d hd (fun he q hq => hbuffer he q (by simp [hq])) hskip
    have hc : (even || !(normStop size D (d*p) p))=true := by
      by_contra hn
      simp [Bool.eq_false_iff.mpr hn] at ht
    rw [if_pos hc] at ht
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp ht
    have hdp : size (d*p)≤D := by
      cases he : even
      · have hh : size (d*p)*(size p)^2≤D := by simpa [he,normStop,not_lt] using hc
        have he1 : 1≤(size p)^2 := one_le_pow₀ (hlarge p (by simp))
        exact (le_mul_of_one_le_right (hsize _) he1).trans hh
      · simpa only [map_mul] using hbuffer he p (by simp)
    have hb : !even=true → ∀ q∈T,size (d*p)*size q≤D := by
      intro he q hq
      have hef : even=false := by simpa using he
      have hh : size (d*p)*(size p)^2≤D := by simpa [hef,normStop,not_lt] using hc
      have hps : size p≤(size p)^2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right (hsize _) (hlarge p (by simp))
      exact (mul_le_mul_of_nonneg_left ((hpT q hq).trans hps) (hsize _)).trans hh
    simpa only [List.prod_cons,←mul_assoc] using ih hordT hlT (!even) (d*p) hdp hb hQ

end Level

end GoldbachDot.HinzRosserPruning

end

section
namespace GoldbachDot.HinzDirectWeightLogic

theorem product_one_le_of_all {L : List ℝ} (h : ∀ u∈L,(1:ℝ)≤u) : 1≤L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : 1≤a := h _ (by simp)
    have hl : 1≤L.prod := ih (fun u hu => h _ (by simp [hu]))
    simp only [List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le ha hl

 


theorem corrected_three_or_more {a b c U x : ℝ} {R : List ℝ}
    (hU : 1≤U) (hUx : U^3=x)
    (ha : 1≤a) (hab : a≤b) (hbc : b≤c)
    (hsort : ∀ v∈R,c≤v)
    (hprod : (a::b::c::R).prod<x) :
    (a<U ∧ b<U) ∨ (R=[] ∧ a<U ∧ U≤b ∧ b^2<x/a) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hR : 1≤R.prod := product_one_le_of_all (fun v hv => hc.trans (hsort v hv))
  have hp : a*b*c < x := by
    calc
      a*b*c ≤ (a*b*c)*R.prod := le_mul_of_one_le_right (by positivity) hR
      _ = (a::b::c::R).prod := by simp only [List.prod_cons]; ring
      _ < x := hprod
  have hsmall : a<U := by
    by_contra! h
    have hmul : U*U*U ≤ a*b*c :=
      mul_le_mul (mul_le_mul h (h.trans hab) (by positivity) (by positivity))
        (h.trans (hab.trans hbc)) (by positivity) (by positivity)
    linarith only [hmul,hp,hUx,show U*U*U=U^3 by ring]
  by_cases hsm : b<U
  · exact Or.inl ⟨hsmall,hsm⟩
  have hUb : U≤b := le_of_not_gt hsm
  have hUc : U≤c := hUb.trans hbc
  have hnil : R=[] := by
    cases R with
    | nil => rfl
    | cons d T =>
      exfalso
      have hUd : U≤d := hUc.trans (hsort d (by simp))
      have hd0 : 0≤d := zero_le_one.trans (hU.trans hUd)
      have hT : 1≤T.prod := product_one_le_of_all (fun v hv => hc.trans (hsort v (by simp [hv])))
      have hbd : U*U*U≤b*c*d :=
        mul_le_mul (mul_le_mul hUb hUc (by positivity) (by positivity)) hUd (by positivity) (by positivity)
      have hstep : b*c*d ≤ (a::b::c::d::T).prod := by
        calc
          b*c*d ≤ a*(b*c*d) := le_mul_of_one_le_left (by positivity) ha
          _ ≤ a*(b*c*d)*T.prod := le_mul_of_one_le_right (by positivity) hT
          _ = _ := by simp only [List.prod_cons]; ring
      nlinarith only [hbd,hstep,hprod,hUx,show U*U*U=U^3 by ring]
  have hbpos : 0<b := zero_lt_one.trans_le hb
  have hz : b^2<x/a := by
    apply (lt_div_iff₀ (zero_lt_one.trans_le ha)).2
    calc
      b^2*a = a*b*b := by ring
      _ ≤ a*b*c := mul_le_mul_of_nonneg_left hbc (by positivity)
      _ < x := hp
  exact Or.inr ⟨hnil,hsmall,hUb,hz⟩

end GoldbachDot.HinzDirectWeightLogic

end
