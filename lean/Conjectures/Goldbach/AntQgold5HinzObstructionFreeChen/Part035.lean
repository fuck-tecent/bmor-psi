import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part034
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part027
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part025

section
namespace GoldbachDot.HinzSwitch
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
theorem mem_eulerGrid_of_norm (ξ : GZ) {y : ℝ} (hy : 0≤y)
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


end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def localAbsTilt (ξ : GZ) (δ : ℝ) (p : Id) : ℝ :=
  |sieveGCorrection ξ p| * (normI p)^δ + |sieveGCorrection ξ (p^2)| * ((normI p)^2)^δ

theorem localAbsTilt_nonneg (ξ : GZ) (δ : ℝ) {p : Id} (hp : Prime p) : 0≤localAbsTilt ξ δ p := by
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
  have hn3 : 3≤n := HinzTotientCharge.three_le_norm hp
  have hn : 1≤n := by linarith
  have hn0 : 0<n := by linarith
  have hn2 : 0<n-2 := by linarith
  have hk : 0<n*(n-2) := mul_pos hn0 hn2
  have hK : n^2≤3*(n*(n-2)) := by nlinarith [mul_nonneg hn0.le (show 0≤n-3 by linarith)]
  have hj : 1/(n*(n-2))≤3/n^2 := by
    apply (div_le_div_iff₀ hk (sq_pos_of_pos hn0)).mpr
    linarith
  obtain ⟨h₁,h₂,_⟩ := sieveGCorrection_prime_profile ξ p hp
  have e₁ : sieveGCorrection ξ p=2/(n*(n-2)) := by
    rw [h₁,ite_eq_left hgood,localG]
    change (n-2)⁻¹-n⁻¹=_
    field_simp [hn0.ne',hn2.ne']; ring
  have e₂ : sieveGCorrection ξ (p^2)= -(1/(n*(n-2))) := by
    rw [h₂,ite_eq_left hgood,localG]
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

theorem correction_good_tilt_total {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (ξ : GZ) {δ : ℝ} (hδ : δ≤1/4)
    (S : Finset Id) (hS : ∀ p∈S, Prime p ∧ IsCoprime p (prin ξ)) :
    ∑ p∈S,localAbsTilt ξ δ p≤270 := by
  let Y := max 1 (∑ p∈S,normI p)
  have hy (p : Id) (hp : p∈S) : normI p≤Y :=
    (Finset.single_le_sum (fun q hq=>zero_le_one.trans (normI_ge_one (hS q hq).1.ne_zero)) hp).trans
      (le_max_right _ _)
  calc
    _ ≤ ∑ p∈S,9*HinzIdealConvergence.v p :=
      Finset.sum_le_sum (fun p hp => localAbsTilt_good ξ hδ (hS p hp).1 (hS p hp).2)
    _ = 9*(∑ p∈S,HinzIdealConvergence.v p) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have h := HinzIdealConvergence.sum_le_thirty (X:=Y) ht hn hr (le_max_left 1 _) S
        (fun p hp=>⟨(hS p hp).1.ne_zero,hy p hp⟩)
      linarith
end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem primesThrough_mono {x y : ℝ} (hx : 0≤x) (h : x≤y) :
    primesThrough x ⊆ primesThrough y := by
  intro p hp
  have he := (mem_bounded hx).mp (Finset.mem_filter.mp hp).1
  exact Finset.mem_filter.mpr ⟨(mem_bounded (hx.trans h)).mpr ⟨he.1,he.2.trans h⟩,(Finset.mem_filter.mp hp).2⟩

set_option maxHeartbeats 900000 in
theorem golden_prime_reciprocal_upper {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ C : ℝ, 0≤C ∧ ∀ B≥Real.exp 1,
      (∑ p∈primesThrough B,(normI p)⁻¹) ≤ C+2*Real.log (Real.log B) := by
  obtain ⟨T,hT,hPrime⟩ := HinzPrimePsiBridge.golden_primeIdealThetaPNT ht hn hr 1 zero_lt_one
  let A := max T (Real.exp 1)
  have hA' : Real.exp 1≤A := le_max_right _ _
  have hA : 1<A := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hA'
  have hAlog : 1≤Real.log A := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hA'
  let H := ∑ p∈primesThrough A,(normI p)⁻¹
  have hnon : ∀ p : Id, 0≤(normI p)⁻¹ := by intro p; unfold normI; positivity
  have hH : 0≤H := Finset.sum_nonneg (fun p _=>hnon p)
  refine ⟨H+2,by linarith,?_⟩
  intro B hB
  have hB0 : 0≤B := (Real.exp_pos 1).le.trans hB
  have hBlog : 1≤Real.log B := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hB
  by_cases h : A≤B
  · have hE := prime_ideal_harmonic_interval_error hA h zero_le_one
      (fun t ht' => hPrime t ((le_max_left _ _).trans ht'.1))
    have hu := le_of_abs_le hE
    have hr : Real.log (Real.log B/Real.log A)≤Real.log (Real.log B) := by
      apply Real.log_le_log
      · exact div_pos (zero_lt_one.trans_le hBlog) (zero_lt_one.trans_le hAlog)
      · exact div_le_self (zero_le_one.trans hBlog) hAlog
    have hc : 2/Real.log A≤2 := div_le_self (by norm_num) hAlog
    have hsum : (∑ p∈primesThrough B,(normI p)⁻¹)=H+primeIdealHarmonic A B := by
      rw [←Finset.sum_filter_add_sum_filter_not (primesThrough B) (fun p=>normI p≤A)]
      congr 1
      · apply Finset.sum_congr _ (fun _ _=>rfl)
        ext p
        simp only [primesThrough,Finset.mem_filter,mem_bounded hB0,
          mem_bounded (zero_le_one.trans hA.le)]
        constructor
        · rintro ⟨⟨⟨hn₀, _⟩, hP⟩, hnA⟩
          exact ⟨⟨hn₀,hnA⟩,hP⟩
        · rintro ⟨⟨hn₀,hnA⟩,hP⟩
          exact ⟨⟨⟨hn₀,hnA.trans h⟩,hP⟩,hnA⟩
      · unfold primeIdealHarmonic
        apply Finset.sum_congr _ (fun _ _=>rfl)
        ext p
        simp [primesThrough,and_assoc]
    rw [hsum]
    linarith
  · have he : (∑ p∈primesThrough B,(normI p)⁻¹)≤H :=
      Finset.sum_le_sum_of_subset_of_nonneg (primesThrough_mono hB0 (le_of_not_ge h)) (fun p _ _=>hnon p)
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
    ((excludedPrimeIdeals ξ).card:ℝ)*Real.log 3≤Real.log (normI (prin ξ)) := by
  let S := excludedPrimeIdeals ξ
  have hQ := HinzDivisorMoment.prin_ne hξ
  have hp (p : Id) (hp : p∈S) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hD : (∏ q∈S,q) ∣ prin ξ :=
    (Multiset.toFinset_prod_dvd_prod _).trans (prod_normalizedFactors hQ).dvd
  have hN : normI (∏ q∈S,q)≤normI (prin ξ) := normI_le_of_dvd hQ hD
  have hP : 0<normI (∏ q∈S,q) := by
    rw [normI_finset_prod]
    exact Finset.prod_pos (fun p h => zero_lt_one.trans_le (normI_ge_one (hp p h).ne_zero))
  have he := Real.log_le_log hP hN
  rw [normI_finset_prod,Real.log_prod (fun p h => (zero_lt_one.trans_le (normI_ge_one (hp p h).ne_zero)).ne')] at he
  calc
    _ = ∑ _p∈S,Real.log 3 := by simp [S]
    _ ≤ ∑ p∈S,Real.log (normI p) := Finset.sum_le_sum
      (fun p h => Real.log_le_log (by norm_num) (HinzTotientCharge.three_le_norm (hp p h)))
    _ ≤ _ := he

set_option maxHeartbeats 900000 in
theorem bad_prime_tilt_sum {ξ : GZ} (hξ : ξ≠0) {B : ℝ} (hB : Real.exp 4≤B)
    (S : Finset Id) (hS : ∀ p∈S, Prime p ∧ ¬IsCoprime p (prin ξ)) :
    let δ := (Real.log B)⁻¹
    (∑ p∈S,localAbsTilt ξ δ p) ≤
      Real.exp 1 * ((∑ p∈primesThrough B,(normI p)⁻¹) +
        Real.log (normI (prin ξ))/(Real.log 3*B)) := by
  dsimp only
  let δ := (Real.log B)⁻¹
  have hB0 : 0<B := (Real.exp_pos 4).trans_le hB
  have hL : 4≤Real.log B := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) hB
  have hL0 : 0<Real.log B := by linarith
  have hδ : 0<δ := inv_pos.mpr hL0
  have hδ₁ : δ≤1/4 := by simpa only [δ,one_div] using one_div_le_one_div_of_le (by norm_num) hL
  have hExp : B^δ=Real.exp 1 := by
    rw [Real.rpow_def_of_pos hB0,show Real.log B*δ=1 from mul_inv_cancel₀ hL0.ne']
  have hL3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  let T := S.filter (fun p=>normI p≤B)
  let U := S.filter (fun p=>¬normI p≤B)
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
      _ ≤ ∑ p∈T,Real.exp 1*(normI p)⁻¹ := Finset.sum_le_sum (fun p hp=>by
        obtain ⟨hp,hN⟩ := Finset.mem_filter.mp hp
        obtain ⟨hP,hbad⟩ := hS p hp
        have hN0 := zero_lt_one.trans_le (normI_ge_one hP.ne_zero)
        rw [localAbsTilt_bad ξ δ hP hbad,Real.rpow_sub hN0,Real.rpow_one,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hExp ▸ Real.rpow_le_rpow hN0.le hN hδ.le)
          (inv_nonneg.mpr hN0.le))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT (fun p hp _=>by
        have hP := (Finset.mem_filter.mp hp).2
        exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one hP.ne_zero))))
  have hlarge : (∑ p∈U,localAbsTilt ξ δ p) ≤ Real.exp 1*(Real.log (normI (prin ξ))/(Real.log 3*B)) := by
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
          (show (U.card:ℝ)*(Real.log 3*B)≤Real.log (normI (prin ξ))*B by
            rw [←mul_assoc]
            exact mul_le_mul_of_nonneg_right hCard hB0.le)
        exact h
  change (∑ p∈S,localAbsTilt ξ δ p)≤_
  rw [←Finset.sum_filter_add_sum_filter_not S (fun p=>normI p≤B)]
  dsimp only [T] at hsmall
  dsimp only [U] at hlarge
  linarith


end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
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
    0≤tiltedCorrection ξ δ q := by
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
private theorem tiltedCorrection_le_grid (ξ : GZ) {y δ : ℝ} (hy : 0≤y) :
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
    (fun d _ _=>tiltedCorrection_nonneg ξ δ d)

set_option maxHeartbeats 900000 in
theorem paperG_finite_euler_error {r s y δ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (ξ : GZ) (hy : Real.exp 1≤y) (hδ : 0<δ) :
    let κ := idealDensity r s
    let S := primesThrough y
    |paperG ξ ⊤ y-κ*(1+Real.log y)*signedEulerFinite ξ S| ≤
      (51+3*|κ|/δ)*Real.exp (∑ p∈S,localAbsTilt ξ δ p) := by
  let κ := idealDensity r s
  let S := primesThrough y
  let E := eulerGrid S
  let M := Real.exp (∑ p∈S,localAbsTilt ξ δ p)
  let c := sieveGCorrection ξ
  let L := Real.log y
  let w := tiltedCorrection ξ δ
  have hy1 : 1≤y := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hy
  have hy0 := zero_lt_one.trans_le hy1
  have hL : 1≤L := by
    simpa only [L,Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy
  have hS : ∀ p∈S, Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hGrid : ∑ d∈E,w d≤M := eulerGrid_tilted_sum ξ δ S hS
  have hNorm : ∑ d∈bounded y,w d≤M := (tiltedCorrection_le_grid ξ hy0.le).trans hGrid
  have hw (d : Id) (hd : d≠⊥) : |c d|≤w d := by
    have h := normI_ge_one hd
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow h hδ.le)
  have hw' (d : Id) (hd : d≠⊥) : |c d| * Real.log (normI d)≤w d/δ := by
    dsimp only [w,tiltedCorrection]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_rpow_div (zero_le_one.trans (normI_ge_one hd)) hδ) (abs_nonneg _)
  have hAbs : ∑ d∈bounded y,|c d|≤M :=
    (Finset.sum_le_sum (fun d hd => hw d ((mem_bounded hy0.le).mp hd).1)).trans hNorm
  have hLog : ∑ d∈bounded y,|c d| * Real.log (normI d)≤M/δ := by
    exact (Finset.sum_le_sum (fun d hd=>hw' d ((mem_bounded hy0.le).mp hd).1)).trans
      (by rw [←Finset.sum_div]; exact div_le_div_of_nonneg_right hNorm hδ.le)
  have hFinite : (∑ d∈E,c d)=signedEulerFinite ξ S :=
    eulerGrid_sum_factor S hS c (correction_one ξ)
      (fun _ _ ha hb hc=>sieveGCorrection_mul_coprime ξ ha hb hc)
  have he : (∑ d∈bounded y,c d) = ∑ d∈E∩bounded y,c d := by
    rw [Finset.inter_comm]
    symm
    exact Finset.sum_subset Finset.inter_subset_left (fun d hd hh =>
      not_ne_iff.mp (fun hc => hh (Finset.mem_inter.mpr ⟨hd,mem_eulerGrid_of_norm ξ hy0.le hd hc⟩)))
  have hTail : |(∑ d∈bounded y,c d)-signedEulerFinite ξ S|≤M/δ/L := by
    rw [he,←hFinite,←Finset.sum_inter_add_sum_sdiff E (bounded y),sub_add_cancel_left,abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ d∈E\bounded y,w d/δ/L := Finset.sum_le_sum (fun d hd=>by
        obtain ⟨he,hnB⟩ := Finset.mem_sdiff.mp hd
        have hd0 : d≠⊥ := by
          obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
          exact primePowerProd_ne_bot S hS _
        have hN : y<normI d := lt_of_not_ge (fun h=>hnB ((mem_bounded hy0.le).mpr ⟨hd0,h⟩))
        apply (le_div_iff₀ (zero_lt_one.trans_le hL)).mpr
        exact (mul_le_mul_of_nonneg_left (Real.log_le_log hy0 hN.le) (abs_nonneg _)).trans (hw' d hd0))
      _ ≤ _ := by
        rw [←Finset.sum_div,←Finset.sum_div]
        apply div_le_div_of_nonneg_right _ (zero_le_one.trans hL)
        apply div_le_div_of_nonneg_right _ hδ.le
        exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun d _ _=>tiltedCorrection_nonneg ξ δ d)).trans hGrid
  have hMaster := paperG_harmonic_main_error ht hn hr ξ hy1
  change |paperG ξ ⊤ y - κ*(1+L)*(∑ d∈bounded y,c d)| ≤
    51*(∑ d∈bounded y,|c d|)+|κ| * (∑ d∈bounded y,|c d| * Real.log (normI d)) at hMaster
  have hM : |paperG ξ ⊤ y - κ*(1+L)*(∑ d∈bounded y,c d)|≤51*M+|κ| * (M/δ) :=
    hMaster.trans (add_le_add (mul_le_mul_of_nonneg_left hAbs (by norm_num))
      (mul_le_mul_of_nonneg_left hLog (abs_nonneg _)))
  have hErr : |κ*(1+L)*((∑ d∈bounded y,c d)-signedEulerFinite ξ S)|≤2*|κ| * (M/δ) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by linarith : 0≤1+L)]
    have hh : (1+L)*(M/δ/L)≤2*(M/δ) := by
      have hd : 0<L := zero_lt_one.trans_le hL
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
  change |paperG ξ ⊤ y-κ*(1+L)*signedEulerFinite ξ S| ≤ (51+3*|κ|/δ)*M
  rw [show paperG ξ ⊤ y-κ*(1+L)*signedEulerFinite ξ S =
      (paperG ξ ⊤ y-κ*(1+L)*(∑ d∈bounded y,c d))+
      κ*(1+L)*((∑ d∈bounded y,c d)-signedEulerFinite ξ S) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hM hErr).trans (by ring_nf; rfl))

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiUnweightedSector HinzMobius GoldenDirectSieve UniqueFactorizationMonoid Filter
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
noncomputable def neutralEulerFactor (p : Id) : ℝ :=
  if Prime p then (1-((normI p-1)^2)⁻¹)⁻¹ else 1

set_option maxHeartbeats 900000 in
noncomputable def badEulerFactor (p : Id) : ℝ := (normI p-2)/(normI p-1)

set_option maxHeartbeats 900000 in
noncomputable def badEulerProduct (ξ : GZ) : ℝ := ∏ p∈excludedPrimeIdeals ξ,badEulerFactor p

set_option maxHeartbeats 900000 in
theorem prime_neutralEulerFactor (p : Id) (hp : Prime p) :
    1≤neutralEulerFactor p := by
  have hn := HinzTotientCharge.three_le_norm hp
  have hN : 4≤(normI p-1)^2 := by nlinarith [sq_nonneg (normI p-3)]
  have hd : 0<1-((normI p-1)^2)⁻¹ := by
    have he : ((normI p-1)^2)⁻¹≤(4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hN
    linarith
  unfold neutralEulerFactor
  rw [ite_eq_left hp]
  exact (one_le_inv₀ hd).mpr (sub_le_self _ (inv_nonneg.mpr (sq_nonneg _)))

set_option maxHeartbeats 900000 in
theorem one_le_neutralEulerFactor (p : Id) : 1≤neutralEulerFactor p := by
  by_cases h : Prime p
  · exact prime_neutralEulerFactor p h
  · simp [neutralEulerFactor,h]

set_option maxHeartbeats 900000 in
theorem badEulerFactor_pos {p : Id} (hp : Prime p) : 0<badEulerFactor p := by
  have hn := HinzTotientCharge.three_le_norm hp
  exact div_pos (by linarith) (by linarith)

set_option maxHeartbeats 900000 in
theorem badEulerFactor_le_one {p : Id} (hp : Prime p) : badEulerFactor p≤1 := by
  have hn := HinzTotientCharge.three_le_norm hp
  exact (div_le_one (by linarith : 0<normI p-1)).mpr (by linarith)

set_option maxHeartbeats 900000 in
theorem log_badEulerFactor_lower {p : Id} (hp : Prime p) :
    -(3/(normI p))≤Real.log (badEulerFactor p) := by
  have hn := HinzTotientCharge.three_le_norm hp
  have hn0 : 0<normI p := by linarith
  have h1 : 0<normI p-1 := by linarith
  have h2 : 0<normI p-2 := by linarith
  have hP := badEulerFactor_pos hp
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hP)
  rw [Real.log_inv] at he
  have hEx : (badEulerFactor p)⁻¹-1 = 1/(normI p-2) := by
    rw [badEulerFactor,inv_div]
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
    have hn : 0<neutralEulerFactor p := zero_lt_one.trans_le (prime_neutralEulerFactor p hP)
    have he : neutralEulerFactor p = (1-((normI p-1)^2)⁻¹)⁻¹ := ite_eq_left hP
    have hz : (1-((normI p-1)^2)⁻¹)≠0 := by
      intro hz; rw [he,hz,inv_zero] at hn; exact lt_irrefl _ hn
    have hx := congrArg (fun t : ℝ=>t*neutralEulerFactor p) h
    rw [mul_assoc,show (1-((normI p-1)^2)⁻¹)*neutralEulerFactor p=1 by rw [he,mul_inv_cancel₀ hz],mul_one] at hx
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
    (∏ p∈S,neutralEulerFactor p)*badEulerProduct ξ≤signedEulerFinite ξ S := by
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
    Real.exp (-3*(∑ p∈excludedPrimeIdeals ξ,(normI p)⁻¹))≤badEulerProduct ξ := by
  let S := excludedPrimeIdeals ξ
  have hP (p : Id) (hp : p∈S) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have hp : 0<badEulerProduct ξ := Finset.prod_pos (fun p h => badEulerFactor_pos (hP p h))
  rw [←Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  rw [badEulerProduct,Real.log_prod (fun p h => (badEulerFactor_pos (hP p h)).ne'),Finset.mul_sum]
  exact Finset.sum_le_sum (fun p h => by
    simpa only [neg_mul,div_eq_mul_inv] using log_badEulerFactor_lower (hP p h))

set_option maxHeartbeats 900000 in
noncomputable def neutralEulerConstant : ℝ :=
  Real.exp (∑' p : Id,Real.log (neutralEulerFactor p))

set_option maxHeartbeats 900000 in
theorem neutralEulerConstant_pos : 0<neutralEulerConstant := Real.exp_pos _

set_option maxHeartbeats 900000 in
theorem neutralEuler_log_summable {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    Summable (fun p : Id => Real.log (neutralEulerFactor p)) := by
  apply summable_of_sum_le (c:=270) (fun p=>Real.log_nonneg (one_le_neutralEulerFactor p))
  intro S
  let T := S.filter Prime
  have heq : (∑ p∈T, Real.log (neutralEulerFactor p)) = ∑ p∈S, Real.log (neutralEulerFactor p) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hp' : ¬Prime p := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [neutralEulerFactor,hp']
  rw [←heq]
  refine (Finset.sum_le_sum (fun p hp=>?_)).trans (correction_good_tilt_total ht hn hr 1 (δ:=0) (by norm_num)
    T (fun p hp=>⟨(Finset.mem_filter.mp hp).2,?_⟩))
  · have hP := (Finset.mem_filter.mp hp).2
    have hu : IsCoprime p (prin (1:GZ)) := by
      rw [prin,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.isCoprime_iff_sup_eq,sup_top_eq]
    have h := sieveGCorrection_local_singular 1 p hP
    rw [ite_eq_left hu] at h
    have hne : (1-((normI p-1)^2)⁻¹)≠0 := by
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
theorem neutralEuler_hasProd {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    HasProd neutralEulerFactor neutralEulerConstant := by
  have hs := (neutralEuler_log_summable ht hn hr).hasSum
  unfold HasSum at hs
  unfold HasProd neutralEulerConstant
  exact (Real.continuous_exp.continuousAt.tendsto.comp hs).congr (fun S=>by
    simp only [Function.comp_apply,Real.exp_sum]
    exact Finset.prod_congr rfl (fun p _=>Real.exp_log (zero_lt_one.trans_le (one_le_neutralEulerFactor p))))

set_option maxHeartbeats 900000 in
theorem neutralEuler_tendsto_norm {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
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
        Finset.single_le_sum (fun q _=>by unfold normI; positivity) hp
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
    by_cases hy : 0≤y
    · exact fun h => ((mem_bounded hy).mp h).1 rfl
    · exact fun h => by simp [bounded] at h
  dsimp only [U]
  rw [Finset.prod_insert hbot,neutralEulerFactor,ite_eq_right h0,one_mul]
  refine Finset.prod_congr rfl (fun p _=>?_ )
  by_cases hp : Prime p
  · rw [ite_eq_left hp]
  · simp [neutralEulerFactor,hp]

end GoldbachDot.HinzSwitch

end
