import Conjectures.Goldbach.Anon16Fermat7p5.Part4Descent

/- Arithmetic adapted from the local Anon16Fermat7p11 draft, Parts 5Upper,
5Valuation, 5Wild, 7Arithmetic, 7Classes and 7Norm. The resultant argument
and unit computation follow bangbangcow, Anon16Fermat5p11, Parts 010 and 079.
The ramification and residue calculations here are for exponent five. -/
noncomputable section
namespace Fermat75.C3
open Polynomial NumberField IsDedekindDomain Descent
open scoped nonZeroDivisors

local instance nfK : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
abbrev L := AdjoinRoot c3
local instance irr : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance finL : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance nfL : NumberField L := DotFaltMumford.supportRootNumberField c3

theorem c3_degree : c3.natDegree = 5 := quintic (Or.inl rfl)

theorem relative_degree : Module.finrank K L = 5 :=
  (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim c3_irreducible.ne_zero).trans c3_degree)

theorem absolute_degree : Module.finrank ℚ L = 15 := by
  rw [← Module.finrank_mul_finrank ℚ K L, Fermat75.degree, relative_degree]

theorem c3_leading : c3.leadingCoeff = 4*uC := by
  have hu : uC ≠ 0 := left_ne_zero_of_mul (invC ▸ one_ne_zero :
      uC * (-2*t^2+t+2) ≠ 0)
  have h : (C (4*uC)*X^5).natDegree = 5 := by
    rw [natDegree_C_mul (mul_ne_zero (by norm_num) hu), natDegree_X_pow]
  change (1 + C (4*uC)*X^5).leadingCoeff = _
  rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (by rw [h]; simp)),
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]

theorem c3_root : algebraMap K L (4*uC) * AdjoinRoot.root c3 ^ 5 = -1 := by
  have h : AdjoinRoot.mk c3 (1+C (4*uC)*X^5) = 0 := AdjoinRoot.mk_self
  rw [map_add,map_one,map_mul,map_pow,AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact eq_neg_of_add_eq_zero_right h

theorem resultant_prod {P : K[X]} (hp : P.Monic) (Q : K[X]) {n : ℕ}
    (hq : Q.natDegree ≤ n) :
    algebraMap K (AlgebraicClosure K) (resultant P Q P.natDegree n) =
      ((P.aroots (AlgebraicClosure K)).map (fun z => aeval z Q)).prod := by
  let ι := algebraMap K (AlgebraicClosure K)
  have he := resultant_eq_prod_eval (P.map ι) (Q.map ι) n (natDegree_map_le.trans hq)
    (IsAlgClosed.splits _)
  rw [hp.natDegree_map,resultant_map_map,(hp.map ι).leadingCoeff,one_pow,one_mul] at he
  simpa only [ι,aroots_def,eval_map_algebraMap] using he

theorem norm_resultant {f : K[X]} [Fact (Irreducible f)] (hf : f ≠ 0) (A : K[X]) {n : ℕ} (ha : A.natDegree ≤ n) :
    Algebra.norm K (AdjoinRoot.mk f A) = (f.leadingCoeff⁻¹)^n * resultant f A f.natDegree n := by
  classical
  let pb := AdjoinRoot.powerBasis hf
  let _ : FiniteDimensional K (AdjoinRoot f) := pb.finite
  have he : minpoly K pb.gen = C f.leadingCoeff⁻¹ * f := by
    rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.minpoly_root hf,mul_comm]
  have hm : (minpoly K pb.gen).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)
  have hd : (minpoly K pb.gen).natDegree = f.natDegree := by
    rw [he,natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf))]
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [← resultant_C_mul_left, ← he, ← hd, Algebra.norm_eq_prod_embeddings, resultant_prod hm _ ha]
  let e : (AdjoinRoot f →ₐ[K] (AlgebraicClosure K)) ≃ {z // z ∈ (minpoly K pb.gen).aroots (AlgebraicClosure K)} := pb.liftEquiv'
  rw [Fintype.prod_equiv e (fun σ => σ (AdjoinRoot.mk f A)) (fun z => aeval z.val A) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
      Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr]
    exact nodup_roots (minpoly.irreducible (show IsIntegral K pb.gen from Algebra.IsIntegral.isIntegral _)).separable.map
  · intro σ
    rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,
      aeval_algHom_apply,show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    exact congrArg σ (AdjoinRoot.aeval_eq A).symm

theorem resultant_square {f A V : K[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    resultant A f = (resultant A V)^2 := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [map_pow,resultant_prod ha _ le_rfl,resultant_prod ha _ le_rfl,←Multiset.prod_map_pow]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have hzero : aeval z A = 0 := by
    rw [aroots_def,mem_roots (ha.map _).ne_zero,IsRoot.def,eval_map_algebraMap] at hz
    exact hz
  obtain ⟨W,hw⟩ := hv
  have hm := congrArg (aeval z) hw
  rw [map_sub,map_pow,map_mul,hzero,zero_mul] at hm
  exact sub_eq_zero.mp hm


theorem adjust_norm {p A V : K[X]} [Fact (Irreducible p)] (hd : p.natDegree = 5)
    (ha : A.Monic) (hv : A ∣ p - V^2) :
    IsSquare (Algebra.norm K (AdjoinRoot.mk p (C ((-p.leadingCoeff)^A.natDegree)*A))) := by
  have hp : Irreducible p := Fact.out
  have h := leadingCoeff_ne_zero.mpr hp.ne_zero
  let c := (-p.leadingCoeff)^A.natDegree
  rw [norm_resultant hp.ne_zero _ (natDegree_C_mul_le _ _),
    resultant_C_mul_right, resultant_comm p A, resultant_square ha hv, hd]
  have hcoef : p.leadingCoeff⁻¹ ^ A.natDegree * (c ^ 5 * ((-1)^(5*A.natDegree))) =
      ((p.leadingCoeff^2) ^ A.natDegree)^2 := by
    dsimp only [c]
    rw [pow_right_comm _ A.natDegree 5, pow_mul, ← mul_pow, ← mul_pow,
      pow_right_comm _ A.natDegree 2]
    apply congrArg (· ^ A.natDegree)
    field_simp
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(p.leadingCoeff^2)^A.natDegree * resultant A V,?_⟩
  rw [mul_pow,← hcoef]
  ring


theorem value_norm {u : K[X]} (hu : Represents c3 u) :
    IsSquare (Algebra.norm K (value c3 u)) := by
  obtain ⟨v,hv⟩ := hu.2.2.2
  exact adjust_norm c3_degree hu.1 hv

theorem value_ne {u : K[X]} (hu : Represents c3 u) : value c3 u ≠ 0 := by
  rw [value,map_mul,AdjoinRoot.mk_C]
  exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr
    (pow_ne_zero _ (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr c3_irreducible.ne_zero))))
    (mt AdjoinRoot.mk_eq_zero.mp (c3_irreducible.coprime_iff_not_dvd.mp hu.2.2.1.symm))

abbrev O := 𝓞 L

def T : O := ⟨algebraMap K L t,t_int.map (IsScalarTower.toAlgHom ℤ K L)⟩

theorem cubic_T : T^3 + T^2 - 2*T - 1 = 0 := by
  apply NumberField.RingOfIntegers.ext
  have h := congrArg (algebraMap K L) cubic
  simp only [map_sub,map_mul,map_add,map_pow,map_zero,map_one,map_ofNat] at h
  simp only [map_sub,map_mul,map_add,map_pow,
    map_zero,map_one,map_ofNat]
  exact h

def W (x : O) := -4*(x^2+3*x+2)

/-- The reciprocal of the branch coordinate is integral. -/
theorem integral_root : ∃ s : O, s^5 = W T := by
  let i := algebraMap K L
  let r := AdjoinRoot.root c3
  have hw : (W T : L) = -(i (4*uC)) := by
    simp only [W,uC,map_neg,map_add,map_mul,map_pow,
      map_ofNat,neg_mul]
    rfl
  have he : r^5 * (W T : L) = 1 := by
    rw [hw,mul_neg,mul_comm,show i (4*uC) * r^5 = -1 from c3_root,neg_neg]
  have h : (r⁻¹)^5 = (W T : L) := by rw [inv_pow]; exact inv_eq_of_mul_eq_one_right he
  have hi : IsIntegral ℤ r⁻¹ := IsIntegral.of_pow (by decide : 0 < 5) (by
    rw [h]
    exact (W T).prop)
  let z : O := ⟨r⁻¹,hi⟩
  refine ⟨z,RingOfIntegers.ext ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap,map_pow]
  exact h


theorem ramified_five (v : HeightOneSpectrum O) (h : (5:O) ∈ v.asIdeal) :
    v.asIdeal^5 ∣ Ideal.span {(5:O)} := by
  obtain ⟨s,hs⟩ := integral_root
  let x := T
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  let b := 2*x^2-2*x+2
  let c := -12500*x^2+10052*x+6872
  have he : W x - b^5 = 5*c := by
    unfold W b c
    linear_combination (-32*x^7+192*x^6-736*x^5+2048*x^4-4768*x^3+9760*x^2-18688*x+34400)*hx
  have hc : c ∉ v.asIdeal := by
    intro hm
    let d := -18772*x^2+15052*x+10395
    have h1 : c*(2*x^2+1) - 5*d = 1 := by
      unfold c d
      linear_combination (-25000*x+45104)*hx
    have h2 := v.asIdeal.sub_mem (v.asIdeal.mul_mem_right (2*x^2+1) hm) (v.asIdeal.mul_mem_right d h)
    rw [h1] at h2
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h2)
  let y := s-b
  let q := b^4+2*b^3*y+2*b^2*y^2+b*y^3
  have hy : y^5 = 5*(c-y*q) := by
    have hy' : (y+b)^5 - b^5 = 5*c := by
      rw [show y+b=s from sub_add_cancel _ _,hs]
      exact he
    unfold q
    linear_combination hy'
  have hym : y ∈ v.asIdeal :=
    v.isPrime.mem_of_pow_mem 5 (by rw [hy]; exact v.asIdeal.mul_mem_right _ h)
  have hn : c-y*q ∉ v.asIdeal := by
    intro hm
    exact hc (by simpa using v.asIdeal.add_mem hm (v.asIdeal.mul_mem_right q hym))
  have hv := congrArg v.intValuation hy
  rw [map_mul,(v.intValuation_eq_one_iff_mem_primeCompl (c-y*q)).mpr hn,mul_one] at hv
  rw [← v.intValuation_le_pow_iff_dvd,← hv,v.intValuation_le_pow_iff_mem]
  exact Ideal.pow_mem_pow hym _

private theorem span_norm (p : ℕ) : Ideal.absNorm (Ideal.span {(p : O)}) = p ^ 15 := by
  rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,NumberField.RingOfIntegers.rank,absolute_degree,
    Int.natAbs_pow,Int.natAbs_natCast]

private theorem eq_of_absNorm {P J : Ideal O} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem norm_power {P : Ideal O} (hP : P.IsMaximal) {p:ℕ} (hp : p.Prime)
    (ha : (p:O) ∈ P) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ Ideal.absNorm P = p^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [span_norm] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : k ≠ 0 := by
    intro h0
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa [h0] using he))
  exact ⟨k,by omega,hk,he⟩



private theorem cubic_residue {F : Type} [Field F]
    (x : F) (h : x^3+x^2-2*x-1 = 0) (hq : (5:F) = 0) (hx : x^(5^2) = x) : False := by
  have hy : x^5 = x^2-2 := by
    linear_combination (x^2-x+3)*h+(-x^2+x+1)*hq
  rw [sq,pow_mul,hy] at hx
  have he : -x^2-x+1 = x := by
    linear_combination hx -
      (x^7-x^6-7*x^5+6*x^4+19*x^3-14*x^2-22*x+13)*h - (2*x^2+x-4)*hq
  apply one_ne_zero (α := F)
  linear_combination (2*x^2+x+4)*he + (2*x+3)*h + (x^2+3*x)*hq

private theorem residue_degree {p k : ℕ} (hp : p = 5)
    (v : HeightOneSpectrum O) (h : (p:O) ∈ v.asIdeal)
    (hk : 1 ≤ k) (he : Ideal.absNorm v.asIdeal = p^k) : 3 ≤ k := by
  by_contra! hx
  let P := v.asIdeal
  have : P.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let _ := Ideal.Quotient.field P
  have hne : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp hne
  let _ := Fintype.ofFinite (O ⧸ P)
  let r := Ideal.Quotient.mk P
  have hcard : Fintype.card (O ⧸ P) = p^k := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,he]
  subst p
  apply cubic_residue (r T)
  · simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg r cubic_T
  · simpa only [map_ofNat] using (show r (5:O) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · have hf := FiniteField.pow_card (r T)
    rw [hcard] at hf
    rcases show k = 1 ∨ k = 2 by omega with hh|hh
    · rw [hh,pow_one] at hf
      rw [sq,pow_mul,hf,hf]
    · rw [hh] at hf
      exact hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in

theorem unique_above (v : HeightOneSpectrum O) {p : ℕ} (hp : p = 5)
    (hv : (p:O) ∈ v.asIdeal) :
    (∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal) ∧
    Ideal.absNorm v.asIdeal = p^3 := by
  have hpr : p.Prime := by rw [hp]; decide
  have hmax := v.isPrime.isMaximal v.ne_bot
  obtain ⟨k,hk,_,he⟩ := norm_power hmax hpr hv
  have hd : v.asIdeal^5 ∣ Ideal.span {(p:O)} := by
    subst p
    simpa using ramified_five v (by simpa using hv)
  have hdu := map_dvd Ideal.absNorm hd
  rw [map_pow,he,← pow_mul,span_norm] at hdu
  have hle := (pow_le_pow_iff_right₀ hpr.one_lt).mp
    (Nat.le_of_dvd (pow_pos hpr.pos 15) hdu)
  have h3 := residue_degree hp v hv hk he
  have hke : k = 3 := by omega
  subst k
  have hP : v.asIdeal^5 = Ideal.span {(p:O)} := by
    apply eq_of_absNorm (Ideal.dvd_iff_le.mp hd)
    · rw [map_pow,he,← pow_mul,span_norm]
    · rw [map_pow,he]
      exact pow_ne_zero _ (pow_ne_zero _ hpr.ne_zero)
  refine ⟨?_,he⟩
  intro P hP' hm
  symm
  apply hmax.eq_of_le hP'.ne_top
  intro x hx
  apply hP'.isPrime.mem_of_pow_mem 5
  exact (Ideal.span_singleton_le_iff_mem _ |>.mpr hm)
    (hP ▸ Ideal.pow_mem_pow hx 5)

theorem multiplicity_norm {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum O)
    (hu : ∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (I : Ideal O) (hi : I ≠ 0) :
    multiplicity p (Ideal.absNorm I) = multiplicity v.asIdeal I * n := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C,hc,hC⟩ := (FiniteMultiplicity.of_prime_left v.prime hi).exists_eq_pow_mul_and_not_dvd
  have hne : C ≠ 0 := right_ne_zero_of_mul (hc ▸ hi)
  have hnorm : Ideal.absNorm C ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hne
  have hnd : ¬p ∣ Ideal.absNorm C := by
    intro hd
    obtain ⟨P,hP,hQ,hD⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp C hd
    have h0 : (p:ℤ) ∈ Ideal.under ℤ P := by rw [hQ];exact Ideal.subset_span (Set.mem_singleton _)
    have he := hu P hP (by simpa using (Ideal.mem_under ℤ P).mp h0)
    exact hC (he ▸ hD)
  conv_lhs => rw [hc,map_mul,map_pow,hn]
  have hp0 := hp.ne_zero
  rw [Nat.multiplicity_mul (by positivity) hnorm, multiplicity_eq_zero_of_not_dvd hnd,add_zero,
    Nat.multiplicity_pow,multiplicity_pow_self hp0 (Nat.prime_iff.mp hp).not_isUnit]

private theorem bad_integer {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum O)
    (hu : ∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (ho : Odd n)
    (a : O) (ha : a ≠ 0) (h : IsSquare (Algebra.norm ℚ (a:L))) :
    ∃ z : L, v.valuation L (a:L) = v.valuation L z ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := multiplicity_norm hp v hu hn (Ideal.span {a}) (Submodule.span_singleton_eq_bot.mp.mt ha)
  rw [Ideal.absNorm_span_singleton] at he
  have hi : IsSquare (Algebra.norm ℤ a) :=
    Rat.isSquare_intCast_iff.mp (by rw [Algebra.coe_norm_int];exact h)
  obtain ⟨c,hc⟩ := hi
  rw [hc,← sq,Int.natAbs_pow,Nat.multiplicity_pow] at he
  have hm : Even (multiplicity v.asIdeal (Ideal.span {a})) := by
    have hj : Even (multiplicity v.asIdeal (Ideal.span {a}) * n) := by
      rw [← he];exact even_two_mul _
    exact (Nat.even_mul.mp hj).resolve_right (by rw [Nat.even_iff]; obtain ⟨k,hk⟩ := ho; omega)
  obtain ⟨m,hm⟩ := hm
  obtain ⟨z,hz⟩ := v.valuation_surjective L (WithZero.exp (-(m:ℤ)))
  refine ⟨z,?_⟩
  change v.valuation L (algebraMap O L a) = _
  rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity ha,hm,hz,
    pow_two,← WithZero.exp_add,Nat.cast_add,neg_add]

theorem unique_odd_even {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum O)
    (hu : ∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (ho : Odd n) {x : L}
    (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : L, v.valuation L x = v.valuation L z ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective O x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : (b:L) ≠ 0 := fun he => hb0 (Subtype.ext he)
  have ha : a ≠ 0 := by intro hg; rw [hg,map_zero,zero_div] at he; exact hx he.symm
  change (a:L) / (b:L) = x at he
  have he' : ((a*b : O):L) = x*(b:L)^2 := by rw [← he]; push_cast; field_simp
  have hs : IsSquare (Algebra.norm ℚ ((a*b : O):L)) := by
    rw [he',map_mul,map_pow]
    exact h.mul (IsSquare.sq _)
  obtain ⟨z,hz⟩ := bad_integer hp v hu hn ho (a*b) (mul_ne_zero ha hb0) hs
  refine ⟨z/(b:L),?_⟩
  rw [he',map_mul,map_pow] at hz
  rw [Valuation.map_div,div_pow,← hz,mul_div_cancel_right₀ _ (pow_ne_zero _ ((v.valuation L).ne_zero_iff.mpr hb1))]




theorem parity_five {x : L} (h : IsSquare (Algebra.norm K x))
    (v : HeightOneSpectrum O) (hp : (5:O) ∈ v.asIdeal) :
    Even (DotFaltMumford.ambientFieldOrder v x) := by
  have hn : IsSquare (Algebra.norm ℚ x) := by
    rw [← Algebra.norm_norm (S := K)]
    exact h.map (Algebra.norm ℚ)
  obtain ⟨hu,hk⟩ := unique_above v (p := 5) rfl (by simpa using hp)
  obtain ⟨z,hz⟩ := unique_odd_even (by decide) v hu hk (by decide) hn
  by_cases hx : x = 0
  · simp [hx]
  have hz0 : z ≠ 0 := by
    intro h0
    exact ((v.valuation L).ne_zero_iff.mpr hx) (by simpa [h0] using hz)
  rw [DotFaltMumford.valuation_eq_exp_neg_ambientFieldOrder v x hx,
    DotFaltMumford.valuation_eq_exp_neg_ambientFieldOrder v z hz0, pow_two, ← WithZero.exp_add,
    WithZero.exp_inj] at hz
  exact ⟨DotFaltMumford.ambientFieldOrder v z, by omega⟩

open DotFaltMumford

def s : L := (AdjoinRoot.root c3)⁻¹

theorem s_ne : s ≠ 0 := inv_ne_zero (transport_shape (p := c3) (Or.inl rfl)).1

theorem s_pow : s^5 = algebraMap K L (-c3.leadingCoeff) := by
  rw [s,inv_pow,map_neg,c3_leading]
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg,mul_comm,c3_root,neg_neg]

theorem value_formula (u : K[X]) :
    value c3 u = s^u.natDegree * AdjoinRoot.mk c3 u * (s^(2*u.natDegree))^2 := by
  rw [value,map_mul,AdjoinRoot.mk_C,map_pow,← show s^5 = AdjoinRoot.of c3 (-c3.leadingCoeff) from s_pow,← pow_mul,← pow_mul,
    mul_right_comm,← pow_add]
  congr 2
  omega

theorem value_support (u : K[X]) :
    value c3 u = ((normalizedSupport c3 u).eval (-1)) * (-1)^u.natDegree *
      (s^(2*u.natDegree))^2 := by
  rw [value_formula,support_eval,← inv_pow,inv_neg,neg_eq_neg_one_mul
    ((AdjoinRoot.root c3)⁻¹),mul_pow,← s]
  ring_nf
  simp [even_two]

/-- In particular this also works at the dyadic prime and at primes over seven. -/
theorem parity_away {u : K[X]} (hu : Represents c3 u) (P : HeightOneSpectrum O)
    (hP : (5:O) ∉ P.asIdeal) : Even (ambientFieldOrder P (value c3 u)) := by
  have h : Target c3 := Or.inl rfl
  obtain ⟨z,hz⟩ := support_dvd h hu
  have h1 : (1:O) ∉ P.asIdeal := fun h' => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h')
  have hs : Even (ambientFieldOrder P ((normalizedSupport c3 u).eval (-1))) := by
    have ht := support_eval_ambient_even 5 (by decide) 1 _ z (support_monic h u hu.1)
      (by simpa using hz) (-1) (by norm_num) (by simpa using support_ne h hu) P
      (by simpa using hP) (by simpa using h1)
    simpa using ht
  have hn := support_ne h hu
  have hm := pow_ne_zero u.natDegree (neg_ne_zero.mpr (one_ne_zero : (1:L) ≠ 0))
  rw [value_support,ambientFieldOrder_mul _ _ _ (mul_ne_zero hn hm)
    (pow_ne_zero _ (pow_ne_zero _ s_ne)),ambientFieldOrder_mul _ _ _ hn hm,
    ambientFieldOrder_pow_all,ambientFieldOrder_neg,ambientFieldOrder_pow_all]
  have he : ambientFieldOrder P (1:L) = 0 := by
    unfold ambientFieldOrder
    rw [map_one,FractionalIdeal.count_one]
  rw [he,mul_zero,add_zero]
  exact hs.add (by simp)

theorem parity_all {u : K[X]} (hu : Represents c3 u) (P : HeightOneSpectrum O) :
    Even (ambientFieldOrder P (value c3 u)) := by
  by_cases h : (5:O) ∈ P.asIdeal
  · exact parity_five (value_norm hu) P h
  · exact parity_away hu P h

end Fermat75.C3
end

/- Adapted from the local Anon16Fermat7p11 draft, Parts 7Arithmetic,
7Classes and 5Upper, with the relative degree and unit count for C₅,₃. -/
noncomputable section
namespace Fermat75.C3
open Polynomial hiding map_div
open NumberField NumberField.InfinitePlace IsDedekindDomain Descent
open scoped nonZeroDivisors



local instance globK : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance globIrr : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance globFin : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance globL : NumberField L := DotFaltMumford.supportRootNumberField c3

theorem real_places {p : K[X]} [Fact (Irreducible p)] [NumberField (AdjoinRoot p)]
    {a b : K} (ha : a ≠ 0) (hp : p = C a * X^5 - C b) :
    nrRealPlaces (AdjoinRoot p) = nrRealPlaces K := by
  classical
  let r : {φ : AdjoinRoot p →+* ℂ // ComplexEmbedding.IsReal φ} →
      {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} :=
    fun φ => ⟨φ.val.comp (AdjoinRoot.of p), φ.prop.comp _⟩
  rw [← card_real_embeddings, ← card_real_embeddings]
  refine Fintype.card_of_bijective (f := r) ?_
  constructor
  · intro φ ψ h
    have e : φ.val.comp (AdjoinRoot.of p) = ψ.val.comp (AdjoinRoot.of p) :=
      congrArg Subtype.val h
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext e
    have root (g : AdjoinRoot p →+* ℂ) :
        (g.comp (AdjoinRoot.of p)) a * g (AdjoinRoot.root p)^5 =
          (g.comp (AdjoinRoot.of p)) b := by
      have hz : AdjoinRoot.mk p (C a * X^5 - C b) = 0 := by rw [← hp, AdjoinRoot.mk_self]
      rw [map_sub, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        AdjoinRoot.mk_C, sub_eq_zero] at hz
      simpa only [RingHom.comp_apply, map_mul, map_pow] using congrArg g hz
    have he := root φ.val
    rw [e] at he
    have he' := mul_left_cancel₀ ((map_ne_zero_iff _ (RingHom.injective _)).mpr ha)
      (he.trans (root ψ.val).symm)
    rw [← φ.prop.coe_embedding_apply, ← ψ.prop.coe_embedding_apply] at he' ⊢
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at he'
    exact congrArg Complex.ofReal ((show Odd 5 by decide).pow_injective
      (Complex.ofReal_injective he'))
  · intro φ
    let g := φ.prop.embedding
    have power (x : ℝ) : ∃ y : ℝ, y^5 = x := by
      rcases le_total 0 x with h|h
      · exact ⟨_, Real.rpow_inv_natCast_pow h (by decide : (5:ℕ) ≠ 0)⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y^5 = -x :=
        ⟨_, Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) (by decide : (5:ℕ) ≠ 0)⟩
      exact ⟨-y, by rw [(show Odd 5 by decide).neg_pow, hy, neg_neg]⟩
    obtain ⟨y, hy⟩ := power (g b / g a)
    have hy' : p.eval₂ g y = 0 := by
      rw [hp, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C, hy,
        mul_div_cancel₀ _ (map_ne_zero_iff g g.injective |>.mpr ha), sub_self]
    let f := Complex.ofRealHom.comp (AdjoinRoot.lift g y hy')
    have hf : ComplexEmbedding.IsReal f := by
      apply ComplexEmbedding.isReal_iff.mpr
      refine DFunLike.ext _ _ fun x => ?_
      simp [f, ComplexEmbedding.conjugate_coe_eq]
    refine ⟨⟨f, hf⟩, Subtype.ext (DFunLike.ext _ _ fun x => ?_)⟩
    change ((AdjoinRoot.lift g y hy' (AdjoinRoot.of p x) : ℝ) : ℂ) = φ.val x
    rw [AdjoinRoot.lift_of]
    exact φ.prop.coe_embedding_apply x

theorem rank_difference : NumberField.Units.rank L = NumberField.Units.rank K + 6 := by
  have hu : uC ≠ 0 := left_ne_zero_of_mul (invC ▸ one_ne_zero :
      uC * (-2*t^2+t+2) ≠ 0)
  have hr : InfinitePlace.nrRealPlaces L = InfinitePlace.nrRealPlaces K :=
    real_places (a := 4*uC) (b := -1) (mul_ne_zero (by norm_num) hu)
      (by simp [c3,uC,add_comm])
  have hl := InfinitePlace.card_add_two_mul_card_eq_rank L
  have hk := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [absolute_degree] at hl
  rw [Fermat75.degree] at hk
  simp only [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/- Square classes of units. The coordinates use Dirichlet's theorem as in
bangbangcow's Anon16Fermat5p11.Part079, with uniqueness in both directions. -/
section
variable (F : Type) [Field F] [NumberField F]

abbrev USC := (𝓞 F)ˣ ⧸ (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
private abbrev Index := Fin (NumberField.Units.rank F)
private abbrev Codes := NumberField.Units.torsion F × (Index F → Fin 2)
private def unitProd (e : Index F → ℤ) : (𝓞 F)ˣ :=
  ∏ i, NumberField.Units.fundSystem F i ^ e i

private theorem prod_add_two (e z : Index F → ℤ) :
    unitProd F (fun i => e i + 2*z i) = unitProd F e * unitProd F z ^ 2 := by
  unfold unitProd
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_add, mul_comm (2 : ℤ), zpow_mul]
  norm_num

private def repr (c : Codes F) : (𝓞 F)ˣ :=
  c.1.val * unitProd F (fun i => ((c.2 i).val : ℤ))

private theorem codes_bijective (hod : Odd (Module.finrank ℚ F)) :
    Function.Bijective (fun c : Codes F => (↑(repr F c) : USC F)) := by
  constructor
  · intro c d h
    obtain ⟨u, hu⟩ := QuotientGroup.eq.mp h
    change u^2 = (repr F c)⁻¹ * repr F d at hu
    obtain ⟨⟨ζ,z⟩,hz,_⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
    change u = ζ.val * unitProd F z at hz
    have ht := NumberField.Units.pow_torsionOrder_eq_one F ζ.prop
    rw [NumberField.Units.torsionOrder_eq_two_of_odd_finrank hod] at ht
    let e : Index F → ℤ := fun i => (c.2 i).val
    have hd : repr F d = c.1.val * unitProd F (fun i => e i + 2*z i) := by
      rw [prod_add_two, ← mul_assoc]
      change repr F d = repr F c * unitProd F z ^ 2
      rw [hz, mul_pow, ht, one_mul] at hu
      rw [hu, mul_inv_cancel_left]
    have he := (NumberField.Units.exist_unique_eq_mul_prod F (repr F d)).unique
      (y₁ := (c.1, fun i => e i + 2*z i)) (y₂ := (d.1, fun i => ((d.2 i).val : ℤ))) hd rfl
    have hfst := congrArg Prod.fst he
    refine Prod.ext hfst (funext fun i => Fin.ext ?_)
    have hi : e i + 2 * z i = (d.2 i).val := congrFun (congrArg Prod.snd he) i
    unfold e at hi
    omega
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ u =>
      obtain ⟨⟨ζ,e⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
      let c : Codes F := (ζ, fun i => ⟨(e i % 2).toNat, by omega⟩)
      let z : Index F → ℤ := fun i => e i / 2
      have hu : u = repr F c * (unitProd F z)^2 := by
        change u = ζ.val * unitProd F e at he
        rw [he, repr, mul_assoc, ← prod_add_two]
        exact congrArg (ζ.val * ·) (congrArg (unitProd F) (funext fun i => by
          dsimp [c,z]; omega))
      refine ⟨c, QuotientGroup.eq.mpr ⟨unitProd F z, ?_⟩⟩
      rw [hu, inv_mul_cancel_left]
      rfl

theorem card_USC (hod : Odd (Module.finrank ℚ F)) :
    Nat.card (USC F) = 2 * 2 ^ NumberField.Units.rank F := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (codes_bijective F hod)), Nat.card_prod,
    Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact congrArg (· * 2 ^ NumberField.Units.rank F)
    (NumberField.Units.torsionOrder_eq_two_of_odd_finrank hod)

end

section
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def unitNorm : USC E →* USC F :=
  QuotientGroup.map _ _ (Units.map (NumberField.RingOfIntegers.norm F)) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map (NumberField.RingOfIntegers.norm F) u, (map_pow _ u 2).symm⟩)

omit [NumberField F] [NumberField E] in
theorem unitNorm_surjective (h : Module.finrank F E = 5) :
    Function.Surjective (unitNorm F E) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | _ u =>
    let v := Units.map (algebraMap (𝓞 F) (𝓞 E) : 𝓞 F →* 𝓞 E) u
    have hv : Units.map (NumberField.RingOfIntegers.norm F) v = u^5 := by
      apply Units.ext
      change NumberField.RingOfIntegers.norm F (algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F)) = _
      rw [NumberField.RingOfIntegers.norm_algebraMap, h, Units.val_pow_eq_pow_val]
    refine ⟨(↑v : USC E), ?_⟩
    change (↑(Units.map (NumberField.RingOfIntegers.norm F) v) : USC F) = ↑u
    rw [hv]
    symm
    apply QuotientGroup.eq.mpr
    refine ⟨u^2, ?_⟩
    change (u^2)^2 = u⁻¹ * u^5
    rw [← pow_mul, pow_succ' u 4, inv_mul_cancel_left]

theorem relative_card (h : Module.finrank F E = 5) (hf : Odd (Module.finrank ℚ F))
    (he : Odd (Module.finrank ℚ E))
    (hr : NumberField.Units.rank E = NumberField.Units.rank F + 6) :
    Nat.card (unitNorm F E).ker = 64 := by
  have H := (unitNorm F E).ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
    (unitNorm_surjective F E h)).toEquiv, card_USC F hf, card_USC E he,
    hr, pow_add, ← mul_assoc] at H
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) H).symm

end

theorem relative_unit_classes : Nat.card (unitNorm K L).ker = 64 :=
  relative_card K L relative_degree (by rw [Fermat75.degree]; decide)
    (by rw [absolute_degree]; decide) rank_difference

open FractionalIdeal (spanSingleton spanSingleton_ne_zero_iff spanSingleton_eq_spanSingleton isPrincipal_iff)
open scoped nonZeroDivisors

abbrev SC (A : Type) [CommGroup A] := A ⧸ (powMonoidHom 2 : A →* A).range

def push {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) : SC A →* SC B :=
  QuotientGroup.map _ _ f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_pow f x 2).symm⟩)

theorem push_mk {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (x : A) :
    push f (↑x) = ↑(f x) := rfl

theorem trivial_iff {A : Type} [CommGroup A] (x : A) :
    (↑x : SC A) = 1 ↔ ∃ y, y^2 = x := QuotientGroup.eq_one_iff x

section
variable (E : Type) [Field E]

abbrev incl := Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E)
abbrev fromUnit : USC E →* SC Eˣ := push (incl E)

theorem fromUnit_trivial (u : USC E) (hu : fromUnit E u = 1) : u = 1 := by
  induction u using QuotientGroup.induction_on with
  | _ u =>
    obtain ⟨v,hv⟩ := (trivial_iff (incl E u)).mp hu
    have hv' : (v : E)^2 = ((u : 𝓞 E) : E) := congrArg Units.val hv
    let a : 𝓞 E := ⟨v, IsIntegral.of_pow (by decide : 0 < 2) (hv' ▸ (u : 𝓞 E).prop)⟩
    have ha : a^2 = (u : 𝓞 E) := by
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow]
      exact hv'
    have hau : IsUnit a := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (ha ▸ u.isUnit)
    exact (trivial_iff u).mpr ⟨hau.unit, Units.ext ha⟩

variable [NumberField E]
abbrev FI := (FractionalIdeal (𝓞 E)⁰ E)ˣ
abbrev ClTwo := {c : ClassGroup (𝓞 E) // c^2 = 1}
abbrev principal : Eˣ →* FI E := toPrincipalIdeal (𝓞 E) E

theorem principal_trivial (I : FI E) :
    ClassGroup.mk E I = 1 ↔ ∃ z : Eˣ, principal E z = I := by
  rw [ClassGroup.mk_eq_one_iff, isPrincipal_iff]
  constructor
  · rintro ⟨z,hz⟩
    have hne : z ≠ 0 := spanSingleton_ne_zero_iff.mp (hz ▸ I.ne_zero)
    exact ⟨Units.mk0 z hne, Units.ext hz.symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z, coe_toPrincipalIdeal z⟩

theorem same_ideal (x y : Eˣ) (h : principal E x = principal E y) :
    ∃ u : (𝓞 E)ˣ, incl E u * y = x := by
  have he : spanSingleton (𝓞 E)⁰ (y:E) = spanSingleton (𝓞 E)⁰ (x:E) :=
    congrArg Units.val h.symm
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp he
  rw [Units.smul_def, Algebra.smul_def] at hu
  exact ⟨u, Units.ext hu⟩

theorem same_half (x y : Eˣ) (I J : FI E)
    (hx : I^2 = principal E x) (hy : J^2 = principal E y)
    (h : ClassGroup.mk E I = ClassGroup.mk E J) :
    ∃ u : USC E, fromUnit E u = (↑x : SC Eˣ) / ↑y := by
  obtain ⟨z,hz⟩ := (principal_trivial E (I / J)).mp (by rw [map_div, h, div_self'])
  have hp : principal E (x/y) = principal E (z^2) := by
    rw [map_div, map_pow, hz, div_pow, hx, hy]
  obtain ⟨u, hu⟩ := same_ideal E _ _ hp
  refine ⟨↑u, ?_⟩
  change (↑(incl E u) : SC Eˣ) = _
  rw [← QuotientGroup.mk_div, ← hu, QuotientGroup.mk_mul,
    (trivial_iff (z^2)).mpr ⟨z,rfl⟩, mul_one]

end

section
variable (F E : Type) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]

abbrev normSC : SC Eˣ →* SC Fˣ := push (Units.map (Algebra.norm F))

/-- Square classes with even valuations and square norm to the base. -/
def Global := {x : SC Eˣ // normSC F E x = 1 ∧ push (principal E) x = 1}

omit [NumberField F] in
theorem half_class (x : Global F E) :
    ∃ (z : Eˣ) (I : FI E), x.val = ↑z ∧ I^2 = principal E z ∧ (ClassGroup.mk E I)^2 = 1 := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective _ x.val
  have he : x.val = ↑z := hz.symm
  have hi := x.prop.2
  rw [he, push_mk] at hi
  obtain ⟨I,hI⟩ := (trivial_iff _).mp hi
  refine ⟨z,I,he,hI,?_⟩
  rw [← map_pow, hI]
  exact (principal_trivial E _).mpr ⟨z,rfl⟩

omit [NumberField F] [NumberField E] in
theorem norm_of_unit (u : USC E) :
    fromUnit F (unitNorm F E u) = normSC F E (fromUnit E u) := by
  induction u using QuotientGroup.induction_on with
  | _ u => rfl

omit [NumberField F] in
theorem global_embedding : Nonempty (Global F E ↪ ClTwo E × (unitNorm F E).ker) := by
  classical
  choose z I hz hI hc using half_class F E
  let c : Global F E → ClTwo E := fun x => ⟨ClassGroup.mk E (I x), hc x⟩
  have b : ∀ t : Set.range c, ∃ x, c x = t.val := fun t => t.prop
  choose a ha using b
  let idx (x : Global F E) : Set.range c := ⟨c x,x,rfl⟩
  have fiber (x : Global F E) :
      ∃ u : (unitNorm F E).ker, fromUnit E u.val = x.val / (a (idx x)).val := by
    let y := a (idx x)
    have he : c y = c x := ha (idx x)
    obtain ⟨v,hv⟩ := same_half E _ _ _ _ (hI x) (hI y) (congrArg Subtype.val he.symm)
    rw [← hz x, ← hz y] at hv
    have hv' : unitNorm F E v = 1 := by
      apply fromUnit_trivial
      rw [norm_of_unit, hv, map_div, x.prop.1, y.prop.1, div_one]
    exact ⟨⟨v,hv'⟩, hv⟩
  choose u hu using fiber
  refine ⟨⟨fun x => (c x, u x), ?_⟩⟩
  intro x y h
  obtain ⟨h₁,h₂⟩ : c x = c y ∧ u x = u y := Prod.mk.inj h
  have he := hu x
  rw [h₂, hu y, show idx x = idx y from Subtype.ext h₁] at he
  exact Subtype.ext (div_left_inj.mp he.symm)

end

theorem finite_global : Finite (Global K L) := by
  have : Finite (unitNorm K L).ker := Nat.finite_of_card_ne_zero
    (by rw [relative_unit_classes]; decide)
  obtain ⟨e⟩ := global_embedding K L
  exact Finite.of_injective e e.injective

theorem global_bound : Nat.card (Global K L) ≤ Nat.card (ClTwo L) * 64 := by
  have : Finite (unitNorm K L).ker := Nat.finite_of_card_ne_zero
    (by rw [relative_unit_classes]; decide)
  obtain ⟨e⟩ := global_embedding K L
  have h := Nat.card_le_card_of_injective e e.injective
  rwa [Nat.card_prod, relative_unit_classes] at h

open FractionalIdeal
theorem ideal_square {R E : Type} [CommRing R] [IsDedekindDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E] {I : FractionalIdeal R⁰ E} (hi : I ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, (2 : ℤ) ∣ count E v I) :
    ∃ J : FractionalIdeal R⁰ E, J ^ 2 = I := by
  classical
  have hf := Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I)
  refine ⟨∏ v ∈ hf.toFinset, (v.asIdeal : FractionalIdeal R⁰ E) ^ (count E v I / 2), ?_⟩
  refine Eq.trans ?_ (finprod_heightOneSpectrum_factorization' E hi)
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := hf.toFinset), ← Finset.prod_pow]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [← zpow_natCast, ← zpow_mul]
    exact congrArg ((v.asIdeal : FractionalIdeal R⁰ E) ^ ·) (Int.ediv_mul_cancel (h v))
  · intro v hv
    exact hf.mem_toFinset.mpr (fun he => hv (by simp only [he, zpow_zero]))



def rep {u : K[X]} (hu : Represents c3 u) : Lˣ := Units.mk0 (value c3 u) (value_ne hu)

theorem global_conditions {u : K[X]} (hu : Represents c3 u) :
    normSC K L (↑(rep hu)) = 1 ∧ push (principal L) (↑(rep hu)) = 1 := by
  have hx := value_ne hu
  constructor
  · change (↑(Units.map (Algebra.norm K) (rep hu)) : SC Kˣ) = 1
    apply (trivial_iff _).mpr
    obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp (value_norm hu)
    have hb0 : b ≠ 0 := by
      intro e
      exact (Algebra.norm_ne_zero_iff.mpr hx) (by rw [hb,e]; norm_num)
    exact ⟨Units.mk0 b hb0, Units.ext hb.symm⟩
  · rw [push_mk,trivial_iff]
    let I := FractionalIdeal.spanSingleton O⁰ (value c3 u)
    have hn : I ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
    obtain ⟨J,hJ⟩ := ideal_square hn (fun v => even_iff_two_dvd.mp (parity_all hu v))
    have hj : J ≠ 0 := by
      intro hj
      rw [hj,zero_pow (by decide : 2 ≠ 0)] at hJ
      exact hn hJ.symm
    exact ⟨Units.mk0 J hj,Units.ext hJ⟩

def entry {u : K[X]} (hu : Represents c3 u) : Global K L :=
  ⟨↑(rep hu),global_conditions hu⟩

theorem same_of_equal {u v : K[X]} (hu : Represents c3 u) (hv : Represents c3 v)
    (he : entry hu = entry hv) : Same c3 u v := by
  have hm : (↑(rep hv) : SC Lˣ) = ↑(rep hu) := congrArg Subtype.val he.symm
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp hm
  have h : rep hu = rep hv * z^2 := by
    rw [show z^2 = (rep hv)⁻¹ * rep hu from hz,mul_inv_cancel_left]
  exact ⟨z.val,congrArg Units.val h⟩

end Fermat75.C3
end
