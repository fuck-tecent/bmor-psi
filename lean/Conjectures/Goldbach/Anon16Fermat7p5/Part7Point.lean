import Conjectures.Goldbach.Anon16Fermat7p5.Part4Descent

noncomputable section
namespace Fermat75
open Polynomial

namespace DescentD4
open Descent Descent.DotFaltMumford NumberField IsDedekindDomain
open scoped nonZeroDivisors

abbrev L := AdjoinRoot d4
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : NumberField K := supportRootNumberField Fermat75.f
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := supportRootNumberField d4

abbrev O := 𝓞 L

theorem target : Target d4 := .inr (.inr rfl)

theorem relative_degree : Module.finrank K L = 5 :=
  (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim d4_irreducible.ne_zero).trans (quintic target))

theorem absolute_degree : Module.finrank ℚ L = 15 := by
  rw [← Module.finrank_mul_finrank ℚ K L,relative_degree,Fermat75.degree]

/- Resultant calculations adapted from the local Anon16Fermat7p11.Part7Norm,
following bangbangcow, Anon16Fermat5p11.Part010. -/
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

theorem value_ne {u : K[X]} (hu : Represents d4 u) : value d4 u ≠ 0 := by
  rw [value,map_mul,AdjoinRoot.mk_C]
  exact mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr
    (pow_ne_zero _ (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr d4_irreducible.ne_zero))))
    (mt AdjoinRoot.mk_eq_zero.mp (d4_irreducible.coprime_iff_not_dvd.mp hu.2.2.1.symm))

theorem norm_square {u : K[X]} (hu : Represents d4 u) :
    IsSquare (Algebra.norm K (value d4 u)) := by
  obtain ⟨hm,_,_,z,hz⟩ := hu
  have hn : d4.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr d4_irreducible.ne_zero
  rw [value,map_mul,AdjoinRoot.mk_C,show AdjoinRoot.of d4 = algebraMap K L from rfl,map_mul,Algebra.norm_algebraMap,relative_degree,
    norm_resultant d4_irreducible.ne_zero u le_rfl,resultant_comm d4 u,
    resultant_square hm hz,quintic target]
  refine (isSquare_iff_exists_sq _).mpr ⟨(d4.leadingCoeff^u.natDegree)^2 * resultant u z, ?_⟩
  rw [neg_pow,inv_pow, mul_comm 5 u.natDegree,pow_mul]
  have hne := pow_ne_zero u.natDegree hn
  field_simp
  ring_nf
  rw [mul_comm u.natDegree 10,pow_mul,show (-1:K)^10 = 1 by norm_num,one_pow,mul_one]

theorem root_eq : algebraMap K L (4*uD) * AdjoinRoot.root d4 ^ 5 = 1 := by
  have h : AdjoinRoot.mk d4 (1-C (4*uD)*X^5) = 0 := AdjoinRoot.mk_self
  rw [map_sub,map_one,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  exact (sub_eq_zero.mp h).symm

theorem leading : d4.leadingCoeff = -(4*uD) := by
  have hn : 4*uD ≠ 0 := by
    intro e
    have h := root_eq
    rw [e,map_zero,zero_mul] at h
    exact zero_ne_one h
  change (1 - C (4*uD) * X^5).leadingCoeff = _
  rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree
    (by rw [natDegree_one,natDegree_C_mul hn,natDegree_X_pow]; decide)),
    leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]

/-- Clear the factor contributed by the nonmonic model. -/
theorem value_support (u : K[X]) :
    value d4 u = (normalizedSupport d4 u).eval (-1) *
      ((-1:L)^u.natDegree * ((AdjoinRoot.root d4)⁻¹ ^ (2*u.natDegree))^2) := by

  have hi : AdjoinRoot.of d4 (4*uD) = (AdjoinRoot.root d4)⁻¹ ^ 5 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left root_eq
  rw [value,leading,neg_neg,map_mul,AdjoinRoot.mk_C,map_pow,hi,support_eval,
    neg_pow,mul_inv,← inv_pow (-1:L),← inv_pow (AdjoinRoot.root d4),inv_neg,inv_one,
    pow_mul,pow_right_comm _ 5 u.natDegree,pow_right_comm _ 2 u.natDegree]
  have hs : ((-1:L)^u.natDegree)^2 = 1 := by rw [pow_right_comm,neg_one_sq,one_pow]
  linear_combination -((AdjoinRoot.root d4)⁻¹ ^ u.natDegree)^5 * AdjoinRoot.mk d4 u * hs

theorem parity_good {u : K[X]} (hu : Represents d4 u)
    (P : HeightOneSpectrum O) (hp : (5:O) ∉ P.asIdeal) :
    Even (ambientFieldOrder P (value d4 u)) := by
  obtain ⟨z,hz⟩ := support_dvd target hu
  have h1 : (1:O) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have ht := support_eval_ambient_even 5 (by decide) 1 _ z (support_monic target u hu.1)
    (by simpa using hz) (-1) (by norm_num) (by simpa using support_ne target hu) P
    (by simpa using hp) (by simpa using h1)
  have hh : Even (ambientFieldOrder P ((normalizedSupport d4 u).eval (-1))) := by
    simpa using ht
  have hr := (transport_shape target).1
  have hs := pow_ne_zero u.natDegree (neg_ne_zero.mpr (one_ne_zero : (1:L) ≠ 0))
  have hn := pow_ne_zero 2 (pow_ne_zero (2*u.natDegree) (inv_ne_zero hr))
  have he : ambientFieldOrder P (1:L) = 0 := by
    simpa using ambientFieldOrder_pow_all P (1:L) 0
  rw [value_support,ambientFieldOrder_mul P _ _ (support_ne target hu) (mul_ne_zero hs hn),
    ambientFieldOrder_mul P _ _ hs hn,ambientFieldOrder_pow_all,
    ambientFieldOrder_neg,he,mul_zero,zero_add,ambientFieldOrder_pow_all,Nat.cast_ofNat]
  exact hh.add (even_two_mul _)
/- The wild place. Adapted from the local 7p11 Part5Valuation and Part5Wild,
following bangbangcow, Anon16Fermat5p11.Part091. -/
def T : O := ⟨algebraMap K L t,t_int.map (IsScalarTower.toAlgHom ℤ K L)⟩

theorem cubic_T : T^3 + T^2 - 2*T - 1 = 0 := by
  apply NumberField.RingOfIntegers.ext
  have h := congrArg (algebraMap K L) cubic
  simp only [map_sub,map_mul,map_add,map_pow,map_zero,map_one,map_ofNat] at h
  simp only [map_sub,map_mul,map_add,map_pow,map_zero,map_one,map_ofNat]
  exact h

def W (x : O) := 4*(20*x^2+11*x-45)

theorem integral_root : ∃ s : O, s^5 = W T := by
  have hw : (W T : L) = algebraMap K L (4*uD) := by
    simp only [W,uD,map_sub,map_add,map_mul,map_pow,map_ofNat]
    rfl
  have h : (AdjoinRoot.root d4)⁻¹ ^ 5 = (W T : L) := by
    rw [hw,inv_pow]
    exact (eq_inv_of_mul_eq_one_left root_eq).symm
  have hi : IsIntegral ℤ (AdjoinRoot.root d4)⁻¹ := IsIntegral.of_pow (by decide : 0 < 5) (by
    rw [h]
    exact (W T).prop)
  let z : O := ⟨_,hi⟩
  refine ⟨z,RingOfIntegers.ext ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap,map_pow]
  exact h

theorem ramified_five (v : HeightOneSpectrum O) (h : (5:O) ∈ v.asIdeal) :
    v.asIdeal^5 ∣ Ideal.span {(5:O)} := by
  obtain ⟨s,hs⟩ := integral_root
  let x := T
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  let b := x^2+x-1
  let c := 15*x^2+7*x-36
  have he : W x - b^5 = 5*c := by
    unfold W b c
    linear_combination (-x^7-4*x^6-3*x^5+4*x^4+x^3-7*x^2-2*x-1)*hx
  have hc : c ∉ v.asIdeal := by
    intro hm
    let d := -4*x^2-2*x+9
    have h1 : c*(-2*x^2+2*x) - 5*d = 1 := by
      unfold c d
      linear_combination (46-30*x)*hx
    have h2 := v.asIdeal.sub_mem (v.asIdeal.mul_mem_right (-2*x^2+2*x) hm)
      (v.asIdeal.mul_mem_right d h)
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

private theorem cubic_residue {F : Type} [Field F] {p : ℕ} (hp : p = 5)
    (x : F) (h : x^3+x^2-2*x-1 = 0) (hq : (p:F) = 0) (hx : x^(p^2) = x) : False := by
  rw [sq,pow_mul] at hx
  subst p
  norm_num at hq
  have hy : x^5 = x^2-2 := by
    linear_combination (x^2-x+3)*h + (-x^2+x+1)*hq
  rw [hy] at hx
  have he : -x^2-x+1 = x := by
    linear_combination hx -
      (x^7-x^6-7*x^5+6*x^4+19*x^3-14*x^2-22*x+13)*h - (2*x^2+x-4)*hq
  apply one_ne_zero (α := F)
  linear_combination (2*x^2+x-1)*he + (2*x+3)*h + (x+1)*hq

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
  apply cubic_residue hp (r T)
  · simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg r cubic_T
  · simpa only [map_natCast] using (show r (p:O) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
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
  have hpr : p.Prime := by subst p; decide
  have hmax := v.isPrime.isMaximal v.ne_bot
  obtain ⟨k,hk,_,he⟩ := norm_power hmax hpr hv
  have hd : v.asIdeal^5 ∣ Ideal.span {(p:O)} := by
    subst p; simpa using ramified_five v (by simpa using hv)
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

theorem parity_all {u : K[X]} (hu : Represents d4 u) (v : HeightOneSpectrum O) :
    Even (ambientFieldOrder v (value d4 u)) := by
  by_cases h : (5:O) ∈ v.asIdeal
  · have hn : IsSquare (Algebra.norm ℚ (value d4 u)) := by
      rw [← Algebra.norm_norm (S := K)]
      exact (norm_square hu).map (Algebra.norm ℚ)
    obtain ⟨hp,hk⟩ := unique_above v (p := 5) rfl (by simpa using h)
    obtain ⟨z,hz⟩ := unique_odd_even (by decide : Nat.Prime 5) v hp hk (by decide) hn
    have h0 : z ≠ 0 := by
      intro e
      rw [e,map_zero,zero_pow (by decide : 2 ≠ 0)] at hz
      exact ((v.valuation L).ne_zero_iff.mpr (value_ne hu)) hz
    rw [← map_pow,valuation_eq_exp_neg_ambientFieldOrder v _ (value_ne hu),
      valuation_eq_exp_neg_ambientFieldOrder v _ (pow_ne_zero _ h0),
      WithZero.exp_inj,neg_inj,ambientFieldOrder_pow_all,Nat.cast_ofNat] at hz
    rw [hz]
    exact even_two_mul _
  exact parity_good hu v h

theorem generator_represents : Represents d4 (X - 1) := by
  refine ⟨by monicity!,by compute_degree!,?_,C (-(6*t^2+4*t-13)),?_⟩
  · apply IsCoprime.symm
    apply d4_irreducible.coprime_iff_not_dvd.mpr
    intro hd
    have h := natDegree_le_of_dvd hd (show (X - 1 : K[X]) ≠ 0 from (by monicity! : (X - 1 : K[X]).Monic).ne_zero)
    rw [quintic target,show (X - 1 : K[X]).natDegree = 1 by compute_degree!] at h
    omega
  · rw [← C_1,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow,eval_C,(eval_d4 ..).mp knownD4,sub_self]

theorem generator_value :
    value d4 (X - 1) = (1 - (AdjoinRoot.root d4)⁻¹) * ((AdjoinRoot.root d4)⁻¹ ^ 2)^2 := by
  have hr := (transport_shape target).1
  have hi : AdjoinRoot.of d4 (4*uD) = (AdjoinRoot.root d4)⁻¹ ^ 5 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left root_eq
  rw [value,show (X - 1 : K[X]).natDegree = 1 by compute_degree!,leading,neg_neg,pow_one,map_mul,AdjoinRoot.mk_C,hi,
    map_sub,AdjoinRoot.mk_X,map_one]
  field_simp

theorem twoClasses_of_generator
    (h : ∀ u, Represents d4 u → Same d4 u 1 ∨ Same d4 u (X-1)) : TwoClasses d4 := by
  intro u v hu hv
  rcases h u hu with h1|⟨a,ha⟩
  · exact .inl h1
  rcases h v hv with h1|⟨b,hb⟩
  · exact .inr (.inl h1)
  have hn : b ≠ 0 := by
    intro e
    exact value_ne hv (by simp [hb,e])
  exact .inr (.inr ⟨a/b,by rw [ha,hb,div_pow];field_simp⟩)

end DescentD4
end Fermat75
end

/- Unit and ideal counts adapted from the local Anon16Fermat7p11
Part7Arithmetic, Part7Classes, Part7QDescent and Part9DGlobal. -/
noncomputable section
namespace Fermat75.DescentD4
open NumberField NumberField.InfinitePlace IsDedekindDomain
open Polynomial hiding map_div
open Descent Descent.DotFaltMumford

local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : NumberField K := supportRootNumberField Fermat75.f
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := supportRootNumberField d4

/- For a degree five binomial over the cubic base, restriction is a
bijection on real embeddings. This also applies to the other two models. -/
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
  have hn : 4*uD ≠ 0 := by
    intro h
    have he := root_eq
    rw [h,map_zero,zero_mul] at he
    exact zero_ne_one he
  have hr : nrRealPlaces L = nrRealPlaces K :=
    real_places (a := -(4*uD)) (b := -1) (neg_ne_zero.mpr hn)
      (by simp [d4,uD,sub_eq_add_neg,add_comm])
  have hl := card_add_two_mul_card_eq_rank L
  have hk := card_add_two_mul_card_eq_rank K
  rw [absolute_degree] at hl
  rw [Fermat75.degree] at hk
  simp only [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/- Square classes of units. The coordinates use Dirichlet's theorem as in
bangbangcow's Anon16Fermat5p5.Part079, with uniqueness in both directions. -/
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

theorem fractional_ideal_isSquare_of_even (R F : Type*) [Field F] [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
    (I : (FractionalIdeal R⁰ F)ˣ)
    (hEven : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
      Even (FractionalIdeal.count F v I.val)) :
    ∃ J : (FractionalIdeal R⁰ F)ˣ, I = J ^ 2 := by
  classical
  let f (v : IsDedekindDomain.HeightOneSpectrum R) : FractionalIdeal R⁰ F :=
    (v.asIdeal : FractionalIdeal R⁰ F) ^
      ((FractionalIdeal.count F v I.val) / 2)
  have hn (v : IsDedekindDomain.HeightOneSpectrum R) : f v ≠ 0 :=
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  have hf : Function.HasFiniteMulSupport f := by
    change {v | ¬ f v = 1}.Finite
    rw [← Filter.eventually_cofinite]
    filter_upwards [FractionalIdeal.finite_factors I.val] with v hv
    simp [f, hv]
  let J := Units.mk0 (∏ᶠ v, f v) (finprod_ne_zero hn)
  refine ⟨J, Units.ext ?_⟩
  change I.val = (∏ᶠ v, f v) ^ 2
  rw [finprod_pow hf, ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F I.ne_zero]
  refine finprod_congr (fun v => ?_)
  dsimp [f]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  obtain ⟨k, hk⟩ := hEven v
  omega

section
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E] [Module.Finite F E]
omit [NumberField E] in
theorem square_norm (x : Eˣ) (hx : IsSquare (Algebra.norm F (x : E))) :
    normSC F E (↑x) = 1 := by
  obtain ⟨a,ha⟩ := hx.exists_sq _
  have hn : a ≠ 0 := by
    intro h
    exact (Algebra.norm_ne_zero_iff.mpr x.ne_zero : Algebra.norm F (x:E) ≠ 0)
      (by rw [ha,h]; simp)
  exact (trivial_iff _).mpr ⟨Units.mk0 a hn, Units.ext ha.symm⟩

end

def globalValue {u : K[X]} (hu : Represents d4 u) : Global K L :=
  ⟨↑(Units.mk0 (value d4 u) (value_ne hu)),square_norm _ (norm_square hu),by
    rw [push_mk,trivial_iff]
    obtain ⟨I,hI⟩ := fractional_ideal_isSquare_of_even O L
      (principal L (Units.mk0 (value d4 u) (value_ne hu))) (parity_all hu)
    exact ⟨I,hI.symm⟩⟩

theorem same_of_eq {u v : K[X]} {hu : Represents d4 u} {hv : Represents d4 v}
    (he : globalValue hu = globalValue hv) : Same d4 u v := by
  let a := Units.mk0 (value d4 u) (value_ne hu)
  let b := Units.mk0 (value d4 v) (value_ne hv)
  have h : (↑b : SC Lˣ) = ↑a := congrArg Subtype.val he.symm
  obtain ⟨w,hw⟩ := QuotientGroup.eq.mp h
  have h' : a = b * w^2 := by rw [show w^2 = b⁻¹*a from hw,mul_inv_cancel_left]
  exact ⟨w.val,congrArg Units.val h'⟩

end Fermat75.DescentD4
end

/- The simple root lifting and square reduction follow
Ogp14FirstUnion13.Part2Rank, adapted to a tower. -/
noncomputable section
namespace Fermat75.DescentD4
open Polynomial
open Descent hiding norm_mul

local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private theorem reduces_zero (z : ℤ_[29]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private theorem simple (g : Polynomial ℤ_[29]) (a : ℤ_[29])
    (h : PadicInt.toZMod (g.aeval a) = 0)
    (hd : PadicInt.toZMod (g.derivative.aeval a) ≠ 0) :
    ∃ z : ℤ_[29], g.aeval z = 0 ∧ PadicInt.toZMod z = PadicInt.toZMod a := by
  have h1 : ‖g.derivative.aeval a‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (reduces_zero _).mpr hd))
  have h2 : ‖g.aeval a‖ < ‖g.derivative.aeval a‖^2 := by
    rw [h1,one_pow,← reduces_zero]; exact h
  obtain ⟨z,hz,hm,_⟩ := hensels_lemma h2
  rw [h1,← reduces_zero,map_sub,sub_eq_zero] at hm
  exact ⟨z,hz,hm⟩

private theorem first_lift : ∃ i : K →+* ℚ_[29], ∃ a : ℤ_[29],
    i t = a ∧ PadicInt.toZMod a = 3 := by
  let g : Polynomial ℤ_[29] := X^3+X^2-2*X-1
  obtain ⟨a,ha,hr⟩ := simple g 3
    (by simp [g,map_ofNat]; decide)
    (by simp [g,map_ofNat,derivative_pow,derivative_mul]; decide)
  have ht : (a:ℚ_[29])^3+(a:ℚ_[29])^2-2*(a:ℚ_[29])-1 = 0 := by
    have h := congrArg (algebraMap ℤ_[29] ℚ_[29]) ha
    simp [g] at h
    exact h
  have hf : f.eval₂ (algebraMap ℚ ℚ_[29]) (2-(a:ℚ_[29])) = 0 := by
    rw [f_rat]
    simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_X,eval₂_pow]
    linear_combination -ht
  refine ⟨AdjoinRoot.lift _ _ hf,a,?_,by simpa [map_ofNat] using hr⟩
  rw [t,map_sub,map_ofNat,AdjoinRoot.lift_root,sub_sub_cancel]

theorem place29 : ∃ i : L →+* ℚ_[29], ∃ b : ℤ_[29],
    i (AdjoinRoot.root d4)⁻¹ = b ∧ PadicInt.toZMod b = 9 := by
  obtain ⟨i,a,ha,hr⟩ := first_lift
  let g : Polynomial ℤ_[29] := X^5-C (4*(20*a^2+11*a-45))
  obtain ⟨b,hb,hs⟩ := simple g 9
    (by simp [g,map_ofNat,hr]; decide)
    (by simp [g,map_ofNat,derivative_pow]; decide)
  have ht : (b:ℚ_[29])^5 = 4*(20*(a:ℚ_[29])^2+11*(a:ℚ_[29])-45) := by
    have h := congrArg (algebraMap ℤ_[29] ℚ_[29]) hb
    simp [g,map_ofNat,sub_eq_zero] at h
    exact h
  have hn : (b:ℚ_[29]) ≠ 0 := by
    rw [PadicInt.coe_ne_zero]
    intro e
    rw [e,map_zero,map_ofNat] at hs
    exact (by decide : (0:ZMod 29) ≠ 9) hs
  have hf : d4.eval₂ i (b:ℚ_[29])⁻¹ = 0 := by
    rw [d4,eval₂_sub,eval₂_one,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    simp only [map_mul,map_sub,
      map_add,map_pow,map_ofNat,ha,← ht,inv_pow,mul_inv_cancel₀ (pow_ne_zero 5 hn),sub_self]
  refine ⟨AdjoinRoot.lift _ _ hf,b,?_,by simpa [map_ofNat] using hs⟩
  rw [map_inv₀,AdjoinRoot.lift_root,inv_inv]

theorem nonsquare : ¬ IsSquare (1 - (AdjoinRoot.root d4)⁻¹) := by
  intro h
  obtain ⟨i,b,hb,hr⟩ := place29
  have hh := h.map i
  rw [map_sub,map_one,hb] at hh
  have hz : IsSquare ((1-b:ℤ_[29]) : ℚ_[29]) := by simpa using hh
  obtain ⟨a, ha⟩ := hz
  have hnorm : ‖a‖ ≤ 1 := by
    have h : ‖((1-b:ℤ_[29]) : ℚ_[29])‖ ≤ 1 := (1-b:ℤ_[29]).2
    rw [ha,norm_mul] at h
    nlinarith
  have he : IsSquare (1-b) := ⟨⟨a,hnorm⟩,Subtype.ext ha⟩
  have hx := he.map PadicInt.toZMod
  rw [map_sub,map_one,hr] at hx
  obtain ⟨x,hx⟩ := hx
  exact (by decide : ∀ x : ZMod 29, 1-9 ≠ x*x) x hx

theorem generator_nontrivial : ¬ Same d4 (X-1) 1 := by
  rintro ⟨w,hw⟩
  have hr := (transport_shape target).1
  rw [generator_value,show value d4 1 = 1 by simp [value],one_mul] at hw
  apply nonsquare
  refine (isSquare_iff_exists_sq _).mpr ⟨w / ((AdjoinRoot.root d4)⁻¹ ^ 2),?_⟩
  rw [div_pow,← hw,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hr)))]

end Fermat75.DescentD4
end
