import Conjectures.Goldbach.Anon16Fermat7p5.Part7Point

/- Adapted from the local 7p11 Part7QBase, Part7QIdeal, Part9IDiscr and
Part9JClass. The derivative estimate follows bangbangcow's
Anon16Fermat5p11.Part086. -/
noncomputable section
namespace Fermat75.DescentD4
open NumberField IsDedekindDomain Polynomial
open Descent Descent.DotFaltMumford
open scoped nonZeroDivisors

local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : NumberField K := supportRootNumberField Fermat75.f
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := supportRootNumberField d4

theorem unit_ne : uD ≠ 0 :=
  left_ne_zero_of_mul (invD ▸ one_ne_zero : uD * (t^2-4*t-2) ≠ 0)

theorem discr_base_le : (NumberField.discr K).natAbs ≤ 49 := by
  let E := CyclotomicField 7 ℚ
  have hL := CyclotomicField.isCyclotomicExtension 7 ℚ
  rw [Subsingleton.elim (CyclotomicField.algebra 7 ℚ)
    (DivisionRing.toRatAlgebra (R := CyclotomicField 7 ℚ))] at hL
  let z := IsCyclotomicExtension.zeta 7 ℚ E
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz : IsPrimitiveRoot z 7 := IsCyclotomicExtension.zeta_spec 7 ℚ E
  have hφ := IsPrimitiveRoot.isRoot_cyclotomic (by decide : 0 < 7) hz
  rw [cyclotomic_prime, IsRoot.def] at hφ
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,eval_add,eval_pow,
    eval_X,eval_one,zero_add,pow_zero] at hφ
  have hr : f.eval₂ (algebraMap ℚ E) (2-(z+z⁻¹)) = 0 := by
    rw [f_rat]
    simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_X,eval₂_pow,eval₂_ofNat]
    have hn := hz.ne_zero (by decide)
    field_simp
    linear_combination -hφ
  let : Algebra K E := (AdjoinRoot.lift (algebraMap ℚ E) _ hr).toAlgebra
  have hdim := Module.finrank_mul_finrank ℚ K E
  rw [Fermat75.degree,IsCyclotomicExtension.finrank (n := 7) E
    (cyclotomic.irreducible_rat (by norm_num)),Nat.totient_prime (by decide : Nat.Prime 7)] at hdim
  have h2 : Module.finrank K E = 2 := by omega
  have hd := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E)
  rw [IsCyclotomicExtension.Rat.discr_prime 7 E,h2] at hd
  have hdv : (NumberField.discr K).natAbs ^ 2 ∣ 7^5 := ⟨_, by rw [mul_comm]; exact hd⟩
  obtain ⟨n,hn,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hdv)
  rw [h] at hdv ⊢
  interval_cases n <;> first | decide | exact absurd hdv (by decide)

def η : 𝓞 K := ⟨uD, (((isIntegral_natCast 20).mul (t_int.pow 2)).add
    ((isIntegral_natCast 11).mul t_int)).sub (isIntegral_natCast 45)⟩

theorem η_unit : IsUnit η := by
  let z : 𝓞 K := ⟨t^2-4*t-2, ((t_int.pow 2).sub
    ((isIntegral_natCast 4).mul t_int)).sub (isIntegral_natCast 2)⟩
  apply IsUnit.of_mul_eq_one z
  apply RingOfIntegers.ext
  exact invD

def α : L := 2 * algebraMap K L uD * AdjoinRoot.root d4 ^ 2

theorem α_sq : α^2 * AdjoinRoot.root d4 = algebraMap K L uD := by
  have h := root_eq
  rw [map_mul,map_ofNat] at h
  unfold α
  linear_combination algebraMap K L uD * h

theorem α_pow : α^5 = algebraMap (𝓞 K) L (2*η^3) := by
  let u := algebraMap K L uD
  let r := AdjoinRoot.root d4
  have hu : algebraMap (𝓞 K) L η = u := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K L]
    rfl
  rw [map_mul,map_pow,map_ofNat,hu]
  calc
    α^5 = (α^2*r)^2 * (2*u) := by unfold α r u; ring
    _ = 2*u^3 := by rw [show α^2*r = u from α_sq]; ring

def β : O := ⟨α, IsIntegral.of_pow (by decide : 0 < 5) (by
  rw [α_pow,IsScalarTower.algebraMap_apply (𝓞 K) O L]
  exact RingOfIntegers.isIntegral_coe _)⟩

theorem β_pow : β^5 = algebraMap (𝓞 K) O (2*η^3) := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,map_pow,
    RingOfIntegers.coe_eq_algebraMap,← IsScalarTower.algebraMap_apply]
  exact α_pow

theorem primitive_generator : Algebra.adjoin K {algebraMap O L β} = ⊤ := by
  let S := Algebra.adjoin K {α}
  have hα : α ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hu : algebraMap K L uD ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr unit_ne
  have hr : AdjoinRoot.root d4 = algebraMap K L ((2*uD^2)⁻¹) * α^3 := by
    rw [map_inv₀,map_mul,map_ofNat,map_pow]
    have h0 : 2*(algebraMap K L uD)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hu)
    have ha : α ≠ 0 := by
      intro e
      apply hu
      rw [← α_sq,e]
      simp
    apply mul_left_cancel₀ h0
    rw [mul_inv_cancel_left₀ h0]
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [← mul_assoc, mul_comm (α^2), mul_assoc, α_sq]
    have h := α_pow
    rw [map_mul,map_ofNat,map_pow,IsScalarTower.algebraMap_apply (𝓞 K) K L η] at h
    change α^5 = 2*(algebraMap K L uD)^3 at h
    linear_combination -h
  apply top_unique
  apply le_trans (AdjoinRoot.adjoinRoot_eq_top (f := d4)).ge
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff.mp hx,hr]
  exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hα 3)

theorem different_mem : 5*β^4 ∈ differentIdeal (𝓞 K) O := by
  let g : (𝓞 K)[X] := X^5-C (2*η^3)
  have hg : aeval β g = 0 := by
    unfold g
    rw [map_sub,map_pow,aeval_X,aeval_C,β_pow,sub_self]
  have hd : aeval β (derivative g) ∈ differentIdeal (𝓞 K) O := by
    have h := aeval_derivative_mem_differentIdeal (𝓞 K) K L β primitive_generator
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral β) hg
    rw [hq,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
    exact Ideal.mul_mem_right _ _ h
  unfold g at hd
  rw [map_sub,derivative_X_pow,derivative_C,map_sub,map_zero,sub_zero,map_mul,aeval_C,
    map_natCast,map_pow,aeval_X] at hd
  exact hd

theorem norm_generator : (Algebra.norm ℤ β).natAbs = 2^3 := by
  have hu := (η_unit.pow 3).map (algebraMap (𝓞 K) O)
  have he : Ideal.absNorm (Ideal.span {β}^5) = 2^15 := by
    rw [Ideal.span_singleton_pow,β_pow,map_mul,map_ofNat,
      ← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr hu,Ideal.mul_top]
    simpa [RingOfIntegers.rank,absolute_degree] using (Ideal.absNorm_span_natCast (S := O) 2)
  rw [map_pow,Ideal.absNorm_span_singleton] at he
  exact Nat.pow_left_injective (by decide : 5 ≠ 0) (he.trans (by decide))

theorem discriminant_bound : (NumberField.discr L).natAbs ≤ 5^15*2^12*7^10 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different_mem)
  rw [Ideal.absNorm_span_singleton,map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,
    norm_generator, show (5:O) = ((5:ℕ):O) by norm_num,Algebra.norm_natCast,
    RingOfIntegers.rank,absolute_degree,Int.natAbs_pow,Int.natAbs_natCast] at h
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L O,relative_degree]
  exact (Nat.mul_le_mul (Nat.le_of_dvd (by decide) h)
    (Nat.pow_le_pow_left discr_base_le 5)).trans (by decide)

abbrev ClModTwo := SC (ClassGroup O)
abbrev cls2 : (Ideal O)⁰ →* ClModTwo :=
  (QuotientGroup.mk' _).comp ClassGroup.mk0

theorem class_square_card {G : Type} [CommGroup G] [Finite G] :
    Nat.card {x : G // x^2 = 1} = Nat.card (SC G) := by
  let f : G →* G := powMonoidHom 2
  have h := f.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, Nat.mul_comm] at h
  have h' := f.range.card_eq_card_quotient_mul_card_subgroup
  exact mul_right_cancel₀ (Nat.card_pos (α := f.range)).ne' (h.symm.trans h')

def minkowski : ℝ :=
  (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces L *
    ((Nat.factorial (Module.finrank ℚ L) : ℝ) / (Module.finrank ℚ L : ℝ) ^
      Module.finrank ℚ L * Real.sqrt |(NumberField.discr L : ℝ)|)

def cutoff : ℕ := 2390770

open InfinitePlace in
theorem real_count : 1 < nrRealPlaces K := by
  classical
  have h : 0 < nrRealPlaces K :=
    nrRealPlaces_pos_of_odd_finrank (by rw [Fermat75.degree]; decide)
  rw [← card_real_embeddings] at h ⊢
  obtain ⟨φ⟩ := Fintype.card_pos_iff.mp h
  have hr : f.eval₂ (algebraMap ℚ K) (2-t₂) = 0 := by
    conv => lhs; arg 3; rw [f_rat]
    simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_pow,eval₂_X]
    linear_combination -cubic₂
  let σ : K →+* K := AdjoinRoot.lift _ _ hr
  have he : σ t = t₂ := by
    rw [t, map_sub, map_ofNat]
    unfold σ
    rw [AdjoinRoot.lift_root,sub_sub_cancel]
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  refine ⟨φ,⟨φ.val.comp σ, φ.prop.comp _⟩,?_⟩
  intro hc
  have h' : φ.val t = φ.val (σ t) :=
    congrArg (fun x : {ψ : K →+* ℂ // ComplexEmbedding.IsReal ψ} => x.val t) hc
  have he' := φ.val.injective h'
  rw [he,t₂] at he'
  have hb := linInd 2 1 (-1) (by push_cast; linear_combination he')
  exact (by decide : (2:ℤ) ≠ 0) hb.1

theorem minkowski_le : minkowski ≤ (cutoff : ℝ) := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank L
  rw [absolute_degree] at h
  have hl : InfinitePlace.nrRealPlaces L = InfinitePlace.nrRealPlaces K :=
    real_places (a := -(4*uD)) (b := -1) (neg_ne_zero.mpr (mul_ne_zero (by norm_num) unit_ne))
      (by simp [d4,uD,sub_eq_add_neg,add_comm])
  have hk := real_count
  have hs : InfinitePlace.nrComplexPlaces L ≤ 6 := by omega
  have hp : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces L ≤ (4 / 3.141592 : ℝ)^6 := by
    have ha : 4 / Real.pi ≤ (4 / 3.141592 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d6.le
    exact (pow_le_pow_left₀ (by positivity) ha _).trans (pow_le_pow_right₀ (by norm_num) hs)
  have hd : |(NumberField.discr L : ℝ)| ≤ 5^15*2^12*7^10 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast discriminant_bound
  have hsq : Real.sqrt |(NumberField.discr L : ℝ)| ≤ 187907972490 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,hd.trans (by norm_num)⟩
  rw [minkowski,absolute_degree]
  calc
    _ ≤ (4 / 3.141592 : ℝ)^6 * ((Nat.factorial 15 : ℝ) / (15:ℝ)^15 * 187907972490) := by
      simp only [Nat.cast_ofNat]
      exact mul_le_mul hp (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial,cutoff]

/-- To bound the class contribution, only prime ideals
with norm at most the Minkowski bound need be tested modulo squares. -/
theorem class_cover (H : Subgroup ClModTwo)
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime →
      Ideal.absNorm I.val ≤ cutoff → cls2 I ∈ H) : H = ⊤ := by
  have bound (I : Ideal O) : ∀ hi : I ∈ (Ideal O)⁰,
      (Ideal.absNorm I : ℝ) ≤ minkowski → cls2 ⟨I,hi⟩ ∈ H := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro hi
      exact False.elim (nonZeroDivisors.ne_zero hi rfl)
    | h₂ I hu =>
      intro hi _
      have ht : (⟨I,hi⟩ : (Ideal O)⁰) = 1 :=
        Subtype.ext ((Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm)
      rw [ht,map_one]
      exact H.one_mem
    | h₃ I P hi hp ih =>
      intro hm hn
      let A : (Ideal O)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
      let B : (Ideal O)⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩
      have hlo : 0 < Ideal.absNorm (P*I) := Ideal.absNorm_pos_of_nonZeroDivisors ⟨_,hm⟩
      have hb (J : Ideal O) (hj : J ∣ P*I) : (Ideal.absNorm J : ℝ) ≤ minkowski :=
        (Nat.cast_le.mpr (Nat.le_of_dvd hlo (map_dvd Ideal.absNorm hj))).trans hn
      have hA : cls2 A ∈ H := ih A.prop (hb _ (dvd_mul_left _ _))
      have hB : cls2 B ∈ H := by
        have hP : B.val.IsPrime := Ideal.isPrime_of_prime hp
        exact h B hP (Nat.cast_le (α := ℝ) |>.mp ((hb _ (dvd_mul_right _ _)).trans minkowski_le))
      change cls2 (B*A) ∈ H
      rw [map_mul]
      exact H.mul_mem hB hA
  apply top_unique
  intro c _
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective _ c
  obtain ⟨I,hI,hb⟩ := NumberField.exists_ideal_in_class_of_norm_le x
  rw [← hx, ← hI]
  exact bound I.val I.prop hb

theorem class_two_card (H : Subgroup ClModTwo)
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime →
      Ideal.absNorm I.val ≤ cutoff → cls2 I ∈ H) :
    Nat.card (ClTwo L) = Nat.card H := by
  rw [class_cover H h, Subgroup.card_top]
  exact class_square_card

/-- The small-prime check can use a square multiple of the ideal. -/
theorem class_of_principal_multiple (I J : (Ideal O)⁰)
    (h : Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O)) :
    cls2 I = 1 := by
  have he : ClassGroup.mk0 (I*J^2) = 1 := (ClassGroup.mk0_eq_one_iff _).mpr h
  rw [map_mul,map_pow] at he
  apply (trivial_iff (ClassGroup.mk0 I)).mpr
  exact ⟨(ClassGroup.mk0 J)⁻¹, by rw [inv_pow]; exact (eq_inv_of_mul_eq_one_left he).symm⟩

theorem class_two_of_principal_multiples
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime →
      Ideal.absNorm I.val ≤ cutoff →
      ∃ J : (Ideal O)⁰, Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O)) :
    Nat.card (ClTwo L) = 1 := by
  have h' : Nat.card (ClTwo L) = Nat.card (⊥ : Subgroup ClModTwo) := by
    apply class_two_card
    intro I hi hn
    obtain ⟨J,hJ⟩ := h I hi hn
    exact Subgroup.mem_bot.mpr (class_of_principal_multiple I J hJ)
  rw [h',Subgroup.card_bot]

end Fermat75.DescentD4
end

/- Dyadic reduction adapted from the local Part5C3Dyadic and Part5C3Local,
with U equal to the negative of the cubic unit in d4. -/
noncomputable section
namespace Fermat75.DescentD4.Dyadic
open Polynomial NumberField IsDedekindDomain Descent
open scoped nonZeroDivisors

local instance baseK : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
abbrev A := 𝓞 K
def τ : A := ⟨t,t_int⟩
theorem cubic_τ : τ^3+τ^2-2*τ-1 = 0 := by
  apply RingOfIntegers.ext
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,map_zero]
  exact cubic

/- Inertness of two in the cubic base. -/
private theorem span_norm (p : ℕ) : Ideal.absNorm (Ideal.span {(p : A)}) = p ^ 3 := by
  rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,NumberField.RingOfIntegers.rank,Fermat75.degree,
    Int.natAbs_pow,Int.natAbs_natCast]

private theorem eq_of_absNorm {P J : Ideal A} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem norm_power {P : Ideal A} (hP : P.IsMaximal) {p:ℕ} (hp : p.Prime)
    (ha : (p:A) ∈ P) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ Ideal.absNorm P = p^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [span_norm] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : k ≠ 0 := by
    intro h0
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa [h0] using he))
  exact ⟨k,by omega,hk,he⟩

private theorem cubic_residue {F : Type} [Field F]
    (x : F) (h : x^3+x^2-2*x-1 = 0) (hq : (2:F) = 0) (hx : x^(2^2) = x) : False := by
  rw [sq,pow_mul] at hx
  have he : x^2 + x + 1 = x := by
    linear_combination -(x-1)*h - (x^2-x-1)*hq + hx
  apply one_ne_zero (α := F)
  linear_combination (x^2+x+1)*he - x*h - (2*x^2+x)*hq
private theorem residue_degree {p k : ℕ} (hp : p = 2)
    (v : HeightOneSpectrum A) (h : (p:A) ∈ v.asIdeal)
    (hk : 1 ≤ k) (he : Ideal.absNorm v.asIdeal = p^k) : 3 ≤ k := by
  by_contra! hx
  let P := v.asIdeal
  have : P.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let _ := Ideal.Quotient.field P
  have hne : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  let _ : Finite (A ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp hne
  let _ := Fintype.ofFinite (A ⧸ P)
  let r := Ideal.Quotient.mk P
  have hcard : Fintype.card (A ⧸ P) = p^k := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,he]
  subst p
  apply cubic_residue (r τ)
  · simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg r cubic_τ
  · simpa only [map_ofNat] using (show r (2:A) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · have hf := FiniteField.pow_card (r τ)
    rw [hcard] at hf
    rcases show k = 1 ∨ k = 2 by omega with hh|hh
    · rw [hh,pow_one] at hf
      rw [sq,pow_mul,hf,hf]
    · rw [hh] at hf
      exact hf

theorem two_prime : (Ideal.span {(2:A)}).IsPrime := by
  have hn : Ideal.absNorm (Ideal.span {(2:A)}) = 2^3 := by simpa using span_norm 2
  have hne : Ideal.span {(2:A)} ≠ ⊤ := by
    intro h
    rw [h,Ideal.absNorm_top] at hn
    norm_num at hn
  obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ hne
  have hm := (Ideal.span_singleton_le_iff_mem _).mp h
  have hb : P ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at hm
    norm_num at hm
  let v : HeightOneSpectrum A := ⟨P,hP.isPrime,hb⟩
  obtain ⟨k,hk,h3,he⟩ := norm_power hP (p := 2) (by decide) (by simpa using hm)
  have hl := residue_degree rfl v (by simpa using hm) hk he
  have he' : Ideal.absNorm P = 2^3 := by rwa [show k = 3 by omega] at he
  have eq := eq_of_absNorm h (he'.trans hn.symm) (by rw [he'];decide)
  rw [← eq]
  exact hP.isPrime

def prime : HeightOneSpectrum A :=
  ⟨Ideal.span {(2:A)},two_prime,mt Ideal.span_singleton_eq_bot.mp (by norm_num)⟩

def w := prime.valuation K
def R := w.valuationSubring

theorem w_two : w 2 = WithZero.exp (-1:ℤ) := by
  have H := prime.intValuation_eq_exp_neg_multiplicity (by norm_num : (2:A) ≠ 0)
  rw [show Ideal.span {(2:A)} = prime.asIdeal from rfl,
    multiplicity_self (FiniteMultiplicity.of_prime_left prime.prime prime.prime.ne_zero)] at H
  unfold w
  rw [← map_ofNat (algebraMap A K) 2,prime.valuation_of_algebraMap,H]
  norm_num

theorem small_two : w 2 < 1 := by rw [w_two,WithZero.exp_lt_one_iff]; decide

theorem half {x : K} (h : w x < 1) : x/2 ∈ R := by
  change w (x/2) ≤ 1
  rw [Valuation.map_div,div_le_one₀ (pos_iff_ne_zero.mpr (w.ne_zero_iff.mpr (by norm_num))),w_two]
  by_cases hx : x = 0
  · rw [hx,map_zero];exact zero_le
  unfold w at *
  rw [DotFaltMumford.valuation_eq_exp_neg_ambientFieldOrder _ _ hx,WithZero.exp_lt_one_iff] at h
  rw [DotFaltMumford.valuation_eq_exp_neg_ambientFieldOrder _ _ hx,WithZero.exp_le_exp]
  omega

theorem div_four {x z u : K} (hx : w x < 1) (hu : w u = 1)
    (he : z^2 = x*u) : x/4 ∈ R := by
  have hz : w z < 1 := by
    by_contra! h
    have ht := one_le_pow₀ h (n := 2)
    rw [← map_pow,he,map_mul,hu,mul_one] at ht
    exact hx.not_ge ht
  have h : (z/2)^2 = x/4*u := by rw [div_pow,he]; ring
  have hv := R.pow_mem (half hz) 2
  rw [h] at hv
  change w (x/4*u) ≤ 1 at hv
  rwa [map_mul,hu,mul_one] at hv

def U : K := -uD

theorem u_unit : w U = 1 := by
  have ht : t ∈ R := prime.valuation_le_one (K := K) τ
  have hu : uD ∈ R := by
    unfold uD
    repeat first | assumption | apply add_mem | apply sub_mem | apply mul_mem
                 | apply pow_mem | exact ofNat_mem R _
  rw [U,w.map_neg]
  refine le_antisymm hu ?_
  have hi : w (t^2-4*t-2) ≤ 1 :=
    R.sub_mem (R.sub_mem (R.pow_mem ht 2) (mul_mem (ofNat_mem R _) ht)) (ofNat_mem R _)
  have he := congrArg w invD
  rw [map_mul,map_one] at he
  exact he ▸ mul_le_of_le_one_right zero_le hi

theorem u_mem : U ∈ R := u_unit.le

theorem two_add {z q : K} (hz : w z = 1) (hq : q ∈ R) : w (z + 2*q) = 1 := by
  have ht : w (2*q) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (show w q ≤ 1 from hq)).trans_lt small_two
  exact (w.map_add_eq_of_lt_left (ht.trans_eq hz.symm)).trans hz

def QN (a b : K) := 1+4*U*(a^5-5*a^3*b+5*a*b^2)+16*U^2*b^5

structure PairData (a b : K) : Prop where
  norm : ∃ N : K, N^2 = QN a b
  trace : b ≠ 0 → ∃ N T : K, N^2 = QN a b ∧
    T^2 = 2*b^3*N + a^6-6*a^4*b+9*a^2*b^2-2*b^3+4*U*a*b^5

set_option maxHeartbeats 1000000 in
theorem pair_quad {a b : K} (hu : Represents d4 (quad a b)) : PairData a b := by
  obtain ⟨z,hz⟩ := hu.2.2.2
  have hd := natDegree_mod_lt z (show (quad a b).natDegree ≠ 0 by rw [quad_deg]; decide)
  rw [quad_deg] at hd
  have h := rem_dvd hz
  rw [lin_form _ (by omega : (z % quad a b).natDegree ≤ 1)] at h
  let m := (z % quad a b).coeff 1
  let n := (z % quad a b).coeff 0
  have H := on_quad (p := d4) (l := 4*U) (by simp [d4,U,uD,sub_eq_add_neg]; ring) a b m n h
  let N := m^2*b + m*n*a + n^2
  have hn : N^2 = QN a b := by
    rw [show N^2 = (n^2-b*m^2)^2 + a*(2*m*n+a*m^2)*(n^2-b*m^2)+b*(2*m*n+a*m^2)^2 by
      unfold N; ring, H.hN,H.hP,H.hM]
    unfold QN
    ring
  refine ⟨⟨N,hn⟩,fun _ => ⟨N,m*(a^2*b-2*b^2)+n*(a^3-3*a*b),hn,?_⟩⟩
  unfold N
  linear_combination ((a^2*b-2*b^2)^2-2*b^4)*H.hM +
    ((a^2*b-2*b^2)*(a^3-3*a*b)-a*b^3)*H.hP + ((a^3-3*a*b)^2-2*b^3)*H.hN

theorem pair_lin {a : K} (hu : Represents d4 (X-C a)) : PairData a 0 := by
  obtain ⟨z,hz⟩ := hu.2.2.2
  have h := dvd_iff_isRoot.mp hz
  rw [IsRoot.def,eval_sub,eval_pow,sub_eq_zero] at h
  refine ⟨⟨z.eval a,?_⟩,fun hn => False.elim (hn rfl)⟩
  rw [← h]
  simp [QN,d4,U,uD]; ring

theorem half_sq {z x u : K} (hx : w x < 1) (hu : w u = 1)
    (he : z^2 = x*u) : z/2 ∈ R := by
  apply half
  by_contra! h
  have ht := one_le_pow₀ h (n := 2)
  rw [← map_pow,he,map_mul,hu,mul_one] at ht
  exact hx.not_ge ht

theorem first {a b : K} (p : PairData a b) (ha : a ≠ 0)
    (hx : w (1/a) < 1) (hy : b/a ∈ R) : (1/a)/4 ∈ R := by
  let d := (1/a)/2
  let y := b/a
  have hd : d ∈ R := half hx
  have hy' : y ∈ R := hy
  let q := 4*d^5 + U*(10*y^2*d^2-5*y*d)+2*U^2*y^5
  have hq : q ∈ R := by
    unfold q
    repeat first | assumption | exact u_mem | apply add_mem | apply sub_mem | apply mul_mem
                 | apply pow_mem | exact ofNat_mem R _
  obtain ⟨N,hN⟩ := p.norm
  refine div_four (z := N*(1/a)^3/2) hx (two_add u_unit hq) ?_
  rw [div_pow,mul_pow,hN]
  unfold QN q d y
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem second {a b : K} (p : PairData a b) (hb : b ≠ 0)
    (hx : w (1/b) < 1) (hy : w (a/b) < 1) : (1/b)/4 ∈ R ∧ (a/b)/4 ∈ R := by
  let d := (1/b)/2
  let e := (a/b)/2
  have hd : d ∈ R := half hx
  have he : e ∈ R := half hy
  let q := d^5 + U*(4*e^5-10*e^3*d+5*e*d^2)
  have hq : q ∈ R := by
    unfold q
    repeat first | assumption | exact u_mem | apply add_mem | apply sub_mem | apply mul_mem
                 | apply pow_mem | exact ofNat_mem R _
  obtain ⟨N,T,hN,hT⟩ := p.trace hb
  have hv := two_add (show w (U^2) = 1 by rw [map_pow,u_unit,one_pow]) hq
  have hN' : (N*(1/b)^3/4)^2 = 1/b*(U^2+2*q) := by
    rw [div_pow,mul_pow,hN]
    unfold QN q d e
    field_simp
    ring
  let D := (1/b)/4
  have hD : D ∈ R := div_four hx hv hN'
  refine ⟨hD,?_⟩
  let M := (N*(1/b)^3/4)/2
  have hM : M ∈ R := half_sq hx hv hN'
  let r := M + 4*e^6-24*e^4*D+36*e^2*D^2-8*D^3
  have hr : r ∈ R := by
    unfold r
    repeat first | assumption | apply add_mem | apply sub_mem | apply mul_mem
                 | apply pow_mem | exact ofNat_mem R _
  have ht : (T*(1/b)^3/2)^2 = (a/b)*U+4*r := by
    rw [div_pow,mul_pow,hT]
    unfold r M D e
    field_simp
    ring
  have hsmall : w ((a/b)*U+4*r) < 1 := by
    have h4 : w (4*r) < 1 := by
      rw [show (4:K) = 2*2 by norm_num,mul_assoc,map_mul]
      exact (mul_le_of_le_one_right zero_le (show w (2*r) ≤ 1 from
        mul_mem (ofNat_mem R 2) hr)).trans_lt small_two
    apply (w.map_add _ _).trans_lt
    rw [map_mul,u_unit,mul_one]
    exact max_lt hy h4
  have ht' : w (T*(1/b)^3/2) < 1 := by
    by_contra! h
    have ht' := one_le_pow₀ h (n := 2)
    rw [← map_pow,ht] at ht'
    exact hsmall.not_ge ht'
  have H := sub_mem (pow_mem (half ht') 2) hr
  rw [div_pow,ht,show ((a/b)*U+4*r)/2^2 - r = ((a/b)/4)*U by ring] at H
  change w ((a/b)/4*U) ≤ 1 at H
  rwa [map_mul,u_unit,mul_one] at H

local instance iLocal : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance lLocal : NumberField L := DotFaltMumford.supportRootNumberField d4

def s : L := (AdjoinRoot.root d4)⁻¹

theorem s_ne : s ≠ 0 := inv_ne_zero (transport_shape (p := d4) target).1

theorem s_pow : s^5 = algebraMap K L (-d4.leadingCoeff) := by
  rw [s,inv_pow,leading,neg_neg]
  exact (eq_inv_of_mul_eq_one_left root_eq).symm

theorem value_formula (u : K[X]) :
    value d4 u = s^u.natDegree * AdjoinRoot.mk d4 u * (s^(2*u.natDegree))^2 := by
  rw [value,map_mul,AdjoinRoot.mk_C,map_pow,← show s^5 = AdjoinRoot.of d4 (-d4.leadingCoeff) from s_pow,← pow_mul,← pow_mul,
    mul_right_comm,← pow_add]
  congr 2
  omega

abbrev i := algebraMap K L

/-- Representatives up to scalars and squares, in the order generated by
the reciprocal branch coordinate at two, with constant term one. -/
def Local (x : L) : Prop :=
  (∃ (c : K) (z : L) (d e f : K), d ∈ R ∧ e ∈ R ∧ f ∈ R ∧
    x = i c * z^2 * (1 + i d*s + i e*s^3 + i f*s^4)) ∨
  (∃ (c : K) (z : L) (d e : K), d ∈ R ∧ e ∈ R ∧
    x = i c * z^2 * (1 + i d*s + i e*s^2))

theorem s_fifth : s^5 = -4*i U := by
  rw [s_pow,leading,neg_neg,map_mul,map_ofNat,U,map_neg];ring

theorem u_ne : U ≠ 0 := w.ne_zero_iff.mp (by rw [u_unit]; exact one_ne_zero)

theorem div_u {x : K} (hx : x ∈ R) : x/U ∈ R := by
  change w (x/U) ≤ 1
  rw [Valuation.map_div,u_unit,div_one]
  exact hx

theorem left_case {a b : K} (ha : a ≠ 0) (hx : (1/a)/4 ∈ R) (hy : b/a ∈ R)
    (z : L) : Local ((1-i a*s+i b*s^2)*z^2) := by
  left
  refine ⟨4*a*U,z/s^2,-(b/a),0,(1/a)/4/U,neg_mem hy,zero_mem _,div_u hx,?_⟩
  have ha' : i a ≠ 0 := (map_ne_zero_iff i i.injective).mpr ha
  have hu' : i U ≠ 0 := (map_ne_zero_iff i i.injective).mpr u_ne
  simp only [map_div₀,map_mul,map_neg,map_zero,map_one,map_ofNat]
  have hs := s_ne
  field_simp
  linear_combination (i b*s-i a)*z^2*s_fifth

theorem right_case {a b : K} (hb : b ≠ 0) (hx : (1/b)/4 ∈ R) (hy : (a/b)/4 ∈ R)
    (z : L) : Local ((1-i a*s+i b*s^2)*z^2) := by
  left
  refine ⟨b,s*z,0,-((1/b)/4/U),(a/b)/4/U,zero_mem _,neg_mem (div_u hx),div_u hy,?_⟩
  have hb' : i b ≠ 0 := (map_ne_zero_iff i i.injective).mpr hb
  have hu' : i U ≠ 0 := (map_ne_zero_iff i i.injective).mpr u_ne
  simp only [map_div₀,map_neg,map_zero,map_one,map_ofNat]
  field_simp
  linear_combination (1-i a*s)*z^2*s_fifth

theorem local_of_pair {a b : K} (h : PairData a b) (z : L) :
    Local ((1-i a*s+i b*s^2)*z^2) := by
  by_cases ha : w a ≤ 1 ∧ w b ≤ 1
  · right
    exact ⟨1,z,-a,b,neg_mem (show a ∈ R from ha.1),ha.2,by
      rw [map_one,map_neg,one_mul,neg_mul,← sub_eq_add_neg,mul_comm (z^2)]⟩
  rcases le_or_gt (w b) (w a) with hab|hab
  · have h1 : 1 < w a := lt_of_not_ge (fun he => ha ⟨he,hab.trans he⟩)
    have hp := lt_trans zero_lt_one h1
    have hn := w.ne_zero_iff.mp hp.ne'
    have hx : w (1/a) < 1 := by rw [Valuation.map_div,map_one]; exact (div_lt_one₀ hp).mpr h1
    have hy : b/a ∈ R := by
      change w (b/a) ≤ 1
      rw [Valuation.map_div]
      exact (div_le_one₀ hp).mpr hab
    exact left_case hn (first h hn hx hy) hy z
  · have h1 : 1 < w b := lt_of_not_ge (fun he => ha ⟨hab.le.trans he,he⟩)
    have hp := lt_trans zero_lt_one h1
    have hn := w.ne_zero_iff.mp hp.ne'
    have hx : w (1/b) < 1 := by rw [Valuation.map_div,map_one]; exact (div_lt_one₀ hp).mpr h1
    have hy : w (a/b) < 1 := by rw [Valuation.map_div];exact (div_lt_one₀ hp).mpr hab
    obtain ⟨hu,hv⟩ := second h hn hx hy
    exact right_case hn hu hv z

theorem local_value {u : K[X]} (hu : Represents d4 u) : Local (value d4 u) := by
  have hs : s * AdjoinRoot.root d4 = 1 := inv_mul_cancel₀ (transport_shape target).1
  have hn := hu.2.1
  interval_cases h : u.natDegree
  · rw [hu.1.natDegree_eq_zero.mp h]
    right
    exact ⟨1,1,0,0,zero_mem _,zero_mem _,by simp [value]⟩
  · obtain ⟨a,rfl⟩ : ∃ a, u = X-C a := ⟨_,deg_one_form u hu.1 h⟩
    rw [value_formula,h,pow_one,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
    have he : s * (AdjoinRoot.root d4 - AdjoinRoot.of d4 a) = 1-i a*s+i 0*s^2 := by
      rw [mul_sub,hs,map_zero,zero_mul,add_zero,mul_comm s]
      rfl
    rw [he]
    exact local_of_pair (pair_lin hu) _
  · obtain ⟨a,b,rfl⟩ : ∃ a b, u = quad a b := ⟨_,_,deg_two_form u hu.1 h⟩
    rw [value_formula,h,quad,map_add,map_sub,map_pow,map_mul,
      AdjoinRoot.mk_X,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
    have he : s^2 * (AdjoinRoot.root d4 ^ 2 - AdjoinRoot.of d4 a * AdjoinRoot.root d4 +
        AdjoinRoot.of d4 b) = 1-i a*s+i b*s^2 := by
      change s^2 * (AdjoinRoot.root d4 ^ 2 - i a * AdjoinRoot.root d4 + i b) = _
      linear_combination (s*AdjoinRoot.root d4 + 1-i a*s)*hs
    rw [he]
    exact local_of_pair (pair_quad hu) _

end Fermat75.DescentD4.Dyadic
end

noncomputable section
namespace Fermat75.DescentD4.Dyadic
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

local instance : Nontrivial w.valueGroup := by
  let b := Units.mk0 (w 2) (w.ne_zero_iff.mpr (by norm_num))
  have hb : b ∈ w.valueGroup := MonoidWithZeroHom.mem_valueGroup _ ⟨2,rfl⟩
  exact ⟨⟨⟨b,hb⟩,1,fun he => small_two.ne (congrArg (fun z : w.valueGroup => z.val.val) he)⟩⟩

local instance : IsDiscreteValuationRing R := w.valuationSubring_isDiscreteValuationRing

abbrev k := IsLocalRing.ResidueField R
abbrev ρ : R →+* k := IsLocalRing.residue R

theorem red_zero (x : R) : ρ x = 0 ↔ w (x:K) < 1 :=
  (IsLocalRing.residue_eq_zero_iff x).trans (w.mem_maximalIdeal_iff K)

theorem char_two : (2:k) = 0 := by
  rw [← map_ofNat ρ 2,red_zero]
  exact small_two

theorem div_two {x : R} (h : ρ x = 0) : (2:R) ∣ x := by
  refine ⟨⟨_,half ((red_zero x).mp h)⟩,Subtype.ext ?_⟩
  change (x:K) = 2*((x:K)/2)
  ring

def D : R := ⟨uD, by simpa [U] using neg_mem u_mem⟩
theorem redD : ρ D ≠ 0 := by
  rw [Ne,red_zero]
  change ¬ w uD < 1
  have h := u_unit
  rw [U,w.map_neg] at h
  rw [h]
  exact lt_irrefl _

theorem D_unit : IsUnit D := by
  rw [← not_not (a := IsUnit D),← mem_nonunits_iff,← IsLocalRing.mem_maximalIdeal,
    ← IsLocalRing.residue_eq_zero_iff]; exact redD

def g : R[X] := X^5-C (2*D^3)
abbrev S := AdjoinRoot g
abbrev j : R →+* S := AdjoinRoot.of g
abbrev π : S := AdjoinRoot.root g
abbrev ik : R →+* K := algebraMap R K

theorem π_pow : π^5 = 2*j D^3 := by
  have h : AdjoinRoot.mk g (X^5-C (2*D^3)) = 0 := AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_mul,map_pow,map_ofNat,
    sub_eq_zero] at h
  exact h

theorem root_g : g.eval₂ (i.comp ik) α = 0 := by
  rw [g,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_mul,map_ofNat,map_pow,α_pow,
    map_mul,map_ofNat,map_pow,IsScalarTower.algebraMap_apply (𝓞 K) K L η]
  exact sub_self _

abbrev ψ : S →+* L := AdjoinRoot.lift _ _ root_g

theorem min_g : g.map ik = minpoly K α := by
  have ha : IsIntegral K α := Algebra.IsIntegral.isIntegral _
  have ht : Algebra.adjoin K {α} = ⊤ := primitive_generator
  let B := PowerBasis.ofAdjoinEqTop ha ht
  have hd : (minpoly K α).natDegree = 5 :=
    B.natDegree_minpoly.trans (B.finrank.symm.trans relative_degree)
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ha) ((show g.Monic by
    unfold g; monicity!).map _)
  · apply minpoly.dvd
    rw [aeval_def,eval₂_map]
    exact root_g
  · rw [hd]
    exact natDegree_map_le.trans (by unfold g; compute_degree!)

theorem ψ_inj : Function.Injective ψ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply bot_unique
  intro x hx
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [Ideal.mem_bot,AdjoinRoot.mk_eq_zero,← Polynomial.map_dvd_map ik
    (IsFractionRing.injective R K) (show g.Monic by unfold g; monicity!),min_g]
  apply minpoly.dvd
  rw [aeval_def,eval₂_map]
  exact (AdjoinRoot.lift_mk root_g p).symm.trans hx

local instance : IsDomain S := Function.Injective.isDomain ψ ψ_inj

theorem clear (z : L) : ∃ b : R, b ≠ 0 ∧ ∃ x : S, ψ x = i (ik b)*z := by
  have h : Algebra.adjoin K {α} = ⊤ := primitive_generator
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := (show z ∈ (aeval (R := K) α).range by rw [h];trivial)
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec R⁰ p
  refine ⟨b,nonZeroDivisors.ne_zero hb,AdjoinRoot.mk g (IsLocalization.integerNormalization R⁰ p),?_⟩
  rw [AdjoinRoot.lift_mk,← eval₂_map,he,← hp,
    ← IsScalarTower.algebraMap_smul K b p,eval₂_smul]
  rfl

theorem not_unit_two : ¬ IsUnit (2:R) := by
  intro h
  have he := (h.map ρ).ne_zero
  rw [map_ofNat,char_two] at he
  exact he rfl

theorem split_R {b : R} (hb : b ≠ 0) :
    ∃ n : ℕ, ∃ a : R, ρ a ≠ 0 ∧ j b = π^n*j a := by
  obtain ⟨a,ha,h⟩ := (FiniteMultiplicity.of_not_isUnit not_unit_two hb).exists_eq_pow_mul_and_not_dvd
  obtain ⟨d,hd⟩ := (D_unit.pow 3).exists_right_inv
  refine ⟨5*multiplicity (2:R) b,d^multiplicity (2:R) b*a,?_,?_⟩
  · have hn : ρ d ≠ 0 := right_ne_zero_of_mul (show ρ (D^3)*ρ d ≠ 0 by
      rw [← map_mul,hd,map_one];exact one_ne_zero)
    rw [map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ hn) (mt div_two h)
  · conv_lhs => rw [ha]
    rw [pow_mul,π_pow,map_mul,map_mul,map_pow,map_pow,map_ofNat,← mul_assoc,← mul_pow,
      mul_assoc (2:S),← map_pow,← map_mul,hd,map_one,mul_one]

def reprP (x : S) : R[X] := (AdjoinRoot.mk_surjective (g := g) x).choose
theorem repr_eq (x : S) : AdjoinRoot.mk g (reprP x) = x :=
  (AdjoinRoot.mk_surjective (g := g) x).choose_spec

def digit (n : ℕ) (x : S) : k := ρ ((reprP x).coeff n)

theorem digit_mk (n : ℕ) (hn : n < 5) (p : R[X]) :
    digit n (AdjoinRoot.mk g p) = ρ (p.coeff n) := by
  have hd : g ∣ reprP (AdjoinRoot.mk g p) - p := by
    rw [← AdjoinRoot.mk_eq_zero,map_sub,repr_eq,sub_self]
  have h := Polynomial.map_dvd ρ hd
  rw [Polynomial.map_sub,show g.map ρ = X^5 by rw [g,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_mul,map_ofNat,char_two,zero_mul,C_0,sub_zero]] at h
  simpa only [digit,coeff_sub,coeff_map,sub_eq_zero] using X_pow_dvd_iff.mp h n hn

theorem digit_add {n : ℕ} (hn : n < 5) (x y : S) :
    digit n (x+y) = digit n x + digit n y := by
  rw [← repr_eq x,← repr_eq y,← map_add,digit_mk _ hn,digit_mk _ hn,digit_mk _ hn,
    coeff_add,map_add]

theorem digit_j {n : ℕ} (hn : n < 5) (x : R) :
    digit n (j x) = if n = 0 then ρ x else 0 := by
  rw [← AdjoinRoot.mk_C,digit_mk _ hn,coeff_C]
  split <;> simp_all

theorem digit_π {n : ℕ} (hn : n < 5) :
    digit n π = if n = 1 then 1 else 0 := by
  rw [π,← AdjoinRoot.mk_X,digit_mk _ hn,coeff_X]
  split <;> simp_all [eq_comm]

theorem digit_mul {n : ℕ} (hn : n < 5) (x y : S) :
    digit n (x*y) = ∑ m ∈ Finset.range (n+1), digit m x * digit (n-m) y := by
  have he : AdjoinRoot.mk g (reprP x*reprP y) = x*y := by rw [map_mul,repr_eq,repr_eq]
  conv_lhs => rw [← he,digit_mk _ hn,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (reprP x).coeff a * (reprP y).coeff b) n,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul ρ _ _

def res : S →+* k where
  toFun := digit 0
  map_one' := by simpa using digit_j (by decide : 0 < 5) 1
  map_zero' := by simpa using digit_j (by decide : 0 < 5) 0
  map_add' := digit_add (by decide)
  map_mul' x y := by simp [digit_mul (by decide : 0 < 5)]

theorem res_j (x : R) : res (j x) = ρ x := digit_j (by decide : 0 < 5) _
theorem res_π : res π = 0 := digit_π (by decide : 0 < 5)

theorem dvd_of_res {x : S} (hx : res x = 0) : π ∣ x := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  change digit 0 _ = 0 at hx
  rw [digit_mk _ (by decide)] at hx
  obtain ⟨y,hy⟩ := div_two hx
  obtain ⟨d,hd⟩ := (D_unit.pow 3).exists_right_inv
  have he : AdjoinRoot.mk g p = AdjoinRoot.mk g p.divX*π + j (2*y) := by
    rw [π,j,← hy,← AdjoinRoot.mk_X,← AdjoinRoot.mk_C,← map_mul,← map_add,divX_mul_X_add]
  rw [he,map_mul,map_ofNat]
  apply dvd_add (dvd_mul_left _ _)
  apply dvd_mul_of_dvd_left
  refine ⟨π^4*j d,?_⟩
  rw [← mul_assoc,← pow_succ',π_pow,mul_assoc,← map_pow,← map_mul,hd,map_one,mul_one]

theorem split_S {x : S} (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ a : S, res a ≠ 0 ∧ x = π^n*a := by
  have h : ¬ IsUnit π := fun h => (h.map res).ne_zero res_π
  obtain ⟨a,ha,hn⟩ := (FiniteMultiplicity.of_not_isUnit h hx).exists_eq_pow_mul_and_not_dvd
  exact ⟨_,a,mt dvd_of_res hn,ha⟩

theorem π_ne : π ≠ 0 := by
  intro h
  have hx := congrArg ψ h
  rw [AdjoinRoot.lift_root,map_zero] at hx
  have hu := α_sq
  rw [hx,zero_pow (by decide : 2 ≠ 0),zero_mul] at hu
  exact (map_ne_zero_iff _ i.injective |>.mpr unit_ne) hu.symm

theorem strip {x y : S} (hx : res x ≠ 0) (hy : res y ≠ 0) {m n : ℕ}
    (h : π^m*x = π^n*y) : x = y := by
  wlog he : m ≤ n generalizing m n x y
  · exact (this hy hx h.symm (by omega)).symm
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add,mul_assoc,mul_right_inj' (pow_ne_zero _ π_ne)] at h
  cases l with
  | zero => simpa using h
  | succ l => exact (hx (by rw [h,map_mul,map_pow,res_π,zero_pow (by omega),zero_mul])).elim

theorem clear_square {x y : S} (hx : res x ≠ 0) (hy : res y ≠ 0) {c : K} {z : L}
    (h : ψ x = i c * z^2 * ψ y) :
    ∃ a b : R, ∃ r : S, ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ res r ≠ 0 ∧ j a*x = j b*y*r^2 := by
  have h0 : ψ x ≠ 0 := by
    intro he
    exact hx (by rw [ψ_inj (he.trans (map_zero ψ).symm),map_zero])
  have hz : z ≠ 0 := by intro e; exact h0 (by simp [h,e])
  have hc : c ≠ 0 := by intro e; exact h0 (by simp [h,e])
  obtain ⟨b,a,ha,he⟩ := IsFractionRing.div_surjective R c
  change ik b / ik a = c at he
  have hb : b ≠ 0 := by intro e;exact hc (by simp [← he,e])
  obtain ⟨d,hd,u,hu⟩ := clear z
  have hdi : ik d ≠ 0 := fun he => hd (Subtype.ext he)
  have hui : u ≠ 0 := by
    intro e
    rw [e,map_zero] at hu
    exact mul_ne_zero ((map_ne_zero_iff _ i.injective).mpr hdi) hz hu.symm
  have hai : ik a ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
  have H : j (a*d^2)*x = j b*y*u^2 := by
    apply ψ_inj
    rw [map_mul ψ,map_mul ψ,map_mul ψ,map_pow ψ,hu,h,← he]
    have hj (q : R) : ψ (j q) = i (ik q) := AdjoinRoot.lift_of root_g
    simp only [hj,map_div₀,map_mul,map_pow]
    have hv := (map_ne_zero_iff _ i.injective).mpr hai
    field_simp
  obtain ⟨m,A,hA,eA⟩ := split_R (mul_ne_zero (nonZeroDivisors.ne_zero ha) (pow_ne_zero 2 hd))
  obtain ⟨n,B,hB,eB⟩ := split_R hb
  obtain ⟨l,r,hr,er⟩ := split_S hui
  refine ⟨A,B,r,hA,hB,hr,strip (m := m) (n := n+l*2) ?_ ?_ ?_⟩
  · rw [map_mul,res_j]; exact mul_ne_zero hA hx
  · rw [map_mul,map_mul,res_j,map_pow]; exact mul_ne_zero (mul_ne_zero hB hy) (pow_ne_zero _ hr)
  · rw [eA,eB,er] at H
    rw [← mul_assoc, H,pow_add,pow_mul]
    ring

end Fermat75.DescentD4.Dyadic
end

noncomputable section
namespace Fermat75.DescentD4.Dyadic
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

theorem mul1 (x y : S) :
    digit 1 (x*y) = res x * digit 1 y + digit 1 x * res y := by
  rw [digit_mul (by decide),Finset.sum_range_succ,Finset.sum_range_one]
  rfl

theorem mul3 (x y : S) :
    digit 3 (x*y) = res x * digit 3 y + digit 1 x * digit 2 y +
      digit 2 x * digit 1 y + digit 3 x * res y := by
  rw [digit_mul (by decide),Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_one]
  rfl

def Flat (x : S) := digit 1 x = 0 ∧ digit 3 x = 0

theorem Flat.add {x y : S} (hx : Flat x) (hy : Flat y) : Flat (x+y) := by
  unfold Flat
  rw [digit_add (by decide),digit_add (by decide : 3 < 5),hx.1,hx.2,hy.1,hy.2,zero_add]
  exact ⟨rfl,rfl⟩

theorem Flat.mul {x y : S} (hx : Flat x) (hy : Flat y) : Flat (x*y) := by
  simp only [Flat,mul1,mul3,hx.1,hx.2,hy.1,hy.2,mul_zero,zero_mul,zero_add,and_self]

theorem flat_const (x : R) : Flat (j x) :=
  ⟨digit_j (by decide : 1 < 5) _,digit_j (by decide : 3 < 5) _⟩

theorem flat_one : Flat 1 := by simpa using flat_const 1

theorem Flat.pow {x : S} (hx : Flat x) (m : ℕ) : Flat (x^m) := by
  induction m with
  | zero => rw [pow_zero];exact flat_one
  | succ n ih => rw [pow_succ];exact ih.mul hx

theorem flat_sq (x : S) : Flat (x^2) := by
  rw [sq,Flat,mul1,mul3]
  constructor
  · linear_combination res x * digit 1 x * char_two
  · linear_combination (res x * digit 3 x + digit 1 x * digit 2 x)*char_two

theorem lift_s : ∃ y : S, Flat y ∧ res y = 0 ∧ ψ y = s := by
  obtain ⟨a,ha⟩ := D_unit.exists_right_inv
  refine ⟨π^2*j a,(flat_sq π).mul (flat_const _),by rw [map_mul,map_pow,res_π];simp,?_⟩
  have hj : ψ (j a) = i (ik a) := AdjoinRoot.lift_of root_g
  rw [map_mul,map_pow,hj,π,AdjoinRoot.lift_root,s]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_right_comm,α_sq]
  exact (map_mul i _ _).symm.trans (by
    change i (ik D*ik a) = 1
    rw [← map_mul,ha,map_one,map_one])

theorem local_form {x : L} (h : Local x) :
    ∃ (c : K) (z : L) (a : S), Flat a ∧ res a = 1 ∧ x = i c*z^2*ψ a := by
  obtain ⟨y,hy,h0,he⟩ := lift_s
  have hj (q : R) : ψ (j q) = i (ik q) := AdjoinRoot.lift_of root_g
  rcases h with ⟨c,z,d,e,f,hd,he',hf,H⟩ | ⟨c,z,d,e,hd,he',H⟩
  · refine ⟨c,z,1+j ⟨d,hd⟩*y+j ⟨e,he'⟩*y^3+j ⟨f,hf⟩*y^4,
      ((flat_one.add ((flat_const _).mul hy)).add ((flat_const _).mul (hy.pow 3))).add
        ((flat_const _).mul (hy.pow 4)),by simp [h0],?_⟩
    simp only [map_add,map_mul,map_pow,map_one,hj,he]
    exact H
  · refine ⟨c,z,1+j ⟨d,hd⟩*y+j ⟨e,he'⟩*y^2,
      (flat_one.add ((flat_const _).mul hy)).add ((flat_const _).mul (hy.pow 2)),by simp [h0],?_⟩
    simp only [map_add,map_mul,map_pow,map_one,hj,he]
    exact H

theorem compare_digits {x y a b : S} (hx : res x = 1) (hy : res y = 1)
    (ha : Flat a) (hb : Flat b) (hna : res a ≠ 0) (h : x*a = y*b) :
    digit 1 x = digit 1 y ∧ (digit 1 x = 0 → digit 3 x = digit 3 y) := by
  have e := congrArg res h
  rw [map_mul,map_mul,hx,hy,one_mul,one_mul] at e
  have h1 := congrArg (digit 1) h
  rw [mul1,mul1,ha.1,hb.1,mul_zero,mul_zero,zero_add,zero_add,← e] at h1
  have e1 := mul_right_cancel₀ hna h1
  refine ⟨e1,fun h0 => mul_right_cancel₀ hna ?_⟩
  have h3 := congrArg (digit 3) h
  simpa only [mul3,ha.1,hb.1,ha.2,hb.2,← e1,h0,← e,mul_zero,zero_mul,zero_add] using h3

theorem detect {x y a b : S} (hx : res x = 1) (hy : res y = 1)
    (ha : Flat a) (hb : Flat b) (ha0 : res a = 1) (hb0 : res b = 1)
    {c : K} {z : L} (h : ψ (x*a) = i c * z^2 * ψ (y*b)) :
    digit 1 x = digit 1 y ∧ (digit 1 x = 0 → digit 3 x = digit 3 y) := by
  obtain ⟨d,e,r,hd,_,_,hr⟩ := clear_square (by rw [map_mul,hx,ha0];simp)
    (by rw [map_mul,hy,hb0];simp) h
  refine compare_digits hx hy ((flat_const d).mul ha)
    (((flat_const e).mul hb).mul (flat_sq r)) (by rwa [map_mul,ha0,mul_one,res_j]) ?_
  linear_combination hr

end Fermat75.DescentD4.Dyadic
end

/- Five units computed with PARI and checked by explicit inverse identities.
The integral generator satisfies y^5 = 2*(20*x^2+11*x-45)^3. -/
noncomputable section
namespace Fermat75.DescentD4
open NumberField Descent

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

theorem β_relation : β^5 = 2*(20*T^2+11*T-45)^3 := by
  rw [β_pow,map_mul,map_pow,map_ofNat]
  have e : algebraMap (𝓞 K) O η = 20*T^2+11*T-45 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 K) K L]
    change algebraMap K L (20*t^2+11*t-45) = _
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat]
    rfl
  rw [e]

variable {B : Type} [CommRing B]

def e0 (x y : B) := -25*x^2*y^4 - 19*x^2*y^3 - 5*x^2*y^2 + 2*x^2*y + 81*x*y^4 + 23*x*y^3 - 6*x*y - 2*x + 41*y^4 + 14*y^3 + y^2 - 3*y - 1

set_option maxHeartbeats 2500000 in
theorem unit0 : IsUnit (e0 T β) := by
  let x := T
  let y := β
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  have hy : y^5=2*(20*x^2+11*x-45)^3 := β_relation
  change IsUnit (e0 x y)
  apply IsUnit.of_mul_eq_one (5*x^2*y^4 + 5*x^2*y^3 + x^2*y^2 - 8*x^2 - 18*x*y^4 + 9*x*y^3 - 2*x*y - 4*x - 9*y^4 + 3*y^3 - 3*y + 19)
  unfold e0
  linear_combination (-34*x^4 - 38*x^3 - 8*x^2 - 208*x + y^3*(-125*x^4 + 855*x^3 - 1028*x^2 - 1467*x - 369) + y^2*(-220*x^4 + 637*x^3 + 686*x^2 + 153*x - 3) + y*(-145*x^4 + 115*x^3 + 311*x^2 + 177*x + 33) - 93)*hy + (x^7*(-2000000*y^3 - 3520000*y^2 - 2320000*y - 544000) + x^6*(12380000*y^3 + 7904000*y^2 + 332000*y - 961600) + x^5*(1429000*y^3 + 33414400*y^2 + 16594600*y + 1920720) + x^4*(-94688350*y^3 - 34564400*y^2 - 1118390*y - 426188) + x^3*(35801750*y^3 - 71091386*y^2 - 33085610*y - 5663308) + x^2*(186159874*y^3 + 45901888*y^2 + 458452*y + 12112756) + x*(205*y^4 - 83543244*y^3 + 29378736*y^2 + 15819286*y + 8419944) - 737*y^4 - 67250510*y^3 - 546778*y^2 + 6014304*y - 16949230)*hx

def e1 (x y : B) := 196*x^2*y^4 - 23*x^2*y^3 - 19*x^2*y^2 - 2*x^2*y + 2*x^2 - 115*x*y^4 + x*y^3 + 23*x*y^2 - x*y - 90*y^4 + 5*y^3 + 14*y^2 - 1

set_option maxHeartbeats 2500000 in
theorem unit1 : IsUnit (e1 T β) := by
  let x := T
  let y := β
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  have hy : y^5=2*(20*x^2+11*x-45)^3 := β_relation
  change IsUnit (e1 x y)
  apply IsUnit.of_mul_eq_one (x^2*y^4 + 2*x^2*y^2 + 4*x^2 - 40*x*y^4 - 9*x*y^3 + x*y^2 - x*y + 2*x - 18*y^4 - 4*y^3 - 9)
  unfold e1
  linear_combination (-48*x^4 + 33*x^3 + 71*x^2 - 105*x + y^3*(196*x^4 - 7955*x^3 + 982*x^2 + 5670*x + 1620) + y^2*(-23*x^4 - 843*x^3 + 630*x^2 + 1052*x + 270) + y*(373*x^4 + 956*x^3 - 776*x^2 - 1113*x - 272) - 56)*hy + (x^7*(3136000*y^3 - 368000*y^2 + 5968000*y - 768000) + x^6*(-125241600*y^3 - 13727200*y^2 + 19175200*y + 28800) + x^5*(-81108480*y^3 + 2966040*y^2 - 29284840*y + 4929440) + x^4*(671276432*y^3 + 84150374*y^2 - 97377514*y - 2955656) + x^3*(90178118*y^3 - 25678350*y^2 + 64213476*y - 11390138) + x^2*(-1077024600*y^3 - 147816902*y^2 + 149659114*y + 11025158) + x*(748*y^4 + 226354422*y^3 + 57226428*y^2 - 67347460*y + 8760168) - 828*y^4 + 295245041*y^3 + 49207626*y^2 - 49572000*y - 10206008)*hx

def e2 (x y : B) := 18*x^2*y^3 + 9*x^2*y^2 + 3*x^2*y + 17*x*y^3 + 13*x*y^2 + 6*x*y + 2*x + 4*y^3 + 4*y^2 + 2*y + 1

set_option maxHeartbeats 2500000 in
theorem unit2 : IsUnit (e2 T β) := by
  let x := T
  let y := β
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  have hy : y^5=2*(20*x^2+11*x-45)^3 := β_relation
  change IsUnit (e2 x y)
  apply IsUnit.of_mul_eq_one (-x^2*y^4 - 9*x^2*y^3 - 4*x^2*y^2 + x^2*y + 40*x*y^4 - 4*x*y^3 - 4*x*y^2 + 4*x*y + 18*y^4 - y^2 + 2*y - 1)
  unfold e2
  linear_combination (-156*x^4 - 179*x^3 + 102*x^2 + 139*x + y^2*(-18*x^4 + 703*x^3 + 1000*x^2 + 466*x + 72) + y*(-171*x^4 + 122*x^3 + 574*x^2 + 378*x + 72) + 32)*hy + (x^7*(-288000*y^2 - 2736000*y - 2496000) + x^6*(11060800*y^2 + 173600*y - 4486400) + x^5*(24605040*y^2 + 22744280*y + 10983680) + x^4*(-32541396*y^2 + 4523558*y + 17314768) + x^3*(-72644278*y^2 - 51522984*y - 17209946) + x^2*(19823936*y^2 - 13977362*y - 19670304) + x*(-45*y^4 - 3*y^3 + 49061697*y^2 + 33023698*y + 9391948) - 22*y^4 - 2*y^3 + 13122001*y^2 + 13122000*y + 5832002)*hx

def e3 (x y : B) := -x^2*y^4 + 9*x^2*y^3 + 3*x^2*y^2 + 40*x*y^4 + 4*x*y^3 - x*y^2 + 18*y^4 - y^2 - 1

set_option maxHeartbeats 2500000 in
theorem unit3 : IsUnit (e3 T β) := by
  let x := T
  let y := β
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  have hy : y^5=2*(20*x^2+11*x-45)^3 := β_relation
  change IsUnit (e3 x y)
  apply IsUnit.of_mul_eq_one (-115*x^2*y^4 + x^2*y^3 + 23*x^2*y^2 - 10*x^2*y + 4*x^2 + 187*x*y^4 - 40*x*y^3 - x*y^2 + 106*y^4 - 18*y^3 - 5*y^2 + 2*y - 1)
  unfold e3
  linear_combination (220*x^4 - 438*x^3 - 246*x^2 + 118*x + y^3*(115*x^4 - 4787*x^3 + 5304*x^2 + 7606*x + 1908) + y^2*(-1036*x^4 + 1303*x^3 + 138*x^2 - 1016*x - 324) + y*(-359*x^4 + 1241*x^3 + 303*x^2 - 583*x - 196) + 54)*hy + (x^7*(1840000*y^3 - 16576000*y^2 - 5744000*y + 3520000) + x^6*(-75396000*y^3 + 10073600*y^2 + 16122400*y - 4720000) + x^5*(26813000*y^3 + 90226880*y^2 + 43559320*y - 24304800) + x^4*(520089490*y^3 - 100753952*y^2 - 92702458*y + 29172280) + x^3*(-226210454*y^3 - 122855022*y^2 - 70543870*y + 41614444) + x^2*(-974911158*y^3 + 217567624*y^2 + 155872080*y - 51331316) + x*(-25*y^4 + 435723298*y^3 - 23765390*y^2 - 8614354*y - 5394600) + 119*y^4 + 347732984*y^3 - 59049006*y^2 - 35720998*y + 9841500)*hx

def e4 (x y : B) := 19*x^2*y^4 - 9*x^2*y^3 - 4*x^2*y^2 - 2*x^2 - 23*x*y^4 + 5*x*y^3 + 5*x*y^2 - 2*x - 14*y^4 + 4*y^3 + 3*y^2 + 5

set_option maxHeartbeats 2500000 in
theorem unit4 : IsUnit (e4 T β) := by
  let x := T
  let y := β
  have hx : x^3+x^2-2*x-1=0 := cubic_T
  have hy : y^5=2*(20*x^2+11*x-45)^3 := β_relation
  change IsUnit (e4 x y)
  apply IsUnit.of_mul_eq_one (-336*x^2*y^4 - 113*x^2*y^3 - 42*x^2*y^2 - 16*x^2*y - 6*x^2 + 383*x*y^4 + 107*x*y^3 + 15*x*y^2 + 2*x*y - 2*x + 237*y^4 + 70*y^3 + 15*y^2 + 4*y + 1)
  unfold e4
  linear_combination (526*x^4 - 932*x^3 - 58*x^2 + 686*x + y^3*(-6384*x^4 + 15005*x^3 + 398*x^2 - 10813*x - 3318) + y^2*(877*x^4 - 495*x^3 - 1111*x^2 - 391*x - 32) + y*(1563*x^4 - 3489*x^3 - 60*x^2 + 2557*x + 781) + 214)*hy + (x^7*(-102144000*y^3 + 14032000*y^2 + 25008000*y + 8416000) + x^6*(173686400*y^3 + 1200800*y^2 - 39568800*y - 9441600) + x^5*(621301920*y^3 - 85962760*y^2 - 149594040*y - 48429680) + x^4*(-1199816328*y^3 + 11229534*y^2 + 279420466*y + 73442052) + x^3*(-845047082*y^3 + 153015346*y^2 + 201383526*y + 66087424) + x^2*(2246477512*y^3 - 38686140*y^2 - 528524734*y - 145102336) + x*(870*y^4 - 317807236*y^3 - 55318838*y^2 + 76958138*y + 18419420) - 1232*y^4 - 604705866*y^3 - 5832078*y^2 + 142337230*y + 39001496)*hx

end Fermat75.DescentD4
end

noncomputable section
namespace Fermat75.DescentD4.Dyadic
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

def q : R := ⟨t, prime.valuation_le_one (K := K) τ⟩
def θ := ρ q

theorem θ_eq : θ^3+θ^2-1 = 0 := by
  have h : q^3+q^2-2*q-1=0 := by
    apply Subtype.ext
    exact cubic
  have H := congrArg ρ h
  rw [map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,char_two,zero_mul,sub_zero,
    map_one,map_zero] at H
  exact H

def Lift (x : S) := res x = 1 ∧ ∃ u : Oˣ, ψ x = ((u : O) : L)

theorem Lift.mul {x y : S} (hx : Lift x) (hy : Lift y) : Lift (x*y) := by
  obtain ⟨hx,u,hu⟩ := hx
  obtain ⟨hy,v,hv⟩ := hy
  exact ⟨by rw [map_mul,hx,hy,mul_one],u*v,by rw [map_mul,hu,hv];rfl⟩

theorem lift_one : Lift 1 := ⟨map_one _,1,map_one _⟩

def combine (a b c d e : R) : S := j a+j b*π+j c*π^2+j d*π^3+j e*π^4

theorem combine_spec (a b c d e : R) :
    res (combine a b c d e) = ρ a ∧ digit 1 (combine a b c d e) = ρ b ∧
    digit 3 (combine a b c d e) = ρ d := by
  have he : combine a b c d e = AdjoinRoot.mk g
      (C a+C b*X+C c*X^2+C d*X^3+C e*X^4) := by
    simp only [map_add,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
    rfl
  rw [he]
  change digit 0 _ = _ ∧ _
  rw [digit_mk _ (by decide),digit_mk _ (by decide : 1 < 5),digit_mk _ (by decide : 3 < 5)]
  norm_num [coeff_add,coeff_mul_X_pow',coeff_mul_X,coeff_C]

theorem ψq : ψ (j q) = (T:L) := AdjoinRoot.lift_of root_g
theorem ψπ : ψ π = (β:L) := AdjoinRoot.lift_root root_g

def a0 : S := e0 (j q) π

theorem row0 : Lift a0 ∧ digit 1 a0 = 1 := by
  have h : a0 = combine (-2*q - 1) (2*q^2 - 6*q - 3) (1 - 5*q^2) (-19*q^2 + 23*q + 14) (-25*q^2 + 81*q + 41) := by
    unfold a0 e0 combine
    simp only [map_one,map_ofNat,map_neg,map_sub,map_add,map_mul,map_pow]
    ring
  have hu : ψ a0 = ((e0 T β : O) : L) := by
    unfold a0 e0
    simp only [map_mul,map_add,map_sub,map_neg,map_one,map_pow,map_ofNat,ψq,ψπ]
  obtain ⟨h0,h1,h3⟩ := combine_spec (-2*q - 1) (2*q^2 - 6*q - 3) (1 - 5*q^2) (-19*q^2 + 23*q + 14) (-25*q^2 + 81*q + 41)
  refine ⟨⟨?_,unit0.unit,hu⟩,?_⟩
  · rw [h,h0]
    simp only [map_one,map_mul,map_sub,map_neg,map_ofNat,show ρ q = θ from rfl]
    linear_combination (-θ - 1)*char_two
  · rw [h,h1]
    simp only [map_mul,map_sub,map_pow,map_ofNat,show ρ q = θ from rfl]
    linear_combination (θ^2 - 3*θ - 2)*char_two

def a1 : S := e1 (j q) π

theorem row1 : Lift a1 ∧ digit 1 a1 = θ := by
  have h : a1 = combine (2*q^2 - 1) (-2*q^2 - q) (-19*q^2 + 23*q + 14) (-23*q^2 + q + 5) (196*q^2 - 115*q - 90) := by
    unfold a1 e1 combine
    simp only [map_one,map_ofNat,map_neg,map_sub,map_add,map_mul,map_pow]
    ring
  have hu : ψ a1 = ((e1 T β : O) : L) := by
    unfold a1 e1
    simp only [map_mul,map_add,map_sub,map_one,map_pow,map_ofNat,ψq,ψπ]
  obtain ⟨h0,h1,h3⟩ := combine_spec (2*q^2 - 1) (-2*q^2 - q) (-19*q^2 + 23*q + 14) (-23*q^2 + q + 5) (196*q^2 - 115*q - 90)
  refine ⟨⟨?_,unit1.unit,hu⟩,?_⟩
  · rw [h,h0]
    simp only [map_one,map_mul,map_sub,map_pow,map_ofNat,show ρ q = θ from rfl]
    linear_combination (θ^2 - 1)*char_two
  · rw [h,h1]
    simp only [map_mul,map_sub,map_neg,map_pow,map_ofNat,show ρ q = θ from rfl]
    linear_combination (-θ^2 - θ)*char_two

def a2 : S := e2 (j q) π

theorem row2 : Lift a2 ∧ digit 1 a2 = θ^2 := by
  have h : a2 = combine (2*q + 1) (3*q^2 + 6*q + 2) (9*q^2 + 13*q + 4) (18*q^2 + 17*q + 4) (0) := by
    unfold a2 e2 combine
    simp only [map_one,map_zero,map_ofNat,map_add,map_mul,map_pow]
    ring
  have hu : ψ a2 = ((e2 T β : O) : L) := by
    unfold a2 e2
    simp only [map_mul,map_add,map_one,map_pow,map_ofNat,ψq,ψπ]
  obtain ⟨h0,h1,h3⟩ := combine_spec (2*q + 1) (3*q^2 + 6*q + 2) (9*q^2 + 13*q + 4) (18*q^2 + 17*q + 4) (0)
  refine ⟨⟨?_,unit2.unit,hu⟩,?_⟩
  · rw [h,h0]
    simp only [map_one,map_mul,map_add,map_ofNat,show ρ q = θ from rfl]
    linear_combination (θ)*char_two
  · rw [h,h1]
    simp only [map_mul,map_add,map_pow,map_ofNat,show ρ q = θ from rfl]
    linear_combination (θ^2 + 3*θ + 1)*char_two

def a3 : S := e3 (j q) π

theorem row3 : Lift a3 ∧ digit 1 a3 = 0 ∧ digit 3 a3 = θ^2 := by
  have h : a3 = combine (-1) (0) (3*q^2 - q - 1) (9*q^2 + 4*q) (-q^2 + 40*q + 18) := by
    unfold a3 e3 combine
    simp only [map_one,map_zero,map_ofNat,map_neg,map_sub,map_add,map_mul,map_pow]
    ring
  have hu : ψ a3 = ((e3 T β : O) : L) := by
    unfold a3 e3
    simp only [map_mul,map_add,map_sub,map_neg,map_one,map_pow,map_ofNat,ψq,ψπ]
  obtain ⟨h0,h1,h3⟩ := combine_spec (-1) (0) (3*q^2 - q - 1) (9*q^2 + 4*q) (-q^2 + 40*q + 18)
  refine ⟨⟨?_,unit3.unit,hu⟩,?_,?_⟩
  · rw [h,h0]
    simp only [map_one,map_neg]
    linear_combination (-1)*char_two
  · rw [h,h1]
    simp only [map_zero]
  · rw [h,h3]
    simp only [map_mul,map_add,map_pow,map_ofNat,show ρ q = θ from rfl]
    linear_combination (4*θ^2 + 2*θ)*char_two

def a4 : S := e4 (j q) π

theorem row4 : Lift a4 ∧ digit 1 a4 = 0 ∧ digit 3 a4 = θ^2 + θ := by
  have h : a4 = combine (-2*q^2 - 2*q + 5) (0) (-4*q^2 + 5*q + 3) (-9*q^2 + 5*q + 4) (19*q^2 - 23*q - 14) := by
    unfold a4 e4 combine
    simp only [map_zero,map_ofNat,map_neg,map_sub,map_add,map_mul,map_pow]
    ring
  have hu : ψ a4 = ((e4 T β : O) : L) := by
    unfold a4 e4
    simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,ψq,ψπ]
  obtain ⟨h0,h1,h3⟩ := combine_spec (-2*q^2 - 2*q + 5) (0) (-4*q^2 + 5*q + 3) (-9*q^2 + 5*q + 4) (19*q^2 - 23*q - 14)
  refine ⟨⟨?_,unit4.unit,hu⟩,?_,?_⟩
  · rw [h,h0]
    simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,show ρ q = θ from rfl]
    linear_combination (-θ^2 - θ + 2)*char_two
  · rw [h,h1]
    simp only [map_zero]
  · rw [h,h3]
    simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,show ρ q = θ from rfl]
    linear_combination (-5*θ^2 + 2*θ + 2)*char_two

end Fermat75.DescentD4.Dyadic
end

noncomputable section
namespace Fermat75.DescentD4.Dyadic
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

def bit (b : Bool) : k := if b then 1 else 0

theorem bit_flip (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> simp [bit,one_add_one_eq_two,char_two]

theorem independent {a b c : Bool} (h : bit a + bit b * θ + bit c * θ^2 = 0) :
    a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c
  · exact ⟨rfl,rfl,rfl⟩
  · exfalso
    apply one_ne_zero (α := k)
    change 0 + 0 * θ + 1 * θ^2 = 0 at h
    linear_combination (θ + 1)*h + (-1)*θ_eq + (0)*char_two
  · exfalso
    apply one_ne_zero (α := k)
    change 0 + 1 * θ + 0 * θ^2 = 0 at h
    linear_combination (θ^2 + θ)*h + (-1)*θ_eq + (0)*char_two
  · exfalso
    apply one_ne_zero (α := k)
    change 0 + 1 * θ + 1 * θ^2 = 0 at h
    linear_combination (θ)*h + (-1)*θ_eq + (0)*char_two
  · exfalso
    apply one_ne_zero (α := k)
    change 1 + 0 * θ + 0 * θ^2 = 0 at h
    linear_combination (1)*h + (0)*θ_eq + (0)*char_two
  · exfalso
    apply one_ne_zero (α := k)
    change 1 + 0 * θ + 1 * θ^2 = 0 at h
    linear_combination (θ^2 + θ + 1)*h + (-θ)*θ_eq + (-θ^2 - θ)*char_two
  · exfalso
    apply one_ne_zero (α := k)
    change 1 + 1 * θ + 0 * θ^2 = 0 at h
    linear_combination (θ^2)*h + (-1)*θ_eq + (0)*char_two
  · exfalso
    apply one_ne_zero (α := k)
    change 1 + 1 * θ + 1 * θ^2 = 0 at h
    linear_combination (θ^2 + 1)*h + (-θ)*θ_eq + (-θ^2 - θ)*char_two

theorem independent_eq {a b c d e f : Bool}
    (h : bit a + bit b * θ + bit c * θ^2 = bit d + bit e * θ + bit f * θ^2) :
    a = d ∧ b = e ∧ c = f := by
  have he : bit (a ^^ d) + bit (b ^^ e)*θ + bit (c ^^ f)*θ^2 = 0 := by
    rw [bit_flip,bit_flip,bit_flip]
    linear_combination h + (bit d + bit e * θ + bit f * θ^2)*char_two
  simpa using independent he

def useBit (b : Bool) (x : S) : S := if b then x else 1

theorem Lift.useBit {x : S} (h : Lift x) (b : Bool) : Lift (useBit b x) := by
  cases b
  · exact lift_one
  · exact h

theorem useBit_one (b : Bool) (x : S) : digit 1 (useBit b x) = bit b * digit 1 x := by
  cases b <;> simp [useBit,bit,flat_one.1]

theorem useBit_three (b : Bool) (x : S) : digit 3 (useBit b x) = bit b * digit 3 x := by
  cases b <;> simp [useBit,bit,flat_one.2]

abbrev Code := (Bool × Bool × Bool) × (Bool × Bool)
def lo (b : Bool × Bool × Bool) := useBit b.1 a0 * useBit b.2.1 a1 * useBit b.2.2 a2
def hi (b : Bool × Bool) := useBit b.1 a3 * useBit b.2 a4
def enc (b : Code) := lo b.1 * hi b.2

theorem lo_lift (b : Bool × Bool × Bool) : Lift (lo b) :=
  ((row0.1.useBit _).mul (row1.1.useBit _)).mul (row2.1.useBit _)
theorem hi_lift (b : Bool × Bool) : Lift (hi b) :=
  (row3.1.useBit _).mul (row4.1.useBit _)
theorem enc_lift (b : Code) : Lift (enc b) := (lo_lift _).mul (hi_lift _)

theorem lo_digit (b : Bool × Bool × Bool) :
    digit 1 (lo b) = bit b.1 + bit b.2.1 * θ + bit b.2.2 * θ^2 := by
  rw [lo,mul1,mul1,map_mul,(row0.1.useBit _).1,(row1.1.useBit _).1,(row2.1.useBit _).1,
    useBit_one,useBit_one,useBit_one,row0.2,row1.2,row2.2]
  ring

theorem hi_digit (b : Bool × Bool) : digit 1 (hi b) = 0 ∧
    digit 3 (hi b) = bit b.2 * θ + bit (b.1 ^^ b.2) * θ^2 := by
  rw [hi,mul1,mul3,(row3.1.useBit _).1,(row4.1.useBit _).1,useBit_one,useBit_one,
    useBit_three,useBit_three,row3.2.1,row4.2.1,row3.2.2,row4.2.2,bit_flip]
  constructor <;> ring

theorem enc_digit (b : Code) : digit 1 (enc b) = digit 1 (lo b.1) := by
  rw [enc,mul1,(hi_digit _).1,(hi_lift _).1,mul_zero,zero_add,mul_one]

theorem distinguish {u v : Code} {a b : S} (ha : Flat a) (hb : Flat b)
    (ha0 : res a = 1) (hb0 : res b = 1)
    {c : K} {z : L} (h : ψ (enc u*a) = i c * z^2 * ψ (enc v*b)) : u = v := by
  have h1 := (detect (enc_lift u).1 (enc_lift v).1 ha hb ha0 hb0 h).1
  rw [enc_digit,enc_digit,lo_digit,lo_digit] at h1
  obtain ⟨h₁,h₂,h₃⟩ := independent_eq h1
  have he : u.1 = v.1 := Prod.ext h₁ (Prod.ext h₂ h₃)
  have hn : ψ (lo v.1) ≠ 0 := by
    intro eq
    have hh := (lo_lift v.1).1
    rw [ψ_inj (eq.trans (map_zero ψ).symm),map_zero] at hh
    exact zero_ne_one hh
  rw [enc,enc,he,mul_assoc,mul_assoc (lo v.1) (hi v.2),map_mul ψ (lo v.1),map_mul ψ (lo v.1),
    mul_left_comm (i c*z^2),mul_right_inj' hn] at h
  have h3 := (detect (hi_lift u.2).1 (hi_lift v.2).1 ha hb ha0 hb0 h).2 (hi_digit _).1
  rw [(hi_digit _).2,(hi_digit _).2] at h3
  have h4 := independent_eq (a := false) (d := false) (b := u.2.2) (e := v.2.2)
    (c := u.2.1 ^^ u.2.2) (f := v.2.1 ^^ v.2.2) (by simpa [bit] using h3)
  refine Prod.ext he (Prod.ext ?_ h4.2.1)
  have hh := h4.2.2
  rw [h4.2.1] at hh
  simpa using hh

end Fermat75.DescentD4.Dyadic
end

noncomputable section
namespace Fermat75.DescentD4.Dyadic
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

theorem multiplier (b : Code) : ∃ x : Lˣ,
    normSC K L (↑x) = 1 ∧ push (principal L) (↑x) = 1 ∧
    ∃ c : K, (x:L) = i c * ψ (enc b) := by
  obtain ⟨u,hu⟩ := (enc_lift b).2
  let a := Units.map (NumberField.RingOfIntegers.norm K) u
  let v := Units.map (algebraMap (𝓞 K) O : (𝓞 K) →* O) a * u
  refine ⟨incl L v,?_,?_,(a.val:K),?_⟩
  · apply square_norm
    change IsSquare (Algebra.norm K (algebraMap O L (v:O)))
    have he : Units.map (NumberField.RingOfIntegers.norm K) v = a^6 := by
      unfold v
      rw [map_mul]
      conv_rhs => rw [pow_succ]
      congr 1
      apply Units.ext
      change NumberField.RingOfIntegers.norm K (algebraMap (𝓞 K) O (a : 𝓞 K)) = _
      rw [NumberField.RingOfIntegers.norm_algebraMap,relative_degree,Units.val_pow_eq_pow_val]
    have ht : Algebra.norm K (algebraMap O L (v : O)) = (↑a.val : K)^6 := by
      have h := congrArg (fun w : (𝓞 K)ˣ => (↑w.val:K)) he
      change (↑(NumberField.RingOfIntegers.norm K (v:O)) : K) = (↑((a^6).val) : K) at h
      rw [NumberField.RingOfIntegers.coe_norm,Units.val_pow_eq_pow_val,NumberField.RingOfIntegers.coe_eq_algebraMap (a.val^6),map_pow] at h
      exact h
    rw [ht,show (6 : ℕ) = 3*2 from rfl,pow_mul]
    exact IsSquare.sq _
  · have hp : principal L (incl L v) = 1 := by
      apply Units.ext
      change FractionalIdeal.spanSingleton O⁰ (algebraMap O L v.val) = 1
      rw [← FractionalIdeal.coeIdeal_span_singleton,Ideal.span_singleton_eq_top.mpr v.isUnit]
      rw [FractionalIdeal.coeIdeal_top]
    rw [push_mk,hp]
    exact QuotientGroup.mk_one _
  · change algebraMap O L (algebraMap (𝓞 K) O a.val * ↑u) = _
    rw [map_mul,← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 K) K L,hu]

def shift (b : Code) : Lˣ := (multiplier b).choose

def pack (b : Code) (x : Global K L) : Global K L :=
  ⟨↑(shift b) * x.val,by
    obtain ⟨h1,h2,_⟩ := (multiplier b).choose_spec
    unfold shift
    rw [map_mul,map_mul,h1,h2,x.prop.1,x.prop.2,one_mul]
    exact ⟨rfl,one_mul _⟩⟩

theorem pack_eq {u v : K[X]} {hu : Represents d4 u} {hv : Represents d4 v} {b d : Code}
    (h : pack b (globalValue hu) = pack d (globalValue hv)) :
    b = d ∧ globalValue hu = globalValue hv := by
  let x := shift b * Units.mk0 (value d4 u) (value_ne hu)
  let y := shift d * Units.mk0 (value d4 v) (value_ne hv)
  have e : (↑y : SC Lˣ) = ↑x := by
    change (↑(shift d * _) : SC Lˣ) = ↑(shift b * _)
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul]
    exact congrArg Subtype.val h.symm
  obtain ⟨w,hw⟩ := QuotientGroup.eq.mp e
  have hx : x = y*w^2 := by rw [show w^2 = y⁻¹*x from hw,mul_inv_cancel_left]
  have he : (shift b : L) * value d4 u = (shift d : L) * value d4 v * (w:L)^2 :=
    congrArg Units.val hx
  obtain ⟨cb,hb⟩ := (multiplier b).choose_spec.2.2
  obtain ⟨cd,hd⟩ := (multiplier d).choose_spec.2.2
  obtain ⟨c,z,a,ha,h0,hv₁⟩ := local_form (local_value hu)
  obtain ⟨r,t,a',ha',h0',hv₂⟩ := local_form (local_value hv)
  have hn : i cb * i c * z^2 ≠ 0 := by
    have hm := mul_ne_zero (shift b).ne_zero (value_ne hu)
    unfold shift at hm
    rw [hb,hv₁] at hm
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hm))
      (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hm))))
        (right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hm)))
  unfold shift at he
  rw [hb,hd,hv₁,hv₂] at he
  have be : b = d := by
    refine distinguish ha ha' h0 h0' (c := (cd*r)/(cb*c)) (z := (t*w.val)/z) ?_
    apply mul_left_cancel₀ hn
    rw [map_div₀,map_mul i,map_mul i,div_pow,map_mul ψ,map_mul ψ]
    have hnm := left_ne_zero_of_mul hn
    have hz0 : z ≠ 0 := fun e => (right_ne_zero_of_mul hn) (by simp [e])
    have hc0 := left_ne_zero_of_mul hnm
    have hc1 := right_ne_zero_of_mul hnm
    rw [show i cb*i c*z^2 * (i cd*i r/(i cb*i c)*((t*w.val)^2/z^2)*(ψ (enc d)*ψ a')) =
        (i cd*i r)*(t*w.val)^2*(ψ (enc d)*ψ a') by field_simp]
    linear_combination he
  subst d
  exact ⟨rfl,Subtype.ext (mul_left_cancel (show (↑(shift b) : SC Lˣ) * (globalValue hu).val =
    ↑(shift b) * (globalValue hv).val from congrArg Subtype.val h))⟩

def Image : Set (Global K L) := Set.range (fun u : {u // Represents d4 u} => globalValue u.prop)

theorem image_bound : Nat.card Image ≤ 2 * Nat.card (ClTwo L) := by
  let := finite_global
  let m : Code × Image → Global K L := fun x => pack x.1 x.2.val
  have hm : Function.Injective m := by
    rintro ⟨b,⟨_,⟨u,hu⟩,rfl⟩⟩ ⟨d,⟨_,⟨v,hv⟩,rfl⟩⟩ h
    obtain ⟨h₁,h₂⟩ := pack_eq (hu := hu) (hv := hv) (b := b) (d := d) h
    exact Prod.ext h₁ (Subtype.ext h₂)
  have h := (Nat.card_le_card_of_injective m hm).trans global_bound
  rw [Nat.card_prod,show Nat.card Code = 32 by simp [Code]] at h
  omega

theorem one_represents : Represents d4 1 :=
  ⟨monic_one,by simp,isCoprime_one_left,0,one_dvd _⟩

theorem generated (hc : Nat.card (ClTwo L) = 1) (u : K[X]) (hu : Represents d4 u) :
    Same d4 u 1 ∨ Same d4 u (X-1) := by
  let := finite_global
  let P : Image := ⟨globalValue generator_represents,⟨X-1,generator_represents⟩,rfl⟩
  let Z : Image := ⟨globalValue one_represents,⟨1,one_represents⟩,rfl⟩
  let m : Bool → Image := fun b => if b then P else Z
  have hn : P ≠ Z := fun e => generator_nontrivial (same_of_eq (hu := generator_represents) (hv := one_represents) (congrArg Subtype.val e))
  have hi : Function.Injective m := by
    intro x y
    cases x <;> cases y <;> simp [m,hn,Ne.symm hn]
  have hs : Function.Surjective m := by
    refine ((Nat.bijective_iff_injective_and_card m).mpr
      ⟨hi,le_antisymm (Nat.card_le_card_of_injective m hi) ?_⟩).2
    simpa [hc] using image_bound
  obtain ⟨b,hb⟩ := hs ⟨globalValue hu,⟨u,hu⟩,rfl⟩
  cases b
  · exact Or.inl (same_of_eq (hu := hu) (hv := one_represents) (congrArg Subtype.val hb.symm))
  · exact Or.inr (same_of_eq (hu := hu) (hv := generator_represents) (congrArg Subtype.val hb.symm))

theorem bound_of_class (hc : Nat.card (ClTwo L) = 1) : TwoClasses d4 :=
  twoClasses_of_generator (generated hc)

theorem bound_of_small_primes
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → Ideal.absNorm I.val ≤ cutoff →
      ∃ J : (Ideal O)⁰, Submodule.IsPrincipal (I.val * J.val ^ 2 : Ideal O)) : TwoClasses d4 :=
  bound_of_class (class_two_of_principal_multiples h)

end Fermat75.DescentD4.Dyadic
end
