import Conjectures.Goldbach.Anon16Fermat7p5.Part7Packing
import Conjectures.Goldbach.Anon16Fermat7p5.Part7Image
import Conjectures.Goldbach.Anon16Fermat7p5.Part7Numeric

noncomputable section
namespace Fermat75.DescentD4
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

/-- Absolute polynomial of the integral generator. -/
def absolutePoly : ℚ[X] := X^15 + 193838*X^10 + 1776*X^5 - 8

theorem fifth : α^5 = 84428*(T:L)^2 + 46854*(T:L) - 189708 := by
  have he : α^5 = 2*(20*(T:L)^2+11*(T:L)-45)^3 := by
    have h := congrArg (algebraMap O L) β_relation
    rw [map_pow,map_mul,map_ofNat,map_pow,map_sub,map_add,map_mul,map_ofNat,map_pow,
      map_mul,map_ofNat,map_ofNat] at h
    exact h
  have ht : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_sub,map_one,map_zero] using
      congrArg (algebraMap O L) cubic_T
  rw [he]
  linear_combination (16000*(T:L)^3+10400*(T:L)^2-71880*(T:L)-7458)*ht

theorem gen_abs : Algebra.adjoin ℚ {α} = ⊤ := by
  let S := Algebra.adjoin ℚ {α}
  have hα : α ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have ht : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_sub,map_one,map_zero] using
      congrArg (algebraMap O L) cubic_T
  have ht' : (T:L) ∈ S := by
    have he : (T:L) = algebraMap ℚ L ((-1:ℚ)/21176246) *
        (21107*(α^5)^2+4091338551*α^5+24618980) := by
      rw [map_div₀,map_neg,map_one,map_ofNat,fifth]
      field_simp
      linear_combination (150452536192688*(T:L)+16537162266880)*ht
    rw [he]
    exact mul_mem (S.algebraMap_mem _) (add_mem (add_mem
      (mul_mem (ofNat_mem _ _) (pow_mem (pow_mem hα _) _))
        (mul_mem (ofNat_mem _ _) (pow_mem hα _))) (ofNat_mem _ _))
  have hK (x : K) : algebraMap K L x ∈ S := by
    have hr : algebraMap K L (AdjoinRoot.root Fermat75.f) ∈ S := by
      have e : algebraMap K L (AdjoinRoot.root Fermat75.f) = 2 - (T:L) := by
        change _ = 2 - algebraMap K L (2 - AdjoinRoot.root Fermat75.f)
        rw [map_sub,map_ofNat,sub_sub_cancel]
      rw [e]
      exact sub_mem (ofNat_mem S _) ht'
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    induction p using Polynomial.induction_on with
    | C a =>
      rw [AdjoinRoot.mk_C]
      exact (show algebraMap K L (algebraMap ℚ K a) ∈ S by
        rw [← IsScalarTower.algebraMap_apply];exact S.algebraMap_mem a)
    | add a b ha hb => rw [map_add,map_add];exact add_mem ha hb
    | monomial n a h =>
      rw [pow_succ,← mul_assoc,map_mul,map_mul (algebraMap K L),AdjoinRoot.mk_X]
      exact mul_mem h hr
  have htK : Algebra.adjoin K {α} = ⊤ := primitive_generator
  rw [Algebra.adjoin_singleton_eq_range_aeval] at htK
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨p,rfl⟩ := (show z ∈ (aeval (R := K) α).range by rw [htK];trivial)
  change aeval α p ∈ S
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C];exact hK a
  | add a b ha hb => rw [map_add];exact add_mem ha hb
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,aeval_X]
    exact mul_mem h hα

theorem absolute_minpoly : minpoly ℚ α = absolutePoly := by
  have ha : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
  let B := PowerBasis.ofAdjoinEqTop ha gen_abs
  have hd : (minpoly ℚ α).natDegree = 15 :=
    B.natDegree_minpoly.trans (B.finrank.symm.trans absolute_degree)
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ha)
    (by unfold absolutePoly; monicity!)
  · apply minpoly.dvd
    have ht : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0 := by
      simpa only [map_add,map_mul,map_pow,map_ofNat,map_sub,map_one,map_zero] using
        congrArg (algebraMap O L) cubic_T
    simp only [absolutePoly,map_sub,map_add,map_mul,map_ofNat,map_pow,aeval_X]
    rw [show 15 = 5*3 by decide,show 10 = 5*2 by decide,pow_mul,pow_mul,fifth]
    linear_combination (601810144770752*(T:L)^3+400128045986656*(T:L)^2-
      1315545397994032*(T:L)-148634750418904)*ht
  · rw [hd];unfold absolutePoly;compute_degree!

/-- Only a short element in each prime ideal is required. Its complementary
factor has strictly smaller norm, so need not be factored in the certificate. -/
def Short (P : Ideal O) : Prop :=
  ∃ x ∈ P, x ≠ 0 ∧ (Algebra.norm ℤ x).natAbs < Ideal.absNorm P ^ 2

private theorem extend_primes {n : ℕ}
    (h : ∀ I : (Ideal O)⁰, I.val.IsPrime → Ideal.absNorm I.val < n → cls2 I = 1)
    (M : Ideal O) : ∀ hm : M ∈ (Ideal O)⁰, Ideal.absNorm M < n → cls2 ⟨M,hm⟩ = 1 := by
  induction M using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro hm; exact (nonZeroDivisors.ne_zero hm rfl).elim
  | h₂ M hu =>
    intro hm _
    have he : (⟨M,hm⟩ : (Ideal O)⁰) = 1 :=
      Subtype.ext ((Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm)
    rw [he,map_one]
  | h₃ M P hm hp hind =>
    intro hpm hlt
    let A : (Ideal O)⁰ := ⟨M,mem_nonZeroDivisors_of_ne_zero hm⟩
    let B : (Ideal O)⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩
    have hl (U : Ideal O) (hu : U ∣ P*M) : Ideal.absNorm U < n :=
      lt_of_le_of_lt (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors ⟨_,hpm⟩)
        (map_dvd Ideal.absNorm hu)) hlt
    have hA : cls2 A = 1 := hind A.prop (hl _ (dvd_mul_left _ _))
    have hB : cls2 B = 1 :=
      h B (Ideal.isPrime_of_prime hp)
        (hl _ (dvd_mul_right _ _))
    change cls2 (B*A) = 1
    rw [map_mul,hA,hB,one_mul]

def ShortPrimes : Prop :=
  ∀ I : (Ideal O)⁰, I.val.IsPrime → Ideal.absNorm I.val ≤ 1145500 → Short I.val

theorem class_of_short (h : ShortPrimes) : Nat.card (ClTwo L) = 1 := by
  suffices ∀ I : (Ideal O)⁰, I.val.IsPrime → Ideal.absNorm I.val ≤ 1145500 → cls2 I = 1 by
    have hD : |NumberField.discr L| ≤ 35309406125000000000000 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast discriminant_bound
    have hall (x : ClModTwo) : x = 1 := by
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ x
      obtain ⟨I,rfl,hI⟩ := Packing.smallIdeal absolute_degree hD y
      exact extend_primes (n := 1145501) (fun M hp hn => this M hp (by omega))
        I.val I.prop (by omega)
    let _ : Subsingleton ClModTwo := ⟨fun x y => (hall x).trans (hall y).symm⟩
    rw [class_square_card]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  intro I
  induction I using (measure (fun I : (Ideal O)⁰ => Ideal.absNorm I.val)).wf.induction with
  | h I ih =>
    intro hi hn
    obtain ⟨x,hx,h0,hs⟩ := h I hi hn
    obtain ⟨J,hJ⟩ := Ideal.dvd_span_singleton.mpr hx
    have hne : I.val * J ≠ 0 := by
      rw [← hJ]
      exact mt Ideal.span_singleton_eq_bot.mp h0
    rw [← Ideal.absNorm_span_singleton,hJ,map_mul,sq] at hs
    have hlt : Ideal.absNorm J < Ideal.absNorm I.val := Nat.lt_of_mul_lt_mul_left hs
    have small := extend_primes (n := Ideal.absNorm I.val)
      (fun M hp hM => ih M hM hp (hM.le.trans hn))
    let A : (Ideal O)⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul hne)⟩
    have he : ClassGroup.mk0 (I*A) = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨x,hJ.symm⟩
    have he' : cls2 (I*A) = 1 := by
      change (↑(ClassGroup.mk0 (I*A)) : ClModTwo) = 1
      rw [he,QuotientGroup.mk_one]
    rw [map_mul,show cls2 A = 1 from small J A.prop hlt,mul_one] at he'
    exact he'

theorem bound_of_short (h : ShortPrimes) : TwoClasses d4 :=
  Dyadic.bound_of_class (class_of_short h)

end Fermat75.DescentD4
end

noncomputable section
namespace Fermat75.DescentD4
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

/-- This change of integral generator makes the absolute polynomial small.
The index of the new power order is supported at 2. -/
def γ : O := β * (1 + 2*T)

theorem fifth_gamma : γ^5 = -2*T-4 := by
  rw [γ,mul_pow,β_relation]
  linear_combination
    (512000*T^8 + 1612800*T^7 - 188160*T^6 - 4517056*T^5 - 3069344*T^4 +
     2200032*T^3 + 3276704*T^2 + 1324356*T + 182246) * cubic_T

theorem gamma_gen : Algebra.adjoin ℚ {(γ:L)} = ⊤ := by
  let S := Algebra.adjoin ℚ {(γ:L)}
  have hγ : (γ:L) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have ht : (T:L) ∈ S := by
    have e : (T:L) = algebraMap ℚ L ((-1:ℚ)/2) * ((γ:L)^5+4) := by
      have h := congrArg (algebraMap O L) fifth_gamma
      simp only [map_pow,map_mul,map_neg,map_ofNat,map_sub] at h
      rw [map_div₀,map_neg,map_one,map_ofNat]
      field_simp
      linear_combination h
    rw [e]
    exact mul_mem (S.algebraMap_mem _) (add_mem (pow_mem hγ _) (ofNat_mem _ _))
  have he : β = γ * (-4*T^2-2*T+9) := by
    unfold γ
    linear_combination 8*β*cubic_T
  rw [← top_le_iff,← gen_abs]
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff.mp hx,show α = (β:L) from rfl,he]
  simp only [map_mul,map_pow,map_sub,map_add,map_neg,map_ofNat]
  exact mul_mem hγ (add_mem (sub_mem (mul_mem (neg_mem (ofNat_mem _ _)) (pow_mem ht _))
    (mul_mem (ofNat_mem _ _) ht)) (ofNat_mem _ _))

def smallPoly : ℤ[X] := X^15 + 10*X^10 + 24*X^5 + 8

theorem small_zero : aeval γ smallPoly = 0 := by
  simp only [smallPoly,map_add,map_mul,map_pow,map_ofNat,aeval_X]
  rw [show 15 = 5*3 by decide,show 10 = 5*2 by decide,pow_mul,pow_mul,fifth_gamma]
  linear_combination -8*cubic_T

theorem gamma_minpoly : minpoly ℚ (γ:L) = smallPoly.map (algebraMap ℤ ℚ) := by
  have ha : IsIntegral ℚ (γ:L) := Algebra.IsIntegral.isIntegral _
  let B := PowerBasis.ofAdjoinEqTop ha gamma_gen
  have hd : (minpoly ℚ (γ:L)).natDegree = 15 :=
    B.natDegree_minpoly.trans (B.finrank.symm.trans absolute_degree)
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ha)
    ((show smallPoly.Monic by unfold smallPoly; monicity!).map _)
  · apply minpoly.dvd
    rw [← map_aeval_eq_aeval_map (ψ := algebraMap O L) (by exact Subsingleton.elim _ _),
      small_zero,map_zero]
  · rw [hd]
    exact natDegree_map_le.trans (by unfold smallPoly; compute_degree!)

theorem gamma_norm (H : ℤ[X]) :
    Algebra.norm ℤ (aeval γ H) = resultant smallPoly H 15 H.natDegree := by
  classical
  let A := H.map (algebraMap ℤ ℚ)
  let pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (γ:L) : IsIntegral ℚ _)
    gamma_gen
  let E := AlgebraicClosure ℚ
  let ι := algebraMap ℚ E
  have he : minpoly ℚ pb.gen = smallPoly.map (algebraMap ℤ ℚ) := gamma_minpoly
  have hm : (minpoly ℚ pb.gen).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)
  have hd : (minpoly ℚ pb.gen).natDegree = 15 :=
    pb.natDegree_minpoly.trans (pb.finrank.symm.trans absolute_degree)
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  change _ = algebraMap ℤ ℚ (resultant smallPoly H 15 H.natDegree)
  have hv : ((aeval γ H : O) : L) = aeval pb.gen A :=
    map_aeval_eq_aeval_map (ψ := algebraMap O L) (φ := algebraMap ℤ ℚ)
      (Subsingleton.elim _ _) H γ
  rw [hv,← resultant_map_map,← he,← hd]
  apply ι.injective
  have hr : ι (resultant (minpoly ℚ pb.gen) A (minpoly ℚ pb.gen).natDegree H.natDegree) =
      (((minpoly ℚ pb.gen).aroots E).map (fun z => aeval z A)).prod := by
    have h := resultant_eq_prod_eval ((minpoly ℚ pb.gen).map ι) (A.map ι) H.natDegree
      (natDegree_map_le.trans natDegree_map_le) (IsAlgClosed.splits _)
    rw [hm.natDegree_map,resultant_map_map,(hm.map ι).leadingCoeff,one_pow,one_mul] at h
    simpa only [ι,aroots_def,eval_map_algebraMap] using h
  unfold ι at hr ⊢
  rw [hr,Algebra.norm_eq_prod_embeddings]
  let e : (L →ₐ[ℚ] E) ≃ {z // z ∈ (minpoly ℚ pb.gen).aroots E} := pb.liftEquiv'
  rw [Fintype.prod_equiv e (fun σ => σ (aeval pb.gen A)) (fun z => aeval z.val A) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
      Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr]
    exact nodup_roots (minpoly.irreducible (show IsIntegral ℚ pb.gen from
      Algebra.IsIntegral.isIntegral _)).separable.map
  · intro σ
    rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,aeval_algHom_apply]

end Fermat75.DescentD4
end

/- Adapted from the local Part5C3Det checker for the D4 generator. -/
noncomputable section
namespace Fermat75.DescentD4.Cert
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

open Polynomial

def quart {R : Type} [CommRing R] (a b c d e x : R) := a+x*(b+x*(c+x*(d+x*e)))

def quint {R : Type} [CommRing R] (a b c d e w : R) :=
  a^5 + e^5*w^4 + w^3*(d^5+5*(b*d^2*e^2+c^2*d*e^2) - 5*(a*d*e^3+b*c*e^3+c*d^3*e)) +
    w^2*(c^5+5*(a^2*c*e^2+a^2*d^2*e+a*b^2*e^2+a*c^2*d^2+b^2*c^2*e+b^2*c*d^2) -
      5*(a*b*c*d*e+a*b*d^3+a*c^3*e+b^3*d*e+b*c^3*d)) +
    w*(b^5+5*(a^2*b^2*d+a^2*b*c^2)-5*(a^3*b*e+a^3*c*d+a*b^3*c))

set_option maxHeartbeats 2400000 in
theorem det_quint {R : Type} [CommRing R] (a b c d e w : R) :
    Matrix.det !![a,w*e,w*d,w*c,w*b; b,a,w*e,w*d,w*c; c,b,a,w*e,w*d;
      d,c,b,a,w*e; e,d,c,b,a] = quint a b c d e w := by
  simp [Matrix.det_succ_row_zero (n := 4),Matrix.det_succ_row_zero (n := 3),Fin.succAbove,
    Matrix.det_fin_three,Finset.sum_fin_eq_sum_range,Finset.sum_range_succ,quint]
  ring

set_option maxHeartbeats 2400000 in
theorem norm_det {R S : Type} [Field R] [Field S] [Algebra R S] [Module.Finite R S]
    {n : Nat} (b : Module.Basis (Fin n) R S) (x : S) (m : Matrix (Fin n) (Fin n) R)
    (hm : ∀ j, ∑ i, m i j • b i = x * b j) : Algebra.norm R x = m.det := by
  rw [Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,← hm]
  simp [Module.Basis.repr_self,Finsupp.single_apply]

abbrev rGamma : L := γ

set_option maxHeartbeats 2400000 in
theorem gamma_rel : γ^5 = -2*(T+2) := by rw [fifth_gamma];ring

set_option maxHeartbeats 2400000 in
theorem primGamma : Algebra.adjoin K {algebraMap O L γ} = ⊤ := by
  have hs : Algebra.adjoin ℚ {(γ:L)} ≤ (Algebra.adjoin K {(γ:L)}).restrictScalars ℚ := by
    apply Algebra.adjoin_le
    intro x h
    exact Algebra.subset_adjoin (R := K) h
  rw [gamma_gen] at hs
  exact top_unique (fun x hx => hs hx)

set_option maxHeartbeats 2400000 in
theorem norm_rel (a b c d e : K) :
    Algebra.norm K (quart (Dyadic.i a) (Dyadic.i b) (Dyadic.i c) (Dyadic.i d) (Dyadic.i e)
      rGamma) = quint a b c d e (-2*(t+2)) := by
  let w := -2*(t+2)
  let B := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (algebraMap O L γ))
    primGamma
  have hd : B.dim = 5 := B.finrank.symm.trans relative_degree
  let v := B.basis.reindex (finCongr hd)
  have hv : ∀ i : Fin 5, v i = rGamma ^ (i : Nat) := by
    intro i
    rw [Module.Basis.reindex_apply,B.basis_eq_pow]
    rfl
  have hr : rGamma^5 = Dyadic.i w := by
    have h := congrArg (algebraMap O L) gamma_rel
    simp only [map_mul,map_neg,map_ofNat,map_add,map_pow] at h
    unfold w
    rw [map_mul,map_neg,map_ofNat,map_add,map_ofNat]
    exact h
  change rGamma^5 = AdjoinRoot.of d4 w at hr
  change _ = quint a b c d e w
  rw [← det_quint]
  apply norm_det v
  intro j
  fin_cases j <;>
    simp [Fin.sum_univ_succ,hv,Algebra.smul_def,quart,Dyadic.i] <;>
    try rw [← hr]
  all_goals ring

end Fermat75.DescentD4.Cert
end

/- Adapted from the local Part5C3Base checker for the D4 generator. -/
noncomputable section
namespace Fermat75.DescentD4.Cert
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

open Polynomial

set_option maxHeartbeats 2400000 in
theorem genT : Algebra.adjoin ℚ {t} = ⊤ := by
  apply top_unique
  apply le_trans (AdjoinRoot.adjoinRoot_eq_top (f := Fermat75.f)).ge
  apply Algebra.adjoin_le
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  have he : AdjoinRoot.root Fermat75.f = 2-t := by simp [t]
  rw [he]
  exact sub_mem (ofNat_mem _ _) (Algebra.subset_adjoin (Set.mem_singleton _))

def pb := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral t) genT

set_option maxHeartbeats 2400000 in
theorem mini : minpoly ℤ t = X^3+X^2-2*X-1 := by
  have hd : (minpoly ℚ t).natDegree = 3 :=
    pb.natDegree_minpoly.trans (pb.finrank.symm.trans Fermat75.degree)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t_int,
    (minpoly.monic t_int).natDegree_map] at hd
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic t_int) (by monicity!)
  · apply minpoly.isIntegrallyClosed_dvd t_int
    simpa only [map_sub,map_mul,map_ofNat,map_one,map_add,map_pow,aeval_X] using cubic
  · rw [hd]; compute_degree!

set_option maxHeartbeats 2400000 in
theorem rootsT (σ : K →ₐ[ℚ] ℂ) :
    (minpoly ℚ t).aroots ℂ = {σ t,σ t₂,σ t₃} := by
  have hp : (minpoly ℚ t).map (algebraMap ℚ ℂ) =
      (X-C (σ t))*(X-C (σ t₂))*(X-C (σ t₃)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t_int,mini]
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_add,Polynomial.map_one,Polynomial.map_ofNat,t₂,t₃,
      map_sub,map_pow,map_one,map_ofNat]
    have h : (C (σ t))^3+(C (σ t))^2-2*C (σ t)-1 = 0 := by
      simpa only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,map_zero] using
        congrArg (fun x => (C (σ x) : ℂ[X])) cubic
    linear_combination (-(C (σ t))^2 + X * C (σ t) + 1)*h
  rw [aroots_def,hp,roots_mul (by simp [X_sub_C_ne_zero]),
    roots_mul (by simp [X_sub_C_ne_zero]),roots_X_sub_C,roots_X_sub_C,roots_X_sub_C]
  simp

set_option maxHeartbeats 2400000 in
theorem norm_base (H : ℤ[X]) :
    algebraMap ℚ K (Algebra.norm ℚ (aeval t H)) =
    aeval t H * aeval t₂ H * aeval t₃ H := by
  classical
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply σ.injective
  change σ _ = σ _
  rw [AlgHom.commutes,Algebra.norm_eq_prod_embeddings]
  let e : (K →ₐ[ℚ] ℂ) ≃ {z // z ∈ (minpoly ℚ t).aroots ℂ} := pb.liftEquiv'
  rw [Fintype.prod_equiv e (fun φ => φ (aeval t H)) (fun z => aeval z.val H) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z H) (by intro z; rfl),
      Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr]
    · rw [rootsT σ]
      have h (x : K) : σ (aeval x H) = aeval (σ x) H :=
        (aeval_algHom_apply (σ.restrictScalars ℤ) x H).symm
      simp [h, mul_assoc]
    · exact nodup_roots (minpoly.irreducible (show IsIntegral ℚ t from
        Algebra.IsIntegral.isIntegral _)).separable.map
  · intro φ
    rw [show (e φ).val = φ t from pb.liftEquiv'_apply_coe _]
    exact (aeval_algHom_apply (φ.restrictScalars ℤ) t H).symm

end Fermat75.DescentD4.Cert
end

/- Adapted from the local Part5C3Spec checker for the D4 generator. -/
noncomputable section
namespace Fermat75.DescentD4.Cert
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

open Polynomial

def val {R : Type} [CommRing R] (z j : Nat) (x : R) :=
  (↑(raw z j) - ↑(width z)) + x*((↑(raw z (j+1))-↑(width z)) +
    x*(↑(raw z (j+2))-↑(width z)))

def element {R : Type} [CommRing R] (z : Nat) (x r : R) :=
  quart (val z 0 x) (val z 3 x) (val z 6 x) (val z 9 x) (val z 12 x) r

def poly {R : Type} [CommRing R] (z : Nat) (x : R) :=
  quint (val z 0 x) (val z 3 x) (val z 6 x) (val z 9 x) (val z 12 x)
    (-2*(x+2))

set_option maxHeartbeats 600000 in
theorem elem_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (z : Nat) (x y : R) : φ (element z x y) = element z (φ x) (φ y) := by
  simp only [element,quart,val,map_add,map_mul,map_sub,map_natCast]

set_option maxHeartbeats 600000 in
theorem poly_map {R : Type} [CommRing R] [Algebra ℤ R] (z : Nat) (x _y : R) :
    aeval x (poly z (X : ℤ[X])) = poly z x ∧
    aeval x (poly z (X^2-2 : ℤ[X])) = poly z (x^2-2) ∧
    aeval x (poly z (1-X-X^2 : ℤ[X])) = poly z (1-x-x^2) := by
  simp only [poly,quint,val,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,
    map_natCast,map_one,aeval_X,and_self]

def witness (z : Nat) := element z T γ
def N (z : Nat) := Algebra.norm ℤ (witness z)

set_option maxHeartbeats 600000 in
theorem nval (z : Nat) :
    (N z : K) = poly z t * poly z t₂ * poly z t₃ := by
  have hp := norm_base (poly z (X : ℤ[X]))
  rw [(poly_map z t t).1,(poly_map z t₂ t₂).1,(poly_map z t₃ t₃).1] at hp
  rw [← hp]
  rw [← show algebraMap ℚ K ((N z : ℤ) : ℚ) = (N z : K) by rw [map_intCast],
    N, Algebra.coe_norm_int, ← Algebra.norm_norm (S := K)]
  have hw : (witness z : L) = element z (Dyadic.i t) rGamma :=
    elem_map (algebraMap O L) z T γ
  rw [hw]
  unfold element poly
  have hv (j : Nat) : val z j (Dyadic.i t) = Dyadic.i (val z j t) := by
    simp only [val,map_add,map_sub,map_natCast,map_mul]
  simp only [hv,norm_rel]

abbrev Z := ZMod M
set_option maxHeartbeats 600000 in
theorem modulus : M + (2*base+1) = base^3+base^2 := by decide +kernel

set_option maxHeartbeats 600000 in
theorem eval_mod (z : Nat) :
    (N z : Z) = poly z (base : Z) * poly z ((base : Z)^2-2) *
      poly z (1-(base : Z)-(base : Z)^2) := by
  let P : ℤ[X] := C (N z) - poly z X * poly z (X^2-2) * poly z (1-X-X^2)
  have h : aeval t P = 0 := by
    obtain ⟨ha,hb,hc⟩ := poly_map z t t
    unfold P
    rw [map_sub,aeval_C,map_mul,map_mul,ha,hb,hc,show algebraMap ℤ K (N z) = (N z : K) from map_intCast _ _,nval]
    exact sub_self _
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd t_int h
  have hM : aeval (base : Z) (minpoly ℤ t) = 0 := by
    rw [mini,map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,aeval_X]
    have he := congrArg (fun n : Nat => (n : ZMod M)) modulus
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ZMod.natCast_self] at he
    linear_combination -he
  have he : aeval (base : Z) P = 0 := by rw [hQ,map_mul,hM,zero_mul]
  obtain ⟨ha,hb,hc⟩ := poly_map z (base : Z) 0
  unfold P at he
  rw [map_sub,aeval_C,map_mul,map_mul,ha,hb,hc,algebraMap_int_eq] at he
  exact sub_eq_zero.mp he

set_option maxHeartbeats 600000 in
theorem digit_spec (z i : Nat) :
    (digit z i : Z) = (raw z i : Z) - width z := by
  have hm : width z ≤ M := (Nat.mod_lt _ (by decide : 0<8)).le.trans (by decide)
  change ((↑(raw z i + M - width z) : Z)) = _
  rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]

set_option maxHeartbeats 600000 in
theorem triple_spec (z i x : Nat) :
    (triple z i x : Z) = val z i (x : Z) := by
  unfold triple val
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,digit_spec]

set_option maxHeartbeats 600000 in
theorem comp_spec (z x : Nat) : (compound z x : Z) = poly z (x : Z) := by
  unfold compound rel poly quint
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_sub (show 5 ≤ M by decide),Nat.cast_sub (show 2 ≤ M by decide),
    ZMod.natCast_self,zero_sub,triple_spec]
  ring

set_option maxHeartbeats 600000 in
theorem check_spec (z : Nat) : (check z : Z) = (N z : Z) := by
  rw [eval_mod]
  unfold check
  have ha : base ≤ M+1 := by decide
  have hb : base^2 ≤ M+1-base := by decide
  simp only [ZMod.natCast_mod,Nat.cast_mul,comp_spec,Nat.cast_sub hb,Nat.cast_sub ha,
    Nat.cast_sub (show 2 ≤ base^2 by decide),Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_one,ZMod.natCast_self,zero_add]

end Fermat75.DescentD4.Cert
end

/- Adapted from the local Part5C3Bound checker for the D4 generator. -/
noncomputable section
namespace Fermat75.DescentD4.Cert
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

open Polynomial

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem add_mul_bound {x y z : ℂ} {a b c : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (hz : ‖z‖ ≤ c) : ‖x+y*z‖ ≤ a+b*c := by
  apply (norm_add_le _ _).trans
  rw [Complex.norm_mul]
  exact add_le_add hx (mul_le_mul hy hz (norm_nonneg _) ((norm_nonneg _).trans hy))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem bound_t (x : ℂ) (hx : x^3+x^2-2*x-1=0) : ‖x‖ ≤ 4 := by
  have h : x^3 = 1+2*x+(-x^2) := by linear_combination hx
  have hn := norm_add_le (1+2*x) (-x^2)
  have hm := norm_add_le (1:ℂ) (2*x)
  rw [← h,norm_pow,norm_neg,norm_pow] at hn
  rw [norm_one,Complex.norm_mul,Complex.norm_ofNat] at hm
  by_contra! he
  nlinarith [mul_pos (sub_pos.mpr he) (show 0 < ‖x‖^2+3*‖x‖+10 by positivity)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem bound_r (x r : ℂ) (hx : ‖x‖ ≤ 4) (hr : r^5 = -2*(x+2)) :
    ‖r‖ ≤ 16 := by
  apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num : (0:ℝ) ≤ 16)
  rw [← norm_pow,hr,Complex.norm_mul,norm_neg,Complex.norm_ofNat]
  have h := norm_add_le x (2:ℂ)
  rw [Complex.norm_ofNat] at h
  linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem bound_val (z j : Nat) (x : ℂ) (hx : ‖x‖ ≤ 4) : ‖val z j x‖ ≤ 2^22 := by
  have h (k : Nat) : ‖(raw z k : ℂ) - ↑(width z)‖ ≤ 196608 := by
    have hm : width z < 8 := Nat.mod_lt _ (by decide)
    have hn : raw z k < 2*width z+1 := Nat.mod_lt _ (by omega)
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_natCast,Complex.norm_natCast]
    exact_mod_cast (show raw z k + width z ≤ 196608 by omega)
  exact (add_mul_bound (h j) hx (add_mul_bound (h (j+1)) hx (h (j+2)))).trans (by norm_num)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem bound_witness (z : Nat) (σ : L →ₐ[ℚ] ℂ) :
    ‖σ (witness z : L)‖ ≤ 2^40 := by
  let ρ := σ.toRingHom.comp (algebraMap O L)
  have hx := bound_t (ρ T) (by simpa only [map_pow,map_add,map_mul,map_ofNat,map_sub,
    map_one,map_zero] using congrArg ρ cubic_T)
  have hr := bound_r (ρ T) (ρ γ) hx (by
    simpa only [map_pow,map_add,map_mul,map_ofNat,map_neg] using congrArg ρ gamma_rel)
  change ‖ρ (element z T γ)‖ ≤ _
  rw [elem_map]
  have h (k : Nat) := bound_val z k _ hx
  exact (add_mul_bound (h 0) hr (add_mul_bound (h 3) hr (add_mul_bound (h 6) hr
    (add_mul_bound (h 9) hr (h 12))))).trans (by norm_num)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem bound_n (z : Nat) : (N z).natAbs ≤ 2^600 := by
  classical
  have h : ‖(N z : ℂ)‖ ≤ (2:ℝ)^600 := by
    rw [← show algebraMap ℚ ℂ (↑(N z) : ℚ) = (N z : ℂ) by rw [map_intCast],N,
      Algebra.coe_norm_int,Algebra.norm_eq_prod_embeddings,norm_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => bound_witness z σ)).trans
    rw [Finset.prod_const,Finset.card_univ,← pow_mul]
    have h := card_algHom_le_finrank ℚ L ℂ
    rw [Nat.card_eq_fintype_card,absolute_degree] at h
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
  exact_mod_cast h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem small_spec {q z : Nat} (hq : q ≤ 1312170250000) (h : small q z = true) :
    0 < (N z).natAbs ∧ (N z).natAbs ≤ q := by
  have hb := bound_n z
  have hc : check z < M := Nat.mod_lt _ (by decide)
  have he := check_spec z
  have he' : ((check z : Nat) : ℤ) % (M:ℤ) = N z % (M:ℤ) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mp (by rw [Int.cast_natCast]; exact he)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at he'
  simp only [small,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq] at h
  have hM : 2^600+1312170250000 < M := by decide +kernel
  by_cases hz : 0 ≤ N z
  · rw [Int.emod_eq_of_lt hz (by omega)] at he'
    omega
  · rw [← Int.add_mul_emod_self_right (N z) 1 (M:ℤ),one_mul,Int.emod_eq_of_lt (by omega) (by omega)] at he'
    omega

end Fermat75.DescentD4.Cert
end

/- Adapted from the local Part5C3Vec checker for the D4 generator. -/
noncomputable section
namespace Fermat75.DescentD4.Cert
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

open Polynomial

variable {F : Type} [Field F] {p : Nat} {x r : F}

def ev (x : F) (a : Vec) : F := ↑a.a+↑a.b*x+↑a.c*x^2
def ev5 (x r : F) (a : Five) : F :=
  quart (ev x a.a) (ev x a.b) (ev x a.c) (ev x a.d) (ev x a.e) r

structure Good (p : Nat) (x r : F) : Prop where
  pos : 1 < p
  char : (p : F) = 0
  cubic : x^3+x^2-2*x-1 = 0
  root : r^5 = -2*(x+2)

namespace Good

set_option maxHeartbeats 2400000 in
theorem modp (h : Good p x r) (a : Nat) : ((a % p : Nat) : F) = a := by
  have he := congrArg (fun n : Nat => (n : F)) (Nat.mod_add_div a p)
  simpa only [Nat.cast_add,Nat.cast_mul,h.char,zero_mul,add_zero] using he

set_option maxHeartbeats 2400000 in
theorem pred (h : Good p x r) : ((p-1 : Nat) : F) = -1 := by
  rw [Nat.cast_sub h.pos.le,h.char,Nat.cast_one,zero_sub]

set_option maxHeartbeats 2400000 in
theorem seven (h : Good p x r) (hp : p = 7) : x = 2 := by
  have he := h.char
  rw [hp,Nat.cast_ofNat] at he
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 3)
  linear_combination h.cubic - (x^2-2*x+1)*he

set_option maxHeartbeats 2400000 in
theorem weight (h : Good p x r) : ev x (wp p) = r^5 := by
  rw [h.root]
  unfold wp
  split
  · rename_i hp
    have he := h.char
    rw [beq_iff_eq.mp hp,Nat.cast_ofNat] at he
    rw [h.seven (beq_iff_eq.mp hp)]
    norm_num [ev]
    linear_combination 2*he
  · simp only [ev,Nat.cast_mul,Nat.cast_ofNat,h.pred,Nat.cast_zero]
    ring

set_option maxHeartbeats 2400000 in
theorem coeff_spec (h : Good p x r) (z j : Nat) : ev x (coeff p z j) = val z j x := by
  unfold coeff
  dsimp only
  split
  · rename_i hp
    rw [h.seven (beq_iff_eq.mp hp)]
    simp only [ev,val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h.pred,Nat.cast_zero]
    ring
  · simp only [ev,val,Nat.cast_add,Nat.cast_mul,h.pred]
    ring

set_option maxHeartbeats 2400000 in
theorem add (x : F) (a b : Vec) : ev x (plus a b) = ev x a + ev x b := by
  simp only [ev,plus,Nat.cast_add]
  ring

set_option maxHeartbeats 2400000 in
theorem mult (h : Good p x r) (a b : Vec) : ev x (mul p a b) = ev x a * ev x b := by
  simp only [ev,mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h.pred]
  linear_combination -((a.b:F)*b.c+a.c*(b.b:F)+(x-1)*a.c*b.c)*h.cubic

set_option maxHeartbeats 2400000 in
theorem red (h : Good p x r) (a : Vec) : ev x (reduce p a) = ev x a := by
  simp only [reduce,ev,h.modp]

set_option maxHeartbeats 2400000 in
theorem product (h : Good p x r) (a b : Vec) : ev x (prod p a b) = ev x a * ev x b :=
  (h.red _).trans (h.mult _ _)

set_option maxHeartbeats 2400000 in
theorem unit (x : F) : ev x one = 1 := by simp [ev,one]

set_option maxHeartbeats 2400000 in
theorem van (h : Good p x r) {v : Vec} (hv : zero p v = true) : ev x v = 0 := by
  simp only [zero,Bool.and_eq_true,beq_iff_eq] at hv
  unfold ev
  rw [← h.modp v.a,← h.modp v.b,← h.modp v.c,hv.1.1,hv.1.2,hv.2]
  simp

set_option maxHeartbeats 2400000 in
theorem power (h : Good p x r) (k n : Nat) (hn : n < 2^k) :
    ev x (binary p k n) = (r^5)^n := by
  induction k generalizing n with
  | zero =>
    rw [show n = 0 by simp at hn;exact hn,binary,unit,pow_zero]
  | succ k ih =>
    rw [pow_succ] at hn
    have ht : n/2 < 2^k := by omega
    rw [binary]
    split
    · rename_i he
      rw [h.product,ih _ ht,← pow_add,show n/2+n/2 = n by simp at he;omega]
    · rename_i he
      rw [h.product,h.product,ih _ ht,h.weight,← pow_add,← pow_succ,
        show n/2+n/2+1 = n by simp at he;omega]

set_option maxHeartbeats 2400000 in
theorem quintic_mul (h : Good p x r) (a b : Five) :
    ev5 x r (combine p a b) = ev5 x r a * ev5 x r b := by
  simp only [ev5,combine,quart,h.red,add,h.mult,h.weight]
  ring

set_option maxHeartbeats 2400000 in
theorem at_root (h : Good p x r) {a : Vec} (ha : ev x a = r) (z : Nat) :
    ev x (atRoot p a z) = element z x r := by
  simp only [atRoot,add,h.mult,h.coeff_spec,ha,element,quart]

set_option maxHeartbeats 2400000 in
theorem vect_spec (h : Good p x r) (z : Nat) : ev5 x r (vect p z) = element z x r := by
  simp only [ev5,vect,h.coeff_spec,element]

end Good
end Fermat75.DescentD4.Cert
end

/- Adapted from the local Part5C3Row checker for the D4 generator. -/
noncomputable section
namespace Fermat75.DescentD4.Cert
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

open Polynomial

variable {F : Type} [Field F] {q p : Nat} {x r : F}

set_option maxHeartbeats 2400000 in
theorem fixed_one (hq : 1 < q) (hr : r^q = r) (hn : r ≠ 0) : r^(q-1) = 1 := by
  apply mul_right_cancel₀ hn
  rw [one_mul,← pow_succ,Nat.sub_add_cancel hq.le,hr]

set_option maxHeartbeats 2400000 in
theorem Good.first (h : Good p x r) (a : Vec) (ha : ev x a = r)
    (zs : List Nat) (hz : ev x (evalList p a zs) = 0) :
    ∃ z ∈ zs, element z x r = 0 := by
  induction zs with
  | nil => rw [evalList,Good.unit] at hz; exact (one_ne_zero hz).elim
  | cons z zs ih =>
    rw [evalList,h.product,h.at_root ha] at hz
    rcases mul_eq_zero.mp hz with he|he
    · exact ⟨z,List.mem_cons_self,he⟩
    obtain ⟨u,hu,he⟩ := ih he
    exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

set_option maxHeartbeats 2400000 in
theorem Good.second (h : Good p x r) (a : Vec) (ha : ev x (geo p a) ≠ 0)
    (zs : List Nat) (hz : ev5 x r (evalFive p a zs) = 0) :
    ∃ z ∈ zs, element z x r = 0 := by
  induction zs with
  | nil =>
    apply (ha _).elim
    simpa only [evalFive,ev5,quart,show ev x ⟨0,0,0⟩ = 0 by simp [ev],
      mul_zero,add_zero] using hz
  | cons z zs ih =>
    rw [evalFive,h.quintic_mul,h.vect_spec] at hz
    rcases mul_eq_zero.mp hz with he|he
    · exact ⟨z,List.mem_cons_self,he⟩
    obtain ⟨u,hu,he⟩ := ih he
    exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

set_option maxHeartbeats 2400000 in
theorem geo_ne (h : Good p x r) (hq : 1 < q) (hb : q ≤ 1145500) (hc : (q:F) = 0)
    (hr : r^q = r) (hm : (q-1) % 5=0) :
    ev x (geo p (binary p 21 ((q-1)/5))) ≠ 0 := by
  have ht : 5*((q-1)/5) = q-1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
  have hn : (5:F) ≠ 0 := by
    intro he
    have hy := congrArg (fun n : Nat => (n:F)) (show q = 5*((q-1)/5)+1 by omega)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,he,zero_mul,zero_add,hc] at hy
    exact zero_ne_one hy
  have ha := h.power 21 ((q-1)/5) (by omega)
  rw [← pow_mul,ht] at ha
  simp only [geo,Good.add,h.mult,Good.unit,ha]
  by_cases h0 : r = 0
  · simp [h0,zero_pow (show q-1 ≠ 0 by omega)]
  rw [fixed_one hq hr h0]
  convert hn using 2
  ring

set_option maxHeartbeats 2400000 in
theorem row_spec (h : Good p x r) (hq : 1 < q) (hb : q ≤ 1145500)
    (hc : (q:F) = 0) (hr : r^q = r) {zs : List Nat} (hz : row q p zs = true) :
    ∃ z, small (q^2-1) z = true ∧ element z x r = 0 := by
  rw [row,Bool.and_eq_true,List.all_eq_true] at hz
  suffices ∃ z ∈ zs, element z x r = 0 by
    obtain ⟨z,hz',he⟩ := this
    exact ⟨z,hz.1 z hz',he⟩
  have H := hz.2
  split at H
  · rename_i he
    apply h.second _ (geo_ne h hq hb hc hr (beq_iff_eq.mp he))
    simp only [Bool.and_eq_true] at H
    unfold ev5 quart
    rw [h.van H.1.1.1.1,h.van H.1.1.1.2,h.van H.1.1.2,h.van H.1.2,h.van H.2]
    ring
  · let k := (4*(q-1)^3) % 5
    let e := (1+k*(q-1))/5
    change (5*e == 1+k*(q-1) && zero p (evalList p (binary p 21 e) zs)) = true at H
    rw [Bool.and_eq_true,beq_iff_eq] at H
    have hk : k ≤ 4 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have he : e < 2^21 := by
      have := Nat.mul_le_mul_right (q-1) hk
      omega
    refine h.first _ ?_ _ (h.van H.2)
    rw [h.power _ _ he,← pow_mul,H.1]
    by_cases h0 : r = 0
    · simp [h0,zero_pow (show 1+k*(q-1) ≠ 0 by omega)]
    rw [pow_add,pow_one,mul_comm k, pow_mul,fixed_one hq hr h0,one_pow,mul_one]

end Fermat75.DescentD4.Cert
end

/- Adapted from the local Part5C3Cover checker for the D4 generator. -/
noncomputable section
namespace Fermat75.DescentD4.Cert
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

open Polynomial

set_option maxHeartbeats 2400000 in
theorem gaps_spec {p f i k d l : Nat} (hp : p.Prime) (hf : f ≤ 15)
    (hq : candidate l = p^f) (h : gaps i k d = true) (hi : i ≤ l) : i+k ≤ l := by
  induction k generalizing i d with
  | zero => omega
  | succ k ih =>
    simp only [gaps,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    have hh : i ≠ l := by
      rintro rfl
      rw [hq] at h
      obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mod_eq_zero h.1.1.1)
      have hj : 1 ≤ j := by
        by_contra! h0
        exact h.1.1.2 (he.trans (by rw [show j=0 by omega,pow_zero]))
      apply h.1.2
      rw [he,← pow_mul]
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (by omega))
    have := ih h.2 (by omega)
    omega

def Covered (i j : Nat) : Prop :=
  ∀ l, i ≤ l → l < j → ∀ p f : Nat, p.Prime → f ≤ 15 → candidate l = p^f →
    ∃ b v : Nat, 1 ≤ v ∧ b^v = p^f ∧ ∃ zs, row (p^f) b zs = true

set_option maxHeartbeats 2400000 in
theorem covered {i j : Nat} (h : Verified i j) : Covered i j := by
  obtain ⟨ts,h⟩ := h
  induction ts generalizing i with
  | nil =>
    simp only [rows,decide_eq_true_eq] at h
    intro l hi hj
    omega
  | cons t ts ih =>
    obtain ⟨d,zs⟩ := t
    intro l hi hj p f hp hf he
    simp only [rows,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have ht := gaps_spec hp hf he h.1 hi
    obtain ⟨⟨hv,hr⟩,hs⟩ := h.2.resolve_left (by omega)
    by_cases ha : i+d % 1024 = l
    · rw [ha,he] at hr hv
      by_cases hd : d/1024 % 32 = 0
      · simp only [hd,ite_true] at hr
        exact ⟨p^f,1,le_rfl,pow_one _,zs,hr⟩
      · simp only [hd,ite_false] at hr hv
        exact ⟨d/32768 % 2048,d/1024 % 32,by omega,hv.resolve_left id,zs,hr⟩
    · exact ih hs l (by omega) hj p f hp hf he

set_option maxHeartbeats 2400000 in
theorem covered_join {i j k : Nat} (h : Covered i j) (h' : Covered j k) : Covered i k := by
  intro l ha hb
  by_cases hc : l < j
  · exact h l ha hc
  · exact h' l (by omega) hb

set_option maxHeartbeats 2400000 in
theorem candidate_spec {p f : Nat} (hp : p.Prime) (hf : 0 < f) (hb : p^f ≤ 1145500)
    (hc : p = 7 ∨ p^f % 7 = 1 ∨ p^f % 7 = 6) :
    ∃ l, l < 327292 ∧ candidate l = p^f := by
  have hn := one_lt_pow₀ hp.one_lt hf.ne'
  rcases hc with rfl|h|h
  · have h7 : f < 8 := by
      by_contra! ha
      exact (show 1145500 < 7^8 by decide).not_ge
        ((Nat.pow_le_pow_right (by decide) ha).trans hb)
    refine ⟨f-1,by omega,?_⟩
    simp only [candidate,show f-1 < 7 by omega,ite_true,Nat.sub_add_cancel hf]
  · refine ⟨8+2*((p^f-8)/7),by omega,?_⟩
    unfold candidate
    split <;> omega
  · refine ⟨7+2*((p^f-6)/7),by omega,?_⟩
    unfold candidate
    split <;> omega

end Fermat75.DescentD4.Cert
end

noncomputable section
namespace Fermat75.DescentD4
open Polynomial NumberField Descent
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible d4) := ⟨d4_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis d4_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField d4

private theorem cubic_congr {F : Type} [Field F] {p k : ℕ}
    (hp : p.Prime) [CharP F p] (x : F)
    (hx : x^3+x^2-2*x-1 = 0) (hq : x^(p^k) = x) :
    p = 7 ∨ p^k % 7 = 1 ∨ p^k % 7 = 6 := by
  let E := AlgebraicClosure F
  let i := algebraMap F E
  let y := i x
  have hy : y^3+y^2-2*y-1 = 0 := by
    simpa only [map_pow,map_add,map_sub,map_mul,map_ofNat,map_one,map_zero] using congrArg i hx
  have hyq : y^(p^k) = y := by rw [show y=i x from rfl,← map_pow,hq]
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP E p := CharP.of_ringHom_of_ne_zero i p hp.ne_zero
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^2-C y*X+1)
    (by have h : (X^2-C y*X+1).natDegree = 2 := by compute_degree!
        intro hd
        simp [natDegree,hd] at h)
  rw [IsRoot.def,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_X,eval_one] at hz
  have he : z^2+1 = y*z := by linear_combination hz
  have hs : z^6+z^5+z^4+z^3+z^2+z+1 = 0 := by
    calc
      _ = (z^2+1)^3 + z*(z^2+1)^2 - 2*z^2*(z^2+1) - z^3 := by ring
      _ = 0 := by rw [he];linear_combination z^3*hy
  by_cases ho : z = 1
  · left
    rw [ho] at hs
    have h7 : (↑(7:ℕ) : E) = 0 := by norm_num;linear_combination hs
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
      ((CharP.cast_eq_zero_iff E p _).mp h7)
  right
  have hz7 : z^7 = 1 := by linear_combination (z-1)*hs
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hord := orderOf_eq_prime hz7 ho
  have hzq : (z^(p^k))^2+1 = y*z^(p^k) := by
    have h := congrArg (fun a : E => a^(p^k)) he
    rw [add_pow_char_pow,one_pow,mul_pow,hyq,pow_right_comm] at h
    exact h
  have hm : (z^(p^k) - z)*(z^(p^k)*z-1) = 0 := by
    linear_combination z*hzq - z^(p^k)*he
  rcases mul_eq_zero.mp hm with h|h
  · have hpos := pow_pos hp.pos k
    have h1 : z^(p^k-1) = 1 := by
      apply mul_right_cancel₀ (show z ≠ 0 by intro e; rw [e,zero_pow (by decide)] at hz7; exact zero_ne_one hz7)
      rw [← pow_succ,Nat.sub_add_cancel hpos,one_mul,sub_eq_zero.mp h]
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hord,Nat.dvd_iff_mod_eq_zero] at hd
    omega
  · have h1 : z^(p^k+1) = 1 := by rw [pow_succ,sub_eq_zero.mp h]
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hord,Nat.dvd_iff_mod_eq_zero] at hd
    omega

open Cert

theorem short_of_joined (h : Cert.Joined 0 327292) : ShortPrimes := by
  have allRows : Covered 0 327292 := h Covered (fun h' => covered h') (fun a b => covered_join a b)
  intro I hi hn
  let P := I.val
  have h0 : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_pos_of_nonZeroDivisors I).ne'
  have hm : P.IsMaximal := hi.isMaximal (nonZeroDivisors.ne_zero I.prop)
  obtain ⟨p,k,hk,hpP,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  by_cases hb : 7 < k
  · refine ⟨(p:O),hpP,Nat.cast_ne_zero.mpr hp.ne_zero,?_⟩
    change _ < Ideal.absNorm P ^ 2
    rw [Algebra.norm_natCast,RingOfIntegers.rank,absolute_degree,Int.natAbs_pow,
      Int.natAbs_natCast,he,← pow_mul]
    exact pow_lt_pow_right₀ hp.one_lt (by omega)
  let F := O ⧸ P
  let _ := Ideal.Quotient.field P
  let _ : Finite F := (Ideal.absNorm_ne_zero_iff _).mp h0
  let _ : Fintype F := Fintype.ofFinite F
  let r := Ideal.Quotient.mk P
  have hpr : (p : F) = 0 := by
    rw [← map_natCast r]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  let _ : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hpr
  have ht : (r T)^3+(r T)^2-2*(r T)-1 = 0 := by
    simpa only [map_add,map_pow,map_sub,map_mul,map_ofNat,map_one,map_zero] using congrArg r cubic_T
  have hq : (r T)^(p^k) = r T := by
    rw [← he,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  have hc := cubic_congr hp (r T) ht hq

  have hbnd : p^k ≤ 1145500 := he ▸ hn
  obtain ⟨l,hl,hel⟩ := candidate_spec hp hk hbnd hc
  obtain ⟨b,v,hv,hev,zs,hrow⟩ := allRows l (Nat.zero_le _) hl p k hp (by omega) hel
  have hq' : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
  have hb' : 1 < b := by
    by_contra! hl'
    exact hq'.not_ge (hev ▸ pow_le_one₀ (Nat.zero_le b) hl')
  have hcz : ((p^k : ℕ) : F) = 0 := by rw [Nat.cast_pow,hpr,zero_pow hk.ne']
  have hbc : (b:F) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := v)
    rw [← Nat.cast_pow,hev,hcz]
  have hgood : Good b (r T) (r γ) := by
    refine ⟨hb',hbc,ht,?_⟩
    simpa only [map_pow,map_neg,map_mul,map_add,map_ofNat] using congrArg r gamma_rel
  have hγq : (r γ)^(p^k) = r γ := by
    rw [← he,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  obtain ⟨z,hz,hx⟩ := row_spec hgood hq' hbnd hcz hγq hrow
  have hsq := Nat.pow_le_pow_left hbnd 2
  have hnz := small_spec (q := (p^k)^2-1) (by omega) hz
  refine ⟨witness z,?_,?_,?_⟩
  · change witness z ∈ P
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (elem_map r z T γ).trans hx
  · intro hzero
    unfold N at hnz
    rw [hzero,Algebra.norm_zero,Int.natAbs_zero] at hnz
    exact (lt_irrefl _) hnz.1
  · change (N z).natAbs < Ideal.absNorm P ^ 2
    rw [he]
    have hpos : 0 < (p^k)^2 := by positivity
    omega

theorem bound_of_joined (h : Cert.Joined 0 327292) : TwoClasses d4 :=
  bound_of_short (short_of_joined h)

end Fermat75.DescentD4
end
