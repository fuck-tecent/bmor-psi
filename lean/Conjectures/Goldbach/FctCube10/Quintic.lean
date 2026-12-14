import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

section
-- C10QuinticField
open Polynomial Algebra NumberField Module
namespace FctCube10.PureQuintic
noncomputable def F : ℤ[X] := X^5-C 3
theorem monic_F : F.Monic := by unfold F; monicity!
theorem degree_F : F.natDegree=5 := by unfold F; compute_degree!
theorem eisenstein_F : F.IsEisensteinAt (Ideal.span {(3:ℤ)}) := by
  constructor
  · rw [monic_F.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_F] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [F,coeff_X_pow,coeff_C_mul_X_pow]
theorem irreducible_F : Irreducible F :=
  eisenstein_F.irreducible ((Ideal.span_singleton_prime (by decide : (3:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_F.isPrimitive (by rw [degree_F]; decide)
variable {O : Type*} [CommRing O]
theorem aeval_F {b : O} (hb : b^5-3=0) : aeval b F = 0 := by
  rw [F,map_sub,map_pow,aeval_C,aeval_X,map_ofNat]; exact hb
theorem integral_b {b : O} (hb : b^5-3=0) : IsIntegral ℤ b :=
  ⟨F,monic_F,aeval_F hb⟩
variable [IsDomain O] [CharZero O]
theorem minpoly_b {b : O} (hb : b^5-3=0) : minpoly ℤ b = F := by
  have hi := integral_b hb
  have hd : minpoly ℤ b ∣ F := minpoly.isIntegrallyClosed_dvd hi (aeval_F hb)
  have hd' : F ∣ minpoly ℤ b := (minpoly.irreducible hi).dvd_symm irreducible_F hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly monic_F (aeval_F hb)
    (degree_le_of_dvd hd' (minpoly.ne_zero hi))).symm
noncomputable def FQ : ℚ[X] := F.map (Int.castRingHom ℚ)
theorem irr_FQ : Irreducible FQ :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_F.isPrimitive).mp irreducible_F
instance : Fact (Irreducible FQ) := ⟨irr_FQ⟩
abbrev K := AdjoinRoot FQ
noncomputable def a : K := AdjoinRoot.root FQ
theorem a_relation : a^5-3=0 := by
  have h : AdjoinRoot.mk FQ FQ=0 := AdjoinRoot.mk_self
  have e : FQ=X^5-3 := by simp [FQ,F]
  conv at h => enter [1,2]; rw [e]
  simp only [map_sub,map_pow,AdjoinRoot.mk_X,map_ofNat] at h
  exact h
theorem degree : finrank ℚ K=5 := by
  rw [(AdjoinRoot.powerBasis irr_FQ.ne_zero).finrank]
  change FQ.natDegree=5
  rw [FQ,monic_F.natDegree_map,degree_F]
noncomputable def A : 𝓞 K := ⟨a,integral_b a_relation⟩
theorem A_relation : A^5-3=0 := by
  apply RingOfIntegers.coe_injective
  simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] using
    (show (algebraMap (𝓞 K) K A)^5-3=0 from a_relation)
noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis irr_FQ.ne_zero
theorem pb_gen : pb.gen = a := rfl
theorem dim : pb.dim = 5 := pb.finrank.symm.trans degree
theorem a5 : a^5 = 3 := sub_eq_zero.mp a_relation
theorem A5 : A^5 = 3 := sub_eq_zero.mp A_relation
noncomputable def G : ℤ[X] :=
  X^5+C 15*X^4+C 90*X^3+C 270*X^2+C 405*X^1+C 240
theorem monic_G : G.Monic := by unfold G; monicity!
theorem degree_G : G.natDegree=5 := by unfold G; compute_degree!
theorem eisenstein_G : G.IsEisensteinAt (Ideal.span {(5:ℤ)}) := by
  constructor
  · rw [monic_G.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_G] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [G,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [G,coeff_X,coeff_X_pow,coeff_C_mul_X_pow]
theorem irreducible_G : Irreducible G :=
  eisenstein_G.irreducible ((Ideal.span_singleton_prime (by decide : (5:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_G.isPrimitive (by rw [degree_G]; decide)
theorem aeval_G : aeval (a-3) G = 0 := by
  simp only [G,map_add,map_mul,map_pow,aeval_X,map_ofNat]
  linear_combination a_relation
theorem int_shift : IsIntegral ℤ (a-3) := ⟨G,monic_G,aeval_G⟩
theorem minpoly_shift : minpoly ℤ (a-3) = G := by
  have hi := int_shift
  have hd : minpoly ℤ (a-3) ∣ G := minpoly.isIntegrallyClosed_dvd hi aeval_G
  have hd' : G ∣ minpoly ℤ (a-3) := (minpoly.irreducible hi).dvd_symm irreducible_G hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly monic_G aeval_G
    (degree_le_of_dvd hd' (minpoly.ne_zero hi))).symm
theorem shift_adjoin (R : Type*) [CommRing R] [Algebra R K] :
    adjoin R ({a-3}:Set K) = adjoin R ({a}:Set K) := by
  apply le_antisymm
  · apply adjoin_le
    exact Set.singleton_subset_iff.mpr (sub_mem
      (subset_adjoin (Set.mem_singleton a)) (ofNat_mem _ _))
  · apply adjoin_le
    have h : a-3 ∈ adjoin R ({a-3}:Set K) := subset_adjoin (Set.mem_singleton _)
    exact Set.singleton_subset_iff.mpr (by simpa using add_mem h (ofNat_mem _ 3))
noncomputable def pbShift : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop int_shift.tower_top (by rw [shift_adjoin]; exact pb.adjoin_gen_eq_top)
theorem pbShift_gen : pbShift.gen = a-3 := rfl
end FctCube10.PureQuintic
end
section
-- C10QuinticMaximal
open Polynomial Algebra NumberField Module
namespace FctCube10.PureQuintic
theorem minpoly_Q_a : minpoly ℚ a = X^5-C 3 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (integral_b a_relation), minpoly_b a_relation]
  rw [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]; norm_num
theorem norm_Q_a : Algebra.norm ℚ a = 3 := by
  rw [← pb_gen,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,dim,pb_gen,minpoly_Q_a]
  norm_num [coeff_X_pow]
theorem discr_power : Algebra.discr ℚ pb.basis = 253125 := by
  have hh : aeval a (minpoly ℚ a).derivative = (5:K)*a^4 := by
    rw [minpoly_Q_a,derivative_sub,derivative_X_pow,derivative_C]
    norm_num
  have hn : Algebra.norm ℚ (5:K) = 5^5 := by
    simpa [degree] using (Algebra.norm_natCast (S:=K) ℚ 5)
  rw [Algebra.discr_powerBasis_eq_norm,degree,pb_gen,hh,map_mul,map_pow,hn,norm_Q_a]
  norm_num
theorem in_adjoin {x : K} (hx : IsIntegral ℤ x) : x ∈ adjoin ℤ ({a}:Set K) := by
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) (integral_b
    (show pb.gen^5-3=0 from a_relation)) hx
  rw [discr_power,pb_gen] at h1
  have h2 : (5:ℤ)^5 • ((3:ℤ)^4 • x) ∈ adjoin ℤ ({pbShift.gen}:Set K) := by
    rw [pbShift_gen,shift_adjoin,show (5:ℤ)^5 • ((3:ℤ)^4 • x) = (253125:ℚ) • x by
      rw [← mul_smul,zsmul_eq_mul,Algebra.smul_def]; norm_num]
    exact h1
  have h3 := mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pbShift)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5:ℤ).natAbs))
    int_shift (hx.smul ((3:ℤ)^4)) h2 (by rw [pbShift_gen,minpoly_shift]; exact eisenstein_G)
  rw [pbShift_gen,shift_adjoin] at h3
  refine mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (B:=pb)
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3:ℤ).natAbs))
    (integral_b a_relation) hx h3 ?_
  rw [pb_gen,minpoly_b a_relation]
  exact eisenstein_F
theorem maximal_order : IsIntegralClosure (adjoin ℤ ({a}:Set K)) ℤ K := by
  refine ⟨Subtype.val_injective,fun {x} => ⟨fun h => ⟨⟨x,in_adjoin h⟩,rfl⟩,?_⟩⟩
  rintro ⟨y,rfl⟩
  exact (adjoin_le_integralClosure (integral_b a_relation)) y.property
theorem A_adjoin : adjoin ℤ ({A}:Set (𝓞 K)) = ⊤ := by
  apply top_unique
  intro x _
  have h := in_adjoin x.isIntegral_coe
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h ⊢
  obtain ⟨P,hP⟩ := h
  refine ⟨P,RingOfIntegers.coe_injective ?_⟩
  change algebraMap (𝓞 K) K (aeval A P) = _
  rw [← aeval_algebraMap_apply]
  exact hP
theorem discr_K : NumberField.discr K = 253125 := by
  have hi : IsIntegral ℤ pb.gen := integral_b a_relation
  have hmin := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  apply Int.cast_injective (α:=ℚ)
  rw [NumberField.coe_discr]
  convert (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K
    (b:=integralBasis K) (b':=pb.basis) ?_ ?_).trans discr_power using 1
  · intro i j
    rw [Basis.toMatrix_apply,pb.basis_eq_pow]
    let y : 𝓞 K := ⟨pb.gen^j.val,hi.pow j.val⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K y) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Basis.toMatrix_apply,NumberField.integralBasis_apply]
    have had := in_adjoin (RingOfIntegers.basis K j).isIntegral_coe
    rw [Algebra.adjoin_singleton_eq_range_aeval] at had
    obtain ⟨P,hP⟩ := had
    change aeval pb.gen P = _ at hP
    rw [← hP,aeval_eq_sum_range,map_sum,Finset.sum_apply']
    refine IsIntegral.sum _ fun n _ => ?_
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply ℤ ℚ K,← Algebra.smul_def,
      map_smul,algebraMap_smul]
    exact (PowerBasis.repr_gen_pow_isIntegral hi hmin _ _).smul _
end FctCube10.PureQuintic
end
section
-- Cube10OddMinkowski
namespace FctCube10.OddMinkowski
variable {R : Type*} [CommRing R]
private theorem two_generators (p q g a b v z : R) (h : a*p+b*q=g)
    (h1 : p=g*v) (h2 : q=g*z) :
    Ideal.span {p,q} = Ideal.span {g} := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · intro x hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact Ideal.mem_span_singleton.mpr ⟨v,h1⟩
    · exact Ideal.mem_span_singleton.mpr ⟨z,h2⟩
  · exact Ideal.mem_span_pair.mpr ⟨a,b,h⟩
theorem ideal_2 (t : R) (h : t^5=3) :
    Ideal.span {(2:R), t-1} = Ideal.span {t - 1} := by
  refine two_generators _ _ _ 0 (1) (t^4 + t^3 + t^2 + t + 1) (1) ?_ ?_ ?_
  · ring
  · linear_combination (-1)*h
  · ring
theorem ideal_quartic (t : R) (h : t^5=3) :
    Ideal.span {(2:R), t^4+t^3+t^2+t+1} = Ideal.span {t^4+t^3+t^2+t+1} := by
  refine two_generators _ _ _ 0 1 (t-1) 1 ?_ ?_ ?_
  · ring
  · linear_combination -h
  · ring
theorem ideal_3 (t : R) (h : t^5=3) :
    Ideal.span {(3:R), t-0} = Ideal.span {t} := by
  refine two_generators _ _ _ 0 (1) (t^4) (1) ?_ ?_ ?_
  · ring
  · linear_combination (-1)*h
  · ring
theorem ideal_5 (t : R) (h : t^5=3) :
    Ideal.span {(5:R), t-3} = Ideal.span {t^3 + t^2 - 1} := by
  refine two_generators _ _ _ 7 (t^2 + 4*t + 12) (t^4 - 2*t^3 + 4*t^2 - 3*t + 1) (-t^4 + 2*t^3 - 3*t^2 + 2*t) ?_ ?_ ?_
  · ring
  · linear_combination (-t^2 + t - 2)*h
  · linear_combination (t^2 - t + 1)*h
theorem ideal_7 (t : R) (h : t^5=3) :
    Ideal.span {(7:R), t-5} = Ideal.span {t^2 - t + 1} := by
  refine two_generators _ _ _ 3 (t + 4) (-t^4 + 2*t^3 + 3*t^2 + t - 2) (t^4 - t^3 - 2*t^2 - t + 1) ?_ ?_ ?_
  · ring
  · linear_combination (t - 3)*h
  · linear_combination (2 - t)*h
theorem ideal_13 (t : R) (h : t^5=3) :
    Ideal.span {(13:R), t-9} = Ideal.span {t^2 + t + 1} := by
  refine two_generators _ _ _ 7 (t + 10) (-t^4 + 4*t^3 - 3*t^2 - t + 4) (t^4 - 3*t^3 + 2*t^2 + t - 3) ?_ ?_ ?_
  · ring
  · linear_combination (t - 3)*h
  · linear_combination (2 - t)*h
theorem ideal_17 (t : R) (h : t^5=3) :
    Ideal.span {(17:R), t-12} = Ideal.span {t^4 - t - 1} := by
  refine two_generators _ _ _ 1219 (t^3 + 12*t^2 + 144*t + 1727) (8*t^4 + 11*t^3 + 13*t^2 + 20*t + 19) (-5*t^4 - 7*t^3 - 8*t^2 - 13*t - 12) ?_ ?_ ?_
  · ring
  · linear_combination (-8*t^3 - 11*t^2 - 13*t - 12)*h
  · linear_combination (5*t^3 + 7*t^2 + 8*t + 8)*h
theorem ideal_19 (t : R) (h : t^5=3) :
    Ideal.span {(19:R), t-10} = Ideal.span {t^4 + t^3 + 1} := by
  refine two_generators _ _ _ 579 (t^3 + 11*t^2 + 110*t + 1100) (5*t^4 - 7*t^3 + 6*t^2 + 3*t - 8) (-3*t^4 + 4*t^3 - 3*t^2 - 2*t + 5) ?_ ?_ ?_
  · ring
  · linear_combination (-5*t^3 + 2*t^2 + t - 9)*h
  · linear_combination (3*t^3 - t^2 - t + 5)*h
theorem ideal_23 (t : R) (h : t^5=3) :
    Ideal.span {(23:R), t-18} = Ideal.span {t^3 - t^2 + 2*t - 1} := by
  refine two_generators _ _ _ 241 (t^2 + 17*t + 308) (3*t^4 + 8*t^3 + 6*t^2 - 7*t - 11) (-2*t^4 - 6*t^3 - 5*t^2 + 5*t + 9) ?_ ?_ ?_
  · ring
  · linear_combination (-3*t^2 - 5*t - 4)*h
  · linear_combination (2*t^2 + 4*t + 3)*h
theorem ideal_29 (t : R) (h : t^5=3) :
    Ideal.span {(29:R), t-2} = Ideal.span {2 - t} := by
  refine two_generators _ _ _ 0 (-1) (t^4 + 2*t^3 + 4*t^2 + 8*t + 16) (-1) ?_ ?_ ?_
  · ring
  · linear_combination (1)*h
  · ring
theorem unit_witness (t : R) (h : t^5=3) :
    IsUnit (-t^3 - t^2 + 2*t + 1) := by
  apply isUnit_of_dvd_one
  refine ⟨13*t^4 + 16*t^3 + 20*t^2 + 25*t + 31, ?_⟩
  linear_combination (13*t^2 + 29*t + 10)*h
theorem residue_control :
    (∀ p : ℕ, p.Prime → p < 32 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨
      p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31) := by
  intro p hp hb
  interval_cases p <;> first | decide | exact absurd hp (by decide)
theorem root_2 : ∀ t : ZMod 2, t^5=3 → t=1 := by decide +kernel
theorem root_3 : ∀ t : ZMod 3, t^5=3 → t=0 := by decide +kernel
theorem root_5 : ∀ t : ZMod 5, t^5=3 → t=3 := by decide +kernel
theorem root_7 : ∀ t : ZMod 7, t^5=3 → t=5 := by decide +kernel
theorem root_13 : ∀ t : ZMod 13, t^5=3 → t=9 := by decide +kernel
theorem root_17 : ∀ t : ZMod 17, t^5=3 → t=12 := by decide +kernel
theorem root_19 : ∀ t : ZMod 19, t^5=3 → t=10 := by decide +kernel
theorem root_23 : ∀ t : ZMod 23, t^5=3 → t=18 := by decide +kernel
theorem root_29 : ∀ t : ZMod 29, t^5=3 → t=2 := by decide +kernel
theorem root_11 : ∀ t : ZMod 11, t^5≠3 := by decide +kernel
theorem root_31 : ∀ t : ZMod 31, t^5≠3 := by decide +kernel
end FctCube10.OddMinkowski
end
section
-- C10QuinticIdeal
open NumberField NumberField.InfinitePlace Module Ideal Polynomial
open scoped nonZeroDivisors Real
open FctCube10.OddMinkowski
namespace FctCube10.PureQuintic
theorem reduce_inside (J : Ideal (𝓞 K)) (k : ℕ) (hJ : A-k ∈ J)
    (x : 𝓞 K) : ∃ z : ℤ, x-z ∈ J := by
  have hx : x ∈ Algebra.adjoin ℤ ({A}:Set (𝓞 K)) := by rw [A_adjoin]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨k,by simpa using hJ⟩
  | algebraMap z => exact ⟨z,by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨u,hu⟩ := h1
    obtain ⟨v,hv⟩ := h2
    refine ⟨u+v,?_⟩
    rw [Int.cast_add,add_sub_add_comm]
    exact J.add_mem hu hv
  | mul x y _ _ h1 h2 =>
    obtain ⟨u,hu⟩ := h1
    obtain ⟨v,hv⟩ := h2
    refine ⟨u*v,?_⟩
    rw [Int.cast_mul,show x*y-(u:𝓞 K)*v = y*(x-u)+u*(y-v) by ring]
    exact J.add_mem (J.mul_mem_left _ hu) (J.mul_mem_left _ hv)
theorem linear_eq {I : Ideal (𝓞 K)} (hI : I.IsPrime)
    {p : ℕ} (hp : Nat.Prime p) (hpm : (p:𝓞 K) ∈ I)
    (k : ℕ) (ha : A-k ∈ I) :
    I = Ideal.span {(p:𝓞 K),A-k} := by
  let J := Ideal.span {(p:𝓞 K),A-k}
  have hj : J ≤ I := by
    apply Ideal.span_le.mpr
    exact Set.insert_subset hpm (Set.singleton_subset_iff.mpr ha)
  have h0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 := (Ideal.span_singleton_prime h0).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
  have he : Ideal.span {(p:ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 K)) I := by
    apply (h1.isMaximal (mt Ideal.span_singleton_eq_bot.mp h0)).eq_of_le
      (hI.comap _).ne_top
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using hpm
  refine le_antisymm ?_ hj
  intro x hx
  obtain ⟨z,hz⟩ := reduce_inside J k (Ideal.subset_span (by simp)) x
  have hzi : (z:𝓞 K) ∈ I := by simpa using I.sub_mem hx (hj hz)
  have hzz : z ∈ Ideal.span {(p:ℤ)} := by rw [he, Ideal.mem_comap]; exact hzi
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hzz
  have hm : (((p:ℤ)*r:ℤ):𝓞 K) ∈ J := by
    rw [Int.cast_mul,Int.cast_natCast]
    exact J.mul_mem_right _ (Ideal.subset_span (by simp))
  simpa using J.add_mem hz hm
noncomputable def pbZ : PowerBasis ℤ (𝓞 K) :=
  PowerBasis.ofAdjoinEqTop' (integral_b A_relation) A_adjoin
theorem pbZ_gen : pbZ.gen = A := by
  exact PowerBasis.ofAdjoinEqTop'_gen (integral_b A_relation) A_adjoin
theorem notUnit_A_sub_one : ¬ IsUnit (A-1) := by
  have hy : aeval (1 : ZMod 2) (minpoly ℤ pbZ.gen) = 0 := by
    rw [pbZ_gen,minpoly_b A_relation]
    exact aeval_F (by decide)
  let phi := pbZ.lift (1 : ZMod 2) hy
  have h : phi A = 1 := by rw [← pbZ_gen]; exact pbZ.lift_gen _ hy
  intro hu
  have ht := hu.map phi
  rw [map_sub,h,map_one,sub_self] at ht
  exact not_isUnit_zero ht
theorem real_places : nrRealPlaces K=1 := by
  classical
  have hreal : nrRealPlaces K ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro v w
    apply Subtype.ext
    apply (embedding_injective K)
    let f := embedding_of_isReal v.prop
    let g := embedding_of_isReal w.prop
    have h : f.toRatAlgHom = g.toRatAlgHom := by
      apply pb.algHom_ext
      change f a = g a
      apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 5)).injective
      change (f a)^5 = (g a)^5
      rw [← map_pow,← map_pow,a5,map_ofNat,map_ofNat]
    apply DFunLike.ext
    intro x
    rw [← embedding_of_isReal_apply v.prop,← embedding_of_isReal_apply w.prop]
    exact congrArg Complex.ofReal (DFunLike.congr_fun h x)
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  omega
theorem complex_places : nrComplexPlaces K=2 := by
  have hc := (card_add_two_mul_card_eq_rank K).trans degree
  rw [real_places] at hc; omega
theorem minkowski_bound :
    (4/π)^2 * ((Nat.factorial 5:ℝ) / (5:ℝ)^5 * Real.sqrt |((253125:ℤ):ℝ)|) < 32 := by
  have hs : Real.sqrt 253125 < 504 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi : (3.14:ℝ)^2 < π^2 := by gcongr; exact Real.pi_gt_d2
  norm_num [Nat.factorial]
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [hpi, hs]
end FctCube10.PureQuintic
end
section
-- C10QuinticPID
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
open FctCube10.OddMinkowski
namespace FctCube10.PureQuintic
theorem exists_root {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime)
    (hI : I.absNorm=p) :
    ∃ t : ZMod p, t^5=3 ∧ ∀ k : ℕ, t=(k:ZMod p) → A-k ∈ I := by
  rw [Ideal.absNorm_eq_natCard] at hI
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (hI.trans_ne hp.ne_zero)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at hI
  let e := (ZMod.ringEquivOfPrime _ hp hI).symm
  let q := Ideal.Quotient.mk I
  refine ⟨e (q A), ?_, ?_⟩
  · rw [← map_pow,← map_pow,A5,map_ofNat,map_ofNat]
  · intro k hk
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply e.injective
    change e (q (A-k)) = _
    rw [map_sub,map_natCast,map_sub,map_natCast,map_zero,hk,sub_self]
noncomputable def T : 𝓞 K := A^4+A^3+A^2+A+1
theorem factor_two : (A-1)*T = 2 := by
  unfold T
  linear_combination A5
theorem quartic_eq {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    (h2 : (2:𝓞 K) ∈ I) (ha : A-1 ∉ I) (n : ℕ) (hn : 0<n)
    (he : I.absNorm=2^n) (hb : I.absNorm<32) :
    I=Ideal.span {T} := by
  let := hI.isMaximal hI0
  let := Ideal.Quotient.field I
  have hcard : Nat.card ((𝓞 K) ⧸ I) = 2^n := by rw [← Ideal.absNorm_eq_natCard]; exact he
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (hcard.trans_ne (by positivity))
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let x := Ideal.Quotient.mk I A
  have hx : x^5=1 := by
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr h2
    change (Ideal.Quotient.mk I A)^5=1
    rw [← map_pow,A5,show (3:𝓞 K)=2+1 by norm_num,map_add,h0,map_one,zero_add]
  have hx0 : x≠0 := by intro h; rw [h] at hx; simp at hx
  have hx1 : x≠1 := by
    intro h
    apply ha
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_sub,map_one,sub_eq_zero]; exact h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have horder := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)
  rw [orderOf_eq_prime hx hx1,← Nat.card_eq_fintype_card,hcard] at horder
  have hn' : n < 5 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [← he]; exact hb
  have hn4 : n=4 := by interval_cases n <;> first | rfl | exact absurd horder (by decide)
  rw [hn4,show 2^4=16 by decide] at he
  have hT := (hI.mem_or_mem (show (A-1)*T ∈ I by rw [factor_two]; exact h2)).resolve_left ha
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (I.span_singleton_le_iff_mem.mpr hT)
  let B := Ideal.span {A-1}
  have hB : B.absNorm ≠ 1 :=
    fun h => notUnit_A_sub_one (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp h))
  have hN : Ideal.absNorm (Ideal.span {(2:𝓞 K)}) = 32 := by
    have hn2 : Algebra.norm ℤ (2:𝓞 K)=32 := by
      simpa [RingOfIntegers.rank,degree] using (Algebra.norm_natCast (S:=𝓞 K) ℤ 2)
    rw [Ideal.absNorm_span_singleton,hn2]; rfl
  rw [← factor_two,← Ideal.span_singleton_mul_span_singleton,hJ,map_mul,map_mul,he] at hN
  change B.absNorm*(16*J.absNorm)=32 at hN
  have hprod : B.absNorm*J.absNorm=2 := by nlinarith only [hN]
  have hp := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (show B.absNorm ∣ 2 from ⟨_,hprod.symm⟩)
  rw [hp.resolve_left hB] at hprod
  rw [hJ,Ideal.absNorm_eq_one_iff.mp (show J.absNorm=1 by omega),Ideal.mul_top]
theorem principal_small {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I ≠ ⊥)
    (hb : I.absNorm<32) : Submodule.IsPrincipal I := by
  let := hI.isMaximal hI0
  obtain ⟨p,n,hn,hpm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hpn : p<32 := lt_of_le_of_lt (Nat.le_self_pow (by omega : n≠0) p) (he ▸ hb)
  by_cases h2 : p=2
  · subst p
    norm_num at hpm
    by_cases ha : A-1 ∈ I
    · exact ⟨⟨_, (linear_eq hI hp hpm 1 (by simpa using ha)).trans (ideal_2 A A5)⟩⟩
    · exact ⟨⟨_,quartic_eq hI hI0 hpm ha n hn he hb⟩⟩
  by_cases h3 : p=3
  · subst p
    have h : A ∈ I := hI.mem_of_pow_mem (n:=5) (by rw [A5]; simpa using hpm)
    have hlin := linear_eq hI hp hpm 0 (by simpa using h)
    rw [Nat.cast_zero] at hlin
    exact ⟨⟨_, hlin.trans (ideal_3 A A5)⟩⟩
  by_cases h5 : p=5
  · subst p
    have h : A-3 ∈ I := by
      apply hI.mem_of_pow_mem (n:=5)
      rw [show (A-3)^5=5*(-3*A^4+18*A^3-54*A^2+81*A-48) by linear_combination A5]
      exact I.mul_mem_right _ (by simpa using hpm)
    exact ⟨⟨_, (linear_eq hI hp hpm 3 (by simpa using h)).trans (ideal_5 A A5)⟩⟩
  have hge : 7≤p := by
    rcases residue_control p hp hpn with h|h|h|h|h|h|h|h|h|h|h <;> omega
  have hn1 : n=1 := by
    by_contra hs
    have hn2 : 2≤n := by omega
    have h49 : 7^2 ≤ p^n := by gcongr <;> omega
    omega
  rw [hn1,pow_one] at he
  obtain ⟨t,ht,htk⟩ := exists_root hp he
  rcases residue_control p hp hpn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · omega
  · exact ⟨⟨_, (linear_eq hI hp hpm 5 (htk 5 (root_7 t ht))).trans (ideal_7 A A5)⟩⟩
  · exact absurd ht (root_11 t)
  · exact ⟨⟨_, (linear_eq hI hp hpm 9 (htk 9 (root_13 t ht))).trans (ideal_13 A A5)⟩⟩
  · exact ⟨⟨_, (linear_eq hI hp hpm 12 (htk 12 (root_17 t ht))).trans (ideal_17 A A5)⟩⟩
  · exact ⟨⟨_, (linear_eq hI hp hpm 10 (htk 10 (root_19 t ht))).trans (ideal_19 A A5)⟩⟩
  · exact ⟨⟨_, (linear_eq hI hp hpm 18 (htk 18 (root_23 t ht))).trans (ideal_23 A A5)⟩⟩
  · exact ⟨⟨_, (linear_eq hI hp hpm 2 (htk 2 (root_29 t ht))).trans (ideal_29 A A5)⟩⟩
  · exact absurd ht (root_31 t)
theorem quintic_pid : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  apply principal_small hI (nonZeroDivisors.ne_zero I.prop)
  rw [degree,complex_places,discr_K] at hN
  have h : (Ideal.absNorm (I:Ideal (𝓞 K)) : ℝ) < 32 := hN.trans_lt minkowski_bound
  exact_mod_cast h
theorem class_number_one : NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr quintic_pid
end FctCube10.PureQuintic
end
section
-- C10QuinticTransport
open Polynomial NumberField Module Algebra
open FctCube10.OddMinkowski
namespace FctCube10.PureQuintic
noncomputable def f : ℚ[X] := X^5-C 2187
noncomputable def θ : K := 3*a^2
theorem theta_five : θ^5=2187 := by
  unfold θ
  rw [mul_pow,← pow_mul,show 2*5=5*2 by decide,pow_mul,a5]
  norm_num
theorem theta_three : θ^3=81*a := by
  unfold θ
  linear_combination (27*a)*a5
theorem monic_f : f.Monic := by unfold f; monicity!
theorem degree_f : f.natDegree=5 := by unfold f; compute_degree!
theorem aeval_f : aeval θ f = 0 := by
  simp [f,theta_five]
theorem gen_of_scaled {t : K} {n : ℕ} (hn : n ≠ 0)
    (ha : n*a ∈ adjoin ℚ ({t}: Set K)) :
    adjoin ℚ ({t}: Set K) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B:=pb)
  have hh := mul_mem ((adjoin ℚ ({t}:Set K)).algebraMap_mem ((n:ℚ)⁻¹)) ha
  rw [map_inv₀,map_natCast,inv_mul_cancel_left₀ (by exact_mod_cast hn)] at hh
  exact hh
theorem theta_adjoin : adjoin ℚ ({θ}: Set K) = ⊤ := by
  apply gen_of_scaled (n:=81) (by decide)
  rw [Nat.cast_ofNat,← theta_three]
  exact pow_mem (subset_adjoin (Set.mem_singleton _)) _
noncomputable def pbT : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ θ) theta_adjoin
theorem pbT_gen : pbT.gen=θ := rfl
theorem minpoly_f : minpoly ℚ θ = f := by
  refine (minpoly.unique_of_degree_le_degree_minpoly _ _ monic_f aeval_f ?_).symm
  rw [← pbT_gen,pbT.degree_minpoly,← pbT.finrank,degree,
    degree_eq_natDegree monic_f.ne_zero,degree_f]
theorem irreducible_f : Irreducible f := by
  rw [← minpoly_f]
  exact minpoly.irreducible (IsIntegral.of_finite ℚ θ)
noncomputable def thetaEquiv : AdjoinRoot f ≃ₐ[ℚ] K :=
  AdjoinRoot.equiv' f pbT (by rw [pbT_gen,minpoly_f,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])
    aeval_f
theorem thetaEquiv_root : thetaEquiv (AdjoinRoot.root f)=θ := by
  change (AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) θ aeval_f) (AdjoinRoot.root f) = θ
  exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) θ aeval_f
noncomputable def U : (𝓞 K)ˣ := (unit_witness A A5).unit
noncomputable def u : K := -a^3-a^2+2*a+1
theorem U_value : algebraMap (𝓞 K) K (U:𝓞 K)=u := by
  change algebraMap (𝓞 K) K (-A^3-A^2+2*A+1)=u
  rw [map_add,map_add,map_sub,map_neg,map_mul,map_pow,map_pow,map_ofNat,map_one]
  rfl
theorem u_adjoin : adjoin ℚ ({u}: Set K) = ⊤ := by
  apply gen_of_scaled (n:=4838) (by decide)
  have H : u ∈ adjoin ℚ ({u}: Set K) := subset_adjoin (Set.mem_singleton _)
  have h : 5999+4331*u-494*u^2-167*u^3+45*u^4 = 4838*a := by
    unfold u
    linear_combination (45*a^7+180*a^6-90*a^5-913*a^4+6*a^3+1974*a^2-402*a-3238)*a5
  rw [Nat.cast_ofNat,← h]
  exact add_mem (sub_mem (sub_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) H))
    (mul_mem (ofNat_mem _ _) (pow_mem H _))) (mul_mem (ofNat_mem _ _) (pow_mem H _)))
    (mul_mem (ofNat_mem _ _) (pow_mem H _))
noncomputable def pbU : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ u) u_adjoin
theorem pbU_gen : pbU.gen=u := rfl
noncomputable def fu : ℚ[X] :=
  X^5-C 5*X^4-C 5*X^3+C 65*X^2+C 155*X-C 1
theorem monic_fu : fu.Monic := by unfold fu; monicity!
theorem degree_fu : fu.natDegree=5 := by unfold fu; compute_degree!
theorem aeval_fu : aeval u fu=0 := by
  simp only [fu,map_sub,map_add,map_pow,map_mul,aeval_X,map_ofNat,map_one]
  unfold u
  linear_combination (-a^10-5*a^9+30*a^7+15*a^6-84*a^5-30*a^4+165*a^3+45*a^2-170*a-70)*a5
theorem minpoly_u : minpoly ℚ u = fu := by
  refine (minpoly.unique_of_degree_le_degree_minpoly _ _ monic_fu aeval_fu ?_).symm
  rw [← pbU_gen,pbU.degree_minpoly,← pbU.finrank,degree,
    degree_eq_natDegree monic_fu.ne_zero,degree_fu]
theorem norm_u : Algebra.norm ℚ u=1 := by
  rw [← pbU_gen,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,← pbU.finrank,degree,
      pbU_gen,minpoly_u]
  norm_num [fu,coeff_X_pow]
end FctCube10.PureQuintic
end
section
-- Cube10OddSelmer
namespace FctCube10.OddSelmer
abbrev V (R : Type*) := R × R × R × R × R
def mul {R : Type*} [CommRing R] (x y : V R) : V R :=
  let (a,b,c,d,e) := x
  let (f,g,h,i,j) := y
  (a*f+3*(b*j+c*i+d*h+e*g), a*g+b*f+3*(c*j+d*i+e*h),
   a*h+b*g+c*f+3*(d*j+e*i), a*i+b*h+c*g+d*f+3*e*j,
   a*j+b*i+c*h+d*g+e*f)
def ev {R : Type*} [CommRing R] (t : R) (x : V R) : R :=
  let (a,b,c,d,e) := x
  a + b*t + c*t^2 + d*t^3 + e*t^4
theorem mul_spec {R : Type*} [CommRing R] (t : R) (ht : t^5=3) (x y : V R) :
    ev t x * ev t y = ev t (mul x y) := by
  rcases x with ⟨a,b,c,d,e⟩
  rcases y with ⟨f,g,h,i,j⟩
  dsimp [ev,mul]
  linear_combination (b*j+c*i+d*h+e*g+(c*j+d*i+e*h)*t+(d*j+e*i)*t^2+e*j*t^3)*ht
def D : V (ZMod 4) := (27,0,27,0,9)
def W : V (ZMod 4) := (4,0,6,0,9)
def U : V (ZMod 4) := (1,2,-1,-1,0)
def P : V (ZMod 4) := (1,0,-12,0,0)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem local_independence :
    ∀ a b c d e : ZMod 4,
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ D ∧ mul (a,b,c,d,e) (a,b,c,d,e) ≠ W ∧ mul (a,b,c,d,e) (a,b,c,d,e) ≠ U ∧ mul (a,b,c,d,e) (a,b,c,d,e) ≠ mul D W ∧ mul (a,b,c,d,e) (a,b,c,d,e) ≠ mul D U ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ mul W U ∧ mul (a,b,c,d,e) (a,b,c,d,e) ≠ mul (mul D W) U := by decide +kernel
theorem local_P : P = (1,0,0,0,0) ∧
    (∀ x : ZMod 8, x^5=3 → 1-12*x^2 = 5) ∧ (∀ y : ZMod 8, y^2≠5) := by decide +kernel
theorem W_local_square {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) :
    (2*w)^5-3^7 = (7+6*w)^2+8*(-279-10*w) := by
  linear_combination (32*w^3-32*w^2-4)*hw
theorem P_local_square : ((1:ℚ)/4)^5-3^7 = (1-1024*3^7:ℚ)/1024 ∧
    (1-1024*3^7:ℤ) % 8=1 := by norm_num
theorem local_evaluations {R : Type*} [CommRing R] (t : R) :
    (3*t^2)^2+9*(3*t^2)+27 = ev t (27,0,27,0,9) ∧
    (3*t^2)^2+2*(3*t^2)+4 = ev t (4,0,6,0,9) ∧
    1-4*(3*t^2) = ev t (1,0,-12,0,0) := by
  dsimp [ev]
  constructor
  · ring
  constructor <;> ring
end FctCube10.OddSelmer
end
section
-- C10QuinticCoords
open Module Algebra
namespace FctCube10.PureQuintic
open FctCube10.OddSelmer
noncomputable def evQ (z : V ℚ) : K :=
  algebraMap ℚ K z.1 + algebraMap ℚ K z.2.1*a +
  algebraMap ℚ K z.2.2.1*a^2 + algebraMap ℚ K z.2.2.2.1*a^3 +
  algebraMap ℚ K z.2.2.2.2*a^4
noncomputable def BA : Basis (Fin 5) ℚ K := pb.basis.reindex (finCongr dim)
theorem BA_pow (i : Fin 5) : BA i = a ^ i.val := by
  rw [BA,Basis.reindex_apply,pb.basis_eq_pow,pb_gen]
  rfl
def coords (z : V ℚ) : Fin 5 → ℚ :=
  ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
theorem evQ_repr (z : V ℚ) : BA.equivFun.symm (coords z) = evQ z := by
  rw [Basis.equivFun_symm_apply]
  simp [Fin.sum_univ_succ,BA_pow,Algebra.smul_def,coords,evQ]
  ring
theorem exists_ev (x : K) : ∃ z : V ℚ, x=evQ z := by
  let v := BA.equivFun x
  refine ⟨(v 0,v 1,v 2,v 3,v 4),?_⟩
  rw [←evQ_repr]
  have he : coords (v 0,v 1,v 2,v 3,v 4) = v := by funext i;fin_cases i <;> rfl
  rw [he];exact (BA.equivFun.symm_apply_apply x).symm
theorem ev_injective : Function.Injective evQ := by
  rintro ⟨p,q,r,s,t⟩ ⟨p',q',r',s',t'⟩ h
  rw [← evQ_repr, ← evQ_repr,BA.equivFun.symm.injective.eq_iff] at h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2)
    (Prod.ext (congrFun h 3) (congrFun h 4))))
theorem ev_mul (z w : V ℚ) : evQ (mul z w) = evQ z * evQ w := by
  let cast (y : V ℚ) : V K := (algebraMap ℚ K y.1,algebraMap ℚ K y.2.1,
    algebraMap ℚ K y.2.2.1,algebraMap ℚ K y.2.2.2.1,algebraMap ℚ K y.2.2.2.2)
  have h := (mul_spec a a5 (cast z) (cast w)).symm
  simpa only [evQ,cast,mul,ev,map_mul,map_add,map_ofNat] using h
end FctCube10.PureQuintic
end
section
-- Cube10PlusSelmer
namespace FctCube10.PlusSelmer
open OddSelmer
def Wpos : V (ZMod 4) := (9,0,-9,0,9)
def Dpos : V (ZMod 4) := (1407,1128,906,729,585)
def Vpos : V (ZMod 4) := (-2,-1,1,1,0)
def Ppos : V (ZMod 4) := (1,0,12,0,0)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 7000000 in
theorem independence :
    ∀ a b c d e : ZMod 4,
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ Wpos ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ Dpos ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ U ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ Vpos ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul Wpos Dpos) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul Wpos U) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul Wpos Vpos) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul Dpos U) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul Dpos Vpos) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul U Vpos) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul (mul Wpos Dpos) U) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul (mul Wpos Dpos) Vpos) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul (mul Wpos U) Vpos) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul (mul Dpos U) Vpos) ∧
    mul (a,b,c,d,e) (a,b,c,d,e) ≠ (mul (mul (mul Wpos Dpos) U) Vpos) := by decide +kernel
theorem third_independent : Ppos = (1,0,0,0,0) ∧
    (∀ x : ZMod 8, x^5=3 → 1+12*x^2 = 5) ∧ (∀ y : ZMod 8, y^2≠5) := by decide +kernel
theorem even_residue_nonzero : ∀ x : ZMod 2, x^2+x+1 ≠ 0 := by decide +kernel
theorem W_local_square {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) :
    (3*w)^5+3^7 = (7+5*w)^2+8*(240-36*w) := by
  linear_combination (243*w^3-243*w^2+218)*hw
theorem D_local_square : (21:ℤ)^5+3^7=16*255393 ∧ (255393:ℤ) % 8=1 := by norm_num
theorem P_local_square : ((1:ℚ)/4)^5+3^7 = (1+1024*3^7:ℚ)/1024 ∧
    (1+1024*3^7:ℤ) % 8=1 := by norm_num
theorem evaluations {R : Type*} [CommRing R] (t : R) (h : t^5=3) :
    (3*t^2)^2-3*(3*t^2)+9 = ev t (9,0,-9,0,9) ∧
    21+3*t^2=(t-1)^4*ev t (1407,1128,906,729,585) ∧
    1+4*(3*t^2) = ev t (1,0,12,0,0) := by
  dsimp [ev]
  refine ⟨by ring,?_,by ring⟩
  linear_combination -(585*t^3-1611*t^2+1500*t-462)*h
theorem witness_V {R : Type*} [CommRing R] (t : R) (h : t^5=3) :
    ev t (-2,-1,1,1,0) * (t^3+t+1) = 1 := by
  dsimp [ev]
  linear_combination (t+1)*h
theorem positive_units {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (t : R) (ht : 0<t) (h : t^5=3) :
    0 < ev t (1,2,-1,-1,0) ∧ 0 < ev t (-2,-1,1,1,0) := by
  have h₁ : ev t (1,2,-1,-1,0) * (13*t^4+16*t^3+20*t^2+25*t+31) = 1 := by
    dsimp [ev]
    linear_combination (-13*t^2-29*t-10)*h
  constructor
  · exact pos_of_mul_pos_left (h₁.symm ▸ one_pos : 0 < ev t (1,2,-1,-1,0) *
        (13*t^4+16*t^3+20*t^2+25*t+31)) (by positivity)
  · exact pos_of_mul_pos_left (show 0 < ev t (-2,-1,1,1,0) * (t^3+t+1) by
      rw [witness_V t h];exact one_pos) (by positivity)
end FctCube10.PlusSelmer
end
section
-- Cube10PlusTransport
open Polynomial NumberField Module Algebra
namespace FctCube10.PureQuintic.Plus
noncomputable def fp : ℚ[X] := X^5+C 2187
noncomputable def θp : K := -θ
theorem theta_five : θp^5= -2187 := by
  rw [θp,(show Odd (5:ℕ) by decide).neg_pow, PureQuintic.theta_five]
theorem monic_fp : fp.Monic := by unfold fp; monicity!
theorem degree_fp : fp.natDegree=5 := by unfold fp; compute_degree!
theorem aeval_fp : aeval θp fp = 0 := by simp [fp,theta_five]
theorem theta_adjoin : adjoin ℚ ({θp}: Set K) = ⊤ := by
  apply gen_of_scaled (n:=81) (by decide)
  rw [Nat.cast_ofNat,← theta_three]
  have h : θp ∈ adjoin ℚ ({θp}:Set K) := subset_adjoin (Set.mem_singleton _)
  have hθ : θ ∈ adjoin ℚ ({θp}:Set K) := by simpa [θp] using neg_mem h
  exact pow_mem hθ _
noncomputable def pbTp : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ θp) theta_adjoin
theorem pbTp_gen : pbTp.gen=θp := rfl
theorem minpoly_fp : minpoly ℚ θp = fp := by
  refine (minpoly.unique_of_degree_le_degree_minpoly _ _ monic_fp aeval_fp ?_).symm
  rw [← pbTp_gen,pbTp.degree_minpoly,← pbTp.finrank,degree,
    degree_eq_natDegree monic_fp.ne_zero,degree_fp]
theorem irreducible_fp : Irreducible fp := by
  rw [← minpoly_fp]
  exact minpoly.irreducible (IsIntegral.of_finite ℚ θp)
noncomputable def thetaEquiv : AdjoinRoot fp ≃ₐ[ℚ] K :=
  AdjoinRoot.equiv' fp pbTp (by rw [pbTp_gen,minpoly_fp,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])
    aeval_fp
theorem thetaEquiv_root : thetaEquiv (AdjoinRoot.root fp)=θp := by
  change (AdjoinRoot.liftAlgHom fp (Algebra.ofId ℚ K) θp aeval_fp) (AdjoinRoot.root fp) = θp
  exact AdjoinRoot.liftAlgHom_root fp (Algebra.ofId ℚ K) θp aeval_fp
noncomputable def V : (𝓞 K)ˣ :=
  ⟨-2-A+A^2+A^3,A^3+A+1,by linear_combination (A+1)*A5,by linear_combination (A+1)*A5⟩
noncomputable def v : K := -2-a+a^2+a^3
theorem V_value : algebraMap (𝓞 K) K (V:𝓞 K)=v := by
  change algebraMap (𝓞 K) K (-2-A+A^2+A^3)=v
  rw [map_add,map_add,map_sub,map_neg,map_pow,map_pow,map_ofNat]
  rfl
theorem v_adjoin : adjoin ℚ ({v}: Set K) = ⊤ := by
  apply gen_of_scaled (n:=19) (by decide)
  have H : v ∈ adjoin ℚ ({v}: Set K) := subset_adjoin (Set.mem_singleton _)
  have h : 24-70*v+262*v^2+101*v^3+10*v^4 = 19*a := by
    unfold v
    linear_combination (10*a^7+40*a^6+20*a^5-59*a^4+13*a^3+110*a^2-69*a-188)*a5
  rw [Nat.cast_ofNat,← h]
  exact add_mem (add_mem (add_mem (sub_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) H))
    (mul_mem (ofNat_mem _ _) (pow_mem H _))) (mul_mem (ofNat_mem _ _) (pow_mem H _)))
    (mul_mem (ofNat_mem _ _) (pow_mem H _))
noncomputable def pbV : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ v) v_adjoin
theorem pbV_gen : pbV.gen=v := rfl
noncomputable def fv : ℚ[X] :=
  X^5+C 10*X^4+C 25*X^3-C 10*X^2+C 5*X-C 1
theorem monic_fv : fv.Monic := by unfold fv; monicity!
theorem degree_fv : fv.natDegree=5 := by unfold fv; compute_degree!
theorem aeval_fv : aeval v fv=0 := by
  simp only [fv,map_sub,map_add,map_pow,map_mul,aeval_X,map_ofNat,map_one]
  unfold v
  linear_combination (a^10+5*a^9+5*a^8-10*a^7-15*a^6+14*a^5+15*a^4-40*a^3-35*a^2+35*a+41)*a5
theorem minpoly_v : minpoly ℚ v = fv := by
  refine (minpoly.unique_of_degree_le_degree_minpoly _ _ monic_fv aeval_fv ?_).symm
  rw [← pbV_gen,pbV.degree_minpoly,← pbV.finrank,degree,
    degree_eq_natDegree monic_fv.ne_zero,degree_fv]
theorem norm_v : Algebra.norm ℚ v=1 := by
  rw [← pbV_gen,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,← pbV.finrank,degree,
      pbV_gen,minpoly_v]
  norm_num [fv,coeff_X_pow]
end FctCube10.PureQuintic.Plus
end
