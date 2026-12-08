import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P24
import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P27
import Conjectures.Erdos.P1162.P33
import Conjectures.Erdos.P1162.P34
import Conjectures.Erdos.P1162.P35
import Conjectures.Erdos.P1162.P36
import Conjectures.Erdos.P1162.P40
import Conjectures.Erdos.P1162.P41
import Conjectures.Erdos.P1162.P42
import Conjectures.Erdos.P1162.P45
import Conjectures.Erdos.P1162.P46
import Conjectures.Erdos.P1162.P48
import Conjectures.Erdos.P1162.P49
import Conjectures.Erdos.P1162.P50
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M874
open Equiv Filter

namespace Erdos1162

theorem configurationEmbedding_isPGroup_of_even {n : ℕ} (hEven : Even n)
    (x : {x : DegreeConfiguration n // ConfigurationFull x}) :
    IsPGroup 2 (configurationEmbedding n x) := by
  have hparity : n % 2 = 0 := by
    obtain ⟨r, hr⟩ := hEven
    omega
  have hε : decide (n % 2 = 1) = false := by simp [hparity]
  have hvalid := (mem_profileFiber.mp x.val.1.property).1
  have hmarker : x.val.1.val.2 = false := by
    cases hs : x.val.1.val.2 <;> simp_all
  exact IsPGroup.of_card (by
    simpa only [hmarker, Bool.toNat_false, pow_zero, mul_one] using
      card_configurationEmbedding n x)

theorem has_even_noncanonical_singleton_predecessor {b : ℕ} (hEven : Even b)
    (H : Subgroup (Perm (Fin (b + 1)))) (hfix : HasCommonFixedPoint H)
    (hH : ¬ IsPGroup 2 H) :
    HasFixedSingletonPredecessor (fun J => J ∉ Set.range (configurationEmbedding b)) H := by
  obtain ⟨a, ha⟩ := hfix
  let J := H.comap (insertFixedSingleton a)
  have hJ : J.map (insertFixedSingleton a) = H :=
    map_comap_insertFixedSingleton_eq a H (fun g => ha g.val g.property)
  refine ⟨a, J, ?_, hJ⟩
  rintro ⟨x, hx⟩
  have hbin : IsPGroup 2 J := hx ▸ configurationEmbedding_isPGroup_of_even hEven x
  apply hH
  rw [← hJ]
  exact hbin.map (insertFixedSingleton a)

theorem card_odd_nonbinary_fixed_point_le (b : ℕ) (hOdd : Odd (b + 1)) :
    Nat.card {H : Subgroup (Perm (Fin (b + 1))) //
      HasCommonFixedPoint H ∧ ¬ IsPGroup 2 H} ≤
        (b + 1) * Nat.card {J : Subgroup (Perm (Fin b)) //
          J ∉ Set.range (configurationEmbedding b)} := by
  have hEven : Even b := by
    obtain ⟨r, hr⟩ := hOdd
    exact ⟨r, by omega⟩
  let P (J : Subgroup (Perm (Fin b))) := J ∉ Set.range (configurationEmbedding b)
  let A := {H : Subgroup (Perm (Fin (b + 1))) // HasCommonFixedPoint H ∧ ¬ IsPGroup 2 H}
  let mark (H : A) : {H // HasFixedSingletonPredecessor P H} :=
    ⟨H.val, has_even_noncanonical_singleton_predecessor hEven H.val H.property.1 H.property.2⟩
  have hinj : Function.Injective mark := fun _ _ h => Subtype.ext
    (congrArg (fun H : {H // HasFixedSingletonPredecessor P H} => H.val) h)
  exact (Nat.card_le_card_of_injective mark hinj).trans (card_hasFixedSingletonPredecessor_le b P)

theorem odd_nonbinary_fixed_point_polynomial (hEven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasCommonFixedPoint H ∧ ¬ IsPGroup 2 H) := by
  apply odd_family_polynomial_of_predecessor_card_le
    (fun n H => H ∉ Set.range (configurationEmbedding n)) _ 1 1 ?_ hEven
  filter_upwards [eventually_ge_atTop 1] with n hn hOdd
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  apply (card_odd_nonbinary_fixed_point_le b hOdd).trans
  simp only [pow_one, one_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end Erdos1162
end M874

section M877
open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

def HasTwoCommonFixedPoints {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ a c : Fin n, a ≠ c ∧ (∀ g : H, g.val a = a) ∧ ∀ g : H, g.val c = c

private theorem card_two_fixed_points_add_two_le (b : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin (b+2))) // HasTwoCommonFixedPoints H} ≤
      (b+2).descFactorial 2 * Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let A := {H : Subgroup (Perm (Fin (b+2))) // HasTwoCommonFixedPoints H}
  let Code := Fin (b+2) × Fin (b+1) × Subgroup (Perm (Fin b))
  let decode (z : Code) := (z.2.2.map (insertFixedSingleton z.2.1)).map (insertFixedSingleton z.1)
  have cover (H : A) : ∃ z : Code, decode z = H.val := by
    obtain ⟨a,c,hac,ha,hc⟩ := H.property
    obtain ⟨i,hi⟩ := exists_fixedSingletonComplement a c hac.symm
    let J := H.val.comap (insertFixedSingleton a)
    have hJ : J.map (insertFixedSingleton a) = H.val := map_comap_insertFixedSingleton_eq a H.val ha
    have hfix : ∀ g : J, g.val i = i := by
      intro g
      apply (fixedSingletonComplement a).injective
      rw [← insertFixedSingleton_apply_complement a g.val i, hi]
      exact hc ⟨insertFixedSingleton a g.val,g.property⟩
    let K := J.comap (insertFixedSingleton i)
    have hK : K.map (insertFixedSingleton i) = J := map_comap_insertFixedSingleton_eq i J hfix
    refine ⟨(a,i,K),?_⟩
    change (K.map (insertFixedSingleton i)).map (insertFixedSingleton a) = H.val
    rw [hK,hJ]
  have hinj : Function.Injective (fun H : A => (cover H).choose) := by
    intro H J e
    exact Subtype.ext ((cover H).choose_spec.symm.trans ((congrArg decode e).trans (cover J).choose_spec))
  have hplace : (b+2).descFactorial 2 = (b+2)*(b+1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, show b+2-1=b+1 by omega, Nat.mul_comm]
  rw [hplace]
  simpa only [A, Code, Nat.card_prod, Nat.card_fin, Nat.mul_assoc] using Nat.card_le_card_of_injective _ hinj

theorem card_subgroups_with_two_fixed_points_le (n : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin n)) // HasTwoCommonFixedPoints H} ≤
      n.descFactorial 2 * Nat.card (Subgroup (Perm (Fin (n-2)))) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨b,rfl⟩ : ∃ b : ℕ, n = b+2 := ⟨n-2,by omega⟩
    rw [Nat.add_sub_cancel]
    exact card_two_fixed_points_add_two_le b
  · let : IsEmpty {H : Subgroup (Perm (Fin n)) // HasTwoCommonFixedPoints H} := ⟨fun H => by
      obtain ⟨a,c,hac,_,_⟩ := H.property
      apply hac
      exact Fin.ext (by omega)⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private theorem marked_two_fixed_points_benchmark_ratio {n : ℕ} (hn : 4 ≤ n) :
    (n.descFactorial 2 : ℝ) * subgroupCountBenchmark (n-2) / subgroupCountBenchmark n ≤
      128 * ((n+1:ℕ):ℝ)^4 * (2:ℝ)^(-(1/8:ℝ)*n) := by
  let b := n-2
  have hbn : b+2 = n := by dsimp [b]; omega
  have hpoint : (n.descFactorial 2 : ℝ) * subgroupCountBenchmark b / subgroupCountBenchmark n ≤
      (4*(2:ℝ)^(((1:ℝ)+1)/4)) * (2*((n:ℝ)+1))^4 * (2:ℝ)^(-((1:ℝ)/4)*b) := by
    have h := benchmark_pointing_le_of_half_difference b 2 1 (by omega)
    rw [hbn] at h
    simpa only [Nat.reduceAdd,Nat.cast_one] using h
  have hconst : (2:ℝ)^(((1:ℝ)+1)/4) ≤ 2 := by
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hexp : (2:ℝ)^(-((1:ℝ)/4)*b) ≤ (2:ℝ)^(-(1/8:ℝ)*n) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hb : n ≤ 2*b := by dsimp [b]; omega
    linarith only [show (n:ℝ) ≤ 2*(b:ℝ) by exact_mod_cast hb]
  calc
    _ ≤ _ := hpoint
    _ ≤ (4*2)*(2*((n:ℝ)+1))^4*(2:ℝ)^(-(1/8:ℝ)*n) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by norm_num))
        (by positivity)) hexp (by positivity) (by positivity)
    _ = _ := by rw [Nat.cast_add,Nat.cast_one]; ring

theorem two_common_fixed_points_predecessor {n : ℕ} (hn : 4 ≤ n) :
    subgroupFamilyRatio n HasTwoCommonFixedPoints ≤
      128 * ((n+1:ℕ):ℝ)^4 * (2:ℝ)^(-(1/8:ℝ)*n) * subgroupFamilyRatio (n-2) (fun _ => True) := by
  let b := n-2
  have hc : (Nat.card {H : Subgroup (Perm (Fin n)) // HasTwoCommonFixedPoints H}:ℝ) ≤
      (n.descFactorial 2:ℝ)*Nat.card (Subgroup (Perm (Fin b))) := by
    exact_mod_cast card_subgroups_with_two_fixed_points_le n
  have htotal : subgroupFamilyRatio b (fun _ => True) =
      (Nat.card (Subgroup (Perm (Fin b))):ℝ)/subgroupCountBenchmark b := by
    simp [subgroupFamilyRatio]
  calc
    _ ≤ ((n.descFactorial 2:ℝ)*Nat.card (Subgroup (Perm (Fin b))))/subgroupCountBenchmark n := by
      rw [subgroupFamilyRatio]
      exact div_le_div_of_nonneg_right hc (subgroupCountBenchmark_pos n).le
    _ = ((n.descFactorial 2:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark n)*
        subgroupFamilyRatio b (fun _ => True) := by
      rw [htotal]
      field_simp [(subgroupCountBenchmark_pos b).ne',(subgroupCountBenchmark_pos n).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (marked_two_fixed_points_benchmark_ratio hn) (familyRatio_nonneg b _)

theorem odd_two_fixed_points_polynomial : OddFamilyPolynomialForwardBound (fun _ H => HasTwoCommonFixedPoints H) := by
  intro k
  refine ⟨128*(2:ℝ)^(k+4),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,
    eventually_shifted_pow_le_mul_two_rpow 1 (k+4) (c := 1/8) (by norm_num)]
    with n hn hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^(k+4)*(2:ℝ)^(-(1/8:ℝ)*n) ≤
      ((1+1:ℕ):ℝ)^(k+4)*(2:ℝ)^(-((1/8:ℝ)/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/8:ℝ)*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),
      show (1/8:ℝ)*n/2+-(1/8)*n = -((1/8)/2)*n by ring] at h
  let t : ℝ := ((n+1:ℕ):ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsmall : (2:ℝ)^(-((1/8:ℝ)/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hp : t^(k+4)*(2:ℝ)^(-(1/8:ℝ)*n) ≤ (2:ℝ)^(k+4) := by
    apply le_trans _ (mul_le_of_le_one_right (by positivity) hsmall)
    simpa only [t,Nat.reduceAdd,Nat.cast_ofNat] using hpoly
  have hcoeff : 128*t^4*(2:ℝ)^(-(1/8:ℝ)*n) ≤ (128*(2:ℝ)^(k+4))/t^k := by
    apply (le_div_iff₀ (pow_pos ht k)).mpr
    calc
      _ = 128*(t^(k+4)*(2:ℝ)^(-(1/8:ℝ)*n)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)
  have hsum : subgroupFamilyRatio (n-2) (fun _ => True) ≤
      1+∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun m => subgroupFamilyRatio m (fun _ => True))
      (fun m _ => familyRatio_nonneg m _) (Finset.mem_range.mpr (by omega))
  exact (two_common_fixed_points_predecessor hn).trans
    (mul_le_mul hcoeff hsum (familyRatio_nonneg _ _) (by positivity))

end Erdos1162
end M877

section M901
open Equiv Filter

namespace Erdos1162

theorem evenPolynomialBound_naturalSymmetricFour :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNaturalSymmetricFourAction H) := by
  have hA : (0 : ℝ) ≤ Nat.card (Perm (Fin 4) ≃* Perm (Fin 4)) := Nat.cast_nonneg _
  refine natural_symmetric_four_even_polynomial_of_quotient_maps _ hA (Eventually.of_forall ?_)
  intro b J
  have hb : (1 / 4 : ℝ) * b ≤ (3 / 8 : ℝ) * b :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg b)
  have hexp : (2 : ℝ) ^ ((1 / 4 : ℝ) * b) ≤ (2 : ℝ) ^ ((3 / 8 : ℝ) * b) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hb
  have hquot := natural_four_quotient_maps_real_le J
  rw [orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 4))),
    orbit_quotient_maps_congr J (Subgroup.topEquiv (G := Perm (Fin 3)))]
  exact hquot.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hA))

theorem evenPolynomialBound_orbitCutoff_naturalSymmetricFour (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNaturalSymmetricFourAction H) :=
  evenPolynomialBound_naturalSymmetricFour.mono fun _ _ _ hH => hH.2

end Erdos1162
end M901

section M947
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

local instance finiteNormalAxisMonoidHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

abbrev Onto (G Q : Type) [Group G] [Group Q] :=
  {f : G →* Q // Function.Surjective f}

noncomputable def epimorphismsEquiv {G Q R : Type} [Group G] [Group Q] [Group R]
    (e : Q ≃* R) : Onto G Q ≃ Onto G R where
  toFun f := ⟨e.toMonoidHom.comp f.val,e.surjective.comp f.property⟩
  invFun f := ⟨e.symm.toMonoidHom.comp f.val,e.symm.surjective.comp f.property⟩
  left_inv f := by ext x; exact e.symm_apply_apply (f.val x)
  right_inv f := by ext x; exact e.apply_symm_apply (f.val x)

noncomputable def epimorphismsEmbedding {G Q : Type} [Group G] [Group Q] :
    Onto G Q ↪ OrbitQuotientMap G Q where
  toFun f :=
    ⟨⟨⊥,Subgroup.normal_bot⟩,
      (epimorphismsEquiv (G := G) (QuotientGroup.quotientBot (G := Q)).symm) f⟩
  inj' _ _ h := (epimorphismsEquiv (G := G) (QuotientGroup.quotientBot (G := Q)).symm).injective
    (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

private theorem epimorphism_count_sum_le_of_perm_embedding {b v : ℕ} {Q : Type}
    [Group Q] [Finite Q] (f : Q →* Perm (Fin v)) (hf : Function.Injective f) :
    (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let V := f.range
  let e : Q ≃* V := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  let u : Fin v ↪ Fin (b+v) := Fin.castLEEmb (Nat.le_add_left _ _)
  apply (show (∑ J : Subgroup (Perm (Fin b)), Nat.card (Onto J Q)) ≤
      ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J V) by
    apply Finset.sum_le_sum
    intro J _
    rw [Nat.card_congr (epimorphismsEquiv (G := J) e)]
    exact Nat.card_le_card_of_injective epimorphismsEmbedding
      (epimorphismsEmbedding (G := J) (Q := V)).injective).trans
  rw [← card_inducesLocalAction u V]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem even_local_action_polynomial_of_faithful_predecessor
    {w : ℕ} (hw : 0 < w) (U : Subgroup (Perm (Fin w)))
    (f : U →* Perm (Fin (w-1))) (hf : Function.Injective f) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  let L := f.range
  let e : U ≃* L := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  have hcomp (b : ℕ) (J : Subgroup (Perm (Fin b))) :
      Nat.card (OrbitQuotientMap J U) ≤ (1*(b+1)^0)*Nat.card (OrbitQuotientMap J L) := by
    simpa only [pow_zero,mul_one,one_mul] using (orbit_quotient_maps_congr J e).le
  have hrow := subgroupFamilyRatio_le_marked_predecessor_parity hw U L
    (fun _ _ => True) (fun _ _ _ => trivial) hcomp
  obtain ⟨K,hK,hKrow⟩ := even_ambient_row_of_predecessor
    (fun m => subgroupFamilyRatio m (fun _ => True))
    (fun n => subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U))
    (fun m => familyRatio_nonneg m _) (w+0+3) (64*(1:ℝ)) (by positivity)
      (hrow.mono fun _ h => by simpa only [Nat.cast_one] using h)
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num) hKrow

theorem even_local_action_polynomial_of_proper_quotients_and_full_moment
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w))) (v : ℕ) (hv : v ≤ w)
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ (((w-v)/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop,
      (∑ J : Subgroup (Perm (Fin b)), (Nat.card {f : J →* U // Function.Surjective f} : ℝ)) ≤
        D*(2:ℝ)^(a*b)*Nat.card (Subgroup (Perm (Fin (b+v))))) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let Ax := {N : Subgroup U // N.Normal}
  let : Fintype Ax := Fintype.ofFinite _
  let z : Ax := ⟨⊥,Subgroup.normal_bot⟩
  let A : ℝ := (Finset.univ.erase z : Finset Ax).card
  apply even_polynomial_of_additive_predecessor_quotient_comparison hw U v hv
    (A := A) (by positivity) hD ha hmargin
  filter_upwards [hfull] with b hb
  let count (N : Ax) (J : Subgroup (Perm (Fin b))) : ℝ :=
    letI := N.property
    Nat.card (Onto J (U ⧸ N.val))
  have haxis (N : Ax) (hN : N ∈ Finset.univ.erase z) :
      (∑ J : Subgroup (Perm (Fin b)), count N J) ≤
        Nat.card (Subgroup (Perm (Fin (b+(w-1))))) := by
    let : N.val.Normal := N.property
    obtain ⟨f,hf⟩ := haxes N.val (fun he => (Finset.mem_erase.mp hN).1 (Subtype.ext he))
    unfold count
    rw [← Nat.cast_sum]
    exact_mod_cast epimorphism_count_sum_le_of_perm_embedding (b := b) f hf
  have hz (J : Subgroup (Perm (Fin b))) :
      count z J = (Nat.card {f : J →* U // Function.Surjective f} : ℝ) := by
    change (Nat.card (Onto J (U ⧸ (⊥ : Subgroup U))) : ℝ) = _
    rw [Nat.card_congr (epimorphismsEquiv (QuotientGroup.quotientBot (G := U)))]
  calc
    _ = ∑ J : Subgroup (Perm (Fin b)), ∑ N : Ax, count N J := by
      apply Finset.sum_congr rfl
      intro J _
      change (Nat.card (Σ N : Ax, letI := N.property; Onto J (U ⧸ N.val)) : ℝ) = _
      rw [Nat.card_sigma,Nat.cast_sum]
    _ = (∑ N : Ax, ∑ J : Subgroup (Perm (Fin b)), count N J) := Finset.sum_comm
    _ = (∑ N ∈ Finset.univ.erase z, ∑ J : Subgroup (Perm (Fin b)), count N J) +
        ∑ J : Subgroup (Perm (Fin b)), count z J := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ z)]
    _ ≤ _ := by
      apply add_le_add
      · apply (Finset.sum_le_sum haxis).trans_eq
        rw [Finset.sum_const,nsmul_eq_mul]
      · simpa only [hz] using hb

theorem even_local_action_polynomial_of_proper_quotients
    {w : ℕ} (hw : 2 ≤ w) (U : Subgroup (Perm (Fin w)))
    {D a : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hmargin : 1/8 ≤ ((w/2:ℕ):ℝ)/4-a)
    (haxes : ∀ (N : Subgroup U) [N.Normal], N ≠ ⊥ →
      ∃ f : (U ⧸ N) →* Perm (Fin (w-1)), Function.Injective f)
    (hfull : ∀ᶠ b : ℕ in atTop, ∀ J : Subgroup (Perm (Fin b)),
      (Nat.card {f : J →* U // Function.Surjective f} : ℝ) ≤ D*(2:ℝ)^(a*b)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  apply even_local_action_polynomial_of_proper_quotients_and_full_moment hw U 0 (Nat.zero_le _)
    hD ha (by simpa only [Nat.sub_zero] using hmargin) haxes
  filter_upwards [hfull] with b hb
  apply (Finset.sum_le_sum (fun J _ => hb J)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,mul_comm,Nat.add_zero]

end Erdos1162
end M947

section M948
open Equiv
open scoped commutatorElement

namespace Erdos1162

local instance finiteTernaryTargetHom {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] :
    Finite (G →* Q) := Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private abbrev powerSubgroup (p : ℕ) (G : Type) [Group G] :=
  Subgroup.normalClosure (Set.range (fun x : G => x ^ (p+1)))

private theorem powerSubgroup_map_eq {G Q : Type} [Group G] [Group Q] (p : ℕ)
    (A : Subgroup Q) [A.Normal] (hA : ∀ a : A, a ^ p = 1)
    (hQ : ∀ q : Q, q ^ (p+1) ∈ A) (f : G →* Q) (hf : Function.Surjective f) :
    (powerSubgroup p G).map f = A := by
  apply le_antisymm
  · rw [powerSubgroup, Subgroup.map_normalClosure _ f hf]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    rw [map_pow]
    exact hQ (f x)
  · intro a ha
    obtain ⟨x,rfl⟩ := hf a
    have hp : f x ^ (p+1) = f x := by
      have hp3 : f x ^ p = 1 := congrArg Subtype.val (hA ⟨f x,ha⟩)
      rw [pow_succ, hp3, one_mul]
    exact ⟨x ^ (p+1),Subgroup.subset_normalClosure ⟨x,rfl⟩,(map_pow f x (p+1)).trans hp⟩

private def powerSubgroupRestriction {G Q : Type} [Group G] [Group Q] (p : ℕ)
    (A : Subgroup Q) [A.Normal] (hQ : ∀ q : Q, q ^ (p+1) ∈ A) (f : G →* Q) :
    powerSubgroup p G →* A :=
  (f.comp (powerSubgroup p G).subtype).codRestrict A (by
    intro x
    let hK := (powerSubgroup p G).map f
    have hm : hK ≤ A := by
      dsimp only [hK, powerSubgroup]
      apply (Subgroup.map_normalClosure_le _ _).trans
      exact Subgroup.normalClosure_le_normal (by
        rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
        rw [map_pow]
        exact hQ (f g))
    exact hm ⟨x.val,x.property,rfl⟩)

private theorem epi_ker_le_of_power_character {G Q C : Type} [Group G] [Group Q] [Group C] (p : ℕ)
    (A : Subgroup Q) [A.Normal] (hA : ∀ a : A, a ^ p = 1)
    (hQ : ∀ q : Q, q ^ (p+1) ∈ A)
    (hcentral : Subgroup.centralizer (A : Set Q) ≤ A)
    (χ : A →* C) (hχ : ∀ a : A, (∀ q : Q, χ (MulAut.conjNormal q a) = 1) → a = 1)
    {f g : G →* Q} (hg : Function.Surjective g)
    (he : χ.comp (powerSubgroupRestriction p A hQ f) = χ.comp (powerSubgroupRestriction p A hQ g)) :
    f.ker ≤ g.ker := by
  let F := powerSubgroup p G
  have hFg := powerSubgroup_map_eq p A hA hQ g hg
  have hF : f.ker ⊓ F ≤ g.ker := by
    intro x hx
    let a := powerSubgroupRestriction p A hQ g ⟨x,hx.2⟩
    have ha : a = 1 := by
      apply hχ
      intro q
      obtain ⟨y,rfl⟩ := hg q
      have hxy : y*x*y⁻¹ ∈ F := (inferInstance : F.Normal).conj_mem _ hx.2 y
      have hfxy : powerSubgroupRestriction p A hQ f ⟨y*x*y⁻¹,hxy⟩ = 1 := by
        apply Subtype.ext
        change f (y*x*y⁻¹)=1
        simp [show f x = 1 from hx.1]
      have hgxy : powerSubgroupRestriction p A hQ g ⟨y*x*y⁻¹,hxy⟩ =
          MulAut.conjNormal (g y) a := by
        apply Subtype.ext
        change g (y*x*y⁻¹) = g y*g x*(g y)⁻¹
        simp only [map_mul,map_inv]
      have h := DFunLike.congr_fun he (⟨y*x*y⁻¹,hxy⟩ : F)
      change χ (powerSubgroupRestriction p A hQ f _) = χ (powerSubgroupRestriction p A hQ g _) at h
      rw [hfxy,hgxy,map_one] at h
      exact h.symm
    exact congrArg Subtype.val ha
  intro x hx
  have hAx : g x ∈ A := by
    apply hcentral
    rw [Subgroup.mem_centralizer_iff_commutator_eq_one']
    intro a ha
    obtain ⟨y,hy,rfl⟩ := (show a ∈ F.map g from hFg ▸ ha)
    rw [← map_commutatorElement]
    exact hF (Subgroup.commutator_le_inf f.ker F (Subgroup.commutator_mem_commutator hx hy))
  have hpower : g x ^ (p+1) = 1 := by
    rw [← map_pow]
    exact hF ⟨f.ker.pow_mem hx (p+1),Subgroup.subset_normalClosure ⟨x,rfl⟩⟩
  have hexponent : g x ^ p = 1 := congrArg Subtype.val (hA ⟨g x,hAx⟩)
  rw [pow_succ,hexponent,one_mul] at hpower
  exact hpower

theorem epimorphism_card_le_of_power_character
    {Q C : Type} [Group Q] [Finite Q] [Group C] [Finite C] [IsCyclic C]
    (p : ℕ) (A : Subgroup Q) [A.Normal]
    (hA : ∀ a : A, a ^ p = 1) (hQ : ∀ q : Q, q ^ (p+1) ∈ A)
    (hcentral : Subgroup.centralizer (A : Set Q) ≤ A)
    (χ : A →* C) (hχ : ∀ a : A, (∀ q : Q, χ (MulAut.conjNormal q a) = 1) → a = 1)
    {b : ℕ} (J : Subgroup (Perm (Fin b))) :
    (Nat.card {f : J →* Q // Function.Surjective f} : ℝ) ≤
      Nat.card (Q ≃* Q) * (2:ℝ)^((8/15:ℝ)*b) := by
  classical
  let G := powerSubgroup p J
  let F := G.map J.subtype
  let e : G ≃* F := G.equivMapOfInjective J.subtype Subtype.val_injective
  let label (f : {f : J →* Q // Function.Surjective f}) : G →* C :=
    χ.comp (powerSubgroupRestriction p A hQ f.val)
  have hcount := card_surjective_le_card_mul_card_mulAut label (fun f g he =>
    le_antisymm (epi_ker_le_of_power_character p A hA hQ hcentral χ hχ g.property he)
      (epi_ker_le_of_power_character p A hA hQ hcentral χ hχ f.property he.symm))
  have hlabel : (Nat.card (G →* C) : ℝ) ≤ (2:ℝ)^((8/15:ℝ)*b) := by
    rw [Nat.card_congr e.monoidHomCongrLeftEquiv]
    exact permutation_hom_to_cyclic_le F C
  have hreal : (Nat.card {f : J →* Q // Function.Surjective f} : ℝ) ≤
      Nat.card (Q ≃* Q) * Nat.card (G →* C) := by
    rw [mul_comm]
    exact_mod_cast hcount
  exact hreal.trans (mul_le_mul_of_nonneg_left hlabel (Nat.cast_nonneg _))

end Erdos1162
end M948

section M956
open Equiv Filter MulAction

namespace Erdos1162

def HasOriginalThreePairSixModel (U : Subgroup (Perm (Fin 6))) : Prop :=
  ∃ h : IsPretransitive U (Fin 6), letI := h
    ∃ (x : Fin 6) (B : Set (Fin 6)), IsMinimalBlock U x B ∧ Nat.card B = 2

def HasOriginalThreePairSixAction {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin 6)), HasOriginalThreePairSixModel U ∧ ∃ u, InducesLocalAction H u U

private theorem six_five_even_polynomial (U : Subgroup (Perm (Fin 6)))
    (f : U →* Perm (Fin 5)) (hf : Function.Injective f) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨K,hK,hrow⟩ := six_faithful_five_even_forward_row U f hf
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK (by norm_num) hrow

theorem three_pair_six_easy_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun n (H : Subgroup (Perm (Fin n))) =>
      ∃ U : Subgroup (Perm (Fin 6)),
        (IsCyclic U ∨
          (∃ f : U →* Perm (Fin 4), Function.Injective f) ∨
          Nonempty (U ≃* Perm (Fin 3) × Multiplicative (ZMod 2))) ∧
        ∃ u, InducesLocalAction H u U) := by
  let P (U : Subgroup (Perm (Fin 6))) := IsCyclic U ∨
    (∃ f : U →* Perm (Fin 4), Function.Injective f) ∨
    Nonempty (U ≃* Perm (Fin 3) × Multiplicative (ZMod 2))
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have h := even_family_polynomial_exists_finite
    (fun (U : T) n (H : Subgroup (Perm (Fin n))) => ∃ u, InducesLocalAction H u U.val) (fun U => by
      rcases U.property with hc | ⟨f,hf⟩ | ⟨e⟩
      · let := hc
        exact cyclic_local_action_even_polynomial (by decide) U.val
      · let i := Fin.castLEEmb (by decide : 4 ≤ 5)
        exact six_five_even_polynomial U.val ((Perm.viaEmbeddingHom i).comp f)
          ((Perm.viaEmbeddingHom_injective i).comp hf)
      · obtain ⟨f,hf⟩ := symmetricThree_binary_faithful_five
        exact six_five_even_polynomial U.val (f.comp e.some.toMonoidHom) (hf.comp e.some.injective))
  apply h.mono
  rintro n _ H ⟨U,hU,u,hu⟩
  exact ⟨⟨U,hU⟩,u,hu⟩

theorem three_pair_six_even_polynomial_of_central_products
    (hA : ∀ U : Subgroup (Perm (Fin 6)), Nonempty (U ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) →
      EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U))
    (hS : ∀ U : Subgroup (Perm (Fin 6)), Nonempty (U ≃* Perm (Fin 4) × Multiplicative (ZMod 2)) →
      EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H) := by
  let P (U : Subgroup (Perm (Fin 6))) := Nonempty (U ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) ∨
    Nonempty (U ≃* Perm (Fin 4) × Multiplicative (ZMod 2))
  let T := {U : Subgroup (Perm (Fin 6)) // P U}
  have h := even_family_polynomial_exists_finite
    (fun (U : T) n (H : Subgroup (Perm (Fin n))) => ∃ u, InducesLocalAction H u U.val)
    (fun U => U.property.elim (hA U.val) (hS U.val))
  apply (three_pair_six_easy_even_polynomial.union h).mono
  rintro n he H ⟨U,⟨ht,x,B,hB,hsize⟩,u,hu⟩
  let := ht
  rcases threePairSixClassification_of_card_fibre_eq_two hB hsize with hc | hf | h3 | hA | hS
  · exact Or.inl ⟨U,Or.inl hc,u,hu⟩
  · exact Or.inl ⟨U,Or.inr (Or.inl hf),u,hu⟩
  · exact Or.inl ⟨U,Or.inr (Or.inr h3),u,hu⟩
  · exact Or.inr ⟨⟨U,Or.inl hA⟩,u,hu⟩
  · exact Or.inr ⟨⟨U,Or.inr hS⟩,u,hu⟩

end Erdos1162
end M956

section M958
open Equiv Filter
open scoped BigOperators

namespace Erdos1162

theorem symmetric_four_binary_even_polynomial (U : Subgroup (Perm (Fin 6)))
    (e : U ≃* Perm (Fin 4) × Multiplicative (ZMod 2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨A,D,hA,hD,hcount⟩ := symmetric_four_binary_quotient_sum_le
  apply even_polynomial_of_additive_predecessor_quotient_comparison
    (by decide : 2 ≤ 6) U 2 (by decide) hA hD (a := 1/4) (by norm_num) (by norm_num)
  filter_upwards [] with b
  simpa only [orbit_quotient_maps_congr _ e,show (6:ℕ)-1=5 by decide] using hcount b

end Erdos1162
end M958

section M1027
open Equiv MulAction

namespace Erdos1162

open WreathProduct

def NineDiagonalLocalAction (U : Subgroup (Perm (Fin 9))) : Prop :=
  ∃ htrans : IsPretransitive U (Fin 9),
    letI := htrans
    ∃ (x : Fin 9) (B : Set (Fin 9)) (hB : IsMinimalBlock U x B) (hsize : Nat.card B = 3),
      let E := nineTripleTranslationKernel U hB hsize
      let φ := tripleBlockSignWreath U hB hsize
      (∀ r : U ⧸ E, (φ r).right = 1 → ∀ i j : blockSystem U B, (φ r).left i = (φ r).left j) ∧
        (∃ r : U ⧸ E, (φ r).right = 1 ∧ ∃ i : blockSystem U B, (φ r).left i ≠ 1)

def HasNineDiagonalOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, NineDiagonalLocalAction U ∧ ∃ u, InducesLocalAction H u U

private theorem nine_imprimitive_fibre_three (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hprod : r*s = 9) : r = 3 := by
  have hle : r ≤ 9 := Nat.le_of_dvd (by decide) ⟨s,hprod.symm⟩
  interval_cases r <;> omega

theorem nine_imprimitive_sign_cases
    (U : Subgroup (Perm (Fin 9))) [IsPretransitive U (Fin 9)] (hU : ¬ IsPreprimitive U (Fin 9)) :
    NineSignlessLocalAction U ∨ NineMixedLocalAction U ∨ NineDiagonalLocalAction U := by
  classical
  obtain ⟨B,hB⟩ := exists_isMinimalBlock hU (0 : Fin 9)
  have hprod := hB.card_mul_card_blockSystem
  rw [Nat.card_fin] at hprod
  have hsize := nine_imprimitive_fibre_three _ _ hB.two_le_card hB.two_le_card_blockSystem hprod
  let φ := tripleBlockSignWreath U hB hsize
  let t := wreathTopHom φ
  by_cases hsign : t.ker = ⊥
  · left
    unfold NineSignlessLocalAction
    exact ⟨inferInstance,0,B,hB,hsize,hsign⟩
  right
  by_cases hmix : HasMixedTernarySigns φ
  · left
    unfold NineMixedLocalAction
    exact ⟨inferInstance,0,B,hB,hsize,hmix⟩
  right
  refine ⟨inferInstance,0,B,hB,hsize,?_,?_⟩
  · intro g hg i j
    by_contra hne
    apply hmix
    unfold HasMixedTernarySigns
    exact ⟨g,hg,i,j,hne⟩
  · obtain ⟨g,hgne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hsign
    have htop : (φ g.val).right = 1 := g.property
    refine ⟨g.val,htop,?_⟩
    by_contra hn
    apply hgne
    apply Subtype.ext
    have hφ : Function.Injective φ := QuotientGroup.kerLift_injective _
    apply hφ
    change φ g.val = φ 1
    rw [map_one]
    apply SemidirectProduct.ext
    · funext i
      exact not_not.mp (fun h => hn ⟨i,h⟩)
    · exact htop

end Erdos1162
end M1027

section M239
namespace Erdos1162

namespace BinaryNormalF

end BinaryNormalF

namespace CyclicBlockCoordinates

open Equiv BinaryNormalF BinaryPermutationGeneration ExtraspecialBinaryModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

omit [Finite X] in
private theorem quotient_derived_mul_card (N : Subgroup U) [N.Normal]
    (hN : N ≤ commutator U) :
    Nat.card (commutator (U ⧸ N)) * Nat.card N = Nat.card (commutator U) := by
  have h := N.relIndex_mul_card (K := commutator U)
  have hidx : N.relIndex (commutator U) = Nat.card (commutator (U ⧸ N)) := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N),← Subgroup.relIndex_ker]
    exact congrArg (fun H : Subgroup U => H.relIndex (commutator U))
      (QuotientGroup.ker_mk' N).symm
  rwa [hidx,inf_eq_left.mpr hN] at h

private theorem normalF_unit_center_le_of_source_card (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a)
    (b k z : ℕ) (hb : 0 < b) (hN : 2*b ≤ Nat.card N)
    (hsource : Nat.card U = 32*k) (hsmall : 4*k ≤ b*2^z) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^z := by
  let Z := Subgroup.center (U ⧸ N)
  have hnoncomm : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
  have hcenter : 4 * Nat.card Z ≤ Nat.card (U ⧸ N) := by
    rw [← Z.index_mul_card]
    exact Nat.mul_le_mul_right _ (four_le_index_center_of_not_isMulCommutative hnoncomm)
  have hprod := N.card_eq_card_quotient_mul_card_subgroup
  have hc : (Nat.card Z * b) * 8 ≤ (2^z * b) * 8 := calc
    _ = (4 * Nat.card Z) * (2 * b) := by
      rw [show (8 : ℕ) = 4*2 by decide]
      ac_rfl
    _ ≤ Nat.card (U ⧸ N) * Nat.card N := Nat.mul_le_mul hcenter hN
    _ = 32*k := hprod.symm.trans hsource
    _ = (4*k)*8 := by
      rw [show (32 : ℕ) = 4*8 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ ((hsmall).trans_eq (Nat.mul_comm _ _))
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hc (by decide)) hb

theorem extraspecial_unit_packet_of_full_axes
    (htop : F.blockPerm.range = ExtraspecialBlock.finBlock) (hAb : Nat.card (Group.Abelianization U) = 32)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a)
    (hproperF : F.normalSpace F.blockKernel le_rfl = ⊤ → N ≤ F.blockKernel →
      ∀ a : Fin 15, a = 0 ∨ a = 1 →
        (∀ v : BitVec 8, vector v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right ↔
          inMask (moduleMask a) v = true) →
        ∃ W : Subgroup (U ⧸ N), W.Normal ∧
          commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let B := N ⊓ F.blockKernel
  let K := F.normalSpace F.blockKernel le_rfl
  let A := F.normalSpace B inf_le_right
  have hcardK : Nat.card K = Nat.card F.blockKernel := F.card_normalSpace_eq _ _
  have hcardA : Nat.card A = Nat.card B := F.card_normalSpace_eq _ _
  have hsource : Nat.card U = 32 * Nat.card K := by
    have hc := Subgroup.card_ker_mul_card_range F.blockPerm
    have ht : Nat.card ExtraspecialBlock.finBlock = 32 :=
      (Nat.card_congr ExtraspecialBlock.relabel.toEquiv).symm.trans ExtraspecialBlock.card_block
    rw [htop,ht,← hcardK] at hc
    exact hc.symm.trans (Nat.mul_comm _ _)
  have hD : Nat.card (commutator U) = Nat.card K := by
    have hc := (commutator U).index_mul_card
    change Nat.card (Group.Abelianization U) * Nat.card (commutator U) = Nat.card U at hc
    rw [hAb,hsource] at hc
    exact Nat.eq_of_mul_eq_mul_left (by decide) hc
  have hprod := quotient_derived_mul_card N hND
  rw [hD] at hprod
  have hstabK : Stable ExtraspecialBlock.finBlock K := by
    rw [← htop]
    exact F.normalSpace_stable _ _
  have hstabA : Stable ExtraspecialBlock.finBlock A := by
    rw [← htop]
    exact F.normalSpace_stable _ _
  have hAK : A ≤ K := F.normalSpace_mono _ _ inf_le_right
  obtain ⟨hker,hnonker⟩ := unitAxisEnvelope hstabK hstabA hAK
  have hcenter := F.normalF_center_axis_capacities htop N
  by_cases hN : N ≤ F.blockKernel
  · rcases hker with ⟨hfull,a,ha,hmask⟩ | ⟨d,z,hd,hz,hbudget,hz4⟩
    · exact hproperF hfull hN a ha hmask
    · have ha : Nat.card A = Nat.card N := by
        rw [hcardA,show B = N from inf_eq_left.mpr hN]
      have hdQ : Nat.card (commutator (U ⧸ N)) ≤ 2^d := by
        rw [ha,Nat.mul_comm] at hd
        exact Nat.le_of_mul_le_mul_right (hprod.trans_le hd) Nat.card_pos
      have hc := (hcenter.2 hN).trans hz
      rw [ha] at hc
      have hzQ := Nat.le_of_mul_le_mul_right (hc.trans_eq (Nat.mul_comm _ _))
        (Nat.card_pos (α := N))
      exact exists_normal_subgroup_log_bound_of_card_bounds hdQ hzQ hbudget hz4
  · have hdouble : 2 * Nat.card A ≤ Nat.card N := by
      have hcard := F.blockKernel.relIndex_mul_card (K := N)
      rw [Subgroup.relIndex_ker,inf_comm] at hcard
      have hmap : N.map F.blockPerm ≠ ⊥ := by
        intro he
        apply hN
        intro u hu
        have hm : F.blockPerm u ∈ N.map F.blockPerm := ⟨u,hu,rfl⟩
        rw [he] at hm
        exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp hm)
      rw [hcardA,← hcard]
      exact Nat.mul_le_mul_right _ ((N.map F.blockPerm).one_lt_card_iff_ne_bot.mpr hmap)
    obtain ⟨d,z,hd,hz,hbudget,hz4⟩ := hnonker
    have hdQ : Nat.card (commutator (U ⧸ N)) ≤ 2^d := by
      have hc := Nat.mul_le_mul_left (Nat.card (commutator (U ⧸ N))) hdouble
      rw [hprod] at hc
      exact Nat.le_of_mul_le_mul_right (hc.trans (hd.trans_eq (Nat.mul_comm _ _)))
        (Nat.mul_pos (by decide) (Nat.card_pos (α := A)))
    have hzQ : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^z := by
      rcases hz with hc | hc
      · have hmul := Nat.mul_le_mul_right (2^z) hdouble
        have hcap := (hcenter.1.trans hc).trans hmul
        exact Nat.le_of_mul_le_mul_right (hcap.trans_eq (Nat.mul_comm _ _))
          (Nat.card_pos (α := N))
      · exact normalF_unit_center_le_of_source_card N hnonab _ _ _ Nat.card_pos hdouble hsource hc
    exact exists_normal_subgroup_log_bound_of_card_bounds hdQ hzQ hbudget hz4

end CyclicBlockCoordinates

end Erdos1162
end M239

section M283
open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

omit [IsPretransitive F.blockPerm.range (Fin 8)] in
private theorem rank_six_saturates_pair_frame (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U)
    (b d : ℕ) (hsum : b+d = 6) (hker : normalGenerationNumber F.blockKernel ≤ b)
    (htop : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ d) :
    normalGenerationNumber F.blockKernel = b ∧ normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) = d ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ F.blockKernel := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  have hK : (⊤ : Subgroup U) ⊓ f.ker = F.blockKernel := by rw [top_inf_eq,MonoidHom.ker_rangeRestrict]
  have hI : (⊤ : Subgroup U).map f = ⊤ := Subgroup.map_top_of_surjective _ hf
  have hl : b+d ≤ normalGenerationNumber (⊤ : Subgroup U) := by rw [hsum,normalGenerationNumber_top_eq_rank]; exact hrank
  obtain ⟨hb,hd,he,_⟩ := relativeBurnside_saturation_of_intersection_image f hf hU
    (⊤ : Subgroup U) b d hl (hK.symm ▸ hker) (hI.symm ▸ htop)
  rw [hK] at hb he
  rw [hI] at hd
  exact ⟨hb,hd,he⟩

theorem regular_top_rank_six_profile (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U)
    (hsq : ∀ g : U, (F.blockPerm g)^2 = 1) :
    normalGenerationNumber F.blockKernel = 3 ∧ normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) = 3 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ F.blockKernel := by
  have hker := F.normalGen_le_three_of_elementary_eight_top ElementaryEightModule.regular_three_seeds
    hsq F.blockKernel le_rfl
  have htop : normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) ≤ 3 := by
    apply normalGen_le_of_binary_card_le_pow (hU.of_surjective _ F.blockPerm.rangeRestrict_surjective)
    rw [Subgroup.card_top,F.card_top_eq_eight_of_elementary hsq]
    decide +kernel
  exact F.rank_six_saturates_pair_frame hU hrank 3 3 rfl hker htop

theorem nonelementary_top_rank_six_profile (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U)
    (hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1) :
    normalGenerationNumber F.blockKernel = 2 ∧ normalGenerationNumber (⊤ : Subgroup F.blockPerm.range) = 4 ∧
      relativeBurnsideDenominator F.blockKernel = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ F.blockKernel ∧
      ∃ e : Perm (Fin 8), F.blockPerm.range.map (MulAut.conj e).toMonoidHom = ExtraspecialBlock.finBlock := by
  have hTop := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hker : normalGenerationNumber F.blockKernel ≤ 2 := by
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hU inferInstance hsq le_rfl
  have hGt (x y : Fin 8) : ∃ g ∈ F.blockPerm.range, g x = y := by
    obtain ⟨g,hg⟩ := exists_smul_eq F.blockPerm.range x y
    exact ⟨g.val,g.property,hg⟩
  have htop := normalGenerationNumber_le_four_of_degree_eight hTop hGt (⊤ : Subgroup F.blockPerm.range)
  obtain ⟨hb,hd,he⟩ := F.rank_six_saturates_pair_frame hU hrank 2 4 rfl hker htop
  have hE := degreeEight_normalGen_le_three_or_conj_finBlock F.blockPerm.range hTop (⊤ : Subgroup F.blockPerm.range)
  exact ⟨hb,hd,he,(hE.resolve_left (by omega)).2⟩

end Erdos1162.CyclicBlockCoordinates
end M283

section M291
namespace Erdos1162.BinaryHighTop

open Equiv TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule

theorem subgroup_card_eq_row {G : Subgroup Element} {m : Mask}
    (hm : IndexTwoCensus.members G = maskRow m) : Nat.card G = (maskRow m).card := by
  classical
  rw [← hm,Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype (IndexTwoCensus.members G) (fun _ => IndexTwoCensus.mem_members)

theorem mem_group_iff_mem_topWords {G : Subgroup Element} {m : Mask}
    (hm : IndexTwoCensus.members G = maskRow m) (w : Fin 128) :
    (⟨w⟩ : Element) ∈ G ↔ w ∈ topWords m := by
  rw [← IndexTwoCensus.mem_members,hm,mem_maskRow,mem_topWords]
  rfl

theorem subgroup_mask_join {G H : Subgroup Element} {m n : Mask}
    (hm : IndexTwoCensus.members G = maskRow m) (hn : IndexTwoCensus.members H = maskRow n)
    (hGH : G ≤ H) : m ||| n = n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or]
  cases hm' : m.getLsbD i
  · simp
  · let w : Fin 128 := ⟨i,hi⟩
    have hG : (⟨w⟩ : Element) ∈ G := (mem_group_iff_mem_topWords hm w).mpr
      ((mem_topWords m w).mpr hm')
    have hn' := (mem_topWords n w).mp ((mem_group_iff_mem_topWords hn w).mp (hGH hG))
    change n.getLsbD i = true at hn'
    rw [hn',Bool.true_or]

theorem card_comap_elementPermutation (J : Subgroup (Perm (Fin 8))) (hJ : J ≤ elementPermutation.range) :
    Nat.card (J.comap elementPermutation) = Nat.card J := by
  have he := Subgroup.equivMapOfInjective (J.comap elementPermutation) elementPermutation
    elementPermutation_injective
  rw [Nat.card_congr he.toEquiv,Subgroup.map_comap_eq_self hJ]

private theorem vector_actWord_top {T : Subgroup (Perm (Fin 8))}
    (g : T) (w : Fin 128) (hg : g.val = elementPermutation ⟨w⟩) (a : BitVec 8) :
    vector (actWord w a ^^^ a) = shift g⁻¹ (vector a) + vector a := by
  funext i
  rw [vector_xor,Pi.add_apply,Pi.add_apply,vector_actWord,shift_apply,inv_inv]
  change vector a (action (word w) i) + vector a i = vector a (g.val i) + vector a i
  rw [hg,elementPermutation_apply,action_word_eq_bitAction]

theorem fixedAxis_card_le_codes {T : Subgroup (Perm (Fin 8))}
    {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {k a : Fin 15}
    (hE : ExtraspecialBlock.finBlock ≤ T)
    (hK : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {v // BinaryTopQuotient.fixedAxis T K A v} ≤ (carryFixedCodes k a).length := by
  let f (v : {v // BinaryTopQuotient.fixedAxis T K A v}) : {v // fixedAxis K A v} :=
    ⟨v.val,v.property.1,fun g => v.property.2 ⟨g.val,hE g.property⟩⟩
  refine (Nat.card_le_card_of_injective f ?_).trans (fixed_axis_le hK hA)
  intro v w hvw
  apply Subtype.ext
  exact congrArg (fun x : {v // fixedAxis K A v} => x.val) hvw

theorem topAxis_card_le_codes {G : Subgroup Element} {m j : Mask}
    {T J : Subgroup (Perm (Fin 8))} {K A : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {k a : Fin 15}
    (hT : T = G.map elementPermutation)
    (hm : IndexTwoCensus.members G = maskRow m)
    (hj : IndexTwoCensus.members (J.comap elementPermutation) = maskRow j)
    (hpair : RankFivePair m k)
    (hK : ∀ v, vector v ∈ K ↔ inMask (moduleMask k) v = true)
    (hA : ∀ v, vector v ∈ A ↔ inMask (moduleMask a) v = true) :
    Nat.card {g // BinaryTopQuotient.topAxis T K A J g} ≤ (quotientActorWords m k a j).length := by
  classical
  have hword (g : T) : ∃ w : Fin 128, w ∈ topWords m ∧ g.val = elementPermutation ⟨w⟩ := by
    obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp (hT.le g.property)
    exact ⟨x.val,(mem_group_iff_mem_topWords hm x.val).mp hx,he.symm⟩
  let f (g : {g // BinaryTopQuotient.topAxis T K A J g}) :
      {w : Fin 128 // w ∈ quotientActorWords m k a j} := by
    let w := (hword g.val).choose
    obtain ⟨hwm,hwg⟩ := (hword g.val).choose_spec
    refine ⟨w,List.mem_filter.mpr ⟨hwm,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩⟩
    · apply List.all_eq_true.mpr
      intro v hv
      apply (hA _).mp
      rw [vector_actWord_top g.val w hwg]
      exact g.property.1 (vector v) ((hK v).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hv)))
    · apply List.all_eq_true.mpr
      intro u hu
      have hut := actorTest_mem_top hpair hu
      have huG := (mem_group_iff_mem_topWords hm u).mpr hut
      let t : T := ⟨elementPermutation ⟨u⟩,hT.ge ⟨⟨u⟩,huG,rfl⟩⟩
      have huJ : (⟨commutatorWord w u⟩ : Element) ∈ J.comap elementPermutation := by
        change elementPermutation ⟨commutatorWord w u⟩ ∈ J
        rw [commutatorWord_action,← hwg]
        exact g.property.2 t
      exact (mem_topWords j _).mp ((mem_group_iff_mem_topWords hj _).mp huJ)
  apply card_code_list _ f
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  have hwh : (hword g.val).choose = (hword h.val).choose := congrArg Subtype.val he
  rw [(hword g.val).choose_spec.2,(hword h.val).choose_spec.2,hwh]

open scoped commutatorElement

theorem denominator_top_test {X : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (N : Subgroup U) [N.Normal]
    {k a : Fin 15} {j : Mask}
    (hj : IndexTwoCensus.members ((N.map F.blockPerm).comap elementPermutation) = maskRow j)
    (hk : ∀ v : BitVec 8, vector v ∈ F.normalSpace F.blockKernel le_rfl ↔
      inMask (moduleMask k) v = true)
    (ha : ∀ v : BitVec 8, vector v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right ↔
      inMask (moduleMask a) v = true) :
    (topWords j).all (trivialOnKernel k a) = true := by
  apply List.all_eq_true.mpr
  intro w hw
  have htop := (mem_group_iff_mem_topWords hj w).mpr hw
  obtain ⟨u,hu,hwu⟩ := htop
  let g : F.blockPerm.range := F.blockPerm.rangeRestrict u
  apply List.all_eq_true.mpr
  intro v hv
  have hvK := (hk v).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hv))
  obtain ⟨x,hx⟩ := hvK
  let y : F.blockKernel := ⟨x.val,x.property⟩
  let d : F.blockKernel := MulAut.conjNormal u⁻¹ y * y⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel :=
    ⟨Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator
      (N.inv_mem hu) (Subgroup.mem_top _)),d.property⟩
  have hbits : F.displacement d = shift g⁻¹ (vector v) + vector v := by
    change F.displacement (↑(MulAut.conjNormal u⁻¹ y * y⁻¹) : U) = _
    rw [F.bits_commutator_eq_top_difference,map_inv]
    change shift g⁻¹ (F.displacement y) + F.displacement y = _
    rw [show F.displacement y = vector v from hx]
  apply (ha _).mp
  rw [vector_actWord_top g w hwu,← hbits]
  exact ⟨⟨d.val,hd⟩,rfl⟩

end Erdos1162.BinaryHighTop
end M291

section M391
namespace Erdos1162.RegularOuterCarry

open Equiv MulAction CyclicBlockCoordinates ElementaryEightModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def physicalBlockLabels : BitVec 3 ≃ Fin 8 where
  toFun q := ![0,7,2,1,4,3,6,5] q.toFin
  invFun j := BitVec.ofFin (![0,3,2,5,4,7,6,1] j)
  left_inv q := by
    revert q
    decide +kernel
  right_inv j := by
    revert j
    decide +kernel

private def translationWords : Fin 8 → Perm (Fin 8) :=
  let a := binaryCommonRegularTranslation 0
  let b := binaryCommonRegularTranslation 1
  let c := binaryCommonRegularTranslation 2
  ![1,a,b,a*b,c,a*c,b*c,a*b*c]

private theorem translationWords_apply (q : BitVec 3) (j : Fin 8) :
    translationWords q.toFin j = physicalBlockLabels (q ^^^ physicalBlockLabels.symm j) := by
  revert q j
  decide +kernel

private theorem translationWords_mem (j : Fin 8) :
    translationWords j ∈ Subgroup.closure (Set.range binaryCommonRegularTranslation) := by
  let C := Subgroup.closure (Set.range binaryCommonRegularTranslation)
  have h (i : Fin 3) : binaryCommonRegularTranslation i ∈ C := Subgroup.subset_closure ⟨i,rfl⟩
  fin_cases j
  · exact C.one_mem
  · exact h 0
  · exact h 1
  · exact C.mul_mem (h 0) (h 1)
  · exact h 2
  · exact C.mul_mem (h 0) (h 2)
  · exact C.mul_mem (h 1) (h 2)
  · exact C.mul_mem (C.mul_mem (h 0) (h 1)) (h 2)

private theorem regularTranslation_apply (i : Fin 3) (j : Fin 8) :
    binaryCommonRegularTranslation i j =
      physicalBlockLabels ((BitVec.ofNat 3 (2^i.val)) ^^^ physicalBlockLabels.symm j) := by
  revert i j
  decide +kernel

private def xorColumnWord (q : BitVec 4) : BitVec 8 :=
  (if q.getLsbD 0 then 15 else 0) ^^^ (if q.getLsbD 1 then 105 else 0) ^^^
    (if q.getLsbD 2 then 165 else 0) ^^^ (if q.getLsbD 3 then 60 else 0)

set_option maxRecDepth 10000 in
private theorem row27_columnWords :
    ∀ w, maskHas (regularRows 27).mask w ↔ ∃ q, xorColumnWord q = w := by
  decide +kernel

private theorem row27_columnWord_apply :
    ∀ (q : BitVec 4) (j : Fin 8),
      linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) (digitVector 4 q.toNat) j =
        decode (xorColumnWord q) (physicalBlockLabels.symm j) := by
  decide +kernel

private theorem coeff_vector_surjective :
    Function.Surjective (fun q : BitVec 4 => digitVector 4 q.toNat) := by
  change ∀ v : Fin 4 → ZMod 2, ∃ q : BitVec 4, digitVector 4 q.toNat = v
  decide +kernel

private theorem row27_physical_kernel (w : BitVec 8) :
    maskHas (regularRows 27).mask w ↔
      (fun j => decode w (physicalBlockLabels.symm j)) ∈ BinaryRankTenSplitRows.Regular.innerKernel := by
  rw [row27_columnWords]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨digitVector 4 q.toNat,funext (row27_columnWord_apply q)⟩
  · rintro ⟨v,hv⟩
    obtain ⟨q,rfl⟩ := coeff_vector_surjective v
    refine ⟨q,decode_injective (funext fun x => ?_)⟩
    have h := (row27_columnWord_apply q (physicalBlockLabels x)).symm.trans
      (congrFun hv (physicalBlockLabels x))
    simpa only [physicalBlockLabels.symm_apply_apply] using h

variable {X : Type} {T : Subgroup (Perm X)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem reindex_top_eq_of_xor_chart (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i) :
    (E.relabelBlocks (e.trans physicalBlockLabels)).blockPerm.range =
      Subgroup.closure (Set.range binaryCommonRegularTranslation) := by
  let l := e.trans physicalBlockLabels
  have htop (u : T) (j : Fin 8) :
      (E.relabelBlocks l).blockPerm u j = physicalBlockLabels
        (c (E.blockPerm.rangeRestrict u) ^^^ physicalBlockLabels.symm j) := by
    change physicalBlockLabels (e ((E.blockPerm.rangeRestrict u) • e.symm (physicalBlockLabels.symm j))) = _
    rw [he,e.apply_symm_apply]
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    rw [show (E.relabelBlocks l).blockPerm u = translationWords (c (E.blockPerm.rangeRestrict u)).toFin from
      Equiv.ext fun j => (htop u j).trans (translationWords_apply _ _).symm]
    exact translationWords_mem _
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨t,ht⟩ := hc (BitVec.ofNat 3 (2^i.val))
    obtain ⟨u,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
    refine ⟨u,Equiv.ext fun j => ?_⟩
    rw [htop u j,ht,regularTranslation_apply]

theorem reindex_zeroLiftTop_eq_top (l : Perm (Fin 8)) (hz : E.zeroLiftTop = ⊤) :
    (E.relabelBlocks l).zeroLiftTop = ⊤ := by
  apply eq_top_iff.mpr
  intro t _
  obtain ⟨u,rfl⟩ := (E.relabelBlocks l).blockPerm.rangeRestrict_surjective t
  have hu : E.blockPerm.rangeRestrict u ∈ E.zeroLiftTop := by
    rw [hz]
    exact Subgroup.mem_top _
  obtain ⟨v,hv,hv0⟩ := hu
  refine ⟨v,Subtype.ext ?_,funext fun j => ?_⟩
  · change l.permCongrHom (E.blockPerm v) = l.permCongrHom (E.blockPerm u)
    exact congrArg l.permCongrHom (congrArg Subtype.val hv)
  · change (E.reindex l).displacement v j = _
    rw [E.reindex_displacement,hv0]
    rfl

theorem reindex_normalSpace_eq_of_row27 (e : Fin 8 ≃ BitVec 3)
    (hrow : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    let D := E.relabelBlocks (e.trans physicalBlockLabels)
    D.normalSpace D.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel := by
  let l := e.trans physicalBlockLabels
  let D := E.relabelBlocks l
  let B := E.normalSpace E.blockKernel le_rfl
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) l.symm
  have hker : E.blockKernel = D.blockKernel := (E.top_ker_reindexBlocks l).symm
  have hK (K : Subgroup T) (hKD : K ≤ D.blockKernel) (h : K = D.blockKernel) :
      D.normalSpace K hKD = D.normalSpace D.blockKernel le_rfl := by
    subst K
    rfl
  have hspace : D.normalSpace D.blockKernel le_rfl = B.map L.toLinearMap :=
    (hK E.blockKernel hker.le hker).symm.trans (E.normalSpace_reindexBlocks l E.blockKernel le_rfl)
  have hmem (w : BitVec 8) :
      (fun j => decode w (physicalBlockLabels.symm j)) ∈ B.map L.toLinearMap ↔
        decode w ∈ B.map (elementaryEightLabelMap e).toLinearMap := by
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨v,hv,heq⟩
      refine ⟨v,hv,funext fun q => ?_⟩
      have h := congrFun heq (physicalBlockLabels q)
      change v (e.symm (physicalBlockLabels.symm (physicalBlockLabels q))) =
        decode w (physicalBlockLabels.symm (physicalBlockLabels q)) at h
      change v (e.symm q) = decode w q
      simpa only [physicalBlockLabels.symm_apply_apply] using h
    · rintro ⟨v,hv,heq⟩
      exact ⟨v,hv,funext fun j => congrFun heq (physicalBlockLabels.symm j)⟩
  change D.normalSpace D.blockKernel le_rfl = _
  rw [hspace]
  ext v
  let w := encode (fun q => v (physicalBlockLabels q))
  have hv : (fun j => decode w (physicalBlockLabels.symm j)) = v := by
    funext j
    dsimp only [w]
    rw [decode_encode,physicalBlockLabels.apply_symm_apply]
  rw [← hv,hmem]
  exact (hrow w).symm.trans (row27_physical_kernel w)

private theorem translation_of_mem_closure (p : Perm (Fin 8))
    (hp : p ∈ Subgroup.closure (Set.range binaryCommonRegularTranslation)) :
    ∃ q : BitVec 3, ∀ j, physicalBlockLabels.symm (p j) = q ^^^ physicalBlockLabels.symm j := by
  refine Subgroup.closure_induction
    (p := fun p _ => ∃ q : BitVec 3, ∀ j,
      physicalBlockLabels.symm (p j) = q ^^^ physicalBlockLabels.symm j) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨i,rfl⟩
    refine ⟨BitVec.ofNat 3 (2^i.val),fun j => ?_⟩
    rw [regularTranslation_apply,physicalBlockLabels.symm_apply_apply]
  · refine ⟨0,fun j => ?_⟩
    change physicalBlockLabels.symm j = 0#3 ^^^ physicalBlockLabels.symm j
    rw [BitVec.zero_xor]
  · rintro x y _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a ^^^ b,fun j => ?_⟩
    rw [Perm.mul_apply,ha,hb,BitVec.xor_assoc]
  · rintro x _ ⟨a,ha⟩
    refine ⟨a,fun j => ?_⟩
    have h := ha (x.symm j)
    rw [x.apply_symm_apply] at h
    change physicalBlockLabels.symm (x.symm j) = _
    rw [h,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem exists_regular_xor_chart_with_row27_of_canonical_top_kernel
    (htop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel) :
    ∃ (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3),
      Function.Surjective c ∧ (∀ g i, e (g • i) = c g ^^^ e i) ∧
        ∀ w, maskHas (regularRows 27).mask w ↔
          decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap := by
  let c (g : E.blockPerm.range) : BitVec 3 := physicalBlockLabels.symm (g • (0 : Fin 8))
  have hzero : physicalBlockLabels.symm (0 : Fin 8) = 0#3 := by decide +kernel
  refine ⟨physicalBlockLabels.symm,c,?_,?_,?_⟩
  · intro q
    refine ⟨⟨translationWords q.toFin,htop.symm ▸ translationWords_mem _⟩,?_⟩
    change physicalBlockLabels.symm (translationWords q.toFin 0) = q
    rw [translationWords_apply,physicalBlockLabels.symm_apply_apply,hzero,BitVec.xor_zero]
  · intro g j
    obtain ⟨q,hq⟩ := translation_of_mem_closure g.val (htop ▸ g.property)
    have hc : c g = q := by
      change physicalBlockLabels.symm (g.val 0) = q
      rw [hq,hzero,BitVec.xor_zero]
    rw [hc]
    exact hq j
  · intro w
    rw [row27_physical_kernel,← hK,Submodule.mem_map]
    constructor
    · intro hw
      refine ⟨_,hw,funext fun q => ?_⟩
      change decode w (physicalBlockLabels.symm (physicalBlockLabels q)) = decode w q
      rw [physicalBlockLabels.symm_apply_apply]
    · rintro ⟨v,hv,heq⟩
      have ha : v = fun j => decode w (physicalBlockLabels.symm j) := by
        funext j
        have h := congrFun heq (physicalBlockLabels.symm j)
        change v (physicalBlockLabels (physicalBlockLabels.symm j)) = _ at h
        simpa only [physicalBlockLabels.apply_symm_apply] using h
      exact ha ▸ hv

private theorem closure_regularTranslations_eq_pairGroup :
    Subgroup.closure (Set.range binaryCommonRegularTranslation) = RegularPairConfiguration.pairGroup := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1,Equiv.ext fun _ => rfl⟩
  · rintro _ ⟨t,rfl⟩
    have h : ∀ (t : Fin 3 → ZMod 2), ∃ q : BitVec 3, ∀ j : Fin 8,
        translationWords q.toFin j = pairTranslation t j := by
      decide +kernel
    obtain ⟨q,hq⟩ := h t
    rw [← Equiv.ext hq]
    exact translationWords_mem _

private theorem regular_innerKernel_eq_displacementSpace :
    BinaryRankTenSplitRows.Regular.innerKernel = RegularPairConfiguration.displacementSpace := by
  ext f
  rw [BinaryRankTenSplitRows.Regular.innerKernel, LinearMap.mem_range,
    RegularPairConfiguration.mem_displacementSpace]
  constructor
  · rintro ⟨v,rfl⟩
    have h : ∀ v : Fin 4 → ZMod 2, ∃ c₀ c₁ c₂ c₃ : ZMod 2, ∀ j : Fin 8,
        linearMapOfCodes 8 ![135,75,45,30] v j =
          c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
      decide +kernel
    exact h v
  · rintro ⟨c₀,c₁,c₂,c₃,hf⟩
    have h : ∀ c₀ c₁ c₂ c₃ : ZMod 2, ∃ v : Fin 4 → ZMod 2, ∀ j : Fin 8,
        linearMapOfCodes 8 ![135,75,45,30] v j =
          c₀ + c₁ * pairLabel j 0 + c₂ * pairLabel j 1 + c₃ * pairLabel j 2 := by
      decide +kernel
    obtain ⟨v,hv⟩ := h c₀ c₁ c₂ c₃
    exact ⟨v,funext fun j => (hv j).trans (hf j).symm⟩

theorem reindex_top_range_eq_closure_generators_of_row27 {I : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hz : E.zeroLiftTop = ⊤) (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hrow : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    (F.relabelBlocks ((E.relabelBlocks (e.trans physicalBlockLabels)).octetPointLabels.trans
      carryPointLabels)).blockPerm.range = affineFlipGeneratorGroup := by
  let D := E.relabelBlocks (e.trans physicalBlockLabels)
  change (F.reindex (D.octetPointLabels.trans carryPointLabels)).blockPerm.range = _
  apply D.reindex_carryPointLabels_range_eq_affineFlipGeneratorGroup F rfl
  · intro p hp
    have hp' : (⟨p,hp⟩ : D.blockPerm.range) ∈ D.zeroLiftTop := by
      rw [reindex_zeroLiftTop_eq_top E _ hz]
      exact Subgroup.mem_top _
    obtain ⟨u,hu,hu0⟩ := hp'
    exact ⟨u,congrArg Subtype.val hu,hu0⟩
  · exact (reindex_top_eq_of_xor_chart E e c hc he).trans closure_regularTranslations_eq_pairGroup
  · have hspace : D.displacementSubmodule D.blockKernel le_rfl = D.normalSpace D.blockKernel le_rfl := by
      ext v
      constructor
      · rintro ⟨u,hu,hv⟩
        exact ⟨⟨u,hu⟩,hv⟩
      · rintro ⟨u,hv⟩
        exact ⟨u.val,u.property,hv⟩
    exact hspace.trans ((reindex_normalSpace_eq_of_row27 E e hrow).trans
      regular_innerKernel_eq_displacementSpace)

theorem reindex_top_range_eq_affineFlipGeneratorGroup_of_canonical_top_kernel
    {I : Type} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hz : E.zeroLiftTop = ⊤)
    (htop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel) :
    (F.relabelBlocks (E.octetPointLabels.trans carryPointLabels)).blockPerm.range =
      affineFlipGeneratorGroup := by
  change (F.reindex (E.octetPointLabels.trans carryPointLabels)).blockPerm.range = _
  apply E.reindex_carryPointLabels_range_eq_affineFlipGeneratorGroup F rfl
  · intro p hp
    have hp' : (⟨p,hp⟩ : E.blockPerm.range) ∈ E.zeroLiftTop := by
      rw [hz]
      exact Subgroup.mem_top _
    obtain ⟨u,hu,hu0⟩ := hp'
    exact ⟨u,congrArg Subtype.val hu,hu0⟩
  · exact htop.trans closure_regularTranslations_eq_pairGroup
  · have hspace : E.displacementSubmodule E.blockKernel le_rfl = E.normalSpace E.blockKernel le_rfl := by
      ext v
      constructor
      · rintro ⟨u,hu,hv⟩
        exact ⟨⟨u,hu⟩,hv⟩
      · rintro ⟨u,hv⟩
        exact ⟨u.val,u.property,hv⟩
    exact hspace.trans (hK.trans regular_innerKernel_eq_displacementSpace)

end Erdos1162.RegularOuterCarry
end M391

section M393
namespace Erdos1162.BinaryRegularParityZeroAugmentation

open Equiv BinaryPermutationGeneration BinaryRegularParityZeroOrbitWitness
open RegularOuterCarry (affineFlipGeneratorPerm carryPointLabels layerCoordinateMap)
open scoped BigOperators

set_option maxRecDepth 16000 in
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def orbitPointCoordinates : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) carryPointLabels

set_option maxRecDepth 16000 in
abbrev pointState : Submodule (ZMod 2) BinaryPairRows := state.comap layerCoordinateMap

abbrev pointRadical : Submodule (ZMod 2) BinaryPairRows :=
  radical.comap ((LinearMap.funLeft (ZMod 2) (ZMod 2) carryPointLabels).comp layerCoordinateMap)

set_option maxRecDepth 16000 in
private def stateProjection := projection.comp layerCoordinateMap

private def pointRemainder : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  LinearMap.id - layerCoordinateMap.comp (sectionMap.comp stateProjection)

set_option maxRecDepth 16000 in
private def radicalProjectionPoint :=
  radicalProjection.comp (orbitPointCoordinates.comp layerCoordinateMap)

set_option maxRecDepth 16000 in
private def actPoint (i : Fin 6) : BinaryPairRows →ₗ[ZMod 2] BinaryPairRows :=
  shift (affineFlipGeneratorPerm i)

set_option maxRecDepth 16000 in
private def checkedDisplacement (i : Fin 6) :
    BinaryPairRows →ₗ[ZMod 2] (Fin 12 → ZMod 2) :=
  radicalProjectionPoint.comp (((actPoint i) + LinearMap.id).comp pointRemainder)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem checkedDisplacement_single : ∀ i : Fin 6, ∀ j : Fin 16,
    checkedDisplacement i (Pi.single j 1) = 0 := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem displacement_mem_pointRadical (i : Fin 6) {v : BinaryPairRows}
    (hv : v ∈ pointState) : actPoint i v + v ∈ pointRadical := by
  change stateProjection v = 0 at hv
  have hEq : checkedDisplacement i = 0 := by
    apply (Pi.basisFun _ _).ext
    simpa only [Pi.basisFun_apply, LinearMap.zero_apply] using checkedDisplacement_single i
  have h := DFunLike.congr_fun hEq v
  change radicalProjectionPoint
    (actPoint i (v - layerCoordinateMap (sectionMap (stateProjection v))) +
      (v - layerCoordinateMap (sectionMap (stateProjection v)))) = 0 at h
  rw [hv, map_zero, map_zero, sub_zero] at h
  exact h

set_option maxRecDepth 16000 in
private def basisMasks : Fin 4 → ℕ := ![43690,52428,61680,21845]

private def p393_radicalBasis (i : Fin 4) : BinaryPairRows := digitVector 16 (basisMasks i)

set_option maxRecDepth 16000 in
private def radicalBasisMap : (Fin 4 → ZMod 2) →ₗ[ZMod 2] BinaryPairRows :=
  linearMapOfCodes 16 basisMasks

set_option maxRecDepth 16000 in
private def p393_radicalCoordinates : BinaryPairRows →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  linearMapOfCodes 4 ![0,13,0,0,6,0,14,12,0,0,0,0,0,0,0,0]

set_option maxRecDepth 16000 in
private def radicalSection : (Fin 12 → ZMod 2) →ₗ[ZMod 2] BinaryPairRows :=
  linearMapOfCodes 16 ![257,2056,1028,8224,256,2048,1024,8192,4096,32768,16384,512]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem radicalReconstruct_single : ∀ j : Fin 16,
    (radicalBasisMap.comp p393_radicalCoordinates + radicalSection.comp radicalProjectionPoint)
      (Pi.single j 1) = Pi.single j 1 := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem radicalReconstruct {v : BinaryPairRows} (hv : v ∈ pointRadical) :
    radicalBasisMap (p393_radicalCoordinates v) = v := by
  change radicalProjectionPoint v = 0 at hv
  have hEq : radicalBasisMap.comp p393_radicalCoordinates +
      radicalSection.comp radicalProjectionPoint = LinearMap.id := by
    apply (Pi.basisFun _ _).ext
    simpa only [Pi.basisFun_apply, LinearMap.id_apply] using radicalReconstruct_single
  have h := DFunLike.congr_fun hEq v
  change radicalBasisMap (p393_radicalCoordinates v) + radicalSection (radicalProjectionPoint v) = v at h
  rwa [hv, map_zero, add_zero] at h

set_option maxRecDepth 16000 in
private def moveIndex : Fin 4 → Fin 6 := ![0,1,2,4]

private def moveVector (i : Fin 4) : BinaryPairRows :=
  digitVector 16 (![65280,65280,65280,5140] i)

set_option maxRecDepth 16000 in
private theorem moveVector_mem : ∀ i : Fin 4, stateProjection (moveVector i) = 0 := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem moves_eq_basis : ∀ i : Fin 4,
    actPoint (moveIndex i) (moveVector i) + moveVector i = p393_radicalBasis i := by
  decide +kernel

set_option maxRecDepth 16000 in
private def liftGenerator (G : Subgroup (Perm (Fin 16)))
    (hG : G = Subgroup.closure (Set.range affineFlipGeneratorPerm)) (i : Fin 6) : G :=
  ⟨affineFlipGeneratorPerm i, hG.symm ▸ Subgroup.subset_closure ⟨i,rfl⟩⟩

set_option maxRecDepth 16000 in
private theorem closure_liftGenerator (G : Subgroup (Perm (Fin 16)))
    (hG : G = Subgroup.closure (Set.range affineFlipGeneratorPerm)) :
    Subgroup.closure (Set.range (liftGenerator G hG)) = ⊤ := by
  apply Subgroup.map_injective G.subtype_injective
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, G.range_subtype]
  exact hG.symm

set_option maxRecDepth 16000 in
private theorem shift_liftGenerator (G : Subgroup (Perm (Fin 16)))
    (hG : G = Subgroup.closure (Set.range affineFlipGeneratorPerm)) (i : Fin 6) (v : BinaryPairRows) :
    shift (liftGenerator G hG i) v = actPoint i v := rfl

set_option maxRecDepth 16000 in
private theorem radicalBasis_mem_augmentation (G : Subgroup (Perm (Fin 16)))
    (hG : G = Subgroup.closure (Set.range affineFlipGeneratorPerm)) (i : Fin 4) :
    p393_radicalBasis i ∈ binaryAugmentation G pointState := by
  rw [← moves_eq_basis i, ← shift_liftGenerator G hG]
  exact Submodule.subset_span ⟨⟨liftGenerator G hG (moveIndex i),⟨moveVector i,moveVector_mem i⟩⟩,rfl⟩

set_option maxRecDepth 16000 in
theorem augmentation_eq_pointRadical (G : Subgroup (Perm (Fin 16)))
    (hG : G = Subgroup.closure (Set.range affineFlipGeneratorPerm))
    (hStable : Stable G pointState) :
    binaryAugmentation G pointState = pointRadical := by
  apply le_antisymm
  · apply binaryAugmentation_le_of_generators hStable (liftGenerator G hG) (closure_liftGenerator G hG)
    intro i v hv
    rw [shift_liftGenerator]
    exact displacement_mem_pointRadical i hv
  · intro v hv
    let c := p393_radicalCoordinates v
    rw [← radicalReconstruct hv]
    change radicalBasisMap c ∈ _
    have he : radicalBasisMap c = ∑ i, c i • p393_radicalBasis i := by
      nth_rw 1 [← Finset.univ_sum_single c]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show Pi.single i (c i) = c i • Pi.single i 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one]]
      rw [map_smul]
      exact congrArg (c i • ·) (linearMapOfCodes_single 16 basisMasks i)
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (radicalBasis_mem_augmentation G hG i)

end Erdos1162.BinaryRegularParityZeroAugmentation

namespace Erdos1162.RegularOuterCarry

open Equiv BinaryPermutationGeneration
open BinaryRegularParityZeroOrbitWitness (carryPointLabel carryRelabel radical
  state_eq_carry_state radical_eq_carry_radical)
open BinaryRegularParityZeroAugmentation (orbitPointCoordinates pointState pointRadical
  augmentation_eq_pointRadical)

set_option maxRecDepth 16000 in
theorem augmentation_parityZeroPointState_eq_radical (G : Subgroup (Perm (Fin 16)))
    (hG : G = Subgroup.closure (Set.range affineFlipGeneratorPerm))
    (hStable : Stable G constantPairSumPointSpace) :
    binaryAugmentation G constantPairSumPointSpace = parityZeroPointRadical := by
  have hs : pointState = constantPairSumPointSpace := by
    unfold pointState
    rw [state_eq_carry_state]
  have hr : pointRadical = parityZeroPointRadical := by
    change radical.comap (orbitPointCoordinates.comp layerCoordinateMap) = _
    have h : carryRelabel.comp orbitPointCoordinates = LinearMap.id := by
      apply LinearMap.ext
      intro v
      funext j
      change v (carryPointLabels (carryPointLabel j)) = v j
      exact congrArg v (carryPointLabels.apply_symm_apply j)
    rw [radical_eq_carry_radical]
    change parityZeroRadical.comap (carryRelabel.comp (orbitPointCoordinates.comp layerCoordinateMap)) = _
    rw [← LinearMap.comp_assoc, h, LinearMap.id_comp]
  rw [← hs, ← hr]
  exact augmentation_eq_pointRadical G hG (hs.symm ▸ hStable)

set_option maxRecDepth 16000 in
theorem normalSpace_relativeDenominator_eq_parityZeroPointRadical
    {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
    (hG : F.blockPerm.range = Subgroup.closure (Set.range affineFlipGeneratorPerm))
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel)
    (hState : F.normalSpace B hB = constantPairSumPointSpace) :
    F.normalSpace (relativeBurnsideDenominator B) ((relativeBurnsideDenominator_le B).trans hB) =
      parityZeroPointRadical := by
  have hStable := F.normalSpace_stable B hB
  rw [hState] at hStable
  rw [F.normalSpace_relativeDenominator_eq_augmentation B hB, hState]
  exact augmentation_parityZeroPointState_eq_radical _ hG hStable

end Erdos1162.RegularOuterCarry
end M393

section M406
open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

theorem binary_degree_thirty_two_normal_at_rank_ten
    {X : Type} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (h32 : Nat.card X = 32)
    (D : Subgroup U) [D.Normal] (hD : 10 ≤ normalGenerationNumber D) :
    D = ⊤ ∧ Group.rank U = 10 := by
  have hfull : D = ⊤ := by
    by_contra hp
    have h := normalGenerationNumber_le_nine_of_card_eq_thirtyTwo hU inferInstance h32 D hp
    omega
  have hbound := normalGenerationNumber_le_card_div_four_add_two hU inferInstance D
  let : Group.IsNilpotent U := hU.isNilpotent
  rw [hfull, normalGenerationNumber_top_eq_rank] at hD hbound
  exact ⟨hfull, by omega⟩

namespace CyclicBlockCoordinates

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

omit [IsPretransitive F.blockPerm.range I] in
private theorem p406_rank_le_kernel_add_top (hU : IsPGroup 2 U) :
    Group.rank U ≤ normalGenerationNumber F.blockKernel + Group.rank F.blockPerm.range := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : Group.IsNilpotent U := hU.isNilpotent
  let : Group.IsNilpotent F.blockPerm.range := (hU.of_surjective f hf).isNilpotent
  have h := normalGenerationNumber_le_inf_ker_add_map f hf (⊤ : Subgroup U)
  rw [top_inf_eq, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf,
    MonoidHom.ker_rangeRestrict, normalGenerationNumber_top_eq_rank, normalGenerationNumber_top_eq_rank] at h
  exact h

theorem rank_ten_kernel_top_saturation (hU : IsPGroup 2 U) (h16 : Nat.card I = 16)
    (hhigh : 10 ≤ Group.rank U) :
    ((∀ u : U, (F.blockPerm u)^2 = 1) ∧
      normalGenerationNumber F.blockKernel = 6 ∧ Group.rank F.blockPerm.range = 4) ∨
    ((¬ ∀ u : U, (F.blockPerm u)^2 = 1) ∧
      normalGenerationNumber F.blockKernel = 4 ∧ Group.rank F.blockPerm.range = 6) := by
  have hgen := F.p406_rank_le_kernel_add_top hU
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hTop := hU.of_surjective f hf
  let : Group.IsNilpotent F.blockPerm.range := hTop.isNilpotent
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · have hK := F.normalGen_le_choose_half_of_le_ker hU 4 (show Nat.card I = 2^4 from h16)
      F.blockKernel le_rfl
    let : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
    have hcard := (F.card_top_range_of_elementary (Classical.choice inferInstance) hel).trans h16
    have hR := rank_le_natLog_card F.blockPerm.range
    rw [hcard] at hR
    have hlog : Nat.log 2 16 = 4 := by decide +kernel
    rw [hlog] at hR
    have hbinom : (4:ℕ).choose (4/2) = 6 := by decide +kernel
    rw [hbinom] at hK
    exact Or.inl ⟨hel, by omega, by omega⟩
  · have hK := F.normalGenerationNumber_le_card_div_four hU inferInstance hel le_rfl
    have hR := normalGenerationNumber_le_card_div_four_add_two hTop inferInstance (⊤ : Subgroup F.blockPerm.range)
    rw [normalGenerationNumber_top_eq_rank, h16] at hR
    rw [h16] at hK
    exact Or.inr ⟨hel, by omega, by omega⟩

end CyclicBlockCoordinates

theorem binary_degree_thirty_two_width_six_of_frame_branches
    (hElementary : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
      (∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 6 → Group.rank F.blockPerm.range = 4 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6)
    (hNonElementary : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
      (¬ ∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 6 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 6) :
    BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  intro X _ U _ hU h32 D _ hD M hM
  have hr := (binary_degree_thirty_two_normal_at_rank_ten U hU h32 D hD).2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 16) (by simp [h32])
  let : IsPretransitive F.blockPerm.range (Fin 16) := hT
  have h16 := Nat.card_fin 16
  rcases F.rank_ten_kernel_top_saturation hU h16 (by omega : 10 ≤ Group.rank U) with
    ⟨hel, hK, hR⟩ | ⟨hnonel, hK, hR⟩
  · exact hElementary F hU h32 h16 hel hK hR M hM
  · exact hNonElementary F hU h32 h16 hnonel hK hR M hM

end Erdos1162
end M406

section M533
open Equiv MulAction

namespace Erdos1162

open BinaryChosenLocalClassification BinaryNormalF BinaryPositiveEpimorphism

theorem canonical_binary_fixed_word_of_remaining_degree_bounds (C : ℕ)
    (h32 : ExcessClassificationAtDegree 32)
    (hF16 : QuotientLogBoundAtDegree 16) (hF32 : QuotientLogBoundAtDegree 32)
    (hNine : BinaryDegreeThirtyTwoNormalWidth 9 7)
    (hTen : BinaryDegreeThirtyTwoNormalWidth 10 6) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) := by
  have h64 (V : Subgroup (Perm (Fin 64))) (hV : IsPGroup 2 V)
      (htrans : IsPretransitive V (Fin 64)) (N : Subgroup V) [N.Normal] :
      normalGenerationNumber N ≤ 16 := by
    let : IsPretransitive V (Fin 64) := htrans
    exact binary_degree_sixty_four_normalGen_le_sixteen hNine hTen V hV (Nat.card_fin _) N
  refine @canonical_binary_fixed_word_of_remaining_cells C excessClassificationAtDegree_sixteen h32 ?_ hF16 hF32 ?_
  · intro n hn G hG ht N hN
    let : N.Normal := hN
    simpa only [Nat.card_fin] using
      normalGenerationNumber_le_card_div_four_of_degree_sixtyFour h64 hG ⟨ht⟩
        (by simpa only [Nat.card_fin] using hn) N
  · intro G hG ht _ N hN hproper
    let : N.Normal := hN
    exact normalGenerationNumber_le_five_of_card_eq_sixteen hG ⟨ht⟩ (Nat.card_fin _) N hproper

end Erdos1162
end M533

section M548
namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

theorem CyclicBlockCoordinates.normal_rank_nine_nonelementary_top_cases
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hnon : ¬∀ u : U, (F.blockPerm u)^2 = 1)
    (D : Subgroup U) [D.Normal] (hD : 9 ≤ normalGenerationNumber D) :
    (normalGenerationNumber (D ⊓ F.blockKernel) = 4 ∧ normalGenerationNumber (D.map F.blockPerm.rangeRestrict) = 5) ∨
      (3 ≤ normalGenerationNumber (D ⊓ F.blockKernel) ∧ Group.rank F.blockPerm.range = 6 ∧
        D.map F.blockPerm.rangeRestrict = ⊤) := by
  let f := F.blockPerm.rangeRestrict
  let A := D.map f
  let K := D ⊓ F.blockKernel
  have hf : Function.Surjective f := F.blockPerm.rangeRestrict_surjective
  let : A.Normal := Subgroup.Normal.map inferInstance f hf
  have hTop := hU.of_surjective f hf
  have hk : normalGenerationNumber K ≤ 4 := by
    have h := F.normalGenerationNumber_le_card_div_four (N := K) hU inferInstance hnon inf_le_right
    simpa only [h16] using h
  have ha : normalGenerationNumber A ≤ 6 := by
    have h := normalGenerationNumber_le_card_div_four_add_two hTop inferInstance A
    simpa only [h16] using h
  have hsum := normalGenerationNumber_le_inf_ker_add_map f hf D
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict F.blockPerm] at hsum
  change normalGenerationNumber D ≤ normalGenerationNumber K + normalGenerationNumber A at hsum
  by_cases h5 : normalGenerationNumber A = 5
  · exact Or.inl ⟨by change normalGenerationNumber K = 4; omega, h5⟩
  have h6 : normalGenerationNumber A = 6 := by omega
  have hfull : A = ⊤ := by
    by_contra hproper
    have h := normalGenerationNumber_le_five_of_card_eq_sixteen hTop inferInstance h16 A hproper
    omega
  let : Group.IsNilpotent F.blockPerm.range := hTop.isNilpotent
  have hK : 3 ≤ normalGenerationNumber K := by omega
  have hRank : Group.rank F.blockPerm.range = 6 := by rwa [hfull, normalGenerationNumber_top_eq_rank] at h6
  exact Or.inr ⟨hK, hRank, hfull⟩

theorem binary_degreeThirtyTwo_normalWidth_nine_of_nonelementary_top_width
    (hFour : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → (¬∀ u : U, (F.blockPerm u)^2 = 1) →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → normalGenerationNumber K = 4 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 7)
    (hSix : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → Group.rank F.blockPerm.range = 6 →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → 3 ≤ normalGenerationNumber K →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 7) :
    BinaryDegreeThirtyTwoNormalWidth 9 7 := by
  intro X _ U _ hU h32 D _ hD M hM
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hT, _⟩ := exists_cyclicBlockCoordinates_of_isPGroup
    (by omega) inferInstance hU (Fin 16) (by simp [h32])
  let : IsPretransitive F.blockPerm.range (Fin 16) := hT
  have h16 := Nat.card_fin 16
  by_cases hel : ∀ u : U, (F.blockPerm u)^2 = 1
  · exact Generated.mono hM (by decide +kernel : 6 ≤ 7)
      (F.generated_le_six_of_normal_rank_nine_elementary_top h16 hel D hD M hM)
  · rcases F.normal_rank_nine_nonelementary_top_cases hU h16 hel D hD with h | h
    · exact hFour F hU h16 hel (D ⊓ F.blockKernel) inf_le_right h.1 M hM
    · exact hSix F hU h16 h.2.1 (D ⊓ F.blockKernel) inf_le_right h.1 M hM

end Erdos1162
end M548
