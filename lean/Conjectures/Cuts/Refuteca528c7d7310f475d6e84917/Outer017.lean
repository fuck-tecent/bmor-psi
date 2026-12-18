import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer014
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer016
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part016Sum
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

private alias outerBase_map_multiset_prod := map_multiset_prod

section Src167

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

section Local
variable {R : Type*} [CommRing R] {x y : R} (I : Ideal R)

theorem residue_unit [I.IsMaximal] (hx : x ∉ I) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk (I^n) x) := by
  obtain ⟨z,i,hi,he⟩ := Ideal.IsMaximal.exists_inv_pow I hx n
  apply IsUnit.of_mul_eq_one_right (Ideal.Quotient.mk (I^n) z)
  have hh := congrArg (Ideal.Quotient.mk (I^n)) he
  rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hi,add_zero,map_one] at hh
  exact hh

theorem cancel_pow [I.IsMaximal] {n : ℕ} (hy : y ∉ I) (h : x*y ∈ I^n) : x ∈ I^n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul] at h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (residue_unit I hy n).mul_right_cancel (h.trans (zero_mul _).symm)

theorem residue_nonmem (hxy : x-y ∈ I) (hx : x ∉ I) : y ∉ I := by
  intro hy
  exact hx (by simpa only [sub_add_cancel] using I.add_mem hxy hy)

theorem int_to_residue {M : ℕ} (hm : (M:R) ∈ I) :
    ∃ ψ : ZMod M →+* R ⧸ I, ψ.comp (red M) = (Ideal.Quotient.mk I).comp (Int.castRingHom R) := by
  have h : (M:R ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  exact ⟨ZMod.castHom (ringChar.dvd h) _, RingHom.ext_int _ _⟩

theorem unit_avoids [I.IsMaximal] {M : ℕ} (hm : (M:R) ∈ I) {z : ℤ}
    (hz : IsUnit (red M z)) : (z:R) ∉ I := by
  obtain ⟨ψ,hψ⟩ := int_to_residue I hm
  have hu := (hz.map ψ).ne_zero
  change (ψ.comp (red M)) z ≠ 0 at hu
  rw [hψ,RingHom.comp_apply,Ne,Ideal.Quotient.eq_zero_iff_mem] at hu
  exact hu

theorem eval_residue {M : ℕ} (hm : (M:R) ∈ I) {P Q : ℤ[X]}
    (h : P.map (red M) = Q.map (red M)) {t : R} {z : ℤ} (ht : t - z ∈ I) :
    (P.map (Int.castRingHom R)).eval t - ((Q.eval z : ℤ) : R) ∈ I := by
  obtain ⟨ψ,hψ⟩ := int_to_residue I hm
  have hp : P.map ((Ideal.Quotient.mk I).comp (Int.castRingHom R)) =
      Q.map ((Ideal.Quotient.mk I).comp (Int.castRingHom R)) := by
    rw [← hψ,← Polynomial.map_map,← Polynomial.map_map,h]
  rw [← Ideal.Quotient.eq, ← eval_map_apply,Polynomial.map_map,hp,
    Ideal.Quotient.eq.mpr ht]
  exact eval_map_apply ((Ideal.Quotient.mk I).comp (Int.castRingHom R)) z

theorem split_root_mod [IsDomain R] [I.IsMaximal] {F : R[X]}
    (hf : F.Monic) (hs : F.Splits) (hx : F.eval x ∈ I) :
    ∃ t ∈ F.roots, t - x ∈ I := by
  rw [hs.eval_eq_prod_roots_of_monic hf, ← Ideal.Quotient.eq_zero_iff_mem,
    outerBase_map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hx
  obtain ⟨z,hz,he⟩ := hx
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hz
  refine ⟨t,ht,?_⟩
  rw [← neg_sub]
  exact I.neg_mem (Ideal.Quotient.eq_zero_iff_mem.mp he)

theorem simple_factor {F : R[X]} {t : R} (ht : F.eval t = 0) (hne : (derivative F).eval x ∉ I)
    (htx : t-x ∈ I) :
    ∃ Q : R[X], F = (X-C t)*Q ∧ Q.eval x ∉ I := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show F.IsRoot t from ht)
  refine ⟨Q,hQ,?_⟩
  intro hmem
  apply hne
  rw [hQ,derivative_mul,eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C]
  exact I.add_mem (I.mul_mem_left _ hmem)
    (I.mul_mem_right _ (by rw [← neg_sub]; exact I.neg_mem htx))

theorem simple_lift [IsDomain R] [I.IsMaximal] {n : ℕ} (hn : 0 < n) {F : R[X]}
    (hf : F.Monic) (hs : F.Splits) (hx : F.eval x ∈ I^n) (hd : (derivative F).eval x ∉ I) :
    ∃ t ∈ F.roots, t-x ∈ I^n ∧
      ∀ t' : R, F.eval t' = 0 → t'-x ∈ I → t' = t := by
  obtain ⟨t,ht,htx⟩ := split_root_mod I hf hs (Ideal.pow_le_self hn.ne' hx)
  obtain ⟨Q,hQ,hq⟩ := simple_factor I (isRoot_of_mem_roots ht) hd htx
  refine ⟨t,ht,?_,?_⟩
  · rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hx
    rw [← neg_sub]
    exact (I^n).neg_mem (cancel_pow I hq hx)
  · intro t' he ht'
    have he' : Q.eval t' ∉ I := by
      apply residue_nonmem I _ hq
      apply I.mem_of_dvd (sub_dvd_eval_sub _ _ _)
      rw [← neg_sub]
      exact I.neg_mem ht'
    rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right fun hzero =>
      he' (hzero ▸ I.zero_mem))

end Local

namespace Star
variable {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) [I.IsMaximal]
variable {G M a U m u n : ℕ} (S : Star a U) (h : G.Coprime M)

theorem atIdeal [NeZero M] (hS : S.Good M) (hu : u < U) (hn : 0 < n)
    (hM : (M:R) ∈ I^n) (hs : ((S.sim h).map (Int.castRingHom R)).Splits) :
    ∃ t ∈ ((S.sim h).map (Int.castRingHom R)).roots, t - (node a u : R) ∈ I^n ∧
      ∀ t' : R, ((S.sim h).map (Int.castRingHom R)).eval t' = 0 → t' - (node a u : R) ∈ I → t' = t := by
  have hU : 0 < U := Nat.zero_lt_of_lt hu
  have hzero : (node a u:R) - (node a u:R) ∈ I^n := by rw [sub_self]; exact (I^n).zero_mem
  have hl := eval_residue (I^n) hM (S.map_sim h) hzero
  rw [S.eval_F hu,Int.cast_zero,sub_zero] at hl
  refine simple_lift I hn ((S.monic_sim h hU).map (Int.castRingHom R)) hs hl ?_
  have hd := congrArg derivative (S.map_sim h)
  rw [derivative_map,derivative_map] at hd
  rw [derivative_map]
  have hm : (M:R) ∈ I := Ideal.pow_le_self hn.ne' hM
  have hne := unit_avoids I hm (hS u hu)
  exact residue_nonmem I (by
    rw [← neg_sub]
    exact I.neg_mem (eval_residue I hm hd (Ideal.pow_le_self hn.ne' hzero))) hne

omit [IsDomain R] [I.IsMaximal] in

theorem match_P [NeZero M] (hu : u < U) (hU : 0 < U) (hm : 3*U ≤ m)
    {N y : ℤ} (hN : red M N = (G:ZMod M)) (hy : (grid 0 m).eval (node a u) = N*y)
    {t : R} (hM : (M:R) ∈ I) (ht : t - (node a u : R) ∈ I) :
    ((S.P h hU hm).map (Int.castRingHom R)).eval t - (y:R) ∈ I := by
  obtain ⟨ψ,hψ⟩ := int_to_residue I hM
  rw [← Ideal.Quotient.eq, ← eval_map_apply,Polynomial.map_map,← hψ,
    ← Polynomial.map_map,Ideal.Quotient.eq.mpr ht]
  have hcast (z : ℤ) : Ideal.Quotient.mk I (z:R) = ψ (red M z) :=
    (DFunLike.congr_fun hψ z).symm
  rw [hcast,hcast,eval_map_apply,S.eval_P_red h hU hm hu hN hy]

omit [IsDomain R] [I.IsMaximal] in
theorem match_D [NeZero M] (H H' : ℤ[X]) {t : R}
    (hM : (M:R) ∈ I) (ht : t - (node a u : R) ∈ I) :
    ((S.aux h H H').D₁.map (Int.castRingHom R)).eval t -
      (((S.base H).D₁.eval (node a u) : ℤ) : R) ∈ I :=
  eval_residue I hM (S.aux_D₁ h H H') ht

omit [IsDomain R] in
theorem match_unit [NeZero M] (H H' : ℤ[X]) (hS : S.Good M) (hu : u < U)
    {t : R} (hM : (M:R) ∈ I) (ht : t - (node a u : R) ∈ I) :
    ((S.aux h H H').D₁.map (Int.castRingHom R)).eval t ∉ I :=
  residue_nonmem I (by
    rw [← neg_sub]
    exact I.neg_mem (S.match_D I h H H' hM ht)) (unit_avoids I hM (S.base_unit hS hu H))

open scoped Classical in

def active (R : Type*) [CommRing R] [IsDomain R] : Finset R :=
  (((S.sim h).map (Int.castRingHom R)).roots.toFinset).filter fun t =>
    ((S.aux h 0 0).D₁.map (Int.castRingHom R)).eval t ≠ 0

theorem active_card (hU : 0 < U) : (S.active h R).card ≤ 3*U := by
  classical
  apply (card_filter_le _ _).trans
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_map_le.trans (S.degree_sim h hU).le))

theorem aux_d_independent (H H' : ℤ[X]) :
    (S.aux h H H').D₁ = (S.aux h 0 0).D₁ := by
  simp only [aux, Chart.D₁, Chart.A]

theorem active_mem {t : R} (ht : t ∈ S.active h R) :
    ((S.sim h).map (Int.castRingHom R)).eval t = 0 ∧
      ∀ H H', ((S.aux h H H').D₁.map (Int.castRingHom R)).eval t ≠ 0 := by
  classical
  rw [active, mem_filter,Multiset.mem_toFinset] at ht
  refine ⟨isRoot_of_mem_roots ht.1,?_⟩
  intro H H'
  rw [S.aux_d_independent h H H']
  exact ht.2

theorem match_active [NeZero M] (hS : S.Good M) (hu : u < U) (hn : 0 < n)
    (hM : (M:R) ∈ I^n) (hs : ((S.sim h).map (Int.castRingHom R)).Splits) :
    ∃ t ∈ S.active h R, t - (node a u : R) ∈ I^n ∧
      ∀ t' : R, ((S.sim h).map (Int.castRingHom R)).eval t' = 0 → t' - (node a u : R) ∈ I → t' = t := by
  classical
  obtain ⟨t,ht,hx,he⟩ := S.atIdeal I h hS hu hn hM hs
  refine ⟨t,?_,hx,he⟩
  rw [active,mem_filter,Multiset.mem_toFinset]
  refine ⟨ht,?_⟩
  intro hz
  exact S.match_unit I h 0 0 hS hu (Ideal.pow_le_self hn.ne' hM)
    (Ideal.pow_le_self hn.ne' hx) (hz ▸ I.zero_mem)

end Star

end Singmaster.Roots
end

end Src167

section Src168

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem mem_ramified_iff (v : FinPlace K) (x : 𝓞 K) (b : ℕ) :
    x ∈ v.asIdeal ^ (v.e * b) ↔ v.abv (x : K) ≤ ((v.resPrime.val : ℝ)⁻¹)^b := by
  rw [v.mem_pow_iff, zpow_neg, zpow_natCast, pow_mul, v.step_pow_e, inv_pow]

theorem mem_ramified_sub_iff {ℓ : ℕ} (v : FinPlace K) (hℓ : v.resPrime.val = ℓ)
    (x y : 𝓞 K) (b : ℕ) :
    x - y ∈ (v.asIdeal ^ v.e) ^ b ↔
    v.abv ((x : K) - (y : K)) ≤ Real.exp (-(b * Real.log ℓ)) := by
  have hp : 0 < (ℓ : ℝ) := by
    rw [← hℓ]
    exact_mod_cast v.resPrime.property.pos
  rw [← pow_mul, mem_ramified_iff, hℓ, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, inv_pow]
  rfl

def above (K : Type*) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    Finset (FinPlace K) :=
  (S.finite_toSet.preimage' (f := fun v : FinPlace K => v.resPrime) fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset (fun _ hv => congrArg Subtype.val hv)).toFinset

@[simp] theorem mem_above {S : Finset Nat.Primes} {v : FinPlace K} :
    v ∈ above K S ↔ v.resPrime ∈ S := by
  simp [above]

theorem sum_weight_above (K : Type*) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    (∑ v ∈ above K S, v.place.weight) = (S.card : ℝ) := by
  let F := S.image (@some Nat.Primes)
  let f (b : Option Nat.Primes) : ℝ := if b ∈ F then 1 else 0
  have hf : Function.support f ⊆ F := fun b hb => by
    by_contra h
    exact hb (ite_eq_right h)
  have hfin := F.finite_toSet.subset hf
  have hs := Place.weighted_base K hfin
  have hwb : Function.HasFiniteSupport (fun v : Place K => v.weight * f v.base) :=
    (Place.hasFiniteSupport_base (K := K) hfin).mul_right Place.weight
  rw [Place.finsum_split hwb,
    finsum_eq_sum_of_support_subset _ hf,
    finsum_eq_sum_of_support_subset _ (s := above K S) (by
      intro v hv
      by_contra h
      exact hv (by simp [f, F, show v.resPrime ∉ S from mt mem_above.mpr h]))] at hs
  have hS : (∑ b ∈ F, f b) = (S.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun b hb => ite_eq_left hb)]
    simp [F, Finset.card_image_of_injective _ (Option.some_injective _)]
  rw [hS] at hs
  rw [← hs]
  simp only [Place.base_inf, show f none = 0 by simp [f, F], mul_zero, Finset.sum_const_zero,
    zero_add]
  exact Finset.sum_congr rfl fun v hv => by simp [f, F, mem_above.mp hv]

end Singmaster.Price
end

end Src168

section Src169

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open NumberField OAI.NumberTheory.Transcendence.Arith

theorem split_integral {K : Type*} [Field K] [NumberField K] {F : ℤ[X]} (hF : F.Monic)
    (hs : (F.map (algebraMap ℤ K)).Splits) :
    (F.map (Int.castRingHom (𝓞 K))).Splits := by
  apply Splits.of_splits_map_of_injective (i := algebraMap (𝓞 K) K)
    RingOfIntegers.coe_injective
  · rw [Polynomial.map_map]
    convert hs using 2
    exact RingHom.ext_int _ _
  · intro a ha
    rw [Polynomial.map_map] at ha
    rw [RingHom.ext_int ((algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K))) (algebraMap ℤ K)] at ha
    have hi : IsIntegral ℤ a := by
      refine ⟨F,hF,?_⟩
      rw [eval₂_eq_eval_map]
      exact isRoot_of_mem_roots ha
    exact ⟨⟨a,hi⟩,rfl⟩

theorem single_field {F : ℤ[X]} (hF : F.Monic) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Normal ℚ K ∧ (F.map (Int.castRingHom (𝓞 K))).Splits := by
  let P := F.map (algebraMap ℤ ℚ)
  let K := P.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K,inferInstance,inferInstance,inferInstance,split_integral hF ?_⟩
  have h := SplittingField.splits P
  unfold P at h
  rw [Polynomial.map_map] at h
  convert h using 2
  exact RingHom.ext_int _ _

theorem simultaneous_field {ι : Type*} [Fintype ι] (F : ι → ℤ[X]) (hF : ∀ i, (F i).Monic) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Normal ℚ K ∧ (∃ ι₀ : 𝓞 K, ι₀^2 = -1) ∧
        ∀ i, ((F i).map (Int.castRingHom (𝓞 K))).Splits := by
  let J := X^2 + C (1:ℤ)
  let A := J * ∏ i, F i
  have ha : A.Monic := (monic_X_pow_add_C _ (by decide : (2:ℕ) ≠ 0)).mul
    (monic_prod_of_monic _ _ (fun i _ => hF i))
  obtain ⟨K,hK,hN,hn,hs⟩ := single_field ha
  let φ := Int.castRingHom (𝓞 K)
  have hd {Q : ℤ[X]} (hQ : Q ∣ A) : (Q.map φ).Splits :=
    hs.of_dvd (ha.map φ).ne_zero (Polynomial.map_dvd φ hQ)
  refine ⟨K,hK,hN,hn,?_,?_⟩
  · have hj := hd (dvd_mul_right J (∏ i, F i))
    unfold J at hj
    rw [Polynomial.map_add,Polynomial.map_pow,map_X,map_C,map_one] at hj
    obtain ⟨i,hi⟩ := hj.exists_eval_eq_zero (by
      rw [degree_X_pow_add_C (by decide : 0 < 2)]; norm_num)
    rw [eval_add,eval_pow,eval_X,eval_C] at hi
    exact ⟨i,eq_neg_of_add_eq_zero_left hi⟩
  · intro i
    exact hd ((dvd_prod_of_mem F (mem_univ i)).trans (dvd_mul_left _ _))

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {ℓ r : ℕ}

theorem prime_power_mem (hv : v.resPrime.val = ℓ) (r : ℕ) :
    ((ℓ^r : ℕ) : 𝓞 K) ∈ v.asIdeal ^ (v.e * r) := by
  rw [← hv, Price.mem_ramified_iff]
  simp only [Nat.cast_pow, map_natCast,
    map_pow, v.abv_resPrime, le_refl]

namespace Star
variable {G a U u : ℕ} (S : Star a U) (h : G.Coprime (ℓ^r))

theorem atPlace (hv : v.resPrime.val = ℓ) (hr : 0 < r) (hbad : ¬ ℓ ∣ S.bad)
    (hu : u < U) (hs : ((S.sim h).map (Int.castRingHom (𝓞 K))).Splits) :
    ∃ t ∈ S.active h (𝓞 K), t - (node a u : 𝓞 K) ∈ (v.asIdeal ^ v.e)^r ∧
      ∀ t' : 𝓞 K, ((S.sim h).map (Int.castRingHom (𝓞 K))).eval t' = 0 → t' - (node a u : 𝓞 K) ∈ v.asIdeal → t' = t := by
  have hp : ℓ.Prime := hv ▸ v.resPrime.property
  let : Fact ℓ.Prime := ⟨hp⟩
  rw [← pow_mul]
  exact S.match_active v.asIdeal h (S.good_power hp hbad r) hu (Nat.mul_pos v.e_pos hr)
    (prime_power_mem v hv r) hs

end Star

end Singmaster.Roots
end

end Src169

section Src170

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open NumberField OAI.NumberTheory.Transcendence.Arith

structure Plan (ι : Type*) (k : ℕ) where
  a : Fin 2 → ℕ
  l : Fin 2 → ℕ
  U : Fin 2 → ℕ
  S : ∀ i, Star (a i) (U i)
  N : ℕ
  r : ℕ
  θ : ℕ
  d : Fin k → ℕ
  ℓ : ι → ℕ
  hr : 0 < r
  hU : ∀ i, 0 < U i
  hm : ∀ i, 3 * U i ≤ l i + U i
  ha : ∀ i, l i + U i ≤ a i
  hchoose : ∀ i, (a i).choose (l i) = N
  hd : ∑ i, θ^i.val * d i = N
  hp : ∀ j, (ℓ j).Prime
  hN : ∀ j, ¬ ℓ j ∣ N
  hbad : ∀ j i, ¬ ℓ j ∣ (S i).bad

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (j : ι) (i : Fin 2)

def M : ℕ := (D.ℓ j)^D.r
def radix : ℕ := D.θ % D.M j
def digit (b : Fin k) : ℕ := D.d b % D.M j
def G : ℕ := ∑ b : Fin k, (D.radix j)^b.val * D.digit j b

theorem M_gt : 1 < D.M j :=
  one_lt_pow₀ (D.hp j).one_lt D.hr.ne'

theorem M_pos : 0 < D.M j := (Nat.zero_lt_one.trans (D.M_gt j))

theorem radix_lt : D.radix j < D.M j := Nat.mod_lt _ (D.M_pos j)
theorem digit_lt (b : Fin k) : D.digit j b < D.M j := Nat.mod_lt _ (D.M_pos j)

theorem G_le : D.G j ≤ k * D.M j ^ k := by
  have ha (b : Fin k) : D.radix j ^ b.val * D.digit j b ≤ D.M j ^ k := by
    calc
      _ ≤ D.M j ^ b.val * D.M j :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (D.radix_lt j).le _) (D.digit_lt j b).le
      _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (D.M_pos j) b.isLt
  simpa only [G,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ (fun b : Fin k => D.radix j ^ b.val * D.digit j b)
      (D.M j ^ k) (fun b _ => ha b)

theorem G_congr : (D.N : ZMod (D.M j)) = D.G j := by
  rw [← D.hd]
  simp only [G,radix,digit,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,ZMod.natCast_mod]

theorem coprime : (D.G j).Coprime (D.M j) := by
  rw [← ZMod.isUnit_iff_coprime, ← D.G_congr j,ZMod.isUnit_iff_coprime]
  exact (((D.hp j).coprime_iff_not_dvd.mpr (D.hN j)).symm).pow_right D.r

theorem G_pos : 0 < D.G j := by
  have h := D.coprime j
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,Nat.coprime_zero_left] at h
  exact (D.M_gt j).ne' h

theorem good : (D.S i).Good (D.M j) :=
  (D.S i).good_power (D.hp j) (D.hbad j i) D.r

theorem true_eq (u : Fin (D.U i)) :
    (grid 0 (D.l i + D.U i)).eval (node (D.a i) u.val) =
      (D.N : ℤ) * (trueY (D.a i) (D.l i) (D.U i) u.val:ℤ) := by
  have h := map_falling_eval (RingHom.id ℤ) (node (D.a i) u.val) (D.l i + D.U i)
  rw [Polynomial.map_id] at h
  rw [h]
  exact Probes.cast_true_falling_eq u.isLt.le (D.ha i) (D.hchoose i)

open scoped Classical in
def active (K : Type*) [Field K] [NumberField K] (j : ι) (i : Fin 2) : Finset (𝓞 K) :=
  (D.S i).active (D.coprime j) (𝓞 K)

abbrev Fiber (K : Type*) [Field K] [NumberField K] (j : ι) :=
  (i : Fin 2) → ↥(D.active K j i)
abbrev Label (K : Type*) [Field K] [NumberField K] := Σ j : ι, D.Fiber K j
def Splits (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ j i, (((D.S i).sim (D.coprime j)).map (Int.castRingHom (𝓞 K))).Splits

theorem exists_field [Fintype ι] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Normal ℚ K ∧ (∃ ι₀ : 𝓞 K, ι₀^2 = -1) ∧ D.Splits K := by
  obtain ⟨K,hK,hN,hn,hi,hs⟩ := simultaneous_field
    (fun x : ι × Fin 2 => (D.S x.2).sim (D.coprime x.1))
    (fun x => (D.S x.2).monic_sim (D.coprime x.1) (D.hU x.2))
  exact ⟨K,hK,hN,hn,hi,fun j i => hs (j,i)⟩

variable {K : Type*} [Field K] [NumberField K]

theorem fiber_card_le (K : Type*) [Field K] [NumberField K] (j : ι) :
    Fintype.card (D.Fiber K j) ≤ 9 * (D.U 0 * D.U 1) := by
  rw [Fintype.card_pi,Fin.prod_univ_two,Fintype.card_coe,Fintype.card_coe]
  exact (Nat.mul_le_mul ((D.S 0).active_card (D.coprime j) (D.hU 0))
    ((D.S 1).active_card (D.coprime j) (D.hU 1))).trans_eq (by ring)

theorem card_le [Fintype ι] (K : Type*) [Field K] [NumberField K] :
    Fintype.card (D.Label K) ≤ Fintype.card ι * (9 * (D.U 0 * D.U 1)) := by
  rw [Fintype.card_sigma]
  simpa only [card_univ, smul_eq_mul] using
    sum_le_card_nsmul univ (fun j => Fintype.card (D.Fiber K j))
      (9 * (D.U 0 * D.U 1)) (fun j _ => D.fiber_card_le K j)

def P := (D.S i).P (D.coprime j) (D.hU i) (D.hm i)

def xi (w : D.Label K) (i : Fin 2) : 𝓞 K := (w.2 i).val
def yi (w : D.Label K) (i : Fin 2) : 𝓞 K :=
  ((D.P w.1 i).map (Int.castRingHom (𝓞 K))).eval (D.xi w i)
def point (w : D.Label K) : Probes.Vars k → 𝓞 K :=
  Probes.point (D.xi w) (D.yi w) (D.radix w.1) (fun b => (D.digit w.1 b:𝓞 K))

theorem eval_zero (w : D.Label K) (i : Fin 2) :
    (((D.S i).sim (D.coprime w.1)).map (Int.castRingHom (𝓞 K))).eval (D.xi w i) = 0 :=
  ((D.S i).active_mem (D.coprime w.1) (w.2 i).property).1

theorem denom_ne (w : D.Label K) (i : Fin 2) (H H' : ℤ[X]) :
    (((D.S i).aux (D.coprime w.1) H H').D₁.map (Int.castRingHom (𝓞 K))).eval (D.xi w i) ≠ 0 :=
  ((D.S i).active_mem (D.coprime w.1) (w.2 i).property).2 H H'

theorem equation (w : D.Label K) (i : Fin 2) :
    (∏ b : Fin (D.l i + D.U i), (D.xi w i - (b.val:𝓞 K))) =
      (D.G w.1:𝓞 K) * D.yi w i :=
  (D.S i).eval_P (D.coprime w.1) (Int.castRingHom (𝓞 K)) (D.hU i) (D.hm i) (D.eval_zero w i)

theorem digit_eq (w : D.Label K) :
    (∑ b : Fin k, (D.radix w.1:𝓞 K)^b.val * (D.digit w.1 b:𝓞 K)) = (D.G w.1:𝓞 K) := by
  simp only [G,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem equation_map {R : Type*} [CommRing R] (f : 𝓞 K →+* R)
    (w : D.Label K) (i : Fin 2) :
    (∏ b : Fin (D.l i + D.U i), (f (D.xi w i) - (b.val:R))) =
      (∑ b : Fin k, (D.radix w.1:R)^b.val * (D.digit w.1 b:R)) * f (D.yi w i) := by
  simpa only [← D.digit_eq w,map_sum,map_mul,map_pow,map_natCast] using
    Probes.map_falling_eq_mul f _ _ _ _ (D.equation w i)

variable (hs : D.Splits K) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
variable (u : Probes.Labels D.U)

include hs hv in
theorem findAt :
    ∃ w : D.Fiber K j, ∀ i, (w i).val - (node (D.a i) (u i).val : 𝓞 K) ∈ ((v.asIdeal ^ v.e)^D.r) := by
  have h : ∀ i, ∃ t : ↥(D.active K j i),
      t.val - (node (D.a i) (u i).val : 𝓞 K) ∈ ((v.asIdeal ^ v.e)^D.r) := by
    intro i
    obtain ⟨t,ht,hx,_⟩ := (D.S i).atPlace v (D.coprime j) hv D.hr (D.hbad j i)
      (u i).isLt (hs j i)
    exact ⟨⟨t,ht⟩,hx⟩
  exact Classical.axiomOfChoice h

def matchAt (hs : D.Splits K) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
    (u : Probes.Labels D.U) : D.Label K :=
  ⟨j,(D.findAt j hs v hv u).choose⟩

@[simp] theorem matchAt_fst : (D.matchAt j hs v hv u).1 = j := rfl

theorem match_x :
    D.xi (D.matchAt j hs v hv u) i - (node (D.a i) (u i).val : 𝓞 K) ∈ ((v.asIdeal ^ v.e)^D.r) :=
  (D.findAt j hs v hv u).choose_spec i

include hv in
theorem mem_M : (D.M j : 𝓞 K) ∈ ((v.asIdeal ^ v.e)^D.r) := by
  rw [←pow_mul]
  exact prime_power_mem v hv D.r

theorem match_y :
    D.yi (D.matchAt j hs v hv u) i -
      (trueY (D.a i) (D.l i) (D.U i) (u i).val : 𝓞 K) ∈ ((v.asIdeal ^ v.e)^D.r) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  have hN : red (D.M j) (D.N : ℤ) = ↑(D.G j) := by
    rw [map_natCast]; exact D.G_congr j
  have h := (D.S i).match_P ((v.asIdeal ^ v.e)^D.r) (D.coprime j) (u i).isLt (D.hU i) (D.hm i)
    hN (D.true_eq i (u i)) (D.mem_M j v hv) (D.match_x j i hs v hv u)
  rw [Int.cast_natCast] at h
  exact h

include hv in
theorem match_mod (n : ℕ) :
    ((n % D.M j : ℕ) : 𝓞 K) - (n:𝓞 K) ∈ ((v.asIdeal ^ v.e)^D.r) := by
  obtain ⟨ψ,_⟩ := int_to_residue ((v.asIdeal ^ v.e)^D.r) (D.mem_M j v hv)
  rw [← Ideal.Quotient.eq, map_natCast, map_natCast]
  simpa only [map_natCast] using congrArg ψ (ZMod.natCast_mod n (D.M j))

theorem match_point (b : Probes.Vars k) :
    D.point (D.matchAt j hs v hv u) b -
      Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u b ∈ ((v.asIdeal ^ v.e)^D.r) := by
  rcases b with (i | i) | (_ | b)
  · have h := D.match_x j i hs v hv u
    rw [node,Int.cast_add,Int.cast_natCast,Int.cast_natCast] at h
    exact h
  · exact D.match_y j i hs v hv u
  · exact D.match_mod j v hv D.θ
  · exact D.match_mod j v hv (D.d b)

theorem match_abv (b : Probes.Vars k) :
    v.abv ((Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d u b : K)
      - (D.point (D.matchAt j hs v hv u) b : K)) ≤
       Real.exp (-(D.r * Real.log (D.ℓ j))) := by
  rw [← Price.mem_ramified_sub_iff v hv]
  rw [← neg_sub]
  exact (((v.asIdeal ^ v.e)^D.r)).neg_mem (D.match_point j hs v hv u b)

theorem match_D (H H' : ℤ[X]) :
    (((D.S i).aux (D.coprime j) H H').D₁.map (Int.castRingHom (𝓞 K))).eval
      (D.xi (D.matchAt j hs v hv u) i) -
      ((((D.S i).base H).D₁.eval (node (D.a i) (u i).val) : ℤ) : 𝓞 K) ∈ ((v.asIdeal ^ v.e)^D.r) := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  exact (D.S i).match_D ((v.asIdeal ^ v.e)^D.r) (D.coprime j) H H' (D.mem_M j v hv) (D.match_x j i hs v hv u)

theorem match_unit (H H' : ℤ[X]) :
    (((D.S i).aux (D.coprime j) H H').D₁.map (Int.castRingHom (𝓞 K))).eval
      (D.xi (D.matchAt j hs v hv u) i) ∉ v.asIdeal := by
  let : NeZero (D.M j) := ⟨(D.M_pos j).ne'⟩
  have hle : ((v.asIdeal ^ v.e)^D.r) ≤ v.asIdeal :=
    (Ideal.pow_le_self D.hr.ne').trans (Ideal.pow_le_self v.e_pos.ne')
  exact (D.S i).match_unit v.asIdeal (D.coprime j) H H' (D.good j i) (u i).isLt
    (hle (D.mem_M j v hv)) (hle (D.match_x j i hs v hv u))

end Plan

end Singmaster.Roots
end

end Src170

section Src171

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ ι : Type*}

def l1 (p : MvPolynomial σ ℤ) : ℝ := ∑ m ∈ p.support, |((p.coeff m : ℤ) : ℝ)|

theorem l1_eq_norm (p : MvPolynomial σ ℤ) : l1 p = ‖p‖ := by
  rw [norm_eq_sum]
  exact sum_congr rfl fun _ _ => (Int.norm_eq_abs _).symm

theorem l1_nonneg (p : MvPolynomial σ ℤ) : 0 ≤ l1 p := by
  rw [l1_eq_norm]; exact norm_nonneg _

theorem l1_add_le (p q : MvPolynomial σ ℤ) : l1 (p+q) ≤ l1 p + l1 q := by
  simp only [l1_eq_norm]; exact norm_add_le _ _

theorem l1_mul_le (p q : MvPolynomial σ ℤ) : l1 (p*q) ≤ l1 p * l1 q := by
  simp only [l1_eq_norm]; exact norm_mul_le _ _

theorem l1_pow_le (p : MvPolynomial σ ℤ) (n : ℕ) : l1 (p^n) ≤ l1 p ^ n := by
  simp only [l1_eq_norm]; exact norm_pow_le _ _

theorem l1_sum_le (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  simp only [l1_eq_norm]; exact norm_sum_le _ _

theorem coeff_le_l1 (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) : |((p.coeff m : ℤ) : ℝ)| ≤ l1 p := by
  rw [l1_eq_norm,← Int.norm_eq_abs]
  exact norm_coeff_le m p

def ul1 (p : Polynomial ℤ) : ℝ := ‖(uniqueAlgEquiv ℤ Unit).symm p‖

private theorem coeff_as_one (p : Polynomial ℤ) (m : Unit →₀ ℕ) :
    MvPolynomial.coeff m ((uniqueAlgEquiv ℤ Unit).symm p) = p.coeff (m default) :=
  coeff_uniqueAlgEquiv_symm ℤ p m

theorem ul1_eq_sum (p : Polynomial ℤ) : ul1 p = ∑ j ∈ p.support, |(p.coeff j : ℝ)| := by
  rw [ul1,← l1_eq_norm,l1]
  refine sum_bij (fun m _ => m default) ?_ ?_ ?_ ?_
  · intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_uniqueAlgEquiv_symm] at hm
    exact Polynomial.mem_support_iff.mpr hm
  · intro x _ y _ h
    rw [Finsupp.unique_single x,Finsupp.unique_single y,h]
  · intro j hj
    refine ⟨Finsupp.single default j,?_,Finsupp.single_eq_same⟩
    rw [MvPolynomial.mem_support_iff,coeff_uniqueAlgEquiv_symm,Finsupp.single_eq_same]
    exact Polynomial.mem_support_iff.mp hj
  · intro m _
    rw [coeff_as_one]

theorem ul1_nonneg (p : Polynomial ℤ) : 0 ≤ ul1 p := norm_nonneg _

theorem coeff_le_ul1 (p : Polynomial ℤ) (j : ℕ) : |(p.coeff j : ℝ)| ≤ ul1 p := by
  have h := coeff_le_l1 ((uniqueAlgEquiv ℤ Unit).symm p) (Finsupp.single default j)
  rw [coeff_as_one,Finsupp.single_eq_same,l1_eq_norm] at h
  exact h

theorem ul1_eq_range {p : Polynomial ℤ} {n : ℕ} (h : p.natDegree < n) :
    ul1 p = ∑ j ∈ range n, |(p.coeff j : ℝ)| := by
  rw [ul1_eq_sum]
  apply sum_subset
  · intro j hj
    exact mem_range.mpr ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans_lt h)
  · intro j _ hj
    simp [Polynomial.notMem_support_iff.mp hj]

theorem ul1_le_of_coeff {p : Polynomial ℤ} {n : ℕ} {B : ℝ} (h : p.natDegree < n)
    (hb : ∀ j < n, |(p.coeff j : ℝ)| ≤ B) : ul1 p ≤ n * B := by
  rw [ul1_eq_range h]
  simpa only [card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range n) (fun j => |(p.coeff j : ℝ)|) B
      (fun j hj => hb j (mem_range.mp hj))

theorem ul1_add_le (p q : Polynomial ℤ) : ul1 (p+q) ≤ ul1 p + ul1 q := by
  simp only [ul1, map_add]; exact norm_add_le _ _

theorem ul1_sub_le (p q : Polynomial ℤ) : ul1 (p-q) ≤ ul1 p + ul1 q := by
  simp only [ul1, map_sub]; exact norm_sub_le _ _

theorem ul1_mul_le (p q : Polynomial ℤ) : ul1 (p*q) ≤ ul1 p * ul1 q := by
  simp only [ul1, map_mul]; exact norm_mul_le _ _

theorem ul1_pow_le (p : Polynomial ℤ) (n : ℕ) : ul1 (p^n) ≤ ul1 p ^ n := by
  simp only [ul1, map_pow]; exact norm_pow_le _ _

theorem ul1_sum_le (s : Finset ι) (f : ι → Polynomial ℤ) :
    ul1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ul1 (f i) := by
  simp only [ul1, map_sum]; exact norm_sum_le _ _

theorem ul1_prod_le (s : Finset ι) (f : ι → Polynomial ℤ) :
    ul1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ul1 (f i) := by
  simp only [ul1, map_prod]; exact norm_prod_le _ _

@[simp] theorem ul1_C (a : ℤ) : ul1 (Polynomial.C a) = |(a:ℝ)| := by
  rw [ul1_eq_range (n:=1) (by simp)]
  simp

@[simp] theorem ul1_X : ul1 (Polynomial.X : Polynomial ℤ) = 1 := by
  rw [ul1_eq_range (n:=2) (by simp)]
  simp [sum_range_succ]

@[simp] theorem ul1_zero : ul1 (0 : Polynomial ℤ) = 0 := by
  simp [ul1]

@[simp] theorem ul1_one : ul1 (1 : Polynomial ℤ) = 1 := by
  simp [ul1]

end Singmaster.Roots
end

end Src171

section Src172

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

variable {n m k : ℕ} {B R H : ℝ} {f p : ℤ[X]}

def Rev (f : ℤ[X]) (n : ℕ) (B : ℝ) : Prop :=
   ∀ j ≤ n, |(f.coeff j:ℝ)| ≤ B^(n-j)

theorem Rev.mono (h : Rev f n B) (hB : 0 ≤ B) (hR : B ≤ R) : Rev f n R :=
  fun j hj => (h j hj).trans (pow_le_pow_left₀ hB hR _)

theorem Rev.mul_linear (h : Rev f n B) (hd : f.natDegree ≤ n)
    (hB : 0 ≤ B) {x : ℤ} (hx : |(x:ℝ)| ≤ R) :
    Rev (f * (X - C x)) (n+1) (B+R) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hx
  intro j hj
  rw [mul_sub,coeff_sub,coeff_mul_C,Int.cast_sub,Int.cast_mul]
  rcases j with _|j
  · rw [coeff_mul_X_zero, Int.cast_zero,zero_sub,abs_neg,abs_mul,Nat.sub_zero,pow_succ]
    exact mul_le_mul ((h 0 (Nat.zero_le _)).trans
      (pow_le_pow_left₀ hB (le_add_of_nonneg_right hR) _))
      (hx.trans (le_add_of_nonneg_left hB)) (abs_nonneg _) (by positivity)
  rw [coeff_mul_X,Nat.succ_sub_succ_eq_sub]
  by_cases hj' : j = n
  · subst j
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_succ_self _)),Int.cast_zero,
      zero_mul,sub_zero,Nat.sub_self,pow_zero]
    simpa using h n le_rfl
  have hjn : j+1 ≤ n := by omega
  apply (abs_sub _ _).trans
  rw [abs_mul]
  calc
    _ ≤ B^(n-j) + B^(n-(j+1))*R := add_le_add (h j (by omega))
        (mul_le_mul (h _ hjn) hx (abs_nonneg _) (by positivity))
    _ = B^(n-(j+1)) * (B+R) := by
      rw [show n-j = n-(j+1)+1 by omega,pow_succ,mul_add]
    _ ≤ (B+R)^(n-j) := by
      rw [show n-j = n-(j+1)+1 by omega,pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (by linarith) _) (by positivity)

theorem node_bound (a : ℕ) {U j : ℕ} (hj : j < U) :
    |(node a j:ℝ)| ≤ (a:ℝ)+U := by
  rw [node,Int.cast_add,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact add_le_add_right (by exact_mod_cast hj.le) _

theorem rev_grid_aux (a : ℕ) {U : ℕ} (h : n ≤ U) :
    Rev (grid a n) n (1 + n*((a:ℝ)+U)) := by
  induction n with
  | zero =>
    intro j hj
    have hj' : j = 0 := by omega
    simp [grid,hj']
  | succ n ih =>
    have he : grid a (n+1) = grid a n * (X-C (node a n)) := by
      rw [grid,prod_range_succ,grid]
    rw [he,Nat.cast_succ,add_mul,one_mul,←add_assoc]
    apply (ih (by omega)).mul_linear (natDegree_grid _ _).le (by positivity)
    exact node_bound a h

theorem rev_grid (a n : ℕ) : Rev (grid a n) n (1 + n*((a:ℝ)+n)) :=
  rev_grid_aux _ le_rfl

theorem grid_bound (a n : ℕ) : ul1 (grid a n) ≤ (1 + (a:ℝ)+n)^n := by
  unfold grid
  apply (ul1_prod_le _ _).trans
  have ha : ∀ j ∈ range n, ul1 (X - C (node a j)) ≤ 1+(a:ℝ)+n := by
    intro j hj
    apply (ul1_sub_le _ _).trans
    rw [ul1_X,ul1_C,add_assoc]
    exact add_le_add_right (node_bound a (mem_range.mp hj)) _
  exact (prod_le_prod₀ (fun _ _ => ul1_nonneg _) ha).trans_eq (by simp)

private theorem cancel_lead (h : f.Monic) (hk : p.natDegree ≤ k+1)
    (hn : f.natDegree ≤ k+1) :
    (p - f*(C (p.coeff (k+1)) * X^(k+1-f.natDegree))).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_sub,← mul_assoc,coeff_mul_X_pow',ite_eq_left (by omega),coeff_mul_C]
  by_cases hjk : j = k+1
  · rw [hjk,show k+1-(k+1-f.natDegree) = f.natDegree by omega,h.coeff_natDegree,one_mul,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hk.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < j - (k + 1 - f.natDegree) by omega)]
    simp

private theorem cancel_bound (h : Rev f f.natDegree B) (hk : k ≤ m) (hn : f.natDegree ≤ k)
    (hB : 1 ≤ B) (hH : 0 ≤ H) (hp : ∀ j ≤ k, |(p.coeff j:ℝ)| ≤ H * B^(m-j)) :
    ∀ j ≤ k, |((p - f*(C (p.coeff k) * X^(k-f.natDegree))).coeff j:ℝ)| ≤
      (2*H) * B^(m-j) := by
  have hB' := zero_le_one.trans hB
  intro j hj
  rw [coeff_sub,Int.cast_sub,← mul_assoc,coeff_mul_X_pow',mul_assoc, two_mul]
  apply (abs_sub _ _).trans
  refine add_le_add (hp j hj) ?_
  split
  · next hle =>
      rw [coeff_mul_C,Int.cast_mul,abs_mul]
      apply (mul_le_mul (h _ (by omega)) (hp k le_rfl) (abs_nonneg _) (by positivity)).trans
      rw [mul_left_comm,←pow_add,show f.natDegree-(j-(k-f.natDegree))+(m-k) = m-j by omega]
  · simp only [Int.cast_zero,abs_zero]; positivity

private theorem division_bound_aux (hf : f.Monic) (hn : 0 < f.natDegree)
    (h : Rev f f.natDegree B) (hB : 1 ≤ B) (hk : k ≤ m)
    (hd : p.natDegree ≤ k) (hH : 0 ≤ H) (hp : ∀ j ≤ k, |(p.coeff j:ℝ)| ≤ H * B^(m-j)) :
    ul1 (p /ₘ f) + ul1 (p %ₘ f) ≤ H * B^m * ((m:ℝ)+1) * 3^k := by
  have hB' := zero_le_one.trans hB
  induction k generalizing H p
  all_goals
    by_cases hsmall : p.natDegree < f.natDegree
    · rw [(divByMonic_eq_zero_iff hf).mpr (degree_lt_degree hsmall),
        (modByMonic_eq_self_iff hf).mpr (degree_lt_degree hsmall),ul1_zero,zero_add]
      refine (ul1_le_of_coeff (n:=m+1) (B:=H*B^m) ((hd.trans hk).trans_lt (Nat.lt_succ_self _))
        ?_).trans ?_
      · intro j _
        by_cases hj : j ≤ p.natDegree
        · exact (hp _ (hj.trans hd)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le _ _)) hH)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega),Int.cast_zero,abs_zero]
          positivity
      · rw [Nat.cast_succ,mul_comm]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · omega
  · rename_i k ih
    have hle : f.natDegree ≤ k+1 := by omega
    let q := C (p.coeff (k+1)) * X ^ (k+1-f.natDegree)
    have hi := ih (by omega) (cancel_lead hf hd hle) (by positivity : 0 ≤ 2*H)
      (fun j hj => cancel_bound h hk hle hB hH hp j (by omega))
    change ul1 ((p - f*q) /ₘ f) + ul1 ((p - f*q) %ₘ f) ≤ _ at hi
    rw [sub_divByMonic,mul_divByMonic_cancel_left _ hf,sub_modByMonic,
      self_mul_modByMonic hf,sub_zero] at hi
    have hq : ul1 q ≤ H * B^m := by
      refine (ul1_mul_le _ _).trans ?_
      have hx := ul1_pow_le (X:ℤ[X]) (k+1-f.natDegree)
      rw [ul1_X,one_pow] at hx
      apply (mul_le_of_le_one_right (ul1_nonneg _) hx).trans
      rw [ul1_C]
      exact (hp _ le_rfl).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.sub_le _ _)) hH)
    have hq' : ul1 q ≤ H * B^m * ((m:ℝ)+1) * 3^k :=
      (hq.trans (le_mul_of_one_le_right (by positivity) (by simp))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have hsum := ul1_add_le (p /ₘ f - q) q
    rw [sub_add_cancel] at hsum
    rw [pow_succ]
    linarith

theorem division_bound (hf : f.Monic) (hn : 0 < f.natDegree)
    (h : Rev f f.natDegree B) (hB : 1 ≤ B) (hd : p.natDegree ≤ m) :
    ul1 (p /ₘ f) + ul1 (p %ₘ f) ≤ ul1 p * B^m * ((m:ℝ)+1) * 3^m := by
  apply division_bound_aux hf hn h hB le_rfl hd (ul1_nonneg _)
  exact fun j _ => (coeff_le_ul1 _ _).trans
    (le_mul_of_one_le_right (ul1_nonneg _) (one_le_pow₀ hB))

end Singmaster.Roots
end

end Src172
