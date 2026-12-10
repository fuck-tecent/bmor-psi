import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem branchValuesDivideResultant {R ι : Type*} [CommRing R] [IsDomain R]
    (S : Finset ι) (y : ι → R) (F H : Polynomial R) (hF : F ≠ 0)
    (hdiff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit (y i - y j))
    (he : ∀ i ∈ S, F.eval (y i) = 0) :
    (∏ i ∈ S, H.eval (y i)) ∣ F.resultant H := by
  classical
  let g : ι → Polynomial R := fun i => X - C (y i)
  have hdiv : (∏ i ∈ S, g i) ∣ F := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      exact isCoprime_X_sub_C_of_isUnit_sub (hdiff i hi j hj hij)
    · intro i hi
      exact dvd_iff_isRoot.mpr (he i hi)
  obtain ⟨A, hA⟩ := hdiv
  have hg : (∏ i ∈ S, g i) ≠ 0 :=
    (monic_prod_of_monic S g (fun i _ => monic_X_sub_C (y i))).ne_zero
  have hAn : A ≠ 0 := by
    intro hzero
    exact hF (by simpa [hzero] using hA)
  have hcoeff : (∏ i ∈ S, (g i).leadingCoeff) ≠ 0 := by
    simp [g]
  have hprod : (∏ i ∈ S, g i).resultant H = ∏ i ∈ S, H.eval (y i) := by
    rw [resultant_prod_left S g H H.natDegree hcoeff le_rfl]
    apply Finset.prod_congr rfl
    intro i hi
    dsimp [g]
    rw [natDegree_X_sub_C, resultant_X_sub_C_left H H.natDegree (y i) le_rfl]
  rw [hA, natDegree_mul hg hAn, resultant_mul_left _ _ H H.natDegree le_rfl, hprod]
  exact dvd_mul_right _ _

theorem branchOrderSumLeResultant {k ι : Type*} [Field k] (S : Finset ι)
    (y : ι → PowerSeries k) (F H : Polynomial (PowerSeries k)) (hF : F ≠ 0)
    (hconst : Set.InjOn (fun i => PowerSeries.constantCoeff (y i)) (S : Set ι))
    (he : ∀ i ∈ S, F.eval (y i) = 0) :
    (∑ i ∈ S, (H.eval (y i)).order) ≤ (F.resultant H).order := by
  have hunit (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : i ≠ j) :
      IsUnit (y i - y j) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub]
    exact (sub_ne_zero.mpr (fun hz => hne (hconst hi hj hz))).isUnit
  obtain ⟨v, hv⟩ := branchValuesDivideResultant S y F H hF hunit he
  rw [hv, PowerSeries.order_mul, PowerSeries.order_prod]
  exact le_self_add

noncomputable def branchTranslate {k : Type*} [Field k] (a : k) :
    Polynomial k →+* PowerSeries k :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorAlgHom a).toRingHom

theorem branchTranslateInjective {k : Type*} [Field k] (a : k) :
    Function.Injective (branchTranslate a) :=
  (Polynomial.coe_injective k).comp (Polynomial.taylor_injective a)

theorem branchTranslateOrder {k : Type*} [Field k] (a : k)
    (r : Polynomial k) (hr : r ≠ 0) :
    (branchTranslate a r).order = (r.rootMultiplicity a : ℕ∞) := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  apply PowerSeries.order_eq_nat.mpr
  have hc (i : ℕ) : PowerSeries.coeff i (branchTranslate a r) = (taylor a r).coeff i :=
    Polynomial.coeff_coe (taylor a r) i
  simp only [hc]
  exact ⟨coeff_natTrailingDegree_ne_zero.mpr ((taylor_eq_zero a r).not.mpr hr),
    fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi⟩

theorem totalBranchOrderLeNatDegree {k ι : Type*} [Field k] [Fintype k]
    (F H : Polynomial (Polynomial k)) (hF : F ≠ 0) (hR : F.resultant H ≠ 0)
    (S : k → Finset ι) (y : k → ι → PowerSeries k)
    (hconst : ∀ a, Set.InjOn (fun i => PowerSeries.constantCoeff (y a i)) (S a : Set ι))
    (he : ∀ a, ∀ i ∈ S a, (F.map (branchTranslate a)).eval (y a i) = 0) :
    (∑ a : k, ∑ i ∈ S a, ((H.map (branchTranslate a)).eval (y a i)).order) ≤
      ((F.resultant H).natDegree : ℕ∞) := by
  classical
  let r := F.resultant H
  have hsingle (a : k) :
      (∑ i ∈ S a, ((H.map (branchTranslate a)).eval (y a i)).order) ≤
        (r.rootMultiplicity a : ℕ∞) := by
    have hmap : F.map (branchTranslate a) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (branchTranslateInjective a)).mpr hF
    have hres : (F.map (branchTranslate a)).resultant (H.map (branchTranslate a)) =
        branchTranslate a r := by
      rw [natDegree_map_eq_of_injective (branchTranslateInjective a),
        natDegree_map_eq_of_injective (branchTranslateInjective a), resultant_map_map]
    have hb := branchOrderSumLeResultant (S a) (y a) (F.map (branchTranslate a))
      (H.map (branchTranslate a)) hmap (hconst a) (he a)
    rwa [hres, branchTranslateOrder a r hR] at hb
  have hsum : (∑ a : k, r.rootMultiplicity a) = r.roots.card := by
    simp_rw [← count_roots]
    exact Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
  calc
    _ ≤ ∑ a : k, (r.rootMultiplicity a : ℕ∞) := Finset.sum_le_sum (fun a _ => hsingle a)
    _ = ((∑ a : k, r.rootMultiplicity a : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (r.natDegree : ℕ∞) := by
      rw [hsum]
      exact ENat.natCast_le_natCast.mpr (card_roots' r)

end GoldbachDesk.Hayes
