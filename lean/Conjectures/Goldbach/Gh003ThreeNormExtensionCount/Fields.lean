import Conjectures.Goldbach.Gh003ThreeNormExtensionCount.Monics
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/- Adapted for arbitrary finite fields from WeilLFunction by CGandGameEngineLearner
in goldbach-proofs, revision a072e191a07007f91e275db3e3d1749b639c61e7,
Apache-2.0, via BlomerPascadi2026BilinearKloostermanExceptional. -/
namespace GHThree
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

open scoped IntermediateField
variable {L : Type} [Field L] [Fintype L] [Algebra F L]
lemma adjoinRoot_pow_card_pow {P : F[X]}
    (hP_irred : Irreducible P) {k : ℕ} (hd_dvd : P.natDegree ∣ k) :
    P ∣ (X ^ (Fintype.card F ^ k) - X : F[X]) := by
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  let pb := AdjoinRoot.powerBasis hP_irred.ne_zero
  have : Finite (AdjoinRoot P) := Finite.of_equiv _ pb.basis.equivFun.toEquiv.symm
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), pb.finrank,
      AdjoinRoot.powerBasis_dim]
  rcases hd_dvd with ⟨r, hr⟩
  have hroot : (AdjoinRoot.root P) ^ (Fintype.card F ^ k) = AdjoinRoot.root P := by
    rw [hr, pow_mul, ← hcard]
    exact FiniteField.pow_card_pow r (AdjoinRoot.root P)
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hroot, sub_self]


omit [Fintype F] in
lemma norm_sub_algebraMap_eq (x : L) (a : F) :
    Algebra.norm F (x - algebraMap F (L) a) =
      ((-1) ^ (minpoly F x).natDegree * (minpoly F x).eval a) ^
        (Module.finrank F L / (minpoly F x).natDegree) := by
  let k := Module.finrank F L
  let y : L := x - algebraMap F L a
  have hsub_field : F⟮y⟯ = F⟮x⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact sub_mem (IntermediateField.subset_adjoin F {x} rfl)
        (algebraMap_mem F⟮x⟯ a)
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      have hsum : x = y + algebraMap F L a := by dsimp [y]; ring
      rw [hz, hsum]
      exact add_mem (IntermediateField.subset_adjoin F {y} rfl)
        (algebraMap_mem F⟮y⟯ a)
  have hx_int : IsIntegral F x := IsIntegral.of_finite F x
  have hy_int : IsIntegral F y := IsIntegral.of_finite F y
  let P : F[X] := minpoly F x
  let Q : F[X] := P.comp (X + C a)
  have hQ_monic : Q.Monic := (minpoly.monic hx_int).comp (monic_X_add_C a) (by simp)
  have hQ_deg : Q.natDegree = P.natDegree := by
    simp [Q, natDegree_comp]
  have hQ_eval_y : aeval y Q = 0 := by
    simp [Q, aeval_comp, y]
    exact minpoly.aeval F x
  have hQ_irred : Irreducible Q := by
    have hP_irred : Irreducible P := minpoly.irreducible hx_int
    refine ⟨?_, ?_⟩
    · intro hu
      have hd0 : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hQ_deg] at hd0
      exact (minpoly.natDegree_pos hx_int).ne' hd0
    · intro u v huv
      have hP_eq : P = u.comp (X - C a) * v.comp (X - C a) := by
        have h1 : P = Q.comp (X - C a) := by
          simp [Q, comp_assoc]
        rw [h1, huv, mul_comp]
      rcases hP_irred.isUnit_or_isUnit hP_eq with hu | hv
      · left
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
        have hw1 := congrArg (fun p : F[X] => p.comp (X + C a)) hw
        rw [mul_comp, one_comp, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right,
          comp_X] at hw1
        exact isUnit_iff_exists_inv.mpr ⟨w.comp (X + C a), hw1⟩
      · right
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hv
        have hw1 := congrArg (fun p : F[X] => p.comp (X + C a)) hw
        rw [mul_comp, one_comp, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right,
          comp_X] at hw1
        exact isUnit_iff_exists_inv.mpr ⟨w.comp (X + C a), hw1⟩
  have hmin_y : minpoly F y = Q :=
    (minpoly.eq_of_irreducible_of_monic hQ_irred hQ_eval_y hQ_monic).symm
  have hfinrank_x : Module.finrank F F⟮x⟯ = P.natDegree :=
    IntermediateField.adjoin.finrank hx_int
  have hfinrank_mul : Module.finrank F F⟮x⟯ * Module.finrank F⟮x⟯ L = k := by
    rw [Module.finrank_mul_finrank F F⟮x⟯ L]
  have hfinrank_top : Module.finrank F⟮y⟯ L = k / P.natDegree := by
    rw [hsub_field]
    have hd_pos : 0 < P.natDegree := minpoly.natDegree_pos hx_int
    calc
      Module.finrank F⟮x⟯ L
        = (Module.finrank F F⟮x⟯ * Module.finrank F⟮x⟯ L) / Module.finrank F F⟮x⟯ :=
            (Nat.mul_div_cancel_left _ (by rw [hfinrank_x]; exact hd_pos)).symm
      _ = k / P.natDegree := by rw [hfinrank_mul, hfinrank_x]
  let E := AlgebraicClosure F
  have hsplit : ((minpoly F y).map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have hnorm_E := Algebra.norm_eq_prod_roots (K := F) (L := L) E hsplit
  have hroots_prod : ((minpoly F y).aroots E).prod =
      algebraMap F E ((-1) ^ P.natDegree * P.eval a) := by
    have hm : (minpoly F y).map (algebraMap F E) =
        (((minpoly F y).aroots E).map (fun r => X - C r)).prod := by
      have hm_monic : ((minpoly F y).map (algebraMap F E)).Monic :=
        (minpoly.monic hy_int).map _
      exact Splits.eq_prod_roots_of_monic hsplit hm_monic
    have hev0 := congrArg (eval (0 : E)) hm
    rw [eval_map, eval₂_at_zero, eval_multiset_prod] at hev0
    have hcoeff0 : (minpoly F y).coeff 0 = P.eval a := by
      rw [hmin_y, coeff_zero_eq_eval_zero]
      simp [Q]
    rw [hcoeff0] at hev0
    have hneg : (Multiset.map (fun r : E => (X - C r).eval 0) ((minpoly F y).aroots E)).prod =
        (-1 : E) ^ ((minpoly F y).aroots E).card * ((minpoly F y).aroots E).prod := by
      have hmap : Multiset.map (fun r : E => (X - C r).eval 0) ((minpoly F y).aroots E) =
          Multiset.map (fun r : E => (-1 : E) * r) ((minpoly F y).aroots E) := by
        refine Multiset.map_congr rfl fun r _ => by simp
      rw [hmap, Multiset.prod_map_mul]
      have hmap1 : Multiset.map (fun _ : E => (-1 : E)) ((minpoly F y).aroots E) =
          Multiset.replicate ((minpoly F y).aroots E).card (-1 : E) := by
        simp
      have hid_map : Multiset.map (fun r : E => r) ((minpoly F y).aroots E) =
          (minpoly F y).aroots E := by
        simp
      rw [hmap1, Multiset.prod_replicate, hid_map]
    have hcard : ((minpoly F y).aroots E).card = P.natDegree := by
      have hs := splits_iff_card_roots.mp hsplit
      change ((minpoly F y).map (algebraMap F E)).roots.card = ((minpoly F y).map (algebraMap F E)).natDegree at hs
      rw [hs, Polynomial.natDegree_map, hmin_y, hQ_deg]
    rw [Multiset.map_map] at hev0
    dsimp only [Function.comp_def] at hev0
    rw [hneg, hcard] at hev0
    have hsign : (-1 : E) ^ P.natDegree * (-1 : E) ^ P.natDegree = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      ((minpoly F y).aroots E).prod
        = (-1 : E) ^ P.natDegree * ((-1 : E) ^ P.natDegree * ((minpoly F y).aroots E).prod) := by
            rw [← mul_assoc, hsign, one_mul]
      _ = (-1 : E) ^ P.natDegree * algebraMap F E (P.eval a) := by rw [← hev0]
      _ = algebraMap F E ((-1) ^ P.natDegree * P.eval a) := by simp
  rw [hroots_prod, hfinrank_top, ← map_pow] at hnorm_E
  exact FaithfulSMul.algebraMap_injective F E hnorm_E

lemma deg_dvd (F : Type) [Field F] [Fintype F] [Algebra F L] (x : L) :
    (minpoly F x).natDegree ∣ Module.finrank F L := by
  have hx := IsIntegral.of_finite F x
  rw [← IntermediateField.adjoin.finrank hx]
  exact ⟨Module.finrank F⟮x⟯ L, (Module.finrank_mul_finrank F F⟮x⟯ L).symm⟩

lemma norm_shift (x : L) (a : F) :
    Algebra.norm F (algebraMap F L a - x) =
      (minpoly F x).eval a ^ (Module.finrank F L / (minpoly F x).natDegree) := by
  have he : algebraMap F L a - x = algebraMap F L (-1) * (x - algebraMap F L a) := by
    simp [neg_sub]
  rw [he, map_mul, Algebra.norm_algebraMap, norm_sub_algebraMap_eq, mul_pow,
    ← pow_mul, Nat.mul_div_cancel' (deg_dvd F x), ← mul_assoc, ← mul_pow]
  simp

lemma card_aroots_eq_natDegree_of_irred_dvd (L : Type) [Field L] [Fintype L] [Algebra F L]
    {k : ℕ} (he : Module.finrank F L = k) (hk : 1 ≤ k)
    {P : F[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hd : P.natDegree ∣ k) :
    (P.aroots (L)).toFinset.card = P.natDegree ∧
      (∀ x : L, minpoly F x = P ↔ x ∈ P.aroots (L)) := by
  have hP_dvd : P ∣ X ^ (Fintype.card F ^ k) - X := adjoinRoot_pow_card_pow hPi hd
  have hmap_dvd : P.map (algebraMap F L) ∣ (X ^ (Fintype.card F ^ k) - X : L[X]) := by
    have := Polynomial.map_dvd (algebraMap F L) hP_dvd
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using this
  have hsep_P : Separable (P.map (algebraMap F L)) :=
    (PerfectField.separable_of_irreducible hPi).map
  have hsplit_big : Splits (X ^ (Fintype.card F ^ k) - X : L[X]) := by
    have hs := Polynomial.splits_X_pow_nat_card_sub_X (K := L)
    have hc : Nat.card L = Fintype.card F ^ k := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), he]
    rwa [hc] at hs
  have hsplit_P : Splits (P.map (algebraMap F L)) :=
    hsplit_big.of_dvd (X_pow_sub_X_ne_zero (one_lt_pow₀ (Fintype.one_lt_card (α := F)) (by omega))) hmap_dvd
  have hnodup : (P.aroots L).Nodup := nodup_roots hsep_P
  have hcard : (P.aroots L).toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup]
    have := (splits_iff_card_roots.mp hsplit_P)
    simpa [Polynomial.natDegree_map] using this
  refine ⟨hcard, fun x => ?_⟩
  rw [mem_aroots]
  have hx_int : IsIntegral F x := IsIntegral.of_finite _ _
  constructor
  · intro hmin
    refine ⟨hPm.ne_zero, ?_⟩
    rw [← hmin]
    exact minpoly.aeval _ _
  · rintro ⟨_, hx_eval⟩
    exact (minpoly.eq_of_irreducible_of_monic hPi hx_eval hPm).symm


lemma sum_minpoly (L : Type) [Field L] [Fintype L] [Algebra F L] {k : ℕ}
    (he : Module.finrank F L = k) (hk : 1 ≤ k) (w : F[X] →* ℂ) :
    (∑ x : L, w (minpoly F x) ^ (k / (minpoly F x).natDegree)) =
      ∑ P ∈ irredMonicsDividing F k, (P.natDegree : ℂ) * w P ^ (k / P.natDegree) := by
  have hpart : ∀ x ∈ (Finset.univ : Finset L),
      minpoly F x ∈ irredMonicsDividing F k := by
    intro x _
    have hx_int : IsIntegral F x := IsIntegral.of_finite _ _
    rw [mem_irredMonicsDividing hk]
    refine ⟨minpoly.monic hx_int, minpoly.irreducible hx_int, ?_⟩
    rw [← he]
    exact deg_dvd F x
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [mem_irredMonicsDividing hk] at hP
  obtain ⟨hPm, hPi, hd⟩ := hP
  obtain ⟨hcard, hmem⟩ := card_aroots_eq_natDegree_of_irred_dvd L he hk hPm hPi hd
  have hflt_eq : (Finset.univ : Finset L).filter (fun x => minpoly F x = P) =
      (P.aroots L).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    exact hmem x
  have hconst : ∀ x ∈ (Finset.univ : Finset L).filter (fun x => minpoly F x = P),
      w (minpoly F x) ^ (k / (minpoly F x).natDegree) = w P ^ (k / P.natDegree) := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hflt_eq, hcard, nsmul_eq_mul]

end
end GHThree
