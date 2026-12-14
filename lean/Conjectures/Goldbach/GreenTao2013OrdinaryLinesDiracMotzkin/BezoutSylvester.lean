import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.CubicComponents

namespace Conjectures.Goldbach.GreenTao2013

open Polynomial

private lemma natDegree_sum_le_of_forall {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n) : (∑ i ∈ s, f i).natDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

-- Sylvester matrix of two polynomials f (degree ≤ d1) and g (degree ≤ d2) over a commutative ring R
def sylvMatrix {R : Type*} [CommRing R] (d1 d2 : ℕ) (f g : Polynomial R) :
    Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) R :=
  Matrix.of fun i j =>
    if (i : ℕ) < d2 then
      if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + d1 then
        f.coeff (d1 - ((j : ℕ) - (i : ℕ)))
      else 0
    else
      let i' := (i : ℕ) - d2
      if i' ≤ (j : ℕ) ∧ (j : ℕ) ≤ i' + d2 then
        g.coeff (d2 - ((j : ℕ) - i'))
      else 0

-- If f and g have a common root z in ℝ (with deg f ≤ d1, deg g ≤ d2, d1+d2 > 0),
-- then (sylvMatrix d1 d2 f g).det = 0
lemma sylvMatrix_det_eq_zero_of_common_root {d1 d2 : ℕ} (hd : 0 < d1 + d2)
    (f g : Polynomial ℝ) (hf : f.natDegree ≤ d1) (hg : g.natDegree ≤ d2)
    (z : ℝ) (hfz : f.eval z = 0) (hgz : g.eval z = 0) :
    (sylvMatrix d1 d2 f g).det = 0 := by
  let v : Fin (d1 + d2) → ℝ := fun j => z ^ (d1 + d2 - 1 - (j : ℕ))
  have hv_ne : v ≠ 0 := by
    intro h
    have hlast : v ⟨d1 + d2 - 1, by omega⟩ = 0 := congrFun h ⟨d1 + d2 - 1, by omega⟩
    simp only [v, Nat.sub_self, pow_zero] at hlast
    exact one_ne_zero hlast
  have hmul : (sylvMatrix d1 d2 f g).mulVec v = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, sylvMatrix, Matrix.of_apply]
    by_cases hi : (i : ℕ) < d2
    · simp only [hi, ↓reduceIte]
      have hsum : ∑ j : Fin (d1 + d2),
          (if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + d1 then
            f.coeff (d1 - ((j : ℕ) - (i : ℕ))) else 0) * v j =
          z ^ (d2 - 1 - (i : ℕ)) * (∑ k ∈ Finset.range (d1 + 1), f.coeff k * z ^ k) := by
        rw [Finset.mul_sum]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij
          (fun j _ => d1 - ((j : ℕ) - (i : ℕ)))
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_range]; omega)
          (fun j1 hj1 j2 hj2 heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            ext; omega)
          (fun k hk => by
            rw [Finset.mem_range] at hk
            refine ⟨⟨(i : ℕ) + (d1 - k), by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            dsimp only [v]
            have hexp : d1 + d2 - 1 - (j : ℕ) = (d2 - 1 - (i : ℕ)) + (d1 - ((j : ℕ) - (i : ℕ))) := by omega
            rw [hexp, pow_add]; ring)
      rw [hsum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), hfz, mul_zero]
    · simp only [hi, ↓reduceIte]
      have hsum : ∑ j : Fin (d1 + d2),
          (if (i : ℕ) - d2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) - d2 + d2 then
            g.coeff (d2 - ((j : ℕ) - ((i : ℕ) - d2))) else 0) * v j =
          z ^ (d1 - 1 - ((i : ℕ) - d2)) * (∑ k ∈ Finset.range (d2 + 1), g.coeff k * z ^ k) := by
        rw [Finset.mul_sum]
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij
          (fun j _ => d2 - ((j : ℕ) - ((i : ℕ) - d2)))
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_range]; omega)
          (fun j1 hj1 j2 hj2 heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
            ext; omega)
          (fun k hk => by
            rw [Finset.mem_range] at hk
            refine ⟨⟨(i : ℕ) - d2 + (d2 - k), by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            dsimp only [v]
            have hexp : d1 + d2 - 1 - (j : ℕ) =
                (d1 - 1 - ((i : ℕ) - d2)) + (d2 - ((j : ℕ) - ((i : ℕ) - d2))) := by omega
            rw [hexp, pow_add]; ring)
      rw [hsum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg), hgz, mul_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩

-- Degree bound: if deg_t (f.coeff (d1 - k)) ≤ k and deg_t (g.coeff (d2 - k)) ≤ k,
-- then deg_t ((sylvMatrix d1 d2 f g).det) ≤ d1 * d2
lemma sylvMatrix_det_natDegree_le {d1 d2 : ℕ} (f g : Polynomial (Polynomial ℝ))
    (hf : ∀ k ≤ d1, (f.coeff (d1 - k)).natDegree ≤ k)
    (hg : ∀ k ≤ d2, (g.coeff (d2 - k)).natDegree ≤ k) :
    (sylvMatrix d1 d2 f g).det.natDegree ≤ d1 * d2 := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall _ _ (d1 * d2) (fun σ _ => ?_)
  have h1 : (Equiv.Perm.sign σ • ∏ i : Fin (d1 + d2), sylvMatrix d1 d2 f g (σ i) i).natDegree ≤
      (∏ i : Fin (d1 + d2), sylvMatrix d1 d2 f g (σ i) i).natDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    calc (((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ) *
            ∏ i : Fin (d1 + d2), sylvMatrix d1 d2 f g (σ i) i).natDegree
        ≤ ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ).natDegree +
            (∏ i : Fin (d1 + d2), sylvMatrix d1 d2 f g (σ i) i).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (∏ i : Fin (d1 + d2), sylvMatrix d1 d2 f g (σ i) i).natDegree := by
          have : (((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ)).natDegree = 0 := by
            rw [← Polynomial.C_eq_intCast]; exact Polynomial.natDegree_C _
          rw [this, zero_add]
  refine h1.trans ?_
  by_cases hzero : ∃ i : Fin (d1 + d2), sylvMatrix d1 d2 f g (σ i) i = 0
  · obtain ⟨i0, hi0⟩ := hzero
    have hprod0 : (∏ i : Fin (d1 + d2), sylvMatrix d1 d2 f g (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) hi0
    rw [hprod0, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · push Not at hzero
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hbound : ∀ i : Fin (d1 + d2),
        ((sylvMatrix d1 d2 f g (σ i) i).natDegree : ℤ) ≤
          if ((σ i : ℕ) < d2) then (i : ℤ) - (σ i : ℤ) else (i : ℤ) - (σ i : ℤ) + (d2 : ℤ) := by
      intro i
      have hne := hzero i
      dsimp only [sylvMatrix, Matrix.of_apply] at hne ⊢
      by_cases hσ : (σ i : ℕ) < d2
      · simp only [hσ, ↓reduceIte] at hne ⊢
        split_ifs at hne with hcond
        · simp only [hcond, and_self, ↓reduceIte]
          have hd := hf ((i : ℕ) - (σ i : ℕ)) (by omega)
          omega
        · exact (hne rfl).elim
      · simp only [hσ, ↓reduceIte] at hne ⊢
        split_ifs at hne with hcond
        · simp only [hcond, and_self, ↓reduceIte]
          have hd := hg ((i : ℕ) - ((σ i : ℕ) - d2)) (by omega)
          omega
        · exact (hne rfl).elim
    suffices hZ : (∑ i : Fin (d1 + d2), ((sylvMatrix d1 d2 f g (σ i) i).natDegree : ℤ)) ≤ (d1 * d2 : ℤ) by
      exact_mod_cast hZ
    calc ∑ i : Fin (d1 + d2), ((sylvMatrix d1 d2 f g (σ i) i).natDegree : ℤ)
        ≤ ∑ i : Fin (d1 + d2),
            (if ((σ i : ℕ) < d2) then (i : ℤ) - (σ i : ℤ) else (i : ℤ) - (σ i : ℤ) + (d2 : ℤ)) :=
          Finset.sum_le_sum (fun i _ => hbound i)
      _ = ∑ i : Fin (d1 + d2), ((i : ℤ) - (σ i : ℤ)) +
          ∑ i : Fin (d1 + d2), (if ((σ i : ℕ) < d2) then (0 : ℤ) else (d2 : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          split_ifs <;> ring
      _ = 0 + ∑ j : Fin (d1 + d2), (if ((j : ℕ) < d2) then (0 : ℤ) else (d2 : ℤ)) := by
          congr 1
          · rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun j : Fin (d1 + d2) => (j : ℤ)), sub_self]
          · exact Equiv.sum_comp σ (fun j : Fin (d1 + d2) => if ((j : ℕ) < d2) then (0 : ℤ) else (d2 : ℤ))
      _ = (d1 * d2 : ℤ) := by
          rw [zero_add, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun j : Fin (d1 + d2) => ¬ ((j : ℕ) < d2))).card =
              (Finset.range d1).card := by
            refine Finset.card_bij (fun j _ => (j : ℕ) - d2)
              (fun j hj => by
                have h := (Finset.mem_filter.mp hj).2
                have hjlt := j.isLt
                rw [Finset.mem_range]; omega)
              (fun j1 hj1 j2 hj2 heq => by
                have h1 := (Finset.mem_filter.mp hj1).2
                have h2 := (Finset.mem_filter.mp hj2).2
                exact Fin.ext (by omega))
              (fun k hk => by
                rw [Finset.mem_range] at hk
                refine ⟨⟨k + d2, by omega⟩, ?_, by dsimp; omega⟩
                rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; dsimp; omega)
          rw [Finset.card_range] at hcard
          rw [hcard]

-- Evaluation commutes with sylvMatrix.det
lemma eval_sylvMatrix_det {d1 d2 : ℕ} (f g : Polynomial (Polynomial ℝ)) (t : ℝ) :
    (sylvMatrix d1 d2 f g).det.eval t =
      (sylvMatrix d1 d2 (f.map (Polynomial.evalRingHom t)) (g.map (Polynomial.evalRingHom t))).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sylvMatrix, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.coeff_map]

-- Over a field K, if det (sylvMatrix d1 d2 f g) = 0 with f.natDegree = d1, g.natDegree = d2,
-- then f and g are NOT coprime (i.e. gcd f g has natDegree ≥ 1)
lemma not_isCoprime_of_sylvMatrix_det_eq_zero {K : Type*} [Field K] [DecidableEq K]
    {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (f g : Polynomial K)
    (hf : f.natDegree = d1) (hg : g.natDegree = d2)
    (hdet : (sylvMatrix d1 d2 f g).det = 0) :
    1 ≤ (EuclideanDomain.gcd f g).natDegree := by
  have hdetT : (sylvMatrix d1 d2 f g).transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let u : Polynomial K := ∑ i : Fin d2, Polynomial.C (w ⟨i.1, by omega⟩) * Polynomial.X ^ (d2 - 1 - i.1)
  let v : Polynomial K := ∑ i : Fin d1, Polynomial.C (w ⟨d2 + i.1, by omega⟩) * Polynomial.X ^ (d1 - 1 - i.1)
  have hu_deg : u.natDegree < d2 := by
    have hle : u.natDegree ≤ d2 - 1 := by
      refine natDegree_sum_le_of_forall _ _ (d2 - 1) (fun i _ => ?_)
      calc (Polynomial.C (w ⟨i.1, by omega⟩) * Polynomial.X ^ (d2 - 1 - i.1)).natDegree
          ≤ (Polynomial.C (w ⟨i.1, by omega⟩)).natDegree +
              (Polynomial.X ^ (d2 - 1 - i.1) : Polynomial K).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (d2 - 1 - i.1) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ d2 - 1 := by omega
    omega
  have hv_deg : v.natDegree < d1 := by
    have hle : v.natDegree ≤ d1 - 1 := by
      refine natDegree_sum_le_of_forall _ _ (d1 - 1) (fun i _ => ?_)
      calc (Polynomial.C (w ⟨d2 + i.1, by omega⟩) * Polynomial.X ^ (d1 - 1 - i.1)).natDegree
          ≤ (Polynomial.C (w ⟨d2 + i.1, by omega⟩)).natDegree +
              (Polynomial.X ^ (d1 - 1 - i.1) : Polynomial K).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + (d1 - 1 - i.1) := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ ≤ d1 - 1 := by omega
    omega
  have huv_zero : u * f + v * g = 0 := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
    by_cases hk : k < d1 + d2
    · let j : Fin (d1 + d2) := ⟨d1 + d2 - 1 - k, by omega⟩
      have hrow := congrFun hMw j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow
      have huf : (u * f).coeff k = ∑ i : Fin d2,
          sylvMatrix d1 d2 f g ⟨i.1, by omega⟩ j * w ⟨i.1, by omega⟩ := by
        rw [Polynomial.coeff_mul]
        have hu_c : ∀ m, u.coeff m = if hm : m < d2 then w ⟨d2 - 1 - m, by omega⟩ else 0 := by
          intro m
          simp only [u, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hm : m < d2
          · simp only [hm, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨d2 - 1 - m, by omega⟩ : Fin d2)]
            · simp [show d2 - 1 - (d2 - 1 - m) = m by omega]
            · intro b _ hne
              have : m ≠ d2 - 1 - b.1 := by
                intro heq; apply hne; ext; dsimp; omega
              simp [this]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          · simp only [hm, ↓reduceDIte]
            refine Finset.sum_eq_zero (fun b _ => ?_)
            have : m ≠ d2 - 1 - b.1 := by omega
            simp [this]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => u.coeff a * f.coeff b)]
        have hfilt : ∑ a ∈ Finset.range (k + 1), u.coeff a * f.coeff (k - a) =
            ∑ a ∈ (Finset.range (k + 1)).filter (fun a => a < d2 ∧ k - a ≤ d1),
              u.coeff a * f.coeff (k - a) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          split_ifs with hcond
          · rfl
          · rw [hu_c a]
            by_cases ha2 : a < d2
            · simp only [ha2, ↓reduceDIte]
              have hka : d1 < k - a := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.symm ▸ hka), mul_zero]
            · simp [ha2]
        have hsum1 : ∑ a ∈ Finset.range (k + 1), u.coeff a * f.coeff (k - a) =
            ∑ i : Fin d2, (if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + d1 then
              f.coeff (d1 - ((j : ℕ) - (i : ℕ))) else 0) * w ⟨i.1, by omega⟩ := by
          rw [hfilt]; symm
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i _ => d2 - 1 - (i : ℕ))
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, j] at hi ⊢
              omega)
            (fun i1 _ i2 _ heq => by ext; omega)
            (fun a ha => by
              simp only [Finset.mem_filter, Finset.mem_range] at ha
              refine ⟨⟨d2 - 1 - a, by omega⟩, ?_, by dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]; omega)
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, j] at hi
              have hlt : d2 - 1 - (i : ℕ) < d2 := by omega
              rw [hu_c (d2 - 1 - (i : ℕ))]; simp only [hlt, ↓reduceDIte]
              have heq1 : d2 - 1 - (d2 - 1 - (i : ℕ)) = (i : ℕ) := by omega
              have heq2 : k - (d2 - 1 - (i : ℕ)) = d1 - ((d1 + d2 - 1 - k) - (i : ℕ)) := by omega
              simp only [heq1, heq2, j]; ring)
        rw [hsum1]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [sylvMatrix, Matrix.of_apply, i.isLt, ↓reduceIte]
      have hvg : (v * g).coeff k = ∑ i : Fin d1,
          sylvMatrix d1 d2 f g ⟨d2 + i.1, by omega⟩ j * w ⟨d2 + i.1, by omega⟩ := by
        rw [Polynomial.coeff_mul]
        have hv_c : ∀ m, v.coeff m = if hm : m < d1 then w ⟨d2 + (d1 - 1 - m), by omega⟩ else 0 := by
          intro m
          simp only [v, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          by_cases hm : m < d1
          · simp only [hm, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨d1 - 1 - m, by omega⟩ : Fin d1)]
            · simp [show d1 - 1 - (d1 - 1 - m) = m by omega]
            · intro b _ hne
              have : m ≠ d1 - 1 - b.1 := by
                intro heq; apply hne; ext; dsimp; omega
              simp [this]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          · simp only [hm, ↓reduceDIte]
            refine Finset.sum_eq_zero (fun b _ => ?_)
            have : m ≠ d1 - 1 - b.1 := by omega
            simp [this]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => v.coeff a * g.coeff b)]
        have hfilt : ∑ a ∈ Finset.range (k + 1), v.coeff a * g.coeff (k - a) =
            ∑ a ∈ (Finset.range (k + 1)).filter (fun a => a < d1 ∧ k - a ≤ d2),
              v.coeff a * g.coeff (k - a) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          split_ifs with hcond
          · rfl
          · rw [hv_c a]
            by_cases ha1 : a < d1
            · simp only [ha1, ↓reduceDIte]
              have hka : d2 < k - a := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.symm ▸ hka), mul_zero]
            · simp [ha1]
        have hsum1 : ∑ a ∈ Finset.range (k + 1), v.coeff a * g.coeff (k - a) =
            ∑ i : Fin d1, (if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (i : ℕ) + d2 then
              g.coeff (d2 - ((j : ℕ) - (i : ℕ))) else 0) * w ⟨d2 + i.1, by omega⟩ := by
          rw [hfilt]; symm
          simp_rw [ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun i _ => d1 - 1 - (i : ℕ))
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, j] at hi ⊢
              omega)
            (fun i1 _ i2 _ heq => by ext; omega)
            (fun a ha => by
              simp only [Finset.mem_filter, Finset.mem_range] at ha
              refine ⟨⟨d1 - 1 - a, by omega⟩, ?_, by dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, j]; omega)
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, j] at hi
              have hlt : d1 - 1 - (i : ℕ) < d1 := by omega
              rw [hv_c (d1 - 1 - (i : ℕ))]; simp only [hlt, ↓reduceDIte]
              have heq1 : d1 - 1 - (d1 - 1 - (i : ℕ)) = (i : ℕ) := by omega
              have heq2 : k - (d1 - 1 - (i : ℕ)) = d2 - ((d1 + d2 - 1 - k) - (i : ℕ)) := by omega
              simp only [heq1, heq2, j]; ring)
        rw [hsum1]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hnotlt : ¬ (d2 + i.1 < d2) := by omega
        have hsub : d2 + i.1 - d2 = i.1 := by omega
        simp only [sylvMatrix, Matrix.of_apply, hnotlt, ↓reduceIte, hsub]
      rw [huf, hvg, ← hrow]
      symm
      have hsplit : ∑ x : Fin (d1 + d2), sylvMatrix d1 d2 f g x j * w x =
          (∑ i : Fin d2, sylvMatrix d1 d2 f g ⟨i.1, by omega⟩ j * w ⟨i.1, by omega⟩) +
          (∑ i : Fin d1, sylvMatrix d1 d2 f g ⟨d2 + i.1, by omega⟩ j * w ⟨d2 + i.1, by omega⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (d1 + d2) => (x : ℕ) < d2)]
        congr 1
        · refine Finset.sum_bij (fun x hx => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : Fin d2))
            (fun _ _ => Finset.mem_univ _)
            (fun x1 _ x2 _ h => Fin.ext (congrArg (fun z : Fin d2 => z.1) h))
            (fun i _ => ⟨⟨i.1, by omega⟩, by simp [i.isLt], rfl⟩)
            (fun _ _ => rfl)
        · refine Finset.sum_bij (fun x hx => (⟨x.1 - d2, by have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin d1))
            (fun _ _ => Finset.mem_univ _)
            (fun x1 hx1 x2 hx2 h => by
              have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
              have hval : x1.1 - d2 = x2.1 - d2 := congrArg (fun z : Fin d1 => z.1) h
              exact Fin.ext (by omega))
            (fun i _ => ⟨⟨d2 + i.1, by omega⟩, by simp, by ext; dsimp; omega⟩)
            (fun x hx => by
              have h1 := (Finset.mem_filter.mp hx).2
              have heq : (⟨d2 + (x.1 - d2), by omega⟩ : Fin (d1 + d2)) = x := Fin.ext (by dsimp; omega)
              simp only [heq])
      exact hsplit
    · have huf0 : (u * f).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (u * f).natDegree ≤ u.natDegree + f.natDegree := Polynomial.natDegree_mul_le
          _ < d2 + d1 := by omega
          _ ≤ k := by omega
      have hvg0 : (v * g).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (v * g).natDegree ≤ v.natDegree + g.natDegree := Polynomial.natDegree_mul_le
          _ < d1 + d2 := by omega
          _ ≤ k := by omega
      rw [huf0, hvg0, add_zero]
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra hall; push Not at hall
    apply hw_ne; funext idx
    by_cases hlt : (idx : ℕ) < d2
    · have hc := congrArg (fun p => p.coeff (d2 - 1 - (idx : ℕ))) hall.1
      simp only [u, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single (⟨idx.1, hlt⟩ : Fin d2)] at hc
      · simpa using hc
      · intro b _ hne
        have : d2 - 1 - (idx : ℕ) ≠ d2 - 1 - b.1 := by
          intro heq; apply hne; ext; dsimp; omega
        simp [this]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hc := congrArg (fun p => p.coeff (d1 - 1 - ((idx : ℕ) - d2))) hall.2
      simp only [v, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single (⟨idx.1 - d2, by omega⟩ : Fin d1)] at hc
      · have heq : (⟨d2 + ((idx : ℕ) - d2), by omega⟩ : Fin (d1 + d2)) = idx := Fin.ext (by dsimp; omega)
        simpa [heq] using hc
      · intro b _ hne
        have : d1 - 1 - ((idx : ℕ) - d2) ≠ d1 - 1 - b.1 := by
          intro heq; apply hne; ext; dsimp; omega
        simp [this]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  by_contra hlt1
  have hdeg0 : (EuclideanDomain.gcd f g).natDegree = 0 := by omega
  have hgcd_ne : EuclideanDomain.gcd f g ≠ 0 := by
    intro h0
    have hf0 : f = 0 := (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    rw [hf0, Polynomial.natDegree_zero] at hf; omega
  have hunit : IsUnit (EuclideanDomain.gcd f g) :=
    Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hgcd_ne, hdeg0]; rfl)
  have hcop : IsCoprime f g := by
    obtain ⟨c, hc⟩ := hunit
    refine ⟨EuclideanDomain.gcdA f g * (c⁻¹ : (Polynomial K)ˣ),
      EuclideanDomain.gcdB f g * (c⁻¹ : (Polynomial K)ˣ), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
    calc EuclideanDomain.gcdA f g * (c⁻¹ : (Polynomial K)ˣ) * f +
          EuclideanDomain.gcdB f g * (c⁻¹ : (Polynomial K)ˣ) * g
        = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * (c⁻¹ : (Polynomial K)ˣ) := by ring
      _ = (EuclideanDomain.gcd f g) * (c⁻¹ : (Polynomial K)ˣ) := by rw [← hbez]
      _ = (c : Polynomial K) * (c⁻¹ : (Polynomial K)ˣ) := by rw [hc]
      _ = 1 := Units.mul_inv c
  have hvf : f ∣ v := by
    have hdvd : f ∣ v * g := ⟨-u, by linear_combination huv_zero⟩
    exact hcop.dvd_of_dvd_mul_right hdvd
  have hug : g ∣ u := by
    have hdvd : g ∣ u * f := ⟨-v, by linear_combination huv_zero⟩
    exact hcop.symm.dvd_of_dvd_mul_right hdvd
  rcases huv_ne with hu_ne | hv_ne
  · have hle := Polynomial.natDegree_le_of_dvd hug hu_ne
    omega
  · have hle := Polynomial.natDegree_le_of_dvd hvf hv_ne
    omega

end Conjectures.Goldbach.GreenTao2013
