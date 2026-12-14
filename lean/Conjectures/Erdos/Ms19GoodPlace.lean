import Mathlib
import Conjectures.Erdos.Ms19BasisUnit
import Conjectures.Erdos.Ms19ReductionTest

namespace Conjectures.Erdos.Ms19GoodPlace_aux

open Finset Matrix Polynomial NumberField
open scoped Classical
noncomputable section

abbrev ValRing {K : Type} [Field K] [NumberField K] (w : FinitePlace K) :=
  (w.maximalIdeal.valuation K).valuationSubring

lemma place_le_one_iff {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation K x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)

lemma place_lt_one_iff {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (x : K) :
    w x < 1 ↔ w.maximalIdeal.valuation K x < 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
  exact_mod_cast WithZeroMulInt.toNNReal_lt_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)

lemma residue_eq_zero_iff_place_lt_one {K : Type} [Field K] [NumberField K]
    (w : FinitePlace K) (x : ValRing w) :
    IsLocalRing.residue (ValRing w) x = 0 ↔ w (x : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, place_lt_one_iff]
  exact (w.maximalIdeal.valuation K).mem_maximalIdeal_iff

lemma isUnit_of_place_eq_one {K : Type} [Field K] [NumberField K]
    (w : FinitePlace K) (x : ValRing w) (hx : w (x : K) = 1) : IsUnit x := by
  have hx0 : (x : K) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hx; norm_num at hx
  have hinv_mem : (x : K)⁻¹ ∈ ValRing w := by
    apply (place_le_one_iff w _).mp
    rw [map_inv₀, hx, inv_one]
  refine ⟨⟨x, ⟨(x : K)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx0),
    Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

lemma place_eq_one_of_isUnit {K : Type} [Field K] [NumberField K]
    (w : FinitePlace K) (x : ValRing w) (hx : IsUnit x) : w (x : K) = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : w ((u : ValRing w) : K) ≤ 1 := (place_le_one_iff w _).mpr (u : ValRing w).property
  have h2 : w (((u⁻¹ : (ValRing w)ˣ) : ValRing w) : K) ≤ 1 :=
    (place_le_one_iff w _).mpr ((u⁻¹ : (ValRing w)ˣ) : ValRing w).property
  have hprod : ((u : ValRing w) : K) * (((u⁻¹ : (ValRing w)ˣ) : ValRing w) : K) = 1 := by
    exact_mod_cast u.mul_inv
  have hmul : w ((u : ValRing w) : K) * w (((u⁻¹ : (ValRing w)ˣ) : ValRing w) : K) = 1 := by
    rw [← map_mul, hprod, map_one]
  have hnn1 : 0 ≤ w ((u : ValRing w) : K) := apply_nonneg w _
  have hnn2 : 0 ≤ w (((u⁻¹ : (ValRing w)ˣ) : ValRing w) : K) := apply_nonneg w _
  nlinarith only [h1, h2, hmul, hnn1, hnn2]

/-- Good reduction preserves the local supremum norm: `N (f x) = (N x) ^ d`. -/
lemma good_place_norm_step {K : Type} [Field K] [NumberField K] {d : ℕ} (hd : 2 ≤ d)
    (F : Fin 2 × Fin (d + 1) → K)
    (w : FinitePlace K) (hF : ∀ i, w (F i) ≤ 1)
    (hR : w (Polynomial.sylvester
      (∑ j : Fin (d + 1), Polynomial.C (F (0, j)) * Polynomial.X ^ j.val)
      (∑ j : Fin (d + 1), Polynomial.C (F (1, j)) * Polynomial.X ^ j.val) d d).det = 1)
    (x : Fin 2 → K) :
    let f := fun (v : Fin 2 → K) (i : Fin 2) =>
      ∑ j : Fin (d + 1), F (i, j) * v 0 ^ j.val * v 1 ^ (d - j.val)
    let N := fun v : Fin 2 → K => max (w (v 0)) (w (v 1))
    N (f x) = (N x) ^ d := by
  intro f N
  let FV : Fin 2 × Fin (d + 1) → ValRing w := fun i => ⟨F i, (place_le_one_iff w _).mp (hF i)⟩
  let RV : ValRing w := R29Natural.disc FV
  have hRV_coe : (RV : K) = (Polynomial.sylvester
      (∑ j : Fin (d + 1), Polynomial.C (F (0, j)) * Polynomial.X ^ j.val)
      (∑ j : Fin (d + 1), Polynomial.C (F (1, j)) * Polynomial.X ^ j.val) d d).det := by
    change (ValRing w).subtype (R29Natural.disc FV) = _
    rw [← R29Natural.disc_map]
    rfl
  have hRV_unit : IsUnit RV := isUnit_of_place_eq_one w RV (by rw [hRV_coe]; exact hR)
  have hFV_unit : ∃ i, IsUnit (FV i) := by
    by_contra hnot
    push Not at hnot
    let red := IsLocalRing.residue (ValRing w)
    have hred0 : ∀ i, red (FV i) = 0 := by
      intro i
      apply (residue_eq_zero_iff_place_lt_one w (FV i)).mpr
      have hle : w (F i) ≤ 1 := hF i
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact False.elim (hnot i (isUnit_of_place_eq_one w (FV i) heq))
    have hdisc0 : red RV = 0 := by
      change red (R29Natural.disc FV) = 0
      rw [← R29Natural.disc_map]
      have hfun : (fun i => red (FV i)) = fun _ => (0 : IsLocalRing.ResidueField (ValRing w)) :=
        funext hred0
      rw [hfun]
      have hzero_p : ∀ c : Fin 2,
          R29Natural.poly (fun _ : Fin 2 × Fin (d + 1) => (0 : IsLocalRing.ResidueField (ValRing w))) c = 0 := by
        intro c; unfold R29Natural.poly; simp
      unfold R29Natural.disc
      rw [hzero_p 0, hzero_p 1]
      rw [Polynomial.resultant_zero_left, zero_pow (by omega), zero_mul]
    have hu : IsUnit (red RV) := hRV_unit.map red
    rw [hdisc0] at hu
    exact not_isUnit_zero hu
  have hF_ne0 : F ≠ 0 := by
    obtain ⟨i, hi⟩ := hFV_unit
    intro h0
    have h1 := place_eq_one_of_isUnit w (FV i) hi
    change w (F i) = 1 at h1
    rw [h0, Pi.zero_apply, map_zero] at h1
    norm_num at h1
  -- Case x = 0
  by_cases hx0 : x = 0
  · subst hx0
    have hf0 : ∀ i : Fin 2, f 0 i = 0 := by
      intro i
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val = 0
      · simp [hj, show d ≠ 0 by omega]
      · simp [zero_pow hj]
    have hN0 : N 0 = 0 := by simp [N]
    have hNf0 : N (f 0) = 0 := by simp [N, hf0]
    rw [hNf0, hN0, zero_pow (by omega)]
  -- Case x ≠ 0: scale x to a primitive vector y with N y = 1
  have hNx_pos : 0 < N x := by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx0
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · exact (FinitePlace.pos_iff.mpr h0).trans_le (le_max_left _ _)
    · exact (FinitePlace.pos_iff.mpr h1).trans_le (le_max_right _ _)
  have hc_ex : ∃ c : K, c ≠ 0 ∧ w c = (N x)⁻¹ := by
    rcases le_total (w (x 0)) (w (x 1)) with hle | hle
    · have hN1 : N x = w (x 1) := max_eq_right hle
      have hx1 : x 1 ≠ 0 := FinitePlace.pos_iff.mp (hN1 ▸ hNx_pos)
      exact ⟨(x 1)⁻¹, inv_ne_zero hx1, by rw [map_inv₀, hN1]⟩
    · have hN0 : N x = w (x 0) := max_eq_left hle
      have hx0' : x 0 ≠ 0 := FinitePlace.pos_iff.mp (hN0 ▸ hNx_pos)
      exact ⟨(x 0)⁻¹, inv_ne_zero hx0', by rw [map_inv₀, hN0]⟩
  obtain ⟨c, hc0, hwc⟩ := hc_ex
  let y : Fin 2 → K := c • x
  have hfy : ∀ i : Fin 2, f y i = c ^ d * f x i := by
    intro i
    dsimp only [f, y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hj : j.val + (d - j.val) = d := Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)
    calc F (i, j) * (c ^ j.val * x 0 ^ j.val) * (c ^ (d - j.val) * x 1 ^ (d - j.val))
        = (c ^ j.val * c ^ (d - j.val)) * (F (i, j) * x 0 ^ j.val * x 1 ^ (d - j.val)) := by ring
      _ = c ^ d * (F (i, j) * x 0 ^ j.val * x 1 ^ (d - j.val)) := by rw [← pow_add, hj]
  have hNfy : N (f y) = (N x)⁻¹ ^ d * N (f x) := by
    dsimp only [N]
    rw [hfy 0, hfy 1, map_mul, map_mul, map_pow, hwc, mul_max_of_nonneg _ _ (by positivity)]
  have hNy : N y = 1 := by
    dsimp only [N, y]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hwc]
    rw [← mul_max_of_nonneg _ _ (by positivity)]
    exact inv_mul_cancel₀ hNx_pos.ne'
  have hy_le : ∀ b : Fin 2, w (y b) ≤ 1 := by
    intro b; fin_cases b
    · exact (le_max_left _ _).trans_eq hNy
    · exact (le_max_right _ _).trans_eq hNy
  have hfy_le : N (f y) ≤ 1 := by
    have hcomp : ∀ i : Fin 2, w (f y i) ≤ 1 := by
      intro i
      have hu : IsNonarchimedean w.val := w.add_le
      change w.val (∑ j : Fin (d + 1), F (i, j) * y 0 ^ j.val * y 1 ^ (d - j.val)) ≤ 1
      refine (hu.apply_sum_le_sup (g := fun j : Fin (d + 1) =>
        F (i, j) * y 0 ^ j.val * y 1 ^ (d - j.val)) Finset.univ_nonempty).trans ?_
      refine Finset.sup'_le _ _ fun j _ => ?_
      change w (F (i, j) * y 0 ^ j.val * y 1 ^ (d - j.val)) ≤ 1
      rw [map_mul, map_mul, map_pow, map_pow]
      have h1 : w (F (i, j)) ≤ 1 := hF (i, j)
      have h2 : w (y 0) ^ j.val ≤ 1 := pow_le_one₀ (apply_nonneg w _) (hy_le 0)
      have h3 : w (y 1) ^ (d - j.val) ≤ 1 := pow_le_one₀ (apply_nonneg w _) (hy_le 1)
      calc w (F (i, j)) * w (y 0) ^ j.val * w (y 1) ^ (d - j.val)
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (by positivity) zero_le_one) h3
            (by positivity) (by norm_num)
        _ = 1 := by norm_num
    exact max_le (hcomp 0) (hcomp 1)
  have hfy_eq1 : N (f y) = 1 := by
    apply le_antisymm hfy_le
    by_contra hlt
    push Not at hlt
    have hlt0 : w (f y 0) < 1 := (le_max_left _ _).trans_lt hlt
    have hlt1 : w (f y 1) < 1 := (le_max_right _ _).trans_lt hlt
    let kRes := IsLocalRing.ResidueField (ValRing w)
    let φ : ValRing w →+* AlgebraicClosure kRes :=
      (algebraMap kRes (AlgebraicClosure kRes)).comp (IsLocalRing.residue (ValRing w))
    let y0V : ValRing w := ⟨y 0, (place_le_one_iff w _).mp (hy_le 0)⟩
    let y1V : ValRing w := ⟨y 1, (place_le_one_iff w _).mp (hy_le 1)⟩
    have hy_nz : φ y0V ≠ 0 ∨ φ y1V ≠ 0 := by
      have h1 : w (y 0) = 1 ∨ w (y 1) = 1 := by
        rcases le_total (w (y 0)) (w (y 1)) with hle | hle
        · right; rw [← max_eq_right hle]; exact hNy
        · left; rw [← max_eq_left hle]; exact hNy
      rcases h1 with h0 | h1'
      · left
        have hu : IsUnit (φ y0V) := (isUnit_of_place_eq_one w y0V h0).map φ
        intro h0'; rw [h0'] at hu; exact not_isUnit_zero hu
      · right
        have hu : IsUnit (φ y1V) := (isUnit_of_place_eq_one w y1V h1').map φ
        intro h0'; rw [h0'] at hu; exact not_isUnit_zero hu
    have hzero : ∀ i : Fin 2, (∑ j : Fin (d + 1),
        algebraMap kRes (AlgebraicClosure kRes) (IsLocalRing.residue (ValRing w) (FV (i, j))) *
        (φ y0V) ^ j.val * (φ y1V) ^ (d - j.val)) = 0 := by
      intro i
      let zV : ValRing w := ∑ j : Fin (d + 1), FV (i, j) * y0V ^ j.val * y1V ^ (d - j.val)
      have hz_coe : (zV : K) = f y i := by
        dsimp only [zV, f, FV, y0V, y1V]
        push_cast
        rfl
      have hphi : (∑ j : Fin (d + 1),
          algebraMap kRes (AlgebraicClosure kRes) (IsLocalRing.residue (ValRing w) (FV (i, j))) *
          (φ y0V) ^ j.val * (φ y1V) ^ (d - j.val)) = φ zV := by
        dsimp only [zV, φ]
        simp only [map_sum, map_mul, map_pow, RingHom.comp_apply]
      rw [hphi]
      have hlti : w (zV : K) < 1 := by
        rw [hz_coe]; fin_cases i
        · exact hlt0
        · exact hlt1
      have hres0 : IsLocalRing.residue (ValRing w) zV = 0 :=
        (residue_eq_zero_iff_place_lt_one w zV).mpr hlti
      simp only [φ, RingHom.comp_apply, hres0, map_zero]
    have hred_test := (Conjectures.Erdos.Ms19ReductionTest K d hd F hF_ne0 w).mpr
      ⟨1, FV, one_ne_zero, fun i => by simp [FV], hFV_unit, φ y0V, φ y1V, hy_nz, hzero⟩
    obtain ⟨i, hi⟩ := hred_test
    have hle1 : (w (F i)) ^ (d + d) ≤ 1 := pow_le_one₀ (apply_nonneg w _) (hF i)
    linarith only [hi, hle1, hR]
  rw [hfy_eq1] at hNfy
  have hpow_ne : (N x) ^ d ≠ 0 := pow_ne_zero d hNx_pos.ne'
  rw [inv_pow] at hNfy
  have hmul := congrArg (fun t => (N x) ^ d * t) hNfy
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul] at hmul
  exact hmul.symm

lemma good_place_norm_iter {K : Type} [Field K] [NumberField K] {d : ℕ} (hd : 2 ≤ d)
    (F : Fin 2 × Fin (d + 1) → K)
    (w : FinitePlace K) (hF : ∀ i, w (F i) ≤ 1)
    (hR : w (Polynomial.sylvester
      (∑ j : Fin (d + 1), Polynomial.C (F (0, j)) * Polynomial.X ^ j.val)
      (∑ j : Fin (d + 1), Polynomial.C (F (1, j)) * Polynomial.X ^ j.val) d d).det = 1)
    (n : ℕ) (x : Fin 2 → K) :
    let f := fun (v : Fin 2 → K) (i : Fin 2) =>
      ∑ j : Fin (d + 1), F (i, j) * v 0 ^ j.val * v 1 ^ (d - j.val)
    let N := fun v : Fin 2 → K => max (w (v 0)) (w (v 1))
    N (f^[n] x) = (N x) ^ (d ^ n) := by
  intro f N
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := good_place_norm_step hd F w hF hR (f^[n] x)
    change N (f (f^[n] x)) = (N (f^[n] x)) ^ d at hstep
    rw [hstep, ih, ← pow_mul, pow_succ]

lemma sum_Ioi_add {q : ℕ} (g : Fin q → ℝ) :
    ∑ r : Fin q, ∑ s ∈ Finset.Ioi r, (g r + g s) = ((q : ℝ) - 1) * ∑ r : Fin q, g r := by
  have hsplit : ∀ r : Fin q, (∑ s ∈ Finset.Ioi r, g r) + (∑ s ∈ Finset.Iio r, g r) =
      ((q : ℝ) - 1) * g r := by
    intro r
    have hdisj : Disjoint (Finset.Ioi r) (Finset.Iio r) :=
      Finset.disjoint_left.mpr fun s hs1 hs2 => by
        rw [Finset.mem_Ioi] at hs1; rw [Finset.mem_Iio] at hs2; exact lt_asymm hs1 hs2
    have hunion : Finset.Ioi r ∪ Finset.Iio r = Finset.univ.erase r := by
      ext s
      simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.elim (fun h1 => h1.ne') (fun h2 => h2.ne), fun h => (lt_or_gt_of_ne h).symm⟩
    rw [← Finset.sum_union hdisj, hunion, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Fin.pos r).ne'
    rw [Nat.cast_sub hq1, Nat.cast_one]
  have hswap : (∑ r : Fin q, ∑ s ∈ Finset.Ioi r, g s) = ∑ r : Fin q, ∑ s ∈ Finset.Iio r, g r := by
    have h1 : (∑ r : Fin q, ∑ s ∈ Finset.Ioi r, g s) =
        ∑ r : Fin q, ∑ s : Fin q, if r < s then g s else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext s; simp [Finset.mem_Ioi]
    have h2 : (∑ s : Fin q, ∑ r ∈ Finset.Iio s, g s) =
        ∑ s : Fin q, ∑ r : Fin q, if r < s then g s else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext r; simp [Finset.mem_Iio]
    rw [h1, Finset.sum_comm, ← h2]
  simp_rw [Finset.sum_add_distrib]
  rw [hswap, ← Finset.sum_add_distrib]
  calc ∑ r : Fin q, ((∑ s ∈ Finset.Ioi r, g r) + ∑ s ∈ Finset.Iio r, g r)
      = ∑ r : Fin q, ((q : ℝ) - 1) * g r := Finset.sum_congr rfl fun r _ => hsplit r
    _ = ((q : ℝ) - 1) * ∑ r : Fin q, g r := (Finset.mul_sum _ _ _).symm

lemma geom_sum_fin {d : ℕ} (k : ℕ) :
    ((d : ℝ) - 1) * (∑ i : Fin k, (d : ℝ) ^ i.val) = ((d ^ k : ℕ) : ℝ) - 1 := by
  have hrange : (∑ i : Fin k, (d : ℝ) ^ i.val) = ∑ i ∈ Finset.range k, (d : ℝ) ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => (d : ℝ) ^ i) k
  rw [hrange, mul_comm, geom_sum_mul (d : ℝ) k]
  push_cast
  rfl

lemma geom_sum_nat {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (∑ i : Fin k, (d - 1) * d ^ i.val) = d ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d (by omega)
    have h2 : d ^ k ≤ d * d ^ k := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : (d - 1) * d ^ k = d * d ^ k - d ^ k := by
      rw [Nat.sub_mul, one_mul]
    rw [h3, pow_succ']
    omega

/-- Coefficient-matrix evaluation factorization for homogeneous binary polynomials. -/
lemma eval_matrix_eq_projVandermonde_mul {K : Type} [CommRing K] {q : ℕ} (hq : 1 ≤ q)
    (H : Fin q → MvPolynomial (Fin 2) K) (hH : ∀ j, (H j).IsHomogeneous (q - 1))
    (v : Fin q → Fin 2 → K) :
    let C : Matrix (Fin q) (Fin q) K := fun i j =>
      (H j).coeff (Finsupp.single 0 i.val + Finsupp.single 1 (q - 1 - i.val))
    let M0 : Matrix (Fin q) (Fin q) K := fun r j => MvPolynomial.eval (v r) (H j)
    M0 = Matrix.projVandermonde (fun r => v r 0) (fun r => v r 1) * C := by
  intro C M0
  let D : Fin q → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 i.val + Finsupp.single 1 (q - 1 - i.val)
  have hD (i : Fin q) : D i 0 = i.val := by simp [D]
  have hinj : Function.Injective D := by
    intro i j hij
    apply Fin.ext
    rw [← hD i, ← hD j, hij]
  have hs (j : Fin q) : (H j).support ⊆ Finset.univ.image D := by
    intro m hm
    have he : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
      ext c; fin_cases c <;> simp
    have hn : Finsupp.weight (1 : Fin 2 → ℕ) m = q - 1 := hH j (MvPolynomial.mem_support_iff.mp hm)
    have hsum : m 0 + m 1 = q - 1 := by
      change (m.sum fun _ n => n • (1 : ℕ)) = q - 1 at hn
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hn
      simpa using hn
    refine Finset.mem_image.mpr ⟨⟨m 0, by omega⟩, Finset.mem_univ _, ?_⟩
    change Finsupp.single 0 (m 0) + Finsupp.single 1 (q - 1 - m 0) = m
    rw [show q - 1 - m 0 = m 1 by omega]
    exact he.symm
  have hexp (j : Fin q) : H j = ∑ i : Fin q, MvPolynomial.monomial (D i) (C i j) := by
    calc H j
        = ∑ m ∈ (H j).support, MvPolynomial.monomial m ((H j).coeff m) := MvPolynomial.as_sum (H j)
      _ = ∑ m ∈ Finset.univ.image D, MvPolynomial.monomial m ((H j).coeff m) := by
          apply Finset.sum_subset (hs j)
          intro m _ hm
          have hz : (H j).coeff m = 0 := by
            by_contra hne; exact hm (MvPolynomial.mem_support_iff.mpr hne)
          rw [hz, map_zero]
      _ = _ := by rw [Finset.sum_image hinj.injOn]
  ext r j
  change MvPolynomial.eval (v r) (H j) = (Matrix.projVandermonde (fun r => v r 0) (fun r => v r 1) * C) r j
  rw [hexp j, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_monomial, Matrix.projVandermonde_apply,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [D, mul_comm, mul_assoc, Nat.sub_sub, Nat.add_comm]

end
end Conjectures.Erdos.Ms19GoodPlace_aux

theorem Conjectures.Erdos.Ms19GoodPlace : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 2 ≤ d →
    ∀ F : Fin 2 × Fin (d+1) → K,
    let p := fun i : Fin 2 => ∑ j : Fin (d+1), Polynomial.C (F (i,j)) * Polynomial.X ^ j.val
    let R := (Polynomial.sylvester (p 0) (p 1) d d).det
    ∀ w : NumberField.FinitePlace K, (∀ i, w (F i) ≤ 1) → w R = 1 →
    ∀ k : ℕ, 1 ≤ k →
    let q := d ^ k
    let f := fun (v : Fin 2 → K) (i : Fin 2) =>
      ∑ j : Fin (d+1), F (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
    let N := fun v : Fin 2 → K => max (w (v 0)) (w (v 1))
    ∀ v : Fin q → Fin 2 → K,
    let D := fun r s => v r 0 * v s 1 - v r 1 * v s 0
    (∀ r, v r ≠ 0) → (∀ r s, r ≠ s → D r s ≠ 0) →
    ∀ (u : Fin q → Fin k → Fin 2 → K) (a : Fin q ≃ (Fin k → Fin d)),
    (∀ r i, ∃ b : K, b ≠ 0 ∧ u r i = b • (f^[i.val] (v r))) →
    let M : Matrix (Fin q) (Fin q) K := fun r j =>
      ∏ i : Fin k, (u r i 0) ^ (a j i).val * (u r i 1) ^ (d-1-(a j i).val)
    M.det ≠ 0 ∧
    ((d : ℝ)-1) * (∑ r, ∑ i, Real.log (N (u r i))) - Real.log (w M.det) =
      ∑ r : Fin q, ∑ s ∈ Finset.Ioi r, Real.log (N (v r) * N (v s) / w (D r s))
) := by
  classical
  open Conjectures.Erdos.Ms19GoodPlace_aux in
  intro K _ _ d hd F p R w hF hR k hk q f N v D hv_ne hD_ne u a hu M
  have hq_pos : 1 ≤ q := Nat.one_le_pow k d (by omega)
  -- Step 1: Apply Ms19BasisUnit over the valuation subring V to get w(CK.det) = 1
  let V := ValRing w
  let FV : Fin 2 × Fin (d + 1) → V := fun i => ⟨F i, (place_le_one_iff w _).mp (hF i)⟩
  let pV := fun i : Fin 2 => ∑ j : Fin (d + 1), Polynomial.C (FV (i, j)) * Polynomial.X ^ j.val
  let RV := (Polynomial.sylvester (pV 0) (pV 1) d d).det
  have hRV_coe : (RV : K) = R := by
    change V.subtype (R29Natural.disc FV) = R29Natural.disc F
    rw [← R29Natural.disc_map]
    rfl
  have hRV_unit : IsUnit RV := isUnit_of_place_eq_one w RV (by rw [hRV_coe]; exact hR)
  let BV := fun i : Fin 2 => ∑ j : Fin (d + 1),
    MvPolynomial.C (FV (i, j)) * MvPolynomial.X (0 : Fin 2) ^ j.val *
      MvPolynomial.X (1 : Fin 2) ^ (d - j.val)
  let UV : ℕ → Fin 2 → MvPolynomial (Fin 2) V := fun n =>
    Nat.rec (fun c : Fin 2 => MvPolynomial.X c)
      (fun _ prev c => MvPolynomial.bind₁ prev (BV c)) n
  let HV := fun j : Fin q => ∏ i : Fin k,
    (UV i.val 0) ^ (a j i).val * (UV i.val 1) ^ (d - 1 - (a j i).val)
  let CV : Matrix (Fin q) (Fin q) V := fun i j =>
    (HV j).coeff (Finsupp.single 0 i.val + Finsupp.single 1 (q - 1 - i.val))
  have hCV_unit : IsUnit CV.det :=
    Conjectures.Erdos.Ms19BasisUnit V d hd FV hRV_unit k hk a
  -- Map BV, UV, HV, CV from V to K
  let BK := fun i : Fin 2 => ∑ j : Fin (d + 1),
    MvPolynomial.C (F (i, j)) * MvPolynomial.X (0 : Fin 2) ^ j.val *
      MvPolynomial.X (1 : Fin 2) ^ (d - j.val)
  let UK : ℕ → Fin 2 → MvPolynomial (Fin 2) K := fun n =>
    Nat.rec (fun c : Fin 2 => MvPolynomial.X c)
      (fun _ prev c => MvPolynomial.bind₁ prev (BK c)) n
  let HK := fun j : Fin q => ∏ i : Fin k,
    (UK i.val 0) ^ (a j i).val * (UK i.val 1) ^ (d - 1 - (a j i).val)
  let CK : Matrix (Fin q) (Fin q) K := fun i j =>
    (HK j).coeff (Finsupp.single 0 i.val + Finsupp.single 1 (q - 1 - i.val))
  have hmap_B (c : Fin 2) : MvPolynomial.map V.subtype (BV c) = BK c := by
    simp only [BV, BK, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
    rfl
  have hmap_U (n : ℕ) (c : Fin 2) : MvPolynomial.map V.subtype (UV n c) = UK n c := by
    induction n generalizing c with
    | zero => simp [UV, UK]
    | succ n ih =>
      change MvPolynomial.map V.subtype (MvPolynomial.bind₁ (UV n) (BV c)) =
        MvPolynomial.bind₁ (UK n) (BK c)
      rw [← hmap_B c, MvPolynomial.map_bind₁]
      have hfun : (fun b => MvPolynomial.map V.subtype (UV n b)) = UK n := funext ih
      rw [hfun]
  have hmap_H (j : Fin q) : MvPolynomial.map V.subtype (HV j) = HK j := by
    simp only [HV, HK, map_prod, map_mul, map_pow, hmap_U]
  have hCK_eq : CV.map V.subtype = CK := by
    ext i j
    change V.subtype ((HV j).coeff _) = (HK j).coeff _
    rw [← MvPolynomial.coeff_map, hmap_H]
  have hdet_coe : V.subtype CV.det = CK.det := by
    rw [← hCK_eq, RingHom.map_det]
    rfl
  have hwCK : w CK.det = 1 := by
    rw [← hdet_coe]
    exact place_eq_one_of_isUnit w CV.det hCV_unit
  have hCK_ne : CK.det ≠ 0 := by
    intro h0; rw [h0, map_zero] at hwCK; norm_num at hwCK
  -- Step 2: Homogeneity and evaluation of UK and HK
  have hUK_hom (n : ℕ) (c : Fin 2) : (UK n c).IsHomogeneous (d ^ n) := by
    induction n generalizing c with
    | zero =>
      simpa [UK] using MvPolynomial.isHomogeneous_X K c
    | succ n ih =>
      change (MvPolynomial.bind₁ (UK n) (BK c)).IsHomogeneous (d ^ (n + 1))
      have hbind : MvPolynomial.bind₁ (UK n) (BK c) =
          ∑ j : Fin (d + 1), MvPolynomial.C (F (c, j)) * (UK n 0) ^ j.val * (UK n 1) ^ (d - j.val) := by
        simp [BK]
      rw [hbind]
      apply MvPolynomial.IsHomogeneous.sum
      intro j _
      have h1 : (MvPolynomial.C (F (c, j)) : MvPolynomial (Fin 2) K).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C _ _
      have h2 : ((UK n 0) ^ j.val).IsHomogeneous (d ^ n * j.val) := (ih 0).pow j.val
      have h3 : ((UK n 1) ^ (d - j.val)).IsHomogeneous (d ^ n * (d - j.val)) := (ih 1).pow (d - j.val)
      have hdeg : 0 + d ^ n * j.val + d ^ n * (d - j.val) = d ^ (n + 1) := by
        rw [zero_add, ← mul_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt), pow_succ]
      rw [← hdeg]
      exact (h1.mul h2).mul h3
  have hHK_hom (j : Fin q) : (HK j).IsHomogeneous (q - 1) := by
    have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin k => (UK i.val 0) ^ (a j i).val * (UK i.val 1) ^ (d - 1 - (a j i).val))
      (fun i : Fin k => (d - 1) * d ^ i.val)
      (fun i _ => by
        have h1 : ((UK i.val 0) ^ (a j i).val).IsHomogeneous (d ^ i.val * (a j i).val) :=
          (hUK_hom i.val 0).pow _
        have h2 : ((UK i.val 1) ^ (d - 1 - (a j i).val)).IsHomogeneous (d ^ i.val * (d - 1 - (a j i).val)) :=
          (hUK_hom i.val 1).pow _
        have hdeg : d ^ i.val * (a j i).val + d ^ i.val * (d - 1 - (a j i).val) = (d - 1) * d ^ i.val := by
          rw [← mul_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (a j i).isLt), mul_comm]
        rw [← hdeg]
        exact h1.mul h2)
    simpa only [HK, geom_sum_nat (show 1 ≤ d by omega) k] using hprod
  have hUK_eval (n : ℕ) (x : Fin 2 → K) (c : Fin 2) :
      MvPolynomial.eval x (UK n c) = (f^[n] x) c := by
    induction n generalizing c with
    | zero => simp [UK]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change MvPolynomial.eval x (MvPolynomial.bind₁ (UK n) (BK c)) = f (f^[n] x) c
      have hbind : MvPolynomial.bind₁ (UK n) (BK c) =
          ∑ j : Fin (d + 1), MvPolynomial.C (F (c, j)) * (UK n 0) ^ j.val * (UK n 1) ^ (d - j.val) := by
        simp [BK]
      rw [hbind]
      simp only [f, map_sum, map_mul, map_pow, MvPolynomial.eval_C, ih]
  -- Step 3: Evaluate unscaled matrix M0 via projVandermonde * CK
  let M0 : Matrix (Fin q) (Fin q) K := fun r j => MvPolynomial.eval (v r) (HK j)
  have hM0_entry (r j : Fin q) :
      M0 r j = ∏ i : Fin k, ((f^[i.val] (v r)) 0) ^ (a j i).val *
        ((f^[i.val] (v r)) 1) ^ (d - 1 - (a j i).val) := by
    simp only [M0, HK, map_prod, map_mul, map_pow, hUK_eval]
  have hM0_fac : M0 = Matrix.projVandermonde (fun r => v r 0) (fun r => v r 1) * CK :=
    eval_matrix_eq_projVandermonde_mul hq_pos HK hHK_hom v
  have hV_det : (Matrix.projVandermonde (fun r => v r 0) (fun r => v r 1)).det =
      ∏ r : Fin q, ∏ s ∈ Finset.Ioi r, -(D r s) := by
    rw [Matrix.det_projVandermonde]
    refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => ?_
    dsimp only [D]; ring
  have hV_ne : (Matrix.projVandermonde (fun r => v r 0) (fun r => v r 1)).det ≠ 0 := by
    rw [hV_det]
    refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    rw [Finset.mem_Ioi] at hs
    exact neg_ne_zero.mpr (hD_ne r s hs.ne)
  have hM0_det : M0.det = (Matrix.projVandermonde (fun r => v r 0) (fun r => v r 1)).det * CK.det := by
    rw [hM0_fac, Matrix.det_mul]
  have hM0_ne : M0.det ≠ 0 := by rw [hM0_det]; exact mul_ne_zero hV_ne hCK_ne
  have hwM0 : w M0.det = ∏ r : Fin q, ∏ s ∈ Finset.Ioi r, w (D r s) := by
    rw [hM0_det, map_mul, hwCK, mul_one, hV_det, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun s _ => map_neg_eq_map w (D r s)
  -- Step 4: Express M = diagonal scale * M0 using rescalings b r i
  choose b hb_ne hu_eq using hu
  let scale : Fin q → K := fun r => ∏ i : Fin k, (b r i) ^ (d - 1)
  have hscale_ne (r : Fin q) : scale r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb_ne r i)
  have hM_fac : M = Matrix.diagonal scale * M0 := by
    ext r j
    rw [Matrix.diagonal_mul, hM0_entry]
    change (∏ i : Fin k, (u r i 0) ^ (a j i).val * (u r i 1) ^ (d - 1 - (a j i).val)) =
      (∏ i : Fin k, (b r i) ^ (d - 1)) *
      (∏ i : Fin k, ((f^[i.val] (v r)) 0) ^ (a j i).val * ((f^[i.val] (v r)) 1) ^ (d - 1 - (a j i).val))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hu_eq r i]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hdeg : (a j i).val + (d - 1 - (a j i).val) = d - 1 :=
      Nat.add_sub_of_le (Nat.le_sub_one_of_lt (a j i).isLt)
    calc (b r i) ^ (a j i).val * ((f^[i.val] (v r)) 0) ^ (a j i).val *
          ((b r i) ^ (d - 1 - (a j i).val) * ((f^[i.val] (v r)) 1) ^ (d - 1 - (a j i).val))
        = ((b r i) ^ (a j i).val * (b r i) ^ (d - 1 - (a j i).val)) *
          (((f^[i.val] (v r)) 0) ^ (a j i).val * ((f^[i.val] (v r)) 1) ^ (d - 1 - (a j i).val)) := by ring
      _ = (b r i) ^ (d - 1) *
          (((f^[i.val] (v r)) 0) ^ (a j i).val * ((f^[i.val] (v r)) 1) ^ (d - 1 - (a j i).val)) := by
          rw [← pow_add, hdeg]
  have hM_det : M.det = (∏ r : Fin q, scale r) * M0.det := by
    rw [hM_fac, Matrix.det_mul, Matrix.det_diagonal]
  have hM_ne : M.det ≠ 0 := by
    rw [hM_det]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => hscale_ne r) hM0_ne
  refine ⟨hM_ne, ?_⟩
  -- Step 5: Exact logarithmic identity
  have hNv_pos (r : Fin q) : 0 < N (v r) := by
    have hne : v r 0 ≠ 0 ∨ v r 1 ≠ 0 := by
      by_contra h; push Not at h; apply hv_ne r; ext c; fin_cases c
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · exact (NumberField.FinitePlace.pos_iff.mpr h0).trans_le (le_max_left _ _)
    · exact (NumberField.FinitePlace.pos_iff.mpr h1).trans_le (le_max_right _ _)
  have hwb_pos (r : Fin q) (i : Fin k) : 0 < w (b r i) :=
    NumberField.FinitePlace.pos_iff.mpr (hb_ne r i)
  have hwD_pos (r : Fin q) (s : Fin q) (hs : s ∈ Finset.Ioi r) : 0 < w (D r s) :=
    NumberField.FinitePlace.pos_iff.mpr (hD_ne r s (Finset.mem_Ioi.mp hs).ne)
  have hNu (r : Fin q) (i : Fin k) :
      Real.log (N (u r i)) = Real.log (w (b r i)) + ((d : ℝ) ^ i.val) * Real.log (N (v r)) := by
    have h1 : N (u r i) = w (b r i) * N (f^[i.val] (v r)) := by
      dsimp only [N]
      rw [hu_eq r i]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [← mul_max_of_nonneg _ _ (apply_nonneg w _)]
    have hiter := good_place_norm_iter hd F w hF hR i.val (v r)
    change N (f^[i.val] (v r)) = (N (v r)) ^ (d ^ i.val) at hiter
    rw [h1, hiter]
    rw [Real.log_mul (hwb_pos r i).ne' (pow_pos (hNv_pos r) _).ne', Real.log_pow]
    push_cast
    rfl
  have hlog_lhs : ((d : ℝ) - 1) * (∑ r : Fin q, ∑ i : Fin k, Real.log (N (u r i))) =
      ((d : ℝ) - 1) * (∑ r : Fin q, ∑ i : Fin k, Real.log (w (b r i))) +
      ((q : ℝ) - 1) * (∑ r : Fin q, Real.log (N (v r))) := by
    simp_rw [hNu, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add]
    congr 1
    rw [← Finset.mul_sum, ← mul_assoc, geom_sum_fin k]
  have hlog_det : Real.log (w M.det) =
      ((d : ℝ) - 1) * (∑ r : Fin q, ∑ i : Fin k, Real.log (w (b r i))) +
      ∑ r : Fin q, ∑ s ∈ Finset.Ioi r, Real.log (w (D r s)) := by
    have hprod_scale_pos : 0 < w (∏ r : Fin q, scale r) :=
      NumberField.FinitePlace.pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => hscale_ne r)
    have hM0_pos : 0 < w M0.det := NumberField.FinitePlace.pos_iff.mpr hM0_ne
    rw [hM_det, map_mul, Real.log_mul hprod_scale_pos.ne' hM0_pos.ne']
    congr 1
    · rw [map_prod, Real.log_prod (fun r _ => (NumberField.FinitePlace.pos_iff.mpr (hscale_ne r)).ne')]
      have hscale_log (r : Fin q) :
          Real.log (w (scale r)) = ((d : ℝ) - 1) * ∑ i : Fin k, Real.log (w (b r i)) := by
        dsimp only [scale]
        rw [map_prod]
        simp_rw [map_pow]
        rw [Real.log_prod (fun i _ => (pow_pos (hwb_pos r i) _).ne'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_pow, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      simp_rw [hscale_log, ← Finset.mul_sum]
    · rw [hwM0, Real.log_prod (fun r _ => (Finset.prod_pos fun s hs => hwD_pos r s hs).ne')]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Real.log_prod (fun s hs => (hwD_pos r s hs).ne')
  rw [hlog_lhs, hlog_det, ← sum_Ioi_add (fun r => Real.log (N (v r)))]
  have hsub :
      (((d : ℝ) - 1) * ∑ r : Fin q, ∑ i : Fin k, Real.log (w (b r i)) +
        ∑ r : Fin q, ∑ s ∈ Finset.Ioi r, (Real.log (N (v r)) + Real.log (N (v s)))) -
      (((d : ℝ) - 1) * ∑ r : Fin q, ∑ i : Fin k, Real.log (w (b r i)) +
        ∑ r : Fin q, ∑ s ∈ Finset.Ioi r, Real.log (w (D r s))) =
      ∑ r : Fin q, ∑ s ∈ Finset.Ioi r, (Real.log (N (v r)) + Real.log (N (v s)) - Real.log (w (D r s))) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsub]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s hs => ?_
  rw [Real.log_div (mul_pos (hNv_pos r) (hNv_pos s)).ne' (hwD_pos r s hs).ne',
    Real.log_mul (hNv_pos r).ne' (hNv_pos s).ne']
