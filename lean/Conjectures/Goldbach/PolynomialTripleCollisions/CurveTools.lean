import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourModels
import Conjectures.Goldbach.PolynomialTripleCollisions.Columns
import Conjectures.Goldbach.PolynomialTripleCollisions.Surface

-- BLJacElliptic
section
namespace BLJacElliptic

variable {K : Type*} [Field K] [Algebra ℚ K]
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (ht : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ K a) = 1)

def slope (a x : K) := 3 * x ^ 2 + a
def discr (a b : K) := 4 * a ^ 3 + 27 * b ^ 2
def cert (D : Derivation ℚ K K) (a b x y : K) := discr a b * (D x / y) ^ 12

theorem dSlope (D : Derivation ℚ K K) (a x : K) (ha : D a = 0) :
    D (slope a x) = 6 * x * D x := by
  have h3 : D 3 = 0 := by simpa using D.map_natCast 3
  rw [slope, map_add, ha, D.leibniz, h3, D.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

theorem dCurve (D : Derivation ℚ K K) (a b x y : K)
    (ha : D a = 0) (hb : D b = 0) (he : y ^ 2 = x ^ 3 + a * x + b) :
    2 * y * D y = slope a x * D x := by
  have h := congrArg D he
  simp only [D.leibniz_pow, D.leibniz, map_add, smul_eq_mul, nsmul_eq_mul, ha, hb] at h
  norm_num at h
  unfold slope
  linear_combination h

theorem cert_ne_zero (D : Derivation ℚ K K) (a b x y : K)
    (hd : discr a b ≠ 0) (hy : y ≠ 0) (hn : D x ≠ 0) :
    cert D a b x y ≠ 0 :=
  mul_ne_zero hd (pow_ne_zero _ (div_ne_zero hn hy))

include ht in
theorem nat (n : ℕ) (hn : n ≠ 0) : v (n : K) = 1 := by
  simpa using ht (n:ℚ) (by exact_mod_cast hn)

omit [Algebra ℚ K] in
include hv in
theorem diff_bound {x y : K} {r : ℝ} (hx : v x ≤ r) (hy : v y ≤ r) :
    v (x-y) ≤ r := by
  rw [sub_eq_add_neg]
  exact (hv _ _).trans (sup_le hx ((v.map_neg _).le.trans hy))

include hv ht

theorem global_bound (D : Derivation ℚ K K) (a b x y : K)
    (ha : D a = 0) (hb : D b = 0) (he : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) (hs : slope a x ≠ 0)
    (R : ℝ) (hR : 0 ≤ R) (hD : ∀ w, v (D w) ≤ R * v w) :
    v (cert D a b x y) ≤ R ^ 12 := by
  let U := v (D x / y)
  have hu : 0 ≤ U := v.nonneg _
  have hx₀ := v.nonneg x
  have hy₀ := v.pos hy
  have hs₀ := v.pos hs
  have uy : U * v y = v (D x) := by
    unfold U
    rw [← map_mul, div_mul_cancel₀ _ hy]
  have h2 : v 2 = 1 := by simpa using nat v ht 2 (by decide)
  have h3 : v 3 = 1 := by simpa using nat v ht 3 (by decide)
  have h4 : v 4 = 1 := by simpa using nat v ht 4 (by decide)
  have h6 : v 6 = 1 := by simpa using nat v ht 6 (by decide)
  have h27 : v 27 = 1 := by simpa using nat v ht 27 (by decide)
  have us : U * v (slope a x) ≤ R * v y := by
    apply le_of_mul_le_mul_right _ hy₀
    have h := congrArg v (dCurve D a b x y ha hb he)
    simp only [map_mul, h2, one_mul, ← uy] at h
    calc
      _ = v (slope a x) * (U * v y) := by ring
      _ = v y * v (D y) := h.symm
      _ ≤ _ := by rw [mul_comm (R * v y)]; exact mul_le_mul_of_nonneg_left (hD y) hy₀.le
  have uxy : U * v x * v y ≤ R * v (slope a x) := by
    have h := hD (slope a x)
    rw [dSlope D a x ha, map_mul, map_mul, h6, one_mul, ← uy] at h
    exact le_trans (le_of_eq (by ring)) h
  have ux : U ^ 2 * v x ≤ R ^ 2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hy₀ hs₀)
    calc
      _ = U * v x * v y * (U * v (slope a x)) := by ring
      _ ≤ R * v (slope a x) * (R * v y) :=
         mul_le_mul uxy us (mul_nonneg hu hs₀.le) (mul_nonneg hR hs₀.le)
      _ = _ := by ring
  have uy' : U ^ 3 * v y ≤ R ^ 3 := by
    calc
      _ = U ^ 2 * (U * v y) := by ring
      _ ≤ U ^ 2 * (R * v x) := by rw [uy]; exact mul_le_mul_of_nonneg_left (hD _) (sq_nonneg _)
      _ = R * (U ^ 2 * v x) := by ring
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_left ux hR
      _ = _ := by ring
  have us' : U ^ 4 * v (slope a x) ≤ R ^ 4 := by
    calc
      _ = U ^ 3 * (U * v (slope a x)) := by ring
      _ ≤ U ^ 3 * (R * v y) := mul_le_mul_of_nonneg_left us (by positivity)
      _ = R * (U ^ 3 * v y) := by ring
      _ ≤ R * R ^ 3 := mul_le_mul_of_nonneg_left uy' hR
      _ = _ := by ring
  have ua : U ^ 4 * v a ≤ R ^ 4 := by
    have h : v a ≤ max (v (slope a x)) (v x ^ 2) := by
      have h' := hv (slope a x) (-(3 * x ^ 2))
      rw [show slope a x + -(3 * x ^ 2) = a by unfold slope; ring, v.map_neg,
        map_mul, h3, one_mul, map_pow] at h'
      exact h'
    apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ U ^ 4 by positivity))
    rw [mul_max_of_nonneg _ _ (by positivity)]
    refine max_le us' ?_
    calc
      _ = (U ^ 2 * v x) ^ 2 := by ring
      _ ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ux _
      _ = _ := by ring
  have ub : U ^ 6 * v b ≤ R ^ 6 := by
    have h : v b ≤ max (v y ^ 2) (max (v x ^ 3) (v a * v x)) := by
      have h' := hv (y ^ 2) (-(x ^ 3 + a * x))
      rw [show y ^ 2 + -(x ^ 3 + a * x) = b by rw [he]; ring, v.map_neg, map_pow] at h'
      have h'' := hv (x ^ 3) (a * x)
      rw [map_pow, map_mul] at h''
      exact h'.trans (max_le_max le_rfl h'')
    apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ U ^ 6 by positivity))
    rw [mul_max_of_nonneg _ _ (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ (max_le ?_ ?_)
    · calc
        _ = (U ^ 3 * v y) ^ 2 := by ring
        _ ≤ (R ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) uy' _
        _ = _ := by ring
    · calc
        _ = (U ^ 2 * v x) ^ 3 := by ring
        _ ≤ (R ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) ux _
        _ = _ := by ring
    · calc
        _ = U ^ 4 * v a * (U ^ 2 * v x) := by ring
        _ ≤ R ^ 4 * R ^ 2 := mul_le_mul ua ux (by positivity) (by positivity)
        _ = _ := by ring
  have h := hv (4 * a ^ 3) (27 * b ^ 2)
  rw [map_mul, map_mul, h4, h27, one_mul, one_mul, map_pow, map_pow] at h
  rw [cert, map_mul, map_pow, mul_comm, discr]
  apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ U ^ 12 by positivity))
  rw [show ∀ a b : ℝ, a ⊔ b = max a b from fun _ _ => rfl, mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ?_ ?_
  · have hv₀ := v.nonneg a
    calc
      _ = (U ^ 4 * v a) ^ 3 := by ring
      _ ≤ (R ^ 4) ^ 3 := pow_le_pow_left₀ (by positivity) ua _
      _ = _ := by ring
  · have hv₀ := v.nonneg b
    calc
      _ = (U ^ 6 * v b) ^ 2 := by ring
      _ ≤ (R ^ 6) ^ 2 := pow_le_pow_left₀ (by positivity) ub _
      _ = _ := by ring

omit hv ht in
theorem dRatio (D : Derivation ℚ K K) (a b x y : K)
    (ha : D a = 0) (hb : D b = 0) (he : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) :
    2 * y ^ 2 * D (x/y) = D x / y * (-(x ^ 3) + a*x + 2*b) := by
  have d := dCurve D a b x y ha hb he
  unfold slope at d
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  linear_combination -x * d + 2 * D x * he

omit ht in
theorem on_ball (D : Derivation ℚ K K) (R : ℝ)
    (hD : ∀ w, v w = 1 → v (D w) ≤ R) (x : K) (hx : v x ≤ 1) : v (D x) ≤ R := by
  obtain ⟨u,hu,he,-⟩ := BLJacSurface.unit_representative v hv D D x hx
  rw [← he]
  exact hD u hu

theorem smooth (a b x y : K) (he : y ^ 2 = x ^ 3 + a*x + b)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hd : v (discr a b) = 1)
    (hx : v x ≤ 1) : v y ≤ 1 ∧ (v y = 1 ∨ v (slope a x) = 1) := by
  have h2 : v 2 = 1 := by simpa using nat v ht 2 (by decide)
  have h3 : v 3 = 1 := by simpa using nat v ht 3 (by decide)
  have h4 : v 4 = 1 := by simpa using nat v ht 4 (by decide)
  have h27 : v 27 = 1 := by simpa using nat v ht 27 (by decide)
  have hxx : v (3*x^2) ≤ 1 := by
    rw [map_mul, h3, one_mul, map_pow]
    exact pow_le_one₀ (v.nonneg x) hx
  have hs : v (slope a x) ≤ 1 := (hv _ _).trans (sup_le hxx ha)
  have hy : v (y^2) ≤ 1 := by
    rw [he]
    refine (hv _ _).trans (sup_le ((hv _ _).trans (sup_le ?_ ?_)) hb)
    · rw [map_pow]
      exact pow_le_one₀ (v.nonneg x) hx
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.nonneg x) ha).trans hx
  have hy₀ : v y ≤ 1 := by
    rw [map_pow] at hy
    exact (pow_le_one_iff_of_nonneg (v.nonneg y) (show 2 ≠ (0:ℕ) by decide)).mp hy
  refine ⟨hy₀, ?_⟩
  rcases hy₀.eq_or_lt with h | hy'
  · exact Or.inl h
  right
  refine hs.eq_of_not_lt ?_
  intro hs'
  have id : discr a b = slope a x ^ 2 * (3*x^2+4*a) + 27*y^2*(2*b-y^2) := by
    have hh : b = y^2-(x^3+a*x) := by rw [he]; ring
    unfold discr slope
    rw [hh]
    ring
  have h₁ : v (3*x^2+4*a) ≤ 1 := by
    refine (hv _ _).trans (sup_le hxx ?_)
    rwa [map_mul,h4,one_mul]
  have h₂ : v (2*b-y^2) ≤ 1 := by
    refine diff_bound v hv ?_ hy
    rwa [map_mul,h2,one_mul]
  rw [id] at hd
  have hlt : v (slope a x ^ 2 * (3*x^2+4*a) + 27*y^2*(2*b-y^2)) < 1 := by
    refine (hv _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) h₁).trans_lt
        (pow_lt_one₀ (v.nonneg _) hs' (by decide))
    · rw [map_mul, map_mul, h27, one_mul, map_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) h₂).trans_lt
        (pow_lt_one₀ (v.nonneg _) hy' (by decide))
  exact hlt.ne hd

theorem unit_bound (D : Derivation ℚ K K) (a b x y : K)
    (ha : D a = 0) (hb : D b = 0) (he : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) (ha₀ : v a ≤ 1) (hb₀ : v b ≤ 1) (hd : v (discr a b) = 1)
    (R : ℝ) (hD : ∀ w, v w = 1 → v (D w) ≤ R) :
    v (cert D a b x y) ≤ R ^ 12 := by
  rw [cert, map_mul, hd, one_mul, map_pow]
  refine pow_le_pow_left₀ (v.nonneg _) ?_ _
  have h2 : v 2 = 1 := by simpa using nat v ht 2 (by decide)
  rcases le_or_gt (v x) 1 with hx | hx
  · obtain ⟨hy',hyu | hs⟩ := smooth v hv ht a b x y he ha₀ hb₀ hd hx
    · rw [map_div₀, hyu, div_one]
      exact on_ball v hv D R hD _ hx
    · have h := congrArg v (dCurve D a b x y ha hb he)
      simp only [map_mul, h2, hs, one_mul] at h
      rw [map_div₀, ← h, mul_div_cancel_left₀ _ (v.pos hy).ne']
      exact on_ball v hv D R hD _ hy'
  · have hx' : v (a*x) < v (x^3) := by
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left (v.nonneg x) ha₀).trans_lt
        (by simpa using pow_lt_pow_right₀ hx (show 1 < (3:ℕ) by decide))
    have hb' : v b < v (x^3) := by
      rw [map_pow]
      exact hb₀.trans_lt (one_lt_pow₀ hx (by decide))
    have hy' : v y ^ 2 = v (x^3) := by
      rw [← map_pow, he, add_assoc]
      exact hv.add_eq_left_of_lt v.map_neg ((hv _ _).trans_lt (max_lt hx' hb'))
    have hnum : v (-(x^3) + a*x + 2*b) = v (x^3) := by
      rw [add_assoc, hv.add_eq_left_of_lt v.map_neg, v.map_neg]
      rw [v.map_neg]
      refine (hv _ _).trans_lt (max_lt hx' ?_)
      rwa [map_mul,h2,one_mul]
    have hxy : v (x/y) ≤ 1 := by
      rw [map_div₀, div_le_one (v.pos hy)]
      apply le_of_pow_le_pow_left₀ (show 2 ≠ (0:ℕ) by decide) (v.nonneg _)
      rw [hy', map_pow]
      exact pow_le_pow_right₀ hx.le (by decide)
    have h := congrArg v (dRatio D a b x y ha hb he hy)
    rw [map_mul, map_mul, h2, one_mul, map_pow, map_mul, hnum, ←hy', mul_comm] at h
    rw [← mul_right_cancel₀ (pow_ne_zero 2 (v.pos hy).ne') h]
    exact on_ball v hv D R hD _ hxy

end BLJacElliptic
end

-- BLJacWronskian
section
namespace BLJacWronskian
open Finset
noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K]

def iterate (D : Derivation ℚ K K) : ℕ → K → K
  | 0 => id
  | n + 1 => fun x => D (iterate D n x)

def coeff (B : Derivation ℚ K K) (g u : K) : ℕ → ℕ → K
  | 0 => fun j => if j = 0 then u else 0
  | n+1 => fun j => B (coeff B g u n j) +
      if j = 0 then 0 else g * coeff B g u n (j-1)

theorem coeff_above (B : Derivation ℚ K K) (g u : K) {n j : ℕ} (h : n < j) :
    coeff B g u n j = 0 := by
  induction n generalizing j with
  | zero => simp [coeff, Nat.ne_of_gt h]
  | succ n ih =>
    simp only [coeff, ite_eq_right (by omega : j ≠ 0),
      ih (by omega : n < j), ih (by omega : n < j-1), map_zero, mul_zero, add_zero]

theorem coeff_diag (B : Derivation ℚ K K) (g u : K) (n : ℕ) :
    coeff B g u n n = u * g ^ n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    simp only [coeff, ite_eq_right (Nat.succ_ne_zero n),
      coeff_above B g u (Nat.lt_succ_self n), map_zero, Nat.add_sub_cancel, ih, pow_succ]
    ring

theorem iterate_change (D B : Derivation ℚ K K) (g u : K) (hB : ∀ z, B z = g * D z)
    (n : ℕ) (x : K) :
    iterate B n (u*x) = ∑ i ∈ range (n+1), coeff B g u n i * iterate D i x := by
  induction n with
  | zero => simp [iterate, coeff]
  | succ n ih =>
    simp only [iterate, ih, map_sum]
    simp only [B.leibniz, smul_eq_mul, coeff, add_mul, sum_add_distrib]
    rw [add_comm (∑ i ∈ range (n+1), coeff B g u n i * B (iterate D i x))]
    congr 1
    · rw [sum_range_succ _ (n+1), coeff_above B g u (Nat.lt_succ_self n)]
      simp [mul_comm]
    · rw [sum_range_succ' _ (n+1)]
      simp only [ite_true, zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      simp only [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, iterate, hB]
      ring

variable {a : ℕ}

def wr (D : Derivation ℚ K K) (f : Fin a → K) :=
  (Matrix.of fun i j : Fin a => iterate D i.val (f j)).det

def weight (a q : ℕ) := a*q + a*(a-1)/2

theorem prod_powers {R : Type*} [CommMonoid R] (u g : R) (a : ℕ) :
    (∏ i : Fin a, u * g ^ i.val) = u ^ a * g ^ (a*(a-1)/2) := by
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]

theorem change (D B : Derivation ℚ K K) (g u : K) (hB : ∀ z, B z = g * D z)
    (f : Fin a → K) :
    wr B (fun j => u * f j) = u ^ a * g ^ (a*(a-1)/2) * wr D f := by
  let C := Matrix.of fun i j : Fin a => coeff B g u i.val j.val
  have hC : C.det = u ^ a * g ^ (a*(a-1)/2) := by
    rw [C.det_of_isLowerTriangular]
    · simp only [C, Matrix.of_apply, coeff_diag]
      exact prod_powers u g a
    · intro i j h
      exact coeff_above B g u (show i.val < j.val from h)
  unfold wr
  rw [←hC, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, C]
  rw [iterate_change D B g u hB,
    Fin.sum_univ_eq_sum_range (fun k => coeff B g u i.val k * iterate D k (f j))]
  apply sum_subset (range_mono i.isLt)
  intro k _ hk
  rw [mem_range, not_lt] at hk
  rw [coeff_above B g u (show i.val < k by omega), zero_mul]

theorem canonical_change (D B : Derivation ℚ K K) (g : K) (hB : ∀ z, B z = g * D z)
    (q : ℕ) (f : Fin a → K) :
    wr B (fun j => g ^ q * f j) = g ^ (weight a q) * wr D f := by
  rw [change D B g _ hB, weight, ← pow_mul, Nat.mul_comm q a, pow_add]

variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

theorem iterate_bound (D : Derivation ℚ K K) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ z, v (D z) ≤ R * v z) (n : ℕ) (x : K) :
    v (iterate D n x) ≤ v x * R ^ n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate, pow_succ', ← mul_assoc, mul_comm (v x) R, mul_assoc]
    exact (hD _).trans (mul_le_mul_of_nonneg_left ih hR)

omit [Algebra ℚ K] in
include hv in
theorem det_bound (M : Matrix (Fin a) (Fin a) K) (U : Fin a → ℝ)
    (hM : ∀ i j, v (M i j) ≤ U i) : v M.det ≤ ∏ i, U i := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (hv.apply_sum_le_sup univ_nonempty).trans ?_
  apply sup'_le
  intro σ _
  rw [v.map_units_int_smul, map_prod]
  exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => hM i (σ i))

include hv in
theorem global_bound (D : Derivation ℚ K K) (R : ℝ) (hR : 0 ≤ R)
    (hD : ∀ z, v (D z) ≤ R * v z) (q : ℕ) (f : Fin a → K)
    (C : ℝ) (hf : ∀ j, v (f j) ≤ R ^ q * C) :
    v (wr D f) ≤ R ^ (weight a q) * C ^ a := by
  unfold wr
  apply le_trans (det_bound v hv _ (fun i => (R ^ q * C) * R ^ i.val)
    (fun i j => (iterate_bound v D R hR hD i.val (f j)).trans
      (mul_le_mul_of_nonneg_right (hf _) (pow_nonneg hR _))))
  rw [prod_powers, mul_pow, ← pow_mul, Nat.mul_comm q a, weight, pow_add]
  exact le_of_eq (by ring)

include hv in
theorem unit_bound (D B : Derivation ℚ K K) (g : K) (hB : ∀ z, B z = g * D z)
    (q : ℕ) (f : Fin a → K) (R : ℝ)
    (hg : v g ≤ R) (hreg : ∀ z, v z ≤ 1 → v (D z) ≤ 1) (hf : ∀ j, v (f j) ≤ 1) :
    v (wr B (fun j => g ^ q * f j)) ≤ R ^ (weight a q) := by
  have hb (n : ℕ) (j : Fin a) : v (iterate D n (f j)) ≤ 1 := by
    induction n with
    | zero => exact hf j
    | succ n ih => exact hreg _ ih
  have hw : v (wr D f) ≤ 1 := by
    simpa [wr] using det_bound v hv (Matrix.of fun i j : Fin a => iterate D i.val (f j))
      (fun _ => 1) (fun i j => hb i.val j)
  rw [canonical_change D B g hB, map_mul, map_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (v.nonneg _) _) hw).trans
    (pow_le_pow_left₀ (v.nonneg _) hg _)

end
end BLJacWronskian
end

-- BLJacJets
section
namespace BLJacWronskian
open Finset
noncomputable section
variable {L K : Type*} [Field L] [Field K] [Algebra L K] [Algebra ℚ K] {a : ℕ}

theorem wr_update (D : Derivation ℚ K K) (f : Fin a → K) (j : Fin a) (x : K) :
    wr D (Function.update f j x) =
      ((Matrix.of fun i k : Fin a => iterate D i.val (f k)).updateCol j
        (fun i => iterate D i.val x)).det := by
  unfold wr
  apply congrArg Matrix.det
  ext i k
  by_cases h : k = j
  · simp [h]
  · simp [h]

theorem wr_add (D : Derivation ℚ K K) (f : Fin a → K) (j : Fin a) (x y : K) :
    wr D (Function.update f j (x+y)) =
      wr D (Function.update f j x) + wr D (Function.update f j y) := by
  have hi (n : ℕ) : iterate D n (x+y) = iterate D n x + iterate D n y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate, ih, map_add]
  rw [wr_update, wr_update, wr_update, ← Matrix.det_updateCol_add]
  refine congrArg (fun c => ((Matrix.of fun i k : Fin a => iterate D i.val (f k)).updateCol j c).det) ?_
  exact funext fun i => hi i.val

theorem wr_smul (D : Derivation ℚ K K) (hL : ∀ c : L, D (algebraMap L K c) = 0)
    (f : Fin a → K) (j : Fin a) (c : L) (x : K) :
    wr D (Function.update f j (c • x)) = c • wr D (Function.update f j x) := by
  have hi (n : ℕ) :
      iterate D n (c • x) = algebraMap L K c * iterate D n x := by
    induction n with
    | zero => exact Algebra.smul_def c x
    | succ n ih =>
      simp only [iterate, ih, D.leibniz, hL, smul_eq_mul, mul_zero, add_zero]
  rw [wr_update, wr_update, Algebra.smul_def c (Matrix.det _), ← Matrix.det_updateCol_smul]
  refine congrArg (fun b => ((Matrix.of fun i k : Fin a => iterate D i.val (f k)).updateCol j b).det) ?_
  exact funext fun i => hi i.val

theorem wr_span (D : Derivation ℚ K K) (hL : ∀ c : L, D (algebraMap L K c) = 0)
    (S : Set K) (W : Submodule L K) (hW : ∀ f : Fin a → K, (∀ j, f j ∈ S) → wr D f ∈ W)
    (f : Fin a → K) (hf : ∀ j, f j ∈ Submodule.span L S) : wr D f ∈ W := by
  suffices hs : ∀ t : Finset (Fin a), ∀ g : Fin a → K,
      (∀ j ∈ t, g j ∈ Submodule.span L S) → (∀ j ∉ t, g j ∈ S) → wr D g ∈ W by
    exact hs univ f (fun j _ => hf j) (by simp)
  intro t
  induction t using Finset.induction with
  | empty => exact fun g _ h => hW g (by simpa using h)
  | @insert i t hit ih =>
    intro g hg he
    have step (x : K) (hx : x ∈ Submodule.span L S) :
        wr D (Function.update g i x) ∈ W := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        apply ih
        · intro j hj
          have ne : j ≠ i := by rintro rfl; contradiction
          rw [Function.update_of_ne ne]
          exact hg j (mem_insert_of_mem hj)
        · intro j hj
          by_cases h : j = i
          · simpa [h]
          rw [Function.update_of_ne h]
          exact he _ (by simp [h,hj])
      | zero =>
        have h := wr_add D g i 0 0
        rw [zero_add] at h
        have hz := add_left_cancel (show wr D (Function.update g i 0) + wr D (Function.update g i 0) =
            wr D (Function.update g i 0) + 0 by rw [add_zero]; exact h.symm)
        rw [hz]
        exact W.zero_mem
      | add x y _ _ ihx ihy =>
        rw [wr_add]
        exact W.add_mem ihx ihy
      | smul c x _ ihx =>
        rw [wr_smul D hL]
        exact W.smul_mem c ihx
    simpa using step (g i) (hg i (mem_insert_self ..))

variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
omit [Algebra ℚ K] in
include hv in
theorem det_unit (M : Matrix (Fin a) (Fin a) K)
    (hd : ∀ i, v (M i i) = 1) (ho : ∀ i j, i ≠ j → v (M i j) < 1) :
    v M.det = 1 := by
  classical
  let t := fun σ : Equiv.Perm (Fin a) => Equiv.Perm.sign σ • ∏ i, M (σ i) i
  have he : v (t 1) = 1 := by
    simp [t, map_prod, hd]
  have hs (σ : Equiv.Perm (Fin a)) (hσ : σ ≠ 1) : v (t σ) < 1 := by
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    unfold t
    rw [v.map_units_int_smul, map_prod, ← mul_prod_erase _ _ (mem_univ i)]
    refine (mul_le_of_le_one_right (v.nonneg _) ?_).trans_lt (ho _ _ hi)
    apply prod_le_one₀
    · exact fun _ _ => v.nonneg _
    · intro j _
      rcases eq_or_ne (σ j) j with h | h
      · simpa [h] using (hd j).le
      exact (ho _ _ h).le
  have hsum (s : Finset (Equiv.Perm (Fin a))) (h : 1 ∉ s) : v (∑ i ∈ s, t i) < 1 := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi]
      have h₁ : i ≠ 1 := by rintro rfl; simp at h
      exact (hv _ _).trans_lt (max_lt (hs i h₁) (ih (fun hm => h (mem_insert_of_mem hm))))
  rw [Matrix.det_apply, ← add_sum_erase _ t (mem_univ 1), hv.add_eq_left_of_lt v.map_neg, he]
  rw [he]
  exact hsum _ (notMem_erase _ _)

include hv in
theorem jet_generator (D : Derivation ℚ K K) (hL : ∀ c : L, D (algebraMap L K c) = 0)
    (ht : ∀ c : L, c ≠ 0 → v (algebraMap L K c) = 1)
    (S : Set K) (hS : ∀ x ∈ S, v x ≤ 1) (hreg : ∀ z, v z ≤ 1 → v (D z) ≤ 1)
    (f : Fin a → K) (hf : ∀ j, f j ∈ Submodule.span L S)
    (hd : ∀ i : Fin a, v (iterate D i.val (f i)) = 1)
    (ho : ∀ i j : Fin a, i ≠ j → v (iterate D i.val (f j)) < 1) :
    ∃ g : Fin a → K, (∀ j, g j ∈ S) ∧ v (wr D g) = 1 := by
  let W : Submodule L K :=
    { carrier := {x | v x < 1}
      zero_mem' := by simp, add_mem' := fun h₁ h₂ => (hv _ _).trans_lt (max_lt h₁ h₂)
      smul_mem' := by
        intro c x hx
        change v (c • x) < 1
        by_cases hc : c = 0
        · simp [hc]
        rw [Algebra.smul_def, map_mul, ht c hc, one_mul]
        exact hx }
  by_contra! h
  have hW (g : Fin a → K) (hg : ∀ j, g j ∈ S) : wr D g ∈ W := by
    have hb (n : ℕ) (j : Fin a) : v (iterate D n (g j)) ≤ 1 := by
      induction n with
      | zero => exact hS _ (hg j)
      | succ n ih => exact hreg _ ih
    have hw : v (wr D g) ≤ 1 := by
      simpa [wr] using det_bound v hv (Matrix.of fun i j : Fin a => iterate D i.val (g j))
        (fun _ => 1) (fun i j => hb i.val j)
    exact hw.lt_of_ne (h g hg)
  have hsmall : v (wr D f) < 1 := wr_span D hL S W hW f hf
  exact hsmall.ne (det_unit v hv (Matrix.of fun i j : Fin a => iterate D i.val (f j)) hd ho)

end
end BLJacWronskian
end

-- BLJacIteration
section
namespace BLJacIteration
open BLJacWronskian
open scoped Pointwise
noncomputable section

variable {L K : Type*} [Field L] [Field K] [Algebra L K] [Algebra ℚ K]
  {D : Derivation ℚ K K} {C : AbsoluteValue K ℝ → ℝ}
  {m n c d a : ℕ} {U V : Submodule L K}

def Controlled (D : Derivation ℚ K K) (C : AbsoluteValue K ℝ → ℝ)
    (n c : ℕ) (x : K) : Prop :=
  ∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v → 1 ≤ C v →
    ∀ R : ℝ, 0 ≤ R → (∀ z, v (D z) ≤ R * v z) → v x ≤ R ^ n * C v ^ c

def Rich (D : Derivation ℚ K K) (C : AbsoluteValue K ℝ → ℝ)
    (n c : ℕ) (U : Submodule L K) : Prop :=
  ∃ S : Set K, Submodule.span L S = U ∧ ∀ x ∈ S, Controlled D C n c x

def wrSet (D : Derivation ℚ K K) (a : ℕ) (S : Set K) : Set K :=
  {x | ∃ f : Fin a → K, (∀ j, f j ∈ S) ∧ wr D f = x}

def wrSpace (D : Derivation ℚ K K) (a : ℕ) (U : Submodule L K) : Submodule L K :=
  Submodule.span L (wrSet D a U)

theorem Rich.weaken (h : Rich D C n c U) (he : c ≤ d) : Rich D C n d U := by
  obtain ⟨S,hS,hb⟩ := h
  refine ⟨S,hS,?_⟩
  intro x hx v hv hC R hR hD
  exact (hb x hx v hv hC R hR hD).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC he) (pow_nonneg hR _))

theorem Rich.mul (h : Rich D C m c U) (h' : Rich D C n d V) :
    Rich D C (m+n) (c+d) (U*V) := by
  obtain ⟨S,rfl,hs⟩ := h
  obtain ⟨T,rfl,ht⟩ := h'
  refine ⟨S*T,(Submodule.span_mul_span ..).symm,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩ v hv hC R hR hD
  rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hs _ hx v hv hC R hR hD) (ht _ hy v hv hC R hR hD)
    (v.nonneg _) (mul_nonneg (pow_nonneg hR _) (pow_nonneg (zero_le_one.trans hC) _))

theorem Rich.pow_four (h : Rich D C m c U) :
    Rich D C (4*m) (4*c) (U^4) := by
  convert (h.mul h).mul (h.mul h) using 1 <;> ring

theorem Rich.wronskian (h : Rich D C m c U)
    (hL : ∀ b : L, D (algebraMap L K b) = 0) (a : ℕ) :
    Rich D C (weight a m) (a*c) (wrSpace D a U) := by
  obtain ⟨S,rfl,hs⟩ := h
  refine ⟨wrSet D a S, ?_, ?_⟩
  · apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨f,hf,rfl⟩
      exact ⟨f,fun j => Submodule.subset_span (hf j),rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨f,hf,rfl⟩
      exact wr_span D hL S (Submodule.span L (wrSet D a S))
        (fun g hg => Submodule.subset_span (show wr D g ∈ wrSet D a S from ⟨g,hg,rfl⟩)) f hf
  · rintro _ ⟨f,hf,rfl⟩ v hv hC R hR hD
    rw [Nat.mul_comm a c, pow_mul]
    exact global_bound v hv D R hR hD m f (C v ^ c)
      (fun j => hs _ (hf j) v hv hC R hR hD)

theorem Rich.witness (h : Rich D C n c U) (hne : U ≠ ⊥) :
    ∃ x : K, x ≠ 0 ∧ x ∈ U ∧ Controlled D C n c x := by
  obtain ⟨S,rfl,hs⟩ := h
  by_contra! hb
  apply hne
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  intro x hx
  change x = 0
  exact by_contradiction fun h => hb x h (Submodule.subset_span hx) (hs _ hx)

variable {A : ℕ → Submodule L K} {k₀ k : ℕ}

structure Pencils (D : Derivation ℚ K K) (A : ℕ → Submodule L K) (k₀ : ℕ) : Prop where
  positive : 1 ≤ k₀
  constants : ∀ b : L, D (algebraMap L K b) = 0
  nonzero : ∀ k ≥ k₀, A (4*k) ≠ ⊥
  ordinary : ∀ k ≥ k₀, ∀ n ≥ 2*(4*k), A (4*k) * A n = A (4*k+n)
  jets : ∀ k ≥ k₀, ∀ n ≥ 2*(4*weight (2*k) (4*k)),
    (wrSpace D (2*k) (A (4*k))) ^ 4 * A n = A (4*weight (2*k) (4*k)+n)

def Pair (D : Derivation ℚ K K) (C : AbsoluteValue K ℝ → ℝ)
    (A : ℕ → Submodule L K) (k c : ℕ) : Prop :=
  Rich D C (4*k) c (A (4*k)) ∧ Rich D C (2*(4*k)) (2*c) (A (2*(4*k)))

theorem extend (hm : Rich D C m c U) (hn : Rich D C n d (A n)) (h : 2*m ≤ n)
    (hmul : ∀ j ≥ 2*m, U * A j = A (m+j)) (t : ℕ) :
    Rich D C (t*m+n) (t*c+d) (A (t*m+n)) := by
  induction t with
  | zero => simpa using hn
  | succ t ih =>
    have he := hm.mul ih
    rw [hmul _ (by omega)] at he
    rw [Nat.succ_mul, Nat.succ_mul, add_comm (t*m) m, add_comm (t*c) c, add_assoc, add_assoc]
    exact he

theorem multiples (H : Pencils D A k₀) (hk : k₀ ≤ k)
    (h : Pair D C A k c) (t : ℕ) (ht : 2 ≤ t) :
    Rich D C (t*(4*k)) (t*c) (A (t*(4*k))) := by
  have hs := extend h.1 h.2 le_rfl (H.ordinary k hk) (t-2)
  rwa [← add_mul, ← add_mul, Nat.sub_add_cancel ht] at hs

def nextK (k : ℕ) := 4*weight (2*k) (4*k)
def factor (k : ℕ) := 10*k-1
def nextC (k c : ℕ) := 2*factor k*c + 16*k*c

theorem nextK_eq (hk : 1 ≤ k) : nextK k = factor k * (4*k) := by
  unfold nextK weight factor
  rw [Nat.mul_assoc 2 k (2*k-1), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [show 10*k-1 = 8*k + (2*k-1) by omega]
  ring

theorem step (H : Pencils D A k₀) (hk : k₀ ≤ k) (h : Pair D C A k c) :
    Pair D C A (nextK k) (nextC k c) := by
  have hk' := H.positive.trans hk
  have hf : 2 ≤ factor k := by unfold factor; omega
  have h₂ : Rich D C (2*nextK k) (2*factor k*c) (A (2*nextK k)) := by
    rw [nextK_eq hk', ← mul_assoc]
    exact multiples H hk h _ (by omega)
  have hj := (h.1.wronskian H.constants (2*k)).pow_four
  have hu (t : ℕ) := extend hj h₂ le_rfl (H.jets k hk) t
  constructor
  · have he := hu 2
    change Rich D C (2*nextK k+2*nextK k) (2*(4*(2*k*c))+2*factor k*c)
      (A (2*nextK k+2*nextK k)) at he
    rw [show 2*nextK k+2*nextK k = 4*nextK k by ring,
      show 2*(4*(2*k*c))+2*factor k*c = nextC k c by unfold nextC; ring] at he
    exact he
  · have he := hu 6
    change Rich D C (6*nextK k+2*nextK k) (6*(4*(2*k*c))+2*factor k*c)
      (A (6*nextK k+2*nextK k)) at he
    rw [show 6*nextK k+2*nextK k = 2*(4*nextK k) by ring] at he
    apply he.weaken
    have hh : 8*k ≤ factor k := by unfold factor; omega
    have hh' := Nat.mul_le_mul_right c hh
    unfold nextC
    nlinarith

theorem nextK_ge (hk : 1 ≤ k) : k ≤ nextK k := by
  rw [nextK_eq hk]
  have h : 1 ≤ factor k := by unfold factor; omega
  exact le_trans (show k ≤ 4*k by omega) (Nat.le_mul_of_pos_left _ h)

def rate (k c : ℕ) : ℝ := (c : ℝ)/(4*k : ℝ)

theorem contract (hk : 1 ≤ k) (c : ℕ) :
    rate (nextK k) (nextC k c) ≤ (17/18 : ℝ) * rate k c := by
  have hf : 9*k ≤ factor k := by unfold factor; omega
  have h : 18 * nextC k c * k ≤ 17 * c * nextK k := by
    rw [nextK_eq hk]
    unfold nextC
    have hh := Nat.mul_le_mul_right (c*k) hf
    nlinarith
  have he : (18:ℝ) * nextC k c * k ≤ 17 * c * nextK k := by exact_mod_cast h
  have hn : 0 < nextK k := lt_of_lt_of_le (by omega) (nextK_ge hk)
  unfold rate
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem iterate_pair (H : Pencils D A k₀) (hi : Pair D C A k₀ c) (t : ℕ) :
    ∃ k d, k₀ ≤ k ∧ Pair D C A k d ∧
      rate k d ≤ (17/18 : ℝ) ^ t * rate k₀ c := by
  induction t with
  | zero => exact ⟨_,_,le_rfl,hi,by simp⟩
  | succ t ih =>
    obtain ⟨k,d,hk,hp,hr⟩ := ih
    have hk' := H.positive.trans hk
    refine ⟨_,_,hk.trans (nextK_ge hk'), step H hk hp, (contract hk' d).trans ?_⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)

theorem arbitrarily_small (H : Pencils D A k₀) (hi : Pair D C A k₀ c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q d : ℕ, 0 < q ∧ (d : ℝ)/q < ε ∧
      ∃ x : K, x ≠ 0 ∧ x ∈ A q ∧ Controlled D C q d x := by
  have h₀ : 0 ≤ rate k₀ c := by unfold rate; positivity
  have h₁ : 0 < rate k₀ c + 1 := by positivity
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (div_pos hε h₁)
    (show (17/18 : ℝ) < 1 by norm_num)
  obtain ⟨k,d,hk,hp,hr⟩ := iterate_pair H hi t
  have hk' := H.positive.trans hk
  refine ⟨4*k,d,by omega,?_,hp.1.witness (H.nonzero k hk)⟩
  have hc : rate k d < ε :=
    (hr.trans (mul_le_mul_of_nonneg_left (show rate k₀ c ≤ rate k₀ c + 1 by simp)
      (by positivity))).trans_lt ((lt_div_iff₀ h₁).mp ht)
  simpa [rate] using hc

end
end BLJacIteration
end

-- BLJacPencil
section
namespace BLJacIteration
open Module
noncomputable section

variable {L K ι : Type*} [Field L] [Field K] [Algebra L K]

theorem pencil_rank (A B C U : Submodule L K)
    [FiniteDimensional L A] [FiniteDimensional L B] [FiniteDimensional L C]
    (hr : finrank L A + finrank L C = 2 * finrank L B)
    (h : U * B ≤ C) (x y : K) (hx : x ∈ U) (hy : y ∈ U) (hx' : x ≠ 0) (hy' : y ≠ 0)
    (hi : ∀ z : K, x*z ∈ B → y*z ∈ B → z ∈ A) :
    U * B = C := by
  let X := B.map (LinearMap.mulLeft L x)
  let Y := B.map (LinearMap.mulLeft L y)
  let Z := A.map (LinearMap.mulLeft L (x*y))
  have hX : finrank L X = finrank L B :=
    (Units.mulLeftLinearEquiv L K (Units.mk0 x hx')).finrank_map_eq B
  have hY : finrank L Y = finrank L B :=
    (Units.mulLeftLinearEquiv L K (Units.mk0 y hy')).finrank_map_eq B
  have hZ : finrank L Z = finrank L A :=
    (Units.mulLeftLinearEquiv L K (Units.mk0 (x*y) (mul_ne_zero hx' hy'))).finrank_map_eq A
  have hXY : X ⊓ Y ≤ Z := by
    rintro z ⟨⟨a,ha,haz⟩,⟨b,hb,hbz⟩⟩
    change x*a = z at haz
    change y*b = z at hbz
    refine ⟨z/(x*y),hi _ ?_ ?_,?_⟩
    · rwa [← hbz, show x*(y*b/(x*y)) = b by field_simp]
    · rwa [← haz, show y*(x*a/(x*y)) = a by field_simp]
    · exact mul_div_cancel₀ z (mul_ne_zero hx' hy')
  have hspan : X ⊔ Y ≤ U * B := by
    apply sup_le
    · rintro _ ⟨a,ha,rfl⟩
      exact Submodule.mul_mem_mul hx ha
    · rintro _ ⟨a,ha,rfl⟩
      exact Submodule.mul_mem_mul hy ha
  have hd := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have he := Submodule.finrank_mono hXY
  have hEq : X ⊔ Y = C := Submodule.eq_of_le_of_finrank_le (hspan.trans h) (by omega)
  exact le_antisymm h (hEq ▸ hspan)

structure Charts (L K ι : Type*) [Field L] [Field K] [Algebra L K]
    (A : ℕ → Submodule L K) where
  v : ι → AbsoluteValue K ℝ
  g : ι → K
  na : ∀ i, IsNonarchimedean (v i)
  trivial : ∀ i, ∀ c : L, c ≠ 0 → v i (algebraMap L K c) = 1
  regular : ∀ n x, x ∈ A n ↔ ∀ i, v i (g i ^ n * x) ≤ 1
  support : ∀ n x, x ≠ 0 → {i | v i (g i ^ n * x) < 1}.Finite
  finite : ∀ n, FiniteDimensional L (A n)

namespace Charts
variable {A : ℕ → Submodule L K} (P : Charts L K ι A) {m n : ℕ} {U : Submodule L K}

def Free (m : ℕ) (U : Submodule L K) :=
  U ≤ A m ∧ ∀ i, ∃ x ∈ U, P.v i (P.g i ^ m * x) = 1

def vanishing (m : ℕ) (U : Submodule L K) (i : ι) : Submodule L U :=
  { carrier := {x | P.v i (P.g i ^ m * (x:K)) < 1}
    zero_mem' := by simp, add_mem' := by
      intro x y hx hy
      change P.v i (P.g i ^ m * ((x:K)+(y:K))) < 1
      rw [mul_add]
      exact (P.na i _ _).trans_lt (max_lt hx hy)
    smul_mem' := by
      intro c x hx
      change P.v i (P.g i ^ m * (c • (x:K))) < 1
      by_cases hc : c = 0
      · simp [hc]
      rw [Algebra.smul_def, mul_left_comm, map_mul, P.trivial i c hc, one_mul]
      exact hx }

theorem free_ne_bot [Nonempty ι] (h : P.Free m U) : U ≠ ⊥ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x,hx,hu⟩ := h.2 i
  intro he
  have hz : x = 0 := by simpa [he] using hx
  simp [hz] at hu

theorem pair [Infinite L] [Nonempty ι] (h : P.Free m U) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ 0 ∧ y ≠ 0 ∧
      ∀ i, P.v i (P.g i ^ m * x) = 1 ∨ P.v i (P.g i ^ m * y) = 1 := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨x,hx,hu⟩ := h.2 j
  have hx' : x ≠ 0 := by intro he; simp [he] at hu
  let s := insert j (P.support m x hx').toFinset
  have hne (i : ι) : P.vanishing m U i ≠ ⊤ := by
    obtain ⟨z,hz,hz'⟩ := h.2 i
    intro he
    have hz'' : (⟨z,hz⟩ : U) ∈ P.vanishing m U i := he.symm ▸ Submodule.mem_top
    exact (show P.v i (P.g i ^ m * z) < 1 from hz'').ne hz'
  have hu' := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt s (P.vanishing m U)
    hne (by rw [ENat.card_eq_top_of_infinite]; simp)
  obtain ⟨y,_,hy⟩ := Set.exists_of_ssubset hu'
  have hy' (i : ι) (hi : i ∈ s) : P.v i (P.g i ^ m * (y:K)) = 1 := by
    refine ((P.regular m y).mp (h.1 y.property) i).eq_of_not_lt ?_
    exact fun hl => hy (Set.mem_iUnion₂.mpr ⟨i,hi,hl⟩)
  refine ⟨x,hx,y,y.property,hx',?_,?_⟩
  · have H := hy' j (Finset.mem_insert_self ..)
    intro he
    simp [he] at H
  · intro i
    rcases ((P.regular m x).mp (h.1 hx) i).eq_or_lt with he | hl
    · exact Or.inl he
    exact Or.inr (hy' i (Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr hl)))

include P in
theorem product_le (m n : ℕ) : A m * A n ≤ A (m+n) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  apply (P.regular _ _).mpr
  intro i
  rw [pow_add, mul_mul_mul_comm, map_mul]
  exact (mul_le_of_le_one_left ((P.v i).nonneg _) ((P.regular _ _).mp hx i)).trans
    ((P.regular _ _).mp hy i)

theorem free_product {V : Submodule L K} (h : P.Free m U) (h' : P.Free n V) :
    P.Free (m+n) (U*V) := by
  refine ⟨?_,?_⟩
  · exact le_trans (Submodule.mul_le.mpr (fun _ hx _ hy =>
      Submodule.mul_mem_mul (h.1 hx) (h'.1 hy))) (P.product_le m n)
  intro i
  obtain ⟨x,hx,hu⟩ := h.2 i
  obtain ⟨y,hy,hv⟩ := h'.2 i
  refine ⟨x*y,Submodule.mul_mem_mul hx hy,?_⟩
  rw [pow_add, mul_mul_mul_comm, map_mul, hu, hv, one_mul]

theorem free_four (h : P.Free m U) : P.Free (4*m) (U^4) := by
  have h₂ := P.free_product h h
  convert P.free_product h₂ h₂ using 1 <;> ring

theorem multiplication [Infinite L] [Nonempty ι]
    (h : P.Free m U) (hn : m ≤ n)
    (hr : finrank L (A (n-m)) + finrank L (A (m+n)) = 2 * finrank L (A n)) :
    U * A n = A (m+n) := by
  have := P.finite
  obtain ⟨x,hx,y,hy,hx',hy',hxy⟩ := P.pair h
  have hm : U * A n ≤ A (m+n) :=
    le_trans (Submodule.mul_le.mpr (fun _ hx _ hy => Submodule.mul_mem_mul (h.1 hx) hy))
      (P.product_le m n)
  apply pencil_rank _ _ _ _ hr hm x y hx hy hx' hy'
  intro z hxz hyz
  apply (P.regular _ _).mpr
  intro i
  have hh (w : K) (hw : w*z ∈ A n) (hu : P.v i (P.g i^m*w) = 1) :
      P.v i (P.g i^(n-m)*z) ≤ 1 := by
    have hl := (P.regular n _).mp hw i
    rwa [show P.g i ^ n * (w*z) = P.g i ^ m * w * (P.g i ^ (n-m) * z) by
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hn], map_mul, hu, one_mul] at hl
  exact (hxy i).elim (hh x hxz) (hh y hyz)

open BLJacWronskian

theorem pencils [Infinite L] [Nonempty ι] [Algebra ℚ K]
    (D : Derivation ℚ K K) (hL : ∀ b : L, D (algebraMap L K b) = 0)
    (g κ k₀ : ℕ) (hp : 1 ≤ k₀)
    (hr : ∀ n ≥ 4*k₀, finrank L (A n) + g = n*κ+1)
    (ho : ∀ k ≥ k₀, P.Free (4*k) (A (4*k)))
    (hj : ∀ k ≥ k₀, P.Free (weight (2*k) (4*k)) (wrSpace D (2*k) (A (4*k)))) :
    Pencils D A k₀ := by
  have functorial {m : ℕ} (hm : 4*k₀ ≤ m) (U : Submodule L K) (hu : P.Free m U)
      (n : ℕ) (hn : 2*m ≤ n) : U * A n = A (m+n) := by
    apply P.multiplication hu (by omega)
    have hx := hr (n-m) (by omega)
    have hy := hr (m+n) (by omega)
    have hz := hr n (by omega)
    have he : (n-m)*κ + (m+n)*κ = n*κ + n*κ := by
      rw [← add_mul, ← add_mul, show n-m+(m+n) = n+n by omega]
    omega
  refine ⟨hp,hL,fun k hk => P.free_ne_bot (ho k hk),?_,?_⟩
  · exact fun k hk => functorial (by omega) _ (ho k hk)
  · intro k hk
    have hk' := hp.trans hk
    have h : 4*k₀ ≤ 4*weight (2*k) (4*k) := by
      have he : 4*k ≤ 2*k*(4*k) := Nat.le_mul_of_pos_left _ (by omega)
      unfold weight
      omega
    exact functorial h _ (P.free_four (hj k hk))

end Charts
end
end BLJacIteration
end

-- BLJacLift
section
namespace BLJacIteration
open BLJacWronskian Module
noncomputable section

variable {K E F : Type*} [Field K] [Algebra ℚ K] [Field E] [Algebra ℚ E]
    [Field F] [Algebra F E] {a : ℕ}

theorem wr_map (D : Derivation ℚ K K) (B : Derivation ℚ E E)
    (φ : K →+* E) (hb : ∀ x, φ (D x) = B (φ x)) (f : Fin a → K) :
    φ (wr D f) = wr B (fun j => φ (f j)) := by
  have hi (n : ℕ) (x : K) : φ (iterate D n x) = iterate B n (φ x) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate, hb, ih]
  unfold wr
  rw [φ.map_det]
  apply congrArg Matrix.det
  ext i j
  exact hi i.val (f j)

def FullJets (F : Type*) [Field F] [Algebra F E] (B : Derivation ℚ E E)
    (w : AbsoluteValue E ℝ) (S : Set E) (a : ℕ) : Prop :=
  FiniteDimensional F (Submodule.span F S) ∧
  ∃ J : Submodule.span F S →ₗ[F] (Fin a → F),
    finrank F (Submodule.span F S) = finrank F (LinearMap.ker J) + a ∧
    ∀ z : Submodule.span F S, ∀ i : Fin a,
      w (iterate B i.val z - algebraMap F E (J z i)) < 1

theorem jet_surjective {B : Derivation ℚ E E} {w : AbsoluteValue E ℝ} {S : Set E}
    (hw : IsNonarchimedean w) (h : FullJets F B w S a) :
    ∃ f : Fin a → E, (∀ j, f j ∈ Submodule.span F S) ∧
      (∀ i, w (iterate B i.val (f i)) = 1) ∧
      (∀ i j : Fin a, i ≠ j → w (iterate B i.val (f j)) < 1) := by
  obtain ⟨hf,J,hd,hj⟩ := h
  have hs : Function.Surjective J := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, finrank_pi, Fintype.card_fin]
    have he := J.finrank_range_add_finrank_ker
    omega
  choose z hz using fun j : Fin a => hs (fun i => if i = j then 1 else 0)
  refine ⟨fun j => z j,fun j => (z j).property,?_,?_⟩
  · intro i
    have hi := hj (z i) i
    simp only [hz, ite_true, map_one] at hi
    have hu := hw.add_eq_left_of_lt w.map_neg (hi.trans_eq (map_one w).symm)
    simpa using hu
  · intro i j hne
    simpa [hz,hne] using hj (z j) i

variable {L ι : Type*} [Field L] [Algebra L K] {A : ℕ → Submodule L K}
    {P : Charts L K ι A} {D : Derivation ℚ K K} {p : ι}

structure Lift (F E : Type*) [Field F] [Field E] [Algebra F E] [Algebra ℚ E]
    (P : Charts L K ι A) (D : Derivation ℚ K K) (p : ι) where
  φ : K →+* E
  w : AbsoluteValue E ℝ
  na : IsNonarchimedean w
  trivial : ∀ b : F, b ≠ 0 → w (algebraMap F E b) = 1
  agrees : ∀ x, w (φ x) = P.v p x
  B : Derivation ℚ E E
  B₀ : Derivation ℚ K K
  same : ∀ x, φ (B₀ x) = B (φ x)
  scaled : ∀ x, B₀ x = P.g p * D x
  constants : ∀ b : F, B (algebraMap F E b) = 0
  regular : ∀ z, w z ≤ 1 → w (B z) ≤ 1

namespace Lift
variable (T : Lift F E P D p)

def columns (m : ℕ) : Set E := (fun x => T.φ (P.g p ^ m * x)) '' (A m : Set K)

theorem integral (m : ℕ) : ∀ z ∈ T.columns m, T.w z ≤ 1 := by
  rintro _ ⟨x,hx,rfl⟩
  rw [T.agrees]
  exact (P.regular m x).mp hx p

theorem original (m : ℕ) (h : FullJets F T.B T.w (T.columns m) a) :
    ∃ f : Fin a → K, (∀ j, f j ∈ A m) ∧ P.v p (P.g p ^ (weight a m) * wr D f) = 1 := by
  obtain ⟨g,hg,hd,ho⟩ := jet_surjective T.na h
  obtain ⟨z,hz,hw⟩ := jet_generator T.w T.na T.B T.constants T.trivial
    (T.columns m) (T.integral m) T.regular g hg hd ho
  change ∀ j, ∃ x ∈ A m, T.φ (P.g p ^ m * x) = z j at hz
  choose f hf he using hz
  refine ⟨f,hf,?_⟩
  rw [← canonical_change D T.B₀ _ T.scaled, ← T.agrees, wr_map T.B₀ T.B T.φ T.same]
  simp only [he]
  exact hw

theorem original_point (m : ℕ) (ha : 0 < a) (h : FullJets F T.B T.w (T.columns m) a) :
    ∃ x ∈ A m, P.v p (P.g p ^ m * x) = 1 := by
  obtain ⟨f,hf,hd,ho⟩ := jet_surjective T.na h
  have hh : T.w (f ⟨0,ha⟩) = 1 := hd ⟨0,ha⟩
  let g : Fin 1 → E := fun _ => f ⟨0,ha⟩
  obtain ⟨z,hz,hw⟩ := jet_generator T.w T.na T.B T.constants T.trivial
    (T.columns m) (T.integral m) T.regular g (fun _ => hf _)
    (by intro i; fin_cases i; exact hh)
    (fun i j hne => (hne (Subsingleton.elim i j)).elim)
  obtain ⟨x,hx,he⟩ := hz 0
  refine ⟨x,hx,?_⟩
  change T.φ (P.g p ^ m * x) = z 0 at he
  rw [← T.agrees, he]
  simpa [wr, Matrix.det_fin_one, iterate] using hw

include T in
theorem all_regular (m : ℕ) (f : Fin a → K) (hf : ∀ j, f j ∈ A m) :
    P.v p (P.g p ^ (weight a m) * wr D f) ≤ 1 := by
  rw [← canonical_change D T.B₀ _ T.scaled, ← T.agrees, wr_map T.B₀ T.B T.φ T.same]
  let z := fun j => T.φ (P.g p ^ m * f j)
  have hb (n : ℕ) (j : Fin a) : T.w (iterate T.B n (z j)) ≤ 1 := by
    induction n with
    | zero => exact T.integral m _ ⟨_, hf j, rfl⟩
    | succ n ih => exact T.regular _ ih
  simpa [wr,z] using det_bound T.w T.na
    (Matrix.of fun i j : Fin a => iterate T.B i.val (z j)) (fun _ => 1) (fun i j => hb i.val j)
end Lift

theorem lifted_pencils [Infinite L] [Nonempty ι]
    (T : ∀ p, Lift F E P D p) (hL : ∀ b : L, D (algebraMap L K b) = 0)
    (g κ k₀ : ℕ) (hp : 1 ≤ k₀)
    (hr : ∀ n ≥ 4*k₀, finrank L (A n) + g = n*κ+1)
    (hj : ∀ p, ∀ k ≥ k₀, FullJets F (T p).B (T p).w ((T p).columns (4*k)) (2*k)) :
    Pencils D A k₀ := by
  apply P.pencils D hL g κ k₀ hp hr
  · intro k hk
    exact ⟨le_rfl,fun p => (T p).original_point _ (by omega) (hj p k hk)⟩
  · intro k hk
    constructor
    · apply Submodule.span_le.mpr
      rintro _ ⟨f,hf,rfl⟩
      apply (P.regular _ _).mpr
      exact fun p => (T p).all_regular _ f hf
    · intro p
      obtain ⟨f,hf,hu⟩ := (T p).original _ (hj p k hk)
      refine ⟨wr D f,?_,hu⟩
      exact Submodule.subset_span (show wr D f ∈ wrSet D (2*k) (A (4*k)) from ⟨f,hf,rfl⟩)

def Covers (P : Charts L K ι A) (D : Derivation ℚ K K) : Prop :=
  ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v →
    (∀ b : L, b ≠ 0 → v (algebraMap L K b) = 1) →
      ∃ p : ι, ∃ t : K, v t ≤ 1 ∧ P.g p * D t = 1 ∧
        ∀ x, P.v p x ≤ 1 → v x ≤ 1

theorem section_unit (hc : Covers P D) (q : ℕ) (x : K) (hx : x ∈ A q)
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (ht : ∀ b : L, b ≠ 0 → v (algebraMap L K b) = 1)
    (R : ℝ) (hD : ∀ y, v y = 1 → v (D y) ≤ R) :
    v x ≤ R ^ q := by
  obtain ⟨p,t,ht,he,hl⟩ := hc v hv ht
  have h₁ := hl _ ((P.regular _ _).mp hx p)
  have hu := BLJacElliptic.on_ball v hv D R hD t ht
  calc
    _ = v (P.g p ^ q * x) * v (D t) ^ q := by
      rw [←map_pow, ←map_mul, mul_right_comm, ←mul_pow, he, one_pow, one_mul]
    _ ≤ v (D t)^q := mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) h₁
    _ ≤ _ := pow_le_pow_left₀ (v.nonneg _) hu _

theorem high_genus [Infinite L] [Nonempty ι]
    (T : ∀ p, Lift F E P D p) (hL : ∀ b : L, D (algebraMap L K b) = 0)
    (g κ k₀ : ℕ) (hp : 1 ≤ k₀)
    (hr : ∀ n ≥ 4*k₀, finrank L (A n) + g = n*κ+1)
    (hj : ∀ p, ∀ k ≥ k₀, FullJets F (T p).B (T p).w ((T p).columns (4*k)) (2*k))
    (hc : Covers P D) (C : AbsoluteValue K ℝ → ℝ) (c : ℕ) (hi : Pair D C A k₀ c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q d : ℕ, 0 < q ∧ (d : ℝ)/q < ε ∧
      ∃ x : K, x ≠ 0 ∧ Controlled D C q d x ∧
        ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v →
          (∀ b : L, b ≠ 0 → v (algebraMap L K b) = 1) →
          ∀ R : ℝ, (∀ y, v y = 1 → v (D y) ≤ R) → v x ≤ R ^ q := by
  have hs := lifted_pencils T hL g κ k₀ hp hr hj
  obtain ⟨q,d,hq,hd,x,hx,hA,hb⟩ := arbitrarily_small hs hi ε hε
  exact ⟨q,d,hq,hd,x,hx,hb,section_unit hc q x hA⟩

end
end BLJacIteration
end

-- BLPlaceAbs
section
noncomputable section
namespace BLPlaceAbs
open BLFour BLJacIteration
open scoped Classical
variable {F H : Type} [Field F] [Field H] [Algebra F H]

def value (P : Place F H) (x : H) : ℝ :=
  if x = 0 then 0 else Real.exp (-(P.ord x : ℝ))

theorem val_nonneg (P : Place F H) (x : H) : 0 ≤ value P x := by
  unfold value
  split <;> positivity

theorem val_add (P : Place F H) (x y : H) :
    value P (x+y) ≤ max (value P x) (value P y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases he : x+y = 0
  · rw [he, show value P 0 = 0 by simp [value]]
    exact (val_nonneg _ _).trans (le_max_left ..)
  simp only [value, ite_eq_right he, ite_eq_right hx, ite_eq_right hy]
  rcases min_le_iff.mp (P.min_ord_le he) with h | h
  · apply le_max_of_le_left
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact_mod_cast h
  · apply le_max_of_le_right
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact_mod_cast h

def abs (P : Place F H) : AbsoluteValue H ℝ := {
  toFun := value P
  nonneg' := val_nonneg P, add_le' x y := (val_add _ _ _).trans (max_le
    (le_add_of_nonneg_right (val_nonneg P y)) (le_add_of_nonneg_left (val_nonneg P x)))
  eq_zero' x := by
    by_cases hx : x = 0
    · simp [value,hx]
    simp [value,hx,Real.exp_ne_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx,value]
    by_cases hy : y = 0
    · simp [hy,value]
    simp only [value, ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy,
      P.ord_mul hx hy, Int.cast_add, neg_add, Real.exp_add]
}

theorem na (P : Place F H) : IsNonarchimedean (abs P) := val_add P

theorem trivial (P : Place F H) (a : F) (ha : a ≠ 0) :
    abs P (algebraMap F H a) = 1 := by
  have he := (map_ne_zero_iff _ (algebraMap F H).injective).mpr ha
  change value P _ = 1
  simp [value,he,P.ord_algebraMap]

theorem reg (P : Place F H) (x : H) : abs P x ≤ 1 ↔ P.Reg x := by
  by_cases hx : x = 0
  · simp [hx,Place.Reg,P.ord_zero]
  change value P x ≤ 1 ↔ _
  simp [value,hx,Real.exp_le_one_iff,Place.Reg]

theorem van (P : Place F H) (x : H) : abs P x < 1 ↔ P.Van x := by
  by_cases hx : x = 0
  · simp [hx,Place.Van]
  change value P x < 1 ↔ _
  simp [value,hx,Real.exp_lt_one_iff,Place.Van]

theorem unit_iff (P : Place F H) (x : H) :
    abs P x = 1 ↔ x ≠ 0 ∧ P.ord x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  change value P x = 1 ↔ _
  simp [value,hx,Real.exp_eq_one_iff]

def ofAbs (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v) : ValuationSubring H := {
  carrier := {x | v x ≤ 1}
  one_mem' := (map_one v).le
  zero_mem' := (map_zero v).le.trans zero_le_one, add_mem' := fun h₁ h₂ => (hv _ _).trans (sup_le h₁ h₂)
  neg_mem' := by
    intro x hx
    change v (-x) ≤ 1
    rwa [v.map_neg]
  mul_mem' := by
    intro x y hx hy
    change v (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) hx).trans hy
  mem_or_inv_mem' := by
    intro x
    exact (le_total (v x) 1).imp id (fun h => by
      change v x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h)
}

theorem center [PlaceTheory F] [IsCurve F H] [Nonempty (Place F H)]
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (ht : ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1) :
    ∃ P : Place F H, ∀ x, P.Reg x → v x ≤ 1 := by
  by_cases he : ofAbs v hv = ⊤
  · obtain ⟨P⟩ := ‹Nonempty (Place F H)›
    refine ⟨P,fun x _ => ?_⟩
    change x ∈ ofAbs v hv
    rw [he]
    trivial
  obtain ⟨P,hP⟩ := place_of_not_top (K := F) (ofAbs v hv) he (by
    intro a
    change v (algebraMap F H a) ≤ 1
    by_cases ha : a = 0
    · simp [ha]
    exact (ht a ha).le)
  exact ⟨P,fun x hx => (hP x).mp hx⟩

theorem covers [PlaceTheory F] [IsCurve F H] [Nonempty (Place F H)] [Algebra ℚ H]
    {A : ℕ → Submodule F H} (P : Charts F H (Place F H) A)
    (D : Derivation ℚ H H) (hv : ∀ p, P.v p = abs p)
    (hg : ∀ p, ∃ t, p.Reg t ∧ P.g p * D t = 1) : Covers P D := by
  intro v hn ht
  obtain ⟨p,hp⟩ := center v hn ht
  obtain ⟨t,hr,he⟩ := hg p
  refine ⟨p,t,hp _ hr,he,?_⟩
  intro x hx
  rw [hv, reg] at hx
  exact hp _ hx
end BLPlaceAbs
end
end

-- BLJacInitial
section
namespace BLJacInitial
open Finset Polynomial BLJacIteration
noncomputable section
variable {F H : Type*} [Field F] [Field H] [Algebra F H]

theorem sum_lt {ι : Type*} (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    {C : ℝ} (hc : 0 < C) (s : Finset ι) (f : ι → H) (hs : ∀ i ∈ s, v (f i) < C) :
    v (∑ i ∈ s, f i) < C := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hv _ _).trans_lt (max_lt (hs i (mem_insert_self ..))
      (ih fun j hj => hs j (mem_insert_of_mem hj)))

theorem sum_le {ι : Type*} (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    {C : ℝ} (hc : 0 ≤ C) (s : Finset ι) (f : ι → H) (hs : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hv _ _).trans (sup_le (hs i (mem_insert_self ..))
      (ih fun j hj => hs j (mem_insert_of_mem hj)))

theorem monic_bound {B : Type*} [CommRing B] [Algebra B H] (v : AbsoluteValue H ℝ)
    (hv : IsNonarchimedean v) (C : ℝ) (hc : 1 ≤ C)
    (z : H) (p : B[X]) (hp : p.Monic) (hz : aeval z p = 0)
    (hb : ∀ i < p.natDegree, v (algebraMap B H (p.coeff i)) ≤ C) :
    v z ≤ C := by
  by_contra! h
  have he := hc.trans_lt h
  have h0 := zero_lt_one.trans he
  rw [aeval_eq_sum_range, sum_range_succ, coeff_natDegree, hp.leadingCoeff, one_smul] at hz
  have hs : v (∑ i ∈ range p.natDegree, p.coeff i • z ^ i) < v z ^ p.natDegree := by
    apply sum_lt v hv (pow_pos h0 _)
    intro i hi
    rw [Algebra.smul_def, map_mul, map_pow]
    have hi' := mem_range.mp hi
    calc
      _ < v z * v z ^ i := mul_lt_mul_of_pos_right ((hb i hi').trans_lt h) (pow_pos h0 _)
      _ = v z ^ (i+1) := (pow_succ' ..).symm
      _ ≤ _ := pow_le_pow_right₀ he.le hi'
  rw [eq_neg_of_add_eq_zero_left hz, v.map_neg, map_pow] at hs
  exact lt_irrefl _ hs

abbrev lineRing (F : Type*) [Field F] [Algebra F H] (t : H) :=
  Algebra.adjoin F ({t} : Set H)
abbrev chartRing (F : Type*) [Field F] [Algebra F H] (t : H) :=
  integralClosure (lineRing F t) H

def Small (v : AbsoluteValue H ℝ) (C : ℝ) (S : Finset F) :=
  ∀ a ∈ S, v (algebraMap F H a) ≤ C

theorem adjoin_bound (t z : H) (hz : z ∈ lineRing F t) :
    ∃ S : Finset F, ∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
      v t ≤ 1 → ∀ C : ℝ, 1 ≤ C → Small v C S → v z ≤ C := by
  classical
  rw [lineRing, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hz
  obtain ⟨p,rfl⟩ := hz
  refine ⟨(range (p.natDegree + 1)).image p.coeff,?_⟩
  intro v hv ht C hc hs
  rw [aeval_eq_sum_range]
  apply sum_le v hv (zero_le_one.trans hc)
  intro i hi
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg t) ht)).trans
    (hs _ (mem_image_of_mem _ hi))

theorem integral_bound (t z : H) (hz : z ∈ chartRing F t) :
    ∃ S : Finset F, ∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
      v t ≤ 1 → ∀ C : ℝ, 1 ≤ C → Small v C S → v z ≤ C := by
  classical
  obtain ⟨p,hp,hz⟩ := (show IsIntegral (lineRing F t) z from hz)
  choose S hS using fun i : ℕ => adjoin_bound t _ (p.coeff i).property
  refine ⟨(range p.natDegree).biUnion S,?_⟩
  intro v hv ht C hc hs
  apply monic_bound v hv C hc z p hp hz
  intro i hi
  exact hS i v hv ht C hc (fun a ha => hs _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,ha⟩))

variable [Algebra ℚ H]

def moduleOfPowers (F : Type*) [Field F] [Algebra F H] (D : Derivation ℚ H H)
    (t : H) (q : ℕ) : Submodule (chartRing F t) H :=
  Submodule.span (chartRing F t) ((fun z => D z ^ q) '' (chartRing F t : Set H))

theorem chart_bound (D : Derivation ℚ H H) (t : H) (q : ℕ) (x : H)
    (hx : x ∈ moduleOfPowers F D t q) :
    ∃ S : Finset F, ∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
      v t ≤ 1 → ∀ C : ℝ, 1 ≤ C → Small v C S →
      ∀ R : ℝ, 0 ≤ R → (∀ z, v (D z) ≤ R * v z) → v x ≤ R ^ q * C ^ (q+1) := by
  classical
  obtain ⟨b,s,hs,_,he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hx
  choose S hS using fun y => integral_bound t _ (b y).property
  have hy (y : H) (h : y ∈ s) : ∃ z ∈ chartRing F t, D z ^ q = y := hs h
  choose! z hz hez using hy
  have hz' (y : H) (h : y ∈ s) := integral_bound t _ (hz y h)
  choose! T hT using hz'
  refine ⟨s.biUnion (fun y => S y ∪ T y),?_⟩
  intro v hv ht C hc hc' R hr hd
  have hc₀ := zero_le_one.trans hc
  rw [←he]
  apply sum_le v hv (by positivity)
  intro y h
  have hb := hS y v hv ht C hc (fun a ha =>
    hc' _ (mem_biUnion.mpr ⟨y,h,mem_union_left _ ha⟩))
  have hzy := hT y h v hv ht C hc (fun a ha =>
    hc' _ (mem_biUnion.mpr ⟨y,h,mem_union_right _ ha⟩))
  change v ((b y : H) * y) ≤ _
  rw [map_mul]
  have hh : v y ≤ (R*C)^q := by
    rw [← hez y h, map_pow]
    exact pow_le_pow_left₀ (v.nonneg _)
      ((hd _).trans (mul_le_mul_of_nonneg_left hzy hr)) _
  exact (mul_le_mul hb hh (v.nonneg _) hc₀).trans_eq (by rw [mul_pow, pow_succ]; ring)

variable {D : Derivation ℚ H H} {q : ℕ} {t : H} {A : ℕ → Submodule F H}

def InCharts (D : Derivation ℚ H H) (t : H) (q : ℕ) (U : Submodule F H) : Prop :=
  ∀ x ∈ U, x ∈ moduleOfPowers F D t q ∧ x ∈ moduleOfPowers F D t⁻¹ q

theorem rich_of_charts {U : Submodule F H} [FiniteDimensional F U]
    (h : InCharts D t q U) :
    ∃ S : Finset F, ∀ C : AbsoluteValue H ℝ → ℝ,
      (∀ v, 1 ≤ C v → Small v (C v) S) → Rich D C q (q+1) U := by
  classical
  let b := Module.finBasis F U
  choose G hG using fun i => chart_bound D t q (b i) (h _ (b i).property).1
  choose B hB using fun i => chart_bound D t⁻¹ q (b i) (h _ (b i).property).2
  refine ⟨univ.biUnion (fun i => G i ∪ B i),?_⟩
  intro C hc
  refine ⟨Set.range (fun i => (b i : H)),?_,?_⟩
  · rw [show Set.range (fun i => (b i : H)) = U.subtype '' Set.range b by
          exact Set.range_comp U.subtype b,
        ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  · rintro _ ⟨i,rfl⟩ v hv hC R hr hd
    rcases le_or_gt (v t) 1 with ht | ht
    · exact hG i v hv ht _ hC (fun a ha => hc v hC a
        (mem_biUnion.mpr ⟨i,mem_univ i,mem_union_left _ ha⟩)) R hr hd
    · have hinv : v t⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ ht.le
      exact hB i v hv hinv _ hC (fun a ha => hc v hC a
        (mem_biUnion.mpr ⟨i,mem_univ i,mem_union_right _ ha⟩)) R hr hd

theorem pair_of_charts (k : ℕ)
    [FiniteDimensional F (A (4*k))] [FiniteDimensional F (A (2*(4*k)))]
    (h₁ : InCharts D t (4*k) (A (4*k))) (h₂ : InCharts D t (2*(4*k)) (A (2*(4*k)))) :
    ∃ S : Finset F, ∀ C : AbsoluteValue H ℝ → ℝ,
      (∀ v, 1 ≤ C v → Small v (C v) S) → Pair D C A k (4*k+1) := by
  classical
  obtain ⟨S,hS⟩ := rich_of_charts h₁
  obtain ⟨T,hT⟩ := rich_of_charts h₂
  refine ⟨S ∪ T, fun C hc => ⟨?_,?_⟩⟩
  · exact hS C (fun v hv a ha => hc v hv _ (mem_union_left _ ha))
  · exact (hT C (fun v hv a ha => hc v hv _ (mem_union_right _ ha))).weaken (by omega)

end
end BLJacInitial
end

-- BLHighCert
section
namespace BLHighCert
open BLJacIteration BLJacInitial BLRowDeriv BLRowCert
noncomputable section

variable {F H J σ ι : Type} [Field F] [Field H] [Algebra F H] [Algebra ℚ H]
  [CharZero H] [Fintype J] [DecidableEq J] {n : ℕ}

def cost (T : Fin n → F) (v : AbsoluteValue H ℝ) : ℝ :=
  Real.exp (∑ i, max (Real.log (v (algebraMap F H (T i)))) 0)

omit [Algebra ℚ H] [CharZero H] in
theorem cost_ge_one (T : Fin n → F) (v : AbsoluteValue H ℝ) : 1 ≤ cost T v := by
  apply Real.one_le_exp_iff.mpr
  exact Finset.sum_nonneg fun _ _ => le_max_right ..

omit [Algebra ℚ H] [CharZero H] in
theorem charge_eq (T : Fin n → F) (v : AbsoluteValue H ℝ) (d : ℕ) :
    Real.exp (charge v d T) = cost T v ^ d := by
  rw [charge, cost, Real.exp_nat_mul]

omit [Algebra ℚ H] [CharZero H] in
theorem enumerate (S : Finset F) :
    ∃ n : ℕ, ∃ T : Fin n → F, ∀ v : AbsoluteValue H ℝ, Small v (cost T v) S := by
  classical
  let e := Fintype.equivFin (↥S)
  let T := fun i => (e.symm i : F)
  refine ⟨_,T,?_⟩
  intro v a ha
  let j := e ⟨a,ha⟩
  have h : T j = a := by simp [T,j]
  have he : Real.log (v (algebraMap F H a)) ≤
      ∑ i, max (Real.log (v (algebraMap F H (T i)))) 0 := by
    apply le_trans _ (Finset.single_le_sum
      (f := fun i => max (Real.log (v (algebraMap F H (T i)))) 0)
      (fun i _ => le_max_right ..) (Finset.mem_univ j))
    rw [h]
    exact le_max_left ..
  rcases (v.nonneg (algebraMap F H a)).eq_or_lt with hz | hz
  · rw [← hz]
    exact (Real.exp_pos _).le
  exact (Real.log_le_iff_le_exp hz).mp he

def Strong (F : Type) [Field F] [Algebra F H] (D : Derivation ℚ H H) : Prop :=
  ∃ n : ℕ, ∃ T : Fin n → F, ∀ ε : ℝ, 0 < ε →
    ∃ q d : ℕ, 0 < q ∧ (d:ℝ)/q < ε ∧
      ∃ f : H, f ≠ 0 ∧
        (∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
          ∀ R : ℝ, 0 ≤ R → (∀ y, v (D y) ≤ R * v y) →
          v f ≤ R ^ q * Real.exp (charge v d T)) ∧
        (∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
          (∀ b : F, b ≠ 0 → v (algebraMap F H b) = 1) →
          ∀ R : ℝ, (∀ y, v y = 1 → v (D y) ≤ R) → v f ≤ R ^ q)

variable {A : ℕ → Submodule F H} {D : Derivation ℚ H H} {k₀ : ℕ}

theorem strong (P : Charts F H ι A) (hP : Pencils D A k₀) (hc : Covers P D)
    (t : H) (h₁ : InCharts D t (4*k₀) (A (4*k₀)))
    (h₂ : InCharts D t (2*(4*k₀)) (A (2*(4*k₀)))) :
    Strong F D := by
  have := P.finite
  obtain ⟨S,hS⟩ := pair_of_charts k₀ h₁ h₂
  obtain ⟨n,T,hT⟩ := enumerate (H := H) S
  refine ⟨n,T,?_⟩
  intro ε hε
  obtain ⟨q,d,hq,hd,x,hx,hA,hb⟩ := arbitrarily_small hP (hS (cost T) (fun v _ => hT v)) ε hε
  refine ⟨q,d,hq,hd,x,hx,?_,section_unit hc q x hA⟩
  intro v hv R hR hD
  rw [charge_eq]
  exact hb v hv (cost_ge_one T v) R hR hD

variable {x : σ → H} {j : J → σ}
  {hz : IsTranscendenceBasis F (x ∘ j)}

omit [Algebra ℚ H] in
theorem test_one (hc : Fintype.card J = 1) (i : J) (v : AbsoluteValue H ℝ)
    (u : Prop) (R : ℝ) (ht : test v (partialD hz) u R)
    (y : H) (hy : u → v y = 1) :
    v (partialD hz i y) ≤ R * v y := by
  have hh := ht (fun _ => y) (fun hu _ => hy hu)
  rw [Matrix.det_eq_elem_of_card_eq_one hc i, Matrix.of_apply, map_div₀] at hh
  by_cases he : y = 0
  · simp [he]
  exact (div_le_iff₀ (v.pos he)).mp hh

theorem to_available (hc : Fintype.card J = 1) (i : J)
    (he : ∀ y, D y = partialD hz i y) (h : Strong F D) :
    Available x j hz := by
  obtain ⟨n,T,hT⟩ := h
  refine ⟨n,T,?_⟩
  intro ε hε
  obtain ⟨q,d,hq,hd,f,hf,hg,hu⟩ := hT ε hε
  refine ⟨q,d,hq,hd,f,hf,?_⟩
  intro v hv _ u hb _ R hR ht
  by_cases h : u
  · apply le_trans (hu v hv (hb h) R ?_)
    · rw [charge_eq]
      exact le_mul_of_one_le_right (pow_nonneg hR _) (one_le_pow₀ (cost_ge_one T v))
    intro y hy
    have hh := test_one hc i v u R ht y (fun _ => hy)
    rw [he]
    simpa [hy] using hh
  · apply hg v hv R hR
    intro y
    rw [he]
    exact test_one hc i v u R ht y (fun hu => (h hu).elim)

theorem available (hc : Fintype.card J = 1) (i : J) (he : ∀ y, D y = partialD hz i y)
    (P : Charts F H ι A) (hP : Pencils D A k₀) (hcov : Covers P D)
    (t : H) (h₁ : InCharts D t (4*k₀) (A (4*k₀)))
    (h₂ : InCharts D t (2*(4*k₀)) (A (2*(4*k₀)))) :
    Available x j hz :=
  to_available hc i he (strong P hP hcov t h₁ h₂)

end
end BLHighCert
end
