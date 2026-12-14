import Mathlib

open scoped BigOperators

namespace Maynard2019PrimesMissingDecimalDigit

/-- 3D vector over the reals represented as a triple. -/
abbrev Vec3 := ℝ × ℝ × ℝ

/-- 3D integer lattice vector represented as a triple. -/
abbrev IVec3 := ℤ × ℤ × ℤ

/-- Cast an integer 3D vector to a real 3D vector. -/
def toVec3 (u : IVec3) : Vec3 := ((u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ))

/-- Dot product on Vec3. -/
def dot3 (u v : Vec3) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Squared Euclidean norm on Vec3. -/
def normSq3 (u : Vec3) : ℝ := u.1 * u.1 + u.2.1 * u.2.1 + u.2.2 * u.2.2

/-- Euclidean norm on Vec3. -/
noncomputable def norm3 (u : Vec3) : ℝ := Real.sqrt (normSq3 u)

/-- Cross product on Vec3. -/
def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Integer cross product on IVec3. -/
def icross3 (u v : IVec3) : IVec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Scalar multiplication on Vec3. -/
def smul3 (c : ℝ) (u : Vec3) : Vec3 := (c * u.1, c * u.2.1, c * u.2.2)

/-- Vector addition on Vec3. -/
def vadd3 (u v : Vec3) : Vec3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

/-- Vector subtraction on Vec3. -/
def vsub3 (u v : Vec3) : Vec3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

/-- Determinant of three 3D real vectors (triple product). -/
def det3 (u v w : Vec3) : ℝ := dot3 (cross3 u v) w

/-- Integer determinant of three 3D integer vectors. -/
def idet3 (u v w : IVec3) : ℤ :=
  (icross3 u v).1 * w.1 + (icross3 u v).2.1 * w.2.1 + (icross3 u v).2.2 * w.2.2

/-- Linear dilation along a unit vector t by factor lam >= 1. -/
def dilate3 (t : Vec3) (lam : ℝ) (v : Vec3) : Vec3 :=
  vadd3 v (smul3 ((lam - 1) * dot3 v t) t)

/-- Integer linear combination of two IVec3 vectors. -/
def ilin2 (n1 n2 : ℤ) (u1 u2 : IVec3) : IVec3 :=
  (n1 * u1.1 + n2 * u2.1, n1 * u1.2.1 + n2 * u2.2.1, n1 * u1.2.2 + n2 * u2.2.2)

/-- Integer linear combination of three IVec3 vectors. -/
def ilin3 (n1 n2 n3 : ℤ) (u1 u2 u3 : IVec3) : IVec3 :=
  (n1 * u1.1 + n2 * u2.1 + n3 * u3.1,
   n1 * u1.2.1 + n2 * u2.2.1 + n3 * u3.2.1,
   n1 * u1.2.2 + n2 * u2.2.2 + n3 * u3.2.2)

lemma toVec3_eq_zero_iff (u : IVec3) : toVec3 u = (0, 0, 0) ↔ u = (0, 0, 0) := by
  rcases u with ⟨a, b, c⟩
  simp [toVec3]

lemma normSq3_nonneg (u : Vec3) : 0 ≤ normSq3 u := by
  simp only [normSq3]
  nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]

lemma norm3_nonneg (u : Vec3) : 0 ≤ norm3 u := Real.sqrt_nonneg _

lemma norm3_sq (u : Vec3) : (norm3 u) ^ 2 = normSq3 u :=
  Real.sq_sqrt (normSq3_nonneg u)

lemma normSq3_eq_zero (u : Vec3) : normSq3 u = 0 ↔ u = (0, 0, 0) := by
  constructor
  · intro h
    simp only [normSq3] at h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2]
    have h2 : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.2]
    have h3 : u.2.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1]
    rcases u with ⟨a, b, c⟩
    simp_all
  · rintro rfl
    simp [normSq3]

lemma norm3_eq_zero (u : Vec3) : norm3 u = 0 ↔ u = (0, 0, 0) := by
  rw [norm3, Real.sqrt_eq_zero (normSq3_nonneg u), normSq3_eq_zero]

lemma dot3_self (u : Vec3) : dot3 u u = normSq3 u := rfl

lemma dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_smul_left (c : ℝ) (u v : Vec3) : dot3 (smul3 c u) v = c * dot3 u v := by
  simp only [dot3, smul3]; ring

lemma normSq3_smul (c : ℝ) (u : Vec3) : normSq3 (smul3 c u) = c ^ 2 * normSq3 u := by
  simp only [normSq3, smul3]; ring

lemma norm3_smul (c : ℝ) (u : Vec3) : norm3 (smul3 c u) = |c| * norm3 u := by
  unfold norm3
  rw [normSq3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma cauchy_schwarz3 (u v : Vec3) : (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  simp only [dot3, normSq3]
  nlinarith [sq_nonneg (u.1 * v.2.1 - u.2.1 * v.1),
    sq_nonneg (u.1 * v.2.2 - u.2.2 * v.1),
    sq_nonneg (u.2.1 * v.2.2 - u.2.2 * v.2.1)]

lemma abs_dot3_le (u v : Vec3) : |dot3 u v| ≤ norm3 u * norm3 v := by
  have hsq : |dot3 u v| ^ 2 ≤ (norm3 u * norm3 v) ^ 2 := by
    rw [sq_abs, mul_pow, norm3_sq, norm3_sq]
    exact cauchy_schwarz3 u v
  have hnn : 0 ≤ norm3 u * norm3 v := mul_nonneg (norm3_nonneg u) (norm3_nonneg v)
  nlinarith [abs_nonneg (dot3 u v)]

lemma norm3_vadd_le (u v : Vec3) : norm3 (vadd3 u v) ≤ norm3 u + norm3 v := by
  have h1 : normSq3 (vadd3 u v) = normSq3 u + 2 * dot3 u v + normSq3 v := by
    simp only [normSq3, dot3, vadd3]; ring
  have h2 : dot3 u v ≤ norm3 u * norm3 v := le_trans (le_abs_self _) (abs_dot3_le u v)
  have h3 : (norm3 (vadd3 u v)) ^ 2 ≤ (norm3 u + norm3 v) ^ 2 := by
    rw [norm3_sq, h1]
    nlinarith [norm3_sq u, norm3_sq v]
  nlinarith [norm3_nonneg (vadd3 u v), norm3_nonneg u, norm3_nonneg v]

lemma norm3_vsub_le (u v : Vec3) : norm3 (vsub3 u v) ≤ norm3 u + norm3 v := by
  have h1 : normSq3 (vsub3 u v) = normSq3 u - 2 * dot3 u v + normSq3 v := by
    simp only [normSq3, dot3, vsub3]; ring
  have h2 : -dot3 u v ≤ norm3 u * norm3 v := le_trans (neg_le_abs _) (abs_dot3_le u v)
  have h3 : (norm3 (vsub3 u v)) ^ 2 ≤ (norm3 u + norm3 v) ^ 2 := by
    rw [norm3_sq, h1]
    nlinarith [norm3_sq u, norm3_sq v]
  nlinarith [norm3_nonneg (vsub3 u v), norm3_nonneg u, norm3_nonneg v]

lemma lagrange_identity3 (u v : Vec3) :
    normSq3 (cross3 u v) + (dot3 u v) ^ 2 = normSq3 u * normSq3 v := by
  simp only [normSq3, cross3, dot3]; ring

lemma toVec3_icross3 (u v : IVec3) : toVec3 (icross3 u v) = cross3 (toVec3 u) (toVec3 v) := by
  simp only [toVec3, icross3, cross3]
  ext <;> simp

lemma idet3_cast (u v w : IVec3) : (idet3 u v w : ℝ) = det3 (toVec3 u) (toVec3 v) (toVec3 w) := by
  simp only [idet3, det3, toVec3, icross3, cross3, dot3]
  push_cast
  ring

lemma dilate3_vadd (t : Vec3) (lam : ℝ) (u v : Vec3) :
    dilate3 t lam (vadd3 u v) = vadd3 (dilate3 t lam u) (dilate3 t lam v) := by
  simp only [dilate3, vadd3, smul3, dot3]
  ext <;> ring

lemma dilate3_vsub (t : Vec3) (lam : ℝ) (u v : Vec3) :
    dilate3 t lam (vsub3 u v) = vsub3 (dilate3 t lam u) (dilate3 t lam v) := by
  simp only [dilate3, vsub3, vadd3, smul3, dot3]
  ext <;> ring

lemma dilate3_smul (t : Vec3) (lam c : ℝ) (u : Vec3) :
    dilate3 t lam (smul3 c u) = smul3 c (dilate3 t lam u) := by
  simp only [dilate3, vadd3, smul3, dot3]
  ext <;> ring

lemma normSq3_dilate3 (t : Vec3) (ht : normSq3 t = 1) (lam : ℝ) (v : Vec3) :
    normSq3 (dilate3 t lam v) = normSq3 v + (lam ^ 2 - 1) * (dot3 v t) ^ 2 := by
  have h : normSq3 (dilate3 t lam v) =
      normSq3 v + 2 * (lam - 1) * (dot3 v t) ^ 2 + (lam - 1) ^ 2 * (dot3 v t) ^ 2 * normSq3 t := by
    simp only [dilate3, vadd3, smul3, dot3, normSq3]; ring
  rw [h, ht]; ring

lemma norm3_le_norm3_dilate3 (t : Vec3) (ht : normSq3 t = 1) {lam : ℝ} (hlam : 1 ≤ lam) (v : Vec3) :
    norm3 v ≤ norm3 (dilate3 t lam v) := by
  unfold norm3
  apply Real.sqrt_le_sqrt
  rw [normSq3_dilate3 t ht lam v]
  have h1 : 0 ≤ lam ^ 2 - 1 := by nlinarith
  nlinarith [sq_nonneg (dot3 v t)]

lemma det3_dilate3 (t : Vec3) (ht : normSq3 t = 1) (lam : ℝ) (u v w : Vec3) :
    det3 (dilate3 t lam u) (dilate3 t lam v) (dilate3 t lam w) = lam * det3 u v w := by
  have h : det3 (dilate3 t lam u) (dilate3 t lam v) (dilate3 t lam w) -
      lam * det3 u v w = (1 - normSq3 t) * (1 - lam) * det3 u v w := by
    simp only [det3, dilate3, vadd3, smul3, cross3, dot3, normSq3]; ring
  rw [ht] at h; linarith

lemma cross3_dilate3_dot_t (t : Vec3) (lam : ℝ) (u v : Vec3) :
    dot3 (cross3 (dilate3 t lam u) (dilate3 t lam v)) t = dot3 (cross3 u v) t := by
  simp only [dilate3, vadd3, smul3, cross3, dot3]; ring

lemma cross3_dilate3_cross_t (t : Vec3) (ht : normSq3 t = 1) (lam : ℝ) (u v : Vec3) :
    cross3 (cross3 (dilate3 t lam u) (dilate3 t lam v)) t =
      smul3 lam (cross3 (cross3 u v) t) := by
  have h1 : (cross3 (cross3 (dilate3 t lam u) (dilate3 t lam v)) t).1 -
      (smul3 lam (cross3 (cross3 u v) t)).1 =
      (1 - normSq3 t) * (1 - lam) * (cross3 (cross3 u v) t).1 := by
    simp only [dilate3, vadd3, smul3, cross3, dot3, normSq3]; ring
  have h2 : (cross3 (cross3 (dilate3 t lam u) (dilate3 t lam v)) t).2.1 -
      (smul3 lam (cross3 (cross3 u v) t)).2.1 =
      (1 - normSq3 t) * (1 - lam) * (cross3 (cross3 u v) t).2.1 := by
    simp only [dilate3, vadd3, smul3, cross3, dot3, normSq3]; ring
  have h3 : (cross3 (cross3 (dilate3 t lam u) (dilate3 t lam v)) t).2.2 -
      (smul3 lam (cross3 (cross3 u v) t)).2.2 =
      (1 - normSq3 t) * (1 - lam) * (cross3 (cross3 u v) t).2.2 := by
    simp only [dilate3, vadd3, smul3, cross3, dot3, normSq3]; ring
  rw [ht] at h1 h2 h3
  ext <;> linarith

lemma normSq3_dilate3_le_four_sq (t : Vec3) (ht : normSq3 t = 1) {N delta : ℝ}
    (hN : 0 < N) (hd : 0 < delta) (hdN : delta ≤ N) (v : Vec3)
    (hvN : norm3 v ≤ N) (hvt : |dot3 v t| ≤ delta) :
    norm3 (dilate3 t (N / delta) v) ≤ 2 * N := by
  have hlam : 1 ≤ N / delta := (one_le_div hd).2 hdN
  have hsq : normSq3 (dilate3 t (N / delta) v) ≤ (2 * N) ^ 2 := by
    rw [normSq3_dilate3 t ht (N / delta) v]
    have hvsq : normSq3 v ≤ N ^ 2 := by
      rw [← norm3_sq]; nlinarith [norm3_nonneg v]
    have hdtsq : (dot3 v t) ^ 2 ≤ delta ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (dot3 v t)]
    have hmul : ((N / delta) ^ 2 - 1) * (dot3 v t) ^ 2 ≤ ((N / delta) ^ 2 - 1) * delta ^ 2 :=
      mul_le_mul_of_nonneg_left hdtsq (by nlinarith)
    have hsimp : ((N / delta) ^ 2 - 1) * delta ^ 2 = N ^ 2 - delta ^ 2 := by
      field_simp [ne_of_gt hd]
    nlinarith
  rw [norm3, ← Real.sqrt_sq (by linarith : 0 ≤ 2 * N)]
  exact Real.sqrt_le_sqrt hsq

lemma toVec3_ilin2 (n1 n2 : ℤ) (u1 u2 : IVec3) :
    toVec3 (ilin2 n1 n2 u1 u2) = vadd3 (smul3 (n1 : ℝ) (toVec3 u1)) (smul3 (n2 : ℝ) (toVec3 u2)) := by
  simp only [toVec3, ilin2, vadd3, smul3]
  ext <;> simp

lemma toVec3_ilin3 (n1 n2 n3 : ℤ) (u1 u2 u3 : IVec3) :
    toVec3 (ilin3 n1 n2 n3 u1 u2 u3) =
      vadd3 (vadd3 (smul3 (n1 : ℝ) (toVec3 u1)) (smul3 (n2 : ℝ) (toVec3 u2)))
            (smul3 (n3 : ℝ) (toVec3 u3)) := by
  simp only [toVec3, ilin3, vadd3, smul3]
  ext <;> simp

/-- Box of integer 3D vectors with each coordinate in [-M, M]. -/
def intBox3 (M : ℕ) : Finset IVec3 :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ)))

lemma mem_intBox3_of_norm3_le {M : ℕ} {u : IVec3} (hu : norm3 (toVec3 u) ≤ (M : ℝ)) :
    u ∈ intBox3 M := by
  have hsq : normSq3 (toVec3 u) ≤ (M : ℝ) ^ 2 := by
    rw [← norm3_sq]; nlinarith [norm3_nonneg (toVec3 u)]
  simp only [normSq3, toVec3] at hsq
  have h1 : |(u.1 : ℝ)| ≤ (M : ℝ) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u.2.1 : ℝ), sq_nonneg (u.2.2 : ℝ)]
  have h2 : |(u.2.1 : ℝ)| ≤ (M : ℝ) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u.1 : ℝ), sq_nonneg (u.2.2 : ℝ)]
  have h3 : |(u.2.2 : ℝ)| ≤ (M : ℝ) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u.1 : ℝ), sq_nonneg (u.2.1 : ℝ)]
  rw [abs_le] at h1 h2 h3
  simp only [intBox3, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
    ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩,
    ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩⟩

/-- Any finite set of integers with pairwise difference bounded by 2B has card <= 2B + 1. -/
lemma card_finset_int_diam_le (S : Finset ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(x : ℝ) - (y : ℝ)| ≤ 2 * B) :
    (S.card : ℝ) ≤ 2 * B + 1 := by
  by_cases hS : S.Nonempty
  · let m0 := S.min' hS
    have hm0 : m0 ∈ S := Finset.min'_mem S hS
    have hsub2 : S ⊆ Finset.Icc m0 (m0 + ⌊2 * B⌋) := by
      intro x hx
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le S x hx, ?_⟩
      have hdx := hdiam x hx m0 hm0
      rw [abs_le] at hdx
      have hle : ((x - m0 : ℤ) : ℝ) ≤ 2 * B := by push_cast; linarith
      have hfl : x - m0 ≤ ⌊2 * B⌋ := Int.le_floor.2 hle
      omega
    have hcard : S.card ≤ (Finset.Icc m0 (m0 + ⌊2 * B⌋)).card := Finset.card_le_card hsub2
    have hfl0 : 0 ≤ ⌊2 * B⌋ := Int.floor_nonneg.2 (by linarith)
    have hIcc : ((Finset.Icc m0 (m0 + ⌊2 * B⌋)).card : ℝ) ≤ 2 * B + 1 := by
      rw [Int.card_Icc]
      have h1 : m0 + ⌊2 * B⌋ + 1 - m0 = ⌊2 * B⌋ + 1 := by omega
      rw [h1]
      have h2 : ((⌊2 * B⌋ + 1).toNat : ℤ) = ⌊2 * B⌋ + 1 := Int.toNat_of_nonneg (by omega)
      have h3 : (((⌊2 * B⌋ + 1).toNat : ℕ) : ℝ) = (⌊2 * B⌋ : ℝ) + 1 := by exact_mod_cast h2
      rw [h3]
      linarith [Int.floor_le (2 * B)]
    exact le_trans (by exact_mod_cast hcard) hIcc
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty]; simp; linarith

/-- Real coordinates of a vector in a basis (w1, w2, w3) via Cramer's rule. -/
noncomputable def cramerCoords (w1 w2 w3 x : Vec3) : Vec3 :=
  let D := det3 w1 w2 w3
  (det3 x w2 w3 / D, det3 w1 x w3 / D, det3 w1 w2 x / D)

lemma cramer_reconstruct {w1 w2 w3 : Vec3} (hD : det3 w1 w2 w3 ≠ 0) (x : Vec3) :
    let c := cramerCoords w1 w2 w3 x
    vadd3 (vadd3 (smul3 c.1 w1) (smul3 c.2.1 w2)) (smul3 c.2.2 w3) = x := by
  intro c
  dsimp only [c, cramerCoords]
  have h1 : det3 x w2 w3 * w1.1 + det3 w1 x w3 * w2.1 + det3 w1 w2 x * w3.1 =
      det3 w1 w2 w3 * x.1 := by simp only [det3, cross3, dot3]; ring
  have h2 : det3 x w2 w3 * w1.2.1 + det3 w1 x w3 * w2.2.1 + det3 w1 w2 x * w3.2.1 =
      det3 w1 w2 w3 * x.2.1 := by simp only [det3, cross3, dot3]; ring
  have h3 : det3 x w2 w3 * w1.2.2 + det3 w1 x w3 * w2.2.2 + det3 w1 w2 x * w3.2.2 =
      det3 w1 w2 w3 * x.2.2 := by simp only [det3, cross3, dot3]; ring
  simp only [vadd3, smul3]
  ext
  · dsimp; field_simp [hD]; linarith
  · dsimp; field_simp [hD]; linarith
  · dsimp; field_simp [hD]; linarith

/-- Orthogonal projection residual of v onto the line spanned by w1 (assuming w1 != 0). -/
noncomputable def perp1 (w1 v : Vec3) : Vec3 :=
  vsub3 v (smul3 (dot3 v w1 / normSq3 w1) w1)

lemma normSq3_perp1 (w1 v : Vec3) (hw1 : normSq3 w1 ≠ 0) :
    normSq3 (perp1 w1 v) = normSq3 (cross3 w1 v) / normSq3 w1 := by
  have hexp : normSq3 (perp1 w1 v) =
      normSq3 v - 2 * (dot3 v w1 / normSq3 w1) * dot3 v w1 +
        (dot3 v w1 / normSq3 w1) ^ 2 * normSq3 w1 := by
    simp only [perp1, vsub3, smul3, normSq3, dot3]; ring
  have hlag := lagrange_identity3 w1 v
  have hcomm : dot3 w1 v = dot3 v w1 := dot3_comm w1 v
  rw [hexp, eq_div_iff hw1]
  have hsimp : (normSq3 v - 2 * (dot3 v w1 / normSq3 w1) * dot3 v w1 +
      (dot3 v w1 / normSq3 w1) ^ 2 * normSq3 w1) * normSq3 w1 =
      normSq3 w1 * normSq3 v - (dot3 v w1) ^ 2 := by
    field_simp [hw1]; ring
  rw [hsimp, ← hcomm]
  linarith

lemma norm3_perp1_le (w1 v : Vec3) (hw1 : normSq3 w1 ≠ 0) :
    norm3 (perp1 w1 v) ≤ norm3 v := by
  have hsq : normSq3 (perp1 w1 v) ≤ normSq3 v := by
    rw [normSq3_perp1 w1 v hw1]
    have hpos : 0 < normSq3 w1 := lt_of_le_of_ne (normSq3_nonneg w1) (Ne.symm hw1)
    rw [div_le_iff₀ hpos]
    have hlag := lagrange_identity3 w1 v
    nlinarith [sq_nonneg (dot3 w1 v)]
  exact Real.sqrt_le_sqrt hsq

lemma perp1_vadd_smul (w1 v : Vec3) (c : ℝ) (hw1 : normSq3 w1 ≠ 0) :
    perp1 w1 (vadd3 v (smul3 c w1)) = perp1 w1 v := by
  have hdot : dot3 (vadd3 v (smul3 c w1)) w1 = dot3 v w1 + c * normSq3 w1 := by
    simp only [vadd3, smul3, dot3, normSq3]; ring
  have hdiv : dot3 (vadd3 v (smul3 c w1)) w1 / normSq3 w1 = dot3 v w1 / normSq3 w1 + c := by
    rw [hdot]; field_simp [hw1]
  unfold perp1
  rw [hdiv]
  simp only [vadd3, vsub3, smul3]
  ext <;> dsimp <;> ring

lemma perp1_smul (w1 v : Vec3) (c : ℝ) :
    perp1 w1 (smul3 c v) = smul3 c (perp1 w1 v) := by
  simp only [perp1, vsub3, smul3, dot3]
  ext <;> dsimp <;> ring

lemma norm3_perp1_eq_zero_iff {w1 v : Vec3} (hw1 : normSq3 w1 ≠ 0) :
    norm3 (perp1 w1 v) = 0 ↔ cross3 w1 v = (0, 0, 0) := by
  rw [norm3, Real.sqrt_eq_zero (normSq3_nonneg _), normSq3_perp1 w1 v hw1, div_eq_zero_iff]
  simp [hw1, normSq3_eq_zero]

lemma smul_of_cross3_eq_zero {w1 v : Vec3} (hw1 : normSq3 w1 ≠ 0)
    (hcr : cross3 w1 v = (0, 0, 0)) :
    v = smul3 (dot3 v w1 / normSq3 w1) w1 := by
  have hp : perp1 w1 v = (0, 0, 0) := by
    rw [← norm3_eq_zero, norm3_perp1_eq_zero_iff hw1]; exact hcr
  simp only [perp1, vsub3, Prod.mk.injEq] at hp
  rcases v with ⟨a1, a2, a3⟩
  simp only [smul3, Prod.mk.injEq] at hp ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

lemma cross3_eq_zero_of_collinear {u1 uA uB : IVec3} (hu1 : u1 ≠ (0, 0, 0))
    (hA : icross3 u1 uA = (0, 0, 0)) (hB : icross3 u1 uB = (0, 0, 0)) :
    icross3 uA uB = (0, 0, 0) := by
  have hu1_r : toVec3 u1 ≠ (0, 0, 0) := mt (toVec3_eq_zero_iff u1).1 hu1
  have hsq1 : normSq3 (toVec3 u1) ≠ 0 := mt (normSq3_eq_zero _).1 hu1_r
  have hA0 : cross3 (toVec3 u1) (toVec3 uA) = (0, 0, 0) := by
    rw [← toVec3_icross3, hA]; simp [toVec3]
  have hB0 : cross3 (toVec3 u1) (toVec3 uB) = (0, 0, 0) := by
    rw [← toVec3_icross3, hB]; simp [toVec3]
  have eA := smul_of_cross3_eq_zero hsq1 hA0
  have eB := smul_of_cross3_eq_zero hsq1 hB0
  have hAB0 : cross3 (toVec3 uA) (toVec3 uB) = (0, 0, 0) := by
    rw [eA, eB]; simp only [cross3, smul3]; ext <;> dsimp <;> ring
  rw [← toVec3_icross3, toVec3_eq_zero_iff] at hAB0
  exact hAB0

lemma norm3_cross_eq_norm_mul_perp1 (w1 w2 : Vec3) (hw1 : normSq3 w1 ≠ 0) :
    norm3 (cross3 w1 w2) = norm3 w1 * norm3 (perp1 w1 w2) := by
  have hsq : (norm3 (cross3 w1 w2)) ^ 2 = (norm3 w1 * norm3 (perp1 w1 w2)) ^ 2 := by
    rw [mul_pow, norm3_sq, norm3_sq, norm3_sq, normSq3_perp1 w1 w2 hw1]
    field_simp [hw1]
  have hnn : 0 ≤ norm3 w1 * norm3 (perp1 w1 w2) :=
    mul_nonneg (norm3_nonneg w1) (norm3_nonneg (perp1 w1 w2))
  nlinarith [norm3_nonneg (cross3 w1 w2)]

/-- Private helper: given u1 != 0 and u2 with icross3 u1 u2 != 0 minimizing dilated norm
    and perp1 over a plane, prove every integer vector u in the plane is an integer linear
    combination of u1, u2. -/
private lemma plane_Z_basis_of_min (t : Vec3) (ht : normSq3 t = 1) {lam : ℝ} (hlam : 1 ≤ lam)
    (u1 u2 : IVec3) (hu1_ne : u1 ≠ (0, 0, 0)) (hu2_cr : icross3 u1 u2 ≠ (0, 0, 0))
    (hu1_min : ∀ u : IVec3, u ≠ (0, 0, 0) → idet3 u1 u2 u = 0 →
      norm3 (dilate3 t lam (toVec3 u1)) ≤ norm3 (dilate3 t lam (toVec3 u)))
    (hu2_min : ∀ u : IVec3, icross3 u1 u ≠ (0, 0, 0) → idet3 u1 u2 u = 0 →
      norm3 (perp1 (dilate3 t lam (toVec3 u1)) (dilate3 t lam (toVec3 u2))) ≤
        norm3 (perp1 (dilate3 t lam (toVec3 u1)) (dilate3 t lam (toVec3 u))))
    (u : IVec3) (hu_pl : idet3 u1 u2 u = 0) :
    ∃ n1 n2 : ℤ, u = ilin2 n1 n2 u1 u2 := by
  set w1 := dilate3 t lam (toVec3 u1) with hw1_def
  set w2 := dilate3 t lam (toVec3 u2) with hw2_def
  have hw1_ne : w1 ≠ (0, 0, 0) := by
    intro h0
    have h1 := norm3_le_norm3_dilate3 t ht hlam (toVec3 u1)
    rw [← hw1_def, h0] at h1
    have hz : norm3 (toVec3 u1) = 0 :=
      le_antisymm (by simpa [norm3, normSq3] using h1) (norm3_nonneg _)
    rw [norm3_eq_zero, toVec3_eq_zero_iff] at hz
    exact hu1_ne hz
  have hw1_sq_ne : normSq3 w1 ≠ 0 := mt (normSq3_eq_zero w1).1 hw1_ne
  have hw1_pos : 0 < norm3 w1 :=
    lt_of_le_of_ne (norm3_nonneg w1) (Ne.symm (mt (norm3_eq_zero w1).1 hw1_ne))
  let u3 : IVec3 := icross3 u1 u2
  have hD_ne : det3 (toVec3 u1) (toVec3 u2) (toVec3 u3) ≠ 0 := by
    unfold det3; rw [← toVec3_icross3]
    change normSq3 (toVec3 u3) ≠ 0
    rw [ne_eq, normSq3_eq_zero, toVec3_eq_zero_iff]
    exact hu2_cr
  have hpw2_pos : 0 < norm3 (perp1 w1 w2) := by
    apply lt_of_le_of_ne (norm3_nonneg _)
    intro h0; rw [eq_comm, norm3_perp1_eq_zero_iff hw1_sq_ne] at h0
    have hd0 : det3 w1 w2 (dilate3 t lam (toVec3 u3)) = 0 := by
      unfold det3; rw [h0]; simp [dot3]
    rw [hw1_def, hw2_def, det3_dilate3 t ht lam] at hd0
    exact hD_ne ((mul_eq_zero.1 hd0).resolve_left (by linarith))
  have hu_det : det3 (toVec3 u1) (toVec3 u2) (toVec3 u) = 0 := by
    rw [← idet3_cast, hu_pl]; simp
  let cr := cramerCoords (toVec3 u1) (toVec3 u2) (toVec3 u3) (toVec3 u)
  have hcr3 : cr.2.2 = 0 := by simp only [cr, cramerCoords, hu_det, zero_div]
  have hrec := cramer_reconstruct hD_ne (toVec3 u)
  dsimp only at hrec; rw [hcr3] at hrec
  have hu_lin : toVec3 u = vadd3 (smul3 cr.1 (toVec3 u1)) (smul3 cr.2.1 (toVec3 u2)) := by
    have h0 : smul3 (0 : ℝ) (toVec3 u3) = (0, 0, 0) := by simp [smul3]
    rw [h0] at hrec
    have hv0 : ∀ v : Vec3, vadd3 v (0, 0, 0) = v := by rintro ⟨a, b, c⟩; simp [vadd3]
    rw [hv0] at hrec; exact hrec.symm
  let n1 : ℤ := ⌊cr.1⌋
  let n2 : ℤ := ⌊cr.2.1⌋
  let rem : IVec3 := ilin3 1 (-n1) (-n2) u u1 u2
  have hrem_pl : idet3 u1 u2 rem = 0 := by
    have h : idet3 u1 u2 (ilin3 1 (-n1) (-n2) u u1 u2) =
        idet3 u1 u2 u - n1 * idet3 u1 u2 u1 - n2 * idet3 u1 u2 u2 := by
      simp only [idet3, ilin3, icross3]; ring
    have h1 : idet3 u1 u2 u1 = 0 := by simp only [idet3, icross3]; ring
    have h2 : idet3 u1 u2 u2 = 0 := by simp only [idet3, icross3]; ring
    rw [h, hu_pl, h1, h2]; ring
  have hrem_vec : toVec3 rem =
      vadd3 (smul3 (cr.1 - (n1 : ℝ)) (toVec3 u1)) (smul3 (cr.2.1 - (n2 : ℝ)) (toVec3 u2)) := by
    rw [toVec3_ilin3, hu_lin]; simp only [vadd3, smul3]; ext <;> dsimp <;> push_cast <;> ring
  have hr2_0 : cr.2.1 - (n2 : ℝ) = 0 := by
    by_contra hne
    have hpos : 0 < cr.2.1 - (n2 : ℝ) :=
      lt_of_le_of_ne (by linarith [Int.floor_le cr.2.1]) (Ne.symm hne)
    have hlt1 : cr.2.1 - (n2 : ℝ) < 1 := by linarith [Int.lt_floor_add_one cr.2.1]
    have hrem_cr : icross3 u1 rem ≠ (0, 0, 0) := by
      intro h0
      have h0r : cross3 (toVec3 u1) (toVec3 rem) = (0, 0, 0) := by
        rw [← toVec3_icross3, h0]; simp [toVec3]
      rw [hrem_vec] at h0r
      have hsim : cross3 (toVec3 u1)
          (vadd3 (smul3 (cr.1 - (n1 : ℝ)) (toVec3 u1)) (smul3 (cr.2.1 - (n2 : ℝ)) (toVec3 u2))) =
          smul3 (cr.2.1 - (n2 : ℝ)) (cross3 (toVec3 u1) (toVec3 u2)) := by
        simp only [cross3, vadd3, smul3]; ext <;> dsimp <;> ring
      rw [hsim] at h0r
      have hc0 : cross3 (toVec3 u1) (toVec3 u2) = (0, 0, 0) := by
        rcases h : cross3 (toVec3 u1) (toVec3 u2) with ⟨a, b, c⟩
        rw [h] at h0r
        simp only [smul3, Prod.mk.injEq, mul_eq_zero, hne, false_or] at h0r
        simp [h0r]
      rw [← toVec3_icross3, toVec3_eq_zero_iff] at hc0
      exact hu2_cr hc0
    have hdrem : dilate3 t lam (toVec3 rem) =
        vadd3 (smul3 (cr.2.1 - (n2 : ℝ)) w2) (smul3 (cr.1 - (n1 : ℝ)) w1) := by
      rw [hrem_vec, dilate3_vadd, dilate3_smul, dilate3_smul]
      simp only [vadd3, hw1_def, hw2_def]; ext <;> dsimp <;> ring
    have hmin2 : norm3 (perp1 w1 w2) ≤ norm3 (perp1 w1 (dilate3 t lam (toVec3 rem))) :=
      hu2_min rem hrem_cr hrem_pl
    rw [hdrem, perp1_vadd_smul w1 _ _ hw1_sq_ne, perp1_smul, norm3_smul, abs_of_pos hpos] at hmin2
    nlinarith
  have hr1_0 : cr.1 - (n1 : ℝ) = 0 := by
    by_contra hne
    have hpos : 0 < cr.1 - (n1 : ℝ) :=
      lt_of_le_of_ne (by linarith [Int.floor_le cr.1]) (Ne.symm hne)
    have hlt1 : cr.1 - (n1 : ℝ) < 1 := by linarith [Int.lt_floor_add_one cr.1]
    have hrem_ne : rem ≠ (0, 0, 0) := by
      intro h0
      have h0r : toVec3 rem = (0, 0, 0) := by rw [h0]; simp [toVec3]
      rw [hrem_vec, hr2_0] at h0r
      have hsim : vadd3 (smul3 (cr.1 - (n1 : ℝ)) (toVec3 u1)) (smul3 (0 : ℝ) (toVec3 u2)) =
          smul3 (cr.1 - (n1 : ℝ)) (toVec3 u1) := by
        simp only [vadd3, smul3]; ext <;> dsimp <;> ring
      rw [hsim] at h0r
      have hu1_0 : toVec3 u1 = (0, 0, 0) := by
        rcases h : toVec3 u1 with ⟨a, b, c⟩
        rw [h] at h0r
        simp only [smul3, Prod.mk.injEq, mul_eq_zero, hne, false_or] at h0r
        simp [h0r]
      rw [toVec3_eq_zero_iff] at hu1_0
      exact hu1_ne hu1_0
    have hdrem : dilate3 t lam (toVec3 rem) = smul3 (cr.1 - (n1 : ℝ)) w1 := by
      rw [hrem_vec, hr2_0]
      have hsim : vadd3 (smul3 (cr.1 - (n1 : ℝ)) (toVec3 u1)) (smul3 (0 : ℝ) (toVec3 u2)) =
          smul3 (cr.1 - (n1 : ℝ)) (toVec3 u1) := by
        simp only [vadd3, smul3]; ext <;> dsimp <;> ring
      rw [hsim, dilate3_smul, hw1_def]
    have hmin1 : norm3 w1 ≤ norm3 (dilate3 t lam (toVec3 rem)) := hu1_min rem hrem_ne hrem_pl
    rw [hdrem, norm3_smul, abs_of_pos hpos] at hmin1
    nlinarith
  have hrem_zero : rem = (0, 0, 0) := by
    rw [← toVec3_eq_zero_iff, hrem_vec, hr1_0, hr2_0]; simp [vadd3, smul3]
  refine ⟨n1, n2, ?_⟩
  simp only [rem, ilin3, Prod.mk.injEq] at hrem_zero
  rcases u with ⟨a, b, c⟩
  simp only [ilin2, Prod.mk.injEq]
  exact ⟨by linarith [hrem_zero.1], by linarith [hrem_zero.2.1], by linarith [hrem_zero.2.2]⟩

/-- Private helper: if S is a finite set of IVec3 inside a coset u0 + (Z*u1 + Z*u2)
    with dilated norm <= 2N, then S.card <= (6N / h2) * (6N / h1). -/
private lemma card_coset_plane_le (t : Vec3) (ht : normSq3 t = 1) {lam N : ℝ}
    (hlam : 1 ≤ lam) (hN : 0 < N) (u1 u2 u0 : IVec3) (h12_cr : icross3 u1 u2 ≠ (0, 0, 0))
    (hu1_le : norm3 (dilate3 t lam (toVec3 u1)) ≤ 2 * N)
    (hu2_le : norm3 (perp1 (dilate3 t lam (toVec3 u1)) (dilate3 t lam (toVec3 u2))) ≤ 2 * N)
    (S : Finset IVec3)
    (hS_dil : ∀ u ∈ S, norm3 (dilate3 t lam (toVec3 u)) ≤ 2 * N)
    (hS_coset : ∀ u ∈ S, ∃ n1 n2 : ℤ,
      (u.1 - u0.1, u.2.1 - u0.2.1, u.2.2 - u0.2.2) = ilin2 n1 n2 u1 u2) :
    (S.card : ℝ) ≤
      (6 * N / norm3 (perp1 (dilate3 t lam (toVec3 u1)) (dilate3 t lam (toVec3 u2)))) *
      (6 * N / norm3 (dilate3 t lam (toVec3 u1))) := by
  set w1 := dilate3 t lam (toVec3 u1) with hw1_def
  set w2 := dilate3 t lam (toVec3 u2) with hw2_def
  set h1 := norm3 w1
  set h2 := norm3 (perp1 w1 w2)
  have hu1_ne : u1 ≠ (0, 0, 0) := by
    intro h; rw [h] at h12_cr; simp [icross3] at h12_cr
  have hw1_ne : w1 ≠ (0, 0, 0) := by
    intro h0
    have h := norm3_le_norm3_dilate3 t ht hlam (toVec3 u1)
    rw [← hw1_def, h0] at h
    have hz : norm3 (toVec3 u1) = 0 :=
      le_antisymm (by simpa [norm3, normSq3] using h) (norm3_nonneg _)
    rw [norm3_eq_zero, toVec3_eq_zero_iff] at hz; exact hu1_ne hz
  have hw1_sq_ne : normSq3 w1 ≠ 0 := mt (normSq3_eq_zero w1).1 hw1_ne
  have hw1_pos : 0 < h1 :=
    lt_of_le_of_ne (norm3_nonneg w1) (Ne.symm (mt (norm3_eq_zero w1).1 hw1_ne))
  have hpw2_pos : 0 < h2 := by
    apply lt_of_le_of_ne (norm3_nonneg _)
    intro h0; rw [eq_comm, norm3_perp1_eq_zero_iff hw1_sq_ne] at h0
    have hd0 : det3 w1 w2 (dilate3 t lam (toVec3 (icross3 u1 u2))) = 0 := by
      unfold det3; rw [h0]; simp [dot3]
    rw [hw1_def, hw2_def, det3_dilate3 t ht lam] at hd0
    have h0' : det3 (toVec3 u1) (toVec3 u2) (toVec3 (icross3 u1 u2)) = 0 :=
      (mul_eq_zero.1 hd0).resolve_left (by linarith)
    unfold det3 at h0'; rw [← toVec3_icross3] at h0'
    change normSq3 (toVec3 (icross3 u1 u2)) = 0 at h0'
    rw [normSq3_eq_zero, toVec3_eq_zero_iff] at h0'
    exact h12_cr h0'
  let fn1 : IVec3 → ℤ := fun u => if h : u ∈ S then (hS_coset u h).choose else 0
  let fn2 : IVec3 → ℤ := fun u => if h : u ∈ S then (hS_coset u h).choose_spec.choose else 0
  have hfn_eq : ∀ u ∈ S, (u.1 - u0.1, u.2.1 - u0.2.1, u.2.2 - u0.2.2) =
      ilin2 (fn1 u) (fn2 u) u1 u2 := by
    intro u hu
    have h1 : fn1 u = (hS_coset u hu).choose := by simp [fn1, hu]
    have h2 : fn2 u = (hS_coset u hu).choose_spec.choose := by simp [fn2, hu]
    rw [h1, h2]
    exact (hS_coset u hu).choose_spec.choose_spec
  let N2set := S.image fn2
  have hN2_card : (N2set.card : ℝ) ≤ 6 * N / h2 := by
    have hdiam2 : ∀ x ∈ N2set, ∀ y ∈ N2set, |(x : ℝ) - (y : ℝ)| ≤ 2 * (2 * N / h2) := by
      intro x hx y hy
      obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.1 hy
      have hdiff : (ux.1 - uy.1, ux.2.1 - uy.2.1, ux.2.2 - uy.2.2) =
          ilin2 (fn1 ux - fn1 uy) (fn2 ux - fn2 uy) u1 u2 := by
        have hx' := hfn_eq ux hux; have hy' := hfn_eq uy huy
        simp only [ilin2, Prod.mk.injEq] at hx' hy' ⊢
        exact ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2.1, hy'.2.1],
          by linarith [hx'.2.2, hy'.2.2]⟩
      have hdv : vsub3 (dilate3 t lam (toVec3 ux)) (dilate3 t lam (toVec3 uy)) =
          vadd3 (smul3 ((fn2 ux : ℝ) - (fn2 uy : ℝ)) w2)
                (smul3 ((fn1 ux : ℝ) - (fn1 uy : ℝ)) w1) := by
        rw [← dilate3_vsub]
        have hsub : vsub3 (toVec3 ux) (toVec3 uy) =
            toVec3 (ux.1 - uy.1, ux.2.1 - uy.2.1, ux.2.2 - uy.2.2) := by
          simp only [vsub3, toVec3]; ext <;> simp
        rw [hsub, hdiff, toVec3_ilin2, dilate3_vadd, dilate3_smul, dilate3_smul]
        simp only [vadd3, smul3, hw1_def, hw2_def]; ext <;> dsimp <;> push_cast <;> ring
      have hnorm_diff : norm3 (vsub3 (dilate3 t lam (toVec3 ux)) (dilate3 t lam (toVec3 uy))) ≤ 4 * N :=
        le_trans (norm3_vsub_le _ _) (by linarith [hS_dil ux hux, hS_dil uy huy])
      have hle_p := norm3_perp1_le w1
        (vsub3 (dilate3 t lam (toVec3 ux)) (dilate3 t lam (toVec3 uy))) hw1_sq_ne
      rw [hdv, perp1_vadd_smul w1 _ _ hw1_sq_ne, perp1_smul, norm3_smul] at hle_p
      have hmul : |(fn2 ux : ℝ) - (fn2 uy : ℝ)| * h2 ≤ 4 * N := by
        rw [← hdv] at hle_p
        change |(fn2 ux : ℝ) - (fn2 uy : ℝ)| * h2 ≤ _ at hle_p
        linarith
      have : 2 * (2 * N / h2) * h2 = 4 * N := by field_simp [ne_of_gt hpw2_pos]; ring
      nlinarith
    have hc := card_finset_int_diam_le N2set (by positivity : 0 ≤ 2 * N / h2) hdiam2
    have h1_le : 1 ≤ 2 * N / h2 := (one_le_div hpw2_pos).2 hu2_le
    linarith [show 2 * (2 * N / h2) + 2 * N / h2 = 6 * N / h2 by ring]
  have hN1_card : ∀ n2 ∈ N2set, ((S.filter (fun u => fn2 u = n2)).card : ℝ) ≤ 6 * N / h1 := by
    intro n2 _
    let F2 := S.filter (fun u => fn2 u = n2)
    have hinj : Set.InjOn fn1 (F2 : Set IVec3) := by
      intro ux hux uy huy hfn1_eq
      have huxS : ux ∈ S := (Finset.mem_filter.1 hux).1
      have huyS : uy ∈ S := (Finset.mem_filter.1 huy).1
      have hx' := hfn_eq ux huxS; have hy' := hfn_eq uy huyS
      rw [hfn1_eq, (Finset.mem_filter.1 hux).2] at hx'
      rw [(Finset.mem_filter.1 huy).2] at hy'
      have heq := hx'.trans hy'.symm
      rcases ux with ⟨x1, x2, x3⟩; rcases uy with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨by omega, by omega, by omega⟩
    rw [← Finset.card_image_of_injOn hinj]
    let N1set := F2.image fn1
    have hdiam1 : ∀ x ∈ N1set, ∀ y ∈ N1set, |(x : ℝ) - (y : ℝ)| ≤ 2 * (2 * N / h1) := by
      intro x hx y hy
      obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.1 hy
      have huxS : ux ∈ S := (Finset.mem_filter.1 hux).1
      have huyS : uy ∈ S := (Finset.mem_filter.1 huy).1
      have hdiff : (ux.1 - uy.1, ux.2.1 - uy.2.1, ux.2.2 - uy.2.2) =
          ilin2 (fn1 ux - fn1 uy) 0 u1 u2 := by
        have hx' := hfn_eq ux huxS; have hy' := hfn_eq uy huyS
        rw [(Finset.mem_filter.1 hux).2] at hx'
        rw [(Finset.mem_filter.1 huy).2] at hy'
        simp only [ilin2, Prod.mk.injEq] at hx' hy' ⊢
        exact ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2.1, hy'.2.1],
          by linarith [hx'.2.2, hy'.2.2]⟩
      have hdv : vsub3 (dilate3 t lam (toVec3 ux)) (dilate3 t lam (toVec3 uy)) =
          smul3 ((fn1 ux : ℝ) - (fn1 uy : ℝ)) w1 := by
        rw [← dilate3_vsub]
        have hsub : vsub3 (toVec3 ux) (toVec3 uy) =
            toVec3 (ux.1 - uy.1, ux.2.1 - uy.2.1, ux.2.2 - uy.2.2) := by
          simp only [vsub3, toVec3]; ext <;> simp
        rw [hsub, hdiff, toVec3_ilin2, dilate3_vadd, dilate3_smul, dilate3_smul]
        simp only [vadd3, smul3, hw1_def]; ext <;> dsimp <;> push_cast <;> ring
      have hnorm_diff : norm3 (vsub3 (dilate3 t lam (toVec3 ux)) (dilate3 t lam (toVec3 uy))) ≤ 4 * N :=
        le_trans (norm3_vsub_le _ _) (by linarith [hS_dil ux huxS, hS_dil uy huyS])
      rw [hdv, norm3_smul] at hnorm_diff
      have : 2 * (2 * N / h1) * h1 = 4 * N := by field_simp [ne_of_gt hw1_pos]; ring
      nlinarith
    have hc := card_finset_int_diam_le N1set (by positivity : 0 ≤ 2 * N / h1) hdiam1
    have h1_le : 1 ≤ 2 * N / h1 := (one_le_div hw1_pos).2 hu1_le
    linarith [show 2 * (2 * N / h1) + 2 * N / h1 = 6 * N / h1 by ring]
  have hS_sum : (S.card : ℝ) = ∑ n2 ∈ N2set, ((S.filter (fun u => fn2 u = n2)).card : ℝ) := by
    have hnat : S.card = ∑ n2 ∈ N2set, (S.filter (fun u => fn2 u = n2)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fn2) (fun u hu => Finset.mem_image_of_mem fn2 hu)
    exact_mod_cast hnat
  rw [hS_sum]
  calc ∑ n2 ∈ N2set, ((S.filter (fun u => fn2 u = n2)).card : ℝ)
      ≤ ∑ _n2 ∈ N2set, (6 * N / h1) := Finset.sum_le_sum hN1_card
    _ = (N2set.card : ℝ) * (6 * N / h1) := by simp
    _ ≤ (6 * N / h2) * (6 * N / h1) := mul_le_mul_of_nonneg_right hN2_card (by positivity)

/-- 2D reduced basis helper: given two linearly independent integer vectors uA, uB
    with dilated norm <= R, extract a Z-basis (u1, u2) of Z^3 cap span(uA, uB). -/
lemma exists_plane_Z_basis (t : Vec3) (ht : normSq3 t = 1) {lam R : ℝ}
    (hlam : 1 ≤ lam) (hR : 0 < R)
    (uA uB : IVec3) (hAB : icross3 uA uB ≠ (0, 0, 0))
    (huA : norm3 (dilate3 t lam (toVec3 uA)) ≤ R)
    (huB : norm3 (dilate3 t lam (toVec3 uB)) ≤ R) :
    ∃ u1 u2 : IVec3,
      icross3 u1 u2 ≠ (0, 0, 0) ∧
      norm3 (dilate3 t lam (toVec3 u1)) ≤ R ∧
      norm3 (perp1 (dilate3 t lam (toVec3 u1)) (dilate3 t lam (toVec3 u2))) ≤ R ∧
      (∀ u : IVec3, idet3 uA uB u = 0 ↔ idet3 u1 u2 u = 0) ∧
      (∀ u : IVec3, idet3 u1 u2 u = 0 → ∃ n1 n2 : ℤ, u = ilin2 n1 n2 u1 u2) := by
  let M : ℕ := ⌈3 * R⌉₊
  have hM3 : 3 * R ≤ (M : ℝ) := Nat.le_ceil (3 * R)
  let P0 : Finset IVec3 := (intBox3 M).filter (fun u =>
    u ≠ (0, 0, 0) ∧ idet3 uA uB u = 0 ∧ norm3 (dilate3 t lam (toVec3 u)) ≤ R)
  have huA_ne : uA ≠ (0, 0, 0) := by intro h; rw [h] at hAB; simp [icross3] at hAB
  have huA_det : idet3 uA uB uA = 0 := by simp only [idet3, icross3]; ring
  have hP0_ne : P0.Nonempty := ⟨uA, by
    simp only [P0, Finset.mem_filter]
    refine ⟨mem_intBox3_of_norm3_le ?_, huA_ne, huA_det, huA⟩
    linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 uA)]⟩
  obtain ⟨u1, hu1_mem, hu1_min⟩ :=
    Finset.exists_min_image P0 (fun u => norm3 (dilate3 t lam (toVec3 u))) hP0_ne
  simp only [P0, Finset.mem_filter] at hu1_mem
  rcases hu1_mem with ⟨_, hu1_ne, hu1_pl, hu1_le⟩
  set w1 := dilate3 t lam (toVec3 u1) with hw1_def
  have hw1_ne : w1 ≠ (0, 0, 0) := by
    intro h0
    have h := norm3_le_norm3_dilate3 t ht hlam (toVec3 u1)
    rw [← hw1_def, h0] at h
    have hz : norm3 (toVec3 u1) = 0 :=
      le_antisymm (by simpa [norm3, normSq3] using h) (norm3_nonneg _)
    rw [norm3_eq_zero, toVec3_eq_zero_iff] at hz; exact hu1_ne hz
  have hw1_sq_ne : normSq3 w1 ≠ 0 := mt (normSq3_eq_zero w1).1 hw1_ne
  have hu1_gmin : ∀ u : IVec3, u ≠ (0, 0, 0) → idet3 uA uB u = 0 →
      norm3 w1 ≤ norm3 (dilate3 t lam (toVec3 u)) := by
    intro u hu_ne hu_pl
    by_cases hle : norm3 (dilate3 t lam (toVec3 u)) ≤ R
    · apply hu1_min
      simp only [P0, Finset.mem_filter]
      refine ⟨mem_intBox3_of_norm3_le ?_, hu_ne, hu_pl, hle⟩
      linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u)]
    · push Not at hle; linarith
  have hex_off : ∃ u0 : IVec3, idet3 uA uB u0 = 0 ∧ icross3 u1 u0 ≠ (0, 0, 0) ∧
      norm3 (dilate3 t lam (toVec3 u0)) ≤ R := by
    by_cases h1 : icross3 u1 uA ≠ (0, 0, 0)
    · exact ⟨uA, huA_det, h1, huA⟩
    · push Not at h1
      have huB_det : idet3 uA uB uB = 0 := by simp only [idet3, icross3]; ring
      exact ⟨uB, huB_det, fun h2 => hAB (cross3_eq_zero_of_collinear hu1_ne h1 h2), huB⟩
  let P1 : Finset IVec3 := (intBox3 M).filter (fun u =>
    idet3 uA uB u = 0 ∧ icross3 u1 u ≠ (0, 0, 0) ∧
      norm3 (dilate3 t lam (toVec3 u)) ≤ 3 * R)
  have hP1_ne : P1.Nonempty := by
    obtain ⟨u0, hu0_pl, hu0_cr, hu0_le⟩ := hex_off
    refine ⟨u0, ?_⟩
    simp only [P1, Finset.mem_filter]
    refine ⟨mem_intBox3_of_norm3_le ?_, hu0_pl, hu0_cr, by linarith⟩
    linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u0)]
  obtain ⟨u2, hu2_mem, hu2_min⟩ :=
    Finset.exists_min_image P1 (fun u => norm3 (perp1 w1 (dilate3 t lam (toVec3 u)))) hP1_ne
  simp only [P1, Finset.mem_filter] at hu2_mem
  rcases hu2_mem with ⟨_, hu2_pl, hu2_cr, _⟩
  set w2 := dilate3 t lam (toVec3 u2) with hw2_def
  have hu2_perp_le : norm3 (perp1 w1 w2) ≤ R := by
    obtain ⟨u0, hu0_pl, hu0_cr, hu0_le⟩ := hex_off
    have hu0_mem : u0 ∈ P1 := by
      simp only [P1, Finset.mem_filter]
      refine ⟨mem_intBox3_of_norm3_le ?_, hu0_pl, hu0_cr, by linarith⟩
      linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u0)]
    exact le_trans (hu2_min u0 hu0_mem)
      (le_trans (norm3_perp1_le w1 _ hw1_sq_ne) hu0_le)
  have hu2_gmin : ∀ u : IVec3, idet3 uA uB u = 0 → icross3 u1 u ≠ (0, 0, 0) →
      norm3 (perp1 w1 w2) ≤ norm3 (perp1 w1 (dilate3 t lam (toVec3 u))) := by
    intro u hu_pl hu_cr
    by_cases hle : norm3 (perp1 w1 (dilate3 t lam (toVec3 u))) ≤ R
    · set c := dot3 (dilate3 t lam (toVec3 u)) w1 / normSq3 w1
      set k : ℤ := ⌊c⌋
      let u' : IVec3 := ilin2 1 (-k) u u1
      have hu'_pl : idet3 uA uB u' = 0 := by
        have h : idet3 uA uB (ilin2 1 (-k) u u1) = idet3 uA uB u - k * idet3 uA uB u1 := by
          simp only [idet3, ilin2, icross3]; ring
        rw [h, hu_pl, hu1_pl]; ring
      have hu'_cr : icross3 u1 u' ≠ (0, 0, 0) := by
        have h : icross3 u1 (ilin2 1 (-k) u u1) = icross3 u1 u := by
          simp only [icross3, ilin2]; ext <;> ring
        rw [h]; exact hu_cr
      have hdu' : dilate3 t lam (toVec3 u') =
          vadd3 (dilate3 t lam (toVec3 u)) (smul3 (-(k : ℝ)) w1) := by
        rw [toVec3_ilin2, dilate3_vadd, dilate3_smul, dilate3_smul]
        simp [smul3, hw1_def]
      have hperp_eq : perp1 w1 (dilate3 t lam (toVec3 u')) =
          perp1 w1 (dilate3 t lam (toVec3 u)) := by
        rw [hdu', perp1_vadd_smul w1 _ _ hw1_sq_ne]
      have hnorm_u' : norm3 (dilate3 t lam (toVec3 u')) ≤ 3 * R := by
        have hdecomp : dilate3 t lam (toVec3 u') =
            vadd3 (perp1 w1 (dilate3 t lam (toVec3 u))) (smul3 (c - (k : ℝ)) w1) := by
          rw [hdu']; simp only [perp1, vadd3, vsub3, smul3]; ext <;> dsimp <;> ring
        rw [hdecomp]
        have htri := norm3_vadd_le (perp1 w1 (dilate3 t lam (toVec3 u))) (smul3 (c - (k : ℝ)) w1)
        rw [norm3_smul] at htri
        have hck : |c - (k : ℝ)| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [Int.floor_le c], by linarith [Int.lt_floor_add_one c]⟩
        have hmul : |c - (k : ℝ)| * norm3 w1 ≤ 1 * norm3 w1 :=
          mul_le_mul_of_nonneg_right hck (norm3_nonneg w1)
        linarith
      have hu'_mem : u' ∈ P1 := by
        simp only [P1, Finset.mem_filter]
        refine ⟨mem_intBox3_of_norm3_le ?_, hu'_pl, hu'_cr, hnorm_u'⟩
        linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u')]
      have hmin := hu2_min u' hu'_mem
      rw [hperp_eq] at hmin; exact hmin
    · push Not at hle; linarith
  -- Plane equivalence: cross3 uA uB and cross3 u1 u2 are nonzero parallel vectors!
  have hplane_iff : ∀ u : IVec3, idet3 uA uB u = 0 ↔ idet3 u1 u2 u = 0 := by
    set nAB := cross3 (toVec3 uA) (toVec3 uB)
    set n12 := cross3 (toVec3 u1) (toVec3 u2)
    have hnAB_ne : nAB ≠ (0, 0, 0) := by
      dsimp only [nAB]; rw [← toVec3_icross3, ne_eq, toVec3_eq_zero_iff]; exact hAB
    have hn12_ne : n12 ≠ (0, 0, 0) := by
      dsimp only [n12]; rw [← toVec3_icross3, ne_eq, toVec3_eq_zero_iff]; exact hu2_cr
    have h1_dot : dot3 nAB (toVec3 u1) = 0 := by
      change det3 (toVec3 uA) (toVec3 uB) (toVec3 u1) = 0
      rw [← idet3_cast, hu1_pl]; simp
    have h2_dot : dot3 nAB (toVec3 u2) = 0 := by
      change det3 (toVec3 uA) (toVec3 uB) (toVec3 u2) = 0
      rw [← idet3_cast, hu2_pl]; simp
    have hpar : cross3 nAB n12 = (0, 0, 0) := by
      have hid : cross3 nAB n12 =
          vsub3 (smul3 (dot3 nAB (toVec3 u2)) (toVec3 u1))
                (smul3 (dot3 nAB (toVec3 u1)) (toVec3 u2)) := by
        simp only [n12, cross3, vsub3, smul3, dot3]; ext <;> dsimp <;> ring
      rw [hid, h1_dot, h2_dot]; simp [vsub3, smul3]
    have hnAB_sq : normSq3 nAB ≠ 0 := mt (normSq3_eq_zero nAB).1 hnAB_ne
    have heq := smul_of_cross3_eq_zero hnAB_sq hpar
    set s := dot3 n12 nAB / normSq3 nAB
    have hs_ne : s ≠ 0 := by
      intro hs0; apply hn12_ne; rw [heq, hs0]; simp [smul3]
    intro u
    have hcast : (idet3 u1 u2 u : ℝ) = s * (idet3 uA uB u : ℝ) := by
      rw [idet3_cast, idet3_cast]
      change dot3 n12 (toVec3 u) = s * dot3 nAB (toVec3 u)
      rw [heq, dot3_smul_left]
    constructor
    · intro h0; rw [h0] at hcast; simp at hcast; exact_mod_cast hcast
    · intro h0; rw [h0] at hcast; simp only [Int.cast_zero, eq_comm, mul_eq_zero] at hcast
      exact_mod_cast (hcast.resolve_left hs_ne)
  refine ⟨u1, u2, hu2_cr, hu1_le, hu2_perp_le, hplane_iff, ?_⟩
  intro u hu
  exact plane_Z_basis_of_min t ht hlam u1 u2 hu1_ne hu2_cr
    (fun v hv1 hv2 => hu1_gmin v hv1 ((hplane_iff v).2 hv2))
    (fun v hv1 hv2 => hu2_gmin v ((hplane_iff v).2 hv2) hv1) u hu

/-- Lemma 13.2 (Geometry of numbers in Z^3):
    If the thickened disc R = {v in R^3 : norm3 v <= N, |dot3 v t| <= delta}
    (for unit vector t and N >= 1, 0 < delta <= N) contains at least delta * K * N^2
    integer points with K >= 800, then there is a rank <= 2 sublattice (given by
    either a single line or a 2D plane idet3 u1 u2 u = 0 with Z-basis u1, u2)
    containing at least (delta * K * N^2) / 2 of these points. -/
theorem geometry_of_numbers_3d (t : Vec3) (ht : normSq3 t = 1)
    {N delta K : ℝ} (hN : 1 ≤ N) (hd : 0 < delta) (hdN : delta ≤ N) (hK : 800 ≤ K)
    (S : Finset IVec3)
    (hS : ∀ u ∈ S, norm3 (toVec3 u) ≤ N ∧ |dot3 (toVec3 u) t| ≤ delta)
    (hcard : delta * K * N ^ 2 ≤ (S.card : ℝ)) :
    ∃ u1 u2 : IVec3,
      ((S.filter (fun u => idet3 u1 u2 u = 0)).card : ℝ) ≥ delta * K * N ^ 2 / 2 ∧
      (icross3 u1 u2 = (0, 0, 0) → ∀ uA ∈ S, ∀ uB ∈ S, icross3 uA uB = (0, 0, 0)) ∧
      (icross3 u1 u2 ≠ (0, 0, 0) →
        norm3 (dilate3 t (N / delta) (toVec3 u1)) ≤ 2 * N ∧
        norm3 (perp1 (dilate3 t (N / delta) (toVec3 u1))
                     (dilate3 t (N / delta) (toVec3 u2))) ≤ 2 * N ∧
        ∀ u : IVec3, idet3 u1 u2 u = 0 → ∃ n1 n2 : ℤ, u = ilin2 n1 n2 u1 u2) := by
  set lam := N / delta with hlam_def
  have hlam : 1 ≤ lam := (one_le_div hd).2 hdN
  have hN_pos : 0 < N := by linarith
  have hS_dil : ∀ u ∈ S, norm3 (dilate3 t lam (toVec3 u)) ≤ 2 * N := fun u hu =>
    normSq3_dilate3_le_four_sq t ht hN_pos hd hdN (toVec3 u) (hS u hu).1 (hS u hu).2
  by_cases hlin : ∃ uA ∈ S, ∃ uB ∈ S, icross3 uA uB ≠ (0, 0, 0)
  · obtain ⟨uA, huA_S, uB, huB_S, hAB⟩ := hlin
    by_cases hall : ∀ u ∈ S, idet3 uA uB u = 0
    · obtain ⟨u1, u2, h12_cr, h1_le, h2_le, hiff, hbasis⟩ :=
        exists_plane_Z_basis t ht hlam (by linarith : 0 < 2 * N) uA uB hAB
          (hS_dil uA huA_S) (hS_dil uB huB_S)
      refine ⟨u1, u2, ?_, fun h0 => False.elim (h12_cr h0), fun _ => ⟨h1_le, h2_le, hbasis⟩⟩
      have hfilt : S.filter (fun u => idet3 u1 u2 u = 0) = S := by
        rw [Finset.filter_eq_self]
        exact fun u hu => (hiff u).1 (hall u hu)
      rw [hfilt]; nlinarith [show 0 ≤ delta * K * N ^ 2 by positivity]
    · push Not at hall
      let M : ℕ := ⌈6 * N⌉₊
      have hM6 : 6 * N ≤ (M : ℝ) := Nat.le_ceil (6 * N)
      let B0 : Finset IVec3 := (intBox3 M).filter (fun u =>
        u ≠ (0, 0, 0) ∧ norm3 (dilate3 t lam (toVec3 u)) ≤ 2 * N)
      have huA_ne : uA ≠ (0, 0, 0) := by intro h; rw [h] at hAB; simp [icross3] at hAB
      have hB0_ne : B0.Nonempty := ⟨uA, by
        simp only [B0, Finset.mem_filter]
        refine ⟨mem_intBox3_of_norm3_le ?_, huA_ne, hS_dil uA huA_S⟩
        linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 uA), hS_dil uA huA_S]⟩
      obtain ⟨u1, hu1_mem, hu1_min⟩ :=
        Finset.exists_min_image B0 (fun u => norm3 (dilate3 t lam (toVec3 u))) hB0_ne
      simp only [B0, Finset.mem_filter] at hu1_mem
      rcases hu1_mem with ⟨_, hu1_ne, hu1_le⟩
      set w1 := dilate3 t lam (toVec3 u1) with hw1_def
      have hw1_ne : w1 ≠ (0, 0, 0) := by
        intro h0
        have h := norm3_le_norm3_dilate3 t ht hlam (toVec3 u1)
        rw [← hw1_def, h0] at h
        have hz : norm3 (toVec3 u1) = 0 :=
          le_antisymm (by simpa [norm3, normSq3] using h) (norm3_nonneg _)
        rw [norm3_eq_zero, toVec3_eq_zero_iff] at hz; exact hu1_ne hz
      have hw1_sq_ne : normSq3 w1 ≠ 0 := mt (normSq3_eq_zero w1).1 hw1_ne
      have hw1_pos : 0 < norm3 w1 :=
        lt_of_le_of_ne (norm3_nonneg w1) (Ne.symm (mt (norm3_eq_zero w1).1 hw1_ne))
      have hu1_gmin : ∀ u : IVec3, u ≠ (0, 0, 0) →
          norm3 w1 ≤ norm3 (dilate3 t lam (toVec3 u)) := by
        intro u hu_ne
        by_cases hle : norm3 (dilate3 t lam (toVec3 u)) ≤ 2 * N
        · apply hu1_min
          simp only [B0, Finset.mem_filter]
          refine ⟨mem_intBox3_of_norm3_le ?_, hu_ne, hle⟩
          linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u)]
        · push Not at hle; linarith
      have hex2 : ∃ u0 ∈ S, icross3 u1 u0 ≠ (0, 0, 0) := by
        by_cases h1 : icross3 u1 uA ≠ (0, 0, 0)
        · exact ⟨uA, huA_S, h1⟩
        · push Not at h1
          exact ⟨uB, huB_S, fun h2 => hAB (cross3_eq_zero_of_collinear hu1_ne h1 h2)⟩
      let B1 : Finset IVec3 := (intBox3 M).filter (fun u =>
        icross3 u1 u ≠ (0, 0, 0) ∧ norm3 (dilate3 t lam (toVec3 u)) ≤ 6 * N)
      have hB1_ne : B1.Nonempty := by
        obtain ⟨u0, hu0_S, hu0_cr⟩ := hex2
        refine ⟨u0, ?_⟩
        simp only [B1, Finset.mem_filter]
        refine ⟨mem_intBox3_of_norm3_le ?_, hu0_cr, by linarith [hS_dil u0 hu0_S]⟩
        linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u0), hS_dil u0 hu0_S]
      obtain ⟨u2, hu2_mem, hu2_min⟩ :=
        Finset.exists_min_image B1 (fun u => norm3 (perp1 w1 (dilate3 t lam (toVec3 u)))) hB1_ne
      simp only [B1, Finset.mem_filter] at hu2_mem
      rcases hu2_mem with ⟨_, hu2_cr, _⟩
      set w2 := dilate3 t lam (toVec3 u2) with hw2_def
      have hu2_perp_le : norm3 (perp1 w1 w2) ≤ 2 * N := by
        obtain ⟨u0, hu0_S, hu0_cr⟩ := hex2
        have hu0_mem : u0 ∈ B1 := by
          simp only [B1, Finset.mem_filter]
          refine ⟨mem_intBox3_of_norm3_le ?_, hu0_cr, by linarith [hS_dil u0 hu0_S]⟩
          linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u0), hS_dil u0 hu0_S]
        exact le_trans (hu2_min u0 hu0_mem)
          (le_trans (norm3_perp1_le w1 _ hw1_sq_ne) (hS_dil u0 hu0_S))
      have hu2_gmin : ∀ u : IVec3, icross3 u1 u ≠ (0, 0, 0) →
          norm3 (perp1 w1 w2) ≤ norm3 (perp1 w1 (dilate3 t lam (toVec3 u))) := by
        intro u hu_cr
        by_cases hle : norm3 (perp1 w1 (dilate3 t lam (toVec3 u))) ≤ 2 * N
        · set c := dot3 (dilate3 t lam (toVec3 u)) w1 / normSq3 w1
          set k : ℤ := ⌊c⌋
          let u' : IVec3 := ilin2 1 (-k) u u1
          have hu'_cr : icross3 u1 u' ≠ (0, 0, 0) := by
            have h : icross3 u1 (ilin2 1 (-k) u u1) = icross3 u1 u := by
              simp only [icross3, ilin2]; ext <;> ring
            rw [h]; exact hu_cr
          have hdu' : dilate3 t lam (toVec3 u') =
              vadd3 (dilate3 t lam (toVec3 u)) (smul3 (-(k : ℝ)) w1) := by
            rw [toVec3_ilin2, dilate3_vadd, dilate3_smul, dilate3_smul]
            simp [smul3, hw1_def]
          have hperp_eq : perp1 w1 (dilate3 t lam (toVec3 u')) =
              perp1 w1 (dilate3 t lam (toVec3 u)) := by
            rw [hdu', perp1_vadd_smul w1 _ _ hw1_sq_ne]
          have hnorm_u' : norm3 (dilate3 t lam (toVec3 u')) ≤ 6 * N := by
            have hdecomp : dilate3 t lam (toVec3 u') =
                vadd3 (perp1 w1 (dilate3 t lam (toVec3 u))) (smul3 (c - (k : ℝ)) w1) := by
              rw [hdu']; simp only [perp1, vadd3, vsub3, smul3]; ext <;> dsimp <;> ring
            rw [hdecomp]
            have htri := norm3_vadd_le (perp1 w1 (dilate3 t lam (toVec3 u))) (smul3 (c - (k : ℝ)) w1)
            rw [norm3_smul] at htri
            have hck : |c - (k : ℝ)| ≤ 1 := by
              rw [abs_le]
              exact ⟨by linarith [Int.floor_le c], by linarith [Int.lt_floor_add_one c]⟩
            have hmul : |c - (k : ℝ)| * norm3 w1 ≤ 1 * norm3 w1 :=
              mul_le_mul_of_nonneg_right hck (norm3_nonneg w1)
            linarith
          have hu'_mem : u' ∈ B1 := by
            simp only [B1, Finset.mem_filter]
            refine ⟨mem_intBox3_of_norm3_le ?_, hu'_cr, hnorm_u'⟩
            linarith [norm3_le_norm3_dilate3 t ht hlam (toVec3 u')]
          have hmin := hu2_min u' hu'_mem
          rw [hperp_eq] at hmin; exact hmin
        · push Not at hle; linarith
      have hplane_basis : ∀ u : IVec3, idet3 u1 u2 u = 0 →
          ∃ n1 n2 : ℤ, u = ilin2 n1 n2 u1 u2 := fun u hu =>
        plane_Z_basis_of_min t ht hlam u1 u2 hu1_ne hu2_cr
          (fun v hv _ => hu1_gmin v hv) (fun v hv _ => hu2_gmin v hv) u hu
      have hpw2_pos : 0 < norm3 (perp1 w1 w2) := by
        apply lt_of_le_of_ne (norm3_nonneg _)
        intro h0; rw [eq_comm, norm3_perp1_eq_zero_iff hw1_sq_ne] at h0
        have hd0 : det3 w1 w2 (dilate3 t lam (toVec3 (icross3 u1 u2))) = 0 := by
          unfold det3; rw [h0]; simp [dot3]
        rw [hw1_def, hw2_def, det3_dilate3 t ht lam] at hd0
        have h0' : det3 (toVec3 u1) (toVec3 u2) (toVec3 (icross3 u1 u2)) = 0 :=
          (mul_eq_zero.1 hd0).resolve_left (by linarith)
        unfold det3 at h0'; rw [← toVec3_icross3] at h0'
        change normSq3 (toVec3 (icross3 u1 u2)) = 0 at h0'
        rw [normSq3_eq_zero, toVec3_eq_zero_iff] at h0'; exact hu2_cr h0'
      let S_off : Finset IVec3 := S.filter (fun u => idet3 u1 u2 u ≠ 0)
      have hS_off_le : (S_off.card : ℝ) ≤ 400 * delta * N ^ 2 := by
        set h1 := norm3 w1
        set h2 := norm3 (perp1 w1 w2)
        have hcross_eq : norm3 (cross3 w1 w2) = h1 * h2 :=
          norm3_cross_eq_norm_mul_perp1 w1 w2 hw1_sq_ne
        have hk_bound : ∀ u ∈ S_off, |(idet3 u1 u2 u : ℝ)| ≤ 2 * delta * h1 * h2 := by
          intro u hu
          have huS : u ∈ S := (Finset.mem_filter.1 hu).1
          have h1' : lam * |(idet3 u1 u2 u : ℝ)| = |det3 w1 w2 (dilate3 t lam (toVec3 u))| := by
            rw [hw1_def, hw2_def, det3_dilate3 t ht lam, abs_mul,
              abs_of_pos (by linarith : 0 < lam), idet3_cast]
          have h2' : |det3 w1 w2 (dilate3 t lam (toVec3 u))| ≤ h1 * h2 * (2 * N) := by
            calc |det3 w1 w2 (dilate3 t lam (toVec3 u))|
                ≤ norm3 (cross3 w1 w2) * norm3 (dilate3 t lam (toVec3 u)) :=
                  abs_dot3_le (cross3 w1 w2) (dilate3 t lam (toVec3 u))
              _ ≤ (h1 * h2) * (2 * N) := by
                  rw [hcross_eq]; exact mul_le_mul_of_nonneg_left (hS_dil u huS) (by positivity)
          have h4 : (N / delta) * |(idet3 u1 u2 u : ℝ)| ≤ h1 * h2 * (2 * N) := by
            rw [← hlam_def]; linarith
          have h5 : |(idet3 u1 u2 u : ℝ)| ≤ (h1 * h2 * (2 * N)) / (N / delta) := by
            rwa [le_div_iff₀ (div_pos hN_pos hd), mul_comm]
          have h6 : (h1 * h2 * (2 * N)) / (N / delta) = 2 * delta * h1 * h2 := by
            field_simp [ne_of_gt hN_pos, ne_of_gt hd]
          linarith
        let Kset : Finset ℤ := S_off.image (idet3 u1 u2)
        have hKset_card : (Kset.card : ℝ) ≤ 4 * delta * h1 * h2 := by
          let B : ℤ := ⌊2 * delta * h1 * h2⌋
          have hB_nn : 0 ≤ B := Int.floor_nonneg.2 (by positivity)
          have hsub : Kset ⊆ (Finset.Icc (-B) B).erase 0 := by
            intro k hk
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hk
            rw [Finset.mem_erase, Finset.mem_Icc]
            refine ⟨(Finset.mem_filter.1 hu).2, ?_⟩
            have hkb := hk_bound u hu
            rw [abs_le] at hkb
            have hhi : idet3 u1 u2 u ≤ B := Int.le_floor.2 hkb.2
            have hlo : -B ≤ idet3 u1 u2 u := by
              have : -(idet3 u1 u2 u) ≤ B := Int.le_floor.2 (by push_cast; linarith)
              omega
            exact ⟨hlo, hhi⟩
          have h0_mem : (0 : ℤ) ∈ Finset.Icc (-B) B := by rw [Finset.mem_Icc]; omega
          have hcard1 : Kset.card ≤ ((Finset.Icc (-B) B).erase 0).card := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc] at hcard1
          have h2B : (B + 1 - -B).toNat - 1 = (2 * B).toNat := by omega
          rw [h2B] at hcard1
          have hcast : (((2 * B).toNat : ℕ) : ℝ) = 2 * (B : ℝ) := by
            have h2 : ((2 * B).toNat : ℤ) = 2 * B := Int.toNat_of_nonneg (by omega)
            exact_mod_cast h2
          have hle1 : (Kset.card : ℝ) ≤ 2 * (B : ℝ) := by rw [← hcast]; exact_mod_cast hcard1
          linarith [Int.floor_le (2 * delta * h1 * h2)]
        have hfiber : ∀ k ∈ Kset,
            ((S_off.filter (fun u => idet3 u1 u2 u = k)).card : ℝ) ≤
              (6 * N / h2) * (6 * N / h1) := by
          intro k hk
          obtain ⟨u0, _, hu0_k⟩ := Finset.mem_image.1 hk
          exact card_coset_plane_le t ht hlam hN_pos u1 u2 u0 hu2_cr hu1_le hu2_perp_le
            (S_off.filter (fun u => idet3 u1 u2 u = k))
            (fun u hu => hS_dil u (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).1)
            (fun u hu => by
              have huk : idet3 u1 u2 u = k := (Finset.mem_filter.1 hu).2
              apply hplane_basis
              have h : idet3 u1 u2 (u.1 - u0.1, u.2.1 - u0.2.1, u.2.2 - u0.2.2) =
                  idet3 u1 u2 u - idet3 u1 u2 u0 := by simp only [idet3, icross3]; ring
              rw [h, huk, hu0_k]; ring)
        have hSoff_sum : (S_off.card : ℝ) =
            ∑ k ∈ Kset, ((S_off.filter (fun u => idet3 u1 u2 u = k)).card : ℝ) := by
          have hnat : S_off.card = ∑ k ∈ Kset, (S_off.filter (fun u => idet3 u1 u2 u = k)).card :=
            Finset.card_eq_sum_card_fiberwise (f := idet3 u1 u2)
              (fun u hu => Finset.mem_image_of_mem (idet3 u1 u2) hu)
          exact_mod_cast hnat
        rw [hSoff_sum]
        calc ∑ k ∈ Kset, ((S_off.filter (fun u => idet3 u1 u2 u = k)).card : ℝ)
            ≤ ∑ _k ∈ Kset, ((6 * N / h2) * (6 * N / h1)) := Finset.sum_le_sum hfiber
          _ = (Kset.card : ℝ) * ((6 * N / h2) * (6 * N / h1)) := by simp
          _ ≤ (4 * delta * h1 * h2) * ((6 * N / h2) * (6 * N / h1)) :=
              mul_le_mul_of_nonneg_right hKset_card (by positivity)
          _ = 144 * delta * N ^ 2 := by
              field_simp [ne_of_gt hw1_pos, ne_of_gt hpw2_pos]; ring
          _ ≤ 400 * delta * N ^ 2 := by nlinarith [sq_nonneg N]
      refine ⟨u1, u2, ?_, fun h0 => False.elim (hu2_cr h0), fun _ => ⟨hu1_le, hu2_perp_le, hplane_basis⟩⟩
      have hsplit : (S.filter (fun u => idet3 u1 u2 u = 0)).card + S_off.card = S.card := by
        simpa [S_off] using Finset.card_filter_add_card_filter_not (s := S)
          (p := fun u => idet3 u1 u2 u = 0)
      have hsplit_r : ((S.filter (fun u => idet3 u1 u2 u = 0)).card : ℝ) + (S_off.card : ℝ) =
          (S.card : ℝ) := by exact_mod_cast hsplit
      have h400 : 400 * delta * N ^ 2 ≤ delta * K * N ^ 2 / 2 := by
        nlinarith [show 0 ≤ delta * N ^ 2 by positivity]
      linarith
  · push Not at hlin
    refine ⟨(0, 0, 0), (0, 0, 0), ?_, fun _ => hlin, fun h => by simp [icross3] at h⟩
    have hfilt : S.filter (fun u => idet3 (0, 0, 0) (0, 0, 0) u = 0) = S := by
      rw [Finset.filter_eq_self]; intro u _; simp [idet3, icross3]
    rw [hfilt]; nlinarith [show 0 ≤ delta * K * N ^ 2 by positivity]

set_option maxHeartbeats 800000 in
/-- Lemma 14.1 (Simultaneous rational approximation from a rank-2 lattice). -/
theorem lattice_simultaneous_approx {X N delta K : ℝ} {a1 a2 : ℤ}
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hd : N / X ≤ delta) (hdN : delta ≤ N) (hK : 1 ≤ K)
    (hNK : 200 < N * K)
    (ha1_lo : 0 ≤ (a1 : ℝ)) (ha1_hi : (a1 : ℝ) ≤ X)
    (ha2_lo : 0 ≤ (a2 : ℝ)) (ha2_hi : (a2 : ℝ) ≤ X)
    (u1 u2 : IVec3) (h12_cr : icross3 u1 u2 ≠ (0, 0, 0))
    (hbasis : ∀ u : IVec3, idet3 u1 u2 u = 0 → ∃ n1 n2 : ℤ, u = ilin2 n1 n2 u1 u2)
    (S : Finset IVec3)
    (hS : ∀ u ∈ S, idet3 u1 u2 u = 0 ∧ norm3 (toVec3 u) ≤ N ∧
      |(u.1 : ℝ) * (a1 : ℝ) + (u.2.1 : ℝ) * (a2 : ℝ) + (u.2.2 : ℝ) * X| ≤ delta * X)
    (hcard : delta * K * N ^ 2 ≤ (S.card : ℝ)) :
    let v_raw : Vec3 := ((a1 : ℝ), (a2 : ℝ), X)
    let t : Vec3 := smul3 (1 / norm3 v_raw) v_raw
    norm3 (dilate3 t (N / delta) (toVec3 u1)) ≤ 2 * N →
    norm3 (perp1 (dilate3 t (N / delta) (toVec3 u1))
                 (dilate3 t (N / delta) (toVec3 u2))) ≤ 2 * N →
    ∃ (q : ℕ) (b1 b2 : ℤ),
      1 ≤ q ∧ (q : ℝ) ≤ 100 * X / (N * K) ∧
      |(a1 : ℝ) / X - (b1 : ℝ) / (q : ℝ)| ≤ 100 / (N * K * (q : ℝ)) ∧
      |(a2 : ℝ) / X - (b2 : ℝ) / (q : ℝ)| ≤ 100 / (N * K * (q : ℝ)) := by
  intro v_raw t hu1_le hu2_le
  have hX_pos : 0 < X := by linarith
  have hN_pos : 0 < N := by linarith
  have hd_pos : 0 < delta := lt_of_lt_of_le (div_pos hN_pos hX_pos) hd
  have hv_norm_ge : X ≤ norm3 v_raw := by
    have hsq : X ^ 2 ≤ normSq3 v_raw := by
      simp only [normSq3, v_raw]; nlinarith [sq_nonneg (a1 : ℝ), sq_nonneg (a2 : ℝ)]
    rw [← Real.sqrt_sq (le_of_lt hX_pos)]; exact Real.sqrt_le_sqrt hsq
  have hv_norm_le : norm3 v_raw ≤ 2 * X := by
    have hsq : normSq3 v_raw ≤ (2 * X) ^ 2 := by
      simp only [normSq3, v_raw]; nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * X)]; exact Real.sqrt_le_sqrt hsq
  have hv_pos : 0 < norm3 v_raw := lt_of_lt_of_le hX_pos hv_norm_ge
  have ht : normSq3 t = 1 := by
    unfold t
    rw [normSq3_smul, one_div, inv_pow, norm3_sq]
    have hne : normSq3 v_raw ≠ 0 := by rw [← norm3_sq]; exact pow_ne_zero 2 (ne_of_gt hv_pos)
    field_simp [hne]
  set lam := N / delta with hlam_def
  have hlam : 1 ≤ lam := (one_le_div hd_pos).2 hdN
  set w1 := dilate3 t lam (toVec3 u1) with hw1_def
  set w2 := dilate3 t lam (toVec3 u2) with hw2_def
  have hS_dil : ∀ u ∈ S, norm3 (dilate3 t lam (toVec3 u)) ≤ 2 * N := by
    intro u hu
    have hdot : |dot3 (toVec3 u) t| ≤ delta := by
      have h1 : dot3 (toVec3 u) t =
          ((u.1 : ℝ) * (a1 : ℝ) + (u.2.1 : ℝ) * (a2 : ℝ) + (u.2.2 : ℝ) * X) / norm3 v_raw := by
        simp only [t, toVec3, v_raw, smul3, dot3]; ring
      rw [h1, abs_div, abs_of_pos hv_pos, div_le_iff₀ hv_pos]
      exact le_trans (hS u hu).2.2 (mul_le_mul_of_nonneg_left hv_norm_ge (le_of_lt hd_pos))
    exact normSq3_dilate3_le_four_sq t ht hN_pos hd_pos hdN (toVec3 u) (hS u hu).2.1 hdot
  have hu1_ne : u1 ≠ (0, 0, 0) := by intro h; rw [h] at h12_cr; simp [icross3] at h12_cr
  have hw1_ne : w1 ≠ (0, 0, 0) := by
    intro h0
    have h := norm3_le_norm3_dilate3 t ht hlam (toVec3 u1)
    rw [← hw1_def, h0] at h
    have hz : norm3 (toVec3 u1) = 0 :=
      le_antisymm (by simpa [norm3, normSq3] using h) (norm3_nonneg _)
    rw [norm3_eq_zero, toVec3_eq_zero_iff] at hz; exact hu1_ne hz
  have hw1_sq_ne : normSq3 w1 ≠ 0 := mt (normSq3_eq_zero w1).1 hw1_ne
  have hw1_pos : 0 < norm3 w1 :=
    lt_of_le_of_ne (norm3_nonneg w1) (Ne.symm (mt (norm3_eq_zero w1).1 hw1_ne))
  have hpw2_pos : 0 < norm3 (perp1 w1 w2) := by
    apply lt_of_le_of_ne (norm3_nonneg _)
    intro h0; rw [eq_comm, norm3_perp1_eq_zero_iff hw1_sq_ne] at h0
    have hd0 : det3 w1 w2 (dilate3 t lam (toVec3 (icross3 u1 u2))) = 0 := by
      unfold det3; rw [h0]; simp [dot3]
    rw [hw1_def, hw2_def, det3_dilate3 t ht lam] at hd0
    have h0' : det3 (toVec3 u1) (toVec3 u2) (toVec3 (icross3 u1 u2)) = 0 :=
      (mul_eq_zero.1 hd0).resolve_left (by linarith)
    unfold det3 at h0'; rw [← toVec3_icross3] at h0'
    change normSq3 (toVec3 (icross3 u1 u2)) = 0 at h0'
    rw [normSq3_eq_zero, toVec3_eq_zero_iff] at h0'; exact h12_cr h0'
  -- Apply card_coset_plane_le with u0 = (0, 0, 0)!
  have hS_upper : (S.card : ℝ) ≤ 36 * N ^ 2 / (norm3 w1 * norm3 (perp1 w1 w2)) := by
    have hc := card_coset_plane_le t ht hlam hN_pos u1 u2 (0, 0, 0) h12_cr hu1_le hu2_le S hS_dil
      (fun u hu => by
        have hsub : (u.1 - 0, u.2.1 - 0, u.2.2 - 0) = u := by rcases u with ⟨x, y, z⟩; simp
        rw [hsub]; exact hbasis u (hS u hu).1)
    calc (S.card : ℝ)
        ≤ (6 * N / norm3 (perp1 w1 w2)) * (6 * N / norm3 w1) := hc
      _ = 36 * N ^ 2 / (norm3 w1 * norm3 (perp1 w1 w2)) := by ring
  have hcross_le : norm3 (cross3 w1 w2) ≤ 36 / (delta * K) := by
    rw [norm3_cross_eq_norm_mul_perp1 w1 w2 hw1_sq_ne]
    have h1' : delta * K * N ^ 2 ≤ 36 * N ^ 2 / (norm3 w1 * norm3 (perp1 w1 w2)) :=
      le_trans hcard hS_upper
    have h2' : delta * K * N ^ 2 * (norm3 w1 * norm3 (perp1 w1 w2)) ≤ 36 * N ^ 2 :=
      (le_div_iff₀ (mul_pos hw1_pos hpw2_pos)).1 h1'
    have h3' : delta * K * (norm3 w1 * norm3 (perp1 w1 w2)) ≤ 36 := by
      nlinarith [sq_pos_of_pos hN_pos]
    exact (le_div_iff₀ (mul_pos hd_pos (by linarith : 0 < K))).2 (by linarith)
  let b0 : IVec3 := icross3 u1 u2
  let b : IVec3 := if 0 ≤ b0.2.2 then b0 else (-b0.1, -b0.2.1, -b0.2.2)
  have hb_norm_cross : norm3 (cross3 (toVec3 b) t) ≤ 36 / (N * K) := by
    have hbc : norm3 (cross3 (toVec3 b) t) = norm3 (cross3 (toVec3 b0) t) := by
      by_cases h0 : 0 ≤ b0.2.2
      · simp [b, h0]
      · have hb_eq : b = (-b0.1, -b0.2.1, -b0.2.2) := by simp [b, h0]
        rw [hb_eq]
        have hneg : toVec3 (-b0.1, -b0.2.1, -b0.2.2) = smul3 (-1) (toVec3 b0) := by
          simp only [toVec3, smul3]; ext <;> simp
        have hcr : cross3 (smul3 (-1) (toVec3 b0)) t = smul3 (-1) (cross3 (toVec3 b0) t) := by
          simp only [cross3, smul3]; ext <;> dsimp <;> ring
        rw [hneg, hcr, norm3_smul]; simp
    rw [hbc, toVec3_icross3]
    have hdil := cross3_dilate3_cross_t t ht lam (toVec3 u1) (toVec3 u2)
    have hnorm_dil : lam * norm3 (cross3 (cross3 (toVec3 u1) (toVec3 u2)) t) =
        norm3 (cross3 (cross3 w1 w2) t) := by
      rw [← abs_of_pos (by linarith : 0 < lam), ← norm3_smul, ← hdil]
    have hle1 : norm3 (cross3 (cross3 w1 w2) t) ≤ norm3 (cross3 w1 w2) := by
      have hsq : normSq3 (cross3 (cross3 w1 w2) t) ≤ normSq3 (cross3 w1 w2) := by
        have hlag := lagrange_identity3 (cross3 w1 w2) t
        rw [ht, mul_one] at hlag; nlinarith only [hlag, sq_nonneg (dot3 (cross3 w1 w2) t)]
      exact Real.sqrt_le_sqrt hsq
    have hle2 : (N / delta) * norm3 (cross3 (cross3 (toVec3 u1) (toVec3 u2)) t) ≤ 36 / (delta * K) := by
      rw [← hlam_def]; linarith only [hnorm_dil, hle1, hcross_le]
    have hle3 : norm3 (cross3 (cross3 (toVec3 u1) (toVec3 u2)) t) ≤ (36 / (delta * K)) / (N / delta) := by
      rwa [le_div_iff₀ (div_pos hN_pos hd_pos), mul_comm]
    have hsimp : (36 / (delta * K)) / (N / delta) = 36 / (N * K) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hN_pos, ne_of_gt (by linarith only [hK] : 0 < K)]
    linarith only [hle3, hsimp]
  have hb_norm_dot : |dot3 (toVec3 b) t| ≤ 36 / (delta * K) := by
    have hbd : |dot3 (toVec3 b) t| = |dot3 (toVec3 b0) t| := by
      by_cases h0 : 0 ≤ b0.2.2
      · simp [b, h0]
      · have hb_eq : b = (-b0.1, -b0.2.1, -b0.2.2) := by simp [b, h0]
        rw [hb_eq]
        have hneg : toVec3 (-b0.1, -b0.2.1, -b0.2.2) = smul3 (-1) (toVec3 b0) := by
          simp only [toVec3, smul3]; ext <;> simp
        rw [hneg, dot3_smul_left]; simp
    rw [hbd, toVec3_icross3, ← cross3_dilate3_dot_t t lam (toVec3 u1) (toVec3 u2)]
    have hle1 := abs_dot3_le (cross3 w1 w2) t
    have htn : norm3 t = 1 := by rw [norm3, ht, Real.sqrt_one]
    rw [htn, mul_one] at hle1
    exact le_trans hle1 hcross_le
  have hb_norm_le : norm3 (toVec3 b) ≤ 100 * X / (N * K) := by
    have hlag := lagrange_identity3 (toVec3 b) t
    rw [ht, mul_one] at hlag
    have h1' : normSq3 (cross3 (toVec3 b) t) ≤ (36 / (N * K)) ^ 2 := by
      rw [← norm3_sq]; nlinarith only [hb_norm_cross, norm3_nonneg (cross3 (toVec3 b) t)]
    have h2' : (dot3 (toVec3 b) t) ^ 2 ≤ (36 / (delta * K)) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hb_norm_dot, abs_nonneg (dot3 (toVec3 b) t)]
    have h3' : 36 / (delta * K) ≤ 36 * X / (N * K) := by
      rw [div_le_div_iff₀ (by positivity : 0 < delta * K) (by positivity : 0 < N * K)]
      have hhd : N ≤ delta * X := (div_le_iff₀ hX_pos).1 hd
      nlinarith only [hhd, hK]
    have h36 : 36 / (N * K) ≤ 36 * X / (N * K) :=
      div_le_div_of_nonneg_right (by linarith only [hX]) (by positivity)
    have h4' : normSq3 (toVec3 b) ≤ (100 * X / (N * K)) ^ 2 := by
      have ha : (36 / (N * K)) ^ 2 ≤ (36 * X / (N * K)) ^ 2 :=
        by nlinarith only [h36, show 0 ≤ 36 / (N * K) by positivity]
      have hb : (36 / (delta * K)) ^ 2 ≤ (36 * X / (N * K)) ^ 2 :=
        by nlinarith only [h3', show 0 ≤ 36 / (delta * K) by positivity]
      have hsq_nn : 0 ≤ (X / (N * K)) ^ 2 := sq_nonneg _
      have hc : 2 * (36 * X / (N * K)) ^ 2 ≤ (100 * X / (N * K)) ^ 2 := by
        nlinarith only [hsq_nn,
          show (36 * X / (N * K)) ^ 2 = 1296 * (X / (N * K)) ^ 2 by ring,
          show (100 * X / (N * K)) ^ 2 = 10000 * (X / (N * K)) ^ 2 by ring]
      linarith only [hlag, h1', h2', ha, hb, hc]
    rw [norm3, ← Real.sqrt_sq (by positivity : 0 ≤ 100 * X / (N * K))]
    exact Real.sqrt_le_sqrt h4'
  have hb_cross_v : norm3 (cross3 (toVec3 b) v_raw) ≤ 100 * X / (N * K) := by
    have hv_eq : v_raw = smul3 (norm3 v_raw) t := by
      simp only [t, smul3]; ext <;> dsimp <;> field_simp [ne_of_gt hv_pos]
    have hcr : cross3 (toVec3 b) v_raw = smul3 (norm3 v_raw) (cross3 (toVec3 b) t) := by
      conv_lhs => rw [hv_eq]
      simp only [cross3, smul3]; ext <;> dsimp <;> ring
    rw [hcr, norm3_smul, abs_of_pos hv_pos]
    have hmul : norm3 v_raw * norm3 (cross3 (toVec3 b) t) ≤ (2 * X) * (36 / (N * K)) :=
      mul_le_mul hv_norm_le hb_norm_cross (norm3_nonneg _) (by positivity)
    have h72 : (2 * X) * (36 / (N * K)) ≤ 100 * X / (N * K) := by
      rw [show (2 * X) * (36 / (N * K)) = 72 * X / (N * K) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hcomp1 : |(b.2.2 : ℝ) * (a1 : ℝ) - (b.1 : ℝ) * X| ≤ 100 * X / (N * K) := by
    have hsq : ((b.2.2 : ℝ) * (a1 : ℝ) - (b.1 : ℝ) * X) ^ 2 ≤ normSq3 (cross3 (toVec3 b) v_raw) := by
      simp only [normSq3, cross3, toVec3, v_raw]
      nlinarith [sq_nonneg ((b.2.1 : ℝ) * X - (b.2.2 : ℝ) * (a2 : ℝ)),
        sq_nonneg ((b.1 : ℝ) * (a2 : ℝ) - (b.2.1 : ℝ) * (a1 : ℝ))]
    rw [← norm3_sq] at hsq
    have h1' : |(b.2.2 : ℝ) * (a1 : ℝ) - (b.1 : ℝ) * X| ≤ norm3 (cross3 (toVec3 b) v_raw) := by
      nlinarith [sq_abs ((b.2.2 : ℝ) * (a1 : ℝ) - (b.1 : ℝ) * X),
        abs_nonneg ((b.2.2 : ℝ) * (a1 : ℝ) - (b.1 : ℝ) * X),
        norm3_nonneg (cross3 (toVec3 b) v_raw)]
    linarith
  have hcomp2 : |(b.2.1 : ℝ) * X - (b.2.2 : ℝ) * (a2 : ℝ)| ≤ 100 * X / (N * K) := by
    have hsq : ((b.2.1 : ℝ) * X - (b.2.2 : ℝ) * (a2 : ℝ)) ^ 2 ≤ normSq3 (cross3 (toVec3 b) v_raw) := by
      simp only [normSq3, cross3, toVec3, v_raw]
      nlinarith [sq_nonneg ((b.2.2 : ℝ) * (a1 : ℝ) - (b.1 : ℝ) * X),
        sq_nonneg ((b.1 : ℝ) * (a2 : ℝ) - (b.2.1 : ℝ) * (a1 : ℝ))]
    rw [← norm3_sq] at hsq
    have h1' : |(b.2.1 : ℝ) * X - (b.2.2 : ℝ) * (a2 : ℝ)| ≤ norm3 (cross3 (toVec3 b) v_raw) := by
      nlinarith [sq_abs ((b.2.1 : ℝ) * X - (b.2.2 : ℝ) * (a2 : ℝ)),
        abs_nonneg ((b.2.1 : ℝ) * X - (b.2.2 : ℝ) * (a2 : ℝ)),
        norm3_nonneg (cross3 (toVec3 b) v_raw)]
    linarith
  have hb3_nonneg : 0 ≤ b.2.2 := by
    by_cases h0 : 0 ≤ b0.2.2 <;> simp [b, h0] <;> omega
  have hb_ne : b ≠ (0, 0, 0) := by
    by_cases h0 : 0 ≤ b0.2.2
    · simpa [b, h0] using h12_cr
    · have hb_eq : b = (-b0.1, -b0.2.1, -b0.2.2) := by simp [b, h0]
      rw [hb_eq]; intro hz; apply h12_cr
      exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst hz))
        (Prod.ext (neg_eq_zero.mp (congrArg (fun p => p.2.1) hz))
          (neg_eq_zero.mp (congrArg (fun p => p.2.2) hz)))
  have hb3_pos : 1 ≤ b.2.2 := by
    by_contra hlt
    have hb3_0 : b.2.2 = 0 := by omega
    rw [hb3_0] at hcomp1 hcomp2
    simp only [Int.cast_zero, zero_mul, zero_sub, sub_zero, abs_neg, abs_mul, abs_of_pos hX_pos] at hcomp1 hcomp2
    have hlt1 : 100 * X / (N * K) < X := by
      rw [div_lt_iff₀ (by positivity : 0 < N * K)]; nlinarith
    have hb1_0 : b.1 = 0 := by
      have h1' : |(b.1 : ℝ)| < 1 := by nlinarith
      rw [abs_lt] at h1'
      have : -1 < b.1 ∧ b.1 < 1 := ⟨by exact_mod_cast h1'.1, by exact_mod_cast h1'.2⟩
      omega
    have hb2_0 : b.2.1 = 0 := by
      have h2' : |(b.2.1 : ℝ)| < 1 := by nlinarith
      rw [abs_lt] at h2'
      have : -1 < b.2.1 ∧ b.2.1 < 1 := ⟨by exact_mod_cast h2'.1, by exact_mod_cast h2'.2⟩
      omega
    apply hb_ne; rcases b with ⟨x, y, z⟩; simp_all
  let q : ℕ := b.2.2.toNat
  have hq_cast : (q : ℝ) = (b.2.2 : ℝ) := by
    have h1' : (q : ℤ) = b.2.2 := Int.toNat_of_nonneg hb3_nonneg
    exact_mod_cast h1'
  have hq_ge1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_le : (q : ℝ) ≤ 100 * X / (N * K) := by
    have hsq : (b.2.2 : ℝ) ^ 2 ≤ normSq3 (toVec3 b) := by
      simp only [normSq3, toVec3]; nlinarith [sq_nonneg (b.1 : ℝ), sq_nonneg (b.2.1 : ℝ)]
    rw [← norm3_sq] at hsq
    have hle : (b.2.2 : ℝ) ≤ norm3 (toVec3 b) := by nlinarith [norm3_nonneg (toVec3 b)]
    linarith
  refine ⟨q, b.1, b.2.1, hq_ge1, hq_le, ?_, ?_⟩
  · have hdiv : (a1 : ℝ) / X - (b.1 : ℝ) / (q : ℝ) =
        ((b.2.2 : ℝ) * (a1 : ℝ) - (b.1 : ℝ) * X) / (X * (q : ℝ)) := by
      rw [hq_cast]; field_simp [ne_of_gt hX_pos, ne_of_gt (by linarith : (0 : ℝ) < (b.2.2 : ℝ))]
    rw [hdiv, abs_div, abs_of_pos (mul_pos hX_pos hq_pos), div_le_iff₀ (mul_pos hX_pos hq_pos)]
    have hsimp : 100 / (N * K * (q : ℝ)) * (X * (q : ℝ)) = 100 * X / (N * K) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt (by positivity : 0 < N * K)]
    linarith
  · have hdiv : (a2 : ℝ) / X - (b.2.1 : ℝ) / (q : ℝ) =
        -((b.2.1 : ℝ) * X - (b.2.2 : ℝ) * (a2 : ℝ)) / (X * (q : ℝ)) := by
      rw [hq_cast]; field_simp [ne_of_gt hX_pos, ne_of_gt (by linarith : (0 : ℝ) < (b.2.2 : ℝ))]
      ring
    rw [hdiv, abs_div, abs_neg, abs_of_pos (mul_pos hX_pos hq_pos), div_le_iff₀ (mul_pos hX_pos hq_pos)]
    have hsimp : 100 / (N * K * (q : ℝ)) * (X * (q : ℝ)) = 100 * X / (N * K) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt (by positivity : 0 < N * K)]
    linarith

/-- Lemma 15.1 (Line angles lie in a low height plane). -/
theorem line_low_height_plane {X N delta K : ℝ} {a1 a2 Xint : ℤ}
    (hX_eq : (Xint : ℝ) = X) (hX : 1 ≤ X) (hN : 1 ≤ N)
    (hd : N / X ≤ delta) (hK : 1 ≤ K) (h3 : 3 ≤ delta * N ^ 2 * K)
    (v0 : IVec3) (hv0 : v0 ≠ (0, 0, 0))
    (Mset : Finset ℤ)
    (hM : ∀ m ∈ Mset,
      norm3 (smul3 (m : ℝ) (toVec3 v0)) ≤ N ∧
      |(m : ℝ) * ((v0.1 : ℝ) * (a1 : ℝ) + (v0.2.1 : ℝ) * (a2 : ℝ) + (v0.2.2 : ℝ) * X)| ≤ delta * X)
    (hcard : delta * N ^ 2 * K ≤ (Mset.card : ℝ)) :
    ∃ v1 v2 v3 v4 : ℤ,
      (v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 ∨ v4 ≠ 0) ∧
      |(v1 : ℝ)| ≤ 3 * X / (N ^ 2 * K) ∧
      |(v2 : ℝ)| ≤ 3 * X / (N ^ 2 * K) ∧
      |(v3 : ℝ)| ≤ 3 * X / (N ^ 2 * K) ∧
      |(v4 : ℝ)| ≤ 3 * X / (N ^ 2 * K) ∧
      v1 * a1 + v2 * a2 + v3 * Xint + v4 = 0 := by
  have hX_pos : 0 < X := by linarith
  have hN_pos : 0 < N := by linarith
  have hv0_pos : 0 < norm3 (toVec3 v0) := by
    apply lt_of_le_of_ne (norm3_nonneg _)
    intro h0; rw [eq_comm, norm3_eq_zero, toVec3_eq_zero_iff] at h0; exact hv0 h0
  have hv0_le_norm : norm3 (toVec3 v0) ≤ 3 * X / (N ^ 2 * K) := by
    have hdiam : ∀ x ∈ Mset, ∀ y ∈ Mset, |(x : ℝ) - (y : ℝ)| ≤ 2 * (N / norm3 (toVec3 v0)) := by
      intro x hx y hy
      have hx' := (hM x hx).1; have hy' := (hM y hy).1
      rw [norm3_smul] at hx' hy'
      have htri : |(x : ℝ) - (y : ℝ)| * norm3 (toVec3 v0) ≤ 2 * N := by
        have h1 : |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub (x : ℝ) (y : ℝ)
        nlinarith
      have : 2 * (N / norm3 (toVec3 v0)) * norm3 (toVec3 v0) = 2 * N := by
        field_simp [ne_of_gt hv0_pos]
      nlinarith
    have hc := card_finset_int_diam_le Mset (by positivity) hdiam
    have h1 : delta * N ^ 2 * K ≤ 2 * (N / norm3 (toVec3 v0)) + 1 := le_trans hcard hc
    have h2 : (2 / 3 : ℝ) * (delta * N ^ 2 * K) ≤ 2 * (N / norm3 (toVec3 v0)) := by linarith
    have h3' : delta * N * K * norm3 (toVec3 v0) ≤ 3 := by
      have hmul : (2 / 3 : ℝ) * (delta * N ^ 2 * K) * norm3 (toVec3 v0) ≤ 2 * N := by
        have : 2 * (N / norm3 (toVec3 v0)) * norm3 (toVec3 v0) = 2 * N := by
          field_simp [ne_of_gt hv0_pos]
        nlinarith
      nlinarith
    have h4 : (N / X) * N * K * norm3 (toVec3 v0) ≤ 3 := by
      have : (N / X) * N * K * norm3 (toVec3 v0) ≤ delta * N * K * norm3 (toVec3 v0) := by gcongr
      linarith
    rw [le_div_iff₀ (by positivity : 0 < N ^ 2 * K)]
    have h5 : (N / X) * N * K * norm3 (toVec3 v0) * X = norm3 (toVec3 v0) * (N ^ 2 * K) := by
      field_simp [ne_of_gt hX_pos]
    nlinarith
  have hv_comp : |(v0.1 : ℝ)| ≤ norm3 (toVec3 v0) ∧
      |(v0.2.1 : ℝ)| ≤ norm3 (toVec3 v0) ∧ |(v0.2.2 : ℝ)| ≤ norm3 (toVec3 v0) := by
    have hsq1 : (v0.1 : ℝ) ^ 2 ≤ normSq3 (toVec3 v0) := by
      simp only [normSq3, toVec3]; nlinarith [sq_nonneg (v0.2.1 : ℝ), sq_nonneg (v0.2.2 : ℝ)]
    have hsq2 : (v0.2.1 : ℝ) ^ 2 ≤ normSq3 (toVec3 v0) := by
      simp only [normSq3, toVec3]; nlinarith [sq_nonneg (v0.1 : ℝ), sq_nonneg (v0.2.2 : ℝ)]
    have hsq3 : (v0.2.2 : ℝ) ^ 2 ≤ normSq3 (toVec3 v0) := by
      simp only [normSq3, toVec3]; nlinarith [sq_nonneg (v0.1 : ℝ), sq_nonneg (v0.2.1 : ℝ)]
    rw [← norm3_sq] at hsq1 hsq2 hsq3
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_abs (v0.1 : ℝ), abs_nonneg (v0.1 : ℝ), norm3_nonneg (toVec3 v0)]
    · nlinarith [sq_abs (v0.2.1 : ℝ), abs_nonneg (v0.2.1 : ℝ), norm3_nonneg (toVec3 v0)]
    · nlinarith [sq_abs (v0.2.2 : ℝ), abs_nonneg (v0.2.2 : ℝ), norm3_nonneg (toVec3 v0)]
  have hd_pos : 0 < delta := lt_of_lt_of_le (div_pos hN_pos hX_pos) hd
  let v4 : ℤ := -(v0.1 * a1 + v0.2.1 * a2 + v0.2.2 * Xint)
  have hv4_le : |(v4 : ℝ)| ≤ 3 * X / (N ^ 2 * K) := by
    by_cases hv4_0 : v4 = 0
    · rw [hv4_0]; simp; positivity
    · have hv4_pos : 0 < |(v4 : ℝ)| := abs_pos.2 (by exact_mod_cast hv4_0)
      have hv4_cast : |(v4 : ℝ)| =
          |(v0.1 : ℝ) * (a1 : ℝ) + (v0.2.1 : ℝ) * (a2 : ℝ) + (v0.2.2 : ℝ) * X| := by
        simp only [v4, Int.cast_neg, Int.cast_add, Int.cast_mul, hX_eq, abs_neg]
      have hdiam : ∀ x ∈ Mset, ∀ y ∈ Mset, |(x : ℝ) - (y : ℝ)| ≤ 2 * (delta * X / |(v4 : ℝ)|) := by
        intro x hx y hy
        have hx' := (hM x hx).2; have hy' := (hM y hy).2
        rw [abs_mul, ← hv4_cast] at hx' hy'
        have htri : |(x : ℝ) - (y : ℝ)| * |(v4 : ℝ)| ≤ 2 * (delta * X) := by
          have h1 : |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub (x : ℝ) (y : ℝ)
          nlinarith
        have : 2 * (delta * X / |(v4 : ℝ)|) * |(v4 : ℝ)| = 2 * (delta * X) := by
          field_simp [ne_of_gt hv4_pos]
        nlinarith
      have hc := card_finset_int_diam_le Mset (by positivity) hdiam
      have h1 : delta * N ^ 2 * K ≤ 2 * (delta * X / |(v4 : ℝ)|) + 1 := le_trans hcard hc
      have h2 : (2 / 3 : ℝ) * (delta * N ^ 2 * K) ≤ 2 * (delta * X / |(v4 : ℝ)|) := by linarith
      have hmul : (2 / 3 : ℝ) * (delta * N ^ 2 * K) * |(v4 : ℝ)| ≤ 2 * (delta * X) := by
        have : 2 * (delta * X / |(v4 : ℝ)|) * |(v4 : ℝ)| = 2 * (delta * X) := by
          field_simp [ne_of_gt hv4_pos]
        nlinarith
      rw [le_div_iff₀ (by positivity : 0 < N ^ 2 * K)]
      nlinarith only [hmul, hd_pos]
  have hv_ne : v0.1 ≠ 0 ∨ v0.2.1 ≠ 0 ∨ v0.2.2 ≠ 0 ∨ v4 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv0; rcases v0 with ⟨x, y, z⟩; simp_all
  refine ⟨v0.1, v0.2.1, v0.2.2, v4, hv_ne,
    le_trans hv_comp.1 hv0_le_norm, le_trans hv_comp.2.1 hv0_le_norm,
    le_trans hv_comp.2.2 hv0_le_norm, hv4_le, ?_⟩
  simp only [v4]; ring

end Maynard2019PrimesMissingDecimalDigit
