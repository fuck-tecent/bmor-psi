import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBandClosure

/-!
# Module 8T: Master Primitive 3D Type II Bilinear Bound (Heath-Brown Sections 11-13)

This module wires together the complete primitive 3D Type II bilinear orthogonality bound:
1. **3D Short-Box Partition (`t2ShortBoxIdx`, `t2ShortBox3`)**:
   Partitions `V subset [-G, G]^3` into `K^3` disjoint short boxes of side length `h`
   (`2 * G < K * h`), proving that `vec3InfNorm (b1 x b2)` varies by at most `E = 4 * G * h`
   within each pair of short boxes `(C1, C2)`.
2. **Boundary Pair Counts (Near-Collinear + Thin Annulus)**:
   - Harmonic tail bound `sum_inv_Ioc_le_log`: `sum_{D in (D1, D2]} 1/D <= log(D2 / D1)`.
   - Primitive cross-product fiber bound `card_cross3_fiber_le`: `<= 2*G/G0 + 1`.
   - Orthogonal annulus count `card_orthog_annulus_box_le`: for primitive `b` with `G0 <= ||b||_inf`,
     `#{a in [-B, B]^3 : a . b = 0, B - dB <= ||a||_inf} <= 24*B*dB/G0 + 6*dB + 24*B + 12`.
   - Global boundary bounds `sum_near_collinear_band_le` and `sum_thin_annulus_band_le`.
3. **Master Type II Bilinear Theorem (`typeII_prim_bilinear_master_le`)**:
   Enlarges `U subset primBox3 B`, applies `typeII_prim_bilinear_band_split_le` and
   `card_primBox3_ortho_pair_eq_two`, splits the intermediate band `D1 < gcd3 (b1 x b2) <= D2`
   across short-box pairs into interior (bounded by `sum_cross3_band_eq_mobius_sub_tail` +
   `norm_sum_bandMobius_cross3_le` + `sum_large_gcd_offdiag_le`) and boundary (bounded by
   the near-collinear and thin-annulus bounds), and sums via Cauchy-Schwarz across the `K^3` boxes.
-/

namespace HeathBrown2001

open scoped Classical

noncomputable section

/-! ## Section 1: 3D Short-Box Partition of `V subset [-G, G]^3` -/

/-- Index set `{0, ..., K-1}^3` for the 3D short-box partition. -/
def t2ShortBoxIdx (K : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (Finset.range K ×ˢ Finset.range K) ×ˢ Finset.range K

lemma card_t2ShortBoxIdx (K : ℕ) : (t2ShortBoxIdx K).card = K ^ 3 := by
  unfold t2ShortBoxIdx
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  ring

/-- Lower-left corner of the `idx`-th short box of side `h` in `[-G, G]^3`. -/
def t2ShortBoxCorner (G h : ℕ) (idx : (ℕ × ℕ) × ℕ) : Vec3Z :=
  (-(G : ℤ) + (idx.1.1 : ℤ) * (h : ℤ),
   -(G : ℤ) + (idx.1.2 : ℤ) * (h : ℤ),
   -(G : ℤ) + (idx.2 : ℤ) * (h : ℤ))

/-- The `idx`-th short box slice of `V subset [-G, G]^3` with side length `h`. -/
def t2ShortBox3 (G h : ℕ) (idx : (ℕ × ℕ) × ℕ) (V : Finset Vec3Z) : Finset Vec3Z :=
  V.filter fun b =>
    -(G : ℤ) + (idx.1.1 : ℤ) * (h : ℤ) ≤ b.1 ∧
    b.1 < -(G : ℤ) + ((idx.1.1 + 1 : ℕ) : ℤ) * (h : ℤ) ∧
    -(G : ℤ) + (idx.1.2 : ℤ) * (h : ℤ) ≤ b.2.1 ∧
    b.2.1 < -(G : ℤ) + ((idx.1.2 + 1 : ℕ) : ℤ) * (h : ℤ) ∧
    -(G : ℤ) + (idx.2 : ℤ) * (h : ℤ) ≤ b.2.2 ∧
    b.2.2 < -(G : ℤ) + ((idx.2 + 1 : ℕ) : ℤ) * (h : ℤ)

lemma t2ShortBox3_subset (G h : ℕ) (idx : (ℕ × ℕ) × ℕ) (V : Finset Vec3Z) :
    t2ShortBox3 G h idx V ⊆ V :=
  Finset.filter_subset _ _

lemma t2ShortBox3_pairwiseDisjoint (G h K : ℕ) (hh : 1 ≤ h) (V : Finset Vec3Z) :
    ((t2ShortBoxIdx K) : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint (fun idx => t2ShortBox3 G h idx V) := by
  intro idx1 _ idx2 _ hne
  change Disjoint (t2ShortBox3 G h idx1 V) (t2ShortBox3 G h idx2 V)
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  have h1 := (Finset.mem_filter.mp hb1).2
  have h2 := (Finset.mem_filter.mp hb2).2
  have hcoord : ∀ {i j : ℕ} {x : ℤ},
      -(G : ℤ) + (i : ℤ) * (h : ℤ) ≤ x → x < -(G : ℤ) + ((i + 1 : ℕ) : ℤ) * (h : ℤ) →
      -(G : ℤ) + (j : ℤ) * (h : ℤ) ≤ x → x < -(G : ℤ) + ((j + 1 : ℕ) : ℤ) * (h : ℤ) →
      i = j := by
    intro i j x hi1 hi2 hj1 hj2
    have hlt1 : (i : ℤ) * (h : ℤ) < ((j + 1 : ℕ) : ℤ) * (h : ℤ) := by linarith
    have hlt2 : (j : ℤ) * (h : ℤ) < ((i + 1 : ℕ) : ℤ) * (h : ℤ) := by linarith
    have hhZ : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
    have h1' : (i : ℤ) < ((j + 1 : ℕ) : ℤ) := lt_of_mul_lt_mul_right hlt1 hhZ.le
    have h2' : (j : ℤ) < ((i + 1 : ℕ) : ℤ) := lt_of_mul_lt_mul_right hlt2 hhZ.le
    omega
  have heq1 := hcoord h1.1 h1.2.1 h2.1 h2.2.1
  have heq2 := hcoord h1.2.2.1 h1.2.2.2.1 h2.2.2.1 h2.2.2.2.1
  have heq3 := hcoord h1.2.2.2.2.1 h1.2.2.2.2.2 h2.2.2.2.2.1 h2.2.2.2.2.2
  apply hne
  rcases idx1 with ⟨⟨i1, j1⟩, k1⟩
  rcases idx2 with ⟨⟨i2, j2⟩, k2⟩
  simp only [Prod.mk.injEq] at heq1 heq2 heq3 ⊢
  exact ⟨⟨heq1, heq2⟩, heq3⟩

lemma biUnion_t2ShortBox3_eq {G h K : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) :
    (t2ShortBoxIdx K).biUnion (fun idx => t2ShortBox3 G h idx V) = V := by
  ext b
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨idx, _, hb⟩
    exact (Finset.mem_filter.mp hb).1
  · intro hb
    have hbox := hV_box b hb
    unfold vec3InfNorm at hbox
    have h1d : ∀ x : ℤ, x.natAbs ≤ G →
        ∃ i ∈ Finset.range K,
          -(G : ℤ) + (i : ℤ) * (h : ℤ) ≤ x ∧ x < -(G : ℤ) + ((i + 1 : ℕ) : ℤ) * (h : ℤ) := by
      intro x hx
      have hnn : 0 ≤ x + (G : ℤ) := by omega
      have hle2G : (x + (G : ℤ)).toNat ≤ 2 * G := by omega
      set i : ℕ := (x + (G : ℤ)).toNat / h
      have hi_lt : i < K := by
        have hlt_Kh : (x + (G : ℤ)).toNat < K * h := lt_of_le_of_lt hle2G hcov
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_Kh
      refine ⟨i, Finset.mem_range.mpr hi_lt, ?_, ?_⟩
      · have hmul : i * h ≤ (x + (G : ℤ)).toNat := Nat.div_mul_le_self _ _
        have hcast : ((i * h : ℕ) : ℤ) ≤ ((x + (G : ℤ)).toNat : ℤ) := by exact_mod_cast hmul
        rw [Nat.cast_mul, Int.toNat_of_nonneg hnn] at hcast
        linarith
      · have hlt : (x + (G : ℤ)).toNat < (i + 1) * h := by
          have hdiv := Nat.lt_div_mul_add (a := (x + (G : ℤ)).toNat) (b := h) (by omega)
          have heq : (i + 1) * h = (x + (G : ℤ)).toNat / h * h + h := by dsimp only [i]; ring
          linarith
        have hcast : ((x + (G : ℤ)).toNat : ℤ) < (((i + 1) * h : ℕ) : ℤ) := by exact_mod_cast hlt
        rw [Nat.cast_mul, Int.toNat_of_nonneg hnn] at hcast
        linarith
    obtain ⟨i1, hi1, hb1_lo, hb1_hi⟩ := h1d b.1 (le_trans (le_max_left _ _) hbox)
    obtain ⟨i2, hi2, hb2_lo, hb2_hi⟩ := h1d b.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbox)
    obtain ⟨i3, hi3, hb3_lo, hb3_hi⟩ := h1d b.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbox)
    refine ⟨((i1, i2), i3), ?_, Finset.mem_filter.mpr ⟨hb, hb1_lo, hb1_hi, hb2_lo, hb2_hi, hb3_lo, hb3_hi⟩⟩
    unfold t2ShortBoxIdx
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hi1, hi2⟩, hi3⟩

lemma t2ShortBox3_bound_corner {G h : ℕ} {idx : (ℕ × ℕ) × ℕ} {V : Finset Vec3Z}
    {b : Vec3Z} (hb : b ∈ t2ShortBox3 G h idx V) :
    |(b.1 : ℝ) - ((t2ShortBoxCorner G h idx).1 : ℝ)| ≤ (h : ℝ) ∧
    |(b.2.1 : ℝ) - ((t2ShortBoxCorner G h idx).2.1 : ℝ)| ≤ (h : ℝ) ∧
    |(b.2.2 : ℝ) - ((t2ShortBoxCorner G h idx).2.2 : ℝ)| ≤ (h : ℝ) := by
  have hf := (Finset.mem_filter.mp hb).2
  unfold t2ShortBoxCorner
  dsimp only
  have h1d : ∀ {x : ℤ} {i : ℕ},
      -(G : ℤ) + (i : ℤ) * (h : ℤ) ≤ x →
      x < -(G : ℤ) + ((i + 1 : ℕ) : ℤ) * (h : ℤ) →
      |(x : ℝ) - ((-(G : ℤ) + (i : ℤ) * (h : ℤ) : ℤ) : ℝ)| ≤ (h : ℝ) := by
    intro x i hlo hhi
    have hhi' : x - (-(G : ℤ) + (i : ℤ) * (h : ℤ)) ≤ (h : ℤ) := by push_cast at hhi; linarith
    have hlo' : 0 ≤ x - (-(G : ℤ) + (i : ℤ) * (h : ℤ)) := by linarith
    have hRlo : (0 : ℝ) ≤ (x : ℝ) - ((-(G : ℤ) + (i : ℤ) * (h : ℤ) : ℤ) : ℝ) := by
      have : (0 : ℝ) ≤ ((x - (-(G : ℤ) + (i : ℤ) * (h : ℤ)) : ℤ) : ℝ) := by exact_mod_cast hlo'
      push_cast at this ⊢; linarith
    have hRhi : (x : ℝ) - ((-(G : ℤ) + (i : ℤ) * (h : ℤ) : ℤ) : ℝ) ≤ (h : ℝ) := by
      have : ((x - (-(G : ℤ) + (i : ℤ) * (h : ℤ)) : ℤ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hhi'
      push_cast at this ⊢; linarith
    rw [abs_of_nonneg hRlo]
    exact hRhi
  exact ⟨h1d hf.1 hf.2.1, h1d hf.2.2.1 hf.2.2.2.1, h1d hf.2.2.2.2.1 hf.2.2.2.2.2⟩

/-- Within a pair of short boxes `(C1, C2)` of side `h` in `[-G, G]^3`,
    `vec3InfNorm (cross3 b1 b2)` varies by at most `4 * G * h`. -/
lemma cross3_t2ShortBox3_infNorm_diff_le {G h : ℕ} {idx1 idx2 : (ℕ × ℕ) × ℕ}
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    {b1 c1 b2 c2 : Vec3Z}
    (hb1 : b1 ∈ t2ShortBox3 G h idx1 V) (hc1 : c1 ∈ t2ShortBox3 G h idx1 V)
    (hb2 : b2 ∈ t2ShortBox3 G h idx2 V) (hc2 : c2 ∈ t2ShortBox3 G h idx2 V) :
    |(vec3InfNorm (cross3 b1 b2) : ℤ) - (vec3InfNorm (cross3 c1 c2) : ℤ)| ≤
      4 * (G : ℤ) * (h : ℤ) := by
  have hb1V := (Finset.mem_filter.mp hb1).1
  have hc1V := (Finset.mem_filter.mp hc1).1
  have hb2V := (Finset.mem_filter.mp hb2).1
  have hc2V := (Finset.mem_filter.mp hc2).1
  have hb1f := (Finset.mem_filter.mp hb1).2
  have hc1f := (Finset.mem_filter.mp hc1).2
  have hb2f := (Finset.mem_filter.mp hb2).2
  have hc2f := (Finset.mem_filter.mp hc2).2
  have hdiff1d : ∀ {x y : ℤ} {i : ℕ},
      -(G : ℤ) + (i : ℤ) * (h : ℤ) ≤ x → x < -(G : ℤ) + ((i + 1 : ℕ) : ℤ) * (h : ℤ) →
      -(G : ℤ) + (i : ℤ) * (h : ℤ) ≤ y → y < -(G : ℤ) + ((i + 1 : ℕ) : ℤ) * (h : ℤ) →
      |x - y| ≤ (h : ℤ) := by
    intro x y i hx1 hx2 hy1 hy2
    push_cast at hx2 hy2
    rw [abs_le]
    constructor <;> linarith
  have hd11 : |b1.1 - c1.1| ≤ (h : ℤ) := hdiff1d hb1f.1 hb1f.2.1 hc1f.1 hc1f.2.1
  have hd12 : |b1.2.1 - c1.2.1| ≤ (h : ℤ) := hdiff1d hb1f.2.2.1 hb1f.2.2.2.1 hc1f.2.2.1 hc1f.2.2.2.1
  have hd13 : |b1.2.2 - c1.2.2| ≤ (h : ℤ) := hdiff1d hb1f.2.2.2.2.1 hb1f.2.2.2.2.2 hc1f.2.2.2.2.1 hc1f.2.2.2.2.2
  have hd21 : |b2.1 - c2.1| ≤ (h : ℤ) := hdiff1d hb2f.1 hb2f.2.1 hc2f.1 hc2f.2.1
  have hd22 : |b2.2.1 - c2.2.1| ≤ (h : ℤ) := hdiff1d hb2f.2.2.1 hb2f.2.2.2.1 hc2f.2.2.1 hc2f.2.2.2.1
  have hd23 : |b2.2.2 - c2.2.2| ≤ (h : ℤ) := hdiff1d hb2f.2.2.2.2.1 hb2f.2.2.2.2.2 hc2f.2.2.2.2.1 hc2f.2.2.2.2.2
  have hbox_abs : ∀ {v : Vec3Z}, vec3InfNorm v ≤ G →
      |v.1| ≤ (G : ℤ) ∧ |v.2.1| ≤ (G : ℤ) ∧ |v.2.2| ≤ (G : ℤ) := by
    intro v hv
    unfold vec3InfNorm at hv
    refine ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  have hc1_abs := hbox_abs (hV_box c1 hc1V)
  have hb2_abs := hbox_abs (hV_box b2 hb2V)
  -- Helper: `|(x1 * y2 - x2 * y1) - (u1 * v2 - u2 * v1)| <= 4 * G * h`.
  have hdet : ∀ {x1 x2 u1 u2 y1 y2 v1 v2 : ℤ},
      |x1 - u1| ≤ (h : ℤ) → |x2 - u2| ≤ (h : ℤ) →
      |y1 - v1| ≤ (h : ℤ) → |y2 - v2| ≤ (h : ℤ) →
      |u1| ≤ (G : ℤ) → |u2| ≤ (G : ℤ) → |y1| ≤ (G : ℤ) → |y2| ≤ (G : ℤ) →
      |(x1 * y2 - x2 * y1) - (u1 * v2 - u2 * v1)| ≤ 4 * (G : ℤ) * (h : ℤ) := by
    intro x1 x2 u1 u2 y1 y2 v1 v2 h1 h2 h3 h4 hu1 hu2 hy1 hy2
    have hid : (x1 * y2 - x2 * y1) - (u1 * v2 - u2 * v1) =
        ((x1 - u1) * y2 + u1 * (y2 - v2)) - ((x2 - u2) * y1 + u2 * (y1 - v1)) := by ring
    rw [hid]
    have ht1 : |(x1 - u1) * y2| ≤ (G : ℤ) * (h : ℤ) := by
      rw [abs_mul, mul_comm (G : ℤ) (h : ℤ)]
      exact mul_le_mul h1 hy2 (abs_nonneg _) (Nat.cast_nonneg h)
    have ht2 : |u1 * (y2 - v2)| ≤ (G : ℤ) * (h : ℤ) := by
      rw [abs_mul]
      exact mul_le_mul hu1 h4 (abs_nonneg _) (Nat.cast_nonneg G)
    have ht3 : |(x2 - u2) * y1| ≤ (G : ℤ) * (h : ℤ) := by
      rw [abs_mul, mul_comm (G : ℤ) (h : ℤ)]
      exact mul_le_mul h2 hy1 (abs_nonneg _) (Nat.cast_nonneg h)
    have ht4 : |u2 * (y1 - v1)| ≤ (G : ℤ) * (h : ℤ) := by
      rw [abs_mul]
      exact mul_le_mul hu2 h3 (abs_nonneg _) (Nat.cast_nonneg G)
    have htri1 := abs_sub ((x1 - u1) * y2 + u1 * (y2 - v2)) ((x2 - u2) * y1 + u2 * (y1 - v1))
    have htri2 := abs_add_le ((x1 - u1) * y2) (u1 * (y2 - v2))
    have htri3 := abs_add_le ((x2 - u2) * y1) (u2 * (y1 - v1))
    linarith
  have hcd1 : |(cross3 b1 b2).1 - (cross3 c1 c2).1| ≤ 4 * (G : ℤ) * (h : ℤ) :=
    hdet hd12 hd13 hd22 hd23 hc1_abs.2.1 hc1_abs.2.2 hb2_abs.2.1 hb2_abs.2.2
  have hcd2 : |(cross3 b1 b2).2.1 - (cross3 c1 c2).2.1| ≤ 4 * (G : ℤ) * (h : ℤ) :=
    hdet hd13 hd11 hd23 hd21 hc1_abs.2.2 hc1_abs.1 hb2_abs.2.2 hb2_abs.1
  have hcd3 : |(cross3 b1 b2).2.2 - (cross3 c1 c2).2.2| ≤ 4 * (G : ℤ) * (h : ℤ) :=
    hdet hd11 hd12 hd21 hd22 hc1_abs.1 hc1_abs.2.1 hb2_abs.1 hb2_abs.2.1
  have hmax_lip : ∀ (u v : Vec3Z) (E : ℤ),
      |u.1 - v.1| ≤ E → |u.2.1 - v.2.1| ≤ E → |u.2.2 - v.2.2| ≤ E →
      |(vec3InfNorm u : ℤ) - (vec3InfNorm v : ℤ)| ≤ E := by
    intro u v E hE1 hE2 hE3
    unfold vec3InfNorm
    have habs_nat : ∀ a b : ℤ, |a - b| ≤ E → |(a.natAbs : ℤ) - (b.natAbs : ℤ)| ≤ E := by
      intro a b hab
      rw [Int.natCast_natAbs, Int.natCast_natAbs]
      exact (abs_abs_sub_abs_le_abs_sub a b).trans hab
    have hmax2 : ∀ x y u v : ℤ, |x - u| ≤ E → |y - v| ≤ E → |max x y - max u v| ≤ E := by
      intro x y u v hx hy
      rw [abs_le] at hx hy ⊢
      constructor <;> omega
    have h1 : |(u.1.natAbs : ℤ) - (v.1.natAbs : ℤ)| ≤ E := habs_nat u.1 v.1 hE1
    have h2 : |(u.2.1.natAbs : ℤ) - (v.2.1.natAbs : ℤ)| ≤ E := habs_nat u.2.1 v.2.1 hE2
    have h3 : |(u.2.2.natAbs : ℤ) - (v.2.2.natAbs : ℤ)| ≤ E := habs_nat u.2.2 v.2.2 hE3
    have h23 : |max (u.2.1.natAbs : ℤ) (u.2.2.natAbs : ℤ) - max (v.2.1.natAbs : ℤ) (v.2.2.natAbs : ℤ)| ≤ E :=
      hmax2 _ _ _ _ h2 h3
    have h123 : |max (u.1.natAbs : ℤ) (max (u.2.1.natAbs : ℤ) (u.2.2.natAbs : ℤ)) -
        max (v.1.natAbs : ℤ) (max (v.2.1.natAbs : ℤ) (v.2.2.natAbs : ℤ))| ≤ E :=
      hmax2 _ _ _ _ h1 h23
    simpa only [Nat.cast_max] using h123
  exact hmax_lip (cross3 b1 b2) (cross3 c1 c2) (4 * (G : ℤ) * (h : ℤ)) hcd1 hcd2 hcd3

lemma sum_t2ShortBox3_eq {α : Type*} [AddCommMonoid α] {G h K : ℕ}
    (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) (g : Vec3Z → α) :
    (∑ idx ∈ t2ShortBoxIdx K, ∑ b ∈ t2ShortBox3 G h idx V, g b) = ∑ b ∈ V, g b := by
  rw [← Finset.sum_biUnion (t2ShortBox3_pairwiseDisjoint G h K hh V),
    biUnion_t2ShortBox3_eq hh hcov hV_box]

/-! ## Section 2: Harmonic Tail, Cross-Product Fibers, and Orthogonal Annulus Counts -/

/-- Elementary telescoping harmonic tail bound:
    `sum_{D in (D1, D2]} 1 / D <= log (D2 / D1)` for `1 <= D1 <= D2`. -/
lemma sum_inv_Ioc_le_log {D1 D2 : ℕ} (hD1 : 1 ≤ D1) (hD12 : D1 ≤ D2) :
    (∑ D ∈ Finset.Ioc D1 D2, (1 : ℝ) / (D : ℝ)) ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    rw [hsub] at hlog
    linarith
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast (le_trans hD1 hD12)
  rw [Real.log_div hD2_pos.ne' hD1_pos.ne']
  -- Induct on `d = D2 - D1`.
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD12
  clear hD12 hD2_pos
  induction d with
  | zero =>
    simp
  | succ m ih =>
    have hIoc : Finset.Ioc D1 (D1 + (m + 1)) = insert (D1 + m + 1) (Finset.Ioc D1 (D1 + m)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : D1 + m + 1 ∉ Finset.Ioc D1 (D1 + m) := by
      simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.sum_insert hnotmem]
    have hs := hstep (D1 + m) (by omega)
    have heq : (D1 + (m + 1) : ℕ) = D1 + m + 1 := by omega
    rw [heq]
    linarith

/-- If `isPrimitive3 b1` and `cross3 b1 w = 0`, then `w` is an integer multiple of `b1`. -/
lemma exists_smul_of_isPrimitive3_cross3_zero {b1 w : Vec3Z}
    (hb1 : isPrimitive3 b1) (hcross : cross3 b1 w = (0, 0, 0)) :
    ∃ t : ℤ, w.1 = t * b1.1 ∧ w.2.1 = t * b1.2.1 ∧ w.2.2 = t * b1.2.2 := by
  obtain ⟨u1, u2, u3, hu⟩ := exists_bezout_of_isPrimitive3 hb1
  have hc1 : b1.2.1 * w.2.2 - b1.2.2 * w.2.1 = 0 := congrArg Prod.fst hcross
  have hc2 : b1.2.2 * w.1 - b1.1 * w.2.2 = 0 := congrArg (fun p => p.2.1) hcross
  have hc3 : b1.1 * w.2.1 - b1.2.1 * w.1 = 0 := congrArg (fun p => p.2.2) hcross
  refine ⟨u1 * w.1 + u2 * w.2.1 + u3 * w.2.2, ?_, ?_, ?_⟩
  · linear_combination -w.1 * hu - u2 * hc3 + u3 * hc2
  · linear_combination -w.2.1 * hu + u1 * hc3 - u3 * hc1
  · linear_combination -w.2.2 * hu - u1 * hc2 + u2 * hc1

/-- Fiber bound for the cross-product map `b2 |-> cross3 b1 b2` on `V subset [-G, G]^3`
    when `b1` is primitive with `G0 <= vec3InfNorm b1`. -/
lemma card_cross3_fiber_le {V : Finset Vec3Z} {G G0 : ℕ}
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    {b1 : Vec3Z} (hb1_prim : isPrimitive3 b1) (hG0 : 1 ≤ G0) (hb1_norm : G0 ≤ vec3InfNorm b1)
    (v : Vec3Z) :
    ((V.filter (fun b2 => cross3 b1 b2 = v)).card : ℝ) ≤ 2 * (G : ℝ) / (G0 : ℝ) + 1 := by
  set F := V.filter (fun b2 => cross3 b1 b2 = v)
  by_cases hF : F.Nonempty
  · obtain ⟨b0, hb0⟩ := hF
    have hb0_eq : cross3 b1 b0 = v := (Finset.mem_filter.mp hb0).2
    have hG0_pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
    -- Helper for any coordinate projection `proj` where `G0 <= |proj b1|`.
    have hcoord_bound : ∀ (proj : Vec3Z → ℤ)
        (hproj_box : ∀ b ∈ V, -(G : ℤ) ≤ proj b ∧ proj b ≤ (G : ℤ))
        (hproj_smul : ∀ b ∈ F, ∃ t : ℤ, proj b - proj b0 = t * proj b1 ∧
          b.1 - b0.1 = t * b1.1 ∧ b.2.1 - b0.2.1 = t * b1.2.1 ∧ b.2.2 - b0.2.2 = t * b1.2.2)
        (hproj_norm : G0 ≤ (proj b1).natAbs),
        (F.card : ℝ) ≤ 2 * (G : ℝ) / (G0 : ℝ) + 1 := by
      intro proj hproj_box hproj_smul hproj_norm
      have hd_pos : 1 ≤ (proj b1).natAbs := le_trans hG0 hproj_norm
      have hp1_ne : proj b1 ≠ 0 := by omega
      have hinj : Set.InjOn proj (F : Set Vec3Z) := by
        intro x hx y hy hxy
        obtain ⟨tx, htx, hx1, hx2, hx3⟩ := hproj_smul x hx
        obtain ⟨ty, hty, hy1, hy2, hy3⟩ := hproj_smul y hy
        have hmul : (tx - ty) * proj b1 = 0 := by linarith
        have hteq : tx = ty := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hp1_ne)
        rcases x with ⟨x1, x2, x3⟩
        rcases y with ⟨y1, y2, y3⟩
        simp only [Prod.mk.injEq] at hx1 hx2 hx3 hy1 hy2 hy3 ⊢
        subst hteq
        exact ⟨by linarith, by linarith, by linarith⟩
      have hsub : F.image proj ⊆
          (Finset.Icc (-(G : ℤ)) (G : ℤ)).filter
            (fun x : ℤ => ((proj b1).natAbs : ℤ) ∣ x - proj b0) := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨t, ht, _, _, _⟩ := hproj_smul b hb
        have hbV := (Finset.mem_filter.mp hb).1
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨hproj_box b hbV, ?_⟩
        have hdvd1 : proj b1 ∣ proj b - proj b0 := ⟨t, by linarith⟩
        exact Int.natAbs_dvd.mpr hdvd1
      have hcard1 : (F.card : ℝ) ≤
          (((Finset.Icc (-(G : ℤ)) (G : ℤ)).filter
            (fun x : ℤ => ((proj b1).natAbs : ℤ) ∣ x - proj b0)).card : ℝ) := by
        have hnat : F.card ≤ ((Finset.Icc (-(G : ℤ)) (G : ℤ)).filter
            (fun x : ℤ => ((proj b1).natAbs : ℤ) ∣ x - proj b0)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
        exact_mod_cast hnat
      have hcard2 := card_Icc_neg_cong_le G (proj b0) hd_pos
      have hdiv : 2 * (G : ℝ) / ((proj b1).natAbs : ℝ) ≤ 2 * (G : ℝ) / (G0 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hG0_pos (by exact_mod_cast hproj_norm)
      linarith
    have hsmul_all : ∀ b ∈ F, ∃ t : ℤ,
        b.1 - b0.1 = t * b1.1 ∧ b.2.1 - b0.2.1 = t * b1.2.1 ∧ b.2.2 - b0.2.2 = t * b1.2.2 := by
      intro b hb
      have hbeq : cross3 b1 b = v := (Finset.mem_filter.mp hb).2
      have hcz : cross3 b1 (b.1 - b0.1, b.2.1 - b0.2.1, b.2.2 - b0.2.2) = (0, 0, 0) := by
        have h1 : (cross3 b1 b).1 = (cross3 b1 b0).1 := by rw [hbeq, hb0_eq]
        have h2 : (cross3 b1 b).2.1 = (cross3 b1 b0).2.1 := by rw [hbeq, hb0_eq]
        have h3 : (cross3 b1 b).2.2 = (cross3 b1 b0).2.2 := by rw [hbeq, hb0_eq]
        unfold cross3 at h1 h2 h3 ⊢
        dsimp only at h1 h2 h3 ⊢
        exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
      exact exists_smul_of_isPrimitive3_cross3_zero hb1_prim hcz
    unfold vec3InfNorm at hb1_norm
    rcases le_max_iff.mp hb1_norm with h1 | h23
    · exact hcoord_bound (fun b => b.1)
        (fun b hbV => by have := hV_box b hbV; unfold vec3InfNorm at this; omega)
        (fun b hb => by obtain ⟨t, ht1, ht2, ht3⟩ := hsmul_all b hb; exact ⟨t, ht1, ht1, ht2, ht3⟩)
        h1
    · rcases le_max_iff.mp h23 with h2 | h3
      · exact hcoord_bound (fun b => b.2.1)
          (fun b hbV => by have := hV_box b hbV; unfold vec3InfNorm at this; omega)
          (fun b hb => by obtain ⟨t, ht1, ht2, ht3⟩ := hsmul_all b hb; exact ⟨t, ht2, ht1, ht2, ht3⟩)
          h2
      · exact hcoord_bound (fun b => b.2.2)
          (fun b hbV => by have := hV_box b hbV; unfold vec3InfNorm at this; omega)
          (fun b hb => by obtain ⟨t, ht1, ht2, ht3⟩ := hsmul_all b hb; exact ⟨t, ht3, ht1, ht2, ht3⟩)
          h3
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    rw [hF, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Core coordinate-pair orthogonal annulus count:
    for primitive `b` with `G0 <= |b.1|` (`1 <= G0`) and `B_lo <= B`,
    `#{a in [-B, B]^3 : a . b = 0, B_lo <= |a.2.1|} <= 4*B*(B - B_lo)/G0 + 2*(B - B_lo) + 8*B + 4`. -/
private lemma card_orthog_annulus_coord12_le {B B_lo G0 : ℕ} {b : Vec3Z}
    (hb_prim : isPrimitive3 b) (hG0 : 1 ≤ G0) (hb1 : G0 ≤ b.1.natAbs) (hBlo : B_lo ≤ B) :
    (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.1.natAbs)).card : ℝ) ≤
      4 * (B : ℝ) * ((B - B_lo : ℕ) : ℝ) / (G0 : ℝ) +
      2 * ((B - B_lo : ℕ) : ℝ) + 8 * (B : ℝ) + 4 := by
  set g : ℕ := Nat.gcd b.1.natAbs b.2.2.natAbs
  set q : ℕ := b.1.natAbs / g
  have hb1_pos : 0 < b.1.natAbs := lt_of_lt_of_le (by omega) hb1
  have hb1_ne : b.1 ≠ 0 := by omega
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h0 => hb1_pos.ne' (Nat.gcd_eq_zero_iff.mp h0).1)
  have hg_dvd1 : g ∣ b.1.natAbs := Nat.gcd_dvd_left _ _
  have hg_dvd3 : g ∣ b.2.2.natAbs := Nat.gcd_dvd_right _ _
  have hgq : g * q = b.1.natAbs := Nat.mul_div_cancel' hg_dvd1
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hb1_pos hg_dvd1) hg_pos
  have hcop_g2 : Nat.gcd g b.2.1.natAbs = 1 := by
    have hp : Nat.gcd b.1.natAbs (Nat.gcd b.2.1.natAbs b.2.2.natAbs) = 1 := hb_prim
    calc Nat.gcd g b.2.1.natAbs
        = Nat.gcd (Nat.gcd b.1.natAbs b.2.2.natAbs) b.2.1.natAbs := rfl
      _ = Nat.gcd b.1.natAbs (Nat.gcd b.2.2.natAbs b.2.1.natAbs) := Nat.gcd_assoc _ _ _
      _ = Nat.gcd b.1.natAbs (Nat.gcd b.2.1.natAbs b.2.2.natAbs) := by rw [Nat.gcd_comm b.2.2.natAbs]
      _ = 1 := hp
  have hcop_q3 : Nat.gcd q (b.2.2.natAbs / g) = 1 := by
    have hmul : g * Nat.gcd q (b.2.2.natAbs / g) = g := by
      rw [← Nat.gcd_mul_left, hgq, Nat.mul_div_cancel' hg_dvd3]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  set S := (box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.1.natAbs)
  set Ipos := (Finset.Icc (B_lo : ℤ) (B : ℤ)).filter (fun y : ℤ => (g : ℤ) ∣ y - 0)
  set Ineg := (Finset.Icc (-(B : ℤ)) (-(B_lo : ℤ))).filter (fun y : ℤ => (g : ℤ) ∣ y - 0)
  set Iy := Ipos ∪ Ineg
  -- Project `S` onto `(a.2.1, a.2.2)`.
  have hinj_proj : Set.InjOn (fun a : Vec3Z => (a.2.1, a.2.2)) (S : Set Vec3Z) := by
    intro a ha c hc heq
    have ha_dot : dot3 a b = 0 := (Finset.mem_filter.mp ha).2.1
    have hc_dot : dot3 c b = 0 := (Finset.mem_filter.mp hc).2.1
    have h2 : a.2.1 = c.2.1 := congrArg Prod.fst heq
    have h3 : a.2.2 = c.2.2 := congrArg Prod.snd heq
    unfold dot3 at ha_dot hc_dot
    have hmul : (a.1 - c.1) * b.1 = 0 := by rw [h2, h3] at ha_dot; linarith
    have h1 : a.1 = c.1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb1_ne)
    rcases a with ⟨_, _, _⟩
    rcases c with ⟨_, _, _⟩
    exact Prod.ext h1 (Prod.ext h2 h3)
  -- For each `y in Iy`, find a representative `z0` (if fiber nonempty) so all `z` satisfy `q | (z - z0)`.
  let fiberZ : ℤ → Finset ℤ := fun y =>
    (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun z =>
      ∃ x : ℤ, (x, y, z) ∈ S
  have hsub_proj : S.image (fun a : Vec3Z => (a.2.1, a.2.2)) ⊆
      Iy.biUnion (fun y => (fiberZ y).image (fun z => (y, z))) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    have ha_f := Finset.mem_filter.mp ha
    have ha_box := mem_box3_iff.mp ha_f.1
    have ha_dot : a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 = 0 := ha_f.2.1
    have ha_lo : B_lo ≤ a.2.1.natAbs := ha_f.2.2
    have hg_dvd_y : (g : ℤ) ∣ a.2.1 := by
      have h1 : (g : ℤ) ∣ b.1 := Int.natCast_dvd.mpr hg_dvd1
      have h3 : (g : ℤ) ∣ b.2.2 := Int.natCast_dvd.mpr hg_dvd3
      have hprod : (g : ℤ) ∣ a.2.1 * b.2.1 := by
        have : a.2.1 * b.2.1 = -(a.1 * b.1 + a.2.2 * b.2.2) := by linarith
        rw [this]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h3 _))
      have hcopZ : IsCoprime (g : ℤ) b.2.1 := by
        have hc := Nat.isCoprime_iff_coprime.mpr hcop_g2
        have hsign : IsCoprime (g : ℤ) (b.2.1.natAbs : ℤ) := hc
        rcases Int.natAbs_eq b.2.1 with heq | heq
        · rwa [← heq] at hsign
        · have : b.2.1 = -(b.2.1.natAbs : ℤ) := by omega
          rw [this]; exact hsign.neg_right
      exact hcopZ.dvd_of_dvd_mul_right hprod
    have hy_mem : a.2.1 ∈ Iy := by
      rw [Finset.mem_union]
      by_cases hy0 : 0 ≤ a.2.1
      · left
        rw [Finset.mem_filter, Finset.mem_Icc]
        have := ha_box.2.1
        exact ⟨⟨by omega, by omega⟩, by simpa using hg_dvd_y⟩
      · right
        rw [Finset.mem_filter, Finset.mem_Icc]
        have := ha_box.2.1
        exact ⟨⟨by omega, by omega⟩, by simpa using hg_dvd_y⟩
    rw [Finset.mem_biUnion]
    refine ⟨a.2.1, hy_mem, Finset.mem_image.mpr ⟨a.2.2, ?_, rfl⟩⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have := ha_box.2.2
    exact ⟨⟨by omega, by omega⟩, a.1, by rcases a with ⟨_, _, _⟩; exact ha⟩
  -- Bound `fiberZ y` by `2 * B / q + 1`.
  have hfiber_card : ∀ y : ℤ, ((fiberZ y).card : ℝ) ≤ 2 * (B : ℝ) / (q : ℝ) + 1 := by
    intro y
    by_cases hne : (fiberZ y).Nonempty
    · obtain ⟨z0, hz0⟩ := hne
      obtain ⟨x0, hx0⟩ := (Finset.mem_filter.mp hz0).2
      have hx0_dot : x0 * b.1 + y * b.2.1 + z0 * b.2.2 = 0 := (Finset.mem_filter.mp hx0).2.1
      have hsub_z : fiberZ y ⊆
          (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun z : ℤ => (q : ℤ) ∣ z - z0) := by
        intro z hz
        have hz_f := Finset.mem_filter.mp hz
        obtain ⟨x, hx⟩ := hz_f.2
        have hx_dot : x * b.1 + y * b.2.1 + z * b.2.2 = 0 := (Finset.mem_filter.mp hx).2.1
        rw [Finset.mem_filter]
        refine ⟨hz_f.1, ?_⟩
        -- `(x - x0) * b.1 + (z - z0) * b.2.2 = 0`.
        have hdiff : (z - z0) * b.2.2 = -((x - x0) * b.1) := by linarith
        have hb1_dvd : (g : ℤ) * (q : ℤ) ∣ (z - z0) * b.2.2 := by
          have : (g : ℤ) * (q : ℤ) = (b.1.natAbs : ℤ) := by exact_mod_cast hgq
          rw [this, hdiff]
          exact dvd_neg.mpr (dvd_mul_of_dvd_right (Int.natAbs_dvd.mpr (dvd_refl b.1)) _)
        obtain ⟨c3, hc3⟩ := Int.natCast_dvd.mpr hg_dvd3
        have hc3_abs : c3.natAbs = b.2.2.natAbs / g := by
          have h1 : b.2.2.natAbs = g * c3.natAbs := by
            rw [hc3, Int.natAbs_mul, Int.natAbs_natCast]
          rw [h1, Nat.mul_div_cancel_left _ hg_pos]
        have hq_dvd_prod : (q : ℤ) ∣ (z - z0) * c3 := by
          rw [hc3] at hb1_dvd
          obtain ⟨k, hk⟩ := hb1_dvd
          refine ⟨k, ?_⟩
          have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
          have : (g : ℤ) * ((z - z0) * c3) = (g : ℤ) * ((q : ℤ) * k) := by linarith
          exact mul_left_cancel₀ hgZ this
        have hcopZ : IsCoprime (q : ℤ) c3 := by
          rw [← hc3_abs] at hcop_q3
          have hsign : IsCoprime (q : ℤ) (c3.natAbs : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_q3
          rcases Int.natAbs_eq c3 with heq | heq
          · rwa [← heq] at hsign
          · have : c3 = -(c3.natAbs : ℤ) := by omega
            rw [this]; exact hsign.neg_right
        exact hcopZ.dvd_of_dvd_mul_right hq_dvd_prod
      have hnat : (fiberZ y).card ≤
          ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun z : ℤ => (q : ℤ) ∣ z - z0)).card :=
        Finset.card_le_card hsub_z
      exact le_trans (by exact_mod_cast hnat) (card_Icc_neg_cong_le B z0 hq_pos)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Bound `Iy.card` by `2 * ((B - B_lo) / g + 1)`.
  have hIy_card : (Iy.card : ℝ) ≤ 2 * (((B - B_lo : ℕ) : ℝ) / (g : ℝ) + 1) := by
    have h1 : (Ipos.card : ℝ) ≤ ((B - B_lo : ℕ) : ℝ) / (g : ℝ) + 1 := by
      have h := card_Icc_int_cong_le (B_lo : ℤ) (B : ℤ) 0 hg_pos (by exact_mod_cast hBlo)
      have hsub : (((B : ℤ) - (B_lo : ℤ) : ℤ) : ℝ) = ((B - B_lo : ℕ) : ℝ) := by
        rw [Nat.cast_sub hBlo]; push_cast; rfl
      rwa [hsub] at h
    have h2 : (Ineg.card : ℝ) ≤ ((B - B_lo : ℕ) : ℝ) / (g : ℝ) + 1 := by
      have h := card_Icc_int_cong_le (-(B : ℤ)) (-(B_lo : ℤ)) 0 hg_pos (by omega)
      have hsub : ((-(B_lo : ℤ) - -(B : ℤ) : ℤ) : ℝ) = ((B - B_lo : ℕ) : ℝ) := by
        rw [Nat.cast_sub hBlo]; push_cast; ring
      rwa [hsub] at h
    have hun : (Iy.card : ℝ) ≤ (Ipos.card : ℝ) + (Ineg.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Ipos Ineg
    linarith
  have hcard_S : (S.card : ℝ) ≤ (Iy.card : ℝ) * (2 * (B : ℝ) / (q : ℝ) + 1) := by
    have hnat : S.card ≤ ∑ y ∈ Iy, (fiberZ y).card := by
      calc S.card = (S.image (fun a : Vec3Z => (a.2.1, a.2.2))).card :=
            (Finset.card_image_of_injOn hinj_proj).symm
        _ ≤ (Iy.biUnion (fun y => (fiberZ y).image (fun z => (y, z)))).card :=
            Finset.card_le_card hsub_proj
        _ ≤ ∑ y ∈ Iy, ((fiberZ y).image (fun z => (y, z))).card := Finset.card_biUnion_le
        _ ≤ ∑ y ∈ Iy, (fiberZ y).card := Finset.sum_le_sum fun y _ => Finset.card_image_le
    calc (S.card : ℝ)
        ≤ ∑ y ∈ Iy, ((fiberZ y).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _y ∈ Iy, (2 * (B : ℝ) / (q : ℝ) + 1) := Finset.sum_le_sum fun y _ => hfiber_card y
      _ = (Iy.card : ℝ) * (2 * (B : ℝ) / (q : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hG0_posR : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
  have hgq_ge : (G0 : ℝ) ≤ (g : ℝ) * (q : ℝ) := by
    have : G0 ≤ g * q := by rw [hgq]; exact hb1
    exact_mod_cast this
  have hprod_le : (S.card : ℝ) ≤
      2 * (((B - B_lo : ℕ) : ℝ) / (g : ℝ) + 1) * (2 * (B : ℝ) / (q : ℝ) + 1) :=
    hcard_S.trans (mul_le_mul_of_nonneg_right hIy_card (by positivity))
  have hexpand : 2 * (((B - B_lo : ℕ) : ℝ) / (g : ℝ) + 1) * (2 * (B : ℝ) / (q : ℝ) + 1) =
      4 * (B : ℝ) * ((B - B_lo : ℕ) : ℝ) / ((g : ℝ) * (q : ℝ)) +
      2 * ((B - B_lo : ℕ) : ℝ) / (g : ℝ) +
      4 * (B : ℝ) / (q : ℝ) + 2 := by
    field_simp [hg_posR.ne', hq_posR.ne']; ring
  have ht1 : 4 * (B : ℝ) * ((B - B_lo : ℕ) : ℝ) / ((g : ℝ) * (q : ℝ)) ≤
      4 * (B : ℝ) * ((B - B_lo : ℕ) : ℝ) / (G0 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hG0_posR hgq_ge
  have ht2 : 2 * ((B - B_lo : ℕ) : ℝ) / (g : ℝ) ≤ 2 * ((B - B_lo : ℕ) : ℝ) :=
    div_le_self (by positivity) (by exact_mod_cast hg_pos)
  have ht3 : 4 * (B : ℝ) / (q : ℝ) ≤ 4 * (B : ℝ) :=
    div_le_self (by positivity) (by exact_mod_cast hq_pos)
  linarith

/-- Permuted coordinate-pair orthogonal annulus bounds derived from `card_orthog_annulus_coord12_le`. -/
private lemma card_orthog_annulus_swap_le {B B_lo G0 : ℕ} {b : Vec3Z}
    (perm : Vec3Z → Vec3Z) (inv : Vec3Z → Vec3Z)
    (hinv : ∀ a, inv (perm a) = a)
    (hbox : ∀ a, a ∈ box3 B → perm a ∈ box3 B)
    (hdot : ∀ a, dot3 (perm a) (perm b) = dot3 a b)
    (hprim : isPrimitive3 (perm b))
    (hG0 : 1 ≤ G0) (hb1 : G0 ≤ (perm b).1.natAbs) (hBlo : B_lo ≤ B) :
    (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ (perm a).2.1.natAbs)).card : ℝ) ≤
      4 * (B : ℝ) * ((B - B_lo : ℕ) : ℝ) / (G0 : ℝ) +
      2 * ((B - B_lo : ℕ) : ℝ) + 8 * (B : ℝ) + 4 := by
  have hinj : Set.InjOn perm (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ (perm a).2.1.natAbs)) : Set Vec3Z) := by
    intro x _ y _ hxy
    have := congrArg inv hxy
    rwa [hinv x, hinv y] at this
  have hsub : ((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ (perm a).2.1.natAbs)).image perm ⊆
      (box3 B).filter (fun a => dot3 a (perm b) = 0 ∧ B_lo ≤ a.2.1.natAbs) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have ha_f := Finset.mem_filter.mp ha
    rw [Finset.mem_filter]
    exact ⟨hbox a ha_f.1, by rw [hdot a, ha_f.2.1], ha_f.2.2⟩
  have hnat : ((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ (perm a).2.1.natAbs)).card ≤
      ((box3 B).filter (fun a => dot3 a (perm b) = 0 ∧ B_lo ≤ a.2.1.natAbs)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  exact le_trans (by exact_mod_cast hnat) (card_orthog_annulus_coord12_le hprim hG0 hb1 hBlo)

/-- **Orthogonal Annulus Count**:
    For primitive `b` with `G0 <= vec3InfNorm b` (`1 <= G0`) and any thickness `dB : ℕ`,
    the number of `a in [-B, B]^3` with `dot3 a b = 0` and `B - dB <= vec3InfNorm a` is at most
    `24 * B * dB / G0 + 6 * dB + 24 * B + 12`. -/
theorem card_orthog_annulus_box_le {B dB G0 : ℕ} {b : Vec3Z}
    (hb_prim : isPrimitive3 b) (hG0 : 1 ≤ G0) (hb_norm : G0 ≤ vec3InfNorm b) :
    (((box3 B).filter (fun a => dot3 a b = 0 ∧ B - dB ≤ vec3InfNorm a)).card : ℝ) ≤
      24 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) + 6 * (dB : ℝ) + 24 * (B : ℝ) + 12 := by
  have hG0_pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
  by_cases hthick : B ≤ 2 * dB
  · -- Thick annulus (`B <= 2 * dB`): the full orthogonal plane bound suffices.
    have hsub : (box3 B).filter (fun a => dot3 a b = 0 ∧ B - dB ≤ vec3InfNorm a) ⊆
        (box3 B).filter (fun a => dot3 a b = 0) :=
      fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.1⟩
    have hcard : (((box3 B).filter (fun a => dot3 a b = 0 ∧ B - dB ≤ vec3InfNorm a)).card : ℝ) ≤
        (((box3 B).filter (fun a => dot3 a b = 0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hbox_mem : ∀ a ∈ box3 B, vec3InfNorm a ≤ B := by
      intro a ha
      have h := mem_box3_iff.mp ha
      unfold vec3InfNorm; omega
    have hplane := card_orthog_primitive_box_sharp (box3 B) hbox_mem hb_prim hG0 hb_norm
    have hB_le : (B : ℝ) ≤ 2 * (dB : ℝ) := by exact_mod_cast hthick
    have hsq : 4 * (B : ℝ) ^ 2 / (G0 : ℝ) ≤ 8 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) := by
      have : 4 * (B : ℝ) ^ 2 ≤ 8 * (B : ℝ) * (dB : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_right this hG0_pos.le
    have h8_24 : 8 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) ≤ 24 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) := by
      have hnn : 0 ≤ (B : ℝ) * (dB : ℝ) / (G0 : ℝ) := by positivity
      linarith [show 8 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) = 8 * ((B : ℝ) * (dB : ℝ) / (G0 : ℝ)) by ring,
                show 24 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) = 24 * ((B : ℝ) * (dB : ℝ) / (G0 : ℝ)) by ring]
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hdB_nn : (0 : ℝ) ≤ (dB : ℝ) := Nat.cast_nonneg dB
    linarith
  · -- Thin annulus (`2 * dB < B`, so `B_lo = B - dB` satisfies `2 * B_lo > B`).
    set B_lo : ℕ := B - dB
    have hBlo : B_lo ≤ B := Nat.sub_le B dB
    have hdB_eq : B - B_lo = dB := by omega
    have h2Blo : B < 2 * B_lo := by omega
    have hB_pos : 1 ≤ B := by omega
    -- Permutation helpers for `isPrimitive3`, `box3`, `dot3`.
    have hprim_perm : ∀ {u : Vec3Z}, isPrimitive3 u →
        isPrimitive3 (u.1, u.2.2, u.2.1) ∧
        isPrimitive3 (u.2.1, u.1, u.2.2) ∧
        isPrimitive3 (u.2.1, u.2.2, u.1) ∧
        isPrimitive3 (u.2.2, u.1, u.2.1) ∧
        isPrimitive3 (u.2.2, u.2.1, u.1) := by
      intro u hu
      unfold isPrimitive3 at hu ⊢
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Nat.gcd_comm u.2.2.natAbs u.2.1.natAbs]; exact hu
      · rw [← Nat.gcd_assoc, Nat.gcd_comm u.2.1.natAbs u.1.natAbs, Nat.gcd_assoc]; exact hu
      · calc Nat.gcd u.2.1.natAbs (Nat.gcd u.2.2.natAbs u.1.natAbs)
            = Nat.gcd u.2.1.natAbs (Nat.gcd u.1.natAbs u.2.2.natAbs) := by rw [Nat.gcd_comm u.2.2.natAbs]
          _ = Nat.gcd u.1.natAbs (Nat.gcd u.2.1.natAbs u.2.2.natAbs) := by
              rw [← Nat.gcd_assoc, Nat.gcd_comm u.2.1.natAbs u.1.natAbs, Nat.gcd_assoc]
          _ = 1 := hu
      · calc Nat.gcd u.2.2.natAbs (Nat.gcd u.1.natAbs u.2.1.natAbs)
            = Nat.gcd (Nat.gcd u.1.natAbs u.2.1.natAbs) u.2.2.natAbs := Nat.gcd_comm _ _
          _ = Nat.gcd u.1.natAbs (Nat.gcd u.2.1.natAbs u.2.2.natAbs) := Nat.gcd_assoc _ _ _
          _ = 1 := hu
      · calc Nat.gcd u.2.2.natAbs (Nat.gcd u.2.1.natAbs u.1.natAbs)
            = Nat.gcd (Nat.gcd u.2.1.natAbs u.1.natAbs) u.2.2.natAbs := Nat.gcd_comm _ _
          _ = Nat.gcd (Nat.gcd u.1.natAbs u.2.1.natAbs) u.2.2.natAbs := by rw [Nat.gcd_comm u.2.1.natAbs]
          _ = Nat.gcd u.1.natAbs (Nat.gcd u.2.1.natAbs u.2.2.natAbs) := Nat.gcd_assoc _ _ _
          _ = 1 := hu
    have hbp := hprim_perm hb_prim
    -- Generic 1-coordinate bound when `|b_k| >= M >= 1` and `i != k`.
    have hbound12 : ∀ {M : ℕ}, 1 ≤ M → M ≤ b.1.natAbs →
        (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.1.natAbs)).card : ℝ) ≤
          4 * (B : ℝ) * (dB : ℝ) / (M : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
      intro M hM hMb
      have h := card_orthog_annulus_coord12_le hb_prim hM hMb hBlo
      rwa [hdB_eq] at h
    have hbound13 : ∀ {M : ℕ}, 1 ≤ M → M ≤ b.1.natAbs →
        (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.2.natAbs)).card : ℝ) ≤
          4 * (B : ℝ) * (dB : ℝ) / (M : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
      intro M hM hMb
      have h := card_orthog_annulus_swap_le (B := B) (B_lo := B_lo) (G0 := M) (b := b)
        (fun u => (u.1, u.2.2, u.2.1)) (fun u => (u.1, u.2.2, u.2.1))
        (fun _ => rfl)
        (fun a ha => by rw [mem_box3_iff] at ha ⊢; exact ⟨ha.1, ha.2.2, ha.2.1⟩)
        (fun a => by unfold dot3; ring)
        hbp.1 hM hMb hBlo
      rwa [hdB_eq] at h
    have hbound21 : ∀ {M : ℕ}, 1 ≤ M → M ≤ b.2.1.natAbs →
        (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.1.natAbs)).card : ℝ) ≤
          4 * (B : ℝ) * (dB : ℝ) / (M : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
      intro M hM hMb
      have h := card_orthog_annulus_swap_le (B := B) (B_lo := B_lo) (G0 := M) (b := b)
        (fun u => (u.2.1, u.1, u.2.2)) (fun u => (u.2.1, u.1, u.2.2))
        (fun _ => rfl)
        (fun a ha => by rw [mem_box3_iff] at ha ⊢; exact ⟨ha.2.1, ha.1, ha.2.2⟩)
        (fun a => by unfold dot3; ring)
        hbp.2.1 hM hMb hBlo
      rwa [hdB_eq] at h
    have hbound23 : ∀ {M : ℕ}, 1 ≤ M → M ≤ b.2.1.natAbs →
        (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.2.natAbs)).card : ℝ) ≤
          4 * (B : ℝ) * (dB : ℝ) / (M : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
      intro M hM hMb
      have h := card_orthog_annulus_swap_le (B := B) (B_lo := B_lo) (G0 := M) (b := b)
        (fun u => (u.2.1, u.2.2, u.1)) (fun u => (u.2.2, u.1, u.2.1))
        (fun _ => rfl)
        (fun a ha => by rw [mem_box3_iff] at ha ⊢; exact ⟨ha.2.1, ha.2.2, ha.1⟩)
        (fun a => by unfold dot3; ring)
        hbp.2.2.1 hM hMb hBlo
      rwa [hdB_eq] at h
    have hbound31 : ∀ {M : ℕ}, 1 ≤ M → M ≤ b.2.2.natAbs →
        (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.1.natAbs)).card : ℝ) ≤
          4 * (B : ℝ) * (dB : ℝ) / (M : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
      intro M hM hMb
      have h := card_orthog_annulus_swap_le (B := B) (B_lo := B_lo) (G0 := M) (b := b)
        (fun u => (u.2.2, u.1, u.2.1)) (fun u => (u.2.1, u.2.2, u.1))
        (fun _ => rfl)
        (fun a ha => by rw [mem_box3_iff] at ha ⊢; exact ⟨ha.2.2, ha.1, ha.2.1⟩)
        (fun a => by unfold dot3; ring)
        hbp.2.2.2.1 hM hMb hBlo
      rwa [hdB_eq] at h
    have hbound32 : ∀ {M : ℕ}, 1 ≤ M → M ≤ b.2.2.natAbs →
        (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.1.natAbs)).card : ℝ) ≤
          4 * (B : ℝ) * (dB : ℝ) / (M : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
      intro M hM hMb
      have h := card_orthog_annulus_swap_le (B := B) (B_lo := B_lo) (G0 := M) (b := b)
        (fun u => (u.2.2, u.2.1, u.1)) (fun u => (u.2.2, u.2.1, u.1))
        (fun _ => rfl)
        (fun a ha => by rw [mem_box3_iff] at ha ⊢; exact ⟨ha.2.2, ha.2.1, ha.1⟩)
        (fun a => by unfold dot3; ring)
        hbp.2.2.2.2 hM hMb hBlo
      rwa [hdB_eq] at h
    -- Split `B_lo <= vec3InfNorm a` into the 3 coordinate filters.
    set S1 := (box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.1.natAbs)
    set S2 := (box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.1.natAbs)
    set S3 := (box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ a.2.2.natAbs)
    have hsub3 : (box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ vec3InfNorm a) ⊆ S1 ∪ (S2 ∪ S3) := by
      intro a ha
      have ha_f := Finset.mem_filter.mp ha
      rw [Finset.mem_union, Finset.mem_union]
      unfold vec3InfNorm at ha_f
      rcases le_max_iff.mp ha_f.2.2 with h1 | h23
      · exact Or.inl (Finset.mem_filter.mpr ⟨ha_f.1, ha_f.2.1, h1⟩)
      · rcases le_max_iff.mp h23 with h2 | h3
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨ha_f.1, ha_f.2.1, h2⟩))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨ha_f.1, ha_f.2.1, h3⟩))
    have hcard_union : (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ vec3InfNorm a)).card : ℝ) ≤
        (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
      have h1 : ((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ vec3InfNorm a)).card ≤
          S1.card + (S2.card + S3.card) :=
        le_trans (Finset.card_le_card hsub3)
          (le_trans (Finset.card_union_le S1 (S2 ∪ S3)) (Nat.add_le_add_left (Finset.card_union_le S2 S3) _))
      have hR : (((box3 B).filter (fun a => dot3 a b = 0 ∧ B_lo ≤ vec3InfNorm a)).card : ℝ) ≤
          ((S1.card + (S2.card + S3.card) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hR; linarith
    -- Helper: if `S_i` is nonempty and `|b_i| >= G0`, then `4 * max(|b_j|, |b_k|) >= G0`.
    have hother_large : ∀ {x1 x2 x3 : ℤ} {M1 M2 M3 : ℕ},
        G0 ≤ M1 → B_lo ≤ x1.natAbs → x2.natAbs ≤ B → x3.natAbs ≤ B →
        M1 * x1.natAbs ≤ M2 * x2.natAbs + M3 * x3.natAbs →
        G0 ≤ 4 * max M2 M3 := by
      intro x1 x2 x3 M1 M2 M3 hM1 hx1 hx2 hx3 htri
      have h1 : G0 * (2 * B_lo) ≤ 2 * (M1 * x1.natAbs) := by
        have : G0 * B_lo ≤ M1 * x1.natAbs := Nat.mul_le_mul hM1 hx1
        linarith
      have h2 : M2 * x2.natAbs + M3 * x3.natAbs ≤ 2 * max M2 M3 * B := by
        have hm2 : M2 * x2.natAbs ≤ max M2 M3 * B := Nat.mul_le_mul (le_max_left _ _) hx2
        have hm3 : M3 * x3.natAbs ≤ max M2 M3 * B := Nat.mul_le_mul (le_max_right _ _) hx3
        linarith
      have h3 : G0 * B ≤ 4 * max M2 M3 * B := by
        have hlt : G0 * B ≤ G0 * (2 * B_lo) := Nat.mul_le_mul_left G0 h2Blo.le
        linarith
      exact Nat.le_of_mul_le_mul_right h3 hB_pos
    have hdiv4 : ∀ {M : ℕ}, 1 ≤ M → G0 ≤ 4 * M →
        4 * (B : ℝ) * (dB : ℝ) / (M : ℝ) ≤ 16 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) := by
      intro M hM h4M
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      rw [div_le_div_iff₀ hM_pos hG0_pos]
      have h4MR : (G0 : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h4M
      have hBdB : (0 : ℝ) ≤ (B : ℝ) * (dB : ℝ) := by positivity
      nlinarith
    -- Case split on which coordinate of `b` is at least `G0`.
    unfold vec3InfNorm at hb_norm
    rcases le_max_iff.mp hb_norm with hb1 | hb23
    · have hS2 := hbound12 hG0 hb1
      have hS3 := hbound13 hG0 hb1
      have hS1 : (S1.card : ℝ) ≤ 16 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
        by_cases hne : S1.Nonempty
        · obtain ⟨a, ha⟩ := hne
          have ha_f := Finset.mem_filter.mp ha
          have ha_box := mem_box3_iff.mp ha_f.1
          have ha_dot : a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 = 0 := ha_f.2.1
          have htri : b.1.natAbs * a.1.natAbs ≤ b.2.1.natAbs * a.2.1.natAbs + b.2.2.natAbs * a.2.2.natAbs := by
            have heq : b.1 * a.1 = -(b.2.1 * a.2.1 + b.2.2 * a.2.2) := by linarith
            have habs : (b.1 * a.1).natAbs = (b.2.1 * a.2.1 + b.2.2 * a.2.2).natAbs := by
              rw [heq, Int.natAbs_neg]
            rw [Int.natAbs_mul] at habs
            calc b.1.natAbs * a.1.natAbs
                = (b.2.1 * a.2.1 + b.2.2 * a.2.2).natAbs := habs
              _ ≤ (b.2.1 * a.2.1).natAbs + (b.2.2 * a.2.2).natAbs := Int.natAbs_add_le _ _
              _ = b.2.1.natAbs * a.2.1.natAbs + b.2.2.natAbs * a.2.2.natAbs := by
                  rw [Int.natAbs_mul, Int.natAbs_mul]
          have h4M := hother_large hb1 ha_f.2.2 (by omega) (by omega) htri
          by_cases hcmp : b.2.2.natAbs ≤ b.2.1.natAbs
          · have hM : 1 ≤ b.2.1.natAbs := by rw [max_eq_left hcmp] at h4M; omega
            have h4M' : G0 ≤ 4 * b.2.1.natAbs := by rwa [max_eq_left hcmp] at h4M
            linarith [hbound21 hM le_rfl, hdiv4 hM h4M']
          · have hM : 1 ≤ b.2.2.natAbs := by rw [max_eq_right (le_of_not_ge hcmp)] at h4M; omega
            have h4M' : G0 ≤ 4 * b.2.2.natAbs := by rwa [max_eq_right (le_of_not_ge hcmp)] at h4M
            linarith [hbound31 hM le_rfl, hdiv4 hM h4M']
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
      have h24 : 4 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) + 4 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) +
          16 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) = 24 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) := by ring
      dsimp only [S1, S2, S3, B_lo] at hcard_union hS1 hS2 hS3 ⊢
      linarith
    · rcases le_max_iff.mp hb23 with hb2 | hb3
      · have hS1 := hbound21 hG0 hb2
        have hS3 := hbound23 hG0 hb2
        have hS2 : (S2.card : ℝ) ≤ 16 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
          by_cases hne : S2.Nonempty
          · obtain ⟨a, ha⟩ := hne
            have ha_f := Finset.mem_filter.mp ha
            have ha_box := mem_box3_iff.mp ha_f.1
            have ha_dot : a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 = 0 := ha_f.2.1
            have htri : b.2.1.natAbs * a.2.1.natAbs ≤ b.1.natAbs * a.1.natAbs + b.2.2.natAbs * a.2.2.natAbs := by
              have heq : b.2.1 * a.2.1 = -(b.1 * a.1 + b.2.2 * a.2.2) := by linarith
              have habs : (b.2.1 * a.2.1).natAbs = (b.1 * a.1 + b.2.2 * a.2.2).natAbs := by
                rw [heq, Int.natAbs_neg]
              rw [Int.natAbs_mul] at habs
              calc b.2.1.natAbs * a.2.1.natAbs
                  = (b.1 * a.1 + b.2.2 * a.2.2).natAbs := habs
                _ ≤ (b.1 * a.1).natAbs + (b.2.2 * a.2.2).natAbs := Int.natAbs_add_le _ _
                _ = b.1.natAbs * a.1.natAbs + b.2.2.natAbs * a.2.2.natAbs := by
                    rw [Int.natAbs_mul, Int.natAbs_mul]
            have h4M := hother_large hb2 ha_f.2.2 (by omega) (by omega) htri
            by_cases hcmp : b.2.2.natAbs ≤ b.1.natAbs
            · have hM : 1 ≤ b.1.natAbs := by rw [max_eq_left hcmp] at h4M; omega
              have h4M' : G0 ≤ 4 * b.1.natAbs := by rwa [max_eq_left hcmp] at h4M
              linarith [hbound12 hM le_rfl, hdiv4 hM h4M']
            · have hM : 1 ≤ b.2.2.natAbs := by rw [max_eq_right (le_of_not_ge hcmp)] at h4M; omega
              have h4M' : G0 ≤ 4 * b.2.2.natAbs := by rwa [max_eq_right (le_of_not_ge hcmp)] at h4M
              linarith [hbound32 hM le_rfl, hdiv4 hM h4M']
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
        have h24 : 4 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) + 4 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) +
            16 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) = 24 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) := by ring
        dsimp only [S1, S2, S3, B_lo] at hcard_union hS1 hS2 hS3 ⊢
        linarith
      · have hS1 := hbound31 hG0 hb3
        have hS2 := hbound32 hG0 hb3
        have hS3 : (S3.card : ℝ) ≤ 16 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) + 2 * (dB : ℝ) + 8 * (B : ℝ) + 4 := by
          by_cases hne : S3.Nonempty
          · obtain ⟨a, ha⟩ := hne
            have ha_f := Finset.mem_filter.mp ha
            have ha_box := mem_box3_iff.mp ha_f.1
            have ha_dot : a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 = 0 := ha_f.2.1
            have htri : b.2.2.natAbs * a.2.2.natAbs ≤ b.1.natAbs * a.1.natAbs + b.2.1.natAbs * a.2.1.natAbs := by
              have heq : b.2.2 * a.2.2 = -(b.1 * a.1 + b.2.1 * a.2.1) := by linarith
              have habs : (b.2.2 * a.2.2).natAbs = (b.1 * a.1 + b.2.1 * a.2.1).natAbs := by
                rw [heq, Int.natAbs_neg]
              rw [Int.natAbs_mul] at habs
              calc b.2.2.natAbs * a.2.2.natAbs
                  = (b.1 * a.1 + b.2.1 * a.2.1).natAbs := habs
                _ ≤ (b.1 * a.1).natAbs + (b.2.1 * a.2.1).natAbs := Int.natAbs_add_le _ _
                _ = b.1.natAbs * a.1.natAbs + b.2.1.natAbs * a.2.1.natAbs := by
                    rw [Int.natAbs_mul, Int.natAbs_mul]
            have h4M := hother_large hb3 ha_f.2.2 (by omega) (by omega) htri
            by_cases hcmp : b.2.1.natAbs ≤ b.1.natAbs
            · have hM : 1 ≤ b.1.natAbs := by rw [max_eq_left hcmp] at h4M; omega
              have h4M' : G0 ≤ 4 * b.1.natAbs := by rwa [max_eq_left hcmp] at h4M
              linarith [hbound13 hM le_rfl, hdiv4 hM h4M']
            · have hM : 1 ≤ b.2.1.natAbs := by rw [max_eq_right (le_of_not_ge hcmp)] at h4M; omega
              have h4M' : G0 ≤ 4 * b.2.1.natAbs := by rwa [max_eq_right (le_of_not_ge hcmp)] at h4M
              linarith [hbound23 hM le_rfl, hdiv4 hM h4M']
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty, Nat.cast_zero]; positivity
        have h24 : 4 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) + 4 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) +
            16 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) = 24 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) := by ring
        dsimp only [S1, S2, S3, B_lo] at hcard_union hS1 hS2 hS3 ⊢
        linarith

/-- Near-collinear boundary sum over `D1 < gcd3 (b1 x b2) <= D2` and `vec3InfNorm (b1 x b2) <= Hnc`. -/
theorem sum_near_collinear_band_le (V : Finset Vec3Z) {G G0 D1 D2 Hnc : ℕ}
    (hV_prim : ∀ b ∈ V, isPrimitive3 b)
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hD1 : 1 ≤ D1) (hD12 : D1 ≤ D2)
    (f : Vec3Z → ℂ) :
    (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
        vec3InfNorm (cross3 b1 b2) ≤ Hnc),
      ‖f b1‖ * ‖f b2‖) ≤
      (32 * (G : ℝ) * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
       8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
       4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) *
      (∑ b ∈ V, ‖f b‖ ^ 2) := by
  let P : Vec3Z → Vec3Z → Prop := fun b1 b2 =>
    cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
    vec3InfNorm (cross3 b1 b2) ≤ Hnc
  have hPsymm : ∀ b1 b2, P b1 b2 ↔ P b2 b1 := fun b1 b2 => by
    have hp := cross3_swap_props b1 b2
    dsimp only [P]; rw [hp.1, hp.2.1, hp.2.2]
  have hsym := sum_symm_pair_norm_le V P hPsymm f
  have hcard : ∀ b1 ∈ V, ((V.filter (fun b2 => P b1 b2)).card : ℝ) ≤
      32 * (G : ℝ) * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
      8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
      4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2 := by
    intro b1 hb1
    have hsub : V.filter (fun b2 => P b1 b2) ⊆
        (Finset.Ioc D1 D2).biUnion fun D =>
          V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧ vec3InfNorm (cross3 b1 b2) ≤ Hnc) := by
      intro b2 hb2
      have hb2' := Finset.mem_filter.mp hb2
      rw [Finset.mem_biUnion]
      exact ⟨gcd3 (cross3 b1 b2), Finset.mem_Ioc.mpr ⟨hb2'.2.2.1, hb2'.2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨hb2'.1, gcd3_dvd_coords _, hb2'.2.2.2.2⟩⟩
    have hcast : ((V.filter (fun b2 => P b1 b2)).card : ℝ) ≤
        ∑ D ∈ Finset.Ioc D1 D2,
          ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
              vec3InfNorm (cross3 b1 b2) ≤ Hnc)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hterm : ∀ D ∈ Finset.Ioc D1 D2,
        ((V.filter (fun b2 => vec3Dvd (D : ℤ) (cross3 b1 b2) ∧
            vec3InfNorm (cross3 b1 b2) ≤ Hnc)).card : ℝ) ≤
        (16 * (G : ℝ) * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (1 / (D : ℝ) ^ 2) +
        (8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (1 / (D : ℝ)) +
        4 * (G : ℝ) + 2 * (D2 : ℝ) := by
      intro D hD
      have hD1' : 1 ≤ D := by have := (Finset.mem_Ioc.mp hD).1; omega
      have hD_le : D ≤ D2 := (Finset.mem_Ioc.mp hD).2
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1'
      have hG0_pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
      have hbase := card_near_collinear_cong_le (H := Hnc) hV_box (hV_prim b1 hb1)
        hG0 (hV_norm b1 hb1) hD1'
      have hsq : (2 * (Hnc : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 ≤
          8 * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D : ℝ) ^ 2) + 2 := by
        set x : ℝ := 2 * (Hnc : ℝ) / ((G0 : ℝ) * (D : ℝ))
        have h1 : (x + 1) ^ 2 ≤ 2 * x ^ 2 + 2 := by nlinarith [sq_nonneg (x - 1)]
        have h2 : 2 * x ^ 2 = 8 * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D : ℝ) ^ 2) := by
          dsimp only [x]; ring
        linarith
      have hfac : (D : ℝ) * (2 * (G : ℝ) / (D : ℝ) + 1) = 2 * (G : ℝ) + (D : ℝ) := by
        field_simp [hD_pos.ne']
      have hmul : (D : ℝ) * (2 * (G : ℝ) / (D : ℝ) + 1) *
          (2 * (Hnc : ℝ) / ((G0 : ℝ) * (D : ℝ)) + 1) ^ 2 ≤
          (2 * (G : ℝ) + (D : ℝ)) * (8 * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D : ℝ) ^ 2) + 2) := by
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have hexp2 : (2 * (G : ℝ) + (D : ℝ)) * (8 * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D : ℝ) ^ 2) + 2) =
          (16 * (G : ℝ) * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (1 / (D : ℝ) ^ 2) +
          (8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (1 / (D : ℝ)) +
          4 * (G : ℝ) + 2 * (D : ℝ) := by
        field_simp [hD_pos.ne', hG0_pos.ne']; ring
      have hDR : (D : ℝ) ≤ (D2 : ℝ) := by exact_mod_cast hD_le
      linarith
    have hIoc_eq : Finset.Ioc D1 D2 = Finset.Icc (D1 + 1) D2 := by
      ext D; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hinv2 : (∑ D ∈ Finset.Ioc D1 D2, (1 : ℝ) / (D : ℝ) ^ 2) ≤ 2 / (D1 : ℝ) := by
      rw [hIoc_eq]; exact sum_inv_sq_tail_Icc_le hD1
    have hinv1 := sum_inv_Ioc_le_log hD1 hD12
    have hcard_Ioc : ((Finset.Ioc D1 D2).card : ℝ) ≤ (D2 : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le D2 D1
    calc ((V.filter (fun b2 => P b1 b2)).card : ℝ)
        ≤ ∑ D ∈ Finset.Ioc D1 D2,
            ((16 * (G : ℝ) * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (1 / (D : ℝ) ^ 2) +
             (8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (1 / (D : ℝ)) +
             (4 * (G : ℝ) + 2 * (D2 : ℝ))) := by
          refine hcast.trans (Finset.sum_le_sum fun D hD => ?_)
          linarith [hterm D hD]
      _ = (16 * (G : ℝ) * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (∑ D ∈ Finset.Ioc D1 D2, (1 : ℝ) / (D : ℝ) ^ 2) +
          (8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (∑ D ∈ Finset.Ioc D1 D2, (1 : ℝ) / (D : ℝ)) +
          ((Finset.Ioc D1 D2).card : ℝ) * (4 * (G : ℝ) + 2 * (D2 : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * (G : ℝ) * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * (2 / (D1 : ℝ)) +
          (8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2) * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
          (D2 : ℝ) * (4 * (G : ℝ) + 2 * (D2 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hinv2
            (show (0 : ℝ) ≤ 16 * (G : ℝ) * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2 by positivity)
          have h2 := mul_le_mul_of_nonneg_left hinv1
            (show (0 : ℝ) ≤ 8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2 by positivity)
          have h3 := mul_le_mul_of_nonneg_right hcard_Ioc
            (show (0 : ℝ) ≤ 4 * (G : ℝ) + 2 * (D2 : ℝ) by positivity)
          linarith
      _ = 32 * (G : ℝ) * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
          8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
          4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2 := by ring
  calc (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ * ‖f b2‖)
      ≤ ∑ b1 ∈ V, ((V.filter (fun b2 => P b1 b2)).card : ℝ) * ‖f b1‖ ^ 2 := hsym
    _ ≤ ∑ b1 ∈ V, (32 * (G : ℝ) * (Hnc : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
          8 * (Hnc : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
          4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) * ‖f b1‖ ^ 2 :=
        Finset.sum_le_sum fun b1 hb1 => mul_le_mul_of_nonneg_right (hcard b1 hb1) (sq_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Thin-annulus boundary sum over `D1 < gcd3 (b1 x b2) <= D2` with
    `B * gcd3 - Hnc <= vec3InfNorm (b1 x b2) <= B * gcd3`. -/
theorem sum_thin_annulus_band_le (V : Finset Vec3Z) {B G G0 D1 D2 Hnc : ℕ}
    (hV_prim : ∀ b ∈ V, isPrimitive3 b)
    (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hD1 : 1 ≤ D1) (hD12 : D1 ≤ D2)
    (f : Vec3Z → ℂ) :
    (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
        cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
        vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
        B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc),
      ‖f b1‖ * ‖f b2‖) ≤
      (2 * (G : ℝ) / (G0 : ℝ) + 1) *
        ((24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) *
      (∑ b ∈ V, ‖f b‖ ^ 2) := by
  let P : Vec3Z → Vec3Z → Prop := fun b1 b2 =>
    cross3 b1 b2 ≠ (0, 0, 0) ∧ D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2 ∧
    vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) ∧
    B * gcd3 (cross3 b1 b2) ≤ vec3InfNorm (cross3 b1 b2) + Hnc
  have hPsymm : ∀ b1 b2, P b1 b2 ↔ P b2 b1 := fun b1 b2 => by
    have hp := cross3_swap_props b1 b2
    dsimp only [P]; rw [hp.1, hp.2.1, hp.2.2]
  have hsym := sum_symm_pair_norm_le V P hPsymm f
  have hcard : ∀ b1 ∈ V, ((V.filter (fun b2 => P b1 b2)).card : ℝ) ≤
      (2 * (G : ℝ) / (G0 : ℝ) + 1) *
        ((24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) := by
    intro b1 hb1
    have hsub : V.filter (fun b2 => P b1 b2) ⊆
        (Finset.Ioc D1 D2).biUnion fun D =>
          V.filter (fun b2 =>
            gcd3 (cross3 b1 b2) = D ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * D ∧
            B * D ≤ vec3InfNorm (cross3 b1 b2) + Hnc) := by
      intro b2 hb2
      have hb2' := Finset.mem_filter.mp hb2
      rw [Finset.mem_biUnion]
      exact ⟨gcd3 (cross3 b1 b2), Finset.mem_Ioc.mpr ⟨hb2'.2.2.1, hb2'.2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨hb2'.1, rfl, hb2'.2.2.2.2.1, hb2'.2.2.2.2.2⟩⟩
    have hcast : ((V.filter (fun b2 => P b1 b2)).card : ℝ) ≤
        ∑ D ∈ Finset.Ioc D1 D2,
          ((V.filter (fun b2 =>
              gcd3 (cross3 b1 b2) = D ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * D ∧
              B * D ≤ vec3InfNorm (cross3 b1 b2) + Hnc)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    -- For each `D in (D1, D2]`, map `b2 |-> (cross3 b1 b2) / D` into the orthogonal annulus.
    have hperD : ∀ D ∈ Finset.Ioc D1 D2,
        ((V.filter (fun b2 =>
            gcd3 (cross3 b1 b2) = D ∧
            vec3InfNorm (cross3 b1 b2) ≤ B * D ∧
            B * D ≤ vec3InfNorm (cross3 b1 b2) + Hnc)).card : ℝ) ≤
        (2 * (G : ℝ) / (G0 : ℝ) + 1) *
          ((24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * (1 / (D : ℝ)) +
           (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18)) := by
      intro D hD
      have hD_pos : 1 ≤ D := by have := (Finset.mem_Ioc.mp hD).1; omega
      have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      set dB : ℕ := Hnc / D + 1
      set FD := V.filter (fun b2 =>
        gcd3 (cross3 b1 b2) = D ∧
        vec3InfNorm (cross3 b1 b2) ≤ B * D ∧
        B * D ≤ vec3InfNorm (cross3 b1 b2) + Hnc)
      set AD := (box3 B).filter (fun a => dot3 a b1 = 0 ∧ B - dB ≤ vec3InfNorm a)
      have hsub_fib : FD ⊆ AD.biUnion (fun a =>
          V.filter (fun b2 => cross3 b1 b2 = ((D : ℤ) * a.1, (D : ℤ) * a.2.1, (D : ℤ) * a.2.2))) := by
        intro b2 hb2
        have hb2' := Finset.mem_filter.mp hb2
        have hgcd : gcd3 (cross3 b1 b2) = D := hb2'.2.1
        have hleBD : vec3InfNorm (cross3 b1 b2) ≤ B * D := hb2'.2.2.1
        have hgeBD : B * D ≤ vec3InfNorm (cross3 b1 b2) + Hnc := hb2'.2.2.2
        have hdvd := gcd3_dvd_coords (cross3 b1 b2)
        rw [hgcd] at hdvd
        obtain ⟨a1, ha1⟩ := hdvd.1
        obtain ⟨a2, ha2⟩ := hdvd.2.1
        obtain ⟨a3, ha3⟩ := hdvd.2.2
        let a : Vec3Z := (a1, a2, a3)
        have hcross_eq : cross3 b1 b2 = ((D : ℤ) * a.1, (D : ℤ) * a.2.1, (D : ℤ) * a.2.2) :=
          Prod.ext ha1 (Prod.ext ha2 ha3)
        have hinf_eq : vec3InfNorm (cross3 b1 b2) = D * vec3InfNorm a := by
          unfold vec3InfNorm
          rw [ha1, ha2, ha3, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          rw [← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left]
        have ha_inf_le : vec3InfNorm a ≤ B := by
          rw [hinf_eq] at hleBD
          exact Nat.le_of_mul_le_mul_right (by rwa [mul_comm] at hleBD) hD_pos
        have ha_inf_ge : B - dB ≤ vec3InfNorm a := by
          rw [hinf_eq] at hgeBD
          have hHnc_lt : Hnc < D * dB := by
            dsimp only [dB]
            have := Nat.lt_div_mul_add (a := Hnc) (b := D) hD_pos
            nlinarith
          have hmul : B * D < (vec3InfNorm a + dB) * D := by nlinarith
          have hlt : B < vec3InfNorm a + dB := Nat.lt_of_mul_lt_mul_right hmul
          omega
        have ha_dot : dot3 a b1 = 0 := by
          have hv_dot : dot3 (cross3 b1 b2) b1 = 0 := by unfold dot3 cross3; ring
          have hmul : (D : ℤ) * dot3 a b1 = dot3 (cross3 b1 b2) b1 := by
            unfold dot3; rw [ha1, ha2, ha3]; dsimp only [a]; ring
          rw [hv_dot] at hmul
          have hDZ : (D : ℤ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
          exact (mul_eq_zero.mp hmul).resolve_left hDZ
        have ha_box : a ∈ box3 B := by
          rw [mem_box3_iff]
          unfold vec3InfNorm at ha_inf_le
          exact ⟨by omega, by omega, by omega⟩
        rw [Finset.mem_biUnion]
        exact ⟨a, Finset.mem_filter.mpr ⟨ha_box, ha_dot, ha_inf_ge⟩,
          Finset.mem_filter.mpr ⟨hb2'.1, hcross_eq⟩⟩
      have hcard_FD : (FD.card : ℝ) ≤ (AD.card : ℝ) * (2 * (G : ℝ) / (G0 : ℝ) + 1) := by
        have hnat : FD.card ≤ ∑ a ∈ AD,
            (V.filter (fun b2 => cross3 b1 b2 = ((D : ℤ) * a.1, (D : ℤ) * a.2.1, (D : ℤ) * a.2.2))).card :=
          le_trans (Finset.card_le_card hsub_fib) Finset.card_biUnion_le
        calc (FD.card : ℝ)
            ≤ ∑ a ∈ AD, ((V.filter (fun b2 => cross3 b1 b2 = ((D : ℤ) * a.1, (D : ℤ) * a.2.1, (D : ℤ) * a.2.2))).card : ℝ) := by
              exact_mod_cast hnat
          _ ≤ ∑ _a ∈ AD, (2 * (G : ℝ) / (G0 : ℝ) + 1) :=
              Finset.sum_le_sum fun a _ => card_cross3_fiber_le hV_box (hV_prim b1 hb1) hG0 (hV_norm b1 hb1) _
          _ = (AD.card : ℝ) * (2 * (G : ℝ) / (G0 : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hAD := card_orthog_annulus_box_le (B := B) (dB := dB) (hV_prim b1 hb1) hG0 (hV_norm b1 hb1)
      have hdB_le : (dB : ℝ) ≤ (Hnc : ℝ) / (D : ℝ) + 1 := by
        dsimp only [dB]
        push_cast
        have hdiv : ((Hnc / D : ℕ) : ℝ) ≤ (Hnc : ℝ) / (D : ℝ) := by
          rw [le_div_iff₀ hD_posR]
          exact_mod_cast Nat.div_mul_le_self Hnc D
        linarith
      have hAD' : (AD.card : ℝ) ≤
          (24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * (1 / (D : ℝ)) +
          (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) := by
        have h1 : 24 * (B : ℝ) * (dB : ℝ) / (G0 : ℝ) ≤
            24 * (B : ℝ) * ((Hnc : ℝ) / (D : ℝ) + 1) / (G0 : ℝ) := by
          gcongr
        have heq : 24 * (B : ℝ) * ((Hnc : ℝ) / (D : ℝ) + 1) / (G0 : ℝ) +
            6 * ((Hnc : ℝ) / (D : ℝ) + 1) + 24 * (B : ℝ) + 12 =
            (24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * (1 / (D : ℝ)) +
            (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) := by ring
        linarith
      calc (FD.card : ℝ)
          ≤ (AD.card : ℝ) * (2 * (G : ℝ) / (G0 : ℝ) + 1) := hcard_FD
        _ = (2 * (G : ℝ) / (G0 : ℝ) + 1) * (AD.card : ℝ) := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hAD' (by positivity)
    have hinv1 := sum_inv_Ioc_le_log hD1 hD12
    have hcard_Ioc : ((Finset.Ioc D1 D2).card : ℝ) ≤ (D2 : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le D2 D1
    calc ((V.filter (fun b2 => P b1 b2)).card : ℝ)
        ≤ ∑ D ∈ Finset.Ioc D1 D2,
            (2 * (G : ℝ) / (G0 : ℝ) + 1) *
              ((24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * (1 / (D : ℝ)) +
               (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18)) :=
          hcast.trans (Finset.sum_le_sum hperD)
      _ = (2 * (G : ℝ) / (G0 : ℝ) + 1) *
            ((24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) *
              (∑ D ∈ Finset.Ioc D1 D2, (1 : ℝ) / (D : ℝ)) +
             ((Finset.Ioc D1 D2).card : ℝ) * (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (G : ℝ) / (G0 : ℝ) + 1) *
            ((24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
             (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hinv1
            (show (0 : ℝ) ≤ 24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ) by positivity)
          have h2 := mul_le_mul_of_nonneg_right hcard_Ioc
            (show (0 : ℝ) ≤ 24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18 by positivity)
          linarith
  calc (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => P b1 b2), ‖f b1‖ * ‖f b2‖)
      ≤ ∑ b1 ∈ V, ((V.filter (fun b2 => P b1 b2)).card : ℝ) * ‖f b1‖ ^ 2 := hsym
    _ ≤ ∑ b1 ∈ V,
          ((2 * (G : ℝ) / (G0 : ℝ) + 1) *
            ((24 * (B : ℝ) * (Hnc : ℝ) / (G0 : ℝ) + 6 * (Hnc : ℝ)) * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
             (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ))) * ‖f b1‖ ^ 2 :=
        Finset.sum_le_sum fun b1 hb1 => mul_le_mul_of_nonneg_right (hcard b1 hb1) (sq_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end

end HeathBrown2001
