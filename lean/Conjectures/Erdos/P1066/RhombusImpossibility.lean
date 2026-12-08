
import Conjectures.Erdos.P1066.Pollack

section

/-!
# Impossibility of Closed Rhombus Chains `R₇, R₁₀, R₁₃, R₁₆` as Penny Subgraphs

Using a completely elementary, zero-trigonometry inner-product projection argument
(independently discovered during Cycle 3 audit), we prove that no planar penny graph
can contain any of the 4-chromatic rhombus-cycle graphs `R_{3k+1}` for `k ∈ {2, 3, 4, 5}`
(i.e. `R₇` = Moser spindle, `R₁₀`, `R₁₃`, `R₁₆`) even as a subgraph:
1. Every unit rhombus `(h₀, s, s', h₁)` has `h₁ - h₀ = (s - h₀) + (s' - h₀)` and `|h₁ - h₀| = √3`.
2. At any shared hinge between two unit rhombi with all four side vertices at pairwise distance `≥ 1`,
   the unit link directions satisfy `⟨u, v⟩ ≥ 1 / 2`.
3. Across two consecutive hinges, `⟨u₀, u₂⟩ ≥ -1 / 2`.
4. Projecting `h_k - h_0` onto a central link vector gives `dist h_k h_0 ≥ √3 > 1` for every
   `k ∈ {2, 3, 4, 5}`, contradicting the closing unit edge `dist h_k h_0 = 1`.
-/

namespace Erdos1066

/-- Standard 2D dot product on `Plane`. -/
def dot2 (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

/-- Standard 2D squared norm on `Plane`. -/
def normSq2 (u : Plane) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- Counterclockwise 90-degree rotation on `Plane`. -/
def perp2 (u : Plane) : Plane := !₂[-u 1, u 0]

private lemma dist_sq_eq_normSq2 (x y : Plane) : dist x y ^ 2 = normSq2 (x - y) := by
  rw [plane_dist_sq]
  simp [normSq2]

private lemma normSq2_sub (u v : Plane) :
    normSq2 (u - v) = normSq2 u + normSq2 v - 2 * dot2 u v := by
  simp only [normSq2, dot2, PiLp.sub_apply]
  ring

private lemma dot2_le_norm (u v : Plane) (hv : normSq2 v = 1) :
    dot2 u v ≤ dist u 0 := by
  have hcs : dot2 u v ^ 2 ≤ normSq2 u * normSq2 v := by
    simp only [dot2, normSq2]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  rw [hv, mul_one] at hcs
  have hdn : dist u 0 ^ 2 = normSq2 u := by
    rw [dist_sq_eq_normSq2, sub_zero]
  nlinarith [dist_nonneg (x := u) (y := (0 : Plane))]

/-- A unit rhombus `(h₀, s, s', h₁)` in `Plane` with all 5 edges of length `1` and `h₀ ≠ h₁`. -/
structure UnitRhombus where
  h0 : Plane
  s : Plane
  s' : Plane
  h1 : Plane
  hne : h0 ≠ h1
  d_h0_s : dist h0 s = 1
  d_h0_s' : dist h0 s' = 1
  d_s_s' : dist s s' = 1
  d_h1_s : dist h1 s = 1
  d_h1_s' : dist h1 s' = 1

/-- Exact rhombus vector identity: `h₁ - h₀ = (s - h₀) + (s' - h₀)`. -/
lemma UnitRhombus.diag_eq_sum (R : UnitRhombus) :
    R.h1 - R.h0 = (R.s - R.h0) + (R.s' - R.h0) := by
  set a := R.s - R.h0
  set b := R.s' - R.h0
  set c := R.h1 - R.h0
  have ha : normSq2 a = 1 := by
    have := dist_sq_eq_normSq2 R.s R.h0; rw [dist_comm, R.d_h0_s] at this; linarith
  have hb : normSq2 b = 1 := by
    have := dist_sq_eq_normSq2 R.s' R.h0; rw [dist_comm, R.d_h0_s'] at this; linarith
  have hab_sq : normSq2 (a - b) = 1 := by
    have h1 : a - b = R.s - R.s' := by dsimp only [a, b]; abel
    rw [h1, ← dist_sq_eq_normSq2, R.d_s_s']; norm_num
  have hab : dot2 a b = 1 / 2 := by
    have := normSq2_sub a b; linarith
  have hca : normSq2 (c - a) = 1 := by
    have h1 : c - a = R.h1 - R.s := by dsimp only [c, a]; abel
    rw [h1, ← dist_sq_eq_normSq2, R.d_h1_s]; norm_num
  have hcb : normSq2 (c - b) = 1 := by
    have h1 : c - b = R.h1 - R.s' := by dsimp only [c, b]; abel
    rw [h1, ← dist_sq_eq_normSq2, R.d_h1_s']; norm_num
  have hca_dot : 2 * dot2 c a = normSq2 c := by
    have := normSq2_sub c a; linarith
  have hcb_dot : 2 * dot2 c b = normSq2 c := by
    have := normSq2_sub c b; linarith
  -- In ℝ², `a` and `b` are linearly independent (det² = 1 - 1/4 = 3/4 ≠ 0).
  -- Let `d = c - (a + b)` and check that `dot2 c (a - b) = 0` forces `c = t • (a + b)`, `t ∈ {0, 1}`.
  have hdet_sq : (a 0 * b 1 - a 1 * b 0) ^ 2 = 3 / 4 := by
    simp only [normSq2, dot2] at ha hb hab
    nlinarith
  have hperp : (a 0 - b 0) * c 0 + (a 1 - b 1) * c 1 = 0 := by
    simp only [dot2] at hca_dot hcb_dot; linarith
  have hdet_ca : (c 0 * (a 1 + b 1) - c 1 * (a 0 + b 0)) * (a 0 - b 0) = 0 := by
    simp only [normSq2] at ha hb
    linear_combination (a 1 + b 1) * hperp - c 1 * (ha - hb)
  have hdet_cb : (c 0 * (a 1 + b 1) - c 1 * (a 0 + b 0)) * (a 1 - b 1) = 0 := by
    simp only [normSq2] at ha hb
    linear_combination -(a 0 + b 0) * hperp + c 0 * (ha - hb)
  have hab_ne : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 1 := by
    simpa [normSq2] using hab_sq
  have hcol : c 0 * (a 1 + b 1) = c 1 * (a 0 + b 0) := by
    by_contra hne
    have h0 : a 0 - b 0 = 0 := by
      rcases mul_eq_zero.mp hdet_ca with h | h
      · exact (hne (sub_eq_zero.mp h)).elim
      · exact h
    have h1 : a 1 - b 1 = 0 := by
      rcases mul_eq_zero.mp hdet_cb with h | h
      · exact (hne (sub_eq_zero.mp h)).elim
      · exact h
    nlinarith
  have hab_sum_sq : (a 0 + b 0) ^ 2 + (a 1 + b 1) ^ 2 = 3 := by
    simp only [normSq2, dot2] at ha hb hab; linarith
  set t := (c 0 * (a 0 + b 0) + c 1 * (a 1 + b 1)) / 3
  have hc0 : c 0 = t * (a 0 + b 0) := by
    dsimp only [t]
    linear_combination (a 1 + b 1) / 3 * hcol - (c 0 / 3) * hab_sum_sq
  have hc1 : c 1 = t * (a 1 + b 1) := by
    dsimp only [t]
    linear_combination -(a 0 + b 0) / 3 * hcol - (c 1 / 3) * hab_sum_sq
  have ht_eq : 3 * t ^ 2 = 3 * t := by
    have h1 : normSq2 c = 3 * t ^ 2 := by
      simp only [normSq2]; rw [hc0, hc1]; linear_combination t ^ 2 * hab_sum_sq
    have h2 : 2 * dot2 c a + 2 * dot2 c b = 6 * t := by
      simp only [dot2]; rw [hc0, hc1]; linear_combination 2 * t * hab_sum_sq
    linarith [hca_dot, hcb_dot, h1, h2]
  have ht1 : t = 1 := by
    have hfac : t * (t - 1) = 0 := by linarith [ht_eq]
    rcases mul_eq_zero.mp hfac with ht0 | ht1
    · exfalso
      apply R.hne
      ext k
      fin_cases k
      · have h0 : R.h1 0 - R.h0 0 = 0 := by
          change c 0 = 0; rw [hc0, ht0, zero_mul]
        exact sub_eq_zero.mp h0 |>.symm
      · have h1' : R.h1 1 - R.h0 1 = 0 := by
          change c 1 = 0; rw [hc1, ht0, zero_mul]
        exact sub_eq_zero.mp h1' |>.symm
    · linarith
  ext k
  fin_cases k
  · change c 0 = a 0 + b 0; rw [hc0, ht1, one_mul]
  · change c 1 = a 1 + b 1; rw [hc1, ht1, one_mul]

/-- The unit link direction vector `u = (h₁ - h₀) / √3` of a unit rhombus. -/
noncomputable def UnitRhombus.dir (R : UnitRhombus) : Plane :=
  (1 / Real.sqrt 3) • (R.h1 - R.h0)

lemma UnitRhombus.diag_eq_sqrt3_dir (R : UnitRhombus) :
    R.h1 - R.h0 = Real.sqrt 3 • R.dir := by
  ext k
  simp [UnitRhombus.dir]

lemma UnitRhombus.dir_normSq (R : UnitRhombus) : normSq2 R.dir = 1 := by
  have hsum := R.diag_eq_sum
  set a := R.s - R.h0
  set b := R.s' - R.h0
  have ha : normSq2 a = 1 := by
    have := dist_sq_eq_normSq2 R.s R.h0; rw [dist_comm, R.d_h0_s] at this; linarith
  have hb : normSq2 b = 1 := by
    have := dist_sq_eq_normSq2 R.s' R.h0; rw [dist_comm, R.d_h0_s'] at this; linarith
  have hab_sq : normSq2 (a - b) = 1 := by
    have h1 : a - b = R.s - R.s' := by dsimp only [a, b]; abel
    rw [h1, ← dist_sq_eq_normSq2, R.d_s_s']; norm_num
  have hab : dot2 a b = 1 / 2 := by have := normSq2_sub a b; linarith
  have hdiag : normSq2 (R.h1 - R.h0) = 3 := by
    rw [hsum]
    simp only [normSq2, dot2, PiLp.add_apply] at ha hb hab ⊢
    linarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp only [normSq2, UnitRhombus.dir, PiLp.smul_apply, smul_eq_mul]
  field_simp [h3ne]
  rw [hs3]
  simpa [normSq2] using hdiag

/-- Decomposition of the two rhombus side vectors from `h₀` (and `h₁`) in the `{u, u⊥}` basis. -/
lemma UnitRhombus.side_basis (R : UnitRhombus) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧
      R.s - R.h0 = (Real.sqrt 3 / 2) • R.dir + (σ / 2) • perp2 R.dir ∧
      R.s' - R.h0 = (Real.sqrt 3 / 2) • R.dir - (σ / 2) • perp2 R.dir := by
  set u := R.dir
  have hu : normSq2 u = 1 := R.dir_normSq
  have hdiag := R.diag_eq_sqrt3_dir
  have hsum := R.diag_eq_sum
  set a := R.s - R.h0
  set b := R.s' - R.h0
  have ha : normSq2 a = 1 := by
    have := dist_sq_eq_normSq2 R.s R.h0; rw [dist_comm, R.d_h0_s] at this; linarith
  have hb : normSq2 b = 1 := by
    have := dist_sq_eq_normSq2 R.s' R.h0; rw [dist_comm, R.d_h0_s'] at this; linarith
  have hab_sq : normSq2 (a - b) = 1 := by
    have h1 : a - b = R.s - R.s' := by dsimp only [a, b]; abel
    rw [h1, ← dist_sq_eq_normSq2, R.d_s_s']; norm_num
  have hab : dot2 a b = 1 / 2 := by have := normSq2_sub a b; linarith
  have hab_add : a + b = Real.sqrt 3 • u := hsum.symm.trans hdiag
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdu : dot2 a u = Real.sqrt 3 / 2 := by
    have h1 : Real.sqrt 3 * dot2 a u = dot2 a (a + b) := by
      rw [hab_add]; simp [dot2]; ring
    have h2 : dot2 a (a + b) = 3 / 2 := by
      simp only [dot2, normSq2, PiLp.add_apply] at ha hab ⊢; linarith
    have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h3 : Real.sqrt 3 * (dot2 a u - Real.sqrt 3 / 2) = 0 := by nlinarith [hs3]
    rcases mul_eq_zero.mp h3 with hz | hz
    · exact (h3ne hz).elim
    · linarith
  set σ := 2 * dot2 a (perp2 u)
  have hdecomp0 : a 0 = dot2 a u * u 0 + dot2 a (perp2 u) * (perp2 u) 0 := by
    simp only [dot2, perp2, normSq2] at hu ⊢
    change a 0 = (a 0 * u 0 + a 1 * u 1) * u 0 + (a 0 * (-u 1) + a 1 * u 0) * (-u 1)
    linear_combination -a 0 * hu
  have hdecomp1 : a 1 = dot2 a u * u 1 + dot2 a (perp2 u) * (perp2 u) 1 := by
    simp only [dot2, perp2, normSq2] at hu ⊢
    change a 1 = (a 0 * u 0 + a 1 * u 1) * u 1 + (a 0 * (-u 1) + a 1 * u 0) * u 0
    linear_combination -a 1 * hu
  have hσ2 : σ ^ 2 = 1 := by
    have hnorm : dot2 a u ^ 2 + dot2 a (perp2 u) ^ 2 = normSq2 a := by
      have hmul : dot2 a u ^ 2 + dot2 a (perp2 u) ^ 2 = normSq2 a * normSq2 u := by
        simp only [dot2, perp2, normSq2]
        change (a 0 * u 0 + a 1 * u 1) ^ 2 + (a 0 * (-u 1) + a 1 * u 0) ^ 2 =
          (a 0 ^ 2 + a 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2)
        ring
      rw [hmul, hu, mul_one]
    dsimp only [σ]
    rw [hdu, ha] at hnorm
    nlinarith [hs3]
  refine ⟨σ, hσ2, ?_, ?_⟩
  · ext k; fin_cases k
    · change a 0 = (Real.sqrt 3 / 2) * u 0 + (σ / 2) * (perp2 u) 0
      rw [hdecomp0, hdu]; dsimp only [σ]; ring
    · change a 1 = (Real.sqrt 3 / 2) * u 1 + (σ / 2) * (perp2 u) 1
      rw [hdecomp1, hdu]; dsimp only [σ]; ring
  · have hb_eq : b = Real.sqrt 3 • u - a := by
      have := congrArg (fun z => z - a) hab_add; simpa using this
    ext k; fin_cases k
    · change b 0 = (Real.sqrt 3 / 2) * u 0 - (σ / 2) * (perp2 u) 0
      have h0 : b 0 = Real.sqrt 3 * u 0 - a 0 := by simpa using congrArg (fun p : Plane => p 0) hb_eq
      rw [h0, hdecomp0, hdu]; dsimp only [σ]; ring
    · change b 1 = (Real.sqrt 3 / 2) * u 1 - (σ / 2) * (perp2 u) 1
      have h1 : b 1 = Real.sqrt 3 * u 1 - a 1 := by simpa using congrArg (fun p : Plane => p 1) hb_eq
      rw [h1, hdecomp1, hdu]; dsimp only [σ]; ring

/-- **Hinge Dot-Product Lemma (Zero Trigonometry):**
At a shared hinge `R₁.h1 = R₂.h0`, if the four side vertices `{R₁.s, R₁.s', R₂.s, R₂.s'}` are
mutually at distance `≥ 1`, then `dot2 R₁.dir R₂.dir ≥ 1 / 2` (turning angle `≤ 60°`). -/
theorem hinge_dot_ge_half (R₁ R₂ : UnitRhombus) (hjoin : R₁.h1 = R₂.h0)
    (d11 : 1 ≤ dist R₁.s R₂.s) (d12 : 1 ≤ dist R₁.s R₂.s')
    (d21 : 1 ≤ dist R₁.s' R₂.s) (d22 : 1 ≤ dist R₁.s' R₂.s') :
    1 / 2 ≤ dot2 R₁.dir R₂.dir := by
  set u := R₁.dir
  set v := R₂.dir
  have hu : normSq2 u = 1 := R₁.dir_normSq
  have hv : normSq2 v = 1 := R₂.dir_normSq
  obtain ⟨σ₁, hσ₁, hs₁, hs₁'⟩ := R₁.side_basis
  obtain ⟨σ₂, hσ₂, hs₂, hs₂'⟩ := R₂.side_basis
  -- Express R₁'s sides relative to the hinge `H = R₁.h1 = R₂.h0`:
  have hw1 : R₁.s - R₁.h1 = (-(Real.sqrt 3 / 2)) • u + (σ₁ / 2) • perp2 u := by
    have hdiag := R₁.diag_eq_sqrt3_dir
    have : R₁.s - R₁.h1 = (R₁.s - R₁.h0) - (R₁.h1 - R₁.h0) := by abel
    rw [this, hs₁, hdiag]
    ext k; fin_cases k <;> simp <;> ring
  have hw2 : R₁.s' - R₁.h1 = (-(Real.sqrt 3 / 2)) • u - (σ₁ / 2) • perp2 u := by
    have hdiag := R₁.diag_eq_sqrt3_dir
    have : R₁.s' - R₁.h1 = (R₁.s' - R₁.h0) - (R₁.h1 - R₁.h0) := by abel
    rw [this, hs₁', hdiag]
    ext k; fin_cases k <;> simp <;> ring
  -- Since all 4 side vertices lie on the unit circle around H, `dist ≥ 1 ↔ dot2 ≤ 1 / 2`.
  have dot_le_half : ∀ p q : Plane, dist R₁.h1 p = 1 → dist R₂.h0 q = 1 → 1 ≤ dist p q →
      dot2 (p - R₁.h1) (q - R₂.h0) ≤ 1 / 2 := by
    intro p q hp hq hpq
    have h1 : normSq2 (p - R₁.h1) = 1 := by
      have := dist_sq_eq_normSq2 p R₁.h1; rw [dist_comm, hp] at this; linarith
    have h2 : normSq2 (q - R₂.h0) = 1 := by
      have := dist_sq_eq_normSq2 q R₂.h0; rw [dist_comm, hq] at this; linarith
    have h3 : 1 ≤ normSq2 ((p - R₁.h1) - (q - R₂.h0)) := by
      have hsub : (p - R₁.h1) - (q - R₂.h0) = p - q := by rw [hjoin]; abel
      rw [hsub, ← dist_sq_eq_normSq2]; nlinarith
    have := normSq2_sub (p - R₁.h1) (q - R₂.h0)
    linarith
  have hd11 := dot_le_half R₁.s R₂.s R₁.d_h1_s R₂.d_h0_s d11
  have hd12 := dot_le_half R₁.s R₂.s' R₁.d_h1_s R₂.d_h0_s' d12
  have hd21 := dot_le_half R₁.s' R₂.s R₁.d_h1_s' R₂.d_h0_s d21
  have hd22 := dot_le_half R₁.s' R₂.s' R₁.d_h1_s' R₂.d_h0_s' d22
  set c := dot2 u v
  set s := dot2 (perp2 u) v
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hmul : c ^ 2 + s ^ 2 = normSq2 u * normSq2 v := by
      simp only [c, s, dot2, perp2, normSq2]
      change (u 0 * v 0 + u 1 * v 1) ^ 2 + ((-u 1) * v 0 + u 0 * v 1) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)
      ring
    rw [hmul, hu, hv, mul_one]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have calc_dot : ∀ (a b : ℝ),
      dot2 ((-(Real.sqrt 3 / 2)) • u + (a / 2) • perp2 u)
           ((Real.sqrt 3 / 2) • v + (b / 2) • perp2 v) =
        (-(3 : ℝ) / 4 + a * b / 4) * c + (Real.sqrt 3 / 4) * (a + b) * s := by
    intro a b
    simp only [dot2, perp2, c, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (-(Real.sqrt 3 / 2) * u 0 + a / 2 * (-u 1)) * (Real.sqrt 3 / 2 * v 0 + b / 2 * (-v 1)) +
           (-(Real.sqrt 3 / 2) * u 1 + a / 2 * u 0) * (Real.sqrt 3 / 2 * v 1 + b / 2 * v 0) =
           (-(3 : ℝ) / 4 + a * b / 4) * (u 0 * v 0 + u 1 * v 1) +
           Real.sqrt 3 / 4 * (a + b) * ((-u 1) * v 0 + u 0 * v 1)
    linear_combination -(1 / 4) * (u 0 * v 0 + u 1 * v 1) * hs3
  rw [hw1, hs₂] at hd11
  rw [hw1, hs₂'] at hd12
  rw [hw2, hs₂] at hd21
  rw [hw2, hs₂'] at hd22
  have e11 : (-(3 : ℝ) / 4 + σ₁ * σ₂ / 4) * c + (Real.sqrt 3 / 4) * (σ₁ + σ₂) * s ≤ 1 / 2 := by
    rw [← calc_dot σ₁ σ₂]; exact hd11
  have e12 : (-(3 : ℝ) / 4 + σ₁ * (-σ₂) / 4) * c + (Real.sqrt 3 / 4) * (σ₁ + (-σ₂)) * s ≤ 1 / 2 := by
    have hsub : (Real.sqrt 3 / 2) • v - (σ₂ / 2) • perp2 v =
        (Real.sqrt 3 / 2) • v + ((-σ₂) / 2) • perp2 v := by
      ext k; fin_cases k <;> simp <;> ring
    rw [hsub] at hd12
    rw [← calc_dot σ₁ (-σ₂)]; exact hd12
  have e21 : (-(3 : ℝ) / 4 + (-σ₁) * σ₂ / 4) * c + (Real.sqrt 3 / 4) * ((-σ₁) + σ₂) * s ≤ 1 / 2 := by
    have hsub : (-(Real.sqrt 3 / 2)) • u - (σ₁ / 2) • perp2 u =
        (-(Real.sqrt 3 / 2)) • u + ((-σ₁) / 2) • perp2 u := by
      ext k; fin_cases k <;> simp <;> ring
    rw [hsub] at hd21
    rw [← calc_dot (-σ₁) σ₂]; exact hd21
  have e22 : (-(3 : ℝ) / 4 + (-σ₁) * (-σ₂) / 4) * c + (Real.sqrt 3 / 4) * ((-σ₁) + (-σ₂)) * s ≤ 1 / 2 := by
    have hsub1 : (-(Real.sqrt 3 / 2)) • u - (σ₁ / 2) • perp2 u =
        (-(Real.sqrt 3 / 2)) • u + ((-σ₁) / 2) • perp2 u := by
      ext k; fin_cases k <;> simp <;> ring
    have hsub2 : (Real.sqrt 3 / 2) • v - (σ₂ / 2) • perp2 v =
        (Real.sqrt 3 / 2) • v + ((-σ₂) / 2) • perp2 v := by
      ext k; fin_cases k <;> simp <;> ring
    rw [hsub1, hsub2] at hd22
    rw [← calc_dot (-σ₁) (-σ₂)]; exact hd22
  have h1 : σ₁ = 1 ∨ σ₁ = -1 := by
    have : (σ₁ - 1) * (σ₁ + 1) = 0 := by linear_combination hσ₁
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have h2 : σ₂ = 1 ∨ σ₂ = -1 := by
    have : (σ₂ - 1) * (σ₂ + 1) = 0 := by linear_combination hσ₂
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have hmain : -c ≤ 1 / 2 ∧ -(1 / 2) * c + (Real.sqrt 3 / 2) * s ≤ 1 / 2 ∧
      -(1 / 2) * c - (Real.sqrt 3 / 2) * s ≤ 1 / 2 := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hc_lo, hs_pos, hs_neg⟩ := hmain
  have habs : |Real.sqrt 3 * s| ≤ 1 + c := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq1 : (Real.sqrt 3 * s) ^ 2 ≤ (1 + c) ^ 2 := by
    rw [← sq_abs (Real.sqrt 3 * s)]
    nlinarith [abs_nonneg (Real.sqrt 3 * s), habs]
  have hsq : 3 * s ^ 2 ≤ (1 + c) ^ 2 := by
    have heq : (Real.sqrt 3 * s) ^ 2 = 3 * s ^ 2 := by linear_combination s ^ 2 * hs3
    linarith
  have hpoly : (1 + c) * (2 - 4 * c) ≤ 0 := by
    have heq : (1 + c) * (2 - 4 * c) = 3 * s ^ 2 - (1 + c) ^ 2 - 3 * (c ^ 2 + s ^ 2 - 1) := by ring
    rw [heq, hcs]
    linarith
  have hpos : 0 < 1 + c := by linarith
  by_contra hlt
  push Not at hlt
  have hgt : 0 < (1 + c) * (2 - 4 * c) := mul_pos hpos (by linarith)
  linarith

/-- Two consecutive `≤ 60°` turns yield `dot2 u₀ u₂ ≥ -1 / 2` (`≤ 120°`). -/
lemma two_step_dot_ge_neg_half {u₀ u₁ u₂ : Plane}
    (h0 : normSq2 u₀ = 1) (h1 : normSq2 u₁ = 1) (h2 : normSq2 u₂ = 1)
    (d01 : 1 / 2 ≤ dot2 u₀ u₁) (d12 : 1 / 2 ≤ dot2 u₁ u₂) :
    -(1 / 2) ≤ dot2 u₀ u₂ := by
  set c₁ := dot2 u₀ u₁
  set s₁ := dot2 u₀ (perp2 u₁)
  set c₂ := dot2 u₂ u₁
  set s₂ := dot2 u₂ (perp2 u₁)
  have hc2 : 1 / 2 ≤ c₂ := by
    dsimp only [c₂]; have : dot2 u₂ u₁ = dot2 u₁ u₂ := by simp [dot2]; ring
    linarith
  have hcs1 : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    have hmul : c₁ ^ 2 + s₁ ^ 2 = normSq2 u₀ * normSq2 u₁ := by
      simp only [c₁, s₁, dot2, perp2, normSq2]
      change (u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1) ^ 2 + (u₀ 0 * (-u₁ 1) + u₀ 1 * u₁ 0) ^ 2 =
        (u₀ 0 ^ 2 + u₀ 1 ^ 2) * (u₁ 0 ^ 2 + u₁ 1 ^ 2)
      ring
    rw [hmul, h0, h1, mul_one]
  have hcs2 : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    have hmul : c₂ ^ 2 + s₂ ^ 2 = normSq2 u₂ * normSq2 u₁ := by
      simp only [c₂, s₂, dot2, perp2, normSq2]
      change (u₂ 0 * u₁ 0 + u₂ 1 * u₁ 1) ^ 2 + (u₂ 0 * (-u₁ 1) + u₂ 1 * u₁ 0) ^ 2 =
        (u₂ 0 ^ 2 + u₂ 1 ^ 2) * (u₁ 0 ^ 2 + u₁ 1 ^ 2)
      ring
    rw [hmul, h2, h1, mul_one]
  have hdot : dot2 u₀ u₂ = c₁ * c₂ + s₁ * s₂ := by
    have hmul : c₁ * c₂ + s₁ * s₂ = dot2 u₀ u₂ * normSq2 u₁ := by
      simp only [c₁, s₁, c₂, s₂, dot2, perp2, normSq2]
      change (u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1) * (u₂ 0 * u₁ 0 + u₂ 1 * u₁ 1) +
        (u₀ 0 * (-u₁ 1) + u₀ 1 * u₁ 0) * (u₂ 0 * (-u₁ 1) + u₂ 1 * u₁ 0) =
        (u₀ 0 * u₂ 0 + u₀ 1 * u₂ 1) * (u₁ 0 ^ 2 + u₁ 1 ^ 2)
      ring
    rw [hmul, h1, mul_one]
  rw [hdot]
  have hs12 : s₁ ^ 2 ≤ 3 / 4 := by nlinarith
  have hs22 : s₂ ^ 2 ≤ 3 / 4 := by nlinarith
  have hprod : (s₁ * s₂) ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith [sq_nonneg s₁, sq_nonneg s₂]
  nlinarith [sq_nonneg (s₁ * s₂ + 3 / 4)]

/-- A chain of `k` unit rhombi sharing consecutive hinges with valid penny separation at each hinge. -/
structure RhombusChain (k : ℕ) where
  R : Fin k → UnitRhombus
  join : ∀ i : ℕ, (hi : i + 1 < k) → (R ⟨i, by omega⟩).h1 = (R ⟨i + 1, hi⟩).h0
  sep_ss : ∀ i : ℕ, (hi : i + 1 < k) → 1 ≤ dist (R ⟨i, by omega⟩).s (R ⟨i + 1, hi⟩).s
  sep_ss' : ∀ i : ℕ, (hi : i + 1 < k) → 1 ≤ dist (R ⟨i, by omega⟩).s (R ⟨i + 1, hi⟩).s'
  sep_s's : ∀ i : ℕ, (hi : i + 1 < k) → 1 ≤ dist (R ⟨i, by omega⟩).s' (R ⟨i + 1, hi⟩).s
  sep_s's' : ∀ i : ℕ, (hi : i + 1 < k) → 1 ≤ dist (R ⟨i, by omega⟩).s' (R ⟨i + 1, hi⟩).s'

private lemma RhombusChain.adj_dot {k : ℕ} (C : RhombusChain k) (i : ℕ) (hi : i + 1 < k) :
    1 / 2 ≤ dot2 (C.R ⟨i, by omega⟩).dir (C.R ⟨i + 1, hi⟩).dir :=
  hinge_dot_ge_half _ _ (C.join i hi) (C.sep_ss i hi) (C.sep_ss' i hi) (C.sep_s's i hi) (C.sep_s's' i hi)

private lemma dot2_comm (u v : Plane) : dot2 u v = dot2 v u := by simp [dot2]; ring

private lemma dot2_add_left (u v w : Plane) : dot2 (u + v) w = dot2 u w + dot2 v w := by
  simp [dot2]; ring

private lemma dot2_smul_left (c : ℝ) (u v : Plane) : dot2 (c • u) v = c * dot2 u v := by
  simp [dot2]; ring

private lemma dot2_self (u : Plane) : dot2 u u = normSq2 u := by simp [dot2, normSq2]; ring

private lemma sqrt3_gt_one : (1 : ℝ) < Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- **Impossibility of `R₇` (Moser spindle, `k = 2`):** end-to-end distance `≥ (3/2)√3 > 1`. -/
theorem R7_impossible (C : RhombusChain 2) :
    dist (C.R 1).h1 (C.R 0).h0 ≠ 1 := by
  set u0 := (C.R 0).dir
  set u1 := (C.R 1).dir
  have hdiff : (C.R 1).h1 - (C.R 0).h0 = Real.sqrt 3 • u0 + Real.sqrt 3 • u1 := by
    have j0 : (C.R 0).h1 = (C.R 1).h0 := C.join 0 (by omega)
    have d0 := (C.R 0).diag_eq_sqrt3_dir
    have d1 := (C.R 1).diag_eq_sqrt3_dir
    calc (C.R 1).h1 - (C.R 0).h0
        = ((C.R 0).h1 - (C.R 0).h0) + ((C.R 1).h1 - (C.R 1).h0) := by rw [← j0]; abel
      _ = Real.sqrt 3 • u0 + Real.sqrt 3 • u1 := by rw [d0, d1]
  have hdot : (3 / 2) * Real.sqrt 3 ≤ dot2 ((C.R 1).h1 - (C.R 0).h0) u0 := by
    rw [hdiff, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_self, (C.R 0).dir_normSq, dot2_comm u1 u0]
    have h01 : 1 / 2 ≤ dot2 u0 u1 := C.adj_dot 0 (by omega)
    nlinarith [Real.sqrt_nonneg 3]
  have hle : dot2 ((C.R 1).h1 - (C.R 0).h0) u0 ≤ dist (C.R 1).h1 (C.R 0).h0 := by
    have := dot2_le_norm ((C.R 1).h1 - (C.R 0).h0) u0 (C.R 0).dir_normSq
    simpa [dist_eq_norm] using this
  linarith [sqrt3_gt_one]

/-- **Impossibility of `R₁₀` (`k = 3`):** end-to-end distance `≥ 2√3 > 1`. -/
theorem R10_impossible (C : RhombusChain 3) :
    dist (C.R 2).h1 (C.R 0).h0 ≠ 1 := by
  set u0 := (C.R 0).dir; set u1 := (C.R 1).dir; set u2 := (C.R 2).dir
  have hdiff : (C.R 2).h1 - (C.R 0).h0 =
      Real.sqrt 3 • u0 + Real.sqrt 3 • u1 + Real.sqrt 3 • u2 := by
    have j0 : (C.R 0).h1 = (C.R 1).h0 := C.join 0 (by omega)
    have j1 : (C.R 1).h1 = (C.R 2).h0 := C.join 1 (by omega)
    have d0 := (C.R 0).diag_eq_sqrt3_dir; have d1 := (C.R 1).diag_eq_sqrt3_dir; have d2 := (C.R 2).diag_eq_sqrt3_dir
    calc (C.R 2).h1 - (C.R 0).h0
        = ((C.R 0).h1 - (C.R 0).h0) + ((C.R 1).h1 - (C.R 1).h0) + ((C.R 2).h1 - (C.R 2).h0) := by
          rw [← j0, ← j1]; abel
      _ = _ := by rw [d0, d1, d2]
  have hdot : 2 * Real.sqrt 3 ≤ dot2 ((C.R 2).h1 - (C.R 0).h0) u1 := by
    rw [hdiff, dot2_add_left, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_smul_left,
      dot2_self, (C.R 1).dir_normSq, dot2_comm u2 u1]
    have h01 : 1 / 2 ≤ dot2 u0 u1 := C.adj_dot 0 (by omega)
    have h12 : 1 / 2 ≤ dot2 u1 u2 := C.adj_dot 1 (by omega)
    nlinarith [Real.sqrt_nonneg 3]
  have hle : dot2 ((C.R 2).h1 - (C.R 0).h0) u1 ≤ dist (C.R 2).h1 (C.R 0).h0 := by
    have := dot2_le_norm ((C.R 2).h1 - (C.R 0).h0) u1 (C.R 1).dir_normSq
    simpa [dist_eq_norm] using this
  linarith [sqrt3_gt_one]

/-- **Impossibility of `R₁₃` (`k = 4`):** end-to-end distance `≥ (3/2)√3 > 1`. -/
theorem R13_impossible (C : RhombusChain 4) :
    dist (C.R 3).h1 (C.R 0).h0 ≠ 1 := by
  set u0 := (C.R 0).dir; set u1 := (C.R 1).dir; set u2 := (C.R 2).dir; set u3 := (C.R 3).dir
  have hdiff : (C.R 3).h1 - (C.R 0).h0 =
      Real.sqrt 3 • u0 + Real.sqrt 3 • u1 + Real.sqrt 3 • u2 + Real.sqrt 3 • u3 := by
    have j0 : (C.R 0).h1 = (C.R 1).h0 := C.join 0 (by omega)
    have j1 : (C.R 1).h1 = (C.R 2).h0 := C.join 1 (by omega)
    have j2 : (C.R 2).h1 = (C.R 3).h0 := C.join 2 (by omega)
    have d0 := (C.R 0).diag_eq_sqrt3_dir; have d1 := (C.R 1).diag_eq_sqrt3_dir
    have d2 := (C.R 2).diag_eq_sqrt3_dir; have d3 := (C.R 3).diag_eq_sqrt3_dir
    calc (C.R 3).h1 - (C.R 0).h0
        = ((C.R 0).h1 - (C.R 0).h0) + ((C.R 1).h1 - (C.R 1).h0) +
          ((C.R 2).h1 - (C.R 2).h0) + ((C.R 3).h1 - (C.R 3).h0) := by
          rw [← j0, ← j1, ← j2]; abel
      _ = _ := by rw [d0, d1, d2, d3]
  have hdot : (3 / 2) * Real.sqrt 3 ≤ dot2 ((C.R 3).h1 - (C.R 0).h0) u1 := by
    rw [hdiff, dot2_add_left, dot2_add_left, dot2_add_left,
      dot2_smul_left, dot2_smul_left, dot2_smul_left, dot2_smul_left,
      dot2_self, (C.R 1).dir_normSq, dot2_comm u2 u1, dot2_comm u3 u1]
    have h01 : 1 / 2 ≤ dot2 u0 u1 := C.adj_dot 0 (by omega)
    have h12 : 1 / 2 ≤ dot2 u1 u2 := C.adj_dot 1 (by omega)
    have h23 : 1 / 2 ≤ dot2 u2 u3 := C.adj_dot 2 (by omega)
    have h13 : -(1 / 2) ≤ dot2 u1 u3 :=
      two_step_dot_ge_neg_half (C.R 1).dir_normSq (C.R 2).dir_normSq (C.R 3).dir_normSq h12 h23
    nlinarith [Real.sqrt_nonneg 3]
  have hle : dot2 ((C.R 3).h1 - (C.R 0).h0) u1 ≤ dist (C.R 3).h1 (C.R 0).h0 := by
    have := dot2_le_norm ((C.R 3).h1 - (C.R 0).h0) u1 (C.R 1).dir_normSq
    simpa [dist_eq_norm] using this
  linarith [sqrt3_gt_one]

/-- **Impossibility of `R₁₆` (`k = 5`):** end-to-end distance `≥ √3 > 1`. -/
theorem R16_impossible (C : RhombusChain 5) :
    dist (C.R 4).h1 (C.R 0).h0 ≠ 1 := by
  set u0 := (C.R 0).dir; set u1 := (C.R 1).dir; set u2 := (C.R 2).dir
  set u3 := (C.R 3).dir; set u4 := (C.R 4).dir
  have hdiff : (C.R 4).h1 - (C.R 0).h0 =
      Real.sqrt 3 • u0 + Real.sqrt 3 • u1 + Real.sqrt 3 • u2 + Real.sqrt 3 • u3 + Real.sqrt 3 • u4 := by
    have j0 : (C.R 0).h1 = (C.R 1).h0 := C.join 0 (by omega)
    have j1 : (C.R 1).h1 = (C.R 2).h0 := C.join 1 (by omega)
    have j2 : (C.R 2).h1 = (C.R 3).h0 := C.join 2 (by omega)
    have j3 : (C.R 3).h1 = (C.R 4).h0 := C.join 3 (by omega)
    have d0 := (C.R 0).diag_eq_sqrt3_dir; have d1 := (C.R 1).diag_eq_sqrt3_dir
    have d2 := (C.R 2).diag_eq_sqrt3_dir; have d3 := (C.R 3).diag_eq_sqrt3_dir; have d4 := (C.R 4).diag_eq_sqrt3_dir
    calc (C.R 4).h1 - (C.R 0).h0
        = ((C.R 0).h1 - (C.R 0).h0) + ((C.R 1).h1 - (C.R 1).h0) +
          ((C.R 2).h1 - (C.R 2).h0) + ((C.R 3).h1 - (C.R 3).h0) + ((C.R 4).h1 - (C.R 4).h0) := by
          rw [← j0, ← j1, ← j2, ← j3]; abel
      _ = _ := by rw [d0, d1, d2, d3, d4]
  have hdot : Real.sqrt 3 ≤ dot2 ((C.R 4).h1 - (C.R 0).h0) u2 := by
    rw [hdiff, dot2_add_left, dot2_add_left, dot2_add_left, dot2_add_left,
      dot2_smul_left, dot2_smul_left, dot2_smul_left, dot2_smul_left, dot2_smul_left,
      dot2_self, (C.R 2).dir_normSq, dot2_comm u3 u2, dot2_comm u4 u2]
    have h01 : 1 / 2 ≤ dot2 u0 u1 := C.adj_dot 0 (by omega)
    have h12 : 1 / 2 ≤ dot2 u1 u2 := C.adj_dot 1 (by omega)
    have h23 : 1 / 2 ≤ dot2 u2 u3 := C.adj_dot 2 (by omega)
    have h34 : 1 / 2 ≤ dot2 u3 u4 := C.adj_dot 3 (by omega)
    have h02 : -(1 / 2) ≤ dot2 u0 u2 :=
      two_step_dot_ge_neg_half (C.R 0).dir_normSq (C.R 1).dir_normSq (C.R 2).dir_normSq h01 h12
    have h24 : -(1 / 2) ≤ dot2 u2 u4 :=
      two_step_dot_ge_neg_half (C.R 2).dir_normSq (C.R 3).dir_normSq (C.R 4).dir_normSq h23 h34
    nlinarith [Real.sqrt_nonneg 3]
  have hle : dot2 ((C.R 4).h1 - (C.R 0).h0) u2 ≤ dist (C.R 4).h1 (C.R 0).h0 := by
    have := dot2_le_norm ((C.R 4).h1 - (C.R 0).h0) u2 (C.R 2).dir_normSq
    simpa [dist_eq_norm] using this
  linarith [sqrt3_gt_one]

end Erdos1066
