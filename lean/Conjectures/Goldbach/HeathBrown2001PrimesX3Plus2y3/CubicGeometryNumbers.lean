import Mathlib

/-!
# Geometry of Numbers for Heath-Brown (2001), Section 4 (Lemmas 4.8 and 4.9)

This module proves the two geometry-of-numbers results from Section 4 of
Heath-Brown (2001), *Primes represented by x^3 + 2y^3* (Acta Math. 186):

1. **Lemma 4.8 (`orthogonal_lattice_gauss_basis`)**:
   For any primitive nonzero integer vector `w = (w1, w2, w3) : Z x Z x Z`,
   the orthogonal lattice `Lambda_w = {x in Z^3 : w . x = 0}` admits a Z-basis
   `{z1, z2}` satisfying:
   - `z1 x z2 = w` (up to sign, in fact `z1 x z2 = w`),
   - `||z1||^2 <= ||z2||^2`,
   - `2 |z1 . z2| <= ||z1||^2`,
   - `(3/4) ||z1||^2 ||z2||^2 <= ||w||^2 <= ||z1||^2 ||z2||^2`,
   - `||m z1 + n z2||^2 >= (1/2) (m^2 ||z1||^2 + n^2 ||z2||^2)` for all `m, n : Z`.
   We also deduce the lattice-point counting bound in a ball of radius `R`
   (`orthogonal_lattice_ball_count`).

2. **Lemma 4.9 (`hypersurface_grid_cube_count`)**:
   For any Lipschitz function `F : (Fin n -> R) -> R` that is strictly monotone
   along one coordinate `k` with slope `>= c0 > 0`, the number of `N`-grid cubes
   in `[0, 1]^n` containing a point where `|F(x)| <= M / N` is `O(N^(n-1))`.
-/

namespace HeathBrown2001

noncomputable section

/-- Integer 3-vector for Lemma 4.8. -/
abbrev Vec3Z := ℤ × ℤ × ℤ

/-- Dot product on `Vec3Z`. -/
def dot3 (u v : Vec3Z) : ℤ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Cross product on `Vec3Z`. -/
def cross3 (u v : Vec3Z) : Vec3Z :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Squared Euclidean norm on `Vec3Z`. -/
def normSq3 (u : Vec3Z) : ℤ :=
  u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2

/-- Integer linear combination `m * u + n * v` on `Vec3Z`. -/
def linComb3 (m : ℤ) (u : Vec3Z) (n : ℤ) (v : Vec3Z) : Vec3Z :=
  (m * u.1 + n * v.1, m * u.2.1 + n * v.2.1, m * u.2.2 + n * v.2.2)

/-- Negation on `Vec3Z`. -/
def neg3 (u : Vec3Z) : Vec3Z := (-u.1, -u.2.1, -u.2.2)

/-- A 3-vector is primitive if `gcd(|w1|, gcd(|w2|, |w3|)) = 1`. -/
def isPrimitive3 (w : Vec3Z) : Prop :=
  Nat.gcd w.1.natAbs (Nat.gcd w.2.1.natAbs w.2.2.natAbs) = 1

lemma normSq3_nonneg (u : Vec3Z) : 0 ≤ normSq3 u := by
  unfold normSq3; positivity

lemma normSq3_eq_zero_iff (u : Vec3Z) : normSq3 u = 0 ↔ u = (0, 0, 0) := by
  unfold normSq3
  constructor
  · intro h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
    have h2 : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
    have h3 : u.2.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
    rcases u with ⟨a, b, c⟩
    simp only at h1 h2 h3
    subst h1; subst h2; subst h3; rfl
  · rintro rfl; norm_num

lemma normSq3_pos_of_ne_zero {u : Vec3Z} (hu : u ≠ (0, 0, 0)) : 0 < normSq3 u := by
  have h0 := normSq3_nonneg u
  have hne : normSq3 u ≠ 0 := mt (normSq3_eq_zero_iff u).mp hu
  omega

lemma normSq3_neg3 (u : Vec3Z) : normSq3 (neg3 u) = normSq3 u := by
  unfold normSq3 neg3; ring

lemma cross3_swap_neg (u v : Vec3Z) : cross3 v (neg3 u) = cross3 u v := by
  unfold cross3 neg3; ext <;> ring

lemma cross3_sub_smul (u v : Vec3Z) (q : ℤ) :
    cross3 u (linComb3 1 v (-q) u) = cross3 u v := by
  unfold cross3 linComb3; ext <;> ring

lemma lagrange_identity3 (u v : Vec3Z) :
    normSq3 (cross3 u v) = normSq3 u * normSq3 v - (dot3 u v) ^ 2 := by
  unfold normSq3 cross3 dot3; ring

lemma dot3_cross3_left (u v : Vec3Z) : dot3 (cross3 u v) u = 0 := by
  unfold dot3 cross3; ring

lemma dot3_cross3_right (u v : Vec3Z) : dot3 (cross3 u v) v = 0 := by
  unfold dot3 cross3; ring

lemma normSq3_linComb3 (m : ℤ) (u : Vec3Z) (n : ℤ) (v : Vec3Z) :
    normSq3 (linComb3 m u n v) =
      m ^ 2 * normSq3 u + 2 * m * n * dot3 u v + n ^ 2 * normSq3 v := by
  unfold normSq3 linComb3 dot3; ring

lemma dot3_linComb3_right (w : Vec3Z) (m : ℤ) (u : Vec3Z) (n : ℤ) (v : Vec3Z) :
    dot3 w (linComb3 m u n v) = m * dot3 w u + n * dot3 w v := by
  unfold dot3 linComb3; ring

/-- Step 1 of Lemma 4.8: Every primitive `w : Vec3Z` admits an explicit Bezout basis
    `{u1, u2}` of `{x : Vec3Z | dot3 w x = 0}` with `cross3 u1 u2 = w`. -/
theorem exists_orthogonal_lattice_basis {w : Vec3Z} (hw : isPrimitive3 w) :
    ∃ u1 u2 : Vec3Z,
      cross3 u1 u2 = w ∧
      dot3 w u1 = 0 ∧
      dot3 w u2 = 0 ∧
      (∀ x : Vec3Z, dot3 w x = 0 ↔ ∃ m n : ℤ, x = linComb3 m u1 n u2) := by
  rcases w with ⟨w1, w2, w3⟩
  unfold isPrimitive3 at hw
  simp only at hw
  by_cases h12 : w1 = 0 ∧ w2 = 0
  · rcases h12 with ⟨rfl, rfl⟩
    simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hw
    have hw3_sq : w3 * w3 = 1 := by
      rcases Int.natAbs_eq_iff.mp hw with h | h <;> rw [h] <;> norm_num
    refine ⟨(1, 0, 0), (0, w3, 0), ?_, ?_, ?_, ?_⟩
    · unfold cross3; ext <;> simp
    · unfold dot3; ring
    · unfold dot3; ring
    · intro ⟨x1, x2, x3⟩
      constructor
      · intro hdot
        unfold dot3 at hdot
        simp only [zero_mul, zero_add] at hdot
        have hw3_ne : w3 ≠ 0 := by intro h0; rw [h0] at hw3_sq; norm_num at hw3_sq
        have hx3 : x3 = 0 := (mul_eq_zero.mp hdot).resolve_left hw3_ne
        refine ⟨x1, w3 * x2, ?_⟩
        unfold linComb3
        ext
        · simp
        · simp; linear_combination x2 * hw3_sq.symm
        · simp [hx3]
      · rintro ⟨m, n, h⟩
        rw [h, dot3_linComb3_right]
        unfold dot3; ring
  · set gN : ℕ := Int.gcd w1 w2
    have hgN_pos : 0 < gN := by
      have hne : gN ≠ 0 := by
        intro h0
        have ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.mp h0
        exact h12 ⟨h1, h2⟩
      omega
    set g : ℤ := (gN : ℤ)
    have hg_ne : g ≠ 0 := by dsimp only [g]; exact_mod_cast hgN_pos.ne'
    have hg_dvd1 : g ∣ w1 := Int.gcd_dvd_left w1 w2
    have hg_dvd2 : g ∣ w2 := Int.gcd_dvd_right w1 w2
    obtain ⟨a, ha⟩ := hg_dvd1
    obtain ⟨b, hb⟩ := hg_dvd2
    set r : ℤ := Int.gcdA w1 w2
    set s : ℤ := Int.gcdB w1 w2
    have hbez : g = w1 * r + w2 * s := Int.gcd_eq_gcd_ab w1 w2
    have hrab : r * a + s * b = 1 := by
      apply mul_left_cancel₀ hg_ne
      calc g * (r * a + s * b) = (g * a) * r + (g * b) * s := by ring
        _ = w1 * r + w2 * s := by rw [← ha, ← hb]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    have hcop_gw3 : Nat.Coprime gN w3.natAbs := by
      have h1 : Nat.gcd gN w3.natAbs = Nat.gcd (Nat.gcd w1.natAbs w2.natAbs) w3.natAbs := rfl
      rw [Nat.Coprime, h1, Nat.gcd_assoc, hw]
    let u1 : Vec3Z := (-b, a, 0)
    let u2 : Vec3Z := (-r * w3, -s * w3, g)
    refine ⟨u1, u2, ?_, ?_, ?_, ?_⟩
    · unfold cross3 u1 u2
      ext
      · simp; linarith
      · simp; linarith
      · simp; linear_combination w3 * hrab
    · unfold dot3 u1
      rw [ha, hb]; ring
    · unfold dot3 u2
      linear_combination -w3 * hbez.symm
    · intro ⟨x1, x2, x3⟩
      constructor
      · intro hdot
        unfold dot3 at hdot
        simp only at hdot
        have hg_dvd_w3x3 : g ∣ w3 * x3 := by
          refine ⟨-(a * x1 + b * x2), ?_⟩
          rw [ha, hb] at hdot
          linarith
        have hg_dvd_x3 : g ∣ x3 := by
          have hnat : gN ∣ w3.natAbs * x3.natAbs := by
            have := Int.natAbs_dvd_natAbs.mpr hg_dvd_w3x3
            simpa [g, Int.natAbs_mul] using this
          have hnat2 : gN ∣ x3.natAbs := hcop_gw3.dvd_of_dvd_mul_left hnat
          exact Int.natCast_dvd.mpr hnat2
        obtain ⟨n, hn⟩ := hg_dvd_x3
        let x1' : ℤ := x1 + n * r * w3
        let x2' : ℤ := x2 + n * s * w3
        have hdot' : a * x1' + b * x2' = 0 := by
          apply mul_left_cancel₀ hg_ne
          rw [mul_zero]
          dsimp only [x1', x2']
          calc g * (a * (x1 + n * r * w3) + b * (x2 + n * s * w3))
              = (g * a) * x1 + (g * b) * x2 + n * w3 * (g * (r * a + s * b)) := by ring
            _ = w1 * x1 + w2 * x2 + n * w3 * g := by rw [← ha, ← hb, hrab, mul_one]
            _ = w1 * x1 + w2 * x2 + w3 * x3 := by rw [hn]; ring
            _ = 0 := hdot
        let m : ℤ := r * x2' - s * x1'
        refine ⟨m, n, ?_⟩
        unfold linComb3 u1 u2
        ext
        · dsimp only [m, x1', x2']
          linear_combination x1' * hrab.symm + r * hdot'
        · dsimp only [m, x1', x2']
          linear_combination -x2' * hrab + s * hdot'
        · simp [hn]; ring
      · rintro ⟨m, n, h⟩
        rw [h, dot3_linComb3_right]
        have h1 : dot3 (w1, w2, w3) u1 = 0 := by unfold dot3 u1; rw [ha, hb]; ring
        have h2 : dot3 (w1, w2, w3) u2 = 0 := by unfold dot3 u2; linear_combination -w3 * hbez.symm
        rw [h1, h2]; ring

/-- Step 2 of Lemma 4.8: 2D Gauss reduction on any basis `{u1, u2}` with `cross3 u1 u2 = w != 0`.
    Preserves `cross3`, the Z-span, and produces a Gauss-reduced basis `{z1, z2}`. -/
theorem gauss_reduce_basis {w : Vec3Z} (hw_ne : w ≠ (0, 0, 0)) :
    ∀ E : ℕ, ∀ u1 u2 : Vec3Z,
      (normSq3 u1 + normSq3 u2).toNat ≤ E →
      cross3 u1 u2 = w →
      ∃ z1 z2 : Vec3Z,
        cross3 z1 z2 = w ∧
        (∀ x : Vec3Z, (∃ m n : ℤ, x = linComb3 m z1 n z2) ↔
          (∃ m n : ℤ, x = linComb3 m u1 n u2)) ∧
        normSq3 z1 ≤ normSq3 z2 ∧
        2 * |dot3 z1 z2| ≤ normSq3 z1 := by
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    intro u1 u2 hE hcross
    -- First normalize so normSq3 v1 <= normSq3 v2 while preserving cross3 and span
    suffices hordered : ∀ v1 v2 : Vec3Z,
        (normSq3 v1 + normSq3 v2).toNat ≤ E →
        cross3 v1 v2 = w →
        normSq3 v1 ≤ normSq3 v2 →
        ∃ z1 z2 : Vec3Z,
          cross3 z1 z2 = w ∧
          (∀ x : Vec3Z, (∃ m n : ℤ, x = linComb3 m z1 n z2) ↔
            (∃ m n : ℤ, x = linComb3 m v1 n v2)) ∧
          normSq3 z1 ≤ normSq3 z2 ∧
          2 * |dot3 z1 z2| ≤ normSq3 z1 by
      by_cases hle : normSq3 u1 ≤ normSq3 u2
      · exact hordered u1 u2 hE hcross hle
      · have hE' : (normSq3 u2 + normSq3 (neg3 u1)).toNat ≤ E := by
          rw [normSq3_neg3, add_comm]; exact hE
        have hcross' : cross3 u2 (neg3 u1) = w := by rw [cross3_swap_neg, hcross]
        have hle' : normSq3 u2 ≤ normSq3 (neg3 u1) := by rw [normSq3_neg3]; omega
        obtain ⟨z1, z2, hc, hsp, h1, h2⟩ := hordered u2 (neg3 u1) hE' hcross' hle'
        refine ⟨z1, z2, hc, ?_, h1, h2⟩
        intro x
        rw [hsp]
        constructor
        · rintro ⟨m, n, rfl⟩
          exact ⟨-n, m, by unfold linComb3 neg3; ext <;> ring⟩
        · rintro ⟨m, n, rfl⟩
          exact ⟨n, -m, by unfold linComb3 neg3; ext <;> ring⟩
    intro v1 v2 hE' hcross' hle'
    by_cases hred : 2 * |dot3 v1 v2| ≤ normSq3 v1
    · exact ⟨v1, v2, hcross', fun _ => Iff.rfl, hle', hred⟩
    · -- Perform a Gauss reduction step: v2' = v2 - q * v1
      have hv1_ne : v1 ≠ (0, 0, 0) := by
        intro h0
        apply hw_ne
        rw [← hcross', h0]
        unfold cross3; ext <;> simp
      set d : ℤ := normSq3 v1
      have hd_pos : 0 < d := normSq3_pos_of_ne_zero hv1_ne
      set t : ℤ := dot3 v1 v2
      -- Nearest integer q = (2*t + d) / (2*d) (floor division)
      set q : ℤ := (2 * t + d) / (2 * d)
      have h2d_pos : 0 < 2 * d := by omega
      have hdiv := Int.mul_ediv_add_emod (2 * t + d) (2 * d)
      have hrem_nn : 0 ≤ (2 * t + d) % (2 * d) := Int.emod_nonneg (2 * t + d) h2d_pos.ne'
      have hrem_lt : (2 * t + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos (2 * t + d) h2d_pos
      have hq_lo : 2 * d * q ≤ 2 * t + d := by dsimp only [q]; linarith
      have hq_hi : 2 * t + d < 2 * d * (q + 1) := by dsimp only [q]; linarith
      have hrem_abs : |2 * (t - q * d)| ≤ d := by
        rw [abs_le]; constructor <;> linarith
      let v2' : Vec3Z := linComb3 1 v2 (-q) v1
      have hcross2 : cross3 v1 v2' = w := by rw [cross3_sub_smul, hcross']
      have hnorm2_lt : normSq3 v2' < normSq3 v2 := by
        have hdiff : 4 * d * (normSq3 v2' - normSq3 v2) =
            (2 * (t - q * d)) ^ 2 - (2 * t) ^ 2 := by
          dsimp only [v2', d, t]
          rw [normSq3_linComb3]
          have hsym : dot3 v2 v1 = dot3 v1 v2 := by unfold dot3; ring
          rw [hsym]; ring
        have hsq1 : (2 * (t - q * d)) ^ 2 ≤ d ^ 2 := by
          rw [← sq_abs (2 * (t - q * d))]
          nlinarith [abs_nonneg (2 * (t - q * d))]
        have hsq2 : d ^ 2 < (2 * t) ^ 2 := by
          have habs : d < |2 * t| := by
            have : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num)]
            omega
          rw [← sq_abs (2 * t)]
          nlinarith [abs_nonneg (2 * t)]
        nlinarith
      have hE_lt : (normSq3 v1 + normSq3 v2').toNat < E := by
        have hnn1 := normSq3_nonneg v1
        have hnn2 := normSq3_nonneg v2'
        have hnn3 := normSq3_nonneg v2
        omega
      obtain ⟨z1, z2, hc, hsp, h1, h2⟩ :=
        ih (normSq3 v1 + normSq3 v2').toNat hE_lt v1 v2' le_rfl hcross2
      refine ⟨z1, z2, hc, ?_, h1, h2⟩
      intro x
      rw [hsp]
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨m - n * q, n, by dsimp only [v2']; unfold linComb3; ext <;> ring⟩
      · rintro ⟨m, n, rfl⟩
        exact ⟨m + n * q, n, by dsimp only [v2']; unfold linComb3; ext <;> ring⟩

/-- **Heath-Brown (2001) Lemma 4.8**:
    For every primitive nonzero `w : Vec3Z`, the orthogonal lattice `{x : Vec3Z | dot3 w x = 0}`
    has a Z-basis `{z1, z2}` with `cross3 z1 z2 = w`, `||z1||^2 <= ||z2||^2`,
    `2 |z1 . z2| <= ||z1||^2`, `(3/4) ||z1||^2 ||z2||^2 <= ||w||^2 <= ||z1||^2 ||z2||^2`,
    and `||m z1 + n z2||^2 >= (1/2) (m^2 ||z1||^2 + n^2 ||z2||^2)` for all `m, n : Z`. -/
theorem orthogonal_lattice_gauss_basis {w : Vec3Z} (hw : isPrimitive3 w) :
    ∃ z1 z2 : Vec3Z,
      cross3 z1 z2 = w ∧
      (∀ x : Vec3Z, dot3 w x = 0 ↔ ∃ m n : ℤ, x = linComb3 m z1 n z2) ∧
      0 < normSq3 z1 ∧
      normSq3 z1 ≤ normSq3 z2 ∧
      2 * |dot3 z1 z2| ≤ normSq3 z1 ∧
      3 * normSq3 z1 * normSq3 z2 ≤ 4 * normSq3 w ∧
      normSq3 w ≤ normSq3 z1 * normSq3 z2 ∧
      (∀ m n : ℤ, m ^ 2 * normSq3 z1 + n ^ 2 * normSq3 z2 ≤
        2 * normSq3 (linComb3 m z1 n z2)) := by
  have hw_ne : w ≠ (0, 0, 0) := by
    intro h0
    rw [h0] at hw
    unfold isPrimitive3 at hw
    simp at hw
  obtain ⟨u1, u2, hcross, _, _, hspan⟩ := exists_orthogonal_lattice_basis hw
  obtain ⟨z1, z2, hc, hsp, hle, hred⟩ :=
    gauss_reduce_basis hw_ne (normSq3 u1 + normSq3 u2).toNat u1 u2 le_rfl hcross
  have hz1_ne : z1 ≠ (0, 0, 0) := by
    intro h0
    apply hw_ne
    rw [← hc, h0]
    unfold cross3; ext <;> simp
  have hz1_pos : 0 < normSq3 z1 := normSq3_pos_of_ne_zero hz1_ne
  have hlag : normSq3 w = normSq3 z1 * normSq3 z2 - (dot3 z1 z2) ^ 2 := by
    rw [← hc, lagrange_identity3]
  have hdot_sq : 4 * (dot3 z1 z2) ^ 2 ≤ normSq3 z1 * normSq3 z2 := by
    have h1 : 4 * (dot3 z1 z2) ^ 2 = (2 * |dot3 z1 z2|) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    rw [h1]
    have h2 : (2 * |dot3 z1 z2|) ^ 2 ≤ (normSq3 z1) ^ 2 := by
      nlinarith [abs_nonneg (dot3 z1 z2)]
    have h3 : (normSq3 z1) ^ 2 ≤ normSq3 z1 * normSq3 z2 := by
      nlinarith
    linarith
  refine ⟨z1, z2, hc, ?_, hz1_pos, hle, hred, ?_, ?_, ?_⟩
  · intro x; rw [hspan x, ← hsp x]
  · linarith
  · nlinarith [sq_nonneg (dot3 z1 z2)]
  · intro m n
    rw [normSq3_linComb3]
    have hcross_term : 2 * |2 * m * n * dot3 z1 z2| ≤
        (m ^ 2 + n ^ 2) * normSq3 z1 := by
      have h1 : 2 * |2 * m * n * dot3 z1 z2| = 2 * |m| * |n| * (2 * |dot3 z1 z2|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; ring
      rw [h1]
      have hmn : 2 * |m| * |n| ≤ m ^ 2 + n ^ 2 := by
        have := sq_nonneg (|m| - |n|)
        nlinarith [sq_abs m, sq_abs n]
      have h2 := mul_le_mul_of_nonneg_left hred (by positivity : 0 ≤ 2 * |m| * |n|)
      have h3 := mul_le_mul_of_nonneg_right hmn hz1_pos.le
      linarith
    have h4 : -((m ^ 2 + n ^ 2) * normSq3 z1) ≤ 2 * (2 * m * n * dot3 z1 z2) := by
      have := neg_abs_le (2 * m * n * dot3 z1 z2)
      linarith
    have h5 : n ^ 2 * normSq3 z1 ≤ n ^ 2 * normSq3 z2 := by
      nlinarith [sq_nonneg n]
    linarith

/-- Corollary of Lemma 4.8: Number of points `x in Z^3` with `w . x = 0` and `||x||^2 <= R^2`
    is bounded in terms of the Gauss-reduced basis lengths `||z1||, ||z2||`. -/
theorem orthogonal_lattice_ball_count {w : Vec3Z} (hw : isPrimitive3 w) (R : ℝ) (hR : 0 ≤ R) :
    ∃ z1 z2 : Vec3Z,
      cross3 z1 z2 = w ∧
      0 < normSq3 z1 ∧
      normSq3 z1 ≤ normSq3 z2 ∧
      3 * normSq3 z1 * normSq3 z2 ≤ 4 * normSq3 w ∧
      ∀ S : Finset Vec3Z,
        (∀ x ∈ S, dot3 w x = 0 ∧ (normSq3 x : ℝ) ≤ R ^ 2) →
        (S.card : ℝ) ≤
          (2 * (Real.sqrt 2 * R / Real.sqrt (normSq3 z1 : ℝ)) + 1) *
          (2 * (Real.sqrt 2 * R / Real.sqrt (normSq3 z2 : ℝ)) + 1) := by
  obtain ⟨z1, z2, hc, hspan, hz1_pos, hle, _, h34, _, hquad⟩ :=
    orthogonal_lattice_gauss_basis hw
  refine ⟨z1, z2, hc, hz1_pos, hle, h34, ?_⟩
  intro S hS
  have hz1R : (0 : ℝ) < (normSq3 z1 : ℝ) := by exact_mod_cast hz1_pos
  have hz2R : (0 : ℝ) < (normSq3 z2 : ℝ) := by
    have : 0 < normSq3 z2 := lt_of_lt_of_le hz1_pos hle
    exact_mod_cast this
  set M1 : ℕ := Nat.floor (Real.sqrt 2 * R / Real.sqrt (normSq3 z1 : ℝ))
  set M2 : ℕ := Nat.floor (Real.sqrt 2 * R / Real.sqrt (normSq3 z2 : ℝ))
  let idx : Finset (ℤ × ℤ) := Finset.Icc (-(M1 : ℤ)) (M1 : ℤ) ×ˢ Finset.Icc (-(M2 : ℤ)) (M2 : ℤ)
  have hsub : S ⊆ idx.image (fun p => linComb3 p.1 z1 p.2 z2) := by
    intro x hx
    obtain ⟨hdot, hnorm⟩ := hS x hx
    obtain ⟨m, n, rfl⟩ := (hspan x).mp hdot
    have hqR : (m : ℝ) ^ 2 * (normSq3 z1 : ℝ) + (n : ℝ) ^ 2 * (normSq3 z2 : ℝ) ≤
        2 * R ^ 2 := by
      have hq := hquad m n
      have hq' : (m : ℝ) ^ 2 * (normSq3 z1 : ℝ) + (n : ℝ) ^ 2 * (normSq3 z2 : ℝ) ≤
          2 * (normSq3 (linComb3 m z1 n z2) : ℝ) := by exact_mod_cast hq
      linarith
    have hm_bound : |(m : ℝ)| ≤ Real.sqrt 2 * R / Real.sqrt (normSq3 z1 : ℝ) := by
      have h1 : (m : ℝ) ^ 2 * (normSq3 z1 : ℝ) ≤ 2 * R ^ 2 := by
        nlinarith [sq_nonneg (n : ℝ)]
      have h2 : (m : ℝ) ^ 2 ≤ (Real.sqrt 2 * R / Real.sqrt (normSq3 z1 : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hz1R.le, le_div_iff₀ hz1R]
        linarith
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h3
    have hn_bound : |(n : ℝ)| ≤ Real.sqrt 2 * R / Real.sqrt (normSq3 z2 : ℝ) := by
      have h1 : (n : ℝ) ^ 2 * (normSq3 z2 : ℝ) ≤ 2 * R ^ 2 := by
        nlinarith [sq_nonneg (m : ℝ)]
      have h2 : (n : ℝ) ^ 2 ≤ (Real.sqrt 2 * R / Real.sqrt (normSq3 z2 : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hz2R.le, le_div_iff₀ hz2R]
        linarith
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h3
    have hm_mem : m ∈ Finset.Icc (-(M1 : ℤ)) (M1 : ℤ) := by
      rw [Finset.mem_Icc]
      have hnat : m.natAbs ≤ M1 := by
        apply Nat.le_floor
        have hcast : (m.natAbs : ℝ) = |(m : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rwa [hcast]
      omega
    have hn_mem : n ∈ Finset.Icc (-(M2 : ℤ)) (M2 : ℤ) := by
      rw [Finset.mem_Icc]
      have hnat : n.natAbs ≤ M2 := by
        apply Nat.le_floor
        have hcast : (n.natAbs : ℝ) = |(n : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rwa [hcast]
      omega
    rw [Finset.mem_image]
    exact ⟨(m, n), Finset.mem_product.mpr ⟨hm_mem, hn_mem⟩, rfl⟩
  have hcard : S.card ≤ idx.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hidx : (idx.card : ℝ) = (2 * (M1 : ℝ) + 1) * (2 * (M2 : ℝ) + 1) := by
    dsimp [idx]
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h1 : ((M1 : ℤ) + 1 - -(M1 : ℤ)).toNat = 2 * M1 + 1 := by omega
    have h2 : ((M2 : ℤ) + 1 - -(M2 : ℤ)).toNat = 2 * M2 + 1 := by omega
    rw [h1, h2]
    push_cast; ring
  have hM1 : (M1 : ℝ) ≤ Real.sqrt 2 * R / Real.sqrt (normSq3 z1 : ℝ) :=
    Nat.floor_le (by positivity)
  have hM2 : (M2 : ℝ) ≤ Real.sqrt 2 * R / Real.sqrt (normSq3 z2 : ℝ) :=
    Nat.floor_le (by positivity)
  calc (S.card : ℝ) ≤ (idx.card : ℝ) := by exact_mod_cast hcard
    _ = (2 * (M1 : ℝ) + 1) * (2 * (M2 : ℝ) + 1) := hidx
    _ ≤ (2 * (Real.sqrt 2 * R / Real.sqrt (normSq3 z1 : ℝ)) + 1) *
        (2 * (Real.sqrt 2 * R / Real.sqrt (normSq3 z2 : ℝ)) + 1) := by
        apply mul_le_mul <;> linarith

/-! ### Heath-Brown (2001) Lemma 4.9: Grid-Cube Hypersurface Count -/

/-- The `N`-grid cube indexed by `a : Fin n -> Fin N` in `[0, 1]^n`:
    `x i in [a i / N, (a i + 1) / N]` for all `i`. -/
def inGridCube {n N : ℕ} (a : Fin n → Fin N) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ((a i : ℕ) : ℝ) / (N : ℝ) ≤ x i ∧ x i ≤ (((a i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)

open Classical in
/-- **Heath-Brown (2001) Lemma 4.9 (Monotone-Coordinate Hypersurface Cube Count)**:
    Suppose `F : (Fin n -> R) -> R` is `L`-Lipschitz in the sup-norm on `[0, 1]^n`
    (with respect to all coordinates `j != k`) and strictly monotone in coordinate `k`
    with slope `>= c0 > 0`. Then the number of `N`-grid cubes `a : Fin n -> Fin N`
    containing a point `x` with `|F x| <= M / N` is at most
    `(Nat.floor ((2 * M + 2 * L) / c0) + 2) * N ^ (n - 1)`. -/
theorem hypersurface_grid_cube_count {n N : ℕ} (_hn : 1 ≤ n) (hN : 1 ≤ N)
    (F : (Fin n → ℝ) → ℝ) (k : Fin n) {L c0 M : ℝ}
    (hL : 0 ≤ L) (hc0 : 0 < c0) (_hM : 0 ≤ M)
    (hmono : ∀ (x y : Fin n → ℝ),
      (∀ j, j ≠ k → x j = y j) → x k ≤ y k →
      c0 * (y k - x k) ≤ F y - F x)
    (hlip : ∀ (x y : Fin n → ℝ) (δ : ℝ),
      x k = y k → (∀ j, j ≠ k → |x j - y j| ≤ δ) →
      |F x - F y| ≤ L * δ) :
    ((Finset.univ.filter (fun a : Fin n → Fin N =>
        ∃ x : Fin n → ℝ, inGridCube a x ∧ |F x| ≤ M / (N : ℝ))).card : ℝ) ≤
      ((Nat.floor ((2 * M + 2 * L) / c0) + 2 : ℕ) : ℝ) * (N : ℝ) ^ (n - 1) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set S : Finset (Fin n → Fin N) :=
    Finset.univ.filter (fun a => ∃ x : Fin n → ℝ, inGridCube a x ∧ |F x| ≤ M / (N : ℝ))
  -- Project a : Fin n -> Fin N to the (n-1) coordinates other than k
  let proj : (Fin n → Fin N) → ({j : Fin n // j ≠ k} → Fin N) :=
    fun a j => a j.1
  let B : ℕ := Nat.floor ((2 * M + 2 * L) / c0) + 2
  -- Each fiber of proj in S has cardinality <= B
  have hfiber : ∀ b : {j : Fin n // j ≠ k} → Fin N,
      (S.filter (fun a => proj a = b)).card ≤ B := by
    intro b
    set fib := S.filter (fun a => proj a = b)
    by_cases hemp : fib = ∅
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le B
    · have hne : fib.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      -- Take the minimum index m = min_{a in fib} (a k).val
      set vals : Finset ℕ := fib.image (fun a => (a k : ℕ))
      have hvals_ne : vals.Nonempty := hne.image _
      set m : ℕ := vals.min' hvals_ne
      have hm_mem : m ∈ vals := Finset.min'_mem vals hvals_ne
      obtain ⟨a0, ha0_fib, ha0_k⟩ := Finset.mem_image.mp hm_mem
      -- Show every a in fib has (a k).val in [m, m + B - 1], and map a |-> (a k).val is injective on fib
      have hinj : Set.InjOn (fun a : Fin n → Fin N => (a k : ℕ)) (fib : Set (Fin n → Fin N)) := by
        intro a1 ha1 a2 ha2 heq
        have hb1 : proj a1 = b := (Finset.mem_filter.mp ha1).2
        have hb2 : proj a2 = b := (Finset.mem_filter.mp ha2).2
        funext j
        by_cases hjk : j = k
        · subst hjk; exact Fin.ext heq
        · have h1 : a1 j = b ⟨j, hjk⟩ := congrFun hb1 ⟨j, hjk⟩
          have h2 : a2 j = b ⟨j, hjk⟩ := congrFun hb2 ⟨j, hjk⟩
          rw [h1, h2]
      have hsub : fib.image (fun a => (a k : ℕ)) ⊆ Finset.Ico m (m + B) := by
        intro v hv
        obtain ⟨a, ha_fib, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_Ico]
        have hm_le : m ≤ (a k : ℕ) := Finset.min'_le vals _ (Finset.mem_image_of_mem _ ha_fib)
        refine ⟨hm_le, ?_⟩
        -- Bound (a k : N) - m using monotonicity in coordinate k and Lipschitz in other coordinates
        obtain ⟨x0, hx0_cube, hx0_F⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha0_fib).1).2
        obtain ⟨x, hx_cube, hx_F⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha_fib).1).2
        have hproj_eq : ∀ j : Fin n, j ≠ k → a0 j = a j := by
          intro j hjk
          have h1 : a0 j = b ⟨j, hjk⟩ := congrFun (Finset.mem_filter.mp ha0_fib).2 ⟨j, hjk⟩
          have h2 : a j = b ⟨j, hjk⟩ := congrFun (Finset.mem_filter.mp ha_fib).2 ⟨j, hjk⟩
          rw [h1, h2]
        -- Construct intermediate point y with y k = x0 k and y j = x j for j != k
        let y : Fin n → ℝ := fun j => if j = k then x0 k else x j
        have hy_k : y k = x0 k := by simp [y]
        have hy_diff : ∀ j, j ≠ k → |x0 j - y j| ≤ 1 / (N : ℝ) := by
          intro j hjk
          simp only [y, hjk, ↓reduceIte]
          have h0 := hx0_cube j
          have h1 := hx_cube j
          rw [hproj_eq j hjk] at h0
          rw [abs_le]
          have hstep : (((a j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) - ((a j : ℕ) : ℝ) / (N : ℝ) =
              1 / (N : ℝ) := by push_cast; ring
          constructor <;> linarith
        have hF_lip : |F x0 - F y| ≤ L * (1 / (N : ℝ)) :=
          hlip x0 y (1 / (N : ℝ)) hy_k.symm hy_diff
        -- Case split on whether (a k : N) <= m + 1
        by_cases hsmall : (a k : ℕ) ≤ m + 1
        · omega
        · have hx_ge_y : y k ≤ x k := by
            rw [hy_k]
            have h0 := (hx0_cube k).2
            have h1 := (hx_cube k).1
            rw [ha0_k] at h0
            have hlt : ((m + 1 : ℕ) : ℝ) ≤ ((a k : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ (a k : ℕ))
            have hdiv : ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((a k : ℕ) : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right hlt hNpos.le
            linarith
          have hmono_xy : c0 * (x k - x0 k) ≤ F x - F y := by
            have := hmono y x (fun j hjk => by simp [y, hjk]) hx_ge_y
            rwa [hy_k] at this
          have hxk_gap : (((a k : ℕ) - (m + 1) : ℕ) : ℝ) / (N : ℝ) ≤ x k - x0 k := by
            have h0 := (hx0_cube k).2
            have h1 := (hx_cube k).1
            rw [ha0_k] at h0
            have hsub_nat : (((a k : ℕ) - (m + 1) : ℕ) : ℝ) =
                ((a k : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega)]
            rw [hsub_nat, sub_div]
            linarith
          have hFx_Fy : F x - F y ≤ (2 * M + L) / (N : ℝ) := by
            have h1 : F x ≤ M / (N : ℝ) := (abs_le.mp hx_F).2
            have h2 : -F x0 ≤ M / (N : ℝ) := by linarith [(abs_le.mp hx0_F).1]
            have h3 : F x0 - F y ≤ L * (1 / (N : ℝ)) := (abs_le.mp hF_lip).2
            have h4 : L * (1 / (N : ℝ)) = L / (N : ℝ) := by ring
            have h5 : (2 * M + L) / (N : ℝ) = M / (N : ℝ) + M / (N : ℝ) + L / (N : ℝ) := by ring
            linarith
          have hbound_real : (((a k : ℕ) - (m + 1) : ℕ) : ℝ) ≤ (2 * M + 2 * L) / c0 := by
            have h1 : c0 * ((((a k : ℕ) - (m + 1) : ℕ) : ℝ) / (N : ℝ)) ≤ (2 * M + 2 * L) / (N : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left hxk_gap hc0.le
              have hL0 : 0 ≤ L / (N : ℝ) := by positivity
              have h6 : (2 * M + 2 * L) / (N : ℝ) = (2 * M + L) / (N : ℝ) + L / (N : ℝ) := by ring
              linarith
            have h2 : c0 * (((a k : ℕ) - (m + 1) : ℕ) : ℝ) ≤ 2 * M + 2 * L := by
              have : c0 * ((((a k : ℕ) - (m + 1) : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) ≤
                  ((2 * M + 2 * L) / (N : ℝ)) * (N : ℝ) :=
                mul_le_mul_of_nonneg_right h1 hNpos.le
              field_simp [hNpos.ne'] at this
              linarith
            rw [le_div_iff₀ hc0]
            linarith
          have hbound_nat : (a k : ℕ) - (m + 1) ≤ Nat.floor ((2 * M + 2 * L) / c0) :=
            Nat.le_floor hbound_real
          omega
      calc fib.card = (fib.image (fun a => (a k : ℕ))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Ico m (m + B)).card := Finset.card_le_card hsub
        _ = B := by rw [Nat.card_Ico]; omega
  -- Sum fiber sizes over all b : {j : Fin n // j != k} -> Fin N
  have hcard_S : S.card ≤ B * Fintype.card ({j : Fin n // j ≠ k} → Fin N) := by
    have hsum : S.card = ∑ b : {j : Fin n // j ≠ k} → Fin N, (S.filter (fun a => proj a = b)).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := proj) (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      exact this
    rw [hsum]
    calc ∑ b : {j : Fin n // j ≠ k} → Fin N, (S.filter (fun a => proj a = b)).card
        ≤ ∑ _b : {j : Fin n // j ≠ k} → Fin N, B := Finset.sum_le_sum (fun b _ => hfiber b)
      _ = Fintype.card ({j : Fin n // j ≠ k} → Fin N) * B := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = B * Fintype.card ({j : Fin n // j ≠ k} → Fin N) := mul_comm _ _
  have hcard_base : Fintype.card ({j : Fin n // j ≠ k} → Fin N) = N ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  rw [hcard_base] at hcard_S
  exact_mod_cast hcard_S

end

end HeathBrown2001
