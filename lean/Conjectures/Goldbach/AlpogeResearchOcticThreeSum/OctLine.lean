import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctWronskian

noncomputable section
namespace Goldbach.Octic
open OAI.NumberTheory.Vojta.Unbounded.Four
variable {F : Type} [Field F] [Algebra K F] (δ : Flow F)
variable {x y z : F} {P : Place F}

def area (x y : F) := x * δ.D y - y * δ.D x

lemma area_scale (s x y : F) : area δ (s*x) (s*y) = s^2 * area δ x y := by
  simp only [area, δ.D.leibniz, smul_eq_mul]
  ring

private lemma extract_two (n : ℕ) (hx : P.Reg x) (hy : P.Reg y) :
    ∃ a, P.Reg a ∧ area δ (x^(n+1)) (y^(n+1)) = (x*y)^n * a := by
  obtain ⟨a, ra, ea⟩ := extract_derivative δ n hx P.reg_one
  obtain ⟨b, rb, eb⟩ := extract_derivative δ n hy P.reg_one
  rw [mul_one] at ea eb
  refine ⟨x*b - y*a, P.reg_sub (P.reg_mul hx rb) (P.reg_mul hy ra), ?_⟩
  rw [area, ea, eb, mul_pow, pow_succ, pow_succ]
  ring

private lemma line_extract (n : ℕ) {s : F} (hs : P.Reg s) (hx : P.Reg x) (hy : P.Reg y)
    (h : s = 1 ∨ x = 1 ∨ y = 1) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : y^(n+1) = algebraMap K F a * x^(n+1) + algebraMap K F b * s^(n+1)) :
    ∃ d, P.Reg d ∧ area δ (s^(n+1)) (x^(n+1)) = (s*x*y)^n * d := by
  rcases h with h|h|h
  · have he : area δ (x^(n+1)) (y^(n+1)) =
        -(algebraMap K F b) * area δ (s^(n+1)) (x^(n+1)) := by
      rw [e]
      simp only [area, map_add, δ.D.leibniz, δ.D.map_algebraMap, smul_eq_mul]
      ring
    obtain ⟨d, rd, ed⟩ := extract_two δ n hx hy
    refine ⟨-(algebraMap K F b⁻¹)*d,
      P.reg_mul (P.reg_neg.mpr (P.reg_algebraMap _)) rd, ?_⟩
    have eq : s*x*y = x*y := by rw [h, one_mul]
    rw [eq, map_inv₀, mul_left_comm, ← ed, he, ← mul_assoc, neg_mul_neg,
      inv_mul_cancel₀ ((map_ne_zero _).mpr hb), one_mul]
  · have he : area δ (s^(n+1)) (y^(n+1)) =
        algebraMap K F a * area δ (s^(n+1)) (x^(n+1)) := by
      rw [e]
      simp only [area, map_add, δ.D.leibniz, δ.D.map_algebraMap, smul_eq_mul]
      ring
    obtain ⟨d, rd, ed⟩ := extract_two δ n hs hy
    refine ⟨algebraMap K F a⁻¹*d, P.reg_mul (P.reg_algebraMap _) rd, ?_⟩
    have eq : s*x*y = s*y := by rw [h, mul_one]
    rw [eq, map_inv₀, mul_left_comm, ← ed, he, ← mul_assoc,
      inv_mul_cancel₀ ((map_ne_zero _).mpr ha), one_mul]
  · rw [h, mul_one]
    exact extract_two δ n hs hx

variable [IsCurve F] [DivisorTheory]

theorem no_line {k : ℕ} (hk : 4 ≤ k) (hx : Nonconstant x) (hy : y ≠ 0) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (e : y^k = algebraMap K F a * x^k + algebraMap K F b)
    (hd : δ.D (x^k) ≠ 0) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  apply regular_test (J := δ.D (x^(n+1)) / (x*y)^n) hx.ne_zero _ hx
  intro P
  obtain ⟨s, ns, rs, i, hi⟩ := scale_chart P ![1,x,y,1]
    (by intro i; fin_cases i <;> simp [hx.ne_zero,hy])
  have r : P.Reg s := by simpa using rs 0
  have h : s = 1 ∨ s*x = 1 ∨ s*y = 1 := by fin_cases i <;> simp at hi <;> simp [hi]
  have es : (s*y)^(n+1) = algebraMap K F a * (s*x)^(n+1) + algebraMap K F b * s^(n+1) := by
    rw [mul_pow, mul_pow, e]; ring
  obtain ⟨d, rd, eq⟩ := line_extract δ n r (show P.Reg (s*x) from rs 1) (show P.Reg (s*y) from rs 2) h ha hb es
  have harea : area δ (s^(n+1)) ((s*x)^(n+1)) = s^((n+1)*2) * δ.D (x^(n+1)) := by
    rw [mul_pow, pow_mul]
    simpa [area, δ.D.map_one_eq_zero] using area_scale δ (s^(n+1)) 1 (x^(n+1))
  rw [harea, show s*(s*x)*(s*y) = s^3 * (x*y) by ring, mul_pow, ← pow_mul] at eq
  exact ⟨s, ns, r, rs 1, vanishing_factor (by omega : (n+1)*2 < 3*n) ns r rd hd
    (pow_ne_zero _ (mul_ne_zero hx.ne_zero hy)) eq⟩

theorem pow_nc {k : ℕ} (hk : 0 < k) (hx : Nonconstant x) : Nonconstant (x^k) := by
  obtain ⟨P, hP⟩ := hx.exists_pole
  apply P.nonconstant_of_ord_ne
  rw [P.ord_pow]
  exact (mul_neg_of_pos_of_neg (by positivity) hP).ne

private theorem proportional {k : ℕ} (hk : 9 ≤ k) (hx : Nonconstant x)
    (hy : y ≠ 0) (hz : z ≠ 0) (e : x^k + y^k + z^k = 1)
    (dx : δ.D (x^k) ≠ 0) (dy : δ.D (y^k) ≠ 0) :
    y^k * δ.D (x^k) = x^k * δ.D (y^k) := by
  have hw := wronskian_vanish δ hk hx hy hz e
  have zero : δ.D (δ.D (y^k) / δ.D (x^k)) = 0 := by
    rw [δ.D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, show
      δ.D (x^k) * δ.D (δ.D (y^k)) - δ.D (y^k) * δ.D (δ.D (x^k)) = 0 from hw, mul_zero]
  obtain ⟨a, ha⟩ := δ.kernel zero
  have eq := (eq_div_iff dx).mp ha
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at eq; exact dy eq.symm
  have z' : δ.D (y^k - algebraMap K F a * x^k) = 0 := by
    rw [map_sub, δ.D.leibniz, δ.D.map_algebraMap, smul_zero, add_zero, smul_eq_mul, eq, sub_self]
  obtain ⟨b, hb⟩ := δ.kernel z'
  have ey : y^k = algebraMap K F a * x^k + algebraMap K F b := by rw [hb]; ring
  by_cases b0 : b = 0
  · rw [← eq, ey, b0, map_zero, add_zero]
    ring
  exact (no_line δ (by omega) hx hy ha0 b0 ey dx).elim

omit [DivisorTheory] in
private theorem impossible [RiemannRochBounds] (hg : genus F ≤ 1) {k : ℕ} (hk : 9 ≤ k)
    (hx : Nonconstant x) (hy : y ≠ 0) (hz : z ≠ 0)
    (ny : y^k ≠ 1) (nz : z^k ≠ 1) (e : x^k + y^k + z^k = 1) : False := by
  obtain ⟨D⟩ := flow_of_genus hg
  have dx : D.D (x^k) ≠ 0 := fun h => pow_nc (by omega : 0 < k) hx (D.kernel h)
  have ey := proportional D hk hx hy hz e dx
  have ez := proportional D hk hx hz hy (by rw [← e]; ac_rfl : x^k + z^k + y^k = 1) dx
  have der := congrArg D.D e
  rw [map_add, map_add, D.D.map_one_eq_zero] at der
  by_cases dy : D.D (y^k) = 0
  · have h := ez (by rw [dy, add_zero] at der; intro t; rw [t, add_zero] at der; exact dx der)
    apply ny
    apply mul_right_cancel₀ dx
    linear_combination D.D (x^k) * e - x^k * der - h + x^k * dy
  by_cases dz : D.D (z^k) = 0
  · apply nz
    apply mul_right_cancel₀ dx
    linear_combination D.D (x^k) * e - x^k * der - ey dy + x^k * dz
  apply dx
  linear_combination -(D.D (x^k)) * e + x^k * der + ey dy + ez dz

omit [DivisorTheory] in
theorem high_genus [RiemannRochBounds] {k : ℕ} (hk : 9 ≤ k)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (nx : x^k ≠ 1) (ny : y^k ≠ 1) (nz : z^k ≠ 1) (e : x^k + y^k + z^k = 1)
    (nc : Nonconstant x ∨ Nonconstant y ∨ Nonconstant z) : 2 ≤ genus F := by
  by_contra! g
  have h : genus F ≤ 1 := by omega
  rcases nc with t|t|t
  · exact impossible h hk t hy hz ny nz e
  · exact impossible h hk t hx hz nx nz (by rw [← e]; ac_rfl)
  · exact impossible h hk t hx hy nx ny (by rw [← e]; ac_rfl)

end Goldbach.Octic
