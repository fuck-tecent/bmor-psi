import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.OctVelocity

noncomputable section
namespace Goldbach.Octic
open OAI.NumberTheory.Vojta.Unbounded.Four
open LowGenus
variable {F : Type} [Field F] [Algebra K F] (δ : Flow F)
variable {x y z : F} {P : Place F}

theorem extract_derivative (n : ℕ) (hx : P.Reg x) (hy : P.Reg y) :
    ∃ b : F, P.Reg b ∧ δ.D (x^(n+1) * y) = x^n * b := by
  have hNat : P.Reg (↑(n+1 : ℕ) : F) := by
    rw [← map_natCast (algebraMap K F)]
    exact P.reg_algebraMap _
  refine ⟨x * δ.D y + y * ((↑(n+1 : ℕ) : F) * δ.D x),
    P.reg_add (P.reg_mul hx (δ.reg P hy)) (P.reg_mul hy (P.reg_mul hNat (δ.reg P hx))), ?_⟩
  rw [δ.D.leibniz, δ.D.leibniz_pow, Nat.add_sub_cancel]
  simp only [smul_eq_mul, nsmul_eq_mul, pow_succ]
  ring

private theorem jets (n : ℕ) (hx : P.Reg x) :
    ∃ a b c : F, P.Reg a ∧ P.Reg b ∧ P.Reg c ∧ x^(n+2) = x^n * a ∧
      δ.D (x^(n+2)) = x^n * b ∧ δ.D (δ.D (x^(n+2))) = x^n * c := by
  obtain ⟨b, hb, eb⟩ := extract_derivative δ (n+1) hx P.reg_one
  rw [mul_one] at eb
  obtain ⟨c, hc, ec⟩ := extract_derivative δ n hx hb
  refine ⟨x^2, x*b, c, P.reg_pow hx 2, P.reg_mul hx hb, hc, pow_add .., ?_, ?_⟩
  · rw [eb, pow_succ, mul_assoc]
  · rw [eb, ec]

def bracket (x y : F) := δ.D x * δ.D (δ.D y) - δ.D y * δ.D (δ.D x)

def volume (x y z : F) := x * bracket δ y z + y * bracket δ z x + z * bracket δ x y

lemma rotate (x y z : F) : volume δ x y z = volume δ y z x := by
  unfold volume
  ac_rfl

lemma volume_wr (x y z : F) : volume δ x y z = wr δ.D ![x,y,z] := by
  rw [wr, Matrix.det_fin_three]
  change _ = x * δ.D y * δ.D (δ.D z) - x * δ.D z * δ.D (δ.D y) -
    y * δ.D x * δ.D (δ.D z) + y * δ.D z * δ.D (δ.D x) +
    z * δ.D x * δ.D (δ.D y) - z * δ.D y * δ.D (δ.D x)
  unfold volume bracket
  ring

lemma scale (u x y z : F) : volume δ (u*x) (u*y) (u*z) = u^3 * volume δ x y z := by
  rw [volume_wr, volume_wr, ← wr_scale]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma volume_sum (x y z : F) : volume δ (x+y+z) y z = volume δ x y z := by
  simp only [volume, bracket, map_add]
  ring

lemma volume_one (h : x+y+z = 1) : volume δ x y z = bracket δ x y := by
  rw [rotate, rotate, ← volume_sum, show z + x + y = 1 by rw [← h]; ac_rfl]
  simp only [volume, bracket, δ.D.map_one_eq_zero, map_zero]
  ring

private theorem extract_three (n : ℕ) (hx : P.Reg x) (hy : P.Reg y) (hz : P.Reg z) :
    ∃ a, P.Reg a ∧ volume δ (x^(n+2)) (y^(n+2)) (z^(n+2)) = (x*y*z)^n * a := by
  obtain ⟨a,b,c,ha,hb,hc,ex,dx,ddx⟩ := jets δ n hx
  obtain ⟨d,e,f,hd,he,hf,ey,dy,ddy⟩ := jets δ n hy
  obtain ⟨g,i,j,hg,hi,hj,ez,dz,ddz⟩ := jets δ n hz
  refine ⟨a*(e*j-i*f) + d*(i*c-b*j) + g*(b*f-e*c), ?_, ?_⟩
  · exact P.reg_add (P.reg_add (P.reg_mul ha (P.reg_sub (P.reg_mul he hj) (P.reg_mul hi hf)))
      (P.reg_mul hd (P.reg_sub (P.reg_mul hi hc) (P.reg_mul hb hj))))
      (P.reg_mul hg (P.reg_sub (P.reg_mul hb hf) (P.reg_mul he hc)))
  · simp only [volume, bracket]
    rw [ddx, ddy, ddz, dx, dy, dz, ex, ey, ez, mul_pow, mul_pow]
    ring

private theorem four (n : ℕ) {s : F} (hs : P.Reg s) (hx : P.Reg x) (hy : P.Reg y)
    (hz : P.Reg z) (e : x^(n+2) + y^(n+2) + z^(n+2) = s^(n+2))
    (h : s = 1 ∨ x = 1 ∨ y = 1 ∨ z = 1) :
    ∃ a, P.Reg a ∧ volume δ (x^(n+2)) (y^(n+2)) (z^(n+2)) = (s*x*y*z)^n * a := by
  rcases h with h|h|h|h
  · rw [h, one_mul]
    exact extract_three δ n hx hy hz
  · rw [← volume_sum, e, h, mul_one]
    exact extract_three δ n hs hy hz
  · rw [rotate, ← volume_sum,
        show y^(n+2) + z^(n+2) + x^(n+2) = s^(n+2) by rw [← e]; ac_rfl,
        h, mul_one, show s*x*z = s*z*x by ac_rfl]
    exact extract_three δ n hs hz hx
  · rw [rotate, rotate, ← volume_sum,
        show z^(n+2) + x^(n+2) + y^(n+2) = s^(n+2) by rw [← e]; ac_rfl, h, mul_one]
    exact extract_three δ n hs hx hy

theorem vanishing_factor {s A B a : F} {d m : ℕ} (hd : d < m) (hs : s ≠ 0)
    (rs : P.Reg s) (ra : P.Reg a) (ha : A ≠ 0) (hb : B ≠ 0)
    (e : s^d * A = s^m * B * a) :
    P.ord s ≤ P.ord (A/B) := by
  have ne : a ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero (pow_ne_zero d hs) ha :
    s^m * B * a ≠ 0)
  have v := congrArg P.ord e
  rw [P.ord_mul (pow_ne_zero d hs) ha, P.ord_mul (mul_ne_zero (pow_ne_zero m hs) hb) ne,
    P.ord_mul (pow_ne_zero m hs) hb, P.ord_pow, P.ord_pow] at v
  rw [P.ord_div ha hb]
  have hi : (d:ℤ)+1 ≤ m := by omega
  have w := mul_le_mul_of_nonneg_right hi rs
  rw [add_mul, one_mul] at w
  unfold Place.Reg at ra
  omega

private theorem local_bound (n : ℕ) (hn : 7 ≤ n) {s : F} (hs : s ≠ 0)
    (rs : P.Reg s) (hx : P.Reg (s*x)) (hy : P.Reg (s*y)) (hz : P.Reg (s*z))
    (h : s = 1 ∨ s*x = 1 ∨ s*y = 1 ∨ s*z = 1)
    (e : x^(n+2) + y^(n+2) + z^(n+2) = 1) (hb : x*y*z ≠ 0)
    (hw : volume δ (x^(n+2)) (y^(n+2)) (z^(n+2)) ≠ 0) :
    P.ord s ≤ P.ord (volume δ (x^(n+2)) (y^(n+2)) (z^(n+2)) / (x*y*z)^n) := by
  have es : (s*x)^(n+2) + (s*y)^(n+2) + (s*z)^(n+2) = s^(n+2) := by
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, e, mul_one]
  obtain ⟨a, ra, eq⟩ := four δ n rs hx hy hz es h
  rw [mul_pow, mul_pow, mul_pow, scale, ← pow_mul, show s*(s*x)*(s*y)*(s*z) =
    s^4 * (x*y*z) by ring, mul_pow, ← pow_mul] at eq
  exact vanishing_factor (by omega : (n+2)*3 < 4*n) hs rs ra hw (pow_ne_zero _ hb) eq

variable [IsCurve F] [DivisorTheory]

lemma scale_chart (P : Place F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ (∀ i, P.Reg (s * a i)) ∧ ∃ i, s * a i = 1 := by
  obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv a P
  refine ⟨(a i)⁻¹, inv_ne_zero (ha i), fun j => ?_, i, inv_mul_cancel₀ (ha i)⟩
  rw [Place.Reg, P.ord_mul (inv_ne_zero (ha i)) (ha j), P.ord_inv, hi]
  exact neg_le_iff_add_nonneg.mp (neg_ord_le_lineDiv a P j)

private lemma chart (P : Place F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ P.Reg s ∧ P.Reg (s*x) ∧ P.Reg (s*y) ∧ P.Reg (s*z) ∧
      (s = 1 ∨ s*x = 1 ∨ s*y = 1 ∨ s*z = 1) := by
  obtain ⟨s, ne, r, i, hi⟩ := scale_chart P ![1,x,y,z]
    (by intro i; fin_cases i <;> simp [hx,hy,hz])
  refine ⟨s, ne, by simpa using r 0, r 1, r 2, r 3, ?_⟩
  fin_cases i <;> simp at hi <;> simp [hi]

theorem regular_test {J : F} (hx : x ≠ 0)
    (h : ∀ P : Place F, ∃ s, s ≠ (0:F) ∧ P.Reg s ∧ P.Reg (s*x) ∧ P.ord s ≤ P.ord J) :
    ¬Nonconstant x := by
  obtain ⟨c, hc⟩ := constant_of_reg (x := J) (fun P => by
    obtain ⟨_, _, rs, _, ho⟩ := h P
    exact rs.trans ho)
  exact fun nc => nc (constant_of_reg fun P => by
    obtain ⟨s, hs, rs, rx, ho⟩ := h P
    rw [← hc, P.ord_algebraMap] at ho
    rw [Place.Reg, P.ord_mul hs hx, le_antisymm ho rs, zero_add] at rx
    exact rx)

theorem wronskian_vanish {k : ℕ} (hk : 9 ≤ k) (hx : Nonconstant x) (hy : y ≠ 0) (hz : z ≠ 0)
    (e : x^k + y^k + z^k = 1) : bracket δ (x^k) (y^k) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  rw [← volume_one δ e]
  by_contra hw
  apply regular_test (J := volume δ (x^(n+2)) (y^(n+2)) (z^(n+2)) / (x*y*z)^n) hx.ne_zero _ hx
  intro P
  obtain ⟨s, hs, rs, rx, ry, rz, h⟩ := chart P hx.ne_zero hy hz
  exact ⟨s, hs, rs, rx, local_bound δ n (by omega) hs rs rx ry rz h e
    (mul_ne_zero (mul_ne_zero hx.ne_zero hy) hz) hw⟩

end Goldbach.Octic
