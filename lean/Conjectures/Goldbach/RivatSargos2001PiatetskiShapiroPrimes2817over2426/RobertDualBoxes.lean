import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertStationaryAbel

/-! The cross-scale coordinate change and the freezing of the sixth-power
coefficient on rectangles of dimensions 1 and 2 M⁻³, in Part I, §6. -/
namespace RivatSargos2001

open Finset
noncomputable section

def rsDualX (a : ℝ) : ℝ := 1/(4*a)
def rsDualY (a g : ℝ) : ℝ := -g/(16*a^4)

theorem rs_dual_coordinates {a : ℝ} (ha : a ≠ 0) (g m : ℝ) :
    rsDualPolynomial a g m =
      -(rsDualX a*m^2+rsDualY a g*m^4+(4*(rsDualY a g)^2/rsDualX a)*m^6) := by
  unfold rsDualPolynomial rsDualX rsDualY
  field_simp
  ring

theorem rs_coordinates_inverse {a : ℝ} (ha : a ≠ 0) (g : ℝ) :
    1/(4*rsDualX a) = a ∧ -rsDualY a g/(16*(rsDualX a)^4) = g := by
  unfold rsDualX rsDualY
  constructor <;> field_simp
  ring

theorem rs_dual_image_bounds {N Δ a g : ℝ} (hN : 0 < N) (hΔ : 0 < Δ)
    (ha : a ∈ Set.Icc Δ (2*Δ)) (hg : |g| * N^3 ≤ 1) :
    1/(8*Δ) ≤ rsDualX a ∧ rsDualX a ≤ 1/(4*Δ) ∧
    |rsDualY a g| ≤ 1/(2*Δ*(2*Δ*N)^3) := by
  have ha0 := hΔ.trans_le ha.1
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    linarith [ha.2]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    linarith [ha.1]
  · rw [rsDualY,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 16*a^4)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hg (show 0 ≤ Δ^4 by positivity)
    have hh' := pow_le_pow_left₀ hΔ.le ha.1 4
    nlinarith only [hh,hh']

/-- Dimensionless version of the coefficient oscillation. The coordinates
X,Y below are Δ x, Δ M³ y, respectively. -/
private theorem rs_scaled_sixth {Δ X C Y D : ℝ} (hΔ : 0 < Δ)
    (hX : 1/8 ≤ X) (hC : 1/8 ≤ C) (hY : |Y| ≤ 1) (hD : |D| ≤ 1)
    (hXC : |X-C| ≤ Δ) (hYD : |Y-D| ≤ 2*Δ) :
    |4*Y^2/X-4*D^2/C| ≤ 384*Δ := by
  have hX0 : 0 < X := by linarith
  have hC0 : 0 < C := by linarith
  have hXi : 1/X ≤ 8 := (div_le_iff₀ hX0).mpr (by linarith)
  have hCi : 1/C ≤ 8 := (div_le_iff₀ hC0).mpr (by linarith)
  have hA : |(Y-D)*(Y+D)*(1/X)| ≤ (2*Δ)*2*8 := by
    simp only [abs_mul,abs_of_nonneg (show 0 ≤ 1/X by positivity)]
    apply mul_le_mul _ hXi (by positivity) (by positivity)
    exact mul_le_mul hYD ((abs_add_le Y D).trans (by linarith)) (abs_nonneg _) (by positivity)
  have hb : |D^2*(C-X)*(1/X)*(1/C)| ≤ 1*Δ*8*8 := by
    simp only [abs_mul,abs_pow,abs_sub_comm C X,abs_of_nonneg (show 0 ≤ 1/X by positivity),
      abs_of_nonneg (show 0 ≤ 1/C by positivity)]
    apply mul_le_mul _ hCi (by positivity) (by positivity)
    apply mul_le_mul _ hXi (by positivity) (by positivity)
    exact mul_le_mul (pow_le_one₀ (abs_nonneg D) hD) hXC (abs_nonneg _) (by norm_num)
  have hsplit : 4*Y^2/X-4*D^2/C =
      4*((Y-D)*(Y+D)*(1/X) + D^2*(C-X)*(1/X)*(1/C)) := by field_simp; ring
  rw [hsplit,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [abs_add_le ((Y-D)*(Y+D)*(1/X)) (D^2*(C-X)*(1/X)*(1/C)),hA,hb]

/-- On one actual cross-scale rectangle, the sixth-power coefficient varies
by at most a constant times M⁻⁶, with no cost depending on Δ. -/
theorem rs_box_sixth_freezing {Δ M x y c d : ℝ} (hΔ : 0 < Δ) (hM : 0 < M)
    (hx : 1/(8*Δ) ≤ x) (hc : 1/(8*Δ) ≤ c)
    (hy : |y| ≤ 1/(Δ*M^3)) (hd : |d| ≤ 1/(Δ*M^3))
    (hxc : |x-c| ≤ 1) (hyd : |y-d| ≤ 2/M^3) :
    |4*y^2/x-4*d^2/c| ≤ 384/M^6 := by
  let t := Δ*M^3
  have ht : 0 < t := by dsimp [t]; positivity
  have hx' : 1/8 ≤ Δ*x := by
    have hh := (div_le_iff₀ (by positivity : 0 < 8*Δ)).mp hx
    linarith
  have hc' : 1/8 ≤ Δ*c := by
    have hh := (div_le_iff₀ (by positivity : 0 < 8*Δ)).mp hc
    linarith
  have hy' : |t*y| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    have hh := (le_div_iff₀ ht).mp hy
    linarith
  have hd' : |t*d| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    have hh := (le_div_iff₀ ht).mp hd
    linarith
  have hxc' : |Δ*x-Δ*c| ≤ Δ := by
    rw [← mul_sub,abs_mul,abs_of_pos hΔ]
    exact mul_le_of_le_one_right hΔ.le hxc
  have hyd' : |t*y-t*d| ≤ 2*Δ := by
    rw [← mul_sub,abs_mul,abs_of_pos ht]
    have hh := (le_div_iff₀ (by positivity : 0 < M^3)).mp hyd
    have hh' := mul_le_mul_of_nonneg_left hh hΔ.le
    dsimp [t]; linarith
  have hh := rs_scaled_sixth hΔ hx' hc' hy' hd' hxc' hyd'
  have hx0 : x ≠ 0 := ne_of_gt ((by positivity : 0 < 1/(8*Δ)).trans_le hx)
  have hc0 : c ≠ 0 := ne_of_gt ((by positivity : 0 < 1/(8*Δ)).trans_le hc)
  have he : 4*(t*y)^2/(Δ*x)-4*(t*d)^2/(Δ*c) = Δ*(M^6*(4*y^2/x-4*d^2/c)) := by
    dsimp [t]; field_simp
  rw [he,abs_mul,abs_of_pos hΔ,abs_mul,abs_of_pos (by positivity : 0 < M^6)] at hh
  apply (le_div_iff₀ (by positivity)).mpr
  have h := (mul_le_mul_iff_right₀ hΔ).mp (show Δ*(M^6*|4*y^2/x-4*d^2/c|) ≤ Δ*384 by linarith)
  linarith

end
end RivatSargos2001
