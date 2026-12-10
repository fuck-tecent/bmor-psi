import Mathlib

open Finset
noncomputable section
namespace GoldbachPowers113.Twist

def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
def weight (t x : ℝ) : ℂ := phase (t*x)*(x⁻¹:ℝ)

theorem phase_norm (x : ℝ) : ‖phase x‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem phase_increment (x y : ℝ) : ‖phase x-phase y‖ ≤ |x-y| := by
  have he : phase x - phase y = phase y*(phase (x-y)-1) := by
    dsimp only [phase]; rw [mul_sub,mul_one,← Complex.exp_add]; push_cast; ring_nf
  rw [he,norm_mul,phase_norm,one_mul]
  simpa only [phase,mul_comm (Complex.I),Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le : ‖Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1‖ ≤ ‖x-y‖)

theorem weight_norm {t x : ℝ} (hx : 1 ≤ x) : ‖weight t x‖ ≤ 1 := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  rw [weight,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx0.le)]
  exact inv_le_one_of_one_le₀ hx

theorem weight_increment {x y : ℝ} (t : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    ‖weight t y-weight t x‖ ≤ (|t|+1)*(y-x) := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hy0 : 0<y := hx0.trans_le hxy
  have hy := hx.trans hxy
  have he : weight t y - weight t x =
      (phase (t*y)-phase (t*x))*(y⁻¹:ℝ) + phase (t*x)*((y⁻¹-x⁻¹:ℝ):ℂ) := by
    dsimp only [weight]; push_cast; ring
  have hinv : |y⁻¹-x⁻¹| ≤ y-x := by
    rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hx0 hxy)),neg_sub]
    have he' : x⁻¹-y⁻¹ = (y-x)/(x*y) := by field_simp
    rw [he']; exact div_le_self (sub_nonneg.mpr hxy) (one_le_mul_of_one_le_of_one_le hx hy)
  have hph := phase_increment (t*y) (t*x)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxy)] at hph
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,phase_norm,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hy0.le)]
  linarith only [mul_le_of_le_one_right (norm_nonneg (phase (t*y)-phase (t*x))) (inv_le_one_of_one_le₀ hy),
    hph,hinv]

/-- Apply Abel summation to (log n)⁻¹ n^(it) on a full interval of integers. -/
theorem interval_abel {a b : ℕ} (t : ℝ) (g : ℕ → ℂ) (K : ℝ) (hab : a ≤ b)
    (ha : 1 ≤ Real.log (a:ℝ))
    (hprefix : ∀ n, a ≤ n → n ≤ b+1 → ‖∑ i ∈ range n, g i‖ ≤ K) :
    ‖∑ n ∈ Icc a b, weight t (Real.log n)*g n‖ ≤
      (2+(|t|+1)*(Real.log b-Real.log a))*K := by
  have ha' : 0 < a := by
    by_contra! h
    obtain rfl : a=0 := by omega
    norm_num at ha
  have hl {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : Real.log (i:ℝ) ≤ Real.log (j:ℝ) :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  let G (n : ℕ) := ∑ i ∈ range n, g i
  let f (n : ℕ) := weight t (Real.log n)
  have hK := (norm_nonneg _).trans (hprefix a le_rfl (by omega))
  have ends (n : ℕ) (hn : a ≤ n) (m : ℕ) (hm : a ≤ m) (hm' : m ≤ b+1) :
      ‖f n * G m‖ ≤ K := by
    rw [norm_mul]; simpa using mul_le_mul (weight_norm (t:=t) (ha.trans (hl ha' hn))) (hprefix m hm hm')
      (norm_nonneg _) zero_le_one
  have htel (u v : ℕ) (huv : u ≤ v) :
      (∑ i ∈ Ico u v, (Real.log ((i+1:ℕ):ℝ)-Real.log (i:ℝ))) = Real.log v - Real.log u := by
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ n hmn ih => rw [sum_Ico_succ_top hmn,ih]; ring
  have hv : ‖∑ i ∈ Ico a b, (f (i+1)-f i)*G (i+1)‖ ≤
      ((|t|+1)*(Real.log b-Real.log a))*K := by
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ i ∈ Ico a b, (|t|+1)*(Real.log ((i+1:ℕ):ℝ)-Real.log (i:ℝ))*K := by
           apply sum_le_sum
           intro i hi
           obtain ⟨hia,hib⟩ := mem_Ico.mp hi
           rw [norm_mul]; apply mul_le_mul (weight_increment t (ha.trans (hl ha' hia)) (hl (ha'.trans_le hia) (by omega))) (hprefix _ (by omega) (by omega)) (norm_nonneg _)
           exact mul_nonneg (by positivity) (sub_nonneg.mpr (hl (ha'.trans_le hia) (by omega)))
         _ = _ := by rw [← sum_mul,← mul_sum,htel a b hab]
  have hparts := sum_Ico_by_parts f g (m := a) (n := b+1) (by omega)
  rw [Nat.add_sub_cancel,Ico_add_one_right_eq_Icc] at hparts
  change (∑ n ∈ Icc a b, f n*g n) = f b*G (b+1)-f a*G a-∑ i ∈ Ico a b, (f (i+1)-f i)*G (i+1) at hparts
  rw [show (∑ n ∈ Icc a b, weight t (Real.log n)*g n) = ∑ n ∈ Icc a b, f n*g n from rfl,hparts]
  exact ((norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add (ends b hab _ (by omega) le_rfl)
    (ends a le_rfl _ le_rfl (by omega)))) hv)).trans_eq (by ring)

end GoldbachPowers113.Twist
