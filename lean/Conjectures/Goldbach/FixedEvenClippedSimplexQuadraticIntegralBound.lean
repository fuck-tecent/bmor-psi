import Mathlib

noncomputable section
open MeasureTheory Set
namespace S749
def c (δ s : ℝ) := (s+δ)/2
def lo (δ s x : ℝ) := max 0 (s-x-c δ s)
def hi (δ s x : ℝ) := min (s-x) (c δ s)
def area (δ s : ℝ) := s^2/2 - 3*(max 0 (s-δ))^2/8
def bound (r δ s : ℝ) := 1+s+s^2/(1-r)-s*(s-δ)/6
def K (s x y : ℝ) := 1 / ((1-x)*(1-y)*(1-(s-x-y)))

lemma area_eq (δ s : ℝ) (hd : 0 ≤ δ) (hs : 0 ≤ s) :
    (∫ x in (0 : ℝ)..(min s (c δ s)), hi δ s x - lo δ s x) = area δ s := by
  have hw : Continuous (fun x => hi δ s x - lo δ s x) := by unfold hi lo; fun_prop
  have line (a b : ℝ) (hab : a ≤ b) (ha : s-c δ s ≤ a) :
      (∫ x in a..b, hi δ s x - lo δ s x) = (b-a)*s - (b^2-a^2)/2 := by
    have he : (∫ x in a..b, hi δ s x - lo δ s x) = (∫ x in a..b, s-x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      dsimp [hi,lo]
      rw [min_eq_left (by linarith [hx.1]), max_eq_left (by linarith [hx.1]),sub_zero]
    rw [he,intervalIntegral.integral_sub (intervalIntegrable_const) (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,integral_id]
  by_cases h : s ≤ δ
  · rw [min_eq_left (by unfold c;linarith),line 0 s hs (by unfold c;linarith),area,max_eq_left (by linarith)]
    ring
  let b := (s-δ)/2
  have hb : 0 ≤ b := by unfold b;linarith
  have hc : b ≤ c δ s := by unfold b c;linarith
  have hf : (∫ x in (0:ℝ)..b,hi δ s x - lo δ s x) = (∫ x in (0:ℝ)..b,δ+x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb] at hx
    have hx' := hx.2
    unfold b at hx'
    dsimp [hi,lo,c]
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  rw [min_eq_right (by unfold c;linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable 0 b)
      (hw.intervalIntegrable b (c δ s)),hf,
    intervalIntegral.integral_add (intervalIntegrable_const) (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id,
    line b _ hc (by unfold b c;linarith),area,max_eq_right (by linarith)]
  unfold b c
  ring

lemma kernel_bound (r δ s x y z : ℝ) (hr : r < 1) (hs : s ≤ r)
    (he : s = x+y+z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : x ≤ c δ s) (hd : y ≤ c δ s) (hf : z ≤ c δ s) :
    1 / ((1-x)*(1-y)*(1-z)) ≤ bound r δ s := by
  let D := (1-x)*(1-y)*(1-z)
  have hD : 0 < D := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have ht : D ≤ 1 := by
    have hxy : (1-x)*(1-y) ≤ 1 := by nlinarith [mul_nonneg hx (show 0 ≤ 1-y by linarith)]
    unfold D
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1-y by linarith)) hz]
  have hP : s*(s-δ)/4 ≤ x*y+y*z+z*x := by
    have H := add_nonneg (add_nonneg (mul_nonneg hx (sub_nonneg.mpr hc))
      (mul_nonneg hy (sub_nonneg.mpr hd))) (mul_nonneg hz (sub_nonneg.mpr hf))
    unfold c at H
    rw [he] at H ⊢
    linarith
  have he₁ : s*(s-δ)/6 ≤ D-(1-s) := by
    unfold D
    linarith only [hP,he,mul_nonneg (mul_nonneg hx hy) (show 0 ≤ 1-z by linarith),
      mul_nonneg (mul_nonneg hy hz) (show 0 ≤ 1-x by linarith),
      mul_nonneg (mul_nonneg hz hx) (show 0 ≤ 1-y by linarith)]
  have hd₀ : 0 ≤ D-(1-s) := by
    unfold D
    linarith only [he,mul_nonneg (mul_nonneg hx hy) (show 0 ≤ 1-z by linarith),
      mul_nonneg hy hz,mul_nonneg hz hx]
  have hs₁ : 0 < 1-s := by linarith
  have hq : (1-s)*D ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ s by linarith) hD.le]
  have hu : s*(s-δ)/6 ≤ 1/(1-s) - 1/D := by
    rw [div_sub_div _ _ hs₁.ne' hD.ne',one_mul,mul_one]
    exact he₁.trans ((le_div_iff₀ (mul_pos hs₁ hD)).mpr (by nlinarith))
  have h₁ : 1/(1-s) = 1+s+s^2/(1-s) := by field_simp;ring
  have h₂ := div_le_div_of_nonneg_left (sq_nonneg s) (by linarith : 0 < 1-r)
    (show 1-r ≤ 1-s by linarith)
  unfold bound
  change 1/D ≤ _
  linarith only [hu,h₁,h₂]

theorem first749 (r δ s : ℝ) (hd : 0 ≤ δ) (_ : δ ≤ r) (hr : r < 1) (hs : 0 ≤ s)
    (hsr : s ≤ r) :
    (∫ x in (0 : ℝ)..(min s (c δ s)), hi δ s x - lo δ s x) = area δ s ∧
      (∫ x in (0 : ℝ)..(min s (c δ s)),
        (∫ y in (lo δ s x)..(hi δ s x), K s x y)) ≤ area δ s * bound r δ s := by
  have ha := area_eq δ s hd hs
  refine ⟨ha,?_⟩
  have hbase : 0 ≤ min s (c δ s) := le_min hs (by unfold c;linarith)
  have hiLo (x : ℝ) (hx : x ∈ Icc 0 (min s (c δ s))) : lo δ s x ≤ hi δ s x := by
    have hx₀ := hx.1
    have hx₁ := (le_min_iff.mp hx.2).1
    unfold lo hi c
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  have hp : 0 ≤ bound r δ s := by
    unfold bound
    nlinarith [div_nonneg (sq_nonneg s) (by linarith : 0 ≤ 1-r),mul_nonneg hs hd]
  rw [← ha,← intervalIntegral.integral_mul_const]
  have hw : Continuous (fun x => (hi δ s x - lo δ s x)*bound r δ s) := by
    unfold hi lo
    fun_prop
  by_cases ha' : IntervalIntegrable (fun x => ∫ y in (lo δ s x)..(hi δ s x), K s x y)
      volume 0 (min s (c δ s))
  · apply intervalIntegral.integral_mono_on hbase ha' (hw.intervalIntegrable _ _)
    intro x hx
    have hh := hiLo x hx
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    by_cases h' : IntervalIntegrable (K s x) volume (lo δ s x) (hi δ s x)
    · apply intervalIntegral.integral_mono_on hh h' intervalIntegrable_const
      intro y hy
      obtain ⟨hx₁,hx₂⟩ := le_min_iff.mp hx.2
      obtain ⟨hy₀,hy₁⟩ := max_le_iff.mp hy.1
      obtain ⟨hy₂,hy₃⟩ := le_min_iff.mp hy.2
      exact kernel_bound r δ s x y (s-x-y) hr hsr (by ring) hx.1 hy₀
        (by linarith) hx₂ hy₃ (by linarith)
    rw [intervalIntegral.integral_undef h',intervalIntegral.integral_const,smul_eq_mul]
    exact mul_nonneg (sub_nonneg.mpr hh) hp
  rw [intervalIntegral.integral_undef ha']
  exact intervalIntegral.integral_nonneg hbase (fun x hx => mul_nonneg (sub_nonneg.mpr (hiLo x hx)) hp)

lemma eval749 (a b c d e x y : ℝ) :
    (∫ s in x..y, (a+b*s+c*s^2)*(1+d*s+e*s^2)) =
      (y-x)*a + (a*d+b)*((y^2-x^2)/2) +
      (a*e+b*d+c)*((y^3-x^3)/3) +
      (b*e+c*d)*((y^4-x^4)/4) + (c*e)*((y^5-x^5)/5) := by
  have hh : (fun s : ℝ => (a+b*s+c*s^2)*(1+d*s+e*s^2)) =
      (fun s => a + (a*d+b)*s^1 + (a*e+b*d+c)*s^2 +
        (b*e+c*d)*s^3 + (c*e)*s^4) := by funext; ring
  rw [hh]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
 
lemma exact749 : (let r : ℝ := 2219/14903; let δ : ℝ := 117/14903;
    (∫ s in (0 : ℝ)..r, area δ s * bound r δ s) < 0.0002236) := by
  intro r δ
  have h₀ : 0 ≤ δ := by norm_num [δ]
  have hr : δ ≤ r := by norm_num [r,δ]
  have hh : Continuous (fun s => area δ s * bound r δ s) := by unfold area bound;fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
    (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  have h1 : (∫ s in (0 : ℝ)..δ, area δ s * bound r δ s) =
      ∫ s in (0:ℝ)..δ, ((0:ℝ)+0*s+1/2*s^2)*(1+(1+δ/6)*s+(1/(1-r)-1/6)*s^2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le h₀] at hs
    dsimp [area,bound]
    rw [max_eq_left (sub_nonpos.mpr hs.2)]
    ring
  have h2 : (∫ s in δ..r, area δ s * bound r δ s) =
      ∫ s in δ..r, ((-3*δ^2/8)+(3*δ/4)*s+1/8*s^2)*(1+(1+δ/6)*s+(1/(1-r)-1/6)*s^2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr] at hs
    dsimp [area,bound]
    rw [max_eq_right (sub_nonneg.mpr hs.1)]
    ring
  rw [h1,h2,eval749,eval749]
  norm_num [r,δ]

end S749
end


theorem Conjectures.Goldbach.FixedEvenClippedSimplexQuadraticIntegralBound : (by
  classical
  exact (let c := fun δ s : ℝ => (s+δ)/2
    let lo := fun δ s x : ℝ => max 0 (s-x-c δ s)
    let hi := fun δ s x : ℝ => min (s-x) (c δ s)
    let area := fun δ s : ℝ => s^2/2 - 3*(max 0 (s-δ))^2/8
    let bound := fun r δ s : ℝ => 1+s+s^2/(1-r)-s*(s-δ)/6
    let K := fun s x y : ℝ => 1 / ((1-x)*(1-y)*(1-(s-x-y)))
    (∀ r δ s : ℝ, 0 ≤ δ → δ ≤ r → r < 1 → 0 ≤ s → s ≤ r →
      (∫ x in (0 : ℝ)..(min s (c δ s)), hi δ s x - lo δ s x) = area δ s ∧
      (∫ x in (0 : ℝ)..(min s (c δ s)),
        (∫ y in (lo δ s x)..(hi δ s x), K s x y)) ≤ area δ s * bound r δ s) ∧
    (let r : ℝ := 2219/14903
     let δ : ℝ := 117/14903
     (∫ s in (0 : ℝ)..r, area δ s * bound r δ s) < 0.0002236))) := by
  exact ⟨S749.first749, S749.exact749⟩
