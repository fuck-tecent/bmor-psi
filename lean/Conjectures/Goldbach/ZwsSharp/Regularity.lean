import Conjectures.Goldbach.ZwsSharp.Energy
import Conjectures.Goldbach.ZwsSharp.IsometryCore
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: Waves, Perturbation, Regularity. Grouped and scoped for this proof. -/
/- Waves.lean -/
section
noncomputable section

namespace SpectralChen.Wave

def gap : ℝ := 1 / 10 ^ 16
def a : ℝ := 1/10
def b : ℝ := 2/5 - gap
def c : ℝ := 3/20
def e : ℝ := 7/20 - gap
def j : ℝ := 1/5
def beta : ℝ := 14/5
def alpha : ℝ := 1 + j + beta * c / 2
def d₀ : ℝ := e + (e-c) * (j - beta * e / 2)
def ratio : ℝ := d₀ / c

lemma a_pos : 0 < a := by norm_num [a]
lemma b_pos : 0 < b := by norm_num [b, gap]
lemma b_le : b ≤ 2/5 := by norm_num [b, gap]
lemma c_pos : 0 < c := by norm_num [c]
lemma c_le_e : c ≤ e := by norm_num [e, gap, c]
lemma ratio_ge : 1 ≤ ratio := by norm_num [ratio, d₀, j, beta, e, gap, c]

theorem supports :
    a+b = 1/2-gap ∧ c+e = 1/2-gap ∧ 2*a < 1/2 ∧ 2*c < 1/2 ∧
    2*b < 1 ∧ 2*e < 1 ∧ 0 < gap := by
  norm_num [a,b,c,e,gap]

def A (l : List ℝ) : ℝ := X l a / Real.sqrt a
def B (l : List ℝ) : ℝ := X l b / Real.sqrt a
def U (l : List ℝ) : ℝ := X l c / Real.sqrt c
def rawV (l : List ℝ) : ℝ :=
  (alpha - beta*e) * X l e + (beta/2) * Y l e - j * X l c
def V (l : List ℝ) : ℝ := rawV l / Real.sqrt c

lemma AB (l : List ℝ) : A l * B l = X l a * X l b / a := by
  rw [A, B, div_mul_div_comm, Real.mul_self_sqrt a_pos.le]

lemma UV (l : List ℝ) : U l * V l = X l c * rawV l / c := by
  rw [U, V, div_mul_div_comm, Real.mul_self_sqrt c_pos.le]

lemma low_nonneg {l : List ℝ} (h : Low l c e) : 0 ≤ U l * V l := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₄ : 0 ≤ (alpha - beta*e) * X l e :=
    mul_nonneg (by norm_num [alpha, j, beta, c, e, gap]) h₂
  have h₅ : 0 ≤ (beta*c/2-j)*X l c :=
    mul_nonneg (by norm_num [beta,c,j]) h₁
  rw [UV]
  refine div_nonneg (mul_nonneg h₁ ?_) c_pos.le
  unfold rawV
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ beta/2 by norm_num [beta])]

lemma V_primitive : (alpha - beta * e) * e + beta / 2 * e ^ 2 - j * c = d₀ := by
  unfold alpha d₀
  ring

theorem prime_values {x : ℝ} (hx : 4 / 5 ≤ x) :
    U [x]^2 = c ∧ U [x] * V [x] = c * ratio ∧ A [x] * B [x] = b := by
  have he : e ≤ x := le_trans (by norm_num [e,gap] : e ≤ 4/5) hx
  have hc := c_le_e.trans he
  have ha : a ≤ x := le_trans (by norm_num [a] : a ≤ 4/5) hx
  have hb : b ≤ x := le_trans (by norm_num [b,gap] : b ≤ 4/5) hx
  have hnil : ∀ u ∈ ([] : List ℝ), 0 ≤ u := by simp
  have hx₀ : X [x] c = c := (X_inert hnil hc).trans (ramp_pos c_pos.le)
  have hx₁ : X [x] e = e := (X_inert hnil he).trans (ramp_pos (c_pos.le.trans c_le_e))
  have hy : Y [x] e = e ^ 2 :=
    (Y_inert hnil he).trans (congrArg (· ^ 2) (ramp_pos (c_pos.le.trans c_le_e)))
  have hA : X [x] a = a := (X_inert hnil ha).trans (ramp_pos a_pos.le)
  have hB : X [x] b = b := (X_inert hnil hb).trans (ramp_pos b_pos.le)
  rw [UV, AB, rawV, hx₀, hx₁, hy, V_primitive, hA, hB, U, hx₀, div_pow,
      Real.sq_sqrt c_pos.le, ratio]
  have hca := c_pos.ne'
  have haa := a_pos.ne'
  constructor
  · field_simp
  constructor <;> field_simp

lemma AB_range {l : List ℝ} (hx : 0 ≤ X l a) (hA : X l a ≤ a)
    (hy : 0 ≤ X l b) (hB : X l b ≤ b) : 0 ≤ A l * B l ∧ A l * B l ≤ b := by
  rw [AB]
  refine ⟨div_nonneg (mul_nonneg hx hy) a_pos.le, (div_le_iff₀ a_pos).mpr ?_⟩
  rw [mul_comm b a]
  exact mul_le_mul hA hB hy a_pos.le

theorem legal_one {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A [x] * B [x] ∧ A [x] * B [x] ≤ b := by
  obtain ⟨h₀, h₁, _⟩ := X_one a_pos.le hx
  obtain ⟨h₂, h₃, _⟩ := X_one b_pos.le hx
  exact AB_range h₀ h₁ h₂ h₃

theorem legal_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ A [x,y] * B [x,y] ∧ A [x,y] * B [x,y] ≤ b := by
  obtain ⟨h₀, _, _, h₁⟩ := X_two a_pos.le hx hy
  obtain ⟨h₂, _, _, h₃⟩ := X_two b_pos.le hx hy
  exact AB_range h₀ h₁ h₂ h₃

theorem two_factor_reading {x y : ℝ} (h₁ : a ≤ x) (h₂ : x ≤ b) (h₃ : b ≤ y) :
    A [x,y] ^ 2 = a ∧ A [x,y] * B [x,y] = x := by
  have h₀ := a_pos.le.trans h₁
  have hz : ∀ u ∈ [x], 0 ≤ u := by simp [h₀]
  have hs (s : ℝ) : X [x,y] s = X [y,x] s := diff_perm ramp (List.Perm.swap y x []) s
  have hA : X [x,y] a = a := by
    rw [hs, X_inert hz ((h₁.trans h₂).trans h₃), X_inert (by simp) h₁]
    exact ramp_pos a_pos.le
  have hB : X [x,y] b = x := by
    rw [hs, X_inert hz h₃]
    simp only [X, diff, ramp_pos b_pos.le, ramp_pos (sub_nonneg.mpr h₂)]
    ring
  rw [AB, A, hA, hB, div_pow, Real.sq_sqrt a_pos.le]
  have ha := a_pos.ne'
  constructor <;> field_simp

theorem second_layer_exceeds : c < c / d₀ * (b - a) := by
  norm_num [a,b,c,d₀,e,gap,j,beta]

end SpectralChen.Wave
end
end


/- Perturbation.lean -/
section
noncomputable section
namespace SpectralChen

def penalty (s x : ℝ) := response s x + response s x ^ 2 * (5/6)

theorem penalty_sub_le {s t x y : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : penalty s x - penalty t y ≤ |x-y| + |t-s| * y := by
  have hu := response_nonneg hs hx
  have hv := response_nonneg ht hy
  have hv' : response t y ≤ y := by
    have hp := (response_cost ht hy).2
    linarith only [hp, sq_nonneg (response t y)]
  unfold penalty
  rcases le_total (response s x) (response t y) with h | h
  · have hsq := pow_le_pow_left₀ hu h 2
    linarith only [hsq, h, abs_nonneg (x-y), mul_nonneg (abs_nonneg (t-s)) hy]
  · have h₁ := mul_le_mul (le_abs_self (t-s)) hv' hv (abs_nonneg _)
    have h₂ := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)
    linarith only [h₁, h₂, response_eq hs hx, response_eq ht hy, le_abs_self (x-y)]

def charge (s A B : ℝ) := A ^ 2 * penalty s (max (B/A) 0)

lemma scaled_positive_part (A B : ℝ) : A ^ 2 * max (B/A) 0 = max (A*B) 0 := by
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  by_cases h : A = 0
  · simp [h]
  · congr 1
    field_simp

theorem charge_sub_le {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (A B B' : ℝ) :
    charge s A B' - charge t A B ≤ |A * (B'-B)| + |t-s| * |A*B| := by
  unfold charge
  rw [← mul_sub]
  have h := mul_le_mul_of_nonneg_left (penalty_sub_le hs ht
    (le_max_right (B'/A) 0) (le_max_right (B/A) 0)) (sq_nonneg A)
  apply h.trans
  rw [mul_add, mul_left_comm (A ^ 2) |t-s|, scaled_positive_part]
  apply add_le_add
  · rw [← abs_of_nonneg (sq_nonneg A), ← abs_mul,
      mul_sub, scaled_positive_part, scaled_positive_part, mul_sub]
    exact abs_max_sub_max_le_abs _ _ _
  · exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)

theorem WaveData.cost_eq_charge (w : WaveData) (m : ℕ) :
    w.G m + w.G₂ m =
      if 3 ≤ m.primeFactorsList.length then charge w.s (w.A m) (w.B m) else 0 := by
  unfold G G₂ h ratio charge penalty
  split
  · ring
  · simp [response]

namespace Wave

def limitRatio : ℝ := (73/250) / c

lemma limitRatio_ge : 1 ≤ limitRatio := by norm_num [limitRatio, c]

lemma ratio_error : |limitRatio - ratio| ≤ 0.000000000000001 := by
  norm_num [limitRatio, ratio, d₀, c, e, gap, j, beta, abs_le]

theorem charge_upper (u v v' : ℝ) :
    charge ratio u v' ≤ charge limitRatio u v +
      (0.000000021 * u^2 + 0.000000001 * v^2 + 12500000 * (v'-v)^2) := by
  have hh := charge_sub_le ratio_ge limitRatio_ge u v v'
  have he := mul_le_mul_of_nonneg_right ratio_error (abs_nonneg (u*v))
  have h₁ : |u * (v'-v)| ≤ 0.00000002 * u^2 + 12500000 * (v'-v)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (u + 25000000 * (v'-v))]
    · linarith only [sq_nonneg (u - 25000000 * (v'-v))]
  have h₂ : |u*v| ≤ (u^2 + v^2) / 2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (u+v), sq_nonneg (u-v)]
  linarith only [hh, he, h₁, h₂, sq_nonneg u, sq_nonneg v]

theorem square_upper (z z' : ℝ) :
    z'^2 ≤ z^2 + (0.00000002 * z^2 + 50000001 * (z'-z)^2) := by
  linarith only [sq_nonneg (z - 50000000 * (z'-z))]

end Wave
end SpectralChen
end
end


/- Regularity.lean -/
section
noncomputable section
namespace SpectralChen

def radicand (s A B : ℝ) := s^2 * A^4 + (10/3) * A^2 * max (A*B) 0
def firstMass (s A B : ℝ) := A^2 * response s (max (B/A) 0)
def secondMass (s A B : ℝ) := A^2 * response s (max (B/A) 0) ^ 2 * (5/6)

theorem firstMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    firstMass s A B = 3/5 * (Real.sqrt (radicand s A B) - s*A^2) := by
  let r := max (B/A) 0
  have hr : 0 ≤ r := le_max_right _ _
  have hsp : 0 < s := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ s ^ 2 + 10*r/3 by positivity)
  have he : response s r = 3/5 * (Real.sqrt (s ^ 2 + 10*r/3) - s) := by
    unfold response
    apply (div_eq_iff (by positivity)).mpr
    linarith only [hsq]
  have hd : Real.sqrt (radicand s A B) = A^2 * Real.sqrt (s ^ 2 + 10*r/3) := by
    have h : radicand s A B = (A^2 * Real.sqrt (s ^ 2 + 10*r/3))^2 := by
      rw [mul_pow, hsq, radicand, ← scaled_positive_part]
      dsimp [r]
      ring
    rw [h, Real.sqrt_sq (by positivity)]
  change A^2 * response s r = _
  rw [he, hd]
  ring

theorem secondMass_eq {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    secondMass s A B = max (A*B) 0 - s * firstMass s A B := by
  rw [← scaled_positive_part, firstMass, secondMass]
  linarith only [congrArg (fun t => A^2 * t)
    (response_eq hs (le_max_right (B/A) 0))]

theorem charge_eq (s A B : ℝ) : charge s A B = firstMass s A B + secondMass s A B := by
  unfold charge penalty firstMass secondMass
  ring

theorem masses_bound {s : ℝ} (hs : 1 ≤ s) (A B : ℝ) :
    0 ≤ firstMass s A B ∧ 0 ≤ secondMass s A B ∧ charge s A B ≤ |A*B| := by
  have hf : 0 ≤ firstMass s A B :=
    mul_nonneg (sq_nonneg _) (response_nonneg hs (le_max_right _ _))
  refine ⟨hf, by unfold secondMass; positivity, ?_⟩
  rw [charge_eq, secondMass_eq hs]
  have hu := max_le (le_abs_self (A*B)) (abs_nonneg _)
  linarith only [hu, le_mul_of_one_le_left hf hs]

theorem sqrt_difference {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u-v| := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Real.sqrt x - Real.sqrt y ≤ Real.sqrt |x-y| by
    rw [abs_le]
    refine ⟨?_, h u v hu hv⟩
    have h' := h v u hv hu
    rw [abs_sub_comm] at h'
    linarith only [h']
  intro x y hx hy
  rw [sub_le_iff_le_add]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt hy]
  linarith only [le_abs_self (x-y),
    mul_nonneg (Real.sqrt_nonneg |x-y|) (Real.sqrt_nonneg y)]

theorem firstMass_modulus {s : ℝ} (hs : 1 ≤ s) (A B A' B' : ℝ) :
    |firstMass s A B - firstMass s A' B'| ≤
      3/5 * (Real.sqrt |radicand s A B - radicand s A' B'| + |s*A^2 - s*A'^2|) := by
  have hn (a b : ℝ) : 0 ≤ radicand s a b := by
    unfold radicand
    have := le_max_right (a*b) (0:ℝ)
    positivity
  rw [firstMass_eq hs, firstMass_eq hs, ← mul_sub, sub_sub_sub_comm,
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/5)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (abs_sub _ _).trans (add_le_add_left
    (sqrt_difference (hn A B) (hn A' B')) _)

theorem firstMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => firstMass s (A x) (B x)) := by
  simp_rw [firstMass_eq hs, radicand]
  fun_prop

theorem secondMass_continuous {X : Type*} [TopologicalSpace X] {A B : X → ℝ}
    {s : ℝ} (hs : 1 ≤ s) (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => secondMass s (A x) (B x)) := by
  simp_rw [secondMass_eq hs]
  exact ((ha.mul hb).max continuous_const).sub
    (continuous_const.mul (firstMass_continuous hs ha hb))

open MeasureTheory Filter

theorem charge_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : X → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (ha : Measurable A) (hb : Measurable B)
    (ha₂ : Integrable (fun x => A x ^ 2) μ) (hb₂ : Integrable (fun x => B x ^ 2) μ) :
    Integrable (fun x => charge s (A x) (B x)) μ := by
  have hc : Continuous (fun p : ℝ × ℝ => charge s p.1 p.2) := by
    simp_rw [charge_eq]
    exact (firstMass_continuous hs continuous_fst continuous_snd).add
      (secondMass_continuous hs continuous_fst continuous_snd)
  have hm := hc.measurable.comp (ha.prodMk hb)
  simp only [Function.comp_def] at hm
  apply (ha₂.add hb₂).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  obtain ⟨h₁,h₂,h₃⟩ := masses_bound hs (A x) (B x)
  have h₀ : 0 ≤ charge s (A x) (B x) := by rw [charge_eq]; exact add_nonneg h₁ h₂
  rw [Real.norm_eq_abs, abs_of_nonneg h₀]
  apply h₃.trans
  simp only [Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg (A x + B x), sq_nonneg (A x - B x)]

end SpectralChen
end
end
