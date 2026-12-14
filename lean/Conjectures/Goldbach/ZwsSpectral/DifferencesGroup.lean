import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- Differences.lean
section
namespace SpectralChen
namespace Wave

def diff (φ : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], t => φ t
  | x :: l, t => diff φ l t - diff φ l (t - x)

def ramp (t : ℝ) : ℝ := max t 0
def X (l : List ℝ) (t : ℝ) : ℝ := diff ramp l t
def Y (l : List ℝ) (t : ℝ) : ℝ := diff (fun u => ramp u ^ 2) l t

lemma ramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_right _ _
lemma ramp_pos {t : ℝ} (h : 0 ≤ t) : ramp t = t := max_eq_left h
lemma ramp_neg {t : ℝ} (h : t ≤ 0) : ramp t = 0 := max_eq_right h

theorem diff_perm (φ : ℝ → ℝ) {l l' : List ℝ} (h : l.Perm l') (t : ℝ) :
    diff φ l t = diff φ l' t := by
  induction h generalizing t with
  | nil => rfl
  | cons a _ ih => simp only [diff, ih]
  | swap a b l =>
    simp only [diff]
    rw [show t - b - a = t - a - b by ring]
    ring
  | trans _ _ h₁ h₂ => exact (h₁ t).trans (h₂ t)

theorem diff_add (φ ψ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    diff (fun s => φ s + ψ s) l t = diff φ l t + diff ψ l t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [diff, ih]; ring

theorem diff_smul (r : ℝ) (φ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    diff (fun s => r * φ s) l t = r * diff φ l t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih => simp only [diff, ih]; ring

theorem diff_shift (φ : ℝ → ℝ) (l : List ℝ) (u t : ℝ) :
    diff (fun s => φ (s + u)) l t = diff φ l (t + u) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [diff, ih]
    rw [show t - a + u = t + u - a by ring]

theorem diff_of_nonpos (φ : ℝ → ℝ) (hφ : ∀ t ≤ 0, φ t = 0)
    {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {t : ℝ} (ht : t ≤ 0) : diff φ l t = 0 := by
  induction l generalizing t with
  | nil => exact hφ t ht
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have hb : ∀ u ∈ l, 0 ≤ u := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    rw [diff, ih hb ht, ih hb (show t - a ≤ 0 by linarith), sub_zero]

lemma X_inert {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {x t : ℝ} (h : t ≤ x) :
    X (x :: l) t = X l t := by
  unfold X
  rw [diff, diff_of_nonpos ramp (fun _ h => ramp_neg h) hl (sub_nonpos.mpr h), sub_zero]

lemma Y_inert {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) {x t : ℝ} (h : t ≤ x) :
    Y (x :: l) t = Y l t := by
  unfold Y
  rw [diff, diff_of_nonpos (fun u => ramp u ^ 2)
    (by intro v hv; simp [ramp_neg hv]) hl (sub_nonpos.mpr h), sub_zero]

lemma X_one {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ X [x] t ∧ X [x] t ≤ t ∧ X [x] t ≤ x := by
  simp only [X, diff, ramp_pos ht]
  unfold ramp
  constructor
  · exact sub_nonneg.mpr (max_le (by linarith) ht)
  exact ⟨sub_le_self _ (le_max_right _ _), by linarith [le_max_left (t-x) (0:ℝ)]⟩

lemma X_two {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ X [x,y] t ∧ X [x,y] t ≤ x ∧ X [x,y] t ≤ y ∧ X [x,y] t ≤ t := by
  simp only [X, diff, ramp]
  simp only [max_def]
  split_ifs <;> constructor <;> first | linarith | exact ⟨by linarith, by linarith, by linarith⟩

lemma pair_done {t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ t) :
    X [x,y] t = 0 ∧ Y [x,y] t = 2*x*y := by
  simp only [X, Y, diff, ramp_pos (show 0 ≤ t by linarith),
    ramp_pos (show 0 ≤ t - x by linarith), ramp_pos (show 0 ≤ t - y by linarith),
    ramp_pos (show 0 ≤ t - x - y by linarith)]
  constructor <;> ring

def Low (l : List ℝ) (c e : ℝ) : Prop :=
  0 ≤ X l c ∧ 0 ≤ X l e ∧ c * X l c ≤ Y l e

lemma low_perm {l l' : List ℝ} (h : l.Perm l') {c e : ℝ} (h' : Low l' c e) :
    Low l c e := by
  unfold Low X Y
  rw [diff_perm _ h, diff_perm _ h, diff_perm _ h]
  exact h'

lemma low_pair {x y z c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hce : c ≤ e) (hp : x + y ≤ e) (hz : e ≤ z) :
    Low [z,x,y] c e := by
  have hxy : ∀ u ∈ [x,y], 0 ≤ u := by simp [hx, hy]
  have hr := X_two hc hx hy
  unfold Low
  rw [X_inert hxy (hce.trans hz), X_inert hxy hz, Y_inert hxy hz,
    (pair_done hx hy hp).1, (pair_done hx hy hp).2]
  refine ⟨hr.1, le_rfl, ?_⟩
  rcases le_total (x+y) c with h | h
  · rw [(pair_done hx hy h).1, mul_zero]
    exact mul_nonneg (by linarith) hy
  calc
    c * X [x,y] c ≤ (x+y) * X [x,y] c := mul_le_mul_of_nonneg_right h hr.1
    _ ≤ 2*x*y := by nlinarith [mul_le_mul_of_nonneg_left hr.2.1 hy,
                              mul_le_mul_of_nonneg_left hr.2.2.1 hx]

lemma no_pair {x y z t : ℝ} (ht : 0 ≤ t) (hxy : t ≤ x+y) (hxz : t ≤ x+z)
    (hyz : t ≤ y+z) (_hs : 2*t ≤ x+y+z) :
    X [x,y,z] t = t - ramp (t-x) - ramp (t-y) - ramp (t-z) ∧
    Y [x,y,z] t = t^2 - ramp (t-x)^2 - ramp (t-y)^2 - ramp (t-z)^2 := by
  simp only [X, Y, diff, ramp_pos ht,
    ramp_neg (show t - x - y ≤ 0 by linarith),
    ramp_neg (show t - x - z ≤ 0 by linarith),
    ramp_neg (show t - y - z ≤ 0 by linarith),
    ramp_neg (show t - x - y - z ≤ 0 by linarith)]
  constructor <;> ring

lemma ramp_sq {x c e : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hce : c ≤ e) :
    ramp (e-x)^2 ≤ (e-c) * ramp (e-x) + e * ramp (c-x) := by
  have h₁ : ramp (e-x) ≤ e-c + ramp (c-x) := by
    exact max_le (by linarith [show c-x ≤ ramp (c-x) from le_max_left _ _])
      (by linarith [ramp_nonneg (c-x)])
  have h₂ : ramp (e-x) ≤ e := max_le (by linarith) (hc.trans hce)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (ramp_nonneg (e-x)),
    mul_le_mul_of_nonneg_right h₂ (ramp_nonneg (c-x))]

lemma X_nonneg_open {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (hxy : t ≤ x+y) (hxz : t ≤ x+z) (hyz : t ≤ y+z)
    (hs : 2*t ≤ x+y+z) : 0 ≤ X [x,y,z] t := by
  rw [(no_pair ht hxy hxz hyz hs).1]
  simp only [ramp, max_def]
  split_ifs <;> linarith

theorem low_three {x y z c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : 0 ≤ c) (hce : c ≤ e) (hs : 2*e ≤ x+y+z) :
    Low [x,y,z] c e := by
  by_cases hyz : y+z ≤ e
  · exact low_pair hy hz hc hce hyz (by linarith)
  by_cases hxz : x+z ≤ e
  · exact low_perm (List.Perm.swap y x [z]) (low_pair hx hz hc hce hxz (by linarith))
  by_cases hxy : x+y ≤ e
  · have hperm : [x,y,z].Perm [z,x,y] :=
      (List.Perm.cons x (List.Perm.swap z y [])).trans (List.Perm.swap z x [y])
    exact low_perm hperm (low_pair hx hy hc hce hxy (by linarith))
  have h₁ := X_nonneg_open hx hy hz hc (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := X_nonneg_open hx hy hz (hc.trans hce) (by linarith) (by linarith) (by linarith) hs
  refine ⟨h₁, h₂, ?_⟩
  have hc' := (no_pair (x:=x) (y:=y) (z:=z) hc (by linarith)
    (by linarith) (by linarith) (by linarith)).1
  have he' := no_pair (x:=x) (y:=y) (z:=z) (hc.trans hce)
    (by linarith) (by linarith) (by linarith) hs
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hce)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hce)
  rw [hc'] at h₄ ⊢
  rw [he'.1] at h₃
  rw [he'.2]
  nlinarith [ramp_sq hx hc hce, ramp_sq hy hc hce, ramp_sq hz hc hce]

theorem low_two {x y c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (hce : c ≤ e) :
    Low [x,y] c e := by
  have hh : ∀ u ∈ [x,y], 0 ≤ u := by simp [hx, hy]
  have he := hc.trans hce
  have h := low_three (show 0 ≤ 2*e by linarith) hx hy hc hce (by linarith)
  unfold Low at h
  rw [X_inert hh (show c ≤ 2*e by linarith), X_inert hh (show e ≤ 2*e by linarith),
    Y_inert hh (show e ≤ 2*e by linarith)] at h
  exact h

theorem low_one {x c e : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hce : c ≤ e) :
    Low [x] c e := by
  have hh : ∀ u ∈ [x], 0 ≤ u := by simp [hx]
  have h := low_two (hc.trans hce) hx hc hce
  unfold Low at h
  rw [X_inert hh hce, X_inert hh (le_refl e), Y_inert hh (le_refl e)] at h
  exact h

end Wave
end SpectralChen
end

-- Waves.lean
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
