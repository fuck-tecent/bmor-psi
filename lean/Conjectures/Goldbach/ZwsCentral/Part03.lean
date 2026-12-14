import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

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

-- Basic.lean
section
namespace SpectralChen

def Partner (m : ℕ) : Prop := m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r

def Represents (N : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p < N ∧ Partner (N - p)

def EventuallyChen : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → Represents N

theorem represents_iff {N : ℕ} : Represents N ↔
    ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q * r) := by
  constructor
  · rintro ⟨p, hp, hpn, h | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, .inl ⟨_, h, by omega⟩⟩
    · exact ⟨p, hp, .inr ⟨q, r, hq, hr, by omega⟩⟩
  · rintro ⟨p, hp, ⟨q, hq, h⟩ | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, by have := hq.pos; omega, .inl (by simpa [h] using hq)⟩
    · have hpos := Nat.mul_pos hq.pos hr.pos
      exact ⟨p, hp, by omega, .inr ⟨q, r, hq, hr, by omega⟩⟩

end SpectralChen
end

-- WaveData.lean
section
namespace SpectralChen

def center (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun m => N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N)

theorem mem_center {N m : ℕ} : m ∈ center N ↔
    m < N ∧ N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N := by
  simp [center]

theorem reflect_center {N m : ℕ} (hm : m ∈ center N) : N - m ∈ center N := by
  obtain ⟨hl, h₁, h₂, hc⟩ := mem_center.mp hm
  exact mem_center.mpr ⟨by omega, by omega, by omega,
    (Nat.coprime_self_sub_left hl.le).mpr hc⟩

theorem center_gt_one {N m : ℕ} (hN : 5 ≤ N) (hm : m ∈ center N) : 1 < m := by
  have := (mem_center.mp hm).2.1
  omega


structure WaveData where
  b : ℝ
  s : ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  U : ℕ → ℝ
  V : ℕ → ℝ

structure LocalBounds (N : ℕ) (w : WaveData) : Prop where
  b_pos : 0 < w.b
  b_le : w.b ≤ 2/5
  s_ge : 1 ≤ w.s
  left : ∀ m ∈ center N, Partner m → w.A m * w.B m ≤ w.b
  primeU : ∀ y ∈ center N, y.Prime → w.U y ^ 2 = 3/20
  primeV : ∀ y ∈ center N, y.Prime → w.U y * w.V y = 3/20 * w.s
  low : ∀ y ∈ center N, y.primeFactorsList.length ≤ 3 → 0 ≤ w.U y * w.V y

end SpectralChen
end

-- FactorCount.lean
section
namespace SpectralChen

theorem prime_iff_length {n : ℕ} : n.Prime ↔ n.primeFactorsList.length = 1 := by
  refine ⟨fun hp => by simp [Nat.primeFactorsList_prime hp], fun h => ?_⟩
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have hp' := Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by simp [hp])
  have he : p = n := by simpa [hp] using Nat.prod_primeFactorsList hn
  exact he ▸ hp'

theorem semiprime_iff_length {n : ℕ} :
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q * r) ↔ n.primeFactorsList.length = 2 := by
  constructor
  · rintro ⟨q, r, hq, hr, rfl⟩
    simpa [Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr] using
      (Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq
  · intro h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    obtain ⟨q, r, he⟩ : ∃ q r, n.primeFactorsList = [q, r] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two n.primeFactorsList h⟩
    exact ⟨q, r, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      by simpa [he] using (Nat.prod_primeFactorsList hn).symm⟩

theorem partner_iff_length {n : ℕ} (hn : 1 < n) :
    Partner n ↔ n.primeFactorsList.length ≤ 2 := by
  rw [Partner, prime_iff_length, semiprime_iff_length]
  have he := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  omega

end SpectralChen
end

-- Arithmetic.lean
section
noncomputable section
namespace SpectralChen
namespace Wave

def len (N p : ℕ) : ℝ := Real.log p / Real.log N

def lengths (N m : ℕ) : List ℝ := m.primeFactorsList.dedup.map (len N)

lemma len_nonneg (N p : ℕ) : 0 ≤ len N p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma lengths_nonneg {N m : ℕ} : ∀ x ∈ lengths N m, 0 ≤ x := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact len_nonneg N p

lemma lengths_prime {N m : ℕ} (hp : m.Prime) : lengths N m = [len N m] := by
  simp [lengths, Nat.primeFactorsList_prime hp]

lemma lengths_size (N m : ℕ) :
    (lengths N m).length ≤ m.primeFactorsList.length := by
  rw [lengths, List.length_map]
  exact (List.dedup_sublist _).length_le

lemma lengths_ne_nil {N m : ℕ} (hm : 1 < m) : lengths N m ≠ [] := by
  simpa [lengths, List.dedup_eq_nil] using (Nat.primeFactorsList_ne_nil m).mpr hm


theorem center_log {N m : ℕ} (hN : 1024 ≤ N) (hm : m ∈ center N) : 4/5 ≤ len N m := by
  have hx : (4:ℝ)^5 ≤ (N:ℝ) := by norm_num; exact_mod_cast hN
  have hp : 1 < (N:ℝ) := by linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by
      have := center_gt_one (by omega) hm
      omega)
  have hs : (N:ℝ) ≤ 4 * (m:ℝ) := by exact_mod_cast (mem_center.mp hm).2.1
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 4^5) hx
  rw [Real.log_pow] at h₁
  norm_num at h₁
  have h₂ := Real.log_le_log (by linarith : 0 < (N:ℝ)) hs
  rw [Real.log_mul (by norm_num) hm'.ne'] at h₂
  exact (le_div_iff₀ (Real.log_pos hp)).mpr (by linarith)


theorem sum_len_prod (N : ℕ) (l : List ℕ) (h : ∀ u ∈ l, 0 < u) :
    (l.map (len N)).sum = len N l.prod := by
  induction l with
  | nil => simp [len]
  | cons x l ih =>
    have hx : 0 < x := h x List.mem_cons_self
    have hl : ∀ u ∈ l, 0 < u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hp : 0 < l.prod := List.prod_pos hl
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih hl, len, Nat.cast_mul,
       Real.log_mul (by exact_mod_cast hx.ne' : (x:ℝ) ≠ 0)
         (by exact_mod_cast hp.ne' : (l.prod:ℝ) ≠ 0), add_div]

lemma length_full {N m : ℕ} (hm : 1 < m)
    (h : m.primeFactorsList.length ≤ (lengths N m).length) :
    (lengths N m).sum = len N m := by
  unfold lengths at h ⊢
  rw [List.length_map] at h
  have hn := List.nodup_iff_le_length_dedup.mpr h
  rw [List.dedup_eq_self.mpr hn, sum_len_prod N m.primeFactorsList
    (fun _ hu => Nat.pos_of_mem_primeFactorsList hu),
    Nat.prod_primeFactorsList (Nat.ne_of_gt (by omega))]

lemma legal_values {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u)
    (hn : l ≠ []) (h : l.length ≤ 2) : 0 ≤ A l * B l ∧ A l * B l ≤ b := by
  match l with
  | [] => contradiction
  | [x] => exact legal_one (hl x (by simp))
  | [x,y] => exact legal_two (hl x (by simp)) (hl y (by simp))
  | _::_::_::_ => simp at h

lemma low_values {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u)
    (hn : l ≠ []) (h : l.length ≤ 3) (hs : l.length = 3 → 4/5 ≤ l.sum) :
    Low l c e := by
  match l with
  | [] => contradiction
  | [x] => exact low_one (hl x (by simp)) c_pos.le c_le_e
  | [x,y] => exact low_two (hl x (by simp)) (hl y (by simp)) c_pos.le c_le_e
  | [x,y,z] =>
    have hl' := hs rfl
    simp only [List.sum_cons, List.sum_nil, add_zero] at hl'
    apply low_three (hl x (by simp)) (hl y (by simp)) (hl z (by simp)) c_pos.le c_le_e
    linarith [show 2*e ≤ 4/5 by norm_num [e,gap]]
  | _::_::_::_::_ => simp only [List.length_cons] at h; omega

theorem low_actual {N m : ℕ} (hN : 1024 ≤ N) (hm : m ∈ center N)
    (hk : m.primeFactorsList.length ≤ 3) : 0 ≤ U (lengths N m) * V (lengths N m) := by
  have hm' := center_gt_one (by omega) hm
  apply low_nonneg
  apply low_values lengths_nonneg (lengths_ne_nil hm') ((lengths_size N m).trans hk)
  intro h
  rw [length_full hm' (by omega)]
  exact center_log hN hm

end Wave


def reflectedWaves (N : ℕ) : WaveData where
  b := Wave.b
  s := Wave.ratio
  A m := Wave.A (Wave.lengths N m)
  B m := Wave.B (Wave.lengths N m)
  U m := Wave.U (Wave.lengths N m)
  V m := Wave.V (Wave.lengths N m)

open Wave in
theorem reflected_bounds {N : ℕ} (hN : 1024 ≤ N) : LocalBounds N (reflectedWaves N) := by
  refine ⟨b_pos,b_le,ratio_ge,?_,?_,?_,?_⟩
  · intro m hm hp
    have hm' := center_gt_one (by omega) hm
    exact (legal_values lengths_nonneg (lengths_ne_nil hm')
       ((lengths_size N m).trans ((partner_iff_length hm').mp hp))).2
  · intro y hy hp
    change U (lengths N y) ^ 2 = c
    rw [lengths_prime hp]
    exact (prime_values (center_log hN hy)).1
  · intro y hy hp
    change U (lengths N y) * V (lengths N y) = c * ratio
    rw [lengths_prime hp]
    exact (prime_values (center_log hN hy)).2.1
  · intro y hy hk
    exact low_actual hN hy hk

end SpectralChen
end
end

-- DivisorExpansion.lean
section
noncomputable section
namespace SpectralChen.Wave

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma len_mul (N : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    len N (a*b) = len N a + len N b := by
  simp only [len, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha : (a:ℝ) ≠ 0)
    (by exact_mod_cast hb : (b:ℝ) ≠ 0), add_div]

theorem diff_powerset (φ : ℝ → ℝ) (N : ℕ) (l : List ℕ) (hl : l.Nodup)
    (hp : ∀ x ∈ l, 0 < x) (u : ℝ) :
    diff φ (l.map (len N)) u =
      ∑ s ∈ l.toFinset.powerset, (-1:ℝ)^s.card * φ (u - len N (∏ p ∈ s, p)) := by
  induction l generalizing u with
  | nil => simp [diff, len]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have ht : ∀ p ∈ l, 0 < p := fun p h => hp p (List.mem_cons_of_mem _ h)
    have hx' : x ∉ l.toFinset := fun h => hx (List.mem_toFinset.mp h)
    rw [List.map_cons, diff, ih hn ht u, ih hn ht (u-len N x), List.toFinset_cons,
        Finset.sum_powerset_insert hx', sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hx'' : x ∉ s := fun h => hx' (hsub h)
    have hsp : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h =>
      (ht p (List.mem_toFinset.mp (hsub h))).ne'
    rw [Finset.card_insert_of_notMem hx'', Finset.prod_insert hx'',
        len_mul N (hp x List.mem_cons_self).ne' hsp, pow_succ, sub_add_eq_sub_sub]
    ring

lemma squarefree_subproduct {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
  rwa [Nat.primeFactors_prod hs] at h

theorem diff_moebius (φ : ℝ → ℝ) (N : ℕ) {m : ℕ} (hm : m ≠ 0) (u : ℝ) :
    diff φ (lengths N m) u = ∑ d ∈ m.divisors, (μ d : ℝ) * φ (u - len N d) := by
  classical
  rw [lengths, diff_powerset φ N _ (List.nodup_dedup _) (fun _ h =>
      Nat.pos_of_mem_primeFactorsList (List.mem_dedup.mp h)),
    List.toFinset_dedup, Nat.toFinset_factors]
  have hpr : ∀ s ∈ m.primeFactors.powerset, ∀ p ∈ s, Nat.Prime p :=
    fun _ hs _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
  let ds := m.divisors.filter (fun d => Squarefree d)
  trans ∑ d ∈ ds, (μ d : ℝ) * φ (u - len N d)
  · refine Finset.sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (Finset.mem_powerset.mp hs)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hdiv.trans m.prod_primeFactors_dvd, hm⟩, squarefree_subproduct (hpr _ hs)⟩
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm)
    · exact fun s hs => Nat.primeFactors_prod (hpr s hs)
    · exact fun d hd => Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2
    · intro s hs
      have hsq := squarefree_subproduct (hpr s hs)
      rw [moebius_apply_of_squarefree hsq,
        ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq,
        cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_prod (hpr s hs)]
      push_cast
      rfl
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hns : ¬Squarefree d := fun h => hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
    simp [moebius_eq_zero_of_not_squarefree hns]

theorem X_divisors (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    X (lengths N m) t = ∑ d ∈ m.divisors, (μ d : ℝ) * max (t - len N d) 0 :=
  diff_moebius ramp N hm t

theorem Y_divisors (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    Y (lengths N m) t = ∑ d ∈ m.divisors, (μ d : ℝ) * max (t - len N d) 0 ^ 2 :=
  diff_moebius (fun t => ramp t ^ 2) N hm t

end SpectralChen.Wave
end
end

-- DivisorMoments.lean
section
noncomputable section

namespace SpectralChen.Wave
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius


structure Cut where
  phi : ℝ → ℝ
  stop : ℝ
  pos : 0 ≤ stop
  cont : Continuous phi
  vanish : ∀ x, stop ≤ x → phi x = 0

namespace Cut

def term (f : Cut) (N d : ℕ) : ℝ := (μ d : ℝ) * f.phi (len N d)
def read (f : Cut) (N m : ℕ) : ℝ := ∑ d ∈ m.divisors, f.term N d

def coeff (f g : Cut) (N q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
    if Nat.lcm d e = q then f.term N d * g.term N e else 0

def linear (t h : ℝ) (ht : 0 ≤ t) : Cut where
  phi x := max (t-x) 0 / h
  stop := t
  pos := ht
  cont := by fun_prop
  vanish x hx := by simp [max_eq_right (sub_nonpos.mpr hx)]

def pA : Cut := linear a (Real.sqrt a) a_pos.le
def pB : Cut := linear b (Real.sqrt a) b_pos.le
def pU : Cut := linear c (Real.sqrt c) c_pos.le
def pV : Cut where
  phi x := ((alpha-beta*e) * max (e-x) 0 + beta/2 * max (e-x) 0 ^ 2 -
    j * max (c-x) 0) / Real.sqrt c
  stop := e
  pos := c_pos.le.trans c_le_e
  cont := by fun_prop
  vanish x hx := by
    simp [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr (c_le_e.trans hx))]

lemma linear_read (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t h : ℝ) (ht : 0 ≤ t) :
    (linear t h ht).read N m = X (lengths N m) t / h := by
  simp only [read,term,linear,X_divisors N hm,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem readA (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pA.read N m = A (lengths N m) := linear_read N hm _ _ _

theorem readB (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pB.read N m = B (lengths N m) := linear_read N hm _ _ _

theorem readU (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pU.read N m = U (lengths N m) := linear_read N hm _ _ _

theorem readV (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    pV.read N m = V (lengths N m) := by
  simp only [V,rawV,X_divisors N hm,Y_divisors N hm,read,term,pV,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma term_nonzero {f : Cut} {N d : ℕ} (h : f.term N d ≠ 0) :
    Squarefree d ∧ len N d < f.stop := by
  constructor
  · by_contra hn
    apply h
    simp [term,moebius_eq_zero_of_not_squarefree hn]
  · by_contra! hn
    apply h
    simp [term,f.vanish _ hn]

lemma lcm_squarefree {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero he.ne_zero)]
  intro p
  rw [Nat.factorization_lcm hd.ne_zero he.ne_zero,Finsupp.sup_apply]
  exact sup_le (hd.natFactorization_le_one _) (he.natFactorization_le_one _)

lemma len_lcm (N : ℕ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    len N (Nat.lcm d e) ≤ len N d + len N e := by
  rw [← len_mul N hd he]
  apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg _)
  apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd he))
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd)
    (Nat.pos_of_ne_zero he)) (Nat.lcm_dvd_mul _ _)

theorem coeff_support {f g : Cut} {N q : ℕ} (h : f.coeff g N q ≠ 0) :
    Squarefree q ∧ len N q < f.stop + g.stop := by
  unfold coeff at h
  obtain ⟨d,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  split at hu
  · subst q
    obtain ⟨hs,hx⟩ := term_nonzero (left_ne_zero_of_mul hu)
    obtain ⟨ht,hy⟩ := term_nonzero (right_ne_zero_of_mul hu)
    exact ⟨lcm_squarefree hs ht,
      lt_of_le_of_lt (len_lcm N hs.ne_zero ht.ne_zero) (add_lt_add hx hy)⟩
  · contradiction

lemma term_bound (f : Cut) : ∃ B : ℝ, 0 ≤ B ∧ ∀ N d : ℕ, |f.term N d| ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := f.stop)).exists_bound_of_continuousOn
      f.cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun N d => ?_⟩
  have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [term,abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hm)
  rcases le_total (len N d) f.stop with hx|hx
  · rw [← Real.norm_eq_abs]
    exact (hC _ ⟨len_nonneg N d,hx⟩).trans (le_max_left _ _)
  · rw [f.vanish _ hx,abs_zero]
    exact le_max_right _ _

theorem coeff_bound (f g : Cut) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N q : ℕ,
    |f.coeff g N q| ≤ C * (q.divisors.card : ℝ)^2 := by
  obtain ⟨B,hB,hf⟩ := f.term_bound
  obtain ⟨D,hD,hg⟩ := g.term_bound
  refine ⟨B*D,mul_nonneg hB hD,fun N q => ?_⟩
  unfold coeff
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ q.divisors, ∑ _u ∈ q.divisors, B * D := by
      refine Finset.sum_le_sum fun d _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro u _
      split
      · rw [abs_mul]
        exact mul_le_mul (hf N d) (hg N u) (abs_nonneg _) hB
      · rw [abs_zero]
        exact mul_nonneg hB hD
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

lemma collect_aux (f g : Cut) (N : ℕ) {q m : ℕ} (hq : q ∈ m.divisors) :
    f.coeff g N q = ∑ d ∈ m.divisors, ∑ u ∈ m.divisors,
      if Nat.lcm d u = q then f.term N d * g.term N u else 0 := by
  have hn := Nat.pos_of_mem_divisors hq
  have hsub : q.divisors ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors hq),
      (Nat.mem_divisors.mp hq).2⟩
  unfold coeff
  trans ∑ d ∈ q.divisors, ∑ u ∈ m.divisors,
    if Nat.lcm d u = q then f.term N d * g.term N u else 0
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_subset hsub ?_
    intro u _ hu
    rw [ite_eq_right]
    intro h
    exact hu (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_right d u,hn.ne'⟩)
  · apply Finset.sum_subset hsub
    intro d _ hd
    refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
    intro h
    exact hd (Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_left d u,hn.ne'⟩)

theorem read_mul (f g : Cut) (N m : ℕ) :
    f.read N m * g.read N m = ∑ q ∈ m.divisors, f.coeff g N q := by
  rw [Finset.sum_congr rfl (fun q (hq : q ∈ m.divisors) => collect_aux f g N hq),
    Finset.sum_comm (s := m.divisors) (t := m.divisors)]
  unfold read
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hmem : Nat.lcm d u ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd)
      (Nat.dvd_of_mem_divisors hu), (Nat.mem_divisors.mp hd).2⟩
  simp [hmem]

end Cut
end SpectralChen.Wave
end
end
