import Conjectures.Goldbach.FctCube25.PSite

/-!
# 短线与长线的合计收益

取谱参数 q=4，拟合深度比例为 2/3。两个相反的根在 1 和 −1 两条线上
分别给出至少 0.5458 与 0.2542 的系数。以下用八次幂比较证明这些界。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic


open Real
open OAI.NumberTheory.Beal.Cyclic.Shape

/-- 两条线采用的下界，和恰好是四分之五。 -/
def rate (b : Bool) : ℝ := if b then 0.5458 else 0.2542

/-- 取八次方消去根式，避免指数函数的近似。 -/
private theorem exp_lower {a c : ℝ} (ha : 0 < a) (he : c^8 ≤ a⁻¹) : c ≤ exp (-(log a / 4) / 2) := by
  have h : exp (-(log a / 4) / 2)^8 = a⁻¹ := by
    rw [← Real.exp_nat_mul, show (8 : ℕ)*(-(log a / 4) / 2) = -log a by push_cast; ring,
      Real.exp_neg, Real.exp_log ha]
  by_contra! hn
  have := pow_lt_pow_left₀ hn (Real.exp_pos _).le (by decide : (8 : ℕ) ≠ 0)
  linarith

/-- 精确验证单根的得分。 -/
theorem rate_le (b : Bool) : rate b ≤ score 4 (hex.weightLog b) 1 (2/3) := by
  have hs : (0.9428 : ℝ) ≤ sqrt ((2/3 : ℝ)*(2*1-2/3)) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  unfold score
  rw [show sqrt 4 = (2 : ℝ) by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
  cases b
  · have he := exp_lower (a:=12) (c:=0.7329) (by norm_num) (by norm_num)
    simp only [weightLog, rate, Bool.false_eq_true, ↓reduceIte]
    linarith [mul_le_mul he hs (by norm_num) (Real.exp_pos _).le]
  · have he := exp_lower (a:=4/3) (c:=0.9646) (by norm_num) (by norm_num)
    simp only [weightLog, rate, ↓reduceIte]
    linarith [mul_le_mul he hs (by norm_num) (Real.exp_pos _).le]

variable {p : Nat.Primes} {t : PadicAlgCl p.val}

namespace Site

variable (s : Site p t)

/-- 近靶点时两种坏素数导致的统一深度扣减。 -/
def available : ℝ := s.d-2*e p-3*f p

/-- 对已指定符号的根应用局部计价。 -/
private theorem target (b : Bool) {u : PadicAlgCl p.val}
    (hd : 3 ≤ s.d)
    (h : JBound (u - ε b) (s.d-e p) (s.d-e p-1)) :
    hex.Local p 4 u (s.available * rate b) := by
  have hh : 0 ≤ e p ∧ e p ≤ 1 ∧ 0 ≤ f p ∧ f p ≤ 1 ∧ e p+f p ≤ 1 := by
    by_cases hp : p.val=2
    · simp [e, f, hp]
    by_cases hq : p.val=3 <;> simp [e, f, hp, hq]
  have vf : hex.vf p.val b ≤ f p/2 := hex.vf_le p.val b
  have vd : hex.vd p.val = f p/2 := rfl
  have wild : hex.wild p.val = f p := rfl
  apply Local.scaled b s.available (2/3) (rate b) h _ _ (by norm_num) (by norm_num) _ _ (rate_le b)
  · linarith [hex.vf_nonneg p.val b]
  · rw [vd, wild]; linarith
  · unfold available; linarith
  · rw [depth, vd, wild]; unfold available; linarith
  · rw [depth, vd, wild]; unfold available; linarith

/-- 近靶点时，平移导数深度传给两个相反平方根。
第一根落在哪一条线上不影响合计。 -/
theorem active (hh : s.h=0) (hc : s.C=0) (ha : 0 < s.A) (hd : 3 ≤ s.d)
    (hj : JExact (t^2-1) s.d (s.d-1)) :
    s.Pays := by
  have h₂ : e p ≤ 1 := (val_two p).two_le
  have hc₀ : s.common = 0 := by norm_num [common, hh, hc]
  have hfee : s.common ≤ fee p := by rw [hc₀, fee]; split <;> norm_num
  have pay : 4/5*s.measured - loss p ≤ s.available * (rate true + rate false) := by
    simp only [measured, ha, ↓reduceIte]
    unfold available loss e f
    norm_num [rate]
    split_ifs <;> first | omega | linarith
  rcases hj.peel_sq_one (val_two p) (by linarith) (by linarith) with
    ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have h₃ : JBound (-t - ε false) (s.d-e p) (s.d-e p-1) := by
      rw [show -t - ε false = -(t-1) by simp [ε]; ring]
      exact h₁.neg.bound
    exact ⟨_, _, s.target true hd h₁.bound, s.target false hd h₃, hfee, by linarith⟩
  · have h₃ : JBound (-t - ε true) (s.d-e p) (s.d-e p-1) := by
      rw [show -t - ε true = -(t+1) by simp [ε]; ring]
      exact h₁.neg.bound
    have h₄ : JBound (t - ε false) (s.d-e p) (s.d-e p-1) := by
      simpa [ε] using h₁.bound
    exact ⟨_, _, s.target false hd h₄, s.target true hd h₃, hfee, by linarith⟩

/-- 非靶分支只用赋值和一阶导数估计。 -/
theorem inactive {D G : ℝ} (hJ : JExact t s.h (s.h-D)) (hD : 0 ≤ D)
    (hcap : s.common ≤ fee p)
    (hg : G ≤ -f p/2)
    (hg' : G ≤ -f p/2 - D + |s.h|/3)
    (hpay : 4/5*s.measured - loss p ≤ G+G+2*s.common) :
    s.Pays := by
  have h : G ≤ min (-hex.vd p.val) (hex.vd p.val - hex.wild p.val - D + |s.h|/hex.n) := by
    change G ≤ min (-(f p/2)) (f p/2 - f p - D + |s.h|/((3:ℕ) : ℝ))
    push_cast
    exact le_min (by linarith) (by linarith)
  exact ⟨G, G, .inactive hJ hD h, .inactive hJ.neg hD h, hcap, hpay⟩

end Site

end CubeTwentyFive.Price
