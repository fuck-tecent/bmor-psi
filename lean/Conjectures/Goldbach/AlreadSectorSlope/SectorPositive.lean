import Conjectures.Goldbach.AlreadSectorSlope.SectorExchange
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# 由子格上的非负性排除内层单根

给定内层斜率 n/k 和任一正比值 a，令纵坐标为 t^k，横坐标取不超过 at^n 的最大子格倍数。
因为 n < kr，充分大的这些格点仍在原扇带中。若面在该方向为负，
连续性及重标定恒等式会给出负的原函数值。面在整个正半轴上非负，所以正根至少为二重根。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial Filter

variable {P : Poly} {S : Set Pt} {m : ℤ} {r R n k M : ℕ} {a δ : ℝ}

/-- 对大尺度 x，将 ax 向下取到 m 的倍数，使归一化误差小于 δ 并保持正性。 -/
private theorem grid_round (hm : 0 < m) (ha : 0 < a) (hd : 0 < δ)
    (x : ℝ) (hx : 0 < x) (hlarge : m/min a δ < x) :
    ∃ u : ℤ, m ∣ u ∧ 0 < u ∧ (u:ℝ) ≤ a*x ∧ |(u:ℝ)/x-a| < δ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmd := (div_lt_iff₀ (by positivity : 0 < min a δ)).mp hlarge
  -- 取 u 为 m 乘向下取整值，因此误差位于零和 m 之间。
  let u := m*⌊a*x/m⌋
  have h₁ : (u:ℝ) ≤ a*x := by
    rw [show (u:ℝ) = m*(⌊a*x/m⌋:ℝ) by simp [u],mul_comm]
    exact (le_div_iff₀ hm').mp (Int.floor_le _)
  have h₂ : a*x < (u:ℝ)+m := by
    have hlt := (div_lt_iff₀ hm').mp (Int.lt_floor_add_one (a*x/m))
    unfold u
    rw [Int.cast_mul]
    linarith
  -- 尺度条件同时保证 u 严格为正和归一化误差足够小。
  have h₃ := mul_le_mul_of_nonneg_left (min_le_left a δ) hx.le
  have h₄ := mul_le_mul_of_nonneg_left (min_le_right a δ) hx.le
  refine ⟨u,dvd_mul_right _ _,?_,h₁,abs_lt.mpr ⟨?_,?_⟩⟩
  · exact_mod_cast (show (0:ℝ) < u by linarith)
  · linarith [(lt_div_iff₀ hx).mpr (show (a-δ)*x < (u:ℝ) by linarith)]
  · linarith [(div_le_iff₀ hx).mpr h₁]

/-- 任意正的内层比值都可用子格点逼近，并可同时令尺度倒数任意小。 -/
theorem Wedge.sample (h : Wedge S r) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hl : n < k*r) (ha : 0 < a) (hd : 0 < δ) :
    ∃ t u : ℤ, 0 < t ∧ (u,t^k) ∈ S ∧ Grid m (u,t^k) ∧
      |(t:ℝ)⁻¹| < δ ∧ |(u:ℝ)/(t:ℝ)^n-a| < δ := by
  -- 选取同时满足旧扇带起始高度、取整精度及尺度倒数上界的整数 t。
  obtain ⟨B,hB,hw⟩ := h
  obtain ⟨V,hV⟩ := eventually_atTop.mp hw
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((m:ℝ)/min a δ) (max ((B:ℝ)*a) δ⁻¹))
  obtain ⟨t,hmt,ht⟩ := multiple_beyond m hm (max V (max (N:ℤ) 1))
  have ht' : 1 ≤ t := by omega
  have tp : 0 < t := by omega
  have tp' : (0:ℝ) < t := by exact_mod_cast tp
  have hNt : (N:ℝ) ≤ t := by exact_mod_cast (show (N:ℤ) ≤ t by omega)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (hN.trans_le hNt)
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₂
  have htn := le_self_pow₀ (int_one tp) hn.ne'
  -- 取横坐标为子格倍数，纵坐标 t^k 也自动满足整除要求。
  obtain ⟨u,hmu,hu,hub,hu'⟩ := grid_round hm ha hd _ (pow_pos tp' n) (h₁.trans_le htn)
  refine ⟨t,u,tp,?_,⟨hmu,dvd_pow hmt hk.ne'⟩,?_,hu'⟩
  · apply hV (t^k) ((show V ≤ t by omega).trans (le_self_pow₀ ht' hk.ne')) u hu
    -- 把 Bu 控制在 t^(n+1) 以下，利用 n+1 ≤ kr 回到旧带。
    have hw' : (B:ℝ)*u ≤ (t:ℝ)^(n+1) := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hub (by positivity : (0:ℝ) ≤ B)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂.le (by positivity))
    rw [← pow_mul]
    exact (show B*u ≤ t^(n+1) by exact_mod_cast hw').trans (pow_le_pow_right₀ ht' hl)
  · rw [abs_of_pos (by positivity : 0 < (t:ℝ)⁻¹)]
    exact (inv_lt_comm₀ tp' hd).mpr h₃

/-- 子格非负性推出每个内层面的横向多项式在正半轴上处处非负。 -/
theorem Panel.positive_face (h : Panel P S r R) (hn : 0 < n) (hk : 0 < k)
    (hl : n < k*r) (hi : TopLayer P n k M) : PositiveFace P n k M := by
  intro x hx
  have el : rescale P n k M 0 0 0 x 1 = (asReal (face P n k M 0)).eval x :=
    hi.horizontal 0 x
  rw [← el]
  by_contra! neg
  -- 若面值为负，先取一个保持严格负号的小邻域。
  obtain ⟨δ,hd,hδ⟩ := rescale_box P n k M 0 0 x 1 (neg_pos.mpr neg)
  obtain ⟨m,hp⟩ := h.packed
  -- 在同一邻域中取满足子格及区域条件的实际整数点。
  obtain ⟨t,u,ht,hin,hg,h₁,h₂⟩ := h.wedge.sample hp.pos hn hk hl hx hd
  have hsmall := (abs_lt.mp (hδ _ _ 1 h₁ h₂ (by simpa using hd))).2
  have hs : rescale P n k M 0 0 (t:ℝ)⁻¹ ((u:ℝ)/(t:ℝ)^n) 1 < 0 := by linarith
  -- 缩放只乘以正数，故在该点得到负值，违反子格非负性。
  have eq := hi.scale 0 0 (t:ℝ) ((u:ℝ)/(t:ℝ)^n) 1 (by positivity)
  rw [Nat.mul_zero,Nat.mul_zero,zero_add,pow_zero,one_mul,
    mul_div_cancel₀ _ (by positivity),mul_one,Function.iterate_zero_apply,
    Function.iterate_zero_apply,← Int.cast_pow] at eq
  have hreal := real_value_pair P (u,t^k)
  have hnn : 0 ≤ (value P (u,t^k):ℝ) := by exact_mod_cast hp.nn _ hin hg
  rw [← hreal] at hnn
  exact (mul_neg_of_pos_of_neg (pow_pos (by positivity : (0:ℝ) < t) M) hs).not_ge
    (eq ▸ hnn)

/-- 正半轴上非负的非零面多项式，其正根是一阶导数也为零的至少二重根。 -/
theorem PositiveFace.double (h : PositiveFace P n k M) (hi : TopLayer P n k M)
    (hn : 0 < n) (hk : 0 < k) (ha : 0 < a)
    (hr : (asReal (face P n k M 0)).IsRoot a) :
    2 ≤ (asReal (face P n k M 0)).rootMultiplicity a := by
  let p := asReal (face P n k M 0)
  have hp := asReal_ne ((face_nonzero hn hk 0).mpr hi.1)
  -- 正根处的值为零，邻域内仍在正半轴上，故这是局部极小值。
  have hmin : IsLocalMin (fun x => p.eval x) a := by
    filter_upwards [lt_mem_nhds ha] with b hb
    change p.eval a ≤ p.eval b
    exact (show p.eval a = 0 from hr).trans_le (h b hb)
  -- 极小点的一阶导数为零，结合函数值为零给出重数下界。
  have hder : p.derivative.eval a = 0 := hmin.hasDerivAt_eq_zero (p.hasDerivAt a)
  apply (one_lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).mpr
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact hr
  · exact hder

end Conjectures.Goldbach.SectorPacking.Newton
