import Conjectures.Tfc.Tf052.Prior45SignPair
noncomputable section
namespace TF45
open N11 Spectral079.Gal MeasureTheory TfcTf000
variable {N : ℕ} {T : N11.Op N} {a b c : ℝ} {w : ℝ → ℝ}

private theorem scaleActs (hw : Wt N a w) (ht : Acts a w T) (hc : 0<c) :
    Wt N a (fun r => c*w r) ∧ Acts a (fun r => c*w r) (c • T) := by
  obtain ⟨p,hp,hpa,hpw⟩ := hw.lp
  refine ⟨⟨hw.dim,hw.ap,hw.alt,fun r hr => mul_pos hc (hw.pos r hr),
    fun _ hx _ hy h => mul_lt_mul_of_pos_left (hw.anti hx hy h) hc,
    continuousOn_const.mul hw.cont,p,hp,hpa,hpw.const_mul c⟩,?_,ht.cp.smul c,?_⟩
  · intro x y
    change inner ℝ (c • T x) y = inner ℝ x (c • T y)
    exact (real_inner_smul_left _ _ _).trans ((congrArg (c* ·) (ht.sym x y)).trans (real_inner_smul_right _ _ _).symm)
  intro f
  filter_upwards [ht.act f,N11.lps c (T f).val] with x hx he
  change ((c • (T f).val : Lp ℝ 2 (volume : Measure (X N))) x) = _
  rw [he,Pi.smul_apply,smul_eq_mul,hx]
  simp_rw [Real.sqrt_mul hc.le]
  simp_rw [show ∀ k v u:ℝ, k*(Real.sqrt c*v)*u=Real.sqrt c*(k*v*u) from fun k v u => by ring]
  rw [integral_const_mul]
  linear_combination - (Real.sqrt (w ‖x‖) * (∫ y : X N, rieszKernel N a (x-y) *
    Real.sqrt (w ‖y‖)*f.val y)) * Real.sq_sqrt hc.le

theorem second (hw : Wt N a w) (ht : Acts a w T) (hc : 0<c)
    (test : ∀ u:N11.H N, ∃ x:N11.H N, x≠0 ∧ inner ℝ u x=0 ∧ c*‖x‖^2 ≤ inner ℝ x (T x))
    (low : ∃ u:N11.H N, ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2)
    (top : ∃ x,b*‖x‖^2 < inner ℝ x (T x)) :
    ∃ l : ℝ, c≤l ∧ l≤b ∧ N11.Neg (l⁻¹ • T) ∧ ∃ x, ‖x‖=1 ∧ T x=l • x ∧ N11.One x := by
  obtain ⟨l,cl,lb,hn,y,hy,hy'⟩ := sandwich ht.sym ht.cp hc test low top
  have lp := hc.trans_le cl
  obtain ⟨ww,wt⟩ := scaleActs hw ht (inv_pos.mpr lp)
  have yy : (l⁻¹ • T) y=y := by
    change l⁻¹ • T y=y
    rw [hy,inv_smul_smul₀ lp.ne']
  obtain ⟨x,hx,hx',ho⟩ := N11.sign ww wt hn (N11.shift hw.dim hw.ap hw.alt) ⟨y, yy, hy'⟩
  have xe : T x=l • x := by
    change l⁻¹ • T x = x at hx
    exact (smul_inv_smul₀ lp.ne' (T x)).symm.trans (congrArg (l • ·) hx)
  have xp := norm_pos_iff.mpr hx'
  refine ⟨l,cl,lb,hn,‖x‖⁻¹ • x,?_,?_,N11.scaleOne (inv_pos.mpr xp) ho⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr xp.le),inv_mul_cancel₀ xp.ne']
  rw [map_smul,xe,smul_comm]
end TF45
