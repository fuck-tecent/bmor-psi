import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# 例外曲线外的幂次节省

固定非零整系数多项式 H，删去它的零点。对剩下各点，只计绝对值至多 N 的函数值，
同值的不同点分别计数。用任意有限子集表述上界可直接作单射换元，也涵盖无界区域。
本文件证明该上界在取子集、有限合并和换元时保持，并将它与线性下界比较。
-/

namespace Conjectures.Goldbach.SectorPacking

open Filter MvPolynomial

/-- 在区域 S 上，存在固定的非零例外多项式及正数 δ、C，使上述点数至多为 C·N^(1−δ)。 -/
def OffSparse (F : MvPolynomial (Fin 2) ℤ) (S : Set (ℤ × ℤ)) : Prop :=
  ∃ (H : MvPolynomial (Fin 2) ℤ) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ 0 < C ∧
    ∀ N : ℕ, 0 < N → ∀ T : Finset (ℤ × ℤ),
      (∀ z ∈ T, z ∈ S ∧ eval ![z.1,z.2] H ≠ 0 ∧ |(eval ![z.1,z.2] F : ℝ)| ≤ (N : ℝ)) →
        (T.card : ℝ) ≤ C * (N : ℝ) ^ (1 - δ)

namespace OffSparse

variable {F G : MvPolynomial (Fin 2) ℤ} {S U : Set (ℤ × ℤ)}

/-- 对子集沿用同一个例外多项式和同一组常数。 -/
theorem mono (h : OffSparse F S) (le : U ⊆ S) : OffSparse F U := by
  obtain ⟨H,δ,C,hH,hδ,hC,h⟩ := h
  refine ⟨H,δ,C,hH,hδ,hC,fun n hn T ht => h n hn T ?_⟩
  exact fun z hz => ⟨le (ht z hz).1, (ht z hz).2⟩

/-- 两个区域取并时，例外多项式相乘，节省指数取较小者，常数相加。 -/
theorem union (h : OffSparse F S) (g : OffSparse F U) : OffSparse F (S ∪ U) := by
  classical
  obtain ⟨H,d,C,hH,hd,hC,h⟩ := h
  obtain ⟨K,e,D,hK,he,hD,g⟩ := g
  -- 在乘积不为零的点上，两条原估计都可使用。
  refine ⟨H*K, min d e, C+D, mul_ne_zero hH hK, lt_min hd he, add_pos hC hD, ?_⟩
  intro n hn T ht
  -- 按是否属于第一个区域分成互不相交的两组。
  have h₁ := h n hn (T.filter (· ∈ S)) (by
    intro z hz
    obtain ⟨htz,hs⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,nz,hf⟩ := ht z htz
    rw [eval_mul] at nz
    exact ⟨hs,left_ne_zero_of_mul nz,hf⟩)
  have h₂ := g n hn (T.filter (· ∉ S)) (by
    intro z hz
    obtain ⟨htz,hs⟩ := Finset.mem_filter.mp hz
    obtain ⟨hu,nz,hf⟩ := ht z htz
    rw [eval_mul] at nz
    exact ⟨hu.resolve_left hs,right_ne_zero_of_mul nz,hf⟩)
  -- 由 N ≥ 1，减小节省指数只会放宽上界。
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← Finset.card_filter_add_card_filter_not (s := T) (· ∈ S), Nat.cast_add, add_mul]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hnr (sub_le_sub_left (min_le_left d e) 1)) hC.le))
    (h₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hnr (sub_le_sub_left (min_le_right d e) 1)) hD.le))

/-- 若整个区域都在一条非零多项式的零集上，删去该零集后计数为零。 -/
theorem curve (G : MvPolynomial (Fin 2) ℤ) (hG : G ≠ 0)
    (h : ∀ z ∈ S, eval ![z.1,z.2] G = 0) : OffSparse F S := by
  refine ⟨G,1,1,hG,one_pos,one_pos,?_⟩
  intro n hn T ht
  have empty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun z hz => (ht z hz).2.1 (h z (ht z hz).1))
  rw [empty, Finset.card_empty, Nat.cast_zero]
  positivity

/-- 单射换元把点送入已有上界的区域。函数值至多放大固定整倍数，例外曲线用非零拉回控制。 -/
theorem transfer (h : OffSparse G U) (f : ℤ × ℤ → ℤ × ℤ)
    (hinj : Function.Injective f) (hs : Set.MapsTo f S U)
    (A : ℕ) (ha : 0 < A)
    (hval : ∀ z ∈ S, |(eval ![(f z).1,(f z).2] G : ℝ)| ≤ A * |(eval ![z.1,z.2] F : ℝ)|)
    (pull : ∀ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 →
      ∃ K : MvPolynomial (Fin 2) ℤ, K ≠ 0 ∧ ∀ z, eval ![z.1,z.2] K = eval ![(f z).1,(f z).2] H) :
    OffSparse F S := by
  classical
  obtain ⟨H,d,C,hH,hd,hC,h⟩ := h
  -- 先把目标区域的例外多项式拉回原坐标。
  obtain ⟨K,hK,hpull⟩ := pull H hH
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  refine ⟨K,d,C*(A:ℝ)^(1-d),hK,hd,by positivity,?_⟩
  intro n hn T ht
  -- 在像集上用阈值 A·N 计数。
  have h₁ := h (A*n) (Nat.mul_pos ha hn) (T.image f) (by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨wS,hnz,hwf⟩ := ht w hw
    rw [hpull] at hnz
    rw [Nat.cast_mul]
    exact ⟨hs wS,hnz,(hval w wS).trans (mul_le_mul_of_nonneg_left hwf ha'.le)⟩)
  -- 单射保持基数，放大阈值只改变常数。
  rw [Finset.card_image_of_injective T hinj,Nat.cast_mul,
    Real.mul_rpow ha'.le (Nat.cast_nonneg n),← mul_assoc] at h₁
  exact h₁

/-- 若每条候选例外曲线外仍频繁出现线性多个不同点，则不可能有正的幂次节省。 -/
theorem not_dense (h : OffSparse F S)
    (dense : ∀ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 →
      ∃ C₀ : ℕ, 0 < C₀ ∧ ∃ᶠ N : ℕ in atTop, ∃ T : Finset (ℤ × ℤ), 0 < N ∧
        (∀ z ∈ T, z ∈ S ∧ eval ![z.1,z.2] H ≠ 0 ∧ |(eval ![z.1,z.2] F : ℝ)| ≤ (N : ℝ)) ∧
        N ≤ C₀ * T.card) : False := by
  obtain ⟨H,d,C,hH,hd,_,h⟩ := h
  obtain ⟨C₀,_,hfreq⟩ := dense H hH
  -- 从给出线性下界的无穷多个 N 中挑出 N^δ 已超过两常数之积的一个。
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^d) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,⟨T,hn,hT,hcard⟩,hm⟩ := (hfreq.and_eventually (ht.eventually
    (eventually_gt_atTop ((C₀ : ℝ) * C)))).exists
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (n : ℝ) ≤ C₀ * (T.card : ℝ) := by exact_mod_cast hcard
  -- 把上下界同时乘到同一尺度，得到严格矛盾。
  have upper := hc.trans (mul_le_mul_of_nonneg_left (h n hn T hT) (Nat.cast_nonneg C₀))
  have contra := mul_lt_mul_of_pos_right hm (Real.rpow_pos_of_pos hp (1-d))
  change (C₀:ℝ) * C * (n:ℝ)^(1-d) < (n:ℝ)^d * (n:ℝ)^(1-d) at contra
  rw [← Real.rpow_add hp, show d+(1-d)=1 by ring, Real.rpow_one,mul_assoc] at contra
  exact (not_lt_of_ge upper) contra

end OffSparse
end Conjectures.Goldbach.SectorPacking
