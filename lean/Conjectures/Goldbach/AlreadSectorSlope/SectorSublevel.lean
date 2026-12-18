import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort

/-!
# 一元多项式的次水平集计数

若整个区间上的 k 阶导数绝对值至少为 L>0，则其中满足 |g|≤N 的整数点至多
为常数倍的 1+(N/L)^(1/k)。证明只需拉格朗日中值定理。
先从升序整数点中每隔 d 个取一个，得到 2^k 个间距至少 d 的点。
对相邻两半递归使用中值定理，得到一点满足 |g^(k)|·d^k≤2^k N。
最终取 d 为严格大于 2(N/L)^(1/k) 的最小整数即可。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open Polynomial

/-- 从升序整数点中按秩间隔 d 取样，取出的相邻点数值至少相差 d。 -/
theorem spaced_integer_samples (T : Finset ℤ) (d M : ℕ) (hd : 0 < d)
    (hT : M*d ≤ T.card) :
    ∃ u : ℕ → ℤ, (∀ i < M, u i ∈ T) ∧ ∀ i : ℕ, i+1 < M → (d:ℤ) ≤ u (i+1) - u i := by
  -- 用保序枚举得到全部格点。枚举函数只在前 card 个编号上使用。
  let e := T.orderEmbOfFin rfl
  let z := fun i : ℕ => if hi : i < T.card then e ⟨i,hi⟩ else 0
  have hz (i : ℕ) (hi : i < T.card) : z i ∈ T := by
    simp only [z,hi,↓reduceDIte]
    exact T.orderEmbOfFin_mem _ _
  -- 相邻的不同整数至少相差一，迭代即得到间隔 d 的版本。
  have hstep (i : ℕ) (hi : i+1 < T.card) : z i < z (i+1) := by
    simp only [z,hi,show i < T.card by omega,↓reduceDIte]
    exact e.strictMono (show (⟨i,by omega⟩ : Fin T.card) < ⟨i+1,hi⟩ from Nat.lt_succ_self i)
  have hinc (i k : ℕ) (h : i+k < T.card) : z i + (k:ℤ) ≤ z (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ := hstep (i+k) (by omega)
      rw [← Nat.add_assoc]
      omega
  -- 抽取编号 0,d,2d,… 的点，所需最后一个编号严格小于点集大小。
  have hb (i : ℕ) (hi : i < M) : i*d < T.card := (Nat.mul_lt_mul_of_pos_right hi hd).trans_le hT
  refine ⟨fun i => z (i*d),fun i hi => hz _ (hb i hi),?_⟩
  intro i hi
  dsimp only
  rw [Nat.succ_mul,le_sub_iff_add_le,add_comm]
  exact hinc _ _ (by rw [← Nat.succ_mul]; exact hb _ hi)

/-- 两点的距离至少为 D，且各自的函数绝对值乘以 A 至多为 B。
两点之间存在一点使导数绝对值乘以 A·D 至多为 2B。 -/
theorem weighted_secant (g : ℝ[X]) (x y D A B : ℝ) (hD : 0 < D) (hA : 0 ≤ A)
    (hsep : D ≤ y-x) (hx : |g.eval x| * A ≤ B) (hy : |g.eval y| * A ≤ B) :
    ∃ z ∈ Set.Ioo x y, |(derivative g).eval z| * (A*D) ≤ B*2 := by
  have hpos : 0 < y-x := hD.trans_le hsep
  -- 先对 g 应用中值定理，再把分母 y−x 消去。
  obtain ⟨z,hz,hs⟩ := exists_hasDerivAt_eq_slope (fun t => g.eval t)
    (fun t => (derivative g).eval t) (sub_pos.mp hpos)
    (fun t _ => (g.hasDerivAt t).continuousAt.continuousWithinAt) (fun t _ => g.hasDerivAt t)
  refine ⟨z,hz,?_⟩
  -- 端点函数值已有同一权重的控制，乘回间距即可相加。
  calc
    _ ≤ |(derivative g).eval z| * (A*(y-x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsep hA) (abs_nonneg _)
    _ = |g.eval y - g.eval x| * A := by
      rw [hs,abs_div,abs_of_pos hpos,mul_comm A,← mul_assoc,div_mul_cancel₀ _ hpos.ne']
    _ ≤ (|g.eval y| + |g.eval x|)*A := mul_le_mul_of_nonneg_right (abs_sub _ _) hA
    _ ≤ B*2 := by rw [add_mul]; linarith

/-- 对 2^k 个间距至少为 D 的小值点反复作差。
每一步把点列分为等长的两半，再在两个中值点之间取一次导数。 -/
theorem iterated_secants (g : ℝ[X]) (D N : ℝ) (hD : 0 < D) (M : ℕ) (u : ℕ → ℝ)
    (hgap : ∀ i : ℕ, i+1 < M → D ≤ u (i+1)-u i)
    (hval : ∀ i < M, |g.eval (u i)| ≤ N) (k i : ℕ) (hi : i+2^k ≤ M) :
    ∃ z ∈ Set.Icc (u i) (u (i+2^k-1)), |((derivative^[k]) g).eval z| * D^k ≤ (2:ℝ)^k*N := by
  induction k generalizing i with
  | zero =>
    have hi' : i < M := by simpa using hi
    refine ⟨u i,by simp,?_⟩
    simpa using hval i hi'
  | succ k ih =>
    -- 将连续的 2^(k+1) 个样本等分为两段，在每段各取一个 k 阶中值点。
    rw [pow_succ] at hi
    have hk : 0 < (2:ℕ)^k := pow_pos (by decide) _
    obtain ⟨x,hx,hx'⟩ := ih i (by omega)
    obtain ⟨y,hy,hy'⟩ := ih (i+2^k) (by omega)
    -- 两个中值点之间的距离至少为左右两半之间的间距。
    have hmid := hgap (i+2^k-1) (by omega)
    rw [show i+2^k-1+1 = i+2^k by omega] at hmid
    have hsep : D ≤ y - x := hmid.trans (sub_le_sub hy.1 hx.2)
    -- 把 k 阶导数作为新函数，保留旧权重 D^k，再用一次中值定理。
    obtain ⟨z,hz,hz'⟩ := weighted_secant ((derivative^[k]) g) x y D _ _ hD
      (pow_nonneg hD.le k) hsep hx' hy'
    refine ⟨z,⟨hx.1.trans hz.1.le,?_⟩,?_⟩
    · rw [pow_succ,show i+2^k*2-1 = i+2^k+2^k-1 by omega]
      exact hz.2.le.trans hy.2
    · rw [Function.iterate_succ_apply',pow_succ,pow_succ,mul_right_comm ((2:ℝ)^k)]
      exact hz'

/-- 当间隔 d 比 2(N/L)^(1/k) 大时，无法选出 2^k 个间距至少 d 的小值点。 -/
theorem sublevel_spacing (k : ℕ) (hk : 0 < k) (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ)
    (hL : 0 < L) (hN : 0 ≤ N)
    (hT : ∀ t ∈ T, (t:ℝ) ∈ Set.Icc a b ∧ |g.eval (t:ℝ)| ≤ N)
    (hg : ∀ x ∈ Set.Icc a b, L ≤ |((derivative^[k]) g).eval x|)
    (d : ℕ) (hd : 2*(N/L)^(1/(k:ℝ)) < (d:ℝ)) : T.card < (2:ℕ)^k*d := by
  have hpow : 0 ≤ (N/L)^(1/(k:ℝ)) := Real.rpow_nonneg (div_nonneg hN hL.le) _
  have hd' : 0 < (d:ℝ) := lt_of_le_of_lt (mul_nonneg (by norm_num) hpow) hd
  by_contra! h
  -- 若格点数达到 2^k·d，就能从中抽出 2^k 个两两相邻间距至少为 d 的点。
  obtain ⟨u,hu,hgap⟩ := spaced_integer_samples T d (2^k) (by exact_mod_cast hd') h
  -- 中值点仍在原区间，因此 k 阶导数下界适用于它。
  obtain ⟨z,hz,hz'⟩ := iterated_secants g (d:ℝ) N hd' (2^k) (fun i => (u i:ℝ))
    (fun i hi => by exact_mod_cast hgap i hi) (fun i hi => (hT _ (hu i hi)).2) k 0 (by simp)
  have hpos : 0 < (2:ℕ)^k := pow_pos (by decide) _
  have hzmem : z ∈ Set.Icc a b :=
    ⟨(hT _ (hu 0 hpos)).1.1.trans hz.1,hz.2.trans (hT _ (hu _ (by omega))).1.2⟩
  have hle : L*(d:ℝ)^k ≤ (2:ℝ)^k*N :=
    (mul_le_mul_of_nonneg_right (hg z hzmem) (pow_nonneg hd'.le _)).trans hz'
  -- 严格放大 d 的 k 次幂后，得到与上述估计相反的严格不等式。
  have hlt := pow_lt_pow_left₀ hd (mul_nonneg (by norm_num) hpow) hk.ne'
  rw [mul_pow,one_div,Real.rpow_inv_natCast_pow (div_nonneg hN hL.le) hk.ne'] at hlt
  have hlt' := mul_lt_mul_of_pos_left hlt hL
  rw [mul_left_comm, mul_div_cancel₀ _ hL.ne'] at hlt'
  exact hle.not_gt hlt'

/-- 一元实多项式的整数小值点数界。显式常数 2^(k+1) 仅依赖导数阶数。 -/
theorem sublevel_count (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ T, (t:ℝ) ∈ Set.Icc a b ∧ |g.eval (t:ℝ)| ≤ N) →
      (∀ x ∈ Set.Icc a b, L ≤ |((derivative^[k]) g).eval x|) →
      (T.card:ℝ) ≤ C*(1+(N/L)^(1/(k:ℝ))) := by
  refine ⟨2^(k+1),by positivity,?_⟩
  intro g a b L N T hL hN hT hg
  let R := (N/L)^(1/(k:ℝ))
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hN hL.le) _
  -- d 取严格超过目标间隔的最小正整数，也涵盖 N=0 的情形。
  let d := ⌊2*R⌋₊+1
  have hd : 2*R < (d:ℝ) := by
    rw [show d = ⌊2*R⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hd' : (d:ℝ) ≤ 2*(1+R) := by
    rw [show d = ⌊2*R⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*R by positivity)]
  -- 代入刚才选定的整数 d，利用它与目标尺度的上界关系消掉取整。
  have ht := sublevel_spacing k hk g a b L N T hL hN hT hg d hd
  have ht' : (T.card:ℝ) ≤ (2:ℝ)^k*(d:ℝ) := by exact_mod_cast ht.le
  rw [pow_succ,mul_assoc]
  exact ht'.trans (mul_le_mul_of_nonneg_left hd' (by positivity))

end Conjectures.Goldbach.SectorPacking.Newton
