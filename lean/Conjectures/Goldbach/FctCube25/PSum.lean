import Conjectures.Goldbach.FctCube25.PCredit
import Conjectures.Goldbach.FctCube25.PCover

/-!
# P 图八项的局部求和

在每个素数处，将四个二次分支各自的正负两项相加。两项的公共赋值
相同，因此分支下界中的双份修正恰好支付这两项。四根乘积给出三倍
立方底数赋值，再乘分支系数 4/5 并除以八，得到总收益中的 3/10。
-/

noncomputable section

namespace CubeTwentyFive.Price

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-- 八项平均以后的净收益，只在整除 6y 的素数处可能非零。 -/
def gain (y : ℤ) (p : Nat.Primes) : ℝ :=
  3/10 * y.natAbs.factorization p.val - 2 * (if p.val = 2 then 1 else 0)
    - (8/3) * (if p.val = 3 then 1 else 0)

/-- 将各有限位置的净收益加权求和，精确保留二进与三进损失。 -/
theorem sum_gain (y : ℤ) :
    HasPrimeSum (gain y) (3*Real.log y.natAbs/10 - 2*Real.log 2 - (8/3)*Real.log 3) := by
  rw [show 3*Real.log y.natAbs/10 = 3/10 * Real.log y.natAbs by ring]
  exact (((HasPrimeSum.factorization y.natAbs).const_mul (3/10)).sub
    (HasPrimeSum.two.const_mul 2)).sub (HasPrimeSum.three.const_mul (8/3))

/-- 公共赋值上界只在二进位置有贡献。 -/
theorem sum_fee : HasPrimeSum fee (Real.log 2 / 2) := by
  refine (HasPrimeSum.two.div_const 2).congr ?_
  intro p
  unfold fee
  split <;> norm_num

/-- 按每项的损失重写平均收益，便于与四根求和下界对齐。 -/
private lemma gain_eight (y : ℤ) (p : Nat.Primes) :
    Fintype.card (Fin 4 × Bool) * gain y p =
      4/5 * (3 * (y.natAbs.factorization p.val : ℝ)) - 4 * loss p := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, gain, loss]
  by_cases h₂ : p.val = 2
  · norm_num [h₂]
    ring
  · by_cases h₃ : p.val = 3
    · norm_num [h₃]
      ring
    · norm_num [h₂, h₃]
      ring

namespace Cover

variable {x y z : ℤ} (r : Cover y z)

/-- 以布尔坐标区分每对相反的平方根。 -/
def aa (i : Fin 4 × Bool) : Qbar := if i.2 then r.a i.1 else -(r.a i.1)

/-- 两个符号使用同一分母。 -/
def bb (i : Fin 4 × Bool) : Qbar := r.b i.1

/-- 在四次多项式的分裂式中取一，再把乘积公式映入给定完备域的代数闭包。 -/
private lemma product_one (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    (∏ i, (1 - (σ (r.a i) / σ (r.b i))^2)) =
      64 * (y : PadicAlgCl p.val)^3 / (z : PadicAlgCl p.val)^25 := by
  have he := congrArg σ (r.split 1)
  simpa only [sub_self, zero_mul, zero_add, one_pow, mul_one, ratio, map_prod, map_sub,
    map_one, map_pow, map_div₀, map_mul, map_intCast, map_ofNat] using he

/-- 坐标同时在一个分母下比较，因此只改变分子符号不会改变公共赋值。 -/
private lemma pad_neg {p : Nat.Primes} (a b : PadicAlgCl p.val) :
    Shape.hex.padMin (-a) b = Shape.hex.padMin a b := by
  simp only [Shape.padMin, padVal, norm_neg]

/-- 将一对相反平方根的局部结论组装为循环谱不等式要求的八项局部证书。 -/
theorem atFinite (h : Core x y z)
    (hl : ∀ (p : Nat.Primes) (a b : PadicAlgCl p.val), b ≠ 0 →
      a^6*b^2 = (z : PadicAlgCl p.val)^25 →
      (a^2-b^2)*(a^2-9*b^2)^3 = -64*(y : PadicAlgCl p.val)^3 → PairBound y p a b) :
    ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : Fin 4 × Bool → ℝ,
        (∀ i, Shape.hex.Local p 4 (σ (r.aa i) / σ (r.bb i)) (d i) ∧
          Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i)) ≤ fee p) ∧
        Fintype.card (Fin 4 × Bool) * gain y p ≤
          ∑ i, (d i + Shape.hex.padMin (σ (r.aa i)) (σ (r.bb i))) := by
  intro p σ
  let a : Fin 4 → PadicAlgCl p.val := fun i => σ (r.a i)
  let b : Fin 4 → PadicAlgCl p.val := fun i => σ (r.b i)

  -- 分别选择每个分支的两个收益，保留与公共赋值的联合下界。
  have pairs (i : Fin 4) : PairBound y p (a i) (b i) := by
    apply hl p
    · exact (map_ne_zero_iff σ σ.injective).mpr (r.nb i)
    · simpa only [a, b, map_mul, map_pow, map_intCast] using congrArg σ (r.scale i)
    · simpa only [a, b, map_mul, map_pow, map_intCast, map_sub, map_neg, map_ofNat] using
        congrArg σ (r.scaled h i)
  unfold PairBound at pairs
  choose d e hd he hf hg using pairs
  let D : Fin 4 × Bool → ℝ := fun i => if i.2 then d i.1 else e i.1
  refine ⟨D, ?_, ?_⟩
  · rintro ⟨i, u⟩
    cases u
    · simp only [aa, bb, D, Bool.false_eq_true, ↓reduceIte, map_neg]
      exact ⟨he i, (pad_neg (p := p) (a i) (b i)).trans_le (hf i)⟩
    · exact ⟨hd i, hf i⟩

  -- 乘积公式把四根总收益改写为立方底数的赋值，随后把每一对拆成两项。
  have hcredit := sum_credit h p (fun i => a i / b i) (r.product_one p σ)
  calc
    _ = 4/5 * (3 * (y.natAbs.factorization p.val : ℝ)) - 4 * loss p := gain_eight y p
    _ ≤ 4/5 * (∑ i, credit y p (a i / b i)) - 4 * loss p := by
      linarith only [hcredit]
    _ = ∑ i, (4/5 * credit y p (a i / b i) - loss p) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ ∑ i, (d i + e i + 2 * Shape.hex.padMin (a i) (b i)) :=
      Finset.sum_le_sum (fun i _ => hg i)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Fintype.sum_bool]
      simp only [D, aa, bb, Bool.false_eq_true, ↓reduceIte, map_neg, a, b, pad_neg (p := p)]
      ring

end Cover

end CubeTwentyFive.Price

end
