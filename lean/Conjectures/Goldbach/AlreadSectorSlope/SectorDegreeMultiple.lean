import Conjectures.Goldbach.AlreadSectorSlope.SectorScaledFace
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational

/-!
# 主面实根的代数次数与重数

把整系数多项式嵌入有理数域，再扩张到实数域。
每次从原多项式除去该实根的最小多项式时，总次数恰减少其代数次数，
而指定根的重数至多减少一，因为特征零域上的不可约多项式可分。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

/-- 重数至少为 m 的代数实根，要求有理系数多项式至少有 m 倍代数次数。 -/
theorem rational_degree_multiple {a : ℝ} (ha : IsAlgebraic ℚ a) (m : ℕ)
    (p : ℚ[X]) (hp : p ≠ 0) (hm : m ≤ (p.map (algebraMap ℚ ℝ)).rootMultiplicity a) :
    (minpoly ℚ a).natDegree * m ≤ p.natDegree := by
  -- 归纳参数是需要从 p 中除去的最小多项式因子个数，商多项式允许变化。
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    -- 正重数确保 a 是根，因此最小多项式整除 p。
    have hr := (rootMultiplicity_pos' (p := p.map (algebraMap ℚ ℝ)) (x := a)).mp
      (Nat.succ_pos m |>.trans_le hm)
    have he : aeval a p = 0 := by rw [← eval_map_algebraMap]; exact hr.2
    obtain ⟨q,hq⟩ := minpoly.dvd ℚ a he
    have hn : q ≠ 0 := by
      intro hz
      exact hp (by rw [hq,hz,mul_zero])
    -- 最小多项式的实系数像可分，故其指定根的重数不超过一。
    have hsep := PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral)
    have hle := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) a
    have hprod := hr.1
    rw [hq,Polynomial.map_mul] at hm hprod
    rw [rootMultiplicity_mul hprod] at hm
    have hstep := ih q hn (by omega)
    rw [hq,natDegree_mul (minpoly.ne_zero ha.isIntegral) hn,Nat.mul_succ]
    omega

/-- 整系数多项式的实根是代数数，且代数次数与重数的乘积不超过原次数。 -/
theorem degree_multiple {p : ℤ[X]} {a : ℝ} (hp : p ≠ 0) (hr : (asReal p).IsRoot a) :
    IsAlgebraic ℚ a ∧ (minpoly ℚ a).natDegree * (asReal p).rootMultiplicity a ≤ p.natDegree := by
  -- 把原多项式嵌入有理数域，保留其次数与非零性。复合嵌入后仍是同一个实多项式。
  let f := Int.castRingHom ℚ
  have hf : Function.Injective f := Int.cast_injective
  have hq : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
  have he : (p.map f).map (algebraMap ℚ ℝ) = asReal p := by
    rw [Polynomial.map_map,asReal]
    exact congrArg (fun g : ℤ →+* ℝ => p.map g) (Subsingleton.elim _ _)
  have ha : IsAlgebraic ℚ a := ⟨p.map f,hq,by rw [← eval_map_algebraMap,he]; exact hr⟩
  refine ⟨ha,?_⟩
  have h := rational_degree_multiple ha _ (p.map f) hq le_rfl
  rwa [he,natDegree_map_eq_of_injective hf] at h

/-- 无理代数数不属于有理数的像，因此最小多项式的次数至少为二。 -/
theorem degree_irr {a : ℝ} (ha : Irrational a) (halg : IsAlgebraic ℚ a) :
    2 ≤ (minpoly ℚ a).natDegree := by
  apply (minpoly.two_le_natDegree_iff halg.isIntegral).mpr
  rintro ⟨q,hq⟩
  exact ha.ne_rat q (by simpa using hq.symm)

end Conjectures.Goldbach.SectorPacking.Newton
