import Conjectures.Goldbach.AlreadSectorSlope.SectorNear
import Mathlib.NumberTheory.Real.Irrational

/-!
# 可消去有理方向的良基归纳

内层正根若在整数次或倒数次方向满足相应有理性，可用两侧换元降秩。
其余方向的局部估计与单层覆盖作为两个独立输入。按字典序归纳后，
只需证明不能用这些有理换元消去的方向估计。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {S : Set Pt} {r R n k M : ℕ} {a : ℝ}

/-- 正的非无理实数可以写为正整数分子除以正自然数分母。 -/
theorem rational_positive (ha : 0 < a) (hir : ¬ Irrational a) :
    ∃ (c : ℤ) (d : ℕ), 0 < c ∧ 0 < d ∧ a = (c:ℝ)/d := by
  obtain ⟨q,rfl⟩ := not_not.mp hir
  have hd : 0 < q.den := q.den_pos
  refine ⟨q.num,q.den,?_,hd,Rat.cast_def q⟩
  rw [Rat.cast_def] at ha
  have hp : (0:ℝ) < q.num := by
    have := (lt_div_iff₀ (show (0:ℝ) < q.den by positivity)).mp ha
    simpa using this
  exact_mod_cast hp

/-- 若内层面有根，则当前秩的第一分量为正，允许进行倒数幂次换元。 -/
theorem Panel.positive_rank (h : Panel P S r R) (hn : 0 < n) (hk : 0 < k)
    (hl : n < k*r) (hi : TopLayer P n k M) (hr : (asReal (face P n k M 0)).IsRoot a) :
    0 < (rank P r R).1 := by
  -- 根重数为正，故内层面的最高横指数为正。
  have nz := asReal_ne ((face_nonzero hn hk 0).mpr hi.1)
  have pos := ((rootMultiplicity_pos nz).mpr hr).trans_le (root_le nz a)
  rw [asReal_degree] at pos
  obtain ⟨e,he,em,_⟩ := face_max hn hk 0 hi.1
  obtain ⟨b,hb,bm,_⟩ := face_min h.pos one_pos 0 h.top.1
  change 0 < (face P r 1 R 0).natTrailingDegree
  rw [← em] at pos
  rw [← bm]
  exact pos.trans_le (horizontal_bound hl (hi.active he) (h.top.active hb))

/-- 所有低于当前指数的既约斜率，其每个正根方向都有局部上界。 -/
def Directions (P : Poly) (r : ℕ) : Prop :=
  ∀ n k M : ℕ, 0 < n → 0 < k → Nat.Coprime n k → n < k*r →
    TopLayer P n k M → ∀ a : ℝ, 0 < a → (asReal (face P n k M 0)).IsRoot a →
    Near P Set.univ ((n:ℝ)/k) a

/-- 只要求在不满足两种有理消去条件的方向上给出局部上界。 -/
def Remaining (P : Poly) (r : ℕ) : Prop :=
  ∀ n k M : ℕ, 0 < n → 0 < k → Nat.Coprime n k → n < k*r →
    TopLayer P n k M → ∀ a : ℝ, 0 < a → (asReal (face P n k M 0)).IsRoot a →
    (k = 1 → Irrational a) → (n = 1 → Irrational (a^k)) →
    Near P Set.univ ((n:ℝ)/k) a

/-- 把降秩后的扇带上界拉回，在剩余方向估计的帮助下覆盖全部正根。 -/
theorem Panel.directions (h : Panel P S r R) (nonrat : Remaining P r)
    (ih : ∀ (Q : Poly) (U : Set Pt) (s T : ℕ), Panel Q U s T →
      Earlier (rank Q s T) (rank P r R) → Thin Q s) : Directions P r := by
  intro n k M hn hk cp hl hi a ha hr
  -- 整数幂方向若根本身有理，直接在两侧作平移。
  by_cases rat : k = 1 ∧ ¬ Irrational a
  · obtain ⟨rfl,hir⟩ := rat
    obtain ⟨c,d,hc,hd,he⟩ := rational_positive ha hir
    rw [Nat.cast_one,div_one]
    rw [one_mul] at hl
    apply Near.integral hd hn he
    intro σ hs
    obtain ⟨Q,A,hA,eq,hq,less⟩ := h.integral hn hl hi hd hc hs
    exact (ih _ _ _ _ hq less).along _ (shear_chart hd c hs hn) hA eq
  -- 排除第一种情况后，k = 1 必然对应无理根。
  have irr : k = 1 → Irrational a := by
    intro e
    by_contra bad
    exact rat ⟨e,bad⟩
  -- 倒数幂方向若 a^k 有理，则其倒数也是可用的正有理平移中心。
  by_cases rat' : n = 1 ∧ ¬ Irrational (a^k)
  · obtain ⟨rfl,hir⟩ := rat'
    have hk' : 1 < k := by
      by_contra! bad
      have he : k = 1 := by omega
      exact hir (by rw [he,pow_one]; exact irr he)
    have invrat : ¬ Irrational (1/a^k) := by rwa [one_div,irrational_inv_iff]
    obtain ⟨c,d,hc,hd,he⟩ := rational_positive (by positivity) invrat
    rw [Nat.cast_one]
    apply Near.reciprocal hd hk ha he
    intro σ hs
    -- 此时旧秩的首项为正，倒数幂变换严格降秩。
    have hp := h.positive_rank one_pos hk hl hi hr
    obtain ⟨Q,A,hA,eq,hq,less⟩ := h.reciprocal hk' hi hp hd hc hs
    exact (ih _ _ _ _ hq less).along _ (reciprocal_chart hd c hs hk) hA eq
  -- 两种消去方式都不适用时，转入剩余方向估计。
  apply nonrat n k M hn hk cp hl hi a ha hr irr
  intro he
  by_contra bad
  exact rat' ⟨he,bad⟩

/-- 两个自然数的字典序关系良基。 -/
theorem earlier_wf : WellFounded Earlier := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- 固定秩而允许多项式、区域及权重变化，用良基归纳得到每个结点的扇带上界。 -/
theorem by_panels
    (cover : ∀ (P : Poly) (S : Set Pt) (r R : ℕ), Panel P S r R → Directions P r → Thin P r)
    (nonrat : ∀ (P : Poly) (S : Set Pt) (r R : ℕ), Panel P S r R → Remaining P r)
    (h : Panel P S r R) : Thin P r := by
  -- 归纳命题量化具有同一秩的全部结点，以容许换元后区域和多项式改变。
  let C := fun x => ∀ (Q : Poly) (U : Set Pt) (s T : ℕ), Panel Q U s T →
    rank Q s T = x → Thin Q s
  suffices ∀ x, C x from this _ _ _ _ _ h rfl
  intro x
  apply earlier_wf.induction x
  intro x ih Q U s T hq he
  -- 先应用单层覆盖，再把较小秩的完整结论交给方向归约。
  apply cover _ _ _ _ hq
  apply hq.directions (nonrat _ _ _ _ hq)
  intro Q' U' s' T' hq' hs
  exact ih _ (he ▸ hs) _ _ _ _ hq' rfl

end Conjectures.Goldbach.SectorPacking.Newton
