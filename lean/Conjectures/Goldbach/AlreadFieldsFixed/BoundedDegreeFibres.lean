import Conjectures.Goldbach.AlreadFieldsFixed.EvaluationInCoordinates
import Conjectures.Goldbach.AlreadFieldsFixed.EffectivePointCounts
import Conjectures.Goldbach.AlreadFieldsFixed.LocalizationAndWittSpan

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 估计有界次数条件下的纤维大小，并比较不同赋值的贡献。 -/

/- P.M46226 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
section
noncomputable section
namespace Arithmetic.One
open Arithmetic.V.SubIffFam Matrix
variable {σ L : Type} [Fintype σ] [DecidableEq σ] [Field L] {s s' r r' : ℕ}
/-- 由det_mul_column推出乘积恒等式。 -/
theorem leadEqCastLE {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) L) (t : ι → L) (τ : Fin n → ι)
    (i : Fin (n + 1)) :
    lead (of fun l c => t l * M l c) τ i = (∏ a : Fin i, t (τ (a.castLE i.is_le))) * lead M τ i :=
        det_mul_column _ _
namespace EtaleCoord
variable (κ : EtaleCoord σ s s' r) (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L)
/-- 按条件分段定义matrixAux_274。 -/
def matrixAux_274 (u : L) (l : σ ⊕ Fin r) : L := if κ.kind = 1 ∧ l = κ.i₀ then u else 1
/-- 用外延性验证乘积恒等式。 -/
theorem matrixEqPoly (u : L) {i : ℕ} (h : i ≤ s + r) : ∏ a : Fin i,
    κ.matrixAux_274 u (κ.τ (a.castLE h)) = u ^ κ.radial i := by
  rw [radial]
  split_ifs with hk
  · rw [Finset.prod_eq_single ⟨_, hk.2⟩ (fun a _ ha => ?_) (by simp), zpow_one]
    exacts [if_pos ⟨hk.1, κ.τ.apply_symm_apply _⟩,
      if_neg fun e : _ ∧ κ.τ _ = _ => ha (Fin.ext (congrArg Fin.val (κ.τ.eq_symm_apply.2 e.2) :))]
  · exact (Finset.prod_eq_one fun a _ => if_neg fun e => hk ⟨e.1, by
      rw [← e.2, Equiv.symm_apply_apply]; exact a.2⟩).trans (zpow_zero u).symm
/-- 改写后证明乘积恒等式。 -/
theorem leadEqPoly (u : L) (i : Fin (s + r + 1)) :
    lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i = u ^ κ.radial i * κ.mvPolyAux_31 z i := by
  rw [leadEqCastLE, matrixEqPoly, mvPolyAux_31]
/-- 改写后证明乘积恒等式。 -/
theorem matrixEqPoly_2 (u : L) (i : Fin (s + r)) (l : σ ⊕ Fin r) :
    adjugateEqPerm (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i l =
      u ^ κ.radial i * κ.matrixAux_274 u l * adjugateEqPerm (κ.fmA z) κ.τ i l := by
  rw [adjugateEqPerm, leadEqCastLE, ← κ.matrixEqPoly u i.2.le]
  refine congrArg (· * _) ((Fin.prod_univ_castSucc (n := i) _).trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun a _ => congrArg _
        (Function.update_of_ne (Fin.ne_of_val_ne a.2.ne) _ _)) ?_))
  exact congrArg _ (Function.update_self i l κ.τ)
/-- 用外延性验证乘积为一。 -/
theorem lastEqOne (w : AbsoluteValue L ℝ) (ε : Fin s ≃ σ) (he : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0) :
    w (κ.mvPolyAux_31 z (Fin.last _)) * w (∏ i, z.x (.inl i)) = 1 := by
  let col : Matrix (σ ⊕ Fin r) (Fin (s + r)) L :=
      of fun l => Fin.append (z.V l) fun j => if l = .inr j then 1 else 0
  let f : σ ⊕ Fin r → L := fun l => if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ else 1
  let τ₀ : Fin (s + r) ≃ σ ⊕ Fin r := finSumFinEquiv.symm.trans (ε.sumCongr (Equiv.refl _))
  have h₁ : κ.mvPolyAux_31 z (Fin.last _) = (of fun i c => f (κ.τ i) * col.submatrix κ.τ id i c).det :=
    det_eq_of_forall_row_eq_smul_add_const
        (fun i => if κ.kind = 1 ∧ κ.τ i ≠ κ.i₀ then -κ.e (κ.τ i) else 0) (κ.τ.symm κ.i₀)
      (by simp) fun i c => by
        change κ.fmA z (κ.τ i) c = _
        simp only [fmA, f, col, of_apply, submatrix_apply, Equiv.apply_symm_apply, ne_eq,
            not_true, and_false, if_false, id]
        split_ifs <;> ring
  have h₂ : col.submatrix κ.τ id = (col.submatrix τ₀ id).submatrix (κ.τ.trans τ₀.symm) id := by
    ext i c
    simp
  have h₃ : (col.submatrix τ₀ id).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (of fun b a => z.V (.inl (ε b)) a) 0 (of fun j a => z.V (.inr j) a) 1 := by
    ext (i | i) (j | j) <;> simp [col, τ₀, Matrix.one_apply]
  have h₄ : (∏ b, z.x (.inl (ε b))) * (of fun b a => z.V (.inl (ε b)) a).det = 1 := by
    rw [← det_mul_column, ← det_one (n := Fin s)]
    exact congrArg det (Matrix.ext fun b a => (hV a b).trans (by simp [Matrix.one_apply, eq_comm]))
  have h₅ : w (∏ i, f (κ.τ i)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [f]
    split_ifs with h
    exacts [he h.1, map_one w]
  rw [h₁, det_mul_column, h₂, det_permute, ← det_submatrix_equiv_self finSumFinEquiv, h₃,
      det_fromBlocks_zero₁₂, det_one,
    mul_one, map_mul, map_mul, h₅, one_mul, mul_assoc, ← map_mul, ← ε.prod_comp,
        mul_comm (det _), h₄]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (κ.τ.trans τ₀.symm)) with h | h <;> simp [h]
/-- 用外延性验证所需的c存在。 -/
theorem actEqY2 (h : κ.algMap z ≠ 0) (a : Fin r') : ∃ c : Fin s' → L,
    (∀ j, z.ν (κ.B j) a + ∑ k, z.A (κ.B j) k * c k = 0) ∧ ∀ l,
      lead (of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a))
          (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
        (Fin.last _) = κ.algMap z * (z.ν l a + ∑ k, z.A l k * c k) := by
  let M : Matrix (σ ⊕ Fin r) (Fin (s' + 1)) L :=
      of fun l' => Fin.snoc (α := fun _ => L) (z.A l') (z.ν l' a)
  have base : lead M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀) (Fin.last s').castSucc =
      κ.algMap z :=
    congrArg det (Matrix.ext fun i k : Fin s' => by
      change M (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B κ.i₀ i.castSucc) k.castSucc = _
      simp [M])
  obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 M _ _ (base ▸ h)
  have sum : ∀ l, ∑ k, M l k * c k = z.ν l a + ∑ k, z.A l k * c k.castSucc := fun l => by
    simp [M, Fin.sum_univ_castSucc, c₁, add_comm]
  refine ⟨fun k => c k.castSucc, fun j => ?_, fun l => ?_⟩
  · rw [← sum, ← c₃ j.castSucc (Fin.castSucc_lt_last j), Fin.snoc_castSucc]
  · rw [← sum, ← base, ← evalEq_15 M _ _ c₁ c₂ c₃ l, adjugateEqPerm, Fin.update_snoc_last]
    rfl
end EtaleCoord
/-- 分情形证明所需的τ存在。 -/
theorem valuationDistinct_5 (w : AbsoluteValue L ℝ) (infPlace : EtaleCoord σ s s' r)
    (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' L) (ε : Fin s ≃ σ)
    {u lam : L} (u0 : u ≠ 0) (hu : w u ≤ 1) (hl : w lam ≤ 1)
    (hV : ∀ a b, z.x (.inl (ε b)) * z.V (.inl (ε b)) a = if a = b then 1 else 0)
    (hw : if infPlace.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infPlace.kind = 1 → w (infPlace.e infPlace.i₀) = 1 ∧ ∀ l, w (infPlace.e l) ≤ 1)
    (hx : ∀ l, w (z.x l / 1 * u ^ (-infPlace.e l)) ≤ 1 ∧
      w (1 / z.x l * u ^ (infPlace.e l + if infPlace.kind = 2 then 1 else 0)) ≤ 1) (hB : infPlace.algMap z ≠ 0)
    (hν : ∀ a (c : Fin s' → L), (∀ j, z.ν (infPlace.B j) a + ∑ k, z.A (infPlace.B j) k * c k = 0) →
      ∀ l, w (lam * (z.ν l a + ∑ k, z.A l k * c k)) ≤ 1) :
    ∃ τ, let κ : EtaleCoord σ s s' r := {infPlace with τ := τ}
      (∀ i, κ.mvPolyAux_31 z i ≠ 0) ∧
      (∀ i, w ((κ.evalE2 z i).1 / (κ.evalE2 z i).2.1 * u ^ (κ.evalE2 z i).2.2.1 *
          lam ^ (κ.evalE2 z i).2.2.2) ≤ 1) ∧
      ∃ C : Matrix (Fin s) (Fin s) L, u ^ κ.radial s * κ.mvPolyAux_31 z ⟨s, by omega⟩ * C.det = 1 ∧ ∀ a,
          ∃ ρ : L,
        w (u * ρ) ≤ 1 ∧ (infPlace.kind ≠ 1 → ρ = 0) ∧ ∀ l, w (∑ b, C a b * z.V l b - ρ * infPlace.e l) ≤ 1 := by
  classical
  obtain ⟨τ, ne, hτ⟩ := aEqEmpty L _ w _ (of fun l c => infPlace.matrixAux_274 u l * infPlace.fmA z l c) infPlace.τ (by
    rw [EtaleCoord.leadEqPoly]
    exact mul_ne_zero (zpow_ne_zero _ u0) (w.ne_zero_iff.1 (left_ne_zero_of_mul_eq_one
      (infPlace.lastEqOne z w ε (fun h => (hk h).1) hV))))
  refine ⟨τ, ?_⟩
  intro κ
  change ∀ i, lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i ≠ 0 at ne
  have p0 : ∀ i, κ.mvPolyAux_31 z i ≠ 0 := fun i =>
      right_ne_zero_of_mul ((κ.leadEqPoly z u i).symm.trans_ne (ne i))
  have isHomogEqEval : ∀ (i : Fin (s + r)) l, w (u ^ κ.radial i * κ.matrixAux_274 u l * adjugateEqPerm (κ.fmA z) κ.τ i l /
      (u ^ κ.radial (i + 1) * κ.mvPolyAux_31 z i.succ)) ≤ 1 := fun i l => by
    rw [← EtaleCoord.matrixEqPoly_2, map_div₀]
    exact div_le_one_of_le₀ (((hτ i).1 l).trans_eq (congrArg w (κ.leadEqPoly z u i.succ)))
        (w.nonneg _)
  have z1A : w 0 ≤ 1 := by simp
  refine ⟨p0, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j)) <;>
      simp only [EtaleCoord.evalE2, zpow_zero, zpow_one, mul_one, div_self (one_ne_zero' L), one_mul,
          zero_div]
    · exact hu
    · exact (hx l).1
    · exact (hx l).2
    · exact z1A
    · split_ifs with h
      · have := isHomogEqEval (j.natAdd s) κ.i₀
        by_cases h' : (κ.τ.symm κ.i₀ : ℕ) < s + j
        · obtain ⟨c, c₁, c₂, c₃⟩ := sumEq_31 (κ.fmA z) κ.τ (j.natAdd s) (p0 _)
          have := c₃ _ h'
          rw [Equiv.apply_symm_apply] at this
          rwa [evalEq_15 _ _ _ c₁ c₂ c₃, this, mul_zero, zero_div, zero_mul]
        · rw [show κ.radial (j.natAdd s) = 0 from if_neg fun e => h' e.2, show κ.matrixAux_274 u κ.i₀ =
              u from if_pos ⟨h, rfl⟩] at this
          refine (congrArg w ?_).trans_le this
          rw [zpow_sub₀ u0, zpow_one, zpow_zero, one_mul, div_mul_div_comm, mul_comm,
              mul_comm (κ.mvPolyAux_31 _ _)]
          rfl
      · rwa [zero_div, zero_mul]
    · obtain ⟨c, c₁, c₂⟩ := κ.actEqY2 z hB a
      rw [c₂, mul_div_assoc, mul_div_cancel_left₀ _ (show κ.algMap z ≠ 0 from hB), mul_assoc, map_mul,
          mul_comm _ lam]
      refine mul_le_one₀ ?_ (w.nonneg _) (hν a c c₁ l)
      split_ifs with h
      exacts [(hk h).1.le, (map_one w).le]
    · split_ifs with h
      · rwa [zero_div, zero_mul]
      · refine (congrArg w ?_).trans_le (isHomogEqEval (j.natAdd s) l)
        rw [show κ.matrixAux_274 u l = 1 from if_neg h, zpow_sub₀ u0, mul_one, div_mul_div_comm,
            mul_comm, mul_comm (κ.mvPolyAux_31 _ _)]
        rfl
    · exact hl
    · obtain ⟨h₁, h₂⟩ := (hτ (j.natAdd s)).2 1 fun l => by
        simp only [of_apply, EtaleCoord.matrixAux_274, EtaleCoord.fmA, Fin.append_right]
        by_cases h : infPlace.kind = 1
        · have h₃ := (hk h).2 l
          by_cases e : l = infPlace.i₀ <;> by_cases e₁ : l = .inr j <;> by_cases e₂ : infPlace.i₀ =
              .inr j <;> simp_all
        · by_cases e₁ : l = .inr j <;> simp [h, e₁]
      erw [κ.leadEqPoly, κ.leadEqPoly] at h₁ h₂
      rw [zpow_sub₀ u0, div_mul_div_comm, mul_comm, mul_assoc, mul_comm (κ.mvPolyAux_31 _ _), map_div₀]
      refine div_le_one_of_le₀ ?_ (w.nonneg _)
      rw [map_mul w (ite _ _ _)]
      split_ifs at hw ⊢
      · rwa [map_pow, hw, ← mul_one (2 ^ _ : ℝ)]
      · rw [map_one]
        exact h₂ hw
  · choose c c₁ c₂ c₃ using fun a : Fin s => sumEq_31 _ κ.τ (a.castAdd r) (ne _)
    obtain ⟨P, hP⟩ : ∃ P, P = lead (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ := ⟨_, rfl⟩
    have hm := fun a => evalEq_15 _ _ _ (c₁ a) (c₂ a) (c₃ a)
    have le : ∀ i l, w (adjugateEqPerm (of fun l c => κ.matrixAux_274 u l * κ.fmA z l c) κ.τ i l / P i.succ) ≤
        1 := fun i l => by
      rw [map_div₀, hP]
      exact div_le_one_of_le₀ ((hτ i).1 l) (w.nonneg _)
    rw [← hP] at ne hm
    refine ⟨of fun a b => P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r), ?_,
        fun a => ?_⟩
    · have := telescope (fun a : Fin (s + 1) => (P ⟨a, by omega⟩)⁻¹)
        (fun a => P (a.castAdd r).castSucc / P (a.castAdd r).succ) fun a => by
          rw [div_eq_mul_inv]
          exact inv_mul_cancel_left₀ (ne _) _
      rw [show P ⟨(0 : Fin (s + 1)), _⟩ = 1 from hP ▸ det_fin_zero, inv_one, one_mul] at this
      rw [det_of_lowerTriangular _ fun a b
          h => by rw [of_apply, c₂ a _ h, mul_zero], ← κ.leadEqPoly z u ⟨s, by omega⟩, ← hP]
      simp only [of_apply, c₁, mul_one, this]
      exact mul_inv_cancel₀ (ne _)
    · obtain ⟨Y, hY⟩ : ∃ Y : σ ⊕ Fin r → L, ∀ l, ∑ b,
          P (a.castAdd r).castSucc / P (a.castAdd r).succ * c a (b.castAdd r) *
        z.V l b = Y l := ⟨_, fun _ => rfl⟩
      have key : ∀ l, w (infPlace.matrixAux_274 u l * if infPlace.kind = 1 ∧
          l ≠ infPlace.i₀ then infPlace.e infPlace.i₀ * Y l - infPlace.e l * Y infPlace.i₀ else Y l) ≤ 1 := by
        refine fun l => (congrArg w ?_).trans_le (le (a.castAdd r) l)
        rw [hm, Fin.sum_univ_add, Finset.sum_eq_zero (f := fun j : Fin r => _) fun j _ => by
          rw [c₂ a _ (a.2.trans_le (Nat.le_add_right _ _)), mul_zero], add_zero]
        simp only [← hY, of_apply, EtaleCoord.fmA, Fin.append_left, Finset.mul_sum, Finset.sum_div, κ,
            EtaleCoord.matrixAux_274]
        by_cases h : infPlace.kind = 1 ∧ l ≠ infPlace.i₀ <;>
            simp only [h, if_true, if_false, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ne_eq, not_false_eq_true, and_self] <;> exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [of_apply, hY]
      by_cases h : infPlace.kind = 1
      · have e0 : (infPlace.e infPlace.i₀ : L) ≠ 0 := w.ne_zero_iff.1 ((hk h).1.trans_ne one_ne_zero)
        refine ⟨Y infPlace.i₀ / infPlace.e infPlace.i₀, ?_, fun h' => absurd h h', fun l => ?_⟩
        · simpa [EtaleCoord.matrixAux_274, h, (hk h).1] using key infPlace.i₀
        · by_cases e : l = infPlace.i₀
          · rwa [e, div_mul_cancel₀ _ e0, sub_self]
          · have := key l
            rw [EtaleCoord.matrixAux_274, if_neg fun h => e h.2, if_pos ⟨h, e⟩, one_mul] at this
            rwa [show Y l - Y infPlace.i₀ / infPlace.e infPlace.i₀ * infPlace.e l =
                (infPlace.e infPlace.i₀ * Y l - infPlace.e l * Y infPlace.i₀) / infPlace.e infPlace.i₀ by field_simp,
              map_div₀, (hk h).1, div_one]
      · exact ⟨0, by simp, fun _ => rfl, fun l => by simpa [EtaleCoord.matrixAux_274, h] using key l⟩
end Arithmetic.One
end
end
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial NumberField APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
/-- 由线性关系推出所需的l'存在。 -/
theorem addEqPow_5 {r K k l y : ℕ} (hr : 0 < r) (hK : r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) :
    ∃ l', l' + (r - 1) * (l + 10 * K + 10 + 1) = r * (l - y - 4) ∧ l' ≤ l + 10 * K + 10 ∧
      2 * k * (K * (l + 10 * K + 10 - l') + 4 * (K + 1) ^ 2) ≤ l' ∧ 10 * K + 10 ≤ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (y + K + 1) := ⟨_, rfl⟩
  have h₁ : r * (y + 10 * K + 15) + (y + 10 * K + 15) ≤ 15 * T :=
    (Nat.succ_mul _ _).ge.trans ((Nat.mul_le_mul (by omega : _ ≤ K + 1)
        (by omega : _ ≤ 15 * (y + K + 1))).trans_eq
      (by rw [hT]; ring))
  have h₂ : 100 * (k * ((K + 1) * T)) ≤ l := le_of_eq_of_le (by rw [hT]; ring) hl
  have h₃ : T ≤ k * ((K + 1) * T) := (Nat.le_mul_of_pos_left _ K.succ_pos).trans
      (Nat.le_mul_of_pos_left _ hk)
  have h₄ : (K + 1) ^ 2 ≤ (K + 1) * T := by
    rw [sq, hT]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * (y + 10 * K + 15) + (y + 4) ≤ l)
  refine ⟨t, ?_, by omega, ?_, by omega⟩
  · rw [show r * (y + 10 * K + 15) + (y + 4) + t - y - 4 =
        r * (y + 10 * K + 15) + t by omega, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring
  · have h₅ : K * (r * (y + 10 * K + 15) + (y + 4) + t + 10 * K + 10 - t) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul K.le_succ (by omega)
    refine (Nat.mul_le_mul_left _ (by linarith : _ ≤ 19 * ((K + 1) * T))).trans ?_
    linarith
end Arithmetic.One
end
end
end

/- P.M61350 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)
/-- 要求Finsupp.weight的上界。 -/
private def BelowA (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w
/-- 要求BelowA。 -/
private def BelowFinsuppCond (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  BelowA ω (Finsupp.weight ω e) (P - monomial e γ)
/-- 由he推出BelowA。 -/
private lemma belowMembership {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, BelowA ω w (f i)) : BelowA ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he
/-- 改写后证明Finsupp.weight的上界。 -/
private lemma finsuppBound_11 {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
/-- 改写后证明Finsupp.single恒等式。 -/
private lemma eEqFinsupp {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)
/-- 整理多项式得Finsupp.weight的上界。 -/
private lemma BelowFinsuppCond.finsuppBd {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact finsuppBound_11 ω h
/-- 改写后证明BelowA。 -/
private lemma belowAux_13 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : BelowA ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : BelowA ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)
/-- 改写后证明BelowA。 -/
private lemma belowAux_16 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : BelowA ω w' Q) :
    BelowA ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)
/-- 整理多项式得BelowFinsuppCond。 -/
private lemma BelowFinsuppCond.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ e P) (hQ : BelowFinsuppCond ω δ f Q) : BelowFinsuppCond ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold BelowFinsuppCond
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact belowAux_13 ω hP (fun _ h' => hQ.finsuppBd ω h') d h
  · exact belowAux_16 ω (fun _ h' => finsuppBound_11 ω h') hQ d h
/-- 化简后证明BelowFinsuppCond。 -/
private lemma mvPolyAux_391 : BelowFinsuppCond ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he
/-- 用归纳法证明BelowFinsuppCond。 -/
private lemma prodMemSum_3 [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, BelowFinsuppCond ω (γ i) (e i) (P i)) :
    BelowFinsuppCond ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyAux_391 ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 用归纳法证明BelowFinsuppCond。 -/
private lemma BelowFinsuppCond.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : BelowFinsuppCond ω γ e P)
    (k : ℕ) : BelowFinsuppCond ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using mvPolyAux_391 ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP
/-- 改写后证明BelowFinsuppCond。 -/
private lemma prodGtMonom [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, BelowFinsuppCond ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    BelowFinsuppCond ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := prodMemSum_3 ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this
/-- 用反证法证明系数恒等式。 -/
private lemma BelowFinsuppCond.coeffEq_5 [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : BelowFinsuppCond ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra hNeA
    exact absurd (hP e (mem_support_iff.2 hNeA)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0
end Weighted
/-- 按条件分段定义lexAux。 -/
private def lexAux (p n m : ℕ) (v : inrE fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0
/-- 逐点验证Finsupp.weight恒等式。 -/
private lemma finsuppEqToLex (p n m : ℕ) (I : ProjH fun _ : Fin n => m + 1) :
    Finsupp.weight (lexAux p n m) I = toLex (domDeg p I) := by
  rw [← toLex_ofLex (Finsupp.weight (lexAux p n m) I)]
  congr 1
  funext l
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (lexAux p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, lexAux]
/-- 改写后证明幂恒等式。 -/
private lemma prodEq_42 (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : ProjH fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ domDeg p I i := by
  classical
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp
/-- 整理多项式得该结论。 -/
theorem outPrime_9 : FromBlocksDetCondition := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (lexAux p n m) (Finsupp.single w 1) = lexAux p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, BelowFinsuppCond (lexAux p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (degNeEval p m a (X v)) := by
    intro v
    have hsplit : degNeEval p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [degNeEval, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold BelowFinsuppCond
    rw [hsplit, hw]
    refine belowMembership _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [eEqFinsupp he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [lexAux, hi.ne', (hi.trans hgt).ne'],
        by simp [lexAux, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (lexAux p n m) d ≤ Finsupp.weight (lexAux p n m) I := by
    intro d hd
    rw [finsuppEqToLex, finsuppEqToLex]
    exact hI d hd
  have hC : ∀ b, degNeEval p m a (C b) = C b := fun b => by simp [degNeEval]
  have htermA : ∀ d ∈ P.support, (degNeEval p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (prodGtMonom _ (degNeEval p m a) _ hX d).coeffEq_5 _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl htermA, Finset.sum_ite_eq', prodEq_42]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
/-- 由monotoneLeRfl推出MonotoneCondCond。 -/
theorem arithmeticAux_17 : MonotoneCondCond := monotoneLeRfl
/-- 由unfoldLtOrGe推出PrimeENNRealCond。 -/
theorem arithmeticAux_164 : PrimeENNRealCond := unfoldLtOrGe
/-- 由hZtopHtail推出该结论。 -/
theorem heightOneSpectrumVal_7 : ComputableAddSubgroupCond :=
  hZtopHtail
    (fun p _ => Arithmetic.submoduleMatrix.elim2.arithmeticSubmodMatrix_33 p (Arithmetic.submoduleMatrix.elim2.primeArith_2 p)
      (Arithmetic.submoduleMatrix.elim2.primeArith_3 p) (Arithmetic.submoduleMatrix.elim2.primeArith_5 p))
    arithmeticAux_164
/-- 由eqZeroOrPos_3推出PrimeCharPCond_29。 -/
theorem arithmeticAux_101 : PrimeCharPCond_29 := eqZeroOrPos_3
/-- 由primeCharP_5推出PrimeCharPCond_24。 -/
theorem arithmeticSubmodMatrix_7 : PrimeCharPCond_24 :=
  arithmeticAux_81
    (fun p _ K _ _ => ⟨Arithmetic.submoduleMatrix.elim2.coordBlowupSubst p K,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_5 p K Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_6 p K (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_4 p K (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree⟩)
    heightOneSpectrumVal_7 arithmeticAux_101
/-- 由aevalWittVector推出PrimeShiftCond。 -/
theorem arithmeticAux_143 : PrimeShiftCond := aevalWittVector
/-- 由aevalX推出PrimeCharPCond_4。 -/
theorem aevalX_2 : PrimeCharPCond_4 := aevalX
/-- 由aevalCoeff_2推出PrimeCharPCond_58。 -/
theorem aevalCoeff_4 : PrimeCharPCond_58 := aevalCoeff_2 aevalX_2
/-- 由aevalCoeff_4推出PrimeCharPCond_9。 -/
theorem aevalCoeff : PrimeCharPCond_9 := arithmeticCond_17 aevalCoeff_4
/-- 由subalgebraCharP推出PrimeCharPCond_13。 -/
theorem evalEq_25 : PrimeCharPCond_13 := subalgebraCharP aevalX_2 arithmeticAux_143
/-- 由hlengthCharP推出PrimeCharPCond_61。 -/
theorem aevalCoeff_3 : PrimeCharPCond_61 := hlengthCharP aevalX_2 arithmeticAux_143 aevalCoeff_4
/-- 由outPrime_9推出该结论。 -/
theorem polyAux_3 : FromBlocksDetCondition := outPrime_9
/-- 由univCoeffEq推出PrimeCharPCond_12。 -/
theorem aevalXArith : PrimeCharPCond_12 := univCoeffEq aevalX_2 arithmeticAux_143
/-- 由hspanCharP推出PrimeCharPCond_7。 -/
theorem evalEqAevalCoeff : PrimeCharPCond_7 :=
  hspanCharP evalEq_25 aevalCoeff_3 polyAux_3 aevalXArith
end Arithmetic.V.SubIffFam
end
end

/- P.M51807 -/
/- 控制消元所需的次数和系数的增长。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond.LiftCond_6 (mvPolyAux_202 coeffEqAeval_2 mvPolyEqZero_11
  boundedDegreeMvPoly_12 sumEq_39 mvPolyAux_203 aevalEqSum_2
  mvPolyNeZero_9 actEqY)
open Fintype (card)
namespace CharZeroMvPolyCond_4
/-- 逐点定义matrixMvPoly_11。 -/
def matrixMvPoly_11 {ι κ : Type} [CommRing κ] (T : Finset ι) (q : ι → MvPolynomial ι κ) :
    Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι κ) :=
  Matrix.of fun i j => pderiv (j : ι) (q i)
set_option maxHeartbeats 500000 in
/-- 用伴随矩阵构造雅可比矩阵所需的导子。 -/
theorem derivationEqDet {ι κ : Type} [Fintype ι] [DecidableEq ι] [Field κ] (T : Finset ι)
    (q : ι → MvPolynomial ι κ) :
    ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι κ) (MvPolynomial ι κ),
      ∀ k j : {i // i ∉ T}, D k (q j) = if k = j then (matrixMvPoly_11 T q).det else 0 := by
  refine ⟨fun k => ∑ l, (matrixMvPoly_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ,
      fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (matrixMvPoly_11 T q)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (matrixMvPoly_11 T q).adjugate l k • (pderiv (l : ι)).restrictScalars ℤ) (q j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rw [smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  simp only [(show j = k ↔ k = j from eq_comm)] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro l _
  exact mul_comm ((matrixMvPoly_11 T q).adjugate l k) ((matrixMvPoly_11 T q) j l)
/-- 逐点验证求值非零。 -/
theorem aevalNeZero_10 {ι κ K : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [Algebra κ K]
    (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (hx : AevalPderivCond T q x) :
    aeval x (matrixMvPoly_11 T q).det ≠ 0 := by
  intro hdetAux
  set M := (matrixMvPoly_11 T q).map (aeval x) with hM
  have hMdet : M.det = 0 := by
    rw [← hdetAux, hM]
    exact (AlgHom.map_det (aeval x) _).symm
  obtain ⟨v, hv0Aux, hvAux⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  let w : ι → K := fun l => if h : l ∈ T then 0 else v ⟨l, h⟩
  have hw : w = 0 := by
    refine hx.2 w (fun l hl => by simp [w, hl]) fun i hi => ?_
    rw [sumEq_39 T _ fun l hl => by simp [w, hl]]
    have hviImpl := congrFun hvAux ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply, matrixMvPoly_11, Matrix.of_apply,
      Pi.zero_apply] at hviImpl
    rw [← hviImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [w, j.2, mul_comm]
  refine hv0Aux (funext fun j => ?_)
  have := congrFun hw j
  simpa [w, j.2] using this
/-- 定义iteratedPreimage的取值规则。 -/
def iteratedPreimage {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr none => h
  | .inr (some t) => X (.inr t)
/-- 以乘积定义mvPolyAux_417。 -/
def mvPolyAux_417 {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ)
    (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) : MvPolynomial (π ⊕ ι) ℤ :=
  ∏ j, iteratedPreimage T ρ h j ^ (β j : ℕ)
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeNotMemMvPoly {π ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {g D : ℕ} (hg : 1 ≤ g)
    (hρ : ∀ i, BddDegA g (ρ i)) (hh : BddDegA g h) (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    BddDegA (card ({i // i ∉ T} ⊕ Option T) * (D * g)) (mvPolyAux_417 T ρ h β) := by
  have hgen : ∀ j, BddDegA g (iteratedPreimage T ρ h j) := by
    rintro (i | _ | t)
    · exact hρ i
    · exact hh
    · exact MvPolyBddDegreeCond.boundedDegree hg (MvPolyBddDegreeCond.boundedDegreeMvPoly _)
  have := MvPolyBddDegreeCond.boundedDegreeMembership_3 Finset.univ (fun j => iteratedPreimage T ρ h j ^ (β j : ℕ)) fun j _ =>
    MvPolyBddDegreeCond.boundedDegree (Nat.mul_le_mul_right g (Nat.lt_succ_iff.1 (β j).2))
      (MvPolyBddDegreeCond.boundedDegree_4 (hgen j) (β j : ℕ))
  simpa [mvPolyAux_417] using this
/-- 化简后证明subst恒等式。 -/
theorem mvPolyEqElim {π ι κ : Type} [Fintype ι] [DecidableEq ι] [CommRing κ] (p : π → κ)
    (T : Finset ι)
    (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ) {D : ℕ}
    (β : {i // i ∉ T} ⊕ Option T → Fin (D + 1)) :
    subst p (mvPolyAux_417 T ρ h β) = ∏ j, Sum.elim (fun i : {i // i ∉ T} => subst p (ρ i))
      (fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) j ^ (β j : ℕ) := by
  simp only [subst, mvPolyAux_417, map_prod, map_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases j with i | _ | t <;> simp [iteratedPreimage]
/-- 以求和定义factorizationRelation。 -/
def factorizationRelation {π J : Type} [Fintype J] [DecidableEq J] {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    MvPolynomial (π ⊕ J) ℤ :=
  ∑ β, rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ)
/-- 化简后证明BddDegA。 -/
theorem boundedDegreeCard_7 {π J : Type} [Fintype J] [DecidableEq J] {D b : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) (hy : ∀ β, BddDegA b (y β)) :
    BddDegA (b + card J * D + card (J → Fin (D + 1))) (factorizationRelation y) := by
  have hmonAux : ∀ β : J → Fin (D + 1), BddDegA (card J * D) (∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      MvPolynomial (π ⊕ J) ℤ) := by
    intro β
    have := MvPolyBddDegreeCond.boundedDegreeMembership_3 (σ := π ⊕ J) Finset.univ
        (fun j => X (Sum.inr j) ^ (β j : ℕ)) fun j _ =>
      MvPolyBddDegreeCond.boundedDegree (by simpa using Nat.lt_succ_iff.1 (β j).2)
        (MvPolyBddDegreeCond.boundedDegree_4 (MvPolyBddDegreeCond.boundedDegreeMvPoly (Sum.inr j : π ⊕ J)) (β j : ℕ))
    simpa using this
  have := MvPolyBddDegreeCond.boundedDegreeMembership_2 Finset.univ
    (fun β => rename Sum.inl (y β) * ∏ j, X (Sum.inr j) ^ (β j : ℕ) :
      (J → Fin (D + 1)) → MvPolynomial (π ⊕ J) ℤ)
    fun β _ => MvPolyBddDegreeCond.boundedDegree_3 (MvPolyBddDegreeCond.boundedDegreeRename (hy β) _) (hmonAux β)
  simpa [factorizationRelation] using this
/-- 改写后证明subst恒等式。 -/
theorem mvPolyEq_153 {π J κ : Type} [Fintype J] [DecidableEq J] [CommRing κ] (p : π → κ) {D : ℕ}
    (y : (J → Fin (D + 1)) → MvPolynomial π ℤ) :
    subst p (factorizationRelation y) = mvPolyAux_203 fun β => aeval p (y β) := by
  rw [← aeval_X_left_apply (mvPolyAux_203 _), aevalEqSum_2]
  simp only [factorizationRelation, map_sum, map_mul, map_prod, map_pow, subst, aeval_rename, aeval_X,
      Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Algebra.smul_def]
  congr 1
  exact aeval_algebraMap_apply (MvPolynomial J κ) p (y β)
/-- 逐点定义zMod8。 -/
def zMod8 {π N O : Type} : π ⊕ (N ⊕ O) → N ⊕ (π ⊕ O) :=
  Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun o => .inr (.inr o))
/-- 由sumAlgEquiv构造mvPolyAux_372。 -/
def mvPolyAux_372 {π N O : Type} (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) (β : N →₀ ℕ) :
    MvPolynomial (π ⊕ O) ℤ :=
  (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod8 V)).coeff β
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ) :
    map (aeval (Sum.elim (fun k => C (p k)) X) :
        MvPolynomial (π ⊕ O) ℤ →ₐ[ℤ] MvPolynomial O κ).toRingHom
      (sumAlgEquiv ℤ N (π ⊕ O) (rename zMod8 V)) = sumAlgEquiv κ N O (subst p V) := by
  induction V using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add P Q hP hQ =>
    simp only [subst, map_add] at hP hQ ⊢
    rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at hP ⊢
    rw [hP]
    congr 1
    rcases v with k | j | o <;> simp [zMod8]
/-- 改写后证明subst恒等式。 -/
theorem mvPolyEqSumAlgEquiv {π N O κ : Type} [CommRing κ] (p : π → κ)
    (V : MvPolynomial (π ⊕ (N ⊕ O)) ℤ)
    (β : N →₀ ℕ) : subst p (mvPolyAux_372 V β) = (sumAlgEquiv κ N O (subst p V)).coeff β := by
  rw [← aevalEqSumAlgEquiv, coeff_map]
  rfl
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqAeval_2 {N R ι κ : Type} [CommRing κ] (z : N → MvPolynomial ι κ)
    (s : R → MvPolynomial ι κ) (W : MvPolynomial (N ⊕ R) κ) :
    eval z (map (aeval s).toRingHom (sumAlgEquiv κ N R W)) = aeval (Sum.elim z s) W := by
  induction W using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P n hP =>
    simp only [map_mul, hP]
    congr 1
    rcases n with n | r <;> simp
/-- 改写后证明所需的β存在。 -/
theorem sumAlgEquivNeAeval {ι κ K O : Type} [Fintype ι] [DecidableEq ι] [Field κ] [Field K]
    [CharZero K]
    [Algebra κ K] (T : Finset ι) (q : ι → MvPolynomial ι κ) (x : ι → K) (s : O → MvPolynomial ι κ)
    (hx : AevalPderivCond T q x) (W : MvPolynomial ({i // i ∉ T} ⊕ O) κ) (hPolyGtMap : W ≠ 0)
    (hW : aeval (Sum.elim (fun j : {i // i ∉ T} => q j) s) W = 0) :
    ∃ β, (sumAlgEquiv κ _ O W).coeff β ≠ 0 ∧
      aeval (fun o => aeval x (s o)) ((sumAlgEquiv κ _ O W).coeff β) = 0 := by
  set W' := sumAlgEquiv κ {i // i ∉ T} O W with hW'
  have hNeA : W' ≠ 0 := fun h => hPolyGtMap ((sumAlgEquiv κ _ _).injective (h.trans (map_zero _).symm))
  obtain ⟨β, hβ, hminAux⟩ := W'.support.exists_min_image Finsupp.degree (support_nonempty.2 hNeA)
  obtain ⟨KillKillData, hDr⟩ := derivationEqDet T q
  have key := Arithmetic.Variants.TupleHeightInequality.CardAbs.absurdMemSupportIff (MvPolynomial ι κ) K {i // i ∉ T}
    (aeval x).toRingHom (fun j => q j) (matrixMvPoly_11 T q).det KillKillData (map (aeval s).toRingHom W') β
    (fun j => hx.1 j j.2) (aevalNeZero_10 T q x hx) hDr
    (by rw [hW', evalEqAeval_2]; exact hW)
        (fun β' hβ' => hminAux β' (support_map_subset _ _ hβ'))
  refine ⟨β, mem_support_iff.1 hβ, ?_⟩
  rw [coeff_map] at key
  change aeval x (aeval s (W'.coeff β)) = 0 at key
  rw [← AlgHom.comp_apply, comp_aeval] at key
  exact key
/-- 由多项式不等式推出幂的上界。 -/
theorem cardLePow {a g m D : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (hm : m ≤ 2 * a)
    (hD : D = ((m + 1) * (g + 1) + 1) ^ m) :
    G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := hS
  have hpowA : ∀ b x e, x ≤ a + b + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G b := fun b x e hx he =>
    ((Nat.pow_le_pow_left hx e).trans (Nat.pow_le_pow_right (by omega) he)).trans (hcastAux b)
  have hself : ∀ b, 2 * b + 2 ≤ G b := fun b => by
    have := hpowA b (a + b + 2) 2 le_rfl (by nlinarith)
    nlinarith
  have hL2 : (m + 1) * (g + 1) + 1 ≤ (a + g + 2) ^ 2 := by
    have : (m + 1) * (g + 1) ≤ (2 * a + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hclosedAux_2 : D ≤ G g := by
    rw [hD]
    calc ((m + 1) * (g + 1) + 1) ^ m ≤ ((a + g + 2) ^ 2) ^ m := Nat.pow_le_pow_left hL2 m
      _ = (a + g + 2) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ G g := hpowA g _ _ le_rfl (by nlinarith)
  have hM1 : a + g + 2 ≤ G g := by simpa using hpowA g (a + g + 2) 1 le_rfl (by nlinarith)
  set M := G g with hM
  set L := a + M + 2 with hL
  have hD1 : D + 1 ≤ L := by omega
  have hm1 : m + 1 ≤ L := by omega
  have hg1 : g + 1 ≤ L := by omega
  have h1 : (D + 1) ^ (m + 1) ≤ L ^ (2 * a + 1) :=
    (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (m + 1) * (D * (g + 1)) ≤ L ^ 3 := by
    calc (m + 1) * (D * (g + 1)) ≤ L * (L * L) := Nat.mul_le_mul hm1 (Nat.mul_le_mul (by omega) hg1)
      _ = L ^ 3 := by ring
  have h3 : L ^ (2 * a + 1) + L ^ 3 ≤ L ^ (2 * a + 4) := by
    have hA : L ^ (2 * a + 1) ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB : L ^ 3 ≤ L ^ (2 * a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc L ^ (2 * a + 1) + L ^ 3 ≤ 2 * L ^ (2 * a + 3) := by omega
      _ ≤ L * L ^ (2 * a + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ (2 * a + 4) := by ring
  have hg₁ : (D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1)) ≤ G M :=
    ((Nat.add_le_add h1 h2).trans h3).trans (hpowA M L _ le_rfl (by nlinarith))
  have hGLeMul : G M ≤ G (G M) := by have := hself (G M); omega
  have finsuppSingle_53 : (m + 1) * D ≤ (m + 1) * (D * (g + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : G ((D + 1) ^ (m + 1) + (m + 1) * (D * (g + 1))) + (m + 1) * D + (D + 1) ^ (m + 1) ≤
      G^[4] g := by
    have hG2Aux := hmono hg₁
    have := hself (G (G M))
    change _ ≤ G (G (G M))
    omega
  have hidAux : id ≤ G := fun b => by have := hself b; simp only [id]; omega
  exact h4.trans ((Function.monotone_iterate_of_id_le hidAux (show 4 ≤ 9 by norm_num) g).trans (hitAux g))
end CharZeroMvPolyCond_4
open CharZeroMvPolyCond_4 in
/-- 逐点验证LangCond_4。 -/
theorem hcardBddDegree : LangCond_4 := by
  classical
  intro a G G' hS hK g κ K π ι _ _ _ _ _ p T ρ h x hcard hρ hh hx
  have hOneBound_25 : ∀ i, BddDegA (g + 1) (ρ i) := fun i => MvPolyBddDegreeCond.boundedDegree (Nat.le_succ g) (hρ i)
  have hh₀ : BddDegA (g + 1) h := MvPolyBddDegreeCond.boundedDegree (Nat.le_succ g) hh
  have hJA : card ({i // i ∉ T} ⊕ Option T) = card ι + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
    have := T.card_le_univ
    omega
  set D := ((card ι + 1) * (g + 1) + 1) ^ card ι with hD
  set n := (card ι + 1) * (D * (g + 1)) with hn
  have hbdAux : ∀ β : {i // i ∉ T} ⊕ Option T → Fin (D + 1), BddDegA n (mvPolyAux_417 T ρ h β) :=
      fun β => by
    simpa [hJA] using boundedDegreeNotMemMvPoly T ρ h (Nat.le_add_left 1 g) hOneBound_25 hh₀ β
  set A : (ι →₀ ℕ) → ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → MvPolynomial π ℤ :=
    fun m β => (mvPolyAux_202 (mvPolyAux_417 T ρ h β)).coeff m with hA
  have hAevalEqMvPoly_3 : ∀ m β, aeval p (A m β) = (subst p (mvPolyAux_417 T ρ h β)).coeff m :=
    fun m β => (coeffEqAeval_2 _ _ _).symm
  have hcountA : card (ι → Fin (n + 1)) < card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, hJA]
    have hle : n + 1 ≤ ((card ι + 1) * (g + 1) + 1) * (D + 1) := by
      calc n + 1 ≤ (card ι + 1) * (D * (g + 1)) + ((card ι + 1) * (g + 1) + D + 1) := by omega
        _ = ((card ι + 1) * (g + 1) + 1) * (D + 1) := by ring
    calc (n + 1) ^ card ι ≤ (((card ι + 1) * (g + 1) + 1) * (D + 1)) ^ card ι :=
          Nat.pow_le_pow_left hle _
      _ = D * (D + 1) ^ card ι := by rw [mul_pow]
      _ < (D + 1) * (D + 1) ^ card ι := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self D)
          (by positivity)
      _ = (D + 1) ^ (card ι + 1) := by rw [pow_succ']
  obtain ⟨a₀, ha₀, hInfinitePlaceEqLog⟩ := actEqY (fun β => subst p (mvPolyAux_417 T ρ h β)) n
    (fun β m i hi => by rw [coeffEqAeval_2, mvPolyEqZero_11 _ m i ((hbdAux β).1.trans_lt hi),
                          map_zero])
    hcountA
  have hex : ∃ y : ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) → κ, y ≠ 0 ∧
      ∀ m, ∑ β, aeval p (A m β) * y β = 0 := by
    refine ⟨a₀, ha₀, fun m => ?_⟩
    have := congrArg (fun P : MvPolynomial ι κ => P.coeff m) hInfinitePlaceEqLog
    rw [coeff_sum] at this
    have h0 : (0 : MvPolynomial ι κ).coeff m = 0 := by simp
    rw [h0] at this
    rw [← this]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  obtain ⟨y, hyb, ⟨β₀, hβ₀⟩, hEval6⟩ :=
    hK (card ({i // i ∉ T} ⊕ Option T → Fin (D + 1)) + n) κ π (ι →₀ ℕ) _ p A (Nat.le_add_right _ _)
      (fun m β => MvPolyBddDegreeCond.boundedDegree (Nat.le_add_left _ _)
          (boundedDegreeMvPoly_12 (hbdAux β) m)) hex
  have hsum : ∑ β, aeval p (y β) • subst p (mvPolyAux_417 T ρ h β) = 0 := by
    ext m
    rw [coeff_sum]
    refine (?_ : _ = (0 : κ)).trans (by simp)
    rw [← hEval6 m]
    exact Finset.sum_congr rfl fun β _ => by rw [coeff_smul, smul_eq_mul, hAevalEqMvPoly_3, mul_comm]
  have hPolyGtMap : subst p (factorizationRelation y) ≠ 0 := by
    rw [mvPolyEq_153]
    exact mvPolyNeZero_9 fun h0 => hβ₀ (congrFun h0 β₀)
  have hAevalGt_5 : aeval (Sum.elim (fun j : {i // i ∉ T} => subst p (ρ j))
      fun o : Option T => o.elim (subst p h) fun t => X (t : ι)) (subst p (factorizationRelation y)) = 0 := by
    rw [mvPolyEq_153, aevalEqSum_2, ← hsum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mvPolyEqElim]
  obtain ⟨β, hH0, hSumElim⟩ := sumAlgEquivNeAeval T (fun i => subst p (ρ i)) x _ hx _ hPolyGtMap hAevalGt_5
  refine ⟨mvPolyAux_372 (factorizationRelation y) β, ?_, ?_, ?_⟩
  · have htLeRk := cardLePow hS hcard hD
    have hb := MvPolyBddDegreeCond.boundedDegreeSumAlgEquiv
      (MvPolyBddDegreeCond.boundedDegreeRename (boundedDegreeCard_7 y hyb) zMod8) β
    refine MvPolyBddDegreeCond.boundedDegree ?_ hb
    simp only [Fintype.card_fun, Fintype.card_fin, hJA] at htLeRk ⊢
    exact htLeRk
  · rw [mvPolyEqSumAlgEquiv]
    exact hH0
  · have hptAux : (fun o : Option T => o.elim (aeval x (subst p h)) fun t => x t) =
        fun o => aeval x (o.elim (subst p h) fun t => X (t : ι)) := by
      funext o
      cases o <;> simp
    rw [mvPolyEqSumAlgEquiv, hptAux]
    exact hSumElim
end Arithmetic.V.SubIffFam
end
end
end
