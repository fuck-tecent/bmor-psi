import Conjectures.Goldbach.AlreadFourTerm.Abc.UniformDecomposition
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M36561 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
namespace StepsShapeTheory
theorem submodEqZ_4 {σ : Type} [DecidableEq σ] (Z : σ → sm16) (α γ : σ) : sm42 Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [sm42]
  · simp [sm42, Function.update_of_ne hx]
theorem addEq_1174 {σ : Type} [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (β χ : ℤ) :
    sm42 Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [sm42]
  · simp [sm42, hx, Function.update_of_ne hx]
theorem submodEqZ_6 {σ : Type} (g : sgEquiv) (Z : σ → sm16) : submodAux_21 g⁻¹ (submodAux_21 g Z) = Z := by
  funext α
  exact APF.ResGeo.ILeSqLe.eIdL g (Z α)
theorem existsDepSubmatrixEq {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : InrD dep, G.InrD.submatId b₀ = l ∧ G.InrD.matDep b₀ = 0 ∧ ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl
theorem submodEqFinrankEq_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : mat2 dep → sm16) (z : ι → ℤ) (l : ι)
    (b₀ : InrD dep) (hb₀ : G.InrD.submatId b₀ = l) (huniq : ∀ β : InrD dep, G.InrD.submatId β = l → β = b₀) :
    sm42 (G.rkE dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.rkE dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [sm42, G.rkE]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [sm42, G.rkE, hb₀]
    · have hl : G.InrD.submatId β ≠ l := fun h => hβ (huniq β h)
      simp [sm42, G.rkE, hβ, hl]
end StepsShapeTheory
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem varArithDep_8 : DepCondLiouvilleCond_6 := by
  intro varArith liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2 liouvilleAux_9 liouvilleAux_19 liouvilleAux_20 liouvilleAux_8 liouvilleAux_7
  intro A d n ι _ _ K dep τ a hasFDerivAtEq shape V z l u g b s hz hDepPos_3 hzlImpl hu hg0 hgQImpl hs
  have hN : K.LamLowDepData := hasFDerivAtEq.num
  obtain ⟨b₀, hSigAux_3, hSigAux_4, hSigAux_5⟩ := StepsShapeTheory.existsDepSubmatrixEq hDepPos_3
  have hsbAux : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hSigAux_3]
    · have hFalseEq_2 : G.InrD.submatId β ≠ l := fun h => hβ (hSigAux_5 β h)
      simp [hβ, hFalseEq_2]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : InrD dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsbAux β]
    constructor
    · split_ifs <;> simp
    · simp
  have hInlEq_28 : DepCond_2 s (0 : InrD dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsbAux b₀, if_pos rfl]; norm_num)⟩
  have mk := arithmeticCond K hN
  have rk := liouvilleAux_2 K hN (mat2 dep)
  have pderivGt := liouvilleAux K dep τ hN shape
  have exCastSubmat := liouvilleAux_4 K dep τ hN shape
  obtain ⟨-, -, locSubmod, -, unfoldLeTrans, -⟩ := varArith.var
  obtain ⟨e1, e2, -⟩ := varArith.steps
  have powBd10 := varArith.exact.powBd10
  obtain ⟨hFilterGt, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have hilAux : SubMem (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = dep3 (G.InrD.matDep b₀) (0 + 1) := by
      funext j
      simp [G.wt, dep3, hSigAux_4, hsbAux]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = dep3 (G.InrD.matDep b₀) 0 := by
      funext j
      simp [G.wt, dep3, hSigAux_4]
    rw [e₁, e₀]
    exact pderivGt.lamBound_6 b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (exCastSubmat.depAux_13 1 s 0 hwk).2
    have h₂ := hN.powLeF (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.starPos
    rw [pow_one] at h₂
    linarith
  have hPolyMembership : K.SubmodFactorialBoundCardSizesData (submodAux_21 (a.mv z) a.F) a.wittVec4 (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { hElimGt := locSubmod a.F a.wittVec4 0 a.hElimGt (a.mv z)
      facBd := fun δ => (a.size δ).2
      card := pderivGt.card.2.2
      ne := by simp
      completionE := a.completionE b₀
      cardGt2 := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 hFilterGt
      residueEqZero := rk.mv a.F _ _ _ _ _ (a.mv z) a.hElimGt.1 hrp
      ilImpl := hilAux
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := hasFDerivAtEq.con _ _ _ _ _ _ hPolyMembership
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hExpEqBy_34 : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l = Real.exp (a.PrimrecConstCond l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.PrimrecConstCond l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.valuationBound l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.valuePos_3.le (hN.oneLeLam 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.PrimrecConstCond l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg hzlImpl.le⟩
  have hLtMinEq : 0 < s₀ := by omega
  have hByEq_216 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have hSigAux : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have hExpEq_51 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := hSigAux ▸ hExpEqBy_34
  have hLogEqLogNatCastNonneg_20 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have logNumField_4 : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.valuePos_3]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd hLtMinEq hByEq_216
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have hk2Aux : 2 ≤ K.k := hN.nodes.1
  have hkAux : 0 < K.k := by omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hkAux
  obtain ⟨hC₁, hC₂, hCPos, -⟩ := hN.mulBoundAux_13
  have hConstEqZero : 0 ≤ g * K.sig := mul_nonneg hg0 hN.sigPosAux.le
  have hOneBoundEq_6 : 1 ≤ K.erA 4 := hN.oneBound_7 (by norm_num)
  have hMulEqBy_21 : (K.k : ℝ) * (2 * K.erA 60) ≤ K.k * K.erA 52 := by
    have h₁ := hN.mulBoundAux_6 (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.powLeLeOneInvPosLe (i := 52) (j := 59) (by norm_num)
    have h₃ : 0 < K.erA 60 := hN.valPos4 60
    exact mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂, h₃]) hValueEqZero_15.le
  have hExpPosEq_2 : (K.k : ℝ) * (2 * K.erA 60) ≤ K.k * K.erA 50 := by
    have h₁ := hN.powLeLeOneInvPosLe (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hValueEqZero_15.le
    linarith
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.powBoundAux_13 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hPowEqBy_38 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundAux_13 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, hAlgebraMapLeT⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.erA 4⌉₊)
    ((K.k : ℤ) * V.subMemL s 0 b - ((K.k * ⌈K.erA 4⌉₊ : ℕ) : ℤ)) hLtMinEq hByEq_216 (Nat.mul_pos hkAux hCPos)
  have hMaxEqLeTrans_3 : (K.k : ℤ) * V.subMemL s 0 b - (K.k : ℤ) * (⌈K.erA 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hMaxEqLeTrans_4 : c ≤ (K.k : ℤ) * V.subMemL s 0 b := by
    push_cast at hc₂
    linarith
  have hLevelEqBy_2 : (K.k : ℝ) * (V.subMemL s 0 b : ℝ) - (K.k : ℝ) * (⌈K.erA 4⌉₊ : ℝ) < c := by exact_mod_cast hMaxEqLeTrans_3
  have hLevelEqBy : (c : ℝ) ≤ (K.k : ℝ) * (V.subMemL s 0 b : ℝ) := by exact_mod_cast hMaxEqLeTrans_4
  have hAevalEq_42 : -(⌈K.erA 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.subMemL s 0 b ∧ (c : ℝ) / K.k - V.subMemL s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.subMemL s 0 b = ((c : ℝ) - K.k * V.subMemL s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hValueEqZero_15]
      linarith
    · rw [div_le_iff₀ hValueEqZero_15]
      linarith
  have hSubMembershipEqBy : |(c : ℝ) / K.k - V.subMemL s 0 b| ≤ 2 * K.erA 4 := by
    rw [abs_le]
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2]
  have hw₁ := V.subA s 0 b
  have hw₂ := V.subA s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one hConstEqZero
  have hSigEq : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have hSigEqBy : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.subMemL s 0 (b - g)| ≤ 5 * K.erA 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [hSigEq]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [hAevalEq_42.1, hAevalEq_42.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have hCastZeroEq := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, StepsShapeTheory.submodEqZ_4] at hCastZeroEq
  have hFinrankEqGeDep : K.ssrMvP (G.rkE dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.erA 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.submodMatrixDep z hz) hCastZeroEq) hMulEqBy_21 (by norm_num) le_rfl
  have hback := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ hPolyMembership.hElimGt.1 hCastZeroEq
  rw [StepsShapeTheory.submodEqZ_6] at hback
  have hHL := liouvilleAux_19 a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) hkAux hwk
    (rk.mono _ _ _ _ _ _ _ _ _ hback hExpPosEq_2 (by norm_num) hAevalNeZero_4)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) hCastZeroEq.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at hAlgebraMapLeT
  have hSubmod_7 : saMvP (sm42 (submodAux_21 (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (sm42 (G.rkE dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [StepsShapeTheory.addEq_1174, StepsShapeTheory.addEq_1174]
    exact unfoldLeTrans _ _ _ (a.submodMatrixDep z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have hFrameGeDep := rk.off _ _ _ _ _ 97 _ hSubmod_7 (hrep s₀ hExpEq_51)
  rw [hs₀, StepsShapeTheory.submodEqFinrankEq_2 a.F z l b₀ hSigAux_3 hSigAux_5] at hFrameGeDep
  have hcondImpl : ∀ β, s β ≤ (0 : InrD dep → ℝ≥0) β ∨ Function.update z l 0 (G.InrD.submatId β) = 0 := by
    intro β
    by_cases hβ : G.InrD.submatId β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have hDepEqBy_2 : K.ssrMvP (G.rkE dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.erA 60)) 97 2 := by
    rw [liouvilleAux_9 K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [liouvilleAux_9 K a.F (Function.update z l 0) s 0 _ _ _ _ _ hcondImpl] at hFrameGeDep
  have ts₁ := liouvilleAux_20 a hN shape K.k 2 z s 0 (h 0) c (V.subMemL s 0 b) (2 * K.erA 4) hkAux hInlEq_28 hFinrankEqGeDep hSubMembershipEqBy
  have ts₂ := liouvilleAux_20 a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.subMemL s 0 (b - g))
    (5 * K.erA 4) hkAux hInlEq_28 (rk.mono _ _ _ _ _ _ _ _ _ hDepEqBy_2 hMulEqBy_21 (by norm_num) le_rfl) hSigEqBy
  rw [hSigEq] at ts₂
  have hadm0 : a.IntLog 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShapeEq_2 := ((liouvilleAux_7 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hInlEq_28⟩).1
  have hShapeEq := ((liouvilleAux_7 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hInlEq_28⟩).1
  have dA := (liouvilleAux_8 a hN shape).2 _ _ (a.specialisesElim z s 0 (V.subMemL s 0 b)) _ _ _ _ hShapeEq_2 ts₁ hPowEqBy_38.1
  have dBImpl := (liouvilleAux_8 a hN shape).2 _ _ (a.specialisesElim 0 s 0 (V.subMemL s 0 (b - g))) _ _ _ _ ts₂ hShapeEq hPowEqBy_38.2
  have hM0Aux := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : BdH.logRel A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.erA 5 * K.J := by
    have hprodA : K.erA 4 * K.erA 5 = K.erA 9 * K.lam := by
      rw [RealDep.LamLowDepData.mulEqLam]
    have hKBound_5 : K.J ≤ K.k * K.erA 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast hkAux
      have h₂ : (1 : ℝ) ≤ K.k * K.erA 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.oneBound_7 (by norm_num)))
          hN.lamBound_3
      exact le_mul_of_one_le_left hN.valuePos_3.le h₂
    have relIndexAux_2 : (K.k : ℝ) * (K.erA 60 * K.lam * K.J) ≤ K.k * (K.erA 9 * K.lam * K.J) := by
      have h₁ := hN.powLeLeOneInvPosLe (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lamStrictBd.le) hN.valuePos_3.le
      exact mul_le_mul_of_nonneg_left h₂ hValueEqZero_15.le
    have hValueEqZero_19 := mul_le_mul_of_nonneg_left hD hValueEqZero_15.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ hValueEqZero_15.le) hM0Aux
    push_cast at hAlgebraMapLeT
    have key : (K.k : ℝ) * K.erA 4 * BdH.logRel A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.erA 4 * (5 * K.erA 5 * K.J) := by
      have e : (K.k : ℝ) * K.erA 4 * (5 * K.erA 5 * K.J) = 5 * (K.k * K.erA 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.erA 4 * (5 * K.erA 5 * K.J) = 5 * (K.k * (K.erA 4 * K.erA 5) * K.J) by ring, hprodA]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos hValueEqZero_15 (hN.valPos4 4))
  have hmono := (powBd10 A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ hConstEqZero hG₁
  have hsigAux : K.sig ≤ K.lam := by linarith [hN.lamLeSig.2, hN.lamStrictBd]
  have hMvPolyEq_23 : g * K.sig ≤ K.Q * K.lam := mul_le_mul hgQImpl hsigAux hN.sigPosAux.le hN.starPos.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundAux_20 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hAlgNeZero := hN.lamStrictBd.ne'
  have hq4 := (hN.powBd2 4).ne'
  have hq3 := (hN.powBd2 3).ne'
  have hr₁ : 2 * (2 * K.erA 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.erA 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp
    ring
  have hd : RLat.rkDist (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RLat.rkDist ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at dBImpl
    refine (add_le_add dA dBImpl).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : RLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ RLat.rkDist (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [RLat.rel2]
    linarith [RLat.relNonneg ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : RLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ RLat.rkDist ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [RLat.rel2]
    linarith [RLat.relNonneg (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : RLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have hrel0 : 0 ≤ RLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    (add_nonneg) (RLat.relNonneg _ _) (RLat.relNonneg _ _)
  have shrinkA : Real.log u * (g * K.sig) * (RLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.erA 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul logNumField_4 hMvPolyEq_23 hConstEqZero (by linarith [hN.valuePos_3])
    have h₂ := mul_le_mul h₁ hrel hrel0
      (by have := hN.valuePos_3; have := hN.starPos; have := hN.lamStrictBd; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.erA 3 * K.J := by
      rw [RealDep.LamLowDepData.lamEq_4]
      field_simp
      ring
    linarith
  have hfin : 90 * K.erA 3 * K.J + 5 * K.erA 5 * K.J ≤ 3 * K.erA 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)) hN.valuePos_3.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.mulBoundAux_6 (i := 2) (j := 5) (by norm_num)) hN.valuePos_3.le
    have h₃ := mul_pos (hN.valPos4 2) hN.valuePos_3
    linarith
  calc BdH.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ BdH.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + BdH.logRel A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ hConstEqZero
    _ ≤ BdH.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (BdH.logRel A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + BdH.logRel A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        (add_le_add) le_rfl (e2 A u (g * K.sig) _ _ _ hConstEqZero)
    _ ≤ Real.log u * (g * K.sig) * RLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.erA 5 * K.J + Real.log u * (g * K.sig) * RLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        (add_le_add) (e1 A u (g * K.sig) _ _ hConstEqZero).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ hConstEqZero).2)
    _ = Real.log u * (g * K.sig) * (RLat.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RLat.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.erA 5 * K.J := by ring
    _ ≤ 90 * K.erA 3 * K.J + 5 * K.erA 5 * K.J := by linarith
    _ ≤ 3 * K.erA 2 * K.J := hfin
end Arithmetic.E.UFRep
end
end
/- P.M63929 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits Arithmetic.E.InlH
open Arithmetic.G (InrD mat2)
section EqSelfIffTrueSqrtEqZeroTheory
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem minIsLt {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |cardEqT σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold cardEqT
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp
theorem sumEq_152 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp
theorem sumBound_26 (S : Frobenius d n) (v : σ × Fin n → ℝ) :
    sections S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  calc sections S v v = ∑ x, ∑ y, v x * cardEqT σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * cardEqT σ n S.κ x y * v y ≤ |v x * cardEqT σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |cardEqT σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (minIsLt hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := sumEq_152 _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
theorem cBound_8 (S : Frobenius d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : valLtOne S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.hValueNonneg_3
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold valLtOne
  calc √(sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((sumBound_26 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc
end EqSelfIffTrueSqrtEqZeroTheory
section Weights
variable {n : ℕ}
theorem sumLeC {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c
theorem sumLeAdd_2 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sumLeC hc o
theorem depLeAdd_3 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp
theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n :=
  sumLeAdd_2 (Nat.cast_nonneg i) o _ (depLeAdd_3 o i)
end Weights
section Laws
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
theorem matrixEqCard_5 (M : ℝ) :
    ∑ x : mat2 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (InrD dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]
theorem depLeLam_3 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (Sum.elim (fun _ => 0) fun x : mat2 dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [aevalEqCoeff, depAux_5]
    · calc ∑ j, |(aevalEqCoeff K dep τ (.inr (β, false), j) : ℝ) - depAux_5 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by simpa [aevalEqCoeff, depAux_5] using depLeAdd_3 (n := n) (G.InrD.matDep β) 0 j
        _ = _ := by simp
    · simp [aevalEqCoeff, depAux_5]
  · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (0 : ℝ)) (fun x : mat2 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (InrD dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) :=
          mul_le_mul hN.mulLeLam
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.addBoundPowPosLe 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
theorem powBoundAux_272 (hN : K.LamLowDepData) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.powLeF (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.leTransOnePosLe_2]
theorem depLeLam_2 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  have hq1Aux : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.oneLeLam 13]
  have hgd : valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine cBound_8 K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_ (by have := hN.lamStrictBd; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
          have := Nat.lt_succ_iff.mp i.isLt
          exact_mod_cast this
        calc ∑ j, |(aevalEqCoeff K dep τ (.inl (β, i), j) : ℝ) - (0 : toLexA K dep × Fin n → ℝ≥0) (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) ((i : ℕ) + 1) j : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [aevalEqCoeff, rangeInclusionDep]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := depLeAdd _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [hN.addBoundPowPosLe]
      · simp [aevalEqCoeff]
    · have hs : ∑ α : toLexA K dep, (Sum.elim (fun _ : DepMatrixCarrier K dep => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : mat2 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have idealAux_67 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.mulLeLam (mul_le_mul (mul_le_mul hc hq1Aux (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 := pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.leTransOnePosLe) idealAux_67]
  calc K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.valuePos_8.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.powEq_14]; ring
theorem depLeLam_4 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) :
    valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := powBoundAux_272 K hN
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP]
    · have hr : ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      calc ∑ j, |(polyMvP K dep τ ω ((β, true), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j : ℝ) := Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [polyMvP]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) + n := depLeAdd _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.addBoundPowPosLe]
  · rw [matrixEqCard_5]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have pointsAux_14 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (InrD dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 := pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [pointsAux_14]
theorem depLeLam_5 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (pderivGt : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine cBound_8 K.S _ _ (fun x : mat2 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.lamStrictBd; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [polyMvP, G.wt]
    · refine sumLeAdd_2 (by norm_num) (G.InrD.matDep β) _ fun j => ?_
      simp only [polyMvP, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
      · obtain ⟨-, -, h1, h2⟩ := pderivGt.ringHomMembership_2 (G.InrD.submatId β)
        by_cases hj : (j : ℕ) = G.InrD.matDep β
        · simp only [hτ, hj, dep3, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, dep3, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.InrD.submatId β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [matrixEqCard_5]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.addBoundPowPosLe, hN.leTransOnePosLe]
    calc n * K.S.κ * (Fintype.card (InrD dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.mulLeLam (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]
theorem depEqMatrixDep {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : InrD dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.InrD.matDep β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]
theorem depLeLam (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (N : ℕ) (s t : InrD dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.starPos
  have hc : (Fintype.card (InrD dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : mat2 dep, (1 : ℝ) = 2 * Fintype.card (InrD dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine cBound_8 K.S _ _ (fun _ : mat2 dep => (N : ℝ)) ?_ (by have := hN.lamStrictBd; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : mat2 dep × Fin n → ℝ≥0) ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.InrD.matDep β then (N : ℝ) else 0 := Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤ N * (if (j : ℕ) = G.InrD.matDep β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (depEqMatrixDep dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := sumLeC (Nat.cast_nonneg N) _
    · have hs : ∑ _x : mat2 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (InrD dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) :=
            mul_le_mul hN.mulLeLam (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : mat2 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _α : mat2 dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => depEqMatrixDep dep hst α.1 α.2 j).trans (sumLeC zero_le_one _)
      _ = 2 * Fintype.card (InrD dep) := hcard
      _ ≤ 2 * K.Q := by linarith
end Laws
theorem depPderivGt : DepCondHeightTransferCond_5 := by
  intro _ hLtAux_13 A d n ι _ _ K dep τ hN hS
  have pderivGt := hLtAux_13 K dep τ hN hS
  exact ⟨depLeLam_3 K dep τ hN hS, depLeLam_2 K dep τ hN hS, depLeLam_4 K dep τ hN hS pderivGt,
    depLeLam_5 K dep τ hN hS pderivGt, fun N s t hst => depLeLam K dep τ hN hS N s t hst⟩
end Arithmetic.E.UFRep
end
end
/- P.M91185 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.UFRep
open APF
theorem powEq_50 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJA]
  congr 1
  ring
theorem powBoundAux_1008 {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (htwAux : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := htwAux
    _ ≤ w ^ k := le_self_pow₀ hw hk
theorem powBoundAux_1451 {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (htwAux : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := htwAux
    _ ≤ w ^ k := le_self_pow₀ hw hk
theorem mulLePow_52 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith
theorem powLeMul_31 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith
theorem powLeMul_24 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith
theorem powBoundAux_530 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith
theorem powStrictBound_20 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith
theorem factorialBoundPowBound : SubmodCondArith_4 := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨hPowEqLeTrans_33, hlam, hSizes_3, hSizes_2, hexpAux⟩ := pb S b C J t Q hP
  have hByEq_5 : (20 : ℝ) ≤ J := hP.facBd.hJBound
  have hJ0Aux : 0 ≤ J := by linarith
  have hIdealEqBy : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [powEq_50 hJ0Aux]; norm_num
  have hvAux : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [powEq_50 hJ0Aux]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [powEq_50 hJ0Aux]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [powEq_50 hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hValuePos_35 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [powEq_50 hJ0Aux]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg hJ0Aux _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg hJ0Aux _)
  have isLtAux_6 : (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.ratFuncSubmodule]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux _)
  rw [hu] at hρ hSizes_2 hSizes_3
  rw [hvAux] at isLtAux_6
  generalize J ^ (1 / 20 : ℝ) = w at hu hvAux hD hpi hValuePos_35 hw0 hρ isLtAux_6 hSizes_2 hSizes_3
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.hLe_4
  have hq1Aux : (1 : ℝ) ≤ Q := by linarith
  have hq0Aux : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.hPowBd14
  have ht1Aux : 1 ≤ t := by linarith
  have ht0Aux : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.facBd.hBBd2
  have hPowEqPowLePowRight_115 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ ht1Aux (by omega)).trans hSizes_2
  have htwAux : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ ht1Aux (by norm_num)).trans hPowEqPowLePowRight_115
    exact (pow_le_pow_iff_left₀ ht0Aux hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := ht1Aux.trans htwAux
  have hPosIffNeZero : 0 < w := by linarith
  have hLamNonneg_2 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamEqLeMulOfOneLeRight_2 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right hLamNonneg_2 (one_le_pow₀ ht1Aux)).trans hSizes_3
  have real60 : (Q : ℝ) ^ 200 ≤ J := by
    rw [hValuePos_35]; exact powBoundAux_1451 hq1Aux le_rfl ht htwAux hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have hPowerSeriesDistinct_2 : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ ht0Aux htwAux 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [hValuePos_35]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have hPowEqFieldSimp_3 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have hExpEqBy_60 : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexpAux 20
  refine
    { hLe_4 := hP.hLe_4
      nStrictBound := hP.nStrictBound
      addBd6 := hP.addBd6
      hJBound := ?_
      powBd15 := ?_
      zilberHeights := ?_
      eXA := ?_
      tr := ?_
      lamBinEnt := ?_
      low := ?_
      lamBinEntropy_2 := ?_
      logBd := ?_
      arithmeticOrder := ?_
      logDetEqMax := ?_
      sizes := ?_
      subA := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ hq1Aux (by norm_num)).trans real60
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hq1Aux (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ ht1Aux (by norm_num)
      _ ≤ S.lam := hlam
  · obtain ⟨k1A, k2A, -, k4⟩ := hP.num.zilberHeights
    exact ⟨k1A, k2A, k4⟩
  ·
    show 0 ≤ S.eXA ∧ S.eXA * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.eXA
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.addBd6
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, mulLePow_52 hn hq1Aux⟩
    have hPowEq_137 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      powBoundAux_1008 (by linarith) hq1Aux (by norm_num) ht le_rfl ht1Aux (by norm_num)
    calc S.eXA * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ)     ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left hPowEq_137 hLamNonneg_2
  ·
    show S.algIndepEqZero ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have hNodes : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ hq1Aux (by norm_num)).trans real60).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold Frobenius.algIndepEqZero
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        powBoundAux_1008 (by linarith) hq1Aux (by norm_num) ht htwAux hw1 (by norm_num)
      calc 8 * (S.ratFuncSubmodule : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [hValuePos_35, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity)     (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q     : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) hNodes
  ·
    show 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have hPowEqOneLePow : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      powBoundAux_1008 (by linarith) hq1Aux (by norm_num) ht le_rfl ht1Aux (by norm_num)
    calc 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ ht0Aux htwAux 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [hValuePos_35]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.ratFuncSubmodule ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.TrdegOverCondition ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := powBoundAux_1451 hq1Aux (by norm_num) ht htwAux hw1 (by norm_num)
    have memComplSingletonIff_4 : (Q : ℝ) ^ 60 ≤ w ^ 18 := powBoundAux_1451 hq1Aux (by norm_num) ht htwAux hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.ratFuncSubmodule]
      apply Nat.le_floor
      push_cast
      rw [hvAux]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.TrdegOverCondition]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [hValuePos_35]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ hLamEqLeMulOfOneLeRight_2
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hByEq_2 : S.lamBinEntropy_2 = 4 * (J ^ 3 + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold Frobenius.lamBinEntropy_2; rw [hP.num.TrdegOverCondition, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [hByEq_2]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg hPowerSeriesDistinct_2 (sq_nonneg _)))) (by positivity)
    · rw [hByEq_2, div_le_iff₀ (by positivity), mul_comm (J ^ 6), hPowEqFieldSimp_3]
      have idealCond : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans idealCond
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, hPowEqFieldSimp_3]
      have memComplSingletonIff : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ hq1Aux (by norm_num)).trans real60).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have relIndexAux_2 : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ hq1Aux (by norm_num)).trans real60
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := powStrictBound_20 hByEq_5
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.real18 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have hPowEqPowBound_26 : (Q : ℝ) ^ 60 ≤ w ^ 390 := powBoundAux_1451 hq1Aux (by norm_num) ht htwAux hw1 (by norm_num)
      have hwne : w ≠ 0 := hPosIffNeZero.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← hValuePos_35]; exact hExpEqBy_60
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos hIdealEqBy _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact powLeMul_31 (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.real18]
      exact powLeMul_24 hP.facBd.hPowBd14.2.1 ht0Aux
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.real18 ∧ t ^ 2 + S.real18 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ insertRange_3 J t Q ∧ insertRange_3 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [hValuePos_35]
      exact (pow_le_pow_left₀ ht0Aux htwAux 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have addBd7 : t ^ 2 + 11 * t ≤ t ^ 3 := powBoundAux_530 hPowEqLeTrans_33
    refine ⟨sq_nonneg t, by rw [hP.num.real18]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.real18, le_div_iff₀ (by positivity)]
      have relIndexAux_2 : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ hq1Aux (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold insertRange_3
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        powBoundAux_1008 (by linarith) hq1Aux (by norm_num) ht le_rfl ht1Aux (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ ht1Aux (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → insertRange_3 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := hP.num.subA P hPW
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have hLamEqDivEqMulInv : (S.lam : ℝ) ≤ J := by
      rw [hValuePos_35]; exact hLamEqLeMulOfOneLeRight_2.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg_2 hLamEqDivEqMulInv 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.hLe_4
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have hValueEqZero_38 : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ hq1Aux (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
        _ ≤ w ^ 2 := hSizes_2
    · push_cast
      rw [hD, hValuePos_35]
      have dep131 : (Q : ℝ) ^ 122 ≤ w ^ 15 := powBoundAux_1451 hq1Aux (by norm_num) ht htwAux hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring
end Arithmetic.E.UFRep
end
end
/- P.M73982 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
theorem addLeLam_3 {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P) (ht : 8 * P ≤ t)
    (hlam : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) (hR0Aux : 0 ≤ R) : 2 + √(12 * R + 8) ≤ lam / P := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 20 := ⟨b - 20, by omega⟩
  have ht1Aux : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have cofNorm : 1 ≤ t ^ (c + 20 + 16) := one_le_pow₀ ht1Aux
  have hsq : t ^ (c + 20 + 16) * t ^ 4 ≤ t ^ (c + 20) * t ^ (c + 20) := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ ht1Aux (by omega)
  have hMDivisibility : 64 * P ^ 2 ≤ t ^ 2 := by nlinarith
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    have e : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    have : 64 ≤ t ^ 2 := by nlinarith
    nlinarith
  have hTranscendentalDistinct_2 : 0 ≤ t ^ (c + 20) := by positivity
  have hbig : (12 * R + 8) * (P * 2) ^ 2 ≤ lam ^ 2 := by
    have h1 : 12 * R + 8 ≤ 20 * t ^ (c + 20 + 16) := by linarith
    have h2 : (12 * R + 8) * (4 * P ^ 2) ≤ 20 * t ^ (c + 20 + 16) * (4 * P ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 80 * P ^ 2 * t ^ (c + 20 + 16) ≤ t ^ 4 * t ^ (c + 20 + 16) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h5 : t ^ (c + 20) * t ^ (c + 20) ≤ lam * lam := mul_le_mul hlam hlam hTranscendentalDistinct_2 (hTranscendentalDistinct_2.trans hlam)
    nlinarith
  have hs : √(12 * R + 8) ≤ lam / P / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hTranscendentalDistinct_2.trans hlam; positivity, ?_⟩
    rw [div_div, div_pow, le_div_iff₀ (by positivity)]
    exact hbig
  have hl : 2 ≤ lam / P / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have : t ≤ t ^ (c + 20) := le_self_pow₀ ht1Aux (by omega)
    linarith
  have e : lam / P = lam / P / 2 + lam / P / 2 := by ring
  linarith
theorem lamBound_36 {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k) (hn : 0 ≤ n)
    (hnk : n * (4 * P ^ 2) ≤ k) (hlam : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have hLamNonneg_2 : 0 ≤ lam := by linarith
  have h1 : lam * √(n / k) ≤ lam * (1 / (2 * P)) := mul_le_mul_of_nonneg_left hs hLamNonneg_2
  have h2 : 1 ≤ lam * (1 / (2 * P)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam * (1 / (2 * P)) + lam * (1 / (2 * P)) := by field_simp; ring
  linarith
theorem powLeMul_23 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R) (hR : 0 ≤ R)
    (inl57 : 0 ≤ τ) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have hA : 0 ≤ 4 * m * (R + 1) := mul_nonneg (by linarith) (by linarith)
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a1 : 4 * m * (R + 1) * τ ≤ 4 * m * (R + 1) * 1 := mul_le_mul_of_nonneg_left hτ hA
    have a2 : 4 * m * (R + 1) * 1 ≤ 4 * m * (R + 1) * m := mul_le_mul_of_nonneg_left hm hA
    have a3 : 0 ≤ 4 * m ^ 2 * (R + 1) := by nlinarith
    have a4A : 4 * m ^ 2 * (R + 1) * 1 ≤ 4 * m ^ 2 * (R + 1) * k := mul_le_mul_of_nonneg_left hk a3
    nlinarith
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hinAux : m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k ≤ (m * √(12 * R + 8)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  have hsq := Real.sqrt_le_iff.2 ⟨mul_nonneg hm0 (Real.sqrt_nonneg _), hinAux⟩
  calc 2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k)
      ≤ m * (2 + √(12 * R + 8)) := by nlinarith
    _ ≤ m * e := mul_le_mul_of_nonneg_left he hm0
theorem expLePow_5 {t J H x : ℝ} (ht : 4000 ≤ t) (hJA : 1 ≤ J) (hexpAux : Real.exp (-t) ≤ J⁻¹)
    (hH : H ≤ t) (hx : x ≤ -t ^ 2) : H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)
  linarith
theorem powBoundAux_400 {u : ℕ} {J : ℝ} (hJA : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    unfold ht
    simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)
end Arithmetic.E.UFRep
end
end
/- P.M27578 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
theorem indepTop (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) : SubmodCondCond_2 :=
  arithmeticAux_119 hV hW hR WinWt.Indep.arithmeticCond_31 WinWt.Indep.locAux_31 WinWt.AtTopHQ.subMass WinWt.TranscendentalEval.arithmeticFilter_3
    WinWt.Top.arithmeticFilter WinWt.Top.haMatrix WinWt.FilterPrimesPrimes.submodCond_23 WinWt.FilterPrimesPrimes.submodCond_21 WinWt.MatAlg.hBCard
    WinWt.MatAlg.hyHB WinWt.MatAlg.resAux_12 WinWt.MatAlg.evalBoundDist WinWt.FilterPrimesPrimes.submodCond_19 WinWt.MatAlg.resAct
end Arithmetic.E.UnivFilterH
end
/- P.M83757 -/
section
namespace Arithmetic.A
theorem arithmeticAux_39 : Arithmetic.modularCard.CardPrimeCond :=
  hcertSubfield submodSubgroupEquiv haveICharP arithmeticAux_125 outPrime_27
    (hESubmodUniv haveICharP truncateAux_3 outPrime_21 submodAux_440 outPrime_27 arithmeticLe
      grpOverSubfield)
    finrankBoundLeRfl depthAux_2 subfieldSubgroupEquiv univFilter_46 subfieldGrpOver univFilter_28
end Arithmetic.A
end
/- P.M55892 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPrimesCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem midMem {L : Type} [CRL L] (v : GeoPlace L) (x0 x1 z : L2F L) (m : ℝ≥0) (X c : ℝ)
    (hClBallMem : radius x0.negShift = X) (hX1 : radius x1.negShift = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hClBallMem ▸ valNN _
  have m0 : (0 : ℝ) ≤ m := m.2
  have opTgt : dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) ≤ 2 * m := by
    refine (v.intgIdL _ _).1.trans ?_
    rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE]
    have h : dist x0.negShift z.negShift ≤ 2 := (L2F.distBd2 v.totalRank_eq_one x0 z).trans ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.isUnitIffEval (m • x0)) L2Pt.o = m * X := by rw [v.dist5, L2F.eqNeSimpEq, RMA.val3, hClBallMem]
  have ho : dist (v.isUnitIffEval (m • z)) L2Pt.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0)) L2Pt.o, dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0))]
  have hvol := (v.intgIdL (m • z) (m • z)).2.1
  have limTop := (v.matEqDist (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.isUnitIffEval (m • z)) = m * v.b x1 (v.isUnitIffEval (m • z)) := by
    have h := v.natAbsEqMul m 0 x1 (v.isUnitIffEval (m • z))
    rwa [L2F.natAbsEqX] at h
  rw [bs, L2F.eqNeSimpEq, RMA.val3, hX1] at limTop
  have d0 := dist_nonneg (x := v.isUnitIffEval (m • z)) (y := L2Pt.o)
  have sq : dist (v.isUnitIffEval (m • z)) L2Pt.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1))]
theorem kposIsCoprimeZeroLeft (oneInfty2 : SubmodCond_14) (onePtD : SubmodSupportMonomCond) (submodCond_69 : SubmodCond_18) : SubmodPrimesCond := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have valuationBound_17 : F.SrLam (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hAlgClosId2 := oneInfty2 F (0, 1) valuationBound_17
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.stepBd2 F.E (by simpa [atTopElim] using hAlgClosId2)
  have hCardLeR : F.E.sumR = k * ρ := by simp [BinFm.Data.sumR, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.lab]; exact d.actAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq, Datum.suppLeUniv]
    push_cast
    ring
  dsimp only
  have hIsCoprimeOneRightEq : F.SrLam ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hKposAux := oneInfty2 F ((u : ℤ), 1) hIsCoprimeOneRightEq
  obtain ⟨powMemSubmod_2, isIntegralAux_15, -, -⟩ := onePtD F S (0, 1) hy valuationBound_17
  obtain ⟨z, sr8, -, totalDegreeEqElim, isIntegralAux⟩ := TransIsLtOne.exAlgRange d powMemSubmod_2 ((k : ℝ≥0)⁻¹)
  have hSupportMonomEqBy : BinFm.IntStep z (ρ + 1) := by
    have h := isIntegralAux _ isIntegralAux_15
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [atTopElim] using hKposAux) sr8 hSupportMonomEqBy
  have addBd2 := BinFm.addBd2 A.mass F.E.toData hk 1 (by simp) (by simpa [atTopElim] using hAlgClosId2) k (by simp) (by positivity) z (ρ + 1) hSupportMonomEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at addBd2
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have e0 : F.fiber (0, 1) = F.E.rHBd (0, 1) := by simp only [Datum.fiber, atTopElim, Int.cast_zero, Int.cast_one]
  have e1 : F.fiber ((u : ℤ), 1) = F.E.rHBd (((u : ℤ) : ℚ), 1) := by simp only [Datum.fiber, atTopElim, Int.cast_one]
  have hDistEq_12 : dist z ((k : ℝ≥0)⁻¹ • F.E.rHBd (0, 1)) ≤ 2 := by rw [← e0]; exact totalDegreeEqElim
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (F.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift ≤
      (F.E.h A.mass).matUnder 1 z (ρ + 1) - z.mom1 * ∑ v, (F.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans hDistEq_12) ContainsSpecialLinearPtsCondition]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((radius (F.fiber (0, 1)).negShift / k) ^ 2 - 2 * (radius (F.fiber (0, 1)).negShift / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (F.fiber ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (radius (F.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (F.E.rHBd (0, 1)).negShift) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.rHBd (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClBallMem : radius ((k : ℝ≥0)⁻¹ • F.fiber (0, 1)).negShift = radius (F.fiber (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1)).negShift = radius (F.fiber (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, submodCond_69 F _ _ hIsCoprimeOneRightEq valuationBound_17, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (midMem (A.pl ℓ) _ _ z m _ _ hClBallMem hX1 totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring
theorem arithmeticFilter_7 : SubmodCondCond_4 := fun _ _ _ oneInfty2 onePtD submodCond_69 => kposIsCoprimeZeroLeft oneInfty2 onePtD submodCond_69
end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPrimesCond
end
end
/- P.M11380 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodLocCond_3
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem sEval (resAux_25 : NeZeroSubmodCond_5) (resAux_22 : NeZeroSubmodCond_4) (submodCond_68 : SubmodCond_29) (hCA : NumFieldFinrankCond_14)
    {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (s : ℤ × ℤ)
    (a : σ × Fin n → ℝ≥0) (e p : ℝ) (P : Nat.Primes) (hP : P ∈ S.W)
    (hn : 0 < n) (hαγ : α ≠ γ) (hk : 0 < k) (hAddLePmin : 2 * k + 8 ≤ S.pmin)
    (hint : SubMem (fun j => a (α, j)) (fun j => a (γ, j)))
    (subgroupEquiv_26 : ∀ (g : sgEquiv) E, ZMod2 ((P : ℕ) ^ n) (submodAux_21 g Z) E p → dist (A.reduceFil P (g • y)) (S.ζ P E a) ≤ e)
    (hnd : ¬ ((P : ℕ) : ℤ) ∣ s.2) (hinj : Function.Injective (fun v => (N v : ZMod P)))
    (hred : dist (A.reduceFil P (F.fiber s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η))
    (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (hE : ZMod2 ((P : ℕ) ^ n) Z E (p - π')) :
    let EsImpl := Function.update E α fun ω => (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω
    let r := radius (S.ζ P E a)
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k (∑ x, (a x : ℝ))
    k * r ^ 2 - μ - δ * r ≤ cPair (A.reduceFil P (F.fiber s)) (S.ζ P EsImpl a) ∧
      dist ((k : ℝ≥0)⁻¹ • A.reduceFil P (F.fiber s)) (S.ζ P EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius (A.reduceFil P (F.fiber s)) ≤ k * r + δ := by
  have hu : ∀ v, dist (A.reduceFil P (F.E.z v))
      (S.ζ P (Function.update E α fun ω => E α ω + (N v : ZMod ((P : ℕ) ^ n)) * E γ ω) a) ≤ e := by
    intro v
    have h1 := resAux_25 ((P : ℕ) ^ n) Z E (p - π') α γ 1 (N v) hE hαγ (by rw [Int.cast_one]; exact isUnit_one)
    have h2 := resAux_22 ((P : ℕ) ^ n) _ (submodAux_21 (F.g v) Z) _ (p - π') π' h1 (submodCond_68 _ _ _ (F.off v))
    rw [sub_add_cancel] at h2
    have h3 := subgroupEquiv_26 (F.g v) _ h2
    simp only [Int.cast_one, one_mul] at h3
    rw [F.lab v]
    exact h3
  exact hCA (P : ℕ) (A.res P) n (S.ζ P) S.κ S.κ₁ S.lam α γ a k (S.srScale2 k (∑ x, (a x : ℝ))) e
    (√(4 * (k * ρ) * S.η)) E N s.1 s.2 (fun v => A.reduceFil P (F.E.z v)) (A.reduceFil P (F.fiber s))
    (S.lam3 P hP) (S.cbA P hP α γ a k hαγ hint hAddLePmin) hn hαγ hk hE.1 hinj hnd hu hred
theorem isUnitZMod_2 (P : Nat.Primes) (n : ℕ) (b : ℤ) (h : ¬ ((P : ℕ) : ℤ) ∣ b) :
    IsUnit ((b : ℤ) : ZMod ((P : ℕ) ^ n)) := by
  have hp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
  have hc : IsCoprime (((P : ℕ) : ℤ) ^ n) b := (hp.coprime_iff_not_dvd.2 h).pow_left
  obtain ⟨u, v, huv⟩ := hc
  have h' := congrArg (Int.cast : ℤ → ZMod ((P : ℕ) ^ n)) huv
  push_cast at h'
  have h0 : ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, mul_zero, zero_add] at h'
  exact ⟨⟨_, _, (mul_comm _ _).trans h', h'⟩, rfl⟩
theorem arithmeticFilter_6 : SubmodCondCond_6 := by
  intro hV hW hR _ _ _ _ hCA injectiveAlgebraMap_26
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, -, -, resAux_25, hRes_10, -, submodCond_68, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, -, hRes_9, -, hRes_7, -⟩ := hW
  obtain ⟨-, -, -, -, -, transferAux_6, -, -, -, transferAux_5, -, -, transferAux_7, -⟩ := hR
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s a e p m T hn hαγ hLoc _ hrep hint hk hpmAux ep3 hT
  obtain ⟨hAddLePmin, hLogEqLogLeLog_2⟩ := hpmAux
  intro δ μ m'
  have h1 := transferAux_7 S Z (fun P E => S.ζ P E a) y e p m hrep (transferAux_5 S a).1 hLoc
  have h2 := injectiveAlgebraMap_26 F S s T ep3 hLogEqLogLeLog_2 hT
  obtain ⟨B, hB, hgood⟩ := hRes_9 S _ _ _ _ h1 h2
  have hB' : (B.card : ℝ) ≤ m' := hB.trans (add_assoc _ _ _).symm.le
  refine ⟨⟨B, hB', fun P hP logHt8 E' hEImpl => ?_⟩, fun m'' hF hcard => ?_⟩
  · obtain ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩ := hgood P hP logHt8
    obtain ⟨E, hE, rfl⟩ := hRes_10 _ Z E' (p - π') α γ s.2 s.1 hαγ (isUnitZMod_2 P n s.2 hnd) hEImpl
    have hc := sEval resAux_25 resAux_22 submodCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE
    dsimp only at hc
    show dist (A.reduceFil P ((k : ℝ≥0)⁻¹ • F.fiber s)) _ ≤ _
    rw [AGG.resE]
    exact hc.2.1
  · obtain ⟨P, hP, ⟨subgroupEquiv_26, hnd, hinj, -, hred⟩, E, hE⟩ :=
      hRes_7 S _ _ (hRes_9 S _ _ _ _ ⟨B, hB', hgood⟩ hF) hcard
    have hc := sEval resAux_25 resAux_22 submodCond_68 hCA F S s a e p P hP hn hαγ hk hAddLePmin hint subgroupEquiv_26 hnd hinj hred E hE
    dsimp only at hc
    obtain ⟨c1, -, c3A⟩ := hc
    have submodSpanAux_53 := (resAux_25 _ Z E (p - π') α γ s.2 s.1 hE hαγ (isUnitZMod_2 P n s.2 hnd)).1
    obtain ⟨EsImpl, hUpdate_14⟩ : ∃ EsImpl, EsImpl = Function.update E α fun ω =>
      (s.2 : ZMod ((P : ℕ) ^ n)) * E α ω + (s.1 : ZMod ((P : ℕ) ^ n)) * E γ ω := ⟨_, rfl⟩
    rw [← hUpdate_14] at submodSpanAux_53 c1
    have hr : radius (S.ζ P E a) = valLtOne S a 0 := (transferAux_6 S P E a a hP hE.1).2.1
    have hrs := (transferAux_6 S P _ a a hP submodSpanAux_53).2.1
    have spanUniv_33 := (S.lam3 P hP).mean _ a submodSpanAux_53
    have hip := L2F.matE23 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P (F.fiber s)) (S.ζ P EsImpl a)
    rw [spanUniv_33, mul_zero, sub_zero] at hip
    have e2 : radius (A.reduceFil P (F.fiber s)).negShift = radius (F.fiber s).negShift := by
      rw [← ResGeo.Lift.res6, AGG.res3]
    rw [hr] at c1 c3A
    refine ⟨c1.trans ?_, (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans ?_⟩
    · rw [← hip, ← e2, ← hrs]
      refine (le_abs_self _).trans ((matLeMul _ _).trans ?_)
      exact mul_le_mul_of_nonneg_left (L2F.rBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _) (valNN _)
    · rw [← AGG.res3 P (F.fiber s)]
      exact c3A
end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodLocCond_3
end
end
/- P.M07680 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPminCond
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem sumEqMul_6 {A : AGG} (d : ArakDeg A) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') :
    ∑ v, d.D (F.E.z v) = k * d.D y := by
  have h : ∀ v, d.D (F.E.z v) = d.D y := by
    intro v
    have e := d.actAbsEq (F.g v)⁻¹ (F.E.fin v)
    rw [F.lab v] at e ⊢
    have back : A.toGsGeo.actFil (F.g v)⁻¹ (F.g v • y) = y := inv_smul_smul (F.g v) y
    rw [back] at e
    exact e.symm
  simp [h]
theorem mulEq_120 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') :
    (F.E.sumR : ℝ) = k * ρ := by
  show ((∑ v, F.E.R v : ℕ) : ℝ) = _
  simp [F.range]
theorem completionEqGoodReduction : SubmodCondCond_3 := by
  intro _hV hW fibreAux_2 backAux_2 hPresheafEq_2
  obtain ⟨-, -, -, -, -, -, -, -, -, primesCard, -, -, filterLeDivIff, filterPrimes_3, -, -, -⟩ := hW
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s T hok hH hT
  obtain ⟨-, hs2Aux, elimNode⟩ := hok
  obtain ⟨evalA2, hEvalCompletionEq_2, hEvalCompletionEq, completionE⟩ := S.hA.goodReduction F.E
  have hCardLeR : (F.E.sumR : ℝ) = k * ρ := mulEq_120 F
  have hsum : ∀ t : Finset Nat.Primes, ∑ P ∈ t, evalA2 P * Real.log (P : ℕ) ≤ 2 * ((k : ℝ) * ρ) * F.suppLeUniv S := by
    intro t
    refine (hEvalCompletionEq t).trans (le_of_eq ?_)
    rw [hCardLeR, sumEqMul_6 d F, F.diteEqLeftConstEq]
    unfold Datum.suppLeUniv
    ring
  have m1 := filterLeDivIff S evalA2 (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) S.η hEvalCompletionEq_2 S.hValuePos_2 hsum
  have hM : ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) = Real.exp (ht s) := by
    unfold ht
    rw [Real.exp_log]
    exact Nat.cast_pos.2 (lt_of_lt_of_le (Int.natAbs_pos.2 hs2Aux) (le_max_right _ _))
  have habs : ∀ x : ℤ, x.natAbs ≤ max s.1.natAbs s.2.natAbs → |(x : ℝ)| ≤ Real.exp (ht s) := by
    intro x hx
    have c : ((x.natAbs : ℕ) : ℝ) ≤ ((max s.1.natAbs s.2.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hx
    rw [Nat.cast_natAbs] at c
    rw [← hM, ← Int.cast_abs]
    exact c
  have diffExp : 0 ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
  have e1 := habs s.1 (le_max_left _ _)
  have e2 := habs s.2 (le_max_right _ _)
  have hb2 : |(s.2 : ℝ)| ≤ Real.exp T := e2.trans (Real.exp_le_exp.2 (by linarith))
  have hbv : ∀ v, |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    intro v
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ H := by
      rw [← Int.cast_abs]
      exact_mod_cast F.le v
    have hm : |((N v : ℤ) : ℝ) * s.2| ≤ H * Real.exp (ht s) := by
      rw [abs_mul]
      exact mul_le_mul aevalAux_81 e2 (abs_nonneg _) (Nat.cast_nonneg _)
    have hsub : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := by
      push_cast
      have a1 := le_abs_self (s.1 : ℝ)
      have a2 := neg_abs_le (s.1 : ℝ)
      have a3 := le_abs_self (((N v : ℤ) : ℝ) * s.2)
      have a4A := neg_abs_le (((N v : ℤ) : ℝ) * s.2)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp (ht s) + H * Real.exp (ht s) := hsub
      _ = Real.exp (Real.log ((H : ℝ) + 1) + ht s) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp T := Real.exp_le_exp.2 (by linarith)
  have prodEqMul := filterPrimes_3 S s.2 T hs2Aux (by push_cast; exact hb2)
  have maxLeMaxRightMap := primesCard S (Finset.univ : Finset (Fin k)) (2 * T)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ (s.1 - N v * s.2) ∧ IsUnit ((s.1 - N v * s.2 : ℤ) : ZMod ((P : ℕ) ^ n)))
    (fun v _ => filterPrimes_3 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimNode v)) (by push_cast at hbv ⊢; exact hbv v))
  obtain ⟨B1A, c1, h1⟩ := m1
  obtain ⟨B2A, c2, h2⟩ := prodEqMul
  obtain ⟨MatDet, c3A, h3⟩ := maxLeMaxRightMap
  refine ⟨B1A ∪ B2A ∪ MatDet, ?_, ?_⟩
  · have u1 := Finset.card_union_le (B1A ∪ B2A) MatDet
    have primrecGtUnpair := Finset.card_union_le B1A B2A
    have hc : ((B1A ∪ B2A ∪ MatDet).card : ℝ) ≤ B1A.card + B2A.card + MatDet.card := by
      have : (B1A ∪ B2A ∪ MatDet).card ≤ B1A.card + B2A.card + MatDet.card := by omega
      exact_mod_cast this
    simp only [Finset.card_univ, Fintype.card_fin] at c3A
    calc ((B1A ∪ B2A ∪ MatDet).card : ℝ) ≤ B1A.card + B2A.card + MatDet.card := hc
      _ ≤ 2 * (2 * ((k : ℝ) * ρ) * F.suppLeUniv S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  · intro P hP hB
    simp only [Finset.mem_union, not_or] at hB
    obtain ⟨⟨hB1, hB2⟩, frameAux_3⟩ := hB
    have q1A : evalA2 P ≤ S.η := h1 P hP hB1
    obtain ⟨q2A, -⟩ := h2 P hP hB2
    have q3A := h3 P hP frameAux_3
    have hP2 : ((s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun e => q2A ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hP1 : ∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod (P : ℕ)) ≠ 0 := fun v e =>
      (q3A v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
    have hp : 2 * (H : ℤ) < ((P : ℕ) : ℤ) := by
      have := (S.hP P hP).1
      omega
    have hinj : Function.Injective (fun v => (N v : ZMod (P : ℕ))) := by
      intro v w e
      have e' : ((N v : ℤ) : ZMod (P : ℕ)) = ((N w : ℤ) : ZMod (P : ℕ)) := e
      have hd : ((P : ℕ) : ℤ) ∣ N w - N v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      obtain ⟨a1, a2⟩ := abs_le.1 (F.le v)
      obtain ⟨b1A, b2A⟩ := abs_le.1 (F.le w)
      have hlt : |N w - N v| < ((P : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
      exact F.inj (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm
    have opTgt := PrimesMass.distRes F.E F.exIsFac P (b := 4 * ((k : ℝ) * ρ) * S.η)
      (fun E' red off => ((completionE P E' red).2 s off).trans (by
        rw [hCardLeR]
        exact mul_le_mul_of_nonneg_left q1A (by positivity))) hinj hP2 hP1
    exact ⟨q2A, hinj, hP1, Real.le_sqrt_of_sq_le opTgt⟩
end Arithmetic.E.PminBigOperatorsTheory.WinWt.SubmodPminCond
end
end
/- P.M44029 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
private theorem relNonneg_3 (A : AGG) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ RLat.rel S T ∧ RLat.rel S T ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  refine ⟨sub_nonneg.2 (RLat.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq hm)
private theorem oneBound_65 (A : AGG) (q : Nat.Primes) (T : A.M.Sub Unit) :
    radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 := (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem addLeMul_13 {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (hK : K.LamLowDepData) :
    4 + 2 * (K.erA 3 * K.J) + 2 * (K.erA 10 * K.J) + K.erA 10 * K.J +
      K.J * (2 * K.erA 60 + 1 + 2 * K.erA 10) + 2 * K.erA 4 * K.J ≤ K.erA 2 * K.J := by
  have hJA := hK.oneBound_6
  have relIndexAux_2 := hK.oneBound_7 (i := 60) (by norm_num)
  have a₁ := hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.mulBoundAux_6 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.mulBoundAux_6 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.mulBoundAux_6 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.erA 3 + 2 * K.erA 4 + 5 * K.erA 10 + 7 * K.erA 60 ≤ K.erA 2 := by
    linarith [hK.valPos4 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJA)
  have hprodA := mul_nonneg (sub_nonneg.2 relIndexAux_2) (zero_le_one.trans hJA)
  nlinarith
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem cornerDep : DepCondLiouvilleCond_4 := by
  intro varArith liouvilleAux liouvilleAux_2 liouvilleAux_9 liouvilleAux_44 liouvilleAux_3 linearIndependentFintypeCardLe liouvilleAux_10 liouvilleAux_21 corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz rulesAux_11 hω hValueEqZero_44 hx hx' htLeRk hEvalLeSingle hCutEqMin
  obtain ⟨p, hTwist, hTwist_2, hTwist_3⟩ := rulesAux_11
  have hJ0Aux : 0 ≤ K.J := hK.valuePos_3.le
  obtain ⟨y', hLogEqHdist, hsub⟩ := corner a hK hS V (fun β => ω (G.InrD.submatId β)) (fun β => hω _)
  have hLeTransEq_102 : saMvP2 x ≤ K.Q := le_trans (Nat.le_add_right _ _) htLeRk
  have hLeTransEq_112 : saMvP2 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) htLeRk
  have hBallMembership_2 := (liouvilleAux_10 a hK hS V x hx hLeTransEq_102).1
  have hAlgebraMapNeNeEq := (liouvilleAux_10 a hK hS V x' hx' hLeTransEq_112).1
  have hrep := (V.rep 0 (fun β => ω (G.InrD.submatId β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have hMatrixEq_68 := liouvilleAux_2 K hK (mat2 dep)
  have hMonoEq_38 := hMatrixEq_68.mono a.F _ _ _ (K.erA 50) _ 10 _ (K.Q ^ 10) hrep (hK.powLeLeOneInvPosLe (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.oneLePow 10)
  have logAux_154 := hTwist_2 _ hMonoEq_38
  have hELeL : ∀ T, poly2 d a.q a.Λ T + K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 fun β => ω (G.InrD.submatId β)).negShift -
      K.erA 10 * K.J ≤ poly2 d a.q p T := by
    intro T
    have hΛ := (varArith.exact.t3A A d a.q a.Λ a.intE).1 T 1
    have hp := (varArith.exact.t3A A d a.q p hTwist).1 T 1
    simp only [logAux_2, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := logAux_154.2 (L2F.ofLatEl T)
    have hn := mul_le_mul_of_nonneg_left (oneBound_65 A a.q T)
      (mul_nonneg (hK.valPos4 10).le hJ0Aux)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      poly2 d a.q p T ≤ K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 fun β => ω (G.InrD.submatId β)).negShift + K.erA 3 * K.J := by
    rintro T (rfl | rfl)
    · exact liouvilleAux_21 a hK hS V ω p (x ⊔ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
    · exact liouvilleAux_21 a hK hS V ω p (x ⊓ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
  have equivFin5 := hTwist_3 z hz hValueEqZero_44
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.InrD.submatId β)) (V.x 0 fun β => ω (G.InrD.submatId β)) ≤
      2 * K.erA 60 + 1 := by
    have h₁ := hMatrixEq_68.mv a.F _ _ _ _ _ (a.mv z) a.hElimGt.1 hrep
    have h₂ := hMatrixEq_68.off _ (G.rkE dep z a.F) _ _ _ 99 _ (a.submodMatrixDep z hz) h₁
    have h₃ : K.ssrMvP a.F (G.wt dep 0 fun β => ω (G.InrD.submatId β)) (a.mv z • V.x 0 fun β => ω (G.InrD.submatId β))
        (K.erA 60) 99 1 := by
      have := (liouvilleAux_9 K a.F z 0 (fun β => ω (G.InrD.submatId β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have hfam := (liouvilleAux_44 K hK a.F a.F a.wittVec4 1 a.hElimGt (fun α => (a.size α).2)
      (liouvilleAux K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hmarkedImpl := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hmarkedImpl
      omega
    have hd := liouvilleAux_3 K hK a.F _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.subA 0 (fun β => ω (G.InrD.submatId β)) γ).2
  have hEval_5 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.InrD.submatId β)).step ((V.subMemL 0 (fun β => ω (G.InrD.submatId β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.InrD.submatId β), γ⟩ =
        (V.x 0 fun β => ω (G.InrD.submatId β)).step ((V.subMemL 0 (fun β => ω (G.InrD.submatId β)) γ : ℤ) : ℝ) := by
      simp only [DepPrimesMatrixDepData.DepSubMembershipFinDepData.val, a.exFilter]
      exact A.act.one Unit _
    rw [← e]
    exact hCutEqMin
  have hIB := linearIndependentFintypeCardLe d K.J ((V.subMemL 0 (fun β => ω (G.InrD.submatId β)) γ : ℤ) : ℝ) (K.erA 3 * K.J)
    (K.erA 10 * K.J) (K.erA 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.InrD.submatId β)) y'
    (x.eval V.val) (x'.eval V.val) hBallMembership_2 hAlgebraMapNeNeEq hTwist hJ0Aux hEval_5 (hsub _ hEvalLeSingle) heU hELeL equivFin5
  obtain ⟨hr0, hr1⟩ := relNonneg_3 A a.q (x.eval V.val) (x'.eval V.val)
  have hXEq_4 : a.matDep2 0 (x'.eval V.val) = poly2 d a.q a.Λ (x'.eval V.val) := by
    simp [DepPrimesMatrixDepData.matDep2, a.exFilter]
  have hEvalEqPoly : a.matDep2 z (x.eval V.val) = poly2 d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.subMemL 0 (fun β => ω (G.InrD.submatId β)) γ : ℤ) : ℝ) * RLat.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) + 2 * K.erA 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0Aux) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.valPos4 4).le) hJ0Aux) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hLogEqHdist (by norm_num : (0 : ℝ) ≤ 2))) hJ0Aux
  have hE := addLeMul_13 hK
  rw [hXEq_4, hEvalEqPoly]
  linarith
end Arithmetic.E.UFRep
end
end
/- P.M77599 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {q : Nat.Primes}
private theorem distBound_95 (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.pl q).totalRank_eq_one y y') (Nat.cast_nonneg m)
private theorem distBound_99 (g : sgEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y) = (A.pl q).isUnitIffEval ((m : ℝ≥0) • (g • y)) :=
    (AGG.placeEq (A := A) q g ((m : ℝ≥0) • y) y ((A.pl q).isUnitIffEval y)).1.symm.trans
      (congrArg (A.pl q).isUnitIffEval (A.toGsGeo.sgAbsEq g (m : ℝ≥0) y))
  rw [h]
  exact distBound_95 m (g • y) y
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem depLoc : DepCondCond_9 := by
  intro varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14
  intro A d n ι _ _ K dep τ hK hS R q m hG
  have hDepEq_6 := liouvilleAux K dep τ hK hS
  have fderivAux_19 := liouvilleAux_4 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hbig : ∀ α, K.realAux_2 ≤ logLeRk2 K dep α := fun α => (hDepEq_6.size α).2
  have hfam : FamA K.S R.Z (10 * K.π) 0 :=
    (liouvilleAux_44 K hK R.Z R.Z (logLeRk2 K dep) 1 R.hElimGt hbig hDepEq_6.card.1).2.1
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hLeRflEq_3 : 1 ≤ K.erA 60 := hK.oneBound_7 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := liouvilleAux_14 K dep τ hK hS q R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59) hloc (div_nonneg hK.arithmeticOrder.1.le (hK.powBd2 20).le)
      (mul_nonneg hm (hK.valPos4 59).le) hG.step
    have hB := (liouvilleAux_13 R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.homCoords q m) hL
    have h5 := liouvilleAux_3 K hK R.Z (aevalEqCoeff K dep τ) (depAux_5 K dep τ) R.y₀ R.yp (K.erA 60) (K.erA 60) 100 100 1 1
      hfam R.depAux_9 R.toPDet.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, fderivAux_19.topE]
    have hd : dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.homCoords q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1)) :=
      (distBound_95 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.erA 59) = m * K.erA 44 := by
      rw [mul_left_comm, hK.powEq_4 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2Aux : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.powLeF (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.erA 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hLogEq_13 : K.erA 44 ≤ K.lam := (hK.powLeLeOneInvPosLe (i := 0) (j := 44) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have relIndexAux_2 : K.erA 60 ≤ K.lam := (hK.powLeLeOneInvPosLe (i := 0) (j := 60) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2Aux hK.lamStrictBd.le
      linarith [hK.lamBound_3]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.powEq_15 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.powLeF (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.arithmeticOrder.1.le (by norm_num) (by linarith)
    refine (liouvilleAux_13 R.Z (R.homCoords q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmuImpl := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmuImpl]
  ·
    intro g hoff
    have hElimEq_7 : LocMes (R.Z ∘ Sum.inl) (logLeRk2 K dep ∘ Sum.inl) 0 :=
      varArith.var.1 R.Z (logLeRk2 K dep) 0 R.hElimGt ⟨Sum.inl, Sum.inl_injective⟩
    have hFamEq_2 : FamA K.S (R.Z ∘ Sum.inl) (10 * K.π) 0 :=
      (liouvilleAux_44 K hK (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) (logLeRk2 K dep ∘ Sum.inl) 1 hElimEq_7
        (fun α => hbig (Sum.inl α)) hDepEq_6.card.2.1).2.1
    have h1 := (liouvilleAux_2 K hK (DepMatrixCarrier K dep)).mv (R.Z ∘ Sum.inl) (rangeInclusionDep K dep τ) R.y₀ (K.erA 60) 100 1 g
      (fun α => hloc (Sum.inl α)) R.inlDep
    have h2 := (liouvilleAux_2 K hK (DepMatrixCarrier K dep)).off _ _ _ _ _ 99 _ hoff h1
    have h3 := liouvilleAux_3 K hK (R.Z ∘ Sum.inl) (rangeInclusionDep K dep τ) (rangeInclusionDep K dep τ) (g • R.y₀) R.y₀ (K.erA 60) (K.erA 60)
      99 100 1 1 hFamEq_2 h2 R.inlDep (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.erA 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (distBound_99 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := liouvilleAux_3 K hK R.Z (aevalEqCoeff K dep τ) (aevalEqCoeff K dep τ) R.y₀ R.y₀ (K.erA 60) (K.erA 60) 100 100 1 1
      hfam R.depAux_9 R.depAux_9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ radius R.y₀.negShift := by
      have h := dist_nonneg (x := (A.pl q).isUnitIffEval R.y₀) (y := L2Pt.o)
      rwa [GeoPlace.dist5] at h
    have hgd : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
    have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.logDetEqMax.1]
    have hLamEq_6 : K.erA 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J := by
      refine mul_le_mul_of_nonneg_right ?_ hK.valuePos_3.le
      have h1 : K.erA 73 ≤ K.lam := (hK.powLeLeOneInvPosLe (i := 0) (j := 73) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have h2 := hK.powLeF (i := 0) (j := 8) (by norm_num)
      rw [pow_zero, mul_one] at h2
      nlinarith [hK.lamStrictBd]
    unfold LogDistCond DepSmDep.homCoords
    rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * radius R.y₀.negShift) = (m * Real.log (q : ℕ)) * radius R.y₀.negShift := by ring
      _ ≤ K.L * radius R.y₀.negShift := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.valuePos_8.le
      _ = K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 73 * K.J := by rw [mul_add, RealDep.LamLowDepData.mulEqAdd_2]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by linarith [fderivAux_19.all]
end Arithmetic.E.UFRep
end
end
/- P.M27258 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
theorem distBound_98 {A : AGG} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.pl q).totalRank_eq_one x y) (Nat.cast_nonneg m)
theorem distEq_82 {A : AGG} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RMA.distE, NNReal.coe_inv, NNReal.coe_natCast]
theorem distLeMul_26 {A : AGG} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distEq_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Aux he zero_le_one (by linarith : (0 : ℝ) ≤ k)]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem varArithVar : HeightTransferDepCondCond_2 := by
  intro varArith liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHZLocVarArith, hZLoc⟩ := varArith.var
  have hN := hK.num
  obtain ⟨h, arithmeticCond_166, parAux_21⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, parAux_21⟩ := parAux_21
  refine ⟨B, hB, fun q hqW coeffAux_55 m hMatBd hJA => ?_⟩
  have hstepA := parAux_21 q hqW coeffAux_55 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have hPowEqExp_3 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have finsuppSingle_53 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.realAux_2) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hPowEqExp_3, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.realAux_2) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.powBd2 60), mul_comm]
      exact hN.arithmeticOrder.2.1
    have h3 := hN.powBoundAux_20 hN.arithmeticOrder.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.arithmeticOrder.1.le (hN.powBd2 60).le
    rw [mul_assoc]
    linarith
  have elimAux_171 := hc.hElimGt
  have computableAux_145 := hHZLocVarArith Z z 0 elimAux_171 α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := hZLoc Z (sm42 Z α γ 1 (u : ℤ)) z 0 _ elimAux_171 computableAux_145
  have oneInfty2 : saMvP (submodAux_21 g Z) (sm42 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold saMvP at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.arithmeticOrder.1.le (hN.oneLeLam 20)
  have hSubmodEqBy_23 : saMvP (submodAux_21 g Z) (sm42 Z α γ 1 (u : ℤ)) K.π := by
    unfold saMvP at oneInfty2 ⊢
    linarith
  have happ : eNNRealId (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = sm42 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [eNNRealId, sm42, hu]
    · simp [eNNRealId, sm42, hβ]
  refine ⟨g, happ ▸ oneInfty2, ?_⟩
  have hk1Aux : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.erA 60 := hN.oneBound_7 le_rfl
  have hL := liouvilleAux_2 K hN σ
  have saturatedFam := liouvilleAux_44 K hN Z (sm42 Z α γ 1 (u : ℤ)) z g elimAux_171 hc.facBd hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.ssrMvP Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.erA 60) 100 1 :=
    hL.cardGt2 Z a y (K.erA 60) 100 hc.cardGt2 hc.residueEqZero
  have hSubmodEq_64 : sm42 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [sm42]
    · simp [sm42, hβ]
  have h0 : K.ssrMvP Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.erA 60)) 98 2 := by
    have := arithmeticCond_166 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [hSubmodEq_64] at this
  have d0 := liouvilleAux_3 K hN Z _ _ _ _ _ _ 100 98 1 2 saturatedFam.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have A0A : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.erA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [hPowEqExp_3]
    exact Real.exp_le_exp.2 hJA
  have hU := arithmeticCond_166 u hu_le
  have hgy : K.ssrMvP (sm42 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.erA 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ hSubmodEqBy_23 (hL.mv Z _ _ _ _ _ g elimAux_171.1 hy)
  have d1 := liouvilleAux_3 K hN (sm42 Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (saturatedFam.2.2 hSubmodEqBy_23) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.sgAbsEq g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.erA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuImpl : g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y) = (A.pl q).isUnitIffEval ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.placeEq q g ((m : ℝ≥0) • y) 0 ((A.pl q).isUnitIffEval 0)).1]
    exact congrArg _ (A.sgAbsEq g _ y)
  have e1 := (distBound_98 q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3A := (distBound_98 q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left A0A (Nat.cast_nonneg m))
  rw [dist_comm] at e3A hstepA
  have hMulLeMulOfNonnegLeftEq_5 := mul_le_mul_of_nonneg_left (hN.mulBoundAux_6 (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.erA 60 := mul_nonneg (Nat.cast_nonneg m) (hN.valPos4 60).le
  rw [hnuImpl]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.erA 60) + m * K.erA 60 + m * (4 * K.erA 60) := add_le_add (add_le_add e1 hstepA) e3A
    _ ≤ m * K.erA 59 := by linarith
end Arithmetic.E.UFRep
end
end
/- P.M22125 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeA : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeA)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _
theorem varArithDep_4 : DepCondCond_6 := by
  intro varArith hDepEq_6 coeUnitOfCoprime saturatedFam A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar, -, -, -, -,
    submodCond_68, -, varArithVar_2, -⟩ := varArith.var
  obtain ⟨-, -, -, -, -, -, hFilterEq_6, -⟩ := varArith.cardBd
  have pderivGt := hDepEq_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have elimAux_171 : LocMes (R.Z ∘ Sum.inr) (logLeRk2 K dep ∘ Sum.inr) 0 :=
    hDep_7 R.Z (logLeRk2 K dep) 0 R.hElimGt Function.Embedding.inr
  obtain ⟨B, hB, hallAux⟩ := (saturatedFam K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (logLeRk2 K dep ∘ Sum.inr) 1 elimAux_171
    (fun α => (pderivGt.size (.inr α)).2) pderivGt.card.2.2).1
  have hDepGt : saMvP (fun β ω => eNNRealId (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algMap K dep τ β) ω) (submodAux_21 g R.F)
      (K.π / 4) :=
    submodCond_68 _ _ _ (hDep_8 _ _ _ hoff fun β v => v (algMap K dep τ β))
  refine ⟨insert q B, ?_, fun P hP logHt8 => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have realAux_31 : P ≠ q := fun e => logHt8 (e ▸ Finset.mem_insert_self q B)
  have hMemInsertOfMemEq : P ∉ B := fun h => logHt8 (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, dist12⟩ := hallAux P hP hMemInsertOfMemEq
  obtain ⟨E, hE, hind⟩ := hFilterEq_6 _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.dependsOnInr α) R.disjointSpan dist12
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := isUnitZMod_3 realAux_31 n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : InrD dep → (DepMatrixCarrier K dep → ℤ) → ℤ := fun β => (sl.hDepEq_3 (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : ResGeo.ExpDep.SzCarrier2 R.I → DepMatrixCarrier K dep → ℤ := fun c x => R.Z (.inl x) (extendZero R.I c)
  let w : mat2 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ rangeInc K τ (G.InrD.submatId α.1)
  let s : ResGeo.ExpDep.SzCarrier2 R.I → mat2 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : ResGeo.ExpDep.SzCarrier2 R.I → (mat2 dep → ZMod ((P : ℕ) ^ n)) ≃ (mat2 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := ResGeo.Indep.mvPDvdEval hE.1 hind e
  let E₁ : mat2 dep → MSS → ZMod ((P : ℕ) ^ n) := fun α ω => e (ResGeo.smSz R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((eNNRealId (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algMap K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.hDepEq_3 (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (ResGeo.smSz R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => ResGeo.ExpDep.smSzE (R.dependsOnInl x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (ResGeo.smSz R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (ResGeo.smSz R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((eNNRealId (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algMap K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (algMap K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (ResGeo.smSz R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have hCoeffMemBd : ZMod2 ((P : ℕ) ^ n) (fun β ω => eNNRealId (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algMap K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have monic35 : ZMod2 ((P : ℕ) ^ n) (submodAux_21 g R.F) E₁ (K.π + K.π / 4) := resAux_22 _ _ _ E₁ K.π (K.π / 4) hCoeffMemBd hDepGt
  have hloc : ∀ β, Loc (submodAux_21 g R.F β) := fun β => (R.hElimGt.1 (algMap K dep τ β)).locA g
  have hMonoE := hVarArithVar _ (submodAux_21 g R.F) E₁ _ monic35 hloc g⁻¹
  have hback : submodAux_21 g⁻¹ (submodAux_21 g R.F) = R.F := by
    funext β
    show moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoE
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), varArithVar_2 _ _ _ _ _ hMonoE (by linarith), ?_⟩
  have hfix : (fun ω α => moveVar g⁻¹⁻¹ (moveVar g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show moveVar (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI
end Arithmetic.E.UFRep
end
end
/- P.M28782 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable (K : RealDep d n) (dep : ι → ℕ)
def depAux_54 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def depAux_77 (u : ℤ) (β : InrD dep) (i : ℕ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ :=
  Function.update v (zModGtSub K dep β (i + 1)) (v (zModGtSub K dep β (i + 1)) + u * v (zModGtSub K dep β i))
variable {K dep}
theorem depEqId (u : ℤ) : depAux_54 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [depAux_54]
  | inr x => rfl
theorem depEq_54 (τ : ι → ℝ≥0) (u : ℤ) :
    depAux_54 K dep u (fun β => rangeInc K τ (G.InrD.submatId β)) = depAux_8 K dep τ u := by
  funext v x
  cases x <;> rfl
theorem depEqInl_3 (β : InrD dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])
theorem depEqRange_2 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ) (β : InrD dep)
    {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    depAux_54 K dep u c v (zModGtSub K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep β k) := by
  cases i with
  | zero => simp [depAux_54, zModGtSub]
  | succ j =>
    rw [depEqInl_3 β (by omega)]
    simp only [depAux_54]
    rw [if_pos hi]
theorem depEqUpdateTop (u : ℤ) (c : InrD dep → ℕ) (β : InrD dep) (hc : c β < K.Q ^ 13 + 1) :
    depAux_54 K dep u (c + Pi.single β 1) = depAux_77 K dep u β (c β) ∘ depAux_54 K dep u c := by
  funext v x
  have hr := depEqInl_3 (K := K) β hc
  simp only [Function.comp_apply, depAux_77]
  by_cases hx : x = zModGtSub K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 u c v β le_rfl hc.le, hr]
    simp only [depAux_54, Pi.add_apply, Pi.single_eq_same, le_refl, if_true,
      show ¬ (c β + 1 ≤ c β) from by omega, if_false]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hcondImpl : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : InrD dep → ℕ) β') ↔ ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hNeA : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [Pi.single_apply, hb]
      simp only [depAux_54]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · rw [if_pos h1, if_pos (hcondImpl.mpr h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (hcondImpl.mp h))]
end
theorem sumEqDep (depAux_138 : PrimesLocCond) {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes} (Z : toLexA K dep → sm16) (pt : A.X q) (u : ℤ) {p δ : ℝ}
    (hZImpl : ∀ α, Loc (Z α))
    (hstepA : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) → SgSm Z pt (depAux_77 K dep u β i) p δ) :
    ∀ (N : ℕ) (c : InrD dep → ℕ), (∀ β, c β ≤ rangeInc K τ (G.InrD.submatId β)) → ∑ β, c β = N →
      SgSm Z pt (depAux_54 K dep u c) (N * p) (N * δ) := by
  obtain ⟨hidAux, -, hcomp, -⟩ := depAux_138 (A := A) (q := q) Z pt hZImpl
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId] using hidAux
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra hallAux
      push_neg at hallAux
      simp [hallAux] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfinitePlaceEqLog : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hTopEqBy : ∀ β', c₀ β' ≤ rangeInc K τ (G.InrD.submatId β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddEq_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ rangeInc K τ (G.InrD.submatId β) := hAddEq_53 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (bGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      omega
    have algMap147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepA β (c₀ β) htop)
    rw [← depEqUpdateTop u c₀ β hQ, ← hsplit] at algMap147
    convert algMap147 using 1 <;> push_cast <;> ring
theorem depHshape : DepCondCond_10 := by
  intro depHshape_2 hLtAux_13 depAux_138 A d n ι _ _ K dep τ hPreEq hshapeImpl q Z pt u p δ hZImpl hp hδ hstepA
  have bGt := hLtAux_13 K dep τ hPreEq hshapeImpl
  obtain ⟨-, hmono, -, -⟩ := depAux_138 (A := A) (q := q) Z pt hZImpl
  have hN : ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ K.Q ^ 15 :=
    calc ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ ∑ _β : InrD dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (bGt.ringHomMembership_2 _).2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hN
  have algMap147 := sumEqDep depAux_138 bGt Z pt u hZImpl (fun β i hi => hstepA β i hi) _
    (fun β => rangeInc K τ (G.InrD.submatId β)) (fun _ => le_rfl) rfl
  rw [depEq_54] at algMap147
  exact hmono _ _ _ _ _ algMap147 (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)
end Arithmetic.E.UFRep
end
end
/- P.M15170 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}
def matrixDep_13 (u c : ι → ZMod N) : (mat2 dep → ZMod N) →+ (mat2 dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.InrD.submatId β) * v (β, true)
    | (β, true) => u (G.InrD.submatId β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring
theorem surjectiveMatrixDep (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (matrixDep_13 (dep := dep) u c) := by
  intro w
  let x : InrD dep → ZMod N := fun β => ((hu (G.InrD.submatId β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.InrD.submatId β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.InrD.submatId β) * x β + c (G.InrD.submatId β) * x β = w (β, false)
    ring
  · show u (G.InrD.submatId β) * (((hu (G.InrD.submatId β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.InrD.submatId β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h
theorem matrixDepEq_8 (q : ℕ) (PrimrecConstCond : ι → ℕ) (z : ι → ℤ) (E : mat2 dep → MSS → ZMod N) (ω : MSS) :
    (fun α => valuationEqAeval_2 q PrimrecConstCond z E α ω) =
      matrixDep_13 (fun l => (q : ZMod N) ^ PrimrecConstCond l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl
theorem depZMod : DepCondLiouvilleCond_5 := by
  intro _ ι _ _ dep N q _ PrimrecConstCond z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := surjectiveMatrixDep (dep := dep) (fun l => (q : ZMod N) ^ PrimrecConstCond l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (ResGeo.cardEqSubtype _ hs)
    convert this using 1
    funext ω
    exact matrixDepEq_8 q PrimrecConstCond z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.InrD.submatId β) : ZMod N) * E (β, true) ω +
          y (G.InrD.submatId β) * ((q : ZMod N) ^ PrimrecConstCond (G.InrD.submatId β) * E (β, true) ω) =
        E (β, false) ω + (z (G.InrD.submatId β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl
end Frame
end Arithmetic.E.UFRep
end
end
/- P.M20422 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
theorem locEq_19 {Γ : Type} (g h : sgEquiv) (X : MSS → Γ) : moveVar (g * h * g⁻¹) (moveVar g X) = moveVar g (moveVar h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
theorem varArithDep_10 : DepCondCond_32 := by
  intro varArith A d n ι _ _ S dep F z g y e p p' m hloc hoff hsh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar, hVarArithVar_2, -⟩ := varArith.var
  obtain ⟨B, hB, hP⟩ := hsh
  refine ⟨B, hB, fun P hPW logHt8 E hE => ?_⟩
  have hgEImpl := resAux_22 _ (submodAux_21 g F) (G.rkE dep z F) _ p p' (hVarArithVar _ F E p hE hloc g) hoff
  let Φ := matrixDep_13 (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := surjectiveMatrixDep _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.rkE dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.InrD.submatId β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.InrD.submatId β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) =
        ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hPW logHt8 _ (hVarArithVar_2 _ (G.rkE dep z F) (fun α => moveVar g (E α)) (p + p') F Φ hgEImpl hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => moveVar g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((locEq_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y from AGG.res5 P g⁻¹ y, dist_smul]
    exact hd
end Arithmetic.E.UFRep
end
end
/- P.M35724 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits Arithmetic.E
variable {B σ : Type} [Fintype B] [DecidableEq σ]
theorem topEqZ (top bot : B → σ) (c : B → ℤ) (Z : σ → sm16) (hc : ∀ β, c β = 0) :
    eNNRealId (topBot top bot c) Z = Z := by
  funext α ω
  simp [eNNRealId, topBot, hc]
theorem submodEqZ_4 (Z : σ → sm16) (α γ : σ) : sm42 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h
    simp [sm42]
  · simp [sm42, Function.update_apply, h]
theorem topEqBot_2 (top bot : B → σ) (hs : SmLiftH top bot) (c : B → ℤ) (Z : σ → sm16) (β : B) :
    eNNRealId (topBot top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp only [eNNRealId, topBot]
  rw [Finset.sum_eq_zero fun β' _ => if_neg (hs.2 β' β), add_zero]
theorem topEqSubmod [DecidableEq B] (top bot : B → σ) (hs : SmLiftH top bot) (c : B → ℤ) (Z : σ → sm16) {b : B}
    {s : Finset B} (hb : b ∉ s) :
    eNNRealId (topBot top bot fun β => if β ∈ insert b s then c β else 0) Z =
      sm42 (eNNRealId (topBot top bot fun β => if β ∈ s then c β else 0) Z) (top b) (bot b) 1 (c b) := by
  funext α ω
  by_cases hα : α = top b
  · subst hα
    simp only [sm42, Function.update_self]
    rw [topEqBot_2 top bot hs]
    simp only [eNNRealId, topBot]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun β _ hβ => if_neg (hs.1.ne hβ)]
    simp [hb]
  · simp only [sm42, Function.update_of_ne hα]
    simp only [eNNRealId, topBot]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have hNeA : β ≠ b := fun h => hα (h ▸ hβ.symm)
      simp [hβ, hNeA]
    · simp [hβ]
theorem univEqC [DecidableEq B] (c : B → ℤ) : (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) = c := by
  funext β
  simp
end Arithmetic.E.UFRep
end
end
/- P.M86881 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits Arithmetic.E
theorem topBotTop_2 (botAux_3 : SubmodExpCond_3) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → sm16) (z : σ → ℝ) (π ε : ℝ) (hs : SmLiftH top bot) (hZImpl : LocMes Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    LocMes (eNNRealId (topBot top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      LocMes (eNNRealId (topBot top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [topEqZ top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact hZImpl
    · intro b s hb ih
      rw [topEqSubmod top bot hs c Z hb, Finset.sum_insert hb]
      have h := botAux_3 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [univEqC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ
theorem varArithTop : DepCondCond_29 := by
  intro varArith A d n K hK σ _ _ B _ top bot c Z z hs hcard hZImpl finsuppSingle_53
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, hZAux⟩ := varArith.var
  have he : 0 < Real.exp (-K.realAux_2) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.realAux_2) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.realAux_2) * Real.exp (-K.realAux_2 - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.realAux_2 - z (top β)) = Real.exp (-K.realAux_2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.realAux_2) * Real.exp (-K.realAux_2 - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.realAux_2 - z (top β))) := by gcongr; exact finsuppSingle_53 β
      _ = 2 * Real.exp (-K.realAux_2) := by rw [e2]
  obtain ⟨g, hg⟩ := hZAux Z _ z 0 _ hZImpl (topBotTop_2 botAux_3 top bot c Z z 0 _ hs hZImpl hc)
  refine ⟨g, ?_⟩
  unfold saMvP at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have hmarkedImpl : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
  rw [pow_one] at hmarkedImpl
  have hp := hK.arithmeticOrder.2.1
  have hQ := hK.starPos
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.realAux_2)) ≤ K.Q * (2 * Real.exp (-K.realAux_2)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hmarkedImpl he.le]
end Arithmetic.E.UFRep
end
end
/- P.M63678 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem topBotIff (botAux_3 : SubmodExpCond_2) {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : SmLiftH top bot)
    (hlev : ∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) :
    SmBd S (eNNRealId (topBot top bot c) Z) a y e p m ↔ SmBd S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      SmBd S (eNNRealId (topBot top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ SmBd S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [topEqZ top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [topEqSubmod top bot hs c Z hb, ← ih]
      rcases hlev b with h0 | hl
      · rw [h0, submodEqZ_4]
      · have h := botAux_3 S (eNNRealId (topBot top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [univEqC] using key Finset.univ
theorem varArithTop_2 : DepCondCond_31 := by
  intro varArith A d n K σ _ _ B _ top bot c Z a y e i m hs hlev
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, -⟩ := varArith.rep
  exact and_congr_right' (topBotIff botAux_3 K.S top bot c Z a y e _ _ hs hlev)
end Arithmetic.E.UFRep
end
end
