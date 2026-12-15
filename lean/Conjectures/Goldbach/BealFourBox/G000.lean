import Mathlib
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PeriodRelationsScoreBasic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceJoint
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Gauss.Power
section
section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology
section
variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
variable (p : FlexPrice S v) (L : Layout S X) {T : X → K}
theorem real_tpow (hT : T ≠ 0) (n : ℕ) :
    p.real (L.pow n) (tpow T n) = n * p.real L T := by
  simp [tpow, Layout.pow, p.real_tpi _ (fun _ => hT)]
theorem real_smul {c : K} (hc : c ≠ 0) (hT : T ≠ 0) :
    p.real L (c • T) = Real.log (v c) + p.real L T := by
  have h := p.val_smul L c T
  rwa [p.val_eq_real _ (smul_ne_zero hc hT), p.val_eq_real _ hT,
    logBot, ite_eq_right (v.eq_zero.not.mpr hc), ← WithBot.coe_add, WithBot.coe_eq_coe] at h
end
theorem tendsto_log_linear (d : ℝ) (h : 0 ≤ d) :
    Tendsto (fun n : ℕ => Real.log (n*d + 1) / n) atTop (𝓝 0) := by
  rcases h.eq_or_lt with h | h
  · subst d; simp
  have hd : Tendsto (fun n : ℕ => n*d + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const h)
  simpa only [Function.comp_def, pow_one, mul_add, mul_one, add_neg_cancel_right,
      mul_comm _ d, inv_mul_cancel_left₀ h.ne'] using
    (Real.tendsto_pow_log_div_mul_add_atTop d⁻¹ (-d⁻¹) 1 (inv_ne_zero h.ne')).comp hd
theorem le_of_power {a b d : ℝ} (hd : 0 ≤ d) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + c * Real.log (n*d + 1)) : a ≤ b := by
  have h' := tendsto_const_nhds (x := b) |>.add ((tendsto_log_linear d hd).const_mul c)
  rw [mul_zero, add_zero] at h'
  apply ge_of_tendsto h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  apply (h n hn).trans
  rw [mul_add, mul_left_comm (n:ℝ) c, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
end OAI.NumberTheory.Beal.Gauss
end
end

-- OAI.NumberTheory.Beal.Gauss.Diagonal
section
open OAI.NumberTheory.Transcendence Tensor PeriodRelations.Score OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {K X : Type} [Field K] [Finite X]
namespace OAI.NumberTheory.Beal.Gauss.Diagonal
variable {S : Type} {L : Layout S X} {n : ℕ}
theorem pure_same {d : X → K} (hd : L.Pure d) {x y : Fin n → X}
    (h : sect L x = sect L y) : tpow d n x = tpow d n y := by
  obtain ⟨c,f,hf,e⟩ := hd.factor L.finite_supp.toFinset (by simp)
  simp only [tpow_apply, e, Finset.prod_mul_distrib]
  congr 1
  conv_lhs => rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a ha => ?_
  have hh : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun k => congrFun h ⟨⟨a, by simpa using ha⟩, k⟩
  obtain ⟨σ,hσ⟩ := perm_of_wordType_eq hh
  exact Fintype.prod_equiv σ _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hσ i).symm)
variable {v : AbsoluteValue K ℝ} (p : PlanePrice v) [Nonempty X]
theorem piece_bound {T d : X → K} (hT : T ≠ 0) (hd : L.Pure d) (hn : ∀ x, d x ≠ 0)
    (f : S → Plane) (q : Sector L n) (hq : piece q T ≠ 0) :
    (∑ i, Real.log (v (d (sample q i)))) + p.real ((L.pow n).map f) (piece q T) ≤
    n * p.real (L.map f) (T*d) := by
  let z := tpow d n (sample q)
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hn _
  have hlog : Real.log (v z) = ∑ i, Real.log (v (d (sample q i))) := by
    rw [show z = ∏ i, d (sample q i) from rfl, map_prod, Real.log_prod]
    exact fun i _ => v.eq_zero.not.mpr (hn _)
  have hTd : T*d ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero hx (hn x)⟩
  have hL : (L.map f).pow n = (L.pow n).map f := (Layout.map_pi ..).symm
  rw [← hlog, ← real_smul _ _ hz hq, ← real_tpow _ _ hTd, hL,
    ← WithBot.coe_le_coe, ← p.val_eq_real _ (smul_ne_zero hz hq),
    ← p.val_eq_real _ (tpow_ne_zero hTd n)]
  refine p.val_le_of_pull_mul (Layout.local_id _) ((mask_pure K q).map f) ?_ ?_
  · intro x
    unfold mask
    split <;> simp
  · intro x
    change z * (tpow T n x * mask K q x) = tpow (T*d) n x * mask K q x
    rw [← mul_assoc, mul_comm z]
    by_cases hx : sect L x = q
    · have ez : z = tpow d n x := pure_same hd
        ((Function.invFun_eq ⟨x,hx⟩).trans hx.symm)
      rw [ez]
      simp [Finset.prod_mul_distrib]
    · simp [mask, hx]
omit [Nonempty X] in
theorem bound (L : Layout S X) (f g : S → Plane)
    (T d₀ d₁ : X → K) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hd₀ : L.Pure d₀) (hd₁ : L.Pure d₁)
    (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (v (d₀ x)) + t*Real.log (v (d₁ x)) = 0) :
    p.real (L.map ((1-t) • f + t • g)) T ≤
    (1-t)*p.real (L.map f) (T*d₀) + t*p.real (L.map g) (T*d₁) := by
  by_cases hT : T = 0
  · simp [hT]
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let M := L.map ((1-t) • f + t • g)
  let s := insert 0 M.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hM : M.supp ⊆ s := by simp [s]
  apply le_of_power (d := 1) zero_le_one (Flat.width s * Fintype.card (Keys L))
  intro n _
  have hsum : ∑ q : Sector L n, piece q T ≠ 0 := by
    rw [sum_piece]; exact tpow_ne_zero hT n
  obtain ⟨q,hq,h⟩ := p.exists_term_real hs ((M.supp_pow n).trans hM) hsum
  rw [sum_piece, real_tpow _ _ hT] at h
  refine h.trans (add_le_add ?_ ?_)
  · have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have e : M.pow n = (L.pow n).map ((1-t) • f + t • g) := (Layout.map_pi ..).symm
    rw [e]
    apply le_trans ((p.convexOn_real (L.pow n) (piece q T)).2
      (Set.mem_univ f) (Set.mem_univ g) ht' ht.1 (sub_add_cancel ..))
    rw [smul_eq_mul, smul_eq_mul]
    have he : (1-t) * (∑ i, Real.log (v (d₀ (sample q i)))) +
        t * (∑ i, Real.log (v (d₁ (sample q i)))) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun i _ => hn _)
    linear_combination
      (mul_le_mul_of_nonneg_left (piece_bound p hT hd₀ n₀ f q hq) ht') +
      (mul_le_mul_of_nonneg_left (piece_bound p hT hd₁ n₁ g q hq) ht.1) - he
  · simp [Sector, Real.log_pow, mul_assoc]
end OAI.NumberTheory.Beal.Gauss.Diagonal
namespace OAI.NumberTheory.Beal.Cone.PriceAt
theorem diag (p : PriceAt K) (D : Layout (Plane × Plane) X)
    (T d₀ d₁ : X → K) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hd₀ : D.Pure d₀) (hd₁ : D.Pure d₁)
    (n₀ : ∀ x, d₀ x ≠ 0) (n₁ : ∀ x, d₁ x ≠ 0)
    (hn : ∀ x, (1-t)*Real.log (p.av (d₀ x)) + t*Real.log (p.av (d₁ x)) = 0) :
    p.price.real (D.map (fun a => (1-t) • a.1 + t • a.2)) T ≤
    (1-t)*p.price.real (D.map Prod.fst) (T*d₀) +
    t*p.price.real (D.map Prod.snd) (T*d₁) :=
  Gauss.Diagonal.bound p.price D Prod.fst Prod.snd T d₀ d₁ ht hd₀ hd₁ n₀ n₁ hn
end OAI.NumberTheory.Beal.Cone.PriceAt
end
