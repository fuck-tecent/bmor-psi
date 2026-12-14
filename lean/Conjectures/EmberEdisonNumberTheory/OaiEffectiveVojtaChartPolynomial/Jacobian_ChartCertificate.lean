import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators.Vojta_Geometry_WittTransition_JacobianPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalChartCertificates.Geometry_WittTransition_RationalChart
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRationalChartCertificates.Geometry_WittTransition_ImplicitCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaWittLengthThreshold.Jacobian_WittLengthThreshold
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaChartCommonGenerators.EffectiveVojta_Jacobian_ChartComplexity
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Transition

variable {I : Type} [Fintype I] {m p : ℕ}

private lemma decompose_weight (v : I → ℝ) (e : Exps I m) :
    Finsupp.weight (fun j => v j.1 * (p : ℝ) ^ (j.2.val + 1)) e =
    ∑ i, v i * rowWt p i e := by
  classical
  simp only [rowWt, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp [mul_ite, mul_left_comm]

variable [Fact p.Prime] {R : Type} [Field R] [Algebra (ZMod p) R]
  {G : Finset R} {D ε : ℝ}

private lemma present
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R)
    (d : ℕ) (q : R)
    (hq : ∀ a ∈ cost (ZMod p) G (ε * D), ∃ P, u P = q * a ∧
      (P.totalDegree : ℝ) ≤ d * (ε * D))
    (g : PosPoly I m R) (hg : Typical (ZMod p) G p D ε g)
    {J : Type} (x y : I → J) (z : J → W p (m+1) (PosPoly I m R))
    (hz : ∀ i, W.base (z (x i)) = C (u (X i))) :
    ∃ F : WP J (m+1) (ZMod p),
      (∀ k ∈ F.vars, k.2 = 0 ∨ k.1 ∈ Set.range y) ∧
      waeval z F = C q * aeval (positive (z ∘ y)) g ∧
      ∀ (v : J → ℝ) (_ : ∀ j, 0 ≤ v j) (c : ℝ) (_ : 0 ≤ c) (_ : ∀ i, v (x i) ≤ c),
        Deg (scaledWt p v) (c * (d * (ε * D)) +
          (∑ i, v (y i)) * ((1 + ε) * D)) F := by
  choose P hP hd using fun e => hq _ (hg.coeff_mem e)
  let xb (i) : J × Fin (m+1) := (x i, 0)
  let yp (j : I × Fin m) : J × Fin (m+1) := (y j.1, j.2.succ)
  refine ⟨∑ e ∈ g.support, rename xb (P e) * rename yp (monomial e 1), ?_, ?_, ?_⟩
  · classical
    intro k hk
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hk)
    rcases Finset.mem_union.mp (vars_mul _ _ he) with h|h
    · obtain ⟨_, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inl rfl
    · obtain ⟨j, _, rfl⟩ := mem_vars_rename _ _ h
      exact Or.inr ⟨j.1, rfl⟩
  · conv_rhs => rw [g.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    have base : (waeval z).comp (rename xb) =
        (IsScalarTower.toAlgHom (ZMod p) R (PosPoly I m R)).comp u :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, rename_X, waeval, aeval_X]
        exact hz i
    have he : waeval z (rename xb (P e)) = C (u (P e)) :=
      DFunLike.congr_fun base (P e)
    rw [map_mul, he, hP, map_mul, waeval, aeval_rename, aeval_monomial, aeval_monomial,
      map_one, one_mul, mul_assoc]
    rfl
  · intro v hv c hc hx
    apply Deg.sum
    intro e he
    apply Deg.mul
    · exact (((Deg.total _).mono (hd e)).scaled hc).rename
        (by simpa [xb, scaledWt, wt] using hx)
    · let w (j : I × Fin m) := v (y j.1) * (p : ℝ) ^ (j.2.val + 1)
      refine (Deg.monomial (w := w) ?_).rename (fun _ => le_refl _)
      rw [show Finsupp.weight w e = _ from decompose_weight (v ∘ y) e, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hv _)
      linarith [(abs_le.mp (hg.wt e he i)).2]

set_option maxHeartbeats 1500000 in
private lemma certificate [DecidableEq I] {A : Type} [Fintype A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (b : ℝ) (hb : 1 ≤ b)
    (hd : ∀ a i, (equations Z (N a) i).totalDegree ≤ b)
    (d D : ℕ) (δ : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ δ) (hε₂ : d * ε ≤ δ)
    (hε₃ : ((d : ℝ) + Fintype.card I) * ε ≤ 1)
    (u : MvPolynomial I (ZMod p) →ₐ[ZMod p] R) (hu : Function.Injective u)
    (l : A → ℕ) (hclear : Clears u G d)
    (hcharts : ∀ a, GoodChart Z (N a) (ZMod p) (integral u) G b (l a))
    (L : ℕ) (hL : G.card ≤ L) (hA : Fintype.card A ≤ L) (hl : ∀ a, l a + 1 ≤ L)
    (hi : ImplicitWittTransition) (hc : AtScale I m p D L (moveCost b) ε) :
    HasChartPoly Z N δ m D p := by
  have : CharP R p := CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) R) p (Fact.out (p := p.Prime)).ne_zero
  choose ls len moves hzu y hy twist using fun a =>
    Transition.path Z (N a) hi u G b hb (hd a) (l a) (hcharts a) m D
  obtain ⟨f, hf, htyp, charts⟩ := hc _ G hL hA ls (fun a => (len a).trans (hl a)) moves
  obtain ⟨q, hq, clear⟩ := hclear (ε * D) (by positivity)
  obtain ⟨F, _, evalF, degF⟩ := present u d q clear f htyp id id
    (symbolic u m) (symbolic_base u)
  have hx : positive (symbolic u m ∘ id) = X :=
    funext fun ⟨i, n⟩ => symbolic_slot u i n
  rw [hx, aeval_X_left_apply] at evalF
  refine ⟨F, ?_, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at evalF
    exact (mul_ne_zero (C_ne_zero.mpr hq) hf) evalF.symm
  · have hw : wt p = scaledWt p (fun _ : I => 1) (s := m+1) := by
      funext; simp [scaledWt]
    rw [hw]
    apply (degF _ (fun _ => zero_le_one) 1 zero_le_one (fun _ => le_rfl)).mono
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hε₃ (Nat.cast_nonneg (α := ℝ) D)]
  intro a
  obtain ⟨g, hg, hgf⟩ := charts a
  obtain ⟨F', varsF', evalF', degF'⟩ := present u d q clear g hg Sum.inl Sum.inr
    (Sum.elim (symbolic u m) (y a)) (symbolic_base u)
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · intro i j h
    simpa using varsF' _ h
  · refine (degF' _ ?_ 1 zero_le_one (fun _ => le_rfl)).mono ?_
    · rintro (_|_)
      · exact zero_le_one
      · exact le_rfl
    · simpa [← mul_assoc] using
        (mul_le_mul_of_nonneg_right hε₂ (Nat.cast_nonneg (α := ℝ) D))
  · intro i
    refine (degF' _ ?_ 0 le_rfl ?_).mono ?_
    · intro; split <;> norm_num
    · simp
    · simpa using (mul_le_mul_of_nonneg_right (add_le_add_right hε₁ 1)
        (Nat.cast_nonneg (α := ℝ) D))
  · intro S _ _ _ xs ys hxs hys
    refine sub_eq_zero.mp (diff_universal Z (N a) u D F F' (hy a) hu (hzu a)
      (show OnGraph Z (N a) xs ys from ⟨hxs, hys⟩) ?_)
    rw [Transition.diff, symbolic_base_eval, symbolic_base_eval, evalF, evalF']
    have : Sum.elim (symbolic u m) (y a) ∘ Sum.inr = y a := rfl
    rw [this, mul_left_comm _ (C q), twist a g, hgf,
      mul_left_comm (C q), sub_self]

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

private lemma le_exp_self (x : ℝ) : x ≤ exp x := by
  linarith only [Real.add_one_le_exp x]

private lemma pow_mono_of_ten {x : ℝ} (hx : 10 ≤ x) {a b : ℕ} (h : a ≤ b) :
    x ^ a ≤ x ^ b := pow_le_pow_right₀ (by linarith only [hx]) h

lemma tower_room {x : ℝ} (hx : 10 ≤ x) : exp (x ^ 64) ≤ exp^[3] x := by
  change exp (x ^ 64) ≤ exp (exp (exp x))
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hlarge : 64 * x ≤ exp x := by
    have h4 : (10 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    have h5 := mul_le_mul_of_nonneg_right h4 hx0
    have h := @Real.pow_div_factorial_le_exp x hx0 5
    norm_num [Nat.factorial] at h
    exact (show 64 * x ≤ x ^ 5 / 120 by nlinarith only [h5, hx0]).trans h
  apply exp_le_exp.mpr
  calc
    x ^ 64 ≤ exp x ^ 64 := pow_le_pow_left₀ hx0 (le_exp_self x) 64
    _ = exp (64 * x) := (Real.exp_nat_mul x 64).symm
    _ ≤ exp (exp x) := exp_le_exp.mpr hlarge

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

lemma L_le (hn : 10 ≤ n) : generatorBound ⌊n⌋₊ ≤ n ^ 8 := by
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hfloor := Nat.floor_le (a := n) hn0
  have hbase : (⌊n⌋₊ : ℝ) + 1 ≤ 2 * n := by linarith only [hfloor, hn]
  have hbase0 : 0 ≤ (⌊n⌋₊ : ℝ) + 1 := by positivity
  have h2 : (4 : ℝ) ≤ n ^ 2 := by
    have h := pow_mono_of_ten hn (by decide : 1 ≤ 2)
    rw [pow_one] at h
    linarith only [h, hn]
  have h3 : (8 : ℝ) ≤ n ^ 3 := by
    have h := pow_mono_of_ten hn (by decide : 1 ≤ 3)
    rw [pow_one] at h
    linarith only [h, hn]
  unfold generatorBound
  push_cast
  calc
    4 * ((⌊n⌋₊ : ℝ) + 1) ^ 3 ≤ n ^ 2 * (2 * n) ^ 3 :=
      mul_le_mul h2 (pow_le_pow_left₀ hbase0 hbase 3) (by positivity) (by positivity)
    _ = 8 * n ^ 5 := by ring
    _ ≤ n ^ 3 * n ^ 5 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = n ^ 8 := by ring

lemma clearing_le (hn : 10 ≤ n) :
    ((generatorBound ⌊n⌋₊ * fractionDegreeBound ⌊n⌋₊ : ℕ) : ℝ) ≤ exp (n ^ 8) := by
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hfloor := Nat.floor_le (a := n) hn0
  have hL : (generatorBound ⌊n⌋₊ : ℝ) ≤ exp (8 * n) := by
    refine (L_le hn).trans ((pow_le_pow_left₀ hn0 (le_exp_self n) 8).trans ?_)
    exact le_of_eq (Real.exp_nat_mul n 8).symm
  have hdegree : (fractionDegreeBound ⌊n⌋₊ : ℝ) ≤ exp (2 * (n + 1) ^ 2 + 4 * n) := by
    unfold fractionDegreeBound
    push_cast
    have hb : (3 : ℝ) ≤ exp 2 := by linarith only [Real.add_one_le_exp 2]
    have hpow : ((⌊n⌋₊ + 1) ^ 2 : ℕ) ≤ ((n + 1) ^ 2 : ℝ) := by
      push_cast
      have hbase : (⌊n⌋₊ : ℝ) + 1 ≤ n + 1 := by linarith only [hfloor]
      exact pow_le_pow_left₀ (by positivity) hbase 2
    have hlin : 4 * (⌊n⌋₊ : ℝ) + 1 ≤ exp (4 * n) := by
      linarith only [hfloor, Real.add_one_le_exp (4 * n)]
    have hpow' : (3 : ℝ) ^ ((⌊n⌋₊ + 1) ^ 2 : ℕ) ≤ exp (2 * (n + 1) ^ 2) := by
      refine (pow_le_pow_left₀ (by norm_num) hb _).trans ?_
      rw [← Real.exp_nat_mul]
      apply exp_le_exp.mpr
      nlinarith only [hpow]
    rw [exp_add]
    exact mul_le_mul hpow' hlin (by positivity) (exp_pos _).le
  have hn2 : 10 * n ≤ n ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hn hn0]
  have hn3 : 10 * n ^ 2 ≤ n ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n)]
  rw [Nat.cast_mul]
  calc
    (generatorBound ⌊n⌋₊ : ℝ) * (fractionDegreeBound ⌊n⌋₊ : ℝ) ≤
        exp (8 * n) * exp (2 * (n + 1) ^ 2 + 4 * n) :=
      mul_le_mul hL hdegree (by positivity) (exp_pos _).le
    _ = exp (8 * n + (2 * (n + 1) ^ 2 + 4 * n)) := (exp_add _ _).symm
    _ ≤ exp (n ^ 8) := exp_le_exp.mpr
      ((show 8 * n + (2 * (n + 1) ^ 2 + 4 * n) ≤ n ^ 3 by
        nlinarith only [hn, hn2, hn3]).trans (pow_mono_of_ten hn (by decide)))

lemma margins (hn : 10 ≤ n) (hi : Fintype.card I ≤ n) (hK : exp (n ^ 64) ≤ K) :
    let ε := 1 / K
    let d := ((generatorBound ⌊n⌋₊ * fractionDegreeBound ⌊n⌋₊ : ℕ) : ℝ)
    0 < ε ∧ ε ≤ 1 / n ^ 6 ∧ d * ε ≤ 1 / n ^ 6 ∧ (d + Fintype.card I) * ε ≤ 1 := by
  let d : ℝ := ↑(generatorBound ⌊n⌋₊ * fractionDegreeBound ⌊n⌋₊)
  have hn0 : 0 < n := by linarith only [hn]
  have hn6 : 0 < n ^ 6 := pow_pos hn0 _
  have hK0 : 0 < K := (exp_pos _).trans_le hK
  have h2 : 2 * n ^ 8 ≤ n ^ 9 := by
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ n by linarith only [hn]) (pow_nonneg hn0.le 8)
    nlinarith only [h]
  have hs : exp (n ^ 8) * exp (n ^ 8) ≤ K := by
    rw [← exp_add]
    apply le_trans ?_ hK
    refine exp_le_exp.mpr ?_
    rw [← two_mul]
    exact h2.trans (pow_mono_of_ten hn (by decide))
  have hn8 : n ≤ n ^ 8 := by simpa only [pow_one] using pow_mono_of_ten hn (by decide : 1 ≤ 8)
  have hnE : n ≤ exp (n ^ 8) := hn8.trans (le_exp_self _)
  have h6E : n ^ 6 ≤ exp (n ^ 8) := (pow_mono_of_ten hn (by decide : 6 ≤ 8)).trans (le_exp_self _)
  have hd : d ≤ exp (n ^ 8) := clearing_le hn
  have h6K : n ^ 6 ≤ K := h6E.trans ((exp_le_exp.mpr (pow_mono_of_ten hn (by decide : 8 ≤ 64))).trans hK)
  have hd6K : d * n ^ 6 ≤ K := (mul_le_mul hd h6E hn6.le (exp_pos _).le).trans hs
  have hdIK : d + Fintype.card I ≤ K := by
    calc
      d + Fintype.card I ≤ exp (n ^ 8) + exp (n ^ 8) := add_le_add hd (hi.trans hnE)
      _ = 2 * exp (n ^ 8) := (two_mul _).symm
      _ ≤ exp (n ^ 8) * exp (n ^ 8) := mul_le_mul_of_nonneg_right
        (by linarith only [hn, hnE]) (exp_pos _).le
      _ ≤ K := hs
  change 0 < 1 / K ∧ 1 / K ≤ 1 / n ^ 6 ∧ d * (1 / K) ≤ 1 / n ^ 6 ∧
    (d + Fintype.card I) * (1 / K) ≤ 1
  refine ⟨one_div_pos.mpr hK0, one_div_le_one_div_of_le hn6 h6K, ?_, ?_⟩
  · rw [mul_one_div]
    exact (div_le_div_iff₀ hK0 hn6).mpr (by simpa only [one_mul] using hd6K)
  · rw [mul_one_div]
    exact (div_le_one hK0).mpr hdIK

lemma census (hn : 10 ≤ n) (hi : Fintype.card I ≤ n)
    (hm : exp^[6] n ≤ m) (p : ℕ) (hp : 0 < p) :
    AtScale I m p ((m ^ 3 * p ^ m : ℕ) : ℝ) (generatorBound ⌊n⌋₊)
      (moveCost (n + 1)) (1 / exp^[3] n) := by
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hn8 : n ≤ n ^ 8 := by simpa only [pow_one] using pow_mono_of_ten hn (by decide : 1 ≤ 8)
  have hn64 : n ≤ n ^ 64 := by simpa only [pow_one] using pow_mono_of_ten hn (by decide : 1 ≤ 64)
  have hK := tower_room hn
  have hK' : 10 ≤ exp^[3] n := hn.trans (hn64.trans ((le_exp_self _).trans hK))
  have hm' : exp ((exp^[3] n) ^ 64) ≤ m := (tower_room hK').trans hm
  push_cast
  refine atScale_explicit (hn.trans hn8) (hi.trans hn8) (L_le hn) ?_ ?_ ?_ ?_ hp
  · unfold moveCost
    positivity
  · have h2 := mul_le_mul_of_nonneg_right hn hn0
    have h3 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith only [hn]) (sq_nonneg n)
    unfold moveCost
    refine (show (n + 1) * (n + 1) + 4 * (n + 1) ≤ n ^ 3 by
      nlinarith only [hn, h2, h3]).trans (pow_mono_of_ten hn (by decide))
  · rw [← pow_mul]
    exact hK
  · exact (exp_le_exp.mpr (pow_le_pow_right₀ (by linarith only [hK']) (by decide))).trans hm'


variable [DecidableEq I] {A : Type} [Fintype A]

 

set_option maxHeartbeats 1500000 in
theorem exists_chart_polynomial
    (hn : 10 ≤ n) (hi : Fintype.card I ≤ n) (ha : Fintype.card A ≤ n)
    {Z : MvPolynomial I ℤ} {N : A → I → MvPolynomial I ℤ}
    (dz : Z.totalDegree ≤ n) (dn : ∀ a i, (N a i).totalDegree ≤ n)
    (hz : Z ≠ 0) (hj : ∀ a, clearedJacobian Z (N a) ≠ 0)
    (hm : exp^[6] n ≤ m) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasChartPoly Z N (1 / n ^ 6) m (m ^ 3 * p ^ m) p := by
  have hb : 1 ≤ n + 1 := by linarith only [hn]
  have hd a i : (equations Z (N a) i).totalDegree ≤ n + 1 := by
    unfold equations
    refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    apply max_le
    · refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
      rw [totalDegree_X, Nat.cast_add, Nat.cast_one]
      exact add_le_add ((Nat.cast_le.mpr (totalDegree_rename_le ..)).trans dz) le_rfl
    · exact ((Nat.cast_le.mpr (totalDegree_rename_le ..)).trans (dn a i)).trans
        (le_add_of_nonneg_right zero_le_one)
  have hA : Fintype.card A ≤ generatorBound ⌊n⌋₊ := by
    refine (Nat.le_floor ha).trans (le_trans ?_ (square_le_generatorBound _))
    rw [sq]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h := exists_common_chart_generators (Nat.le_floor hi) (Nat.le_floor ha)
    (Nat.le_floor dz) (fun a i => Nat.le_floor (dn a i)) hz hj hb
  filter_upwards [h] with p hp
  intro inst
  let R := FractionRing (MvPolynomial I (ZMod p))
  let u := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) R
  have hu : Function.Injective u := IsFractionRing.injective _ _
  obtain ⟨G, hG, hclear, hc⟩ := hp R u hu
  choose l hl hcharts using hc
  obtain ⟨he, he1, he2, he3⟩ := margins hn hi (tower_room hn)
  exact certificate Z N _ hb hd _ _ _ he he1 he2 he3 u hu l hclear hcharts _
    hG hA hl implicitWittTransition (census hn hi hm p inst.out.pos)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
