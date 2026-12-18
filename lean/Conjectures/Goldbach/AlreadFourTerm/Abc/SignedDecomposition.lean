import Conjectures.Goldbach.AlreadFourTerm.Abc.PairCounting
import Conjectures.Goldbach.AlreadFourTerm.Abc.DensityBounds
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M36779 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
private theorem Arithmetic.AbsCast.powLeSm2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, s.J ^ 20 ≤ s.algMap n C₀ ∧
    ∀ p : sm12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n h,
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hJA
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJA]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aLePow2 {J a q : ℝ} (hJA : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Aux : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem Arithmetic.AbsCast.zLePow5 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q)
    (c : ℤ), s.algMap n C₀ ≤ q → LocU X → ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧
      eventProb (fun ω => E ω ≠ sm2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic.AbsCast.powLeSm2 n h,
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hJA q _ X c hq hX p
  have hq' : (s.algMap n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have dep131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsLeEqCard.sgEqApp (Nat.cast_le.1 hm) hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueSymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsLeEqCard.smInlLe hEImpl fun ω e => by simp [sm2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem Arithmetic.AbsCast.arSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q),
    s.algMap n C₀ ≤ q → LocU X → MatPosBits s n C₀ (lieLeNorm X) := by
  filter_upwards [Arithmetic.AbsCast.zLePow5 n h,
    Arithmetic.AbsCast.cBd 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hJA q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem Arithmetic.AbsCast.arSubIff6 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {n C₀ : ℕ} {V : MSS → ℤ}, MatPosBits s n C₀ V → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E V := by
  filter_upwards [Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem Arithmetic.AbsCast.nLeLam (c : ℕ)
    (hAddLeAr : 4 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.lamBd 3 (4 * c) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc hJA hl τ N h0 hτ hN
  clear hAddLeAr
  have hJ0Aux : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AbsLeEqCard.binLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgMapMemE : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Aux (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.tiA c := by rw [Sc.tiA, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem locIff_2P1483 {J z : ℝ} {L : MSS → ℤ} : MesUnif J z L ↔ Loc L ∧ ∀ A : Set ℤ, |eventProb (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset MAI}, DependsOn L (I : Set MAI) → ∀ A : Set ℤ,
      eventProb (fun ω => L ω ∈ A) = sz3 I fun ω => L ω ∈ A := fun hI A => smUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsIffInr.2 hI⟩, fun A => count (dependsIffInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsIffInr.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem sizeBound_4P2377 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem iccIdentityP1483 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProb (fun ω => sm60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsLeEqCard.coord2 (sizeBound_4P2377 hz) l
  refine (AbsLeEqCard.indepGtCongrGt hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsLeEqCard.zEqIco _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc9 (z : ℝ) (l : ℕ) : Loc (sm60 z l) :=
  Loc.comp ⟨_, dependsCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem Arithmetic.AbsCast.arSubIff7 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (z : ℝ) (L : MSS → ℤ),
    s.logSubIff n C₀ ≤ z → MesUnif s.J z L → MatPosBits s n C₀ L := by
  filter_upwards [Arithmetic.AbsCast.zLePow5 n h,
    Arithmetic.AbsCast.mulLePow2 n h,
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hD ht z L hz hL
  have hz0Aux : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq : s.algMap n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.algMap n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsLeEqCard.coord2 (sizeBound_4P2377 hz0Aux) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsLeEqCard.polyNeNum (loc9 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [iccIdentityP1483 hz0Aux]
    exact (abs_sub_le_iff.1 ((locIff_2P1483.1 hL).2 A)).2
  replace hτ := (locE2 g (AbsLeEqCard.locGt hE.1 (loc9 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locA g, le_trans (AbsLeEqCard.addBd5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [sm2, ← not_not.1 h₂]
  exact h₁
theorem Arithmetic.AbsCast.addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    exp36 (z / 2 + s.logSubIff n C₀) l ≠ exp36 (z - Real.log (expSubIff z)) l' →
    let X := sm60 (z / 2 + s.logSubIff n C₀) l
    let Y := sm60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MesUnif s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : MixRen,
      eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧ Indep E L ∧
      eventProb (fun ω => E ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic.AbsCast.powLeSm2 n h,
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd2] with s hs hJA hpos z l l' hz ne X Y L
  set D : ℝ := (s.algMap n C₀ : ℝ)
  have dep131 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have isCM4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJA.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsLeEqCard.addBd70 hD hx (A := ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsLeEqCard.coord2 (l := l) (by omega), AbsLeEqCard.coord2 (l := l') (by omega),
    AbsLeEqCard.indepCoord ne⟩
  have small := (aLePow2 hJA zero_le_one (dep131 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨locIff_2P1483.2 ⟨AbsLeEqCard.locGt (loc9 _ l) (loc9 _ l') fun a b => a + expSubIff z * b, fun A =>
    (AbsLeEqCard.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvAux => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsLeEqCard.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aLePow2 hJA (abs_nonneg (v : ℝ)) (dep131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 5)
    obtain ⟨hm₁, hm₂⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsLeEqCard.zLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Aux : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end
end
end
/- P.M54252 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {lam η : ℝ} (S : DenseD sm29 n lam η)
end Inc
namespace RedFun
variable {s : Sc} {𝒮 : FamA A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MSS → ℤ}
end RedFun
private theorem Arithmetic.AbsCast.smBd14 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [Arithmetic.AbsCast.evalE9 (n * (C₀ + 1)) 1 (Arithmetic.AbsCast.addLeSr2 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hl ⟨ht, _, hJA⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJA
theorem Arithmetic.AbsCast.arSubIff8 (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : MSS → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → MatPosBits s n C₀ V' →
    eventProb (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → RedFun 𝒮 ς e y x V → RedFun 𝒮 ς (e + s.tiA c) y x V' := by
  filter_upwards [Arithmetic.AbsCast.nLeLam (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.smBd14 n C₀,
    Arithmetic.AbsCast.cBd 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s binBd card hJA hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  clear hAddLeAr
  refine EvalGtNcard.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valE2, opTgt⟩ := mulEqCard.2 p
  have j0A : 0 ≤ s.J⁻¹ := by positivity
  have hPSGt : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : FilterPrimesPrimes s E₀ V := by
    refine ⟨valE2, (ENNIsDns.addBd5 opTgt hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, sm2, sm2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4)]
  have mat15 : eventProb (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ENNIsDns.addBd5 opTgt hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4), mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 3),
        pow_nonneg j0A 3]
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0A hPSGt 3).trans (by norm_num)
  have le : DistSm 0 (x p) fun E => (1 : ℝ≥0) • entF (𝒮 p).W E := by simpa only [one_smul] using valIffComap.1 (hx p).2
  have move := distLeBinEnt (hx p).1 le valE2 hE.1 mat15 mulReal
  have dimA := (binBd _ _ (pow_nonneg j0A 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [DenseD.dist8]
  refine move.trans (le_trans ?_ dimA)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem Arithmetic.AbsCast.arSubIff3 (c : ℕ)
    (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MSS → ℤ),
    (∀ p E, LocU E → IntgFac (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).mom1 = 0) → MatPosBits s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → RedFun 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ RedFun 𝒮 ς (e + s.tiA c) y' x V := by
  filter_upwards [Arithmetic.AbsCast.distBd23 (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arSubIff6,
    Arithmetic.AbsCast.valPos13 h₀,
    Arithmetic.AbsCast.evalEqDep 100 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.lamBd4 2 0 0 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renaming10 he hy h
  clear hAddLeAr
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have opTgt : ∀ p E, LocU E → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e →
      dist (A.reduceFil p.1 (y.truncate a)).negShift ((𝒮 p).evalEqZero2 (x p E)) ≤ e + s.tiA (c + 1) ∧
        |(y.truncate a).mom1| ≤ e + s.tiA (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendstoGtCoeff.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (L2F.lipschitzGtLam a).dist_le_mul (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E))
    rw [← DenseD.dist8, DenseD.smLocEq3, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← AGG.res10] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := distBd2 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFil p.1 (y.truncate a))
      (((𝒮 p).coneIdMatIdEq _).1.trans mean)
    rw [AGG.resE2] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk h renaming10 hn
  obtain ⟨E, hE⟩ := hat mulEqCard p
  have mean := (opTgt p E hE.1 (hp E hE)).2
  have mulReal : s.tiA (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.tiA, Sc.tiA, pow_zero] at small
    rw [Sc.tiA, Sc.tiA] at this
    rw [Sc.tiA]
    linarith
  refine ⟨_, (hy.inlLeDist hA a).mono (by linarith) le_rfl, EvalGtNcard.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.res6]
  exact (opTgt p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem Arithmetic.AbsCast.bLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * c + 49 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ) (v : A.M.F)
    (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabProj Z v) ≤ s.tiA c ∧ EvalGtNcard (s.tiA c) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c) := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.AbsCast.bLeIsRat2 hA h₀ (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic.AbsCast.lamBd4 3 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvAux hR hB
  clear hAddLeAr hAr2
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.distBd27 hZImpl v mvPowerSeriesConstantCoeff_5).and
    (eventually_all.2 fun p => Lift.distBd27 hZImpl (existsAnalyticAtMulPos p) mvPowerSeriesConstantCoeff_5)).exists
  have := Lift.sg26 Z I
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean (Lift.sg23 Z I) v R B hvAux (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add opTgt hI).trans (by linarith)),
    hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBd59 (Lift.sg23 Z I) (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← DenseD.dist8, DenseD.proj8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem Arithmetic.AbsCast.isRelBind (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * c + 79 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → EvalGtNcard (s.tiA c) fun p =>
      radius (polyIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hAr2, hC'⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  filter_upwards [hC',
    Arithmetic.AbsCast.lamBd4 2 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvAux hR hB
  clear hAddLeAr hAr2
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, opTgt, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvAux
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polyIffE2, (matIffPolyIff v).1 (matH2 hvAux.mean)] at opTgt
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polyIffE2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero2 (polyIff (existsAnalyticAtMulPos p))) 0 (A.reduceFil p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 w).2, radius.eq_1 w] at this
  linarith
theorem Arithmetic.AbsCast.submodMatrixLeLam (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 36 * c + 183 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcard (s.tiA c) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e) := by
  obtain ⟨C₁, hAr2, pre⟩ := Arithmetic.AbsCast.exSubIffIsRat hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, proj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    Arithmetic.AbsCast.isRelBind (n := n) hA h₀ (c + 3) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.smBd4 h₀,
    Arithmetic.AbsCast.cLeLam 18 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 3 m (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd4 5 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partEnt hz hR hD fix
  clear hAddLeAr hAr2 hArBd
  have h1 : 1 ≤ s.lam := by linarith
  have scale : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : s.tiA (c + 3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c + 3))
  have real90 : 5 * s.tiA (c + 3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨scale (by omega), scale (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), scale (show c + 1 ≤ c + 2 by omega), scale (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt ⊢
  obtain ⟨v, hPreAr2, hPreArith_3, hPreAr⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I (toNNRealSubm3 s.srMem s.lam) (fun _ => hz.g hA _)
    (hR.trans (scale (by omega))) hD partEnt (Lift.lamBound_21 (by linarith))
  obtain ⟨u, hProjSz, hSymbol_5, hProjSz2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p => APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i : ℤ))
    (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (toNNRealSubm3 s.srMem s.lam • negFil (𝒮 p).W B.I)) (smSz4 _).1 hPreAr2 (by linarith)
    (by linarith)
  have hLoc3 : Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hLoc3 hProjSz
    (by linarith) (by linarith)
  have hAr3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  have hSubmodZModEq_4 := isRelBind 𝒮 w _ _ (fun p => stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p))) sm67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreAr.depGt hProjSz2).depGt hBoxRat).depGt hAr3).depGt hSubmodZModEq_4).mono (by linarith) ?_⟩
  ·
    have cc := (smMatCl (X := A.M.F) B.smZMod5).1.projSmul (smMatCl B.smZMod5).2
    rw [← dist_smul (B.g 6), loc3, smul_inv_smul]
    exact ((CAT0.distBd14 cc w (CAT0.projMem cc u)).trans hBoxRat_2).trans (by linarith [pos (c + 3)])
  · have genEq : ∀ (g : MixRen) (y : A.M.F), radius (g • y) = radius y := fun g y => by
      rw [radius, radius, ← dist_smul g y, valEqZero4]
    have h₁ := Lift.distLeMulNNRealLe B.smZMod5 u
    have h₂ := Lift.distLeMulNNRealLe (smSz B.I) v
    simp only [genEq, Fin.sum_univ_three] at hPreArith_3 ⊢
    unfold radius at h₁ h₂ hPreArith_3 ⊢
    linarith [dist_triangle w (stabProj B.smZMod5 u) 0, dist_triangle u (stabProj (smSz B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).evalEqZero2 (B.g (toNNRealSubm i) • valueNonpos p)
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10,
      DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
    have lab : ∀ g : MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
      fun g => by rw [res7, DenseD.appTopEq, dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [res7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end
end
end
/- P.M01214 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.InjNat
variable [Arithmetic.AbsCast.srA]
open RMA
section FilterPrimesPrimes
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end FilterPrimesPrimes
theorem Arithmetic.AbsCast.zModLeFinrankBound_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logLeRk2 n C₀ (k + 1)) (s.logLeRk2 n C₀ k), ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm B.Y) ∧
      Indep B.X (pairV B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmodZMod C₀ + 1,
      eventProb (fun ω => rkBd p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ rkBd p.1 n (mvPPoly2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [Arithmetic.AbsCast.arSubIff n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.arSubIff6,
    Arithmetic.AbsCast.addLePow_8 n h₀,
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s mulEqCard hat wrap hJA p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))
  obtain ⟨E₀, dist12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBddDeg2, inlA2⟩ := zModEqE B dist12
  refine ⟨E, hE, hBddDeg2, inlA2, fun v hvAux => (zModLeSubmod_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem Arithmetic.AbsCast.distBound_63 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [Arithmetic.AbsCast.nLeLam 2 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.logBound_50 n C₀,
    Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.cLeLam 8 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s binBd log ⟨_, hi⟩ hl hJA p W _
    T j hj L L' hL hL' h
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have opTgt := distLeBinEnt (T.hLt2 j hj).eqv (valIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulReal
  have dimA := binBd _ _ (by positivity) le_rfl (log p)
  have small : s.tiA 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at opTgt
  refine opTgt.trans (le_trans ?_ (dimA.trans small))
  gcongr
  nlinarith
theorem Arithmetic.AbsCast.distBound_64 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, LocU (pairV E₁ E₂) →
    dist (poly2 T j E₁ E₂ c) ((poly2 T j E₁ E₂ c).truncate a) ≤ s.tiA 17 := by
  filter_upwards [Arithmetic.AbsCast.distBd23 17 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalEqDep (1600 * (n + 1)) (Arithmetic.AbsCast.addLeSubring_10 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (poly2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valNN _) (by linarith)
    linarith [spanLeCard (T.q j (isHomMap E₁ E₂ c)) (hiN s.srMem s.lam • T.G j E₂), val3 (hiN s.srMem s.lam) (T.G j E₂),
      T.hLamBd j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lam12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
theorem Arithmetic.AbsCast.lamBound_24 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.srMem s.lam * dist x (x.truncate a) ≤ s.tiA 17 := by
  filter_upwards [Arithmetic.AbsCast.distBd23 19 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd4 2 1 17 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.lamBd2] with s clip tiA ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have opTgt := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi opTgt dist_nonneg (by linarith)).trans (by simpa using tiA)
end
end
end
/- P.M43153 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA InjNat
private theorem injectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem Arithmetic.AbsCast.stepCondNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    ∃ χ : L2F L.S, StepH χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalEq_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        ((APF.RMA.box (T.q j (isHomMap E₁ E₂ i)) (hiN s.srMem s.lam • T.G j E₂))) ≤ 3 := by
  filter_upwards [Arithmetic.AbsCast.distBound_64 n C₀,
    Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.powLeMul_2,
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalE9 2 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 3 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJA⟩ hl₂ wrapAux p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapAux.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(winMass s.srMem) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, opTgt⟩ := existsRootLam L p.1 (by omega) (injectiveGt_9 _ p.1 mvPolynomialIff) (poly2 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul6 j hj _ _ c E₁ E₂ k₃ (injectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(winMass s.srMem) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (opTgt i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem Arithmetic.AbsCast.submodMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1)
    [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Y : MSS → ZMod q') (E : MSS → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2F L.S), sm7 T j δ yo → LocU X → LocU E → Indep X (pairV Y E) → StabFix E y →
    dist y (hiN s.srMem s.lam • T.G j E) ≤ s.tiA 17 →
    (∀ v ≤ s.boxSubmodZMod C₀ + 1, eventProb (fun ω => rkBd p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      rkBd p.1 n (mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω)) (y))
    (∀ i, StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.StepSubSubalgebraEndCond (boxMod2 _) (s.tiA 16) z ξ →
    StepH ξ (s.lam ^ 5) → sm7 T j (δ + s.erA a * s.lam) (locA3 X (stabProj X (L.evalEq_14 0 ξ))) := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_11,
    Arithmetic.AbsCast.subIffAlgClosure h₀,
    Arithmetic.AbsCast.stepCondNeToReal n h₀,
    Arithmetic.AbsCast.distBound_64 n C₀,
    Arithmetic.AbsCast.distBound_63 n C₀,
    Arithmetic.AbsCast.lamBound_24,
    Arithmetic.AbsCast.logBound_57 n h₀ (ex n 0 + 1) (by unfold ex; omega),
    Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.powLeMul_2,
    Arithmetic.AbsCast.lamBound_23 a (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamPos_2,
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalE9 2 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s splits cardBd evalEqMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  clear hAddLeArith_2
  let f : Fin (s.boxSubmodZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeA : StabFix (pairV Y E) y := xEqZero.mono smInj2
  have sr8 : ∀ i, StabFix (pairV X (pairV Y E)) (z i) := fun i =>
    smMatGt ((h.eqv.evalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeA.mono smInj2)
  have hs : LowAct L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBd p) (fun i => ⟨sr8 i, hz i⟩) hξ range
  have hu := submodMatrix_47 L hValuePos_4.le sr8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have hLamEq_26 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (smMat11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmodZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (hLamEq_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamEq_26.ge (hLamEq_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, opTgt⟩ := evalEqMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, opTgt⟩
  · refine (locGtLam h hX iX f closeA hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submodSizeSubmodCond hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radiusentropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith
theorem Arithmetic.AbsCast.arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (sm29 : ResGG p.1)
    (S : DenseD sm29 n s.lam s.srMem) (j : ℕ), j < n → ∀ (B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)))
    (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringAux_19 : sm29.M.F),
    sm7 S.T j δ yo → StepH (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.polyMvP 16 →
    (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → StepStep subringAux_19 (s.polyMvP 16) (r * s.polyMvP 16) →
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist subringAux_19 (S.evalEqZero2 ((APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E)))) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ StepH u (R + 2 * s.lam * s.t) ∧
      sm7 S.T j (δ + s.erA a * s.lam) (locA3 B.X (stabProj B.X u)) ∧
      ∀ σ, Function.Injective (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData sm29.mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • subringAux_19) σ 0) (S.evalEqZero2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [Arithmetic.AbsCast.submodMatrixLeFinrankBound n h₀ a (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.zModLeFinrankBound_2 n h₀,
    Arithmetic.AbsCast.subIffAlgClosure h₀,
    Arithmetic.AbsCast.lamBound_24,
    Arithmetic.AbsCast.lamBound_16,
    Arithmetic.AbsCast.powLeMul_2,
    Arithmetic.AbsCast.lamPos_2,
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalEqDep n (Arithmetic.AbsCast.xLeSr2 (n : ℝ))]
    with s shadow hat cardBd clip ⟨hw, hi⟩ ⟨polyMvP, _, hLamEqBy_3, hτ, cellA⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJA⟩ hn p sm29 S j hj B yo δ R e r
    subringAux_19 h hR hm hr hr' hz he
  clear hAddLeArith_2
  obtain ⟨E, hE, hBddDeg2, inlA2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valNN _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [polyMvP] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.srMem s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : StabFix E y := smMat7 (fun g hg => by rw [actStepCondEq, (S.T.eqvReflMat j hj.le).eqv.evalEqU hE.1 g hg]) _
  have ry : StepH y (2 * s.lam * s.t) := ((stepH2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN s.srMem s.lam • S.T.G j E) ≤ s.tiA 17 := by
    rw [RMA.distE, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringAux_507 : StepH ((APF.RMA.box (yo B.X) (y))) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmodZMod C₀ + 1), StepH (B.g (i + 1) • ((APF.RMA.box (yo B.X) (y)))) (R + 2 * s.lam * s.t) := fun i =>
    (stepH3 (δ := 0) _).1 subringAux_507
  have oneInf : (fun i : Fin (s.boxSubmodZMod C₀ + 1) => B.g (i + 1) • ((APF.RMA.box (yo B.X) (y)))) =
      fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω)) (y)) :=
    funext fun i => by rw [isoWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlA2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exMatIsUnit (cardBd p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqEval S L (ϑ := s.polyMvP 16) (r := r) (by rw [← NNReal.coe_pos, polyMvP]; exact hValuePos_4) (cardBd p) hJ₀
    (cellA r hr').1 (by positivity) (by rw [polyMvP]; linarith) (fun i => B.g (i + 1)) subringAux_507 hz (polyMvP ▸ hξ)
  refine ⟨L.evalEq_14 0 ξ, err, e₀, e₁, (L.stepCondIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBddDeg2 xEqZero hy wrap (fun i => ?_) (oneInf ▸ hξ)
      (range.mono small)
    rw [← oneInf]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valEqZero4 (B.g (i + 1)), dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundEq := distBd (yo B.X) (hiN s.srMem s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist8] at hDistBoundEq
    rw [polyMvP]
    linarith [dist_triangle subringAux_19 (S.evalEqZero2 ((APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E)))) (S.evalEqZero2 ((APF.RMA.box (yo B.X) (y)))), he E hE,
      (cellA r hr').2]
end
end
end
/- P.M25528 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ShareSmul
variable [Arithmetic.AbsCast.srA]
open RMA ENNIsDns
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : PairComm s m q q')
include h
end Box
theorem Arithmetic.AbsCast.arithmeticSubIff_9 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [Arithmetic.AbsCast.cBd 7 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem Arithmetic.AbsCast.arithmeticSubIff_10 (n C₀ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J,
    SrLam ((p.1 : ℕ) ^ n) s.lam s.srMem (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.nLeLam 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep (n * (C₀ + 1)) (Arithmetic.AbsCast.addLeSr2 n C₀),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 80 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with
    s ⟨ht, htlAux, hLamEqDivEqMulInv⟩ binBd hn hl h80 hJA p
  have hJ0Aux : 0 < s.J := by linarith
  have hAlgNeZero : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hMatEval : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have partEnt : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hAlgNeZero.le, by unfold Sc.srMem; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, partEnt⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := binBd _ _ (by positivity) share (partEnt.trans (by linarith))
    rw [Sc.tiA, pow_one, pow_one, ← le_div_iff₀' hAlgNeZero] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem Arithmetic.AbsCast.kLtPow (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    PairComm s ((p.1 : ℕ) ^ n) (s.logLeRk2 n C₀ k') (s.logLeRk2 n C₀ k) := by
  filter_upwards [Arithmetic.AbsCast.arSubIff n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.cBd 18 (Arithmetic.AbsCast.xLeSr (by norm_num))] with
    s mulEqCard ⟨_, _, base⟩ hJA p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.algMap n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have powBd65 : ∀ i, 1 ≤ i → s.algMap n C₀ ≤ s.logLeRk2 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.leLeftLamLe _ _ _, s.leLeftLamLe _ _ _, fun X hX => (mulEqCard _ X (powBd65 k' (by omega)) hX).2 p,
    fun Y hY => (mulEqCard _ Y (powBd65 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.logLeRk2 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.logLeRk2, Sc.logLeRk2]
    push_cast
    have pow : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.algMap n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.algMap n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
      _ ≤ (s.algMap n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end
end
end
/- P.M27083 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA MatIsSymmCases
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem Arithmetic.AbsCast.distLeMul_33 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : a + 1 ≤ Arithmetic.AbsCast.srA.al) (hAddLeAr : c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → dist G (stabProj B.Y G) ≤ 3 * s.erA a := by
  filter_upwards [Arithmetic.AbsCast.bLeDist hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arSubIff n (le_trans (by norm_num) h₀),
    Arithmetic.AbsCast.arSubIff6,
    Arithmetic.AbsCast.valPos13 h₀,
    Arithmetic.AbsCast.mulBd7 1 a (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalEqDep 4 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 2 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hd mulEqCard hat hP tiA erA ht hl hJA hJ₁ 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr
  have size : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (ex n j) := (Nat.le_self_pow (by unfold ex; omega) _).trans (Nat.le_add_right _ _)
  have valE2 : LocU B.Y := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).2.1
  have hSizeEq_7 := mulEqCard _ B.Y size valE2
  refine distBd30 B.Y G fun g hg => ?_
  have lift := hG.lift.g (fun p => ((𝒮 p).T.eqvReflMat j hj.le).eqv) hSizeEq_7.1 g
  rw [show moveVar g (lieLeNorm B.Y) = lieLeNorm (moveVar g B.Y) from rfl, hg] at lift
  have read := hd (g • G) G _ _ (hG.rat.g hA g) hG.rat (by linarith)
    (by linarith [le_self_pow₀ hJ₁ (by norm_num : 3 ≠ 0)])
  have xLeAdd_2 : s.erA a ≤ 1 / 4 := (erA.2.1 ha).trans (by rw [Sc.erA, pow_one, one_div]; gcongr)
  obtain ⟨p, ⟨h₁, h₂⟩, h₃⟩ := ((lift.depGt hG.lift).depGt read).jLeRk (by linarith) hP
  obtain ⟨E, hE⟩ := hat hSizeEq_7 p
  linarith [h₁ E hE, h₂ E hE, dist_triangle_right (A.reduceFil p.1 (g • G)) (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))]
omit hA in
private theorem Arithmetic.AbsCast.injectiveLeErr
    [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (r : ℕ) (z : Fin (s.boxSubmodZMod C₀ + 1) → A.M.F)
    (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    (∀ i, StepStep (z i) (s.polyMvP 16) (r * s.polyMvP 16)) → (∀ p σ, 0 ≤ err p σ) →
    (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) → ∃ σ, Function.Injective (boxMod2 ℚ ∘ σ) ∧
      radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
        (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ 1 ∧
      EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
        ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := by
  filter_upwards [Arithmetic.AbsCast.mulLeLam_4 h₀,
    Arithmetic.AbsCast.cLeLam 11 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.valPos13 h₀,
    Arithmetic.AbsCast.antitoneBd] with s sizes hl hP anti r z err hr hz e₀ e₁
  obtain ⟨count, -, many, prime⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have inj : Function.Injective (boxMod2 ℚ : Fin (s.boxSubmodZMod C₀ + 1) → ℚ) := fun i i' e =>
    Fin.ext (Nat.succ_injective (Nat.cast_injective e))
  have cellA : 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ≤ 5 * s.tiA 12 :=
    calc 5 * r * (s.polyMvP 16 : ℝ) ^ 2 = 5 * (s.polyMvP 16 * (r * s.polyMvP 16)) := by ring
      _ ≤ 5 * (s.polyMvP 16 * s.lam ^ 4) := by gcongr
      _ = 5 * s.tiA 12 := by rw [lamEq_5 l₀.le, lamEq_8 l₀ 12 4]
  have elimNeZero := (injectiveDataLePow A.mass pos (cardAux_37 inj) (by
    rw [Fintype.card_fin, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast many) hz).trans cellA
  have low : ∀ σ, -s.lam ^ 8 ≤ radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) +
      injectiveData_2 A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ := fun σ => by
    have : (𝔼 i, cPair (z i) (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ (boxMod2 ℚ i))) ≤ s.lam ^ 4 * s.lam ^ 4 :=
      Finset.expect_le Finset.univ_nonempty fun i _ => ((le_abs_self _).trans (matLeMul _ _)).trans
        (mul_le_mul (((hz i).2.filterLeB A.mass).1.trans hr) (((stepCondInjectiveData A.mass σ _).filterLeB A.mass).1.trans hr)
          (valNN _) (by positivity))
    linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ,
      sq_nonneg (radius (injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r z σ 0))]
  have mean : ∀ p : sm12 C₀ s.J, (𝔼 σ, (err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ)) ≤ 6 * s.tiA 12 := fun p => by
    have p₀ : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.2 p.1.2.pos
    have hInjectiveEq_25 : (𝔼 σ : Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1), injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) ≤ _ :=
      injectiveLePow_2 (addGt22 (K := AlgClosZMod p.1) p.1 p.1.2.pos (by have := (prime p).2; omega)) (2 * r)
    have nodes : (((2 * r : ℕ) : ℝ) ^ 2 / 2 + (2 * r : ℕ)) * (2 / (p.1 : ℕ)) ≤ s.tiA 12 / 2 := by
      have h₁ : (r : ℝ) ^ 2 ≤ s.lam ^ 40 := (pow_le_pow_left₀ r.cast_nonneg count 2).trans_eq (by ring)
      have h₂ : (r : ℝ) ≤ s.lam ^ 40 := count.trans (pow_le_pow_right₀ l₁ (by norm_num))
      have h₃ : s.tiA 12 * s.lam ^ 52 = s.lam ^ 40 := by unfold Sc.tiA; field_simp
      have h₄ := mul_le_mul_of_nonneg_left (prime p).1 (anti.2.2.1 12).le
      rw [← mul_div_assoc, div_le_iff₀ p₀]
      push_cast
      linarith
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    linarith [(e₁ p).trans cellA, hInjectiveEq_25.trans nodes]
  obtain ⟨σ, h₁, h₂⟩ := EvalGtNcard.addBound_154 _ (fun σ p => err p σ + 2 * injectiveAux_38 (boxMod2 (AlgClosZMod p.1)) σ) (τ := s.lam ^ 11) low
    (fun σ p => add_nonneg (e₀ p σ) (mul_nonneg two_pos.le (injectiveNonneg σ))) elimNeZero (anti.2.2.1 1) (by positivity)
    (mul_nonneg (by norm_num) (anti.2.2.1 12).le) (EvalGtNcard.filterH le_rfl mean)
  have t₁ : s.tiA 12 * s.lam ^ 11 = s.tiA 1 := lamEq_8 l₀ 1 11
  have t₂ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₃ : s.tiA 12 ≤ s.tiA 1 := anti.2.2.2 (by norm_num)
  have t₄ : 11 * s.tiA 1 ≤ 1 := by nlinarith [anti.2.2.1 1]
  have small : (6 * s.tiA 12 + (5 * s.tiA 12 + s.lam ^ 8) / s.lam ^ 11) / s.tiA 1 ≤ 1 := by
    have h₃ : s.lam ^ 8 * 11 ≤ s.lam ^ 10 := by
      rw [show s.lam ^ 10 = s.lam ^ 8 * s.lam ^ 2 by ring]
      gcongr
      nlinarith
    have h₄ : s.tiA 1 * s.lam ^ 11 = s.lam ^ 10 := by rw [pow_succ', ← mul_assoc, t₂, one_mul]
    have h₅ : 1 ≤ s.lam ^ 8 := one_le_pow₀ l₁
    rw [div_le_one (anti.2.2.1 1), ← le_sub_iff_add_le', div_le_iff₀ (by positivity), sub_mul, mul_assoc, t₁, h₄]
    linarith
  have good : EvalGtNcard (s.tiA 1) fun p => err p σ ≤ 1 ∧ Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) ∧
      ∀ v, boxMod2 (AlgClosZMod p.1) (σ v) ≠ 0 := h₂.mono (add_zero _).le fun p hp =>
    ⟨by linarith [injectiveNonneg (ν := boxMod2 (AlgClosZMod p.1)) σ], injectiveNeZero_2 (by linarith [e₀ p σ])⟩
  obtain ⟨p, -, hp, -⟩ := good.jLeRk (by linarith) hP
  refine ⟨σ, inj.comp hp.of_comp, ?_, good⟩
  linarith [injectiveDataNonneg A.mass (ν := boxMod2 ℚ) (ϑ := s.polyMvP 16) (z := z) σ]
omit hA in
private theorem Arithmetic.AbsCast.errGtLam (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ : A.M.F) (R D D' D'' ε ς : ℝ) (r : ℕ), InitH d 𝒮 B G ς D' → MvPIsLeft d 𝒮 B y R D ε →
    GaloisConjugateShifts d C₀ s y G R D'' r z₀ → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam → (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 →
    ∃ (u : ∀ p, (𝒮 p).W.M.F) (err : sm12 C₀ s.J → (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ p σ, 0 ≤ err p σ) ∧
      (∀ p, (𝔼 σ, err p σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2) ∧ EvalGtNcard (ε + ς + s.tiA 16) fun p =>
        StepH (u p) (R + 2 * s.lam * s.t) ∧
        sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X (u p))) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 (u p)) ≤ √(err p σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1 := by
  classical
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_12 n h₀ a' (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s loc ht hl 𝒮 j hj B G y z₀ R D D' D'' ε ς r
    hG hy hz hε hn hr
  clear hAddLeArith_2
  obtain ⟨suppLeLog, card, good⟩ := (hy.shadow.depGt hG.lift).depGt hz.red
  have one : ∀ p : sm12 C₀ s.J, ∃ (u : (𝒮 p).W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ),
      (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ (p.1.1 ∉ suppLeLog →
        StepH u (R + 2 * s.lam * s.t) ∧ sm7 (𝒮 p).T j (ε * s.lam + s.erA a' * s.lam) (locA3 B.X (stabProj B.X u)) ∧
        ∀ σ, Function.Injective (boxMod2 (AlgClosZMod p.1) ∘ σ) →
          dist (injectiveData (A.res p.1).mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • A.reduceFil p.1 z₀) σ 0)
            ((𝒮 p).evalEqZero2 u) ≤ √(err σ) + (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) + 1) := fun p => by
    by_cases hp : p.1.1 ∈ suppLeLog
    · exact ⟨0, 0, fun _ => le_rfl, by simpa using by positivity, fun h => absurd hp h⟩
    obtain ⟨⟨⟨yo, sh, range, opTgt⟩, lift⟩, red⟩ := good p hp
    have size : radius (yo B.X) ≤ s.t ^ 2 * s.lam := by
      have h₁ := distBd15 ((𝒮 p).evalEqZero2 (yo B.X)) (A.reduceFil p.1 y)
      rw [((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 y).2, dist_comm] at h₁
      have h₂ : (2 * s.t + ε) * s.lam ≤ s.t ^ 2 * s.lam := by gcongr; nlinarith
      linarith
    obtain ⟨u, err, e₀, e₁, e₂⟩ := loc p (A.res p.1) (𝒮 p) j hj B yo _ R
      (ε * s.lam + hiN s.srMem s.lam * ς + 3 * s.tiA 16) r (A.reduceFil p.1 z₀) sh range size hz.low hr
      ((stepCondRes p.1).2 hz.cellA) fun E hE => by
        have box := distBd (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 (yo B.X))
          (hiN s.srMem s.lam • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
        rw [RMA.distE] at box
        rw [(𝒮 p).coneMatEq, (𝒮 p).isoEqEq]
        refine (dist_triangle _ _ _).trans ((add_le_add red box).trans ?_)
        linarith [mul_le_mul_of_nonneg_left (lift E hE) (hiN s.srMem s.lam).coe_nonneg]
    exact ⟨u, err, e₀, e₁, fun _ => e₂⟩
  choose u err e₀ e₁ e₂ using one
  exact ⟨u, err, e₀, e₁, suppLeLog, card, e₂⟩
private theorem Arithmetic.AbsCast.powLeLam_10 (a c : ℕ) (ha : 1 ≤ a)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : a + 1 ≤ Arithmetic.AbsCast.srA.al) (hAddLeAr : c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y z₀ u y' : A.M.F) (R D D' ε Ψ : ℝ) (r : ℕ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    MvPIsLeft d 𝒮 B y R D ε → GaloisConjugateShifts d C₀ s y G R D' r z₀ → radius y ≤ 2 * s.t * s.lam → radius u ≤ s.lam ^ 4 →
    u.mom1 = z₀.mom1 → cPair z₀ (stabProj B.Y G) ≤ cPair u (stabProj B.Y G) → dist y' (stabProj B.X u.negShift) ≤ s.tiA 16 →
    Ψ ≤ radius z₀ ^ 2 - radius u ^ 2 + 2 → radius y' ^ 2 ≤ radius y ^ 2 - Ψ + 40 * s.erA a * s.lam ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.distLeMul_33 (n := n) hA h₀ a c ha (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep 3 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 140 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 10 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.oneLeLam_2 a (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd]
    with s famZMod_3 ht hl hl' one anti 𝒮 j hj B G y z₀ u y' R D D' ε Ψ r hG hy hz hn hu mean pos opTgt hΨ
  clear hAddLeArith_2 hAddLeAr
  have l₀ : 0 < s.lam := by linarith
  have ϱ := arithmeticLeLam l₀.le (by linarith)
  have t₁ : s.tiA 1 * s.lam = 1 := by rw [Sc.tiA, pow_one, inv_mul_cancel₀ l₀.ne']
  have t₂ : s.tiA 2 * s.lam = s.tiA 1 := by simpa using lamEq_8 l₀ 1 1
  have t₃ : s.tiA 3 * s.lam = s.tiA 2 := by simpa using lamEq_8 l₀ 2 1
  have t₄ : s.tiA 16 ≤ s.tiA 3 := anti.2.2.2 (by norm_num)
  have t₅ : s.tiA 16 * s.lam ^ 4 ≤ s.tiA 1 := (lamEq_8 l₀ 12 4).trans_le (anti.2.2.2 (by norm_num))
  have p₁ := anti.2.2.1 1
  have p₃ := anti.2.2.1 3
  have hAntiEq_2 := anti.2.2.1 16
  have hMulEq_85 : 10 * s.tiA 1 ≤ 1 := by nlinarith
  have cellA : 3 * s.tiA 16 ≤ s.tiA 2 := by nlinarith
  have real41 : radius G ≤ s.t + 1 := (hG.rat.range.filterLeB A.mass).1
  have total : radius y + hiN s.srMem s.lam * radius G + 1 ≤ 7 * s.t * s.lam := by
    have := mul_le_mul ϱ real41 (valNN G) (by positivity)
    nlinarith
  have contDiffAtE := logDetEq B (s.leLeftLamLe ..) (s.leLeftLamLe ..) hy.rat.mean hG.rat.mean hy.hDistBound_3 (famZMod_3 𝒮 j hj B G hG)
    hG.off (hz.opTgt.trans cellA) pos (by rw [mean]; linarith [hz.mean]) (anti.2.2.2 (Nat.zero_le 2)) total
  have e₁ : 20 * s.tiA 2 * (7 * s.t * s.lam) ≤ 1 :=
    calc 20 * s.tiA 2 * (7 * s.t * s.lam) = s.tiA 2 * s.lam * (140 * s.t ^ 1) := by ring
      _ ≤ s.tiA 1 * s.lam := by rw [t₂]; gcongr
      _ = 1 := t₁
  have e₂ : (hiN s.srMem s.lam : ℝ) ^ 2 * (3 * s.erA a) ^ 2 ≤ 36 * s.erA a * s.lam ^ 2 :=
    have := anti.1 a
    calc _ = (hiN s.srMem s.lam : ℝ) ^ 2 * (9 * s.erA a * s.erA a) := by ring
      _ ≤ (2 * s.lam) ^ 2 * (9 * s.erA a * 1) := by gcongr; exact anti.2.1          (Nat.zero_le a)
      _ = 36 * s.erA a * s.lam ^ 2 := by ring
  have e₃ : 1 ≤ s.erA a * s.lam ^ 2 := by nlinarith
  have close : radius y' ≤ radius (stabProj B.X u) + 3 * s.tiA 16 := by
    have h₁ := (distBound_34 B.X u.negShift u).trans_eq (dist7 u)
    rw [mean] at h₁
    linarith [distBd15 y' (stabProj B.X u.negShift), distBd15 (stabProj B.X u.negShift) (stabProj B.X u), hz.mean]
  have short : radius (stabProj B.X u) ≤ s.lam ^ 4 := (projBd (smMatCl B.X).1 (smMatCl B.X).2 u).trans hu
  have e₄ := pow_le_pow_left₀ (valNN _) close 2
  have e₅ := mul_le_mul_of_nonneg_left short hAntiEq_2.le
  have e₆ : s.tiA 16 * s.tiA 16 ≤ s.tiA 1 * s.tiA 1 :=
    mul_self_le_mul_self hAntiEq_2.le (anti.2.2.2 (by norm_num))
  have e₇ : s.tiA 1 * (10 * s.tiA 1) ≤ s.tiA 1 * 1 := by gcongr
  linarith
theorem Arithmetic.AbsCast.lamBound_26 (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = a' + 1 ∧ (∀ c : ℕ, c + 95 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 622 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F) (R D ε : ℝ), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) → MvPIsLeft d 𝒮 B y R D ε →
    R ≤ s.lam ^ 3 → D ≤ s.J → ε ≤ 1 / 2 → radius y ≤ 2 * s.t * s.lam →
    ∃ (y' : A.M.F) (Ψ : ℝ), 0 ≤ Ψ ∧ MvPIsLeft d 𝒮 B y' (R + 4 * s.lam * s.t) (D + s.lam ^ C') (ε + s.erA a') ∧
      radius y' ^ 2 ≤ radius y ^ 2 - Ψ + s.erA a' * s.lam ^ 2 ∧ MatAlg B y G (s.erA a') (3 * √Ψ + 1))) := by
  refine ⟨a' + 1, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hAr2, label⟩ := Arithmetic.AbsCast.dLeArith hA h₀ c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, proj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ 16 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 43, by omega, ?_⟩
  filter_upwards [label,
    proj,
    Arithmetic.AbsCast.errGtLam (d := d) (n := n) h₀ a' (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.injectiveLeErr (A := A) h₀,
    Arithmetic.AbsCast.injectiveBound hA h₀,
    Arithmetic.AbsCast.powLeLam_10 (n := n) hA h₀ (a' + 1) c (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulLeLam_4 h₀,
    Arithmetic.AbsCast.evalEqDep 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 4 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 10 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd 3 (C₁ + 42) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.powBdA19 40 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 4 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s label proj labelProj nodes prodEqCard drop sizes ht hl hl' hJA hJ' anti erA one tiA
      𝒮 j hj B G y R D ε hG hy hR hD hε hn
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  have l₀ : 0 < s.lam := by linarith
  have l₁ : 1 ≤ s.lam := by linarith
  have scale : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have pos : 0 < s.polyMvP 16 := by rw [← NNReal.coe_pos, lamEq_5 l₀.le]; exact anti.2.2.1 16
  have hMulEq_85 : ∀ k, 1 ≤ k → s.tiA k ≤ 1 / 10 := fun k hk =>
    (anti.2.2.2 hk).trans (by rw [Sc.tiA, pow_one, one_div]; gcongr)
  have hErr := hMulEq_85 16 (by norm_num)
  have lt : 20 ≤ s.lam * s.t := by nlinarith
  simp only [pow_zero, mul_one, add_zero, pow_one] at erA hl
  have hAntiEq := anti.1 (a' + 1)
  obtain ⟨r, z₀, hz⟩ := label y G R D hy.rat hG.rat hR hD
  have hr : (r : ℝ) * s.polyMvP 16 + 1 ≤ s.lam ^ 4 := by
    have h₁ : s.lam * (4 * s.t) ≤ s.lam ^ 2 := by rw [sq]; gcongr
    have h₂ : s.lam ^ 3 * 10 ≤ s.lam ^ 4 := by rw [pow_succ _ 3]; gcongr
    linarith [hz.high, scale (show 2 ≤ 3 by norm_num), pow_nonneg l₀.le 3]
  have hr' : (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 := by linarith
  obtain ⟨uo, err, e₀, e₁, shadow⟩ := labelProj 𝒮 j hj B G y z₀ R D _ _ ε _ r hG hy hz hε hn hr'
  obtain ⟨σ, inj, Q₁, good⟩ := nodes r (fun i => B.g (i + 1) • z₀) err hr'
    (fun i => (stepH3 _).2 hz.cellA) e₀ e₁
  have c₁ := scale (show C₁ ≤ C₁ + 42 by omega)
  have c₂ := scale (show 42 ≤ C₁ + 42 by omega)
  have J₂ : s.J * 2 ≤ s.J ^ 2 := by rw [sq]; gcongr
  obtain ⟨fin, height, red⟩ := prodEqCard r z₀ (fun i => B.g (i + 1)) σ hz.fin hz.cellA hr'
    (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)]) inj
  have psi := injectiveDataMass (W := A.toGsGeo) (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1)) z₀ σ
  set ξ := injectiveData A.mass (boxMod2 ℚ) (s.polyMvP 16) r (fun i => B.g (i + 1) • z₀) σ
  have mean : (ξ 0).mom1 = z₀.mom1 := injectiveDataEq A.mass pos inj z₀ hz.cellA (fun i a => A.rank_act _ _ _) 0
  have small : |(ξ 0).mom1| ≤ 2 * s.tiA 16 := mean ▸ hz.mean
  have range : StepH (ξ 0) (r * s.polyMvP 16) := stepCondInjectiveData A.mass σ 0
  obtain ⟨y', rat, opTgt, lift⟩ := proj 𝒮 B.X (ξ 0).negShift _ _ uo ⟨_, dependsCoord _ _⟩ (IsRat.isMaxIffAlgMap hA fin range)
    (by linarith [scale (show 4 ≤ 16 by norm_num)]) (by linarith [hz.ht, pow_nonneg l₀.le (C₁ + 42)])
  refine ⟨y', 𝔼 i : Fin (s.boxSubmodZMod C₀ + 1), dist (B.g (i + 1) • z₀) (ξ (boxMod2 ℚ i)) ^ 2,
    Finset.expect_nonneg fun _ _ => sq_nonneg _, ⟨rat.mono (by linarith [hz.high]) ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h₁ : s.lam ^ (C₁ + C₂ + 42) * 10 ≤ s.lam ^ (C₁ + C₂ + 43) := by rw [pow_succ _ (C₁ + C₂ + 42)]; gcongr
    linarith [hz.ht, scale (show C₁ + 42 ≤ C₁ + C₂ + 42 by omega), scale (show C₂ ≤ C₁ + C₂ + 42 by omega),
      pow_nonneg l₀.le C₂]
  · exact (CAT0.distBd14 ((smMatCl B.X).1.projSmul (smMatCl B.X).2) y' (smMat11 B.X _)).trans
      (opTgt.trans (anti.2.2.2 (by norm_num)))
  ·
    have valE2 : LocU B.X := (indepIff.1 (B.valE2 (s.leLeftLamLe ..) (s.leLeftLamLe ..))).1
    refine (((shadow.depGt good).depGt red).depGt lift).mono ?_ fun p ⟨⟨⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩, h₇⟩, h₈⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num)]
    have read := (eqvEqY valE2 (smMat11 B.X (uo p))).2
    refine ⟨_, h₂.mono (add_mul _ _ _).ge, ?_, ?_⟩ <;> rw [read]
    · exact (h₁.stabProj B.X).mono (by linarith)
    have d₁ := (distBd3 p.1 (ξ 0).negShift (ξ 0)).trans_eq (dist7 _)
    have d₂ := h₇ h₅ 0 fun v => Nat.cast_zero.trans_ne (h₆ v).symm
    have d₃ := h₃ σ h₅
    have rat4 : √(err p σ) ≤ 1 := Real.sqrt_le_one.2 h₄
    have hRed3 := mul_le_mul_of_nonneg_right (arithmeticLeLam l₀.le (by linarith)) hAntiEq.le
    have rationalAux_5 := mul_le_mul_of_nonneg_right erA l₀.le
    rw [Nat.cast_zero, Nat.cast_zero] at d₂
    have chain := (dist_triangle4 _ _ _ _).trans (add_le_add_three (d₁.trans small) d₂ d₃)
    refine (h₈.trans (add_le_add_left chain _)).trans ?_
    linarith [hMulEq_85 21 (by norm_num)]
  ·
    have product : cPair z₀ (stabProj B.Y G) ≤ cPair (ξ 0) (stabProj B.Y G) :=
      matrixBound_38 A.mass pos inj z₀ _ hz.cellA (fun i a => by
        rw [stepEq_22, ← mat11 (B.g (i + 1)) (L2F.ofLatEl (z₀.step a)), smMat11 B.Y G _ (B.mvPolynomialInl_2 _)]) 0
    refine (drop 𝒮 j hj B G y z₀ (ξ 0) y' R D _ ε _ r hG hy hz hn ((range.filterLeB A.mass).1.trans hr') mean product
      opTgt (psi.trans_le (by linarith))).trans ?_
    linarith [mul_le_mul_of_nonneg_right erA (sq_nonneg s.lam)]
  ·
    obtain ⟨count, -, -, prime⟩ := sizes r hr'
    refine ((good.depGt red).depGt hz.red).mono ?_ fun p ⟨⟨⟨_, h₁, _⟩, h₂⟩, h₃⟩ => ?_
    · linarith [anti.2.2.2 (show 1 ≤ 16 by norm_num), anti.2.2.2 (show 1 ≤ 21 by norm_num), anti.2.2.1 1]
    have mvPLeRk : 8 * (2 * r) ≤ (p.1 : ℕ) := by
      have : ((8 * (2 * r) : ℕ) : ℝ) ≤ (p.1 : ℕ) := by
        push_cast
        linarith [(prime p).1, scale (show 20 ≤ 52 by norm_num)]
      exact_mod_cast this
    have move := distBd56 p.1 mvPLeRk (prime p).2 B.g_add z₀ ξ _ _ (h₂ h₁)
    refine (dist_triangle4 _ (B.g p.1 • A.reduceFil p.1 z₀) (A.reduceFil p.1 z₀) _).trans ?_
    rw [dist_smul, dist_comm _ (A.reduceFil p.1 z₀)]
    linarith [hMulEq_85 21 (by norm_num)]
end
end
end
/- P.M99457 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA ShareSmul
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Γ : Type} [W.IsDense]
private theorem Arithmetic.AbsCast.lamBound_31 (c : ℝ) (b : ℕ)
    (hT : c ≤ Arithmetic.AbsCast.srA.T) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ x : ℝ,
    x ≤ c * s.t * s.erA (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.erA b * s.lam := by
  filter_upwards [Arithmetic.AbsCast.powBdA19 c 1 (2 * b) hT,
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.cLeLam 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.erA b ^ 2 = s.erA (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem Arithmetic.AbsCast.distLePolyIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 5 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)), ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist z ((APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E))) ≤ 1) ∧
      (radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.erA a * s.lam →
        sm7 T j (s.erA a' * s.lam) (locA3 B.smZMod5 (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_9 h₀,
    Arithmetic.AbsCast.arithmeticSubIff_10 n C₀,
    Arithmetic.AbsCast.kLtPow n h₀,
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.lamBound_31 40 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.powBdA19 3 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (2 * (a' + 1) + 1 + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hp ok sz ⟨ht, htlAux, _⟩ root last one one' p W _ T j hj B
  clear hAddLeArith_2
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [dimA] at opTgt main
  refine ⟨z, sr8, fun E hE => (opTgt E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.erA (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem Arithmetic.AbsCast.polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 4 * a' + 11 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ (B : Box (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (s.logLeRk2 n C₀ 1)) (δ : ℝ) (yh), SubmodSubmodCondCond T j δ yh →
    ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) → dist z ((APF.RMA.box (yh E₁) (s.lamE • T.G j E₂))) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erA a * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.erA a * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))) ≤ s.erA a * s.lam →
        ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) → dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) (T.q j E) ≤ s.erA a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_9 h₀,
    Arithmetic.AbsCast.arithmeticSubIff_10 n C₀,
    Arithmetic.AbsCast.kLtPow n h₀,
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.lamBound_31 320 b (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBound_31 572 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.powBdA19 17 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.oneLeLam_2 (2 * b + 1 + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalEqDep (2 * √(n + 1)) (Arithmetic.AbsCast.addLeSubring_12 n)] with
    s hp ok sz ⟨ht, htlAux, _⟩ root algebraMapEqZero_3 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear hAddLeArith_2
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := lamLeSubmodZMod (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, dimA] at opTgt main
  refine ⟨z, sr8, fun E₁ E₂ h₁ h₂ => (opTgt E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.erA (2 * b + 1 + 1) * s.lam with hx
  have idealQuotient : x ≤ s.erA b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have pointSubmod_2 : s.erA b * s.lam ≤ s.erA c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have isSymmOneUnivEq : s.erA b * s.lam ≤ s.lam * s.t := by
    have : s.erA b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := algebraMapEqZero_3 (22 * (s.erA b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.erA b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.erA b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hMulLeMulOfNonnegRightEq_24 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hMulLeMulOfNonnegRightEq_24
  linarith
end
end
end
/- P.M98613 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.ENNIsDns
variable [Arithmetic.AbsCast.srA]
open RMA
theorem Arithmetic.AbsCast.lamBd11 (c : ℕ)
    (hAddLeAr : 4 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, s.lam ^ c * zilberHeights s ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.nLeLam c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s h h0
  clear hAddLeAr
  exact h _ _ (by positivity) le_rfl le_rfl
theorem Arithmetic.AbsCast.subIff12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ p : sm12 C₀ s.J, PowSqLe s n C₀ p.1 := by
  filter_upwards [Arithmetic.AbsCast.cBd 10 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalEqDep (n + 1) (Arithmetic.AbsCast.addLeSr n),
    Arithmetic.AbsCast.evalE9 1 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd11 3 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cLeLam 16 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.mulLePow2 n (by omega : 1 ≤ C₀),
    Arithmetic.AbsCast.evalE9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (Arithmetic.AbsCast.addLeSr4 n C₀) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.evalEqDep ((n + 4) * C₀ + 21) (Arithmetic.AbsCast.addLeSr7 n C₀)]
    with s hJA ⟨ht, htlAux, hLamEqDivEqMulInv⟩ hn hsq hκ exp148 ⟨_, hMulEqBy_2, hbase⟩ diffExp hc p
  set b : ℝ := (s.algMap n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have isCM4 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    isCM4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have htLeRk : ∀ k, (s.logLeRk2 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.logLeRk2, hb]
  have hbkAux : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJA, ht, hn, htlAux, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.tiA 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * zilberHeights s ≤ s.lam * s.lam ^ 2 * zilberHeights s := by gcongr; exact valNonneg23 s
      _ = s.lam ^ 3 * zilberHeights s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.logLeRk2 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [htLeRk]; positivity) (by rw [htLeRk, pow_succ]; nlinarith [hbkAux k])
      _ = (k + 1) * s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [htLeRk, htLeRk, pow_succ b]
    nlinarith [hbkAux k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkAux k))]
  · rw [htLeRk, pow_succ b]
    nlinarith [hbkAux k]
namespace PowSqLe
variable {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p)
include h
end PowSqLe
end
end
end
/- P.M20377 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA ENNIsDns
private theorem addEq_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
private theorem valPos29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
private theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
private theorem addBound_181 (s : Sc) (n C₀ k : ℕ) : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
private theorem lamEq_22 {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.matZMod (2 * a)) = s.erA a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  have := h.lamStrictBd
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.erA; positivity), Sc.erA, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem Arithmetic.AbsCast.arithmeticSubIff_13
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F), sm7 T j δ yo →
    PderivGt T s j δ (s.logLeRk2 n C₀ (ex n j)) yo → SubmodZModIndepLamData T j (10 * δ + 1) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀,
    Arithmetic.AbsCast.arSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (sumLeCard n j)
  have subMemQ := fun (Y : MSS → ZMod (s.logLeRk2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [valPos29 n j]; exact addBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub14, -⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) sub14.1
    exact dist_nonneg.trans (hS.up E' E (finLI eAux sub14 hElim_2))
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBd22 (by exact_mod_cast NeZero.pos _) (by rw [addEq_187 hj]; exact h.ratio _)
  · rw [valPos29 n j]
    exact_mod_cast h.powBoundAux_144 _
theorem Arithmetic.AbsCast.existsSubIffIsDense (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 6 * a' + 9 ≤ Arithmetic.AbsCast.srA.al) : ∃ r a : ℕ, r = 2 * a' + 2 ∧ a = 6 * a' + 8 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))),
    sm7 T j (s.erA a * s.lam) yo → SubmodZModIndepLamData T j (s.erA a * s.lam) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo →
    LocU (pairV X X') →
    let v := stabProj X' ((APF.RMA.box (s.matZMod r • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X')))))
    radius (polyIff v) ≤ s.erA a * s.lam →
    ∃ yh, SubmodSubmodCondCond T j (s.erA a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist v (yh E) ≤ s.erA a' * s.lam) := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, by omega, by omega, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀,
    Arithmetic.AbsCast.arSubIff n (by omega : 1 ≤ C₀),
    Arithmetic.AbsCast.oneLeLam_2 (r + (2 * r + 1) + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.powBdA19 10 r (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.powBdA19 30 (2 * r + 1) r (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.powBdA19 5 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBd4 last p W _ T j hj yo X X' hS hP hu v hvAux
  clear hAddLeArith_2
  have h := num p
  have hl := h.lamStrictBd
  have ht : 0 < s.t := by linarith [h.hPowBd14]
  obtain ⟨E₀, eqvAux_53, hSubmodDistinct_4⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)) ≤ s.erA (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.erA (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.erA (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.matZMod r * s.lam * s.t) * (5 * (s.matZMod r * (s.erA (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.erA (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.erA (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.erA r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.erA, Sc.erA]; ring
  obtain ⟨yh, hM, hd⟩ := eval8 h hj (h.logBound_75 (sumLeCard n j)) (h.powBoundAux_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (lamEq_22 h (a' + 1)).le hS hP hu eqvAux_53 hSubmodDistinct_4 hvAux
  have fin : 5 * (s.erA (a' + 1) * s.lam) ≤ s.erA a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
theorem Arithmetic.AbsCast.distLeLam_4 (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : 2 * a' + 3 ≤ Arithmetic.AbsCast.srA.al) : ∃ r : ℕ, r = 2 * a' + 2 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))) (V : MSS → ℤ),
    LocU X' → Indep X' V → MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V ((APF.RMA.box (s.matZMod r • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))))) (s.lamE • T.G (j + 1) E) ≤ s.erA a' * s.lam) := by
  refine ⟨2 * (a' + 1), by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀,
    Arithmetic.AbsCast.arSubIff n (by omega : 1 ≤ C₀),
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.powBdA19 4 0 a' (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 1 (2 * (a' + 1)) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  clear hAddLeArith_2
  have h := num p
  obtain ⟨X₀, eAux_3, hSubmodDistinct_5⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eA2, hSmNe3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundAux_87] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1))
  have hmqAux : (s.logLeRk2 n C₀ (ex n (j + 1)) : ℝ) / s.logLeRk2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.hJBound]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logLeRk2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, dist12, hd⟩ := maxIdealId2 h (T := T) hj (h.hLogBd14 _ (sumLeCard n (j + 1))) (h.powBoundAux_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqAux eAux_3 hSubmodDistinct_5 eA2 hSmNe3
  refine ⟨E₀, dist12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBd.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [lamEq_22 h]
  linarith
theorem Arithmetic.AbsCast.smBd5 (c : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeAr : 4 * c + 5 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (x x' : (MSS → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MSS → ℤ) (Q : ℤ) (E' : MSS → ZMod ((p.1 : ℕ) ^ n)),
    CtrEqv x → CtrEqv x' → Le x (entF W) → Le x' (entF W) → Loc X → Loc Y → MatPosBits s n C₀ (fun ω => X ω + Q * Y ω) →
    LocU E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) ((APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂)))) (x E) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.subIff12 n h₀,
    Arithmetic.AbsCast.lamBd11 (c + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd4 8 0 c (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eAux hi hSmNe2
  clear hAddLeAr
  obtain ⟨L₀, eA2, hSmNe3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symNe (num p) hx hx' le eA2 hSmNe3 eAux hi hSmNe2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valNonneg23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end
end
end
/- P.M82468 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open APF APF.Ultralimits RMA
variable {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ]
structure Datum (Z : σ → sm16) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ) (π' : ℝ) where
  g : Fin k → sgEquiv
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, saMvP (submodAux_21 (g v) Z) (sm42 Z α γ 1 (N v)) π'
  E : AGG.SuppDeg A k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
namespace Datum
variable {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : Datum Z α γ y ρ k N H π')
def fiber (s : ℤ × ℤ) : A.M.F := F.E.rHBd (atTopElim s)
def SrLam (_F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop := IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def suppLeUniv (_F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end Datum
end Arithmetic.E.PminBigOperatorsTheory
end
end
/- P.M66878 -/
section
noncomputable section
namespace Arithmetic.E.UFRep.RealDep.LamLowDepData
open APF
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (h : K.LamLowDepData)
include h
theorem leTransOnePosLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.leTransOnePosLe
theorem starPos : (0 : ℝ) < K.Q := one_pos.trans_le h.leTransOnePosLe_2
theorem addBoundPowPosLe : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBd6
theorem powBd2 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
theorem oneLeLam (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
theorem relLe {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j := pow_le_pow_right₀ h.leTransOnePosLe_2 hij
theorem powLeF {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i := mul_le_mul_of_nonneg_right h.leTransOnePosLe (h.powBd2 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.relLe hij
theorem powBoundAux_13 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by exact_mod_cast h.powLeF hij
theorem oneLePow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.oneLeLam i
theorem oneBound_6 : 1 ≤ K.J := (h.oneLeLam 60).trans h.hJBound
theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
theorem lamBound_3 : 1 ≤ K.lam := (h.oneLeLam 60).trans h.powBd15
theorem lamStrictBd : 0 < K.lam := one_pos.trans_le h.lamBound_3
theorem powBoundAux_20 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powBd2 j) (h.powBd2 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.powLeF hij) hx
theorem powEq_15 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.powBd2 a).ne'
  have h₂ := (h.powBd2 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem lamEq_4 (i : ℕ) : K.erA i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem lamEq_3 : K.erA 0 = K.lam := by rw [lamEq_4, pow_zero, div_one]
theorem valPos4 (i : ℕ) : 0 < K.erA i := div_pos h.lamStrictBd (h.powBd2 i)
theorem powLeLeOneInvPosLe {i j : ℕ} (hij : i ≤ j) : K.erA j ≤ K.erA i :=
  div_le_div_of_nonneg_left h.lamStrictBd.le (h.powBd2 i) (h.relLe hij)
theorem mulBoundAux_6 {i j : ℕ} (hij : i < j) : 100 * K.erA j ≤ K.erA i := h.powBoundAux_20 h.lamStrictBd.le hij
theorem powEq_4 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.erA j = K.erA i := h.powEq_15 _ e
theorem addEq_58 (i : ℕ) : K.Q * K.erA (i + 1) = K.erA i := by simpa using h.powEq_4 (a := 1) (i := i) rfl
omit h in
theorem mulEqLam (i j : ℕ) : K.erA i * K.erA j = K.erA (i + j) * K.lam := by
  simp only [lamEq_4, pow_add]
  ring
theorem oneBound_7 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.erA i :=
  le_trans ((one_le_div (h.powBd2 60)).2 h.powBd15) (h.powLeLeOneInvPosLe hi)
theorem valuePos_8 : 0 < K.L := div_pos h.valuePos_3 (h.powBd2 13)
theorem powEq_14 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.powBd2 13).ne'
omit h in
theorem mulEqAdd_2 (i : ℕ) : K.L * K.erA i = K.erA (i + 13) * K.J := by
  simp only [lamEq_4, RealDep.L, pow_add]
  ring
theorem oneBound_26 : K.S.algIndepEqZero ≤ 1 := h.tr.1.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
theorem levelLeOne : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.lamBinEntropy_2.2.1
theorem powBoundAux_83 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powBd2 20).le).trans h.lamBinEntropy_2.2.2).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
theorem oneBound_22 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.oneLeLam 20) h.oneBound_6).trans h.powBoundAux_83
theorem xLtCard {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.W.card := hx.trans_lt h.logBd
theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.lamBound_3.trans h.low.2.2.2
theorem sigEq_2 : K.sig ^ 2 = K.S.κ' := Real.sq_sqrt (K.S.hValueNonneg_3.trans h.zilberHeights.2.1)
theorem lamLeSig : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lamStrictBd
  obtain ⟨h₁, h₂, h₃⟩ := h.zilberHeights
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sigPosAux : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lamStrictBd]) h.lamLeSig.1
theorem mulLeLam : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.addBoundPowPosLe (h.zilberHeights.2.1.trans h.zilberHeights.2.2) K.S.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
theorem mulBoundAux_13 : K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) ∧ (⌈K.erA 4⌉₊ : ℝ) ≤ 2 * K.erA 4 ∧ 0 < ⌈K.erA 4⌉₊ ∧ ⌈K.erA 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.valPos4 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.valPos4 4).le, h.oneBound_7 (i := 4) (by norm_num)]
  · exact ((h.powLeLeOneInvPosLe (Nat.zero_le 4)).trans_eq lamEq_3).trans h.low.2.2.2
end Arithmetic.E.UFRep.RealDep.LamLowDepData
end
end
/- P.M24185 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
def DepMatrixCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : Frobenius d n) {dep : ι → ℕ}
  (F : mat2 dep → sm16) (z : ι → ℤ) (g : sgEquiv) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → saMvP (submodAux_21 g F) (G.rkE dep z F) p' →
  UnivFilterH.NatDegreeBddDegreeCond_2 S F y e (p + p') m → UnivFilterH.NatDegreeBddDegreeCond_2 S F (g⁻¹ • y) e p m
def DepMatrixCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (PrimrecConstCond : ι → ℕ) (z : ι → ℤ)
  (E : mat2 dep → MSS → ZMod N), IsUnit (q : ZMod N) →
  (LocU (fun ω α => E α ω) → LocU fun ω α => valuationEqAeval_2 q PrimrecConstCond z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ PrimrecConstCond l * y l = z l) → G.rkE dep y (valuationEqAeval_2 q PrimrecConstCond 0 E) = valuationEqAeval_2 q PrimrecConstCond z E
def DepSpecialisesElimCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), (∀ z s t b, a.SubgroupEquivLocCond (a.specialisesElim z s t b)) ∧
  ∀ {α : Type} (U : α → matrixDep_5 A n (mat2 dep)) (x : sm6 α), (∀ i, a.SubgroupEquivLocCond (U i)) → a.SubgroupEquivLocCond fun P E => x.eval fun i => U i P E
def DepMatrixCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt a.wittVec4 (G.wt dep s t) - 3 * K.erA 9 * K.lam * K.J) ≤ d.D y
def DepMatrixCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (w : mat2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.ssrMvP a.F w x (K.erA 60) 100 1 →
  radius x.negShift ≤ K.Q * K.lam → logAux_2 d a.q a.Λ x ≤ 2 * K.erA 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.erA 4 ∧ -(K.erA 4 * K.J) ≤ poly2 d a.q a.Λ (x.step l)
def DepStdCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauDep K dep τ → Nonempty a.DepSubMembershipFinDepData
def DepCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : InrD dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  DepCond_2 s t → K.ssrMvP (G.rkE dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.submodAux_47 (y.step l) (a.specialisesElim z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def DepSubCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : matrixDep_5 A n (mat2 dep)) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c →
  (ϱ ≤ real38 → c ≤ c' → a.submodAux_47 T U real38 c') ∧ (a.submodAux_47 T' U' real38 c' → c + c' ≤ K.Q ^ 9 →
    a.submodAux_47 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.submodAux_47 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def DepSubCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → matrixDep_5 A n (mat2 dep)) (ϱ : ℝ) (c : ℕ) (x : sm6 α),
    x.ForAllA (fun i => a.submodAux_47 (f i) (U i) ϱ c) → saMvP2 x * (c + 1) ≤ K.Q ^ 9 →
    a.submodAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E) (saMvP2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : matrixDep_5 A n (mat2 dep)) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c → a.submodAux_47 T' U real38 c' → c + c' ≤ K.Q ^ 9 →
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60)
def DepSubgroupEquivCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, (∀ (g : sgEquiv) z s t (l : ℤ), DepCond_2 s t → saMvP (submodAux_21 g a.F) (G.rkE dep z a.F) K.π →
    a.submodAux_47 (cardPos2 A g ((V.x s t).step l)) (a.specialisesElim z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.submodAux_47 (cardPos2 A g ((V.x s t).step l)) (a.specialisesElim 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.SrLam x → a.submodAux_47 (V.val x) (V.coordPart x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.submodAux_47 (V.val x) (a.specialisesElim x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def DepForAllDataCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ x : sm6 (G.DepTight dep (ι → ℤ)), x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.StepGen (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    UnivFilterH.NatDegreeBddDegreeCond_2 K.S a.F ((N : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def DepIntegralEqCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : sm6 (G.DepTight dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).intE p = 0 → MatrixDepCond K a.q a.Λ a.F ω p → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  poly2 d a.q p (x.eval V.val) ≤ K.J * cPair (L2F.ofLatEl (x.eval V.val)).negShift (V.x 0 fun β => ω (G.InrD.submatId β)).negShift + K.erA 3 * K.J
def DepDist : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ t : InrD dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.erA 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0
section
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.DepSubMembershipFinDepData)
def DepForAllDataCond_4 : Prop := ∀ z (x : sm6 (G.DepTight dep (ι → ℤ))), a.IntLog z → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q → a.matDep2 z (x.eval V.val) ≤ K.erA 2 * K.J
def DepCond_12 : Prop := ∀ z (x : G.DepTight dep (ι → ℤ)), a.IntLog z → a.SrLam x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond x.y) → -(K.erA 2 * K.J) ≤ a.matDep2 z (V.val x)
def DepSigCond : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : InrD dep → ℝ≥0), a.IntLog z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.InrD.submatId β = l then 1 else 0) →
  BdH.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.erA 2 * K.J
def DepForAllDataCond_3 : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : sm6 (G.DepTight dep (ι → ℤ))), a.IntLog z → a.IntegralEqLogCond_2 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.ForAllA a.SrLam → x'.ForAllA a.SrLam → saMvP2 x + saMvP2 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.InrD.submatId β), γ⟩ ≤ x'.eval V.val →
  boundCondPrimesLog A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) -
    a.matDep2 z (x.eval V.val) - a.matDep2 0 (x'.eval V.val) + K.erA 2 * K.J
def DepAll2 : Prop := ∀ (𝒲 : List (sm6 (G.DepTight dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.ForAllA a.SrLam) → (𝒲.map saMvP2).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : mat2 dep → MSS → ZMod ((P : ℕ) ^ n), LocU (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |RLat.val (x.eval V.val) -
      RLat.val (x.eval fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig) P E)| ≤ saMvP2 x * (6 / (K.Q : ℝ) ^ 4)
end
def DepCond_9 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_4 V
def DepDepCondCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepCond_12 V
def ToBlocksCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepSigCond V
def Liouville : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_3 V
def NumRk : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepAll2 V
def polynomialMvPoly_4 {ι V : Type} (q : ℕ) (PrimrecConstCond : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (PrimrecConstCond l - e v l)
def OrderReductionHypothesesDepCond : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) (K : RealDep d T.n) (s : PPM.UFRep) (m : ℕ),
  AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 → DepTauDep K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def DepStdCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) {K : RealDep d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.LamLowDepData → K.Q ^ 12 ≤ Q' → AdmRules T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.PrimrecConstCond l) ∧ (∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)) ∧ polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0 ∧
    ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)
def DepOrderReductionHypothesesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) {K : RealDep d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (V : a.DepSubMembershipFinDepData)
  (s : PPM.UFRep) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.LamLowDepData → AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → AdmRules T Q' K.J a.q y e → (∀ r ∈ T.rules, a.IntegralEqLogCond_2 r.ω) → DepForAllDataCond_4 V → DepCond_12 V → DepSigCond V → DepForAllDataCond_3 V →
  ∃ L : AtomRulesTh.RelativeAr T s m (fun v l => intHt (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : sm6 (AtomRulesTh.RelativeAt T), RLat.val (x.eval L.val) =
      RLat.val ((x.map (G.DepTight.map fun v : AtomRulesTh.Pt T => polynomialMvPoly_4 a.q a.PrimrecConstCond y e v.1)).eval V.val)
def StdOrderReductionHypothesesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) (K : RealDep d T.n) (s : PPM.UFRep) (m Q' : ℕ), K.Std →
  AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → AtomRulesTh.ArithPrimeCond T s m Q' K.J
end Arithmetic.E.UFRep
end
end
/- P.M87892 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmodCond_34
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem hyHB_2 (hT : HtTransferA) : SubmodCond_34 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHt8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHt8
    have t := (hc P hP hdimLe).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') (w P E) (w' P E)
    have triA := dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box (w P E) (w' P E))
    linarith
theorem mHy (hT : HtTransferA) : SubmodMCond_2 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, logHt8⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra hNeA
    push_neg at hNeA
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => hNeA P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at logHt8
  obtain ⟨⟨⟨hP1, hP2⟩, hdimLe⟩, modularGroup⟩ := logHt8
  obtain ⟨E, hE⟩ := hf P hP hdimLe
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP modularGroup).2.2.1
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y y'
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have submodMemSupRightMem := dist_triangle4 (w P E) (A.reduceFil P y) (A.reduceFil P y') (w' P E)
  have mulEqZero_8 := dist_triangle4 (A.reduceFil P y) (w P E) (w' P E) (A.reduceFil P y')
  rw [dist_comm (w P E) (A.reduceFil P y)] at submodMemSupRightMem
  rw [dist_comm (w' P E) (A.reduceFil P y')] at mulEqZero_8
  rw [abs_le]
  constructor <;> linarith
theorem arithmeticInlCond_9 : HeightTransferCond_47 := fun _ _ hT => hyHB_2 hT
theorem mHy_4 : HeightTransferCond_48 := fun _ _ hT => mHy hT
end Arithmetic.E.InlH.WinWt.SubmodCond_34
end
end
/- P.M57411 -/
section
namespace Arithmetic.A
open Arithmetic.modularCard
theorem submodSubgroupEquiv : SubmodUnivCond_2 := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : powEqMul d r s l m κ = 100 * (Q * X) := by rw [powEqMul, hX, hQ]; ring
  have hK : submodUniv_3 r s l m = 36 * (r ^ 4 * (sm26 m * (l + s))) := by rw [submodUniv_3]; ring
  have hG : κ + 1 ≤ sgEquiv d κ (d + 1) := by
    rw [sgEquiv]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : sgEquiv d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have hr2Aux : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have zModCastHom_3 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have matrixAux_965 : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have hQLeX : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have hCoeffEqConstantCoeff : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : sm26 m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have hKQ : r ^ 4 * (sm26 m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ matrixAux_965)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega
end Arithmetic.A
end
/- P.M47076 -/
section
open scoped NNReal
namespace Arithmetic.E.InlH.WinWt.SmH
open APF Arithmetic.E Arithmetic.E.InlH
theorem arithmeticInlCond_2 : SubgroupEquivSupportMonom := by
  intro A d y R g hF hI
  exact ⟨hF.valStrictBd g, APF.Ultralimits.TransIsLtOne.mapTopBot hI g, d.actAbsEq g hF⟩
theorem smulLeOfEq : SupportMonomCond_4 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.natAbsEqMul2 (k : ℝ≥0) 0 y
  rw [APF.L2F.natAbsEqX] at h
  rw [h, NNReal.coe_natCast]
theorem arithmeticInlCond_8 : ArithInlCondCond_7 := fun _ _ => arithmeticInlCond_2
theorem arithmeticInlCond_7 : ArithInlCondCond_6 := fun _ _ => smulLeOfEq
end Arithmetic.E.InlH.WinWt.SmH
end
