import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegerDistributions
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.WittCells

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在整数盒子的乘积概率空间中研究剪切、约化和坐标独立性。 在维特坐标的多项式环上消去变量，追踪求导对权和阶数的影响。 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 -/

/- P.M84161 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {Γ Δ : Type}

namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
theorem locEqCoord (q l : ℕ) (I : Finset MAI) :
    ∃ (g : MixRen) (l' : ℕ), coordIdx q l' ∉ I ∧ moveVar g (coordVar q l) = coordVar q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exDisjoint {coordIdx q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (equivPerm4 τ) (Finset.mem_singleton_self (coordIdx q l))
  · rw [moveVar, hg]
    rfl

theorem fEqCoeff {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : MSS → ZMod q} {Z : MSS → Δ} (hX : LocU X)
    (hi : Indep X Z) : ∃ (E : MSS → ZMod m) (Q : MSS → Fin (q / m)), LocU (pairV E Q) ∧ Indep (pairV E Q) Z ∧
      eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := AbsLeEqCard.expBd5 (m := m) rfl hX hi
  exact ⟨E, fun ω => (AbsLeEqCard.zMod_35 _).symm (K ω),
    hE.comp (uniqueSymmApply ((Equiv.refl _).prodCongr (AbsLeEqCard.zMod_35 _).symm)),
    AbsLeEqCard.indep3 hEi fun _ _ e => congrArg (Prod.map id (AbsLeEqCard.zMod_35 _).symm) e, hτ⟩
private theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 20 ≤ s.algMap n C₀ ∧
    ∀ p : sm12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, cBd 1] with s hs hJA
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
private theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q)
    (c : ℤ), s.algMap n C₀ ≤ q → LocU X → ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧
      eventProb (fun ω => E ω ≠ sm2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2] with s hs hJA q _ X c hq hX p
  have hq' : (s.algMap n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have dep131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsLeEqCard.sgEqApp (Nat.cast_le.1 hm) hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueSymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsLeEqCard.smInlLe hEImpl fun ω e => by simp [sm2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem arSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q),
    s.algMap n C₀ ≤ q → LocU X → MatPosBits s n C₀ (lieLeNorm X) := by
  filter_upwards [zModLeFinrankBound n h, cBd 0] with s hs hJA q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem MatPosBits.hat : ∀ᶠ s : Sc in subIff2, ∀ {n C₀ : ℕ} {V : MSS → ℤ}, MatPosBits s n C₀ V → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E V := by
  filter_upwards [cBd 2] with s hJA n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
/-- 给出 s.lam ^ c * √(Real.binEntropy τ + τ * N) 的上界。 -/
theorem nLeLam (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiA c := by
  filter_upwards [lamBd 3 (4 * c), cBd 1, cLeLam 1] with s hc hJA hl τ N h0 hτ hN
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
theorem MesUnif.mulEqCard (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (L : MSS → ℤ),
    s.logSubIff n C₀ ≤ z → MesUnif s.J z L → MatPosBits s n C₀ L := by
  filter_upwards [zModLeFinrankBound n h, mulLePow2 n h, evalEqDep 1] with s hs hD ht z L hz hL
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
/-- 在给定条件下推出 let X。 -/
theorem addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    exp36 (z / 2 + s.logSubIff n C₀) l ≠ exp36 (z - Real.log (expSubIff z)) l' →
    let X := sm60 (z / 2 + s.logSubIff n C₀) l
    let Y := sm60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MesUnif s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : MixRen,
      eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧ Indep E L ∧
      eventProb (fun ω => E ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2, lamBd2] with s hs hJA hpos z l l' hz ne X Y L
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

end APF.ResGeo
end
end

/- P.M72875 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA

variable {Γ Δ Θ : Type}

theorem neCommGt (Z Z' : MSS → Γ) : eventProb (fun ω => Z ω ≠ Z' ω) = eventProb fun ω => Z' ω ≠ Z ω := propextSmEq fun _ => ne_comm

end APF.ResGeo.ENNIsDns
end
end

/- P.M14974 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ENNIsDns

variable {Γ Δ Θ Λ : Type}
namespace ShareSmul
variable {K : Type} [Field K] {W : GsGeo K}
section Order
variable [Fintype Γ]
theorem distEq_64 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := algNumsEqConj hE hEImpl
  rw [← hx g E hE, ← hy g E hE, dist_smul]
variable [AddCommGroup Γ]
theorem hEHi_2 {δ : ℝ} {x : (MSS → Γ) → W.M.F} (hx : Eqv x) {Z : MSS → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : IndepDist δ x Z f y) (g : MixRen) : IndepDist δ x (moveVar g Z) f (g • y) := by
  intro E hE hi
  have hEImpl := hE.locA g⁻¹
  have hi' : Indep (moveVar g⁻¹ E) Z := zId8 g Z ▸ hi.locA g⁻¹
  have sum : g • x (fun ω => moveVar g⁻¹ E ω + f (Z ω)) = x fun ω => moveVar g (moveVar g⁻¹ E) ω + f (moveVar g Z ω) :=
    hx g _ (shift (f := f ∘ Z) hEImpl hi' fun _ _ e => congrArg f e).1
  have := h _ hEImpl hi'
  rwa [← dist_smul g, isoWithEq, isoWithEq, sum, hx g _ hEImpl, zId7] at this

variable [W.IsDense]
end Order

variable [W.IsDense]
end ShareSmul
end APF.ResGeo
end
end

/- P.M22128 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA

structure toAffPt2 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem subIff6 : ∀ᶠ s : Sc in subIff2, toAffPt2 s := by
  filter_upwards [evalEqDep 100, evalE9 100 2, lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
theorem valPos5 : 0 < s.t := by linarith [h.t]
theorem mulLePow10 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem facBd : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow10]
theorem logBd2 : 1 ≤ s.lam := by linarith [h.facBd]
theorem lamStrictBd : 0 < s.lam := by linarith [h.facBd]
theorem valPos4 (a : ℕ) : 0 < s.erA a := pow_pos (inv_pos.2 h.valPos5) a
theorem valuePos_21 (c : ℕ) : 0 < s.tiA c := pow_pos (inv_pos.2 h.lamStrictBd) c
theorem powLeLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : s.erA b ≤ s.erA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valPos5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem powLeLeOneInvPosLe2 {a b : ℕ} (hab : a ≤ b) : s.tiA b ≤ s.tiA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBd).le (inv_le_one_of_one_le₀ h.logBd2) hab
theorem oneBd14 (c : ℕ) : s.tiA c ≤ 1 := h.powLeLeOneInvPosLe2 (Nat.zero_le c)
theorem lamEqOne : s.lam * s.tiA 1 = 1 := by rw [Sc.tiA, pow_one, mul_inv_cancel₀ h.lamStrictBd.ne']
theorem pow20 (r a : ℕ) : s.t ^ r * s.erA (a + r) = s.erA a := by
  rw [Sc.erA, Sc.erA, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valPos5.ne', one_pow, mul_one]
theorem addBd26 (a : ℕ) : 100 * s.erA (a + 1) ≤ s.erA a := by
  rw [← h.pow20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valPos4 _).le
theorem mulBd8 {a b : ℕ} (hab : a < b) : 100 * s.erA b ≤ s.erA a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLeLeOneInvPosLe hab) (by norm_num)) (h.addBd26 a)
theorem mulLeOne2 {a : ℕ} (ha : 0 < a) : 100 * s.erA a ≤ 1 := h.mulBd8 ha
theorem derivle {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBd2 hab
theorem lamBd7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.facBd (pow_pos h.lamStrictBd a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.derivle hab
theorem oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBd2
theorem lamBd8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBd7 ha, h.lamBd7 hb, h.oneLeLam m]
theorem lamBd10 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBd]
theorem powBd52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBd2.trans h.J) three_ne_zero
theorem powBoundAux_72 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.logBd2]
end toAffPt2

/-- 以 s.t ^ 2 为上界。 -/
theorem logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [mulLePow2 n h, evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))), evalEqDep 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, evalEqDep 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem existsEpsilonMono {C₀ : ℕ} {J ε : ℝ} {α : sm12 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : EvalGtNcard ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, EvalGtNcard ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem locAux_13 {q : ℕ} {X : MSS → ZMod q} (h : Loc X) : Loc (lieLeNorm X) := h.comp fun x => (x.val : ℤ)
theorem qBd {q : ℕ} [NeZero q] (X : MSS → ZMod q) (ω : MSS) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  rw [lieLeNorm, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem eIdL {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g⁻¹ (moveVar g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem zE4 {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem mDistinct (q : ℕ) (m : MAI) : ∃ l, m ≠ coordIdx q l :=
  (iNotMem q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem existsValCond {Y : Type*} {St : ℕ → Y → Prop} {ValH : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → ValH y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ ValH y := by
  by_contra none
  have sFinA : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, indepAux_45⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := sFinA M le_rfl
  linarith [hN y]

end APF.ResGeo.MvPCases
end
end

/- P.M94441 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits

def SubmodCond_46 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ e : τ ↪ σ, LocMes (Z ∘ e) (z ∘ e) π

def SubmodSizedCond_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ α, Sized (Z α) (z α) π

def SubmodSubgroupEquivCond_9 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ g : sgEquiv, LocMes (submodAux_21 g Z) z π

def SubmodLocCond_6 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → (∀ α, Loc (Z' α)) → saMvP Z Z' π' → LocMes Z' z (π + π')

def SubmodCond_30 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, saMvP (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π

def SubmodSizedCond_2 : Prop := ∀ (X : sm16) (x π : ℝ), Sized X x π →
    eventProb (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π

def SubmodDependsOnCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    LocMes (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))

def SubmodDisjointCond : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset MAI) (w : τ → ℝ),
  ∃ (V : τ → sm16) (I' : Finset MAI), Disjoint I I' ∧ DependsMes V w I'

def SubmodDisjointCond_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → sm16) (w N : τ → ℝ) (I I' : Finset MAI),
  DependsMes V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set MAI)) →
      (∀ α, DependsOn (Z α) (I : Set MAI)) →
  LocMes Z z π → (∀ β, 0 ≤ N β) → eventProb (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocMes (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))

def SubmodDependsOnCond_4 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (I : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → (∀ α, DependsOn (Z' α) (I : Set MAI)) →
      fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π →
  ∃ g : sgEquiv, Renaming g.1 I ∧ saMvP (submodAux_21 g Z) Z' π

def SubmodLocCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π → ∃ g : sgEquiv, saMvP (submodAux_21 g Z) Z' π

def SubmodSizedCond : Prop := ∀ (X : sm16) (x π : ℝ), Sized X x π → 0 ≤ x →
  ∃ g : sgEquiv, eventProb (fun ω => moveVar g (ResGeo.sm60 x 0) ω ≠ X ω) ≤ π

def SubmodExpCond : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ), LocMes Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → MesEquiv Z Q (π + ∑ α, if Q α =
      1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def NeZeroSubmodCond_6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (π : ℝ),
  (∀ α, Loc (Z α)) → MesEquiv Z (fun _ => q) π → ∃ E, ZMod2 q Z E π

def NeZeroSubmodCond_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (I K : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → MesEquiv Z (fun _ => q) π →
  ∃ (E : σ → MSS → ZMod q) (I' : Finset MAI), Disjoint K I' ∧
      (∀ α, DependsOn (E α) ((I : Set MAI) ∪ I')) ∧ ZMod2 q Z E π

def NeZeroSubmodCond_4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → sm16)
    (E : σ → MSS → ZMod q)
  (p π : ℝ), ZMod2 q Z E p → saMvP Z Z' π → ZMod2 q Z' E (p + π)

def NeZeroSubmodCond_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ),
  ZMod2 q Z E p → (∀ α, Loc (Z α)) → ∀ g : sgEquiv, ZMod2 q (submodAux_21 g Z) (fun α => moveVar g (E α)) p

def NeZeroSubmodCond_8 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) (Y : τ → sm16) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ZMod2 q Z E p → Function.Surjective Φ →
      (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ZMod2 q Y (fun β ω => Φ (fun α => E α ω) β) p

def NeZeroSubmodCond_5 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), ZMod2 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ZMod2 q (sm42 Z α γ β χ) (Function.update E α fun ω =>
      (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def NeZeroSubmodCond_10 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E' : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → ZMod2 q (sm42 Z α γ β χ) E' p →
  ∃ E, ZMod2 q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def NeZeroSubmodCond_9 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E E' : σ → MSS → ZMod q)
  (p p' : ℝ), ZMod2 q Z E p → ZMod2 q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  ResGeo.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

def SubmodCond_29 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π → saMvP Z' Z π

def ZSubmodCond : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → sm16) (π π' : ℝ), saMvP Z Z' π →
    saMvP Z' Z'' π' → saMvP Z Z'' (π + π')

def NeZeroSubmodCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p p' : ℝ),
  ZMod2 q Z E p → p ≤ p' → ZMod2 q Z E p'

def NeZeroSubmodCond_11 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ), ZMod2 q Z E p → ∀ e : τ ↪ σ,
      ZMod2 q (Z ∘ e) (E ∘ e) p

def SubmodSubgroupEquivCond_8 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ) (g : sgEquiv),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → saMvP Z Z' π → saMvP (submodAux_21 g Z) (submodAux_21 g Z') π

def SubgroupEquivSubmodCond_2 : Prop := ∀ {σ : Type} (g g' : sgEquiv) (Z : σ → sm16), submodAux_21 (g * g') Z = submodAux_21 g (submodAux_21 g' Z)

def SubmodCond_55 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ), LocMes Z z π →
    π ≤ π' → LocMes Z z π'

def SubmodExpCond_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, LocMes (sm42 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

def SubmodSubgroupEquivCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → LocMes Z' z π' → ∃ g : sgEquiv, saMvP (submodAux_21 g Z) Z' (π + π')

def SubmodCondZSubmod : Prop :=
  SubmodCond_46 ∧ SubmodSizedCond_3 ∧ SubmodSubgroupEquivCond_9 ∧ SubmodLocCond_6 ∧ SubmodCond_30 ∧ SubmodSizedCond_2 ∧ SubmodDependsOnCond_2 ∧ SubmodDisjointCond ∧
      SubmodDisjointCond_2 ∧ SubmodSubgroupEquivCond_8 ∧ SubgroupEquivSubmodCond_2 ∧
  SubmodDependsOnCond_4 ∧ SubmodLocCond_5 ∧ SubmodSizedCond ∧ SubmodExpCond ∧ NeZeroSubmodCond_6 ∧ NeZeroSubmodCond_12 ∧ NeZeroSubmodCond_4 ∧ NeZeroSubmodCond_7 ∧ NeZeroSubmodCond_8 ∧
      NeZeroSubmodCond_5 ∧
  NeZeroSubmodCond_10 ∧ NeZeroSubmodCond_9 ∧ SubmodCond_29 ∧ ZSubmodCond ∧ NeZeroSubmodCond_2 ∧ NeZeroSubmodCond_11 ∧ SubmodCond_55 ∧ SubmodExpCond_3 ∧ SubmodSubgroupEquivCond_5

end Arithmetic.E
end
end

/- P.M51753 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

theorem isProbabilityMeasureAux_2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem isProbMeasAux3 {σ : Type} [Fintype σ] {Z : σ → sm16} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (castGtNeSec Z) :=
  isProbabilityMeasureAux_2 (msGt2 l)

theorem unfoldMeasure : SubmodCond_46 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := msGt2 h.1
  have h1 : castGtNeSec (Z ∘ e) = (castGtNeSec Z).map (fun x b => x (e b)) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => mes4 ((z ∘ e) b)) =
      (Measure.pi fun α => mes4 (z α)).map (fun x b => x (e b)) :=
    (mes11 (fun α => mes4 (z α)) e).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2

theorem unfoldMeasure_2 : SubmodSizedCond_3 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := msGt2 h.1
  have h1 : prodMes.map (Z α) = (castGtNeSec Z).map (fun x => x α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : mes4 (z α) = (Measure.pi fun α => mes4 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => mes4 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2

theorem locSubmod : SubmodSubgroupEquivCond_9 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locA g, ?_⟩
  have e : castGtNeSec (submodAux_21 g Z) = castGtNeSec Z := by
    have h' := Measure.map_map (μ := prodMes) (msGt2 h.1) (msSm g⁻¹)
    rw [mesEqInfPiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem locProductSubmods : SubmodLocCond_6 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbMeasAux3 h.1
  have := isProbMeasAux3 l'
  have h1 : fderivEqAdd (castGtNeSec Z') (castGtNeSec Z) ≤ π' := by
    refine (realBd3 (ResGeo.Loc.prodSubms l') (ResGeo.Loc.prodSubms h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := addBd17 (castGtNeSec Z') (castGtNeSec Z) (Measure.pi fun α => mes4 (z α))
  linarith [h.2]

end Arithmetic.E.inrE
end
end

/- P.M33282 -/
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete

theorem dependsOnGtUniv {ρ : Type} {Z : ρ → sm16} {I : Finset MAI}
    (h : ∀ α, DependsOn (Z α) (I : Set MAI)) :
    DependsOn (fun ω α => Z α ω) (I : Set MAI) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem prodEq_52 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : MSS → Γ} {g : MSS → Δ}
    {I I' : Finset MAI}
    (hf : DependsOn f (I : Set MAI)) (hg : DependsOn g (I' : Set MAI)) (hd : Disjoint I I') :
    prodMes.map (fun ω => (f ω, g ω)) = (prodMes.map f).prod (prodMes.map g) :=
  (indepFunA (APF.ResGeo.indepA hf hg hd)).map_prod_eq_prod_map_map
    (msA ⟨I, hf⟩).aemeasurable (msA ⟨I', hg⟩).aemeasurable

/-- 利用单调性证明与指数函数有关的存在性结论。 -/
theorem measureLeExp_8 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (w N : τ → ℝ)
    (loc68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) :
    fderivEqAdd (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
             ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := loc68.evalEqZero natural2
  have hLocEqSubmodSubfield : Loc fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) := locFinrankCondition.evalEqZero submoduleSubfield_3
  have hm : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (msA hLocEqSubmodSubfield)]
    rfl
  have hUnivGtGood : (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
    rw [map_measureReal_apply (msA submoduleSubfield_3) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← hUnivGtGood]
  refine prodLeReal (Measure.pi fun β => mes4 (w β)) (Measure.pi fun β => mes4 (w β))
    (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hvAux => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => hvAux ⟨β, h⟩
  have e : (Measure.pi fun β => mes4 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (mes4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (mesLeSum _ _).trans (Finset.sum_le_sum fun β _ => (mesLeExp2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

/-- 逐点验证指数函数的比较关系。 -/
theorem elimLeExp_2 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (loc68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)))
    (hc : fderivEqAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) ≤ π)
    (hUnivGtGood : prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} ≤ π') :
    fderivEqAdd (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
             (Measure.pi fun i => mes4 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := loc68.evalEqZero natural2
  have liftAux_8 : Loc fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) :=
      (locFinrankCondition.evalEqZero submoduleSubfield_3).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => mes4 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := measureLeExp_8 IsIntegralSubgroupCond PosDefCond FinrankCondition w N loc68 natural2 locFinrankCondition hN hind
  have h2 := ciSupLeApplyLe (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
      (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) g
  have e1 : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))).map g =
      prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i := by
    rw [Measure.map_map Measurable.of_discrete (msA liftAux_8)]
    rfl
  have e2 : (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
    calc (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g
        = ((P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (msA submoduleSubfield_3)]
          rfl
  have e3A : Measure.pi (fun i => mes4 (Sum.elim z w i)) =
      ((Measure.pi fun α => mes4 (z α)).prod P).map h := by
    rw [hh, hP, ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := ciSupLeApplyLe ((prodMes.map IsIntegralSubgroupCond).prod P) ((Measure.pi fun α => mes4 (z α)).prod P) h
  have h4 := prodLeAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) P P
  rw [valEqZero39, add_zero] at h4
  rw [e1, e2] at h2
  rw [e3A]
  have h5 := addBd17 (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
      (((prodMes.map IsIntegralSubgroupCond).prod P).map h)
    (((Measure.pi fun α => mes4 (z α)).prod P).map h)
  linarith

/-- 逐点验证条件 SubmodDisjointCond_2。 -/
theorem derivationDetLaw : SubmodDisjointCond_2 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZImpl hc hN hUnivGtGood
  have der3 := dependsOnGtUniv hZImpl
  have detLaw := dependsOnGtUniv hY
  have mvPolyAux_44 := dependsOnGtUniv hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set MAI) := by
    intro x y hxy
    exact Prod.ext (der3 hxy) (detLaw hxy)
  have hind := prodEq_52 mvPolyAux_44 dA hd.symm
  have hVl : (prodMes.map fun ω β => V β ω) = Measure.pi fun β => mes4 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ResGeo.Loc.evalEqZero ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : castGtNeSec (Sum.elim Z fun β ω => V β ω + Y β ω) =
        prodMes.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold castGtNeSec
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact elimLeExp_2 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, der3⟩ ⟨I, detLaw⟩
      ⟨I', mvPolyAux_44⟩ hN hind hc.2 hUnivGtGood

end Arithmetic.E.inrE
end
end

/- P.M46824 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

namespace SubmodZModCond_19
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def updateAux_8 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def zMod_72 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def zMod41 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def zMod_9 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (zMod41 α (0, c.2)), c.2)

theorem zModEqX_7 (α : σ) (x : σ → ℤ) : zMod41 α (zMod_72 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [zMod41, zMod_72]
  · simp [zMod41, zMod_72, hβ]

theorem updateEqZMod (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    zMod_72 α (updateAux_8 α f x) = zMod_9 α f (zMod_72 α x) := by
  refine Prod.ext ?_ ?_
  · show updateAux_8 α f x α = x α + f (zMod41 α (0, fun b => x b))
    rw [updateAux_8, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [zMod41, hi']
  · funext b
    show updateAux_8 α f x b = x b
    rw [updateAux_8, Function.update_of_ne b.2]

theorem haveIIsProbabilityMeasureLe (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    fderivEqAdd μ ν ≤ fderivEqAdd (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) := by
  haveI : IsProbabilityMeasure (μ.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  have h := ciSupLeApplyLe (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) (zMod41 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : zMod41 α ∘ zMod_72 α = id := funext fun x => zModEqX_7 α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem measureEq_38 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => mes4 (z β)).map (zMod_72 α) =
      (mes4 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)) := by
  have h := ArHeights6.mes18 (fun β => mes4 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => mes4 (z β)).map (fun x => x α) = mes4 (z α) :=
    (measurePreserving_eval (fun β => mes4 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => mes4 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => mes4 (z b) :=
    ArHeights6.mes11 (fun β => mes4 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem measureEqZero_3 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => mes4 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => mes4 (w b)) (ArHeights6.mesEqZero2 (w b))]
  simp

end SubmodZModCond_19
open SubmodZModCond_19

/-- 分情况证明条件 SubmodDependsOnCond_2。 -/
theorem inlInrAbsNonneg : SubmodDependsOnCond_2 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := msGt2 h.1
  have inlInr : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (ResGeo.Loc.prodSubms h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hPowEqMatrix : castGtNeSec (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (castGtNeSec Z).map (updateAux_8 α f) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [updateAux_8]
    · simp [updateAux_8, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 hl
  haveI : IsProbabilityMeasure ((castGtNeSec Z).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  rw [hPowEqMatrix]
  have h1 : fderivEqAdd ((castGtNeSec Z).map (updateAux_8 α f)) ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) ≤ π :=
    (ciSupLeApplyLe _ _ _).trans h.2
  have h2 : fderivEqAdd ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f))
      (Measure.pi fun β => mes4 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (haveIIsProbabilityMeasureLe α _ _).trans ?_
    have e : ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)).map (zMod_72 α) =
        ((Measure.pi fun β => mes4 (z β)).map (zMod_72 α)).map (zMod_9 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (updateEqZMod α f hf)
    rw [e, measureEq_38]
    have hb : (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            measureEqZero_3 _
    have hs := prodLeReal (mes4 (z α)) (mes4 (z α))
        (Measure.pi fun b : {b // b ≠ α} => mes4 (z b))
      (fun w x => x + f (zMod41 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (zMod41 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [zMod41, (Real.exp_pos _).le]
          · simpa [zMod41, hβ] using hw' ⟨β, hβ⟩
        refine (mesLeExp2 (z α) (f (zMod41 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (addBd17 _ _ _).trans (add_le_add h1 h2)

end Arithmetic.E.inrE
end
end

/- P.M48256 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits

theorem addBound_33 (A B : MSS → Prop) : eventProb (fun ω => A ω ∨ B ω) ≤ eventProb A + eventProb B := by
  show prodMes.real {ω | A ω ∨ B ω} ≤ prodMes.real {ω | A ω} + prodMes.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem zModAddBound : NeZeroSubmodCond_4 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, ?_⟩
  refine (IdxDiscrete.mesSmLe (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((addBound_33 _ _).trans (add_le_add h.2 hZImpl))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem locZMod_2 : NeZeroSubmodCond_7 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.evalEqZero (ResGeo.Loc.prodSubms hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.locA g, (ResGeo.locE2 g hA).le.trans h.2⟩

theorem zModCongrF : NeZeroSubmodCond_8 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResGeo.cardEqSubtype Φ hs), ?_⟩
  refine (IdxDiscrete.mesSmLe fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun hNeA => hcon ⟨α, hNeA⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hZImpl ω)) β)

/-- 分情况证明条件 NeZeroSubmodCond_5。 -/
theorem polynomialZMod_2 : NeZeroSubmodCond_5 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeA hu
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (sm42 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42]
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  have H := zModCongrF q Z E p (sm42 Z α γ β χ) _ h (IdxDiscrete.surjPoly hNeA hu _) hZImpl
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8]
    · simp [IdxDiscrete.poly8, Function.update_apply, hδ]
  rw [hE]
  exact H

/-- 分情况证明条件 NeZeroSubmodCond_10。 -/
theorem hbExistsRightInv_2 : NeZeroSubmodCond_10 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeA hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsUnitEqIsUnitIffExistsInv : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (sm42 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42, Function.update_apply, hNeA.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  refine ⟨fun δ ω => IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    zModCongrF q (sm42 Z α γ β χ) E' p Z _ h (IdxDiscrete.surjPoly hNeA hIsUnitEqIsUnitIffExistsInv _) hZImpl, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [IdxDiscrete.poly8, Function.update_apply, hNeA.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [IdxDiscrete.poly8, Function.update_apply, hδ]

theorem zModAddMonoidHom_3 : NeZeroSubmodCond_11 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact zModCongrF q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end Arithmetic.E.inrE
end
end

/- P.M22894 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits

theorem submodCond_36 : SubmodCond_55 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem keyMemComplSingletonIff_2 (haddAux : SubmodDependsOnCond_2) : SubmodExpCond_3 := by
  intro σ _ _ Z z π h α γ hNeA χ
  have key := haddAux Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNeA.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hvAux => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvAux γ) (abs_nonneg _))
  have e1 : sm42 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [sm42]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem arithmeticAux_260 : SubgroupEquivSubmodCond_2 := by
  intro σ g g' Z
  rfl

theorem arithmeticSubmodCond (h1 : SubmodCond_46) (h2 : SubmodSizedCond_3) (h3 : SubmodSubgroupEquivCond_9) (h4 : SubmodLocCond_6) (h5 : SubmodCond_30)
    (h6Aux : SubmodSizedCond_2)
    (h7 : SubmodDependsOnCond_2) (h8Aux : SubmodDisjointCond) (h9Aux : SubmodDisjointCond_2) (h10Aux : SubmodSubgroupEquivCond_8) (h11Aux : SubmodDependsOnCond_4)
    (h12 : SubmodLocCond_5)
    (h13 : SubmodSizedCond) (depCond_6 : SubmodExpCond) (dep131 : NeZeroSubmodCond_6) (exp148 : NeZeroSubmodCond_12) (dep132 : NeZeroSubmodCond_4)
    (memComplSingletonIff_4 : NeZeroSubmodCond_7)
    (memComplSingletonIff_6 : NeZeroSubmodCond_8) (memComplSingletonIff : NeZeroSubmodCond_5) (h21 : NeZeroSubmodCond_10) (memComplSingletonIff_2 : NeZeroSubmodCond_9) (h23 : SubmodCond_29) (zModCastHom_3 : ZSubmodCond)
    (memComplSingletonIff_5 : NeZeroSubmodCond_2)
    (memComplSingletonIff_7 : NeZeroSubmodCond_11) (memComplSingletonIff_3 : SubmodSubgroupEquivCond_5) : SubmodCondZSubmod :=
  ⟨h1, h2, h3, h4, h5, h6Aux, h7, h8Aux, h9Aux, h10Aux, arithmeticAux_260, h11Aux, h12, h13, depCond_6, dep131, exp148, dep132, memComplSingletonIff_4,
      memComplSingletonIff_6, memComplSingletonIff, h21, memComplSingletonIff_2, h23, zModCastHom_3,
    memComplSingletonIff_5, memComplSingletonIff_7, submodCond_36, keyMemComplSingletonIff_2 h7, memComplSingletonIff_3⟩

end Arithmetic.E
end
end

/- P.M27668 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete Arithmetic.E

theorem arithmeticElimInr_3 : NeZeroSubmodCond_6 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := APF.Ultralimits.IdxDiscrete.zLeMes (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

/-- 逐点验证条件 NeZeroSubmodCond_12。 -/
theorem zModDependsOn : NeZeroSubmodCond_12 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, dist12, hJA⟩ := APF.ResGeo.finsuppE (σ → ZMod q) (I ∪ K)
  have hDependsOnEq_3 : DependsOn E₀ ((I ∪ J : Finset MAI) : Set MAI) :=
    (APF.ResGeo.ExpDep.dependsOn2 hJA).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset MAI) : Set MAI) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hZImpl α⟩
  have mulMemToSubmodule : Loc fun ω α => Z α ω % (q : ℤ) := (APF.ResGeo.Loc.prodSubms l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := dist12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := APF.ResGeo.renamingBd hDependsOnEq_3 hZc
    (ε := fderivEqAdd (prodMes.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => mesAux6 q)) fun A => by
      rw [← mes16 dist12, absMesEq]
      have h := (abs_sub_le_iff.1 (realBd (prodMes.map fun ω α => ((E₀ ω α).val : ℤ))
        (prodMes.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (msA lv) MeasurableSet.of_discrete,
        map_measureReal_apply (msA mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProb] using h
  have hvAux := APF.ResGeo.ExpDep.dependsOn5 hg hDependsOnEq_3
  refine ⟨fun α ω => moveVar g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvAux fun i hi => e i (by simpa using hi)) α,
    dist12.locA g, (mesSmLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end Arithmetic.E.inrE
end
end

/- P.M67283 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

/-- 用反证法证明条件 NeZeroSubmodCond_9。 -/
theorem hELoc : NeZeroSubmodCond_9 := by
  intro σ _ _ q _ Z E E' p p' hE hEImpl hpp α
  have h1 : ResGeo.Loc (E α) := ResGeo.Loc.comp hE.1.1 (fun v => v α)
  have h2 : ResGeo.Loc (E' α) := ResGeo.Loc.comp hEImpl.1.1 (fun v => v α)
  have hloc : ResGeo.Loc (fun ω => E α ω - E' α ω) := (h1.evalEqZero h2).comp (fun x => x.1 - x.2)
  have binBd := ResGeo.binBd2 hloc 0
  rw [ZMod.card] at binBd
  set r := ResGeo.eventProb (fun ω => E α ω - E' α ω ≠ 0) with aevalCoeff_6
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ ResGeo.prodMes.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ ResGeo.eventProb (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          ResGeo.eventProb (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hEImpl.2
  have submodDep_17 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have diffExp : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr diffExp
  linarith

end Arithmetic.E.inrE
end
end

/- P.M05779 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

open Classical in
/-- 分情况证明prodMes.map的等式。 -/
theorem measureEq_28 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : MSS → ∀ β, ArHeights6.box (w β)}
    (hE : APF.ResGeo.LocU E) :
    prodMes.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => mes4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := msA (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArHeights6.mesEqBox]
  by_cases hx : ∀ β, x β ∈ ArHeights6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : prodMes.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem boxMeasureEq : SubmodDisjointCond := by
  intro τ _ I w
  have : Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := APF.ResGeo.InjNat.exSmDisjoint (∀ β, ArHeights6.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, measureEq_28 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ArHeights6.box (w β)) : ℤ)) (hDepPos_3 h)

end Arithmetic.E.inrE
end
end

/- P.M48325 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

theorem unfoldLeTrans : SubmodCond_30 := by
  intro σ τ _ Z Z' π h f
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push Not at hc
  exact hβ (congrArg (f β) (funext hc))

theorem keyMeasure : SubmodSizedCond_2 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := realBd (prodMes.map X) (mes4 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (msA hl) MeasurableSet.of_discrete,
      measureReal_def (mes4 _),
    ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem unfoldLeTrans_2 : SubmodCond_29 := by
  intro σ _ Z Z' π h
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem zUnfold : ZSubmodCond := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold saMvP at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (IdxDiscrete.mesSmLe
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := prodMes) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem arithmeticElimInr_2 : NeZeroSubmodCond_2 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end Arithmetic.E.inrE
end
end

/- P.M85853 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

def submodAux_313 (g : sgEquiv) : MSS ≃ᵐ MSS where
  toEquiv := g.1.symm
  measurable_toFun := msSm g⁻¹
  measurable_invFun := msSm g

theorem submodReal : SubmodSubgroupEquivCond_8 := by
  intro σ _ Z Z' π g _ _ h
  have hP : prodMes.map (submodAux_313 g) = prodMes := mesEqInfPiEq g⁻¹
  have hs : {ω | ∃ α, submodAux_21 g Z α ω ≠ submodAux_21 g Z' α ω} =
      (submodAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : prodMes.real ((submodAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      prodMes.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (submodAux_313 g).map_apply, hP]
  unfold saMvP eventProb at h ⊢
  rw [hs, he]
  exact h

end Arithmetic.E.inrE
end
end

/- P.M77414 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E

theorem unfoldHQ : SubmodExpCond := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold MesEquiv
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (IdxDiscrete.mesBd2 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => mes4 (z α))).trans ?_
  refine add_le_add ht ((measBd z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mes14, valEqZero39, le_refl]
  · exact mesLeExp (z α) (hQ α)

end Arithmetic.E.inrE
end
end

/- P.M13140 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace APF.Ultralimits.DepthAsymptoticsTheory
open ResGeo (coordIdx coordVar)
open OfDiscreteIco

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

/-- 逐步推得 ℤ, Loc F 等条件。 -/
theorem flatLeCard (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : MSS → σ → ℤ, Loc F ∧ (prodMes.map F = Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : MSS, ω (coordIdx (Q b α) (idx (b, α))) = ω' (coordIdx (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let evalLeN := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let comapFiniteIndex : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (coordGt3 (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) comapFiniteIndex).comp (ResGeo.uniqueSymmApply
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (evalLeN α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), mes16 hE, fun b α ω ω' h => ?_⟩
  have hrootsAux_9 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = evalLeN α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : MSS, ((((evalLeN α).symm fun b => coordVar (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      coordVar (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((evalLeN α).apply_symm_apply fun b => coordVar (Q b α) (idx (b, α)) ω) b
    exact (hrootsAux_9 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coordVar, h]

/-- 构造满足连乘积条件的 g。 -/
theorem exetaleChart {Z : σ → MSS → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : sgEquiv, ∀ b α, ∀ h : sgEquiv,
      (∀ ω, (g⁻¹ * h * g : sgEquiv).1 ω (coordIdx (Q b α) (idx (b, α))) = ω (coordIdx (Q b α) (idx (b, α)))) →
      prodMes.real {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ≤
        2 * fderivEqAdd (prodMes.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => mesAux6 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := flatLeCard hQ hc idx
  have loc68 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (ResGeo.Loc.prodSubms l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := realBd2 lF loc68
  rw [hF, absMesEq] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set suppLeLog : MSS → Prop := fun ω => moveVar g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with hUnivGtGood
  have hLocEq_21 : Loc suppLeLog := ((lF.locA g).evalEqZero loc68).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ suppLeLog ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ moveVar h (Z α) ω [ZMOD Q b α]} ⊆ {ω | suppLeLog ω} ∪ {ω | moveVar h suppLeLog ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have homMove : prodMes.real {ω | moveVar h suppLeLog ω} = prodMes.real {ω | suppLeLog ω} := ResGeo.locE2 h hLocEq_21
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [homMove, two_mul]
  exact add_le_add hg hg

/-- 证明与H有关的存在性结论。 -/
theorem projectiveVarietiesMemReal {R : UFTopUnif} {Z : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.MeasureUniformOnCond_3 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCond (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset MAI := fun b i => Finset.univ.image fun α => coordIdx (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    exetaleChart (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (UFTopUnif.FilterRealCond.algMapA6 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end APF.Ultralimits.DepthAsymptoticsTheory
end

/- P.M94317 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace APF.Ultralimits.ILeSqLe
open UFTopUnif IdxDiscrete

variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]

def indepFunAux_2 (Q : ℕ → ℕ) (T X : smVarieties) : smVarieties := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i

theorem locAux_45 (Q : ℕ → ℕ) {T X : smVarieties} (locAux_64 : ∀ i, Loc (T i)) (natural3 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (indepFunAux_2 Q T X i) :=
  ((locAux_64 i).evalEqZero (natural3 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i

theorem zMOD (Q : ℕ → ℕ) (T X : smVarieties) (i ω) : X i ω ≡ indepFunAux_2 Q T X i ω [ZMOD Q i] := by
  simp [indepFunAux_2, Int.ModEq]

theorem realZMODCond_8 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) : R.RealZMODCond Q X₂ (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (zMOD Q T X i ω))

theorem realCond_3 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) :
    R.RealCond_2 (indepFunAux_2 Q T X₂) (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)

theorem realZMODCond_4 (Q : ℕ → ℕ) (X : smVarieties) : R.RealZMODCond Q X X := by
  simpa [RealZMODCond] using zeroGt

theorem realZMODCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealZMODCond Q X₂ X :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm

theorem realZMODCondV {Q : ℕ → ℕ} {X Y Z : smVarieties} (h : R.RealZMODCond Q X Y) (h' : R.RealZMODCond Q Y Z) : R.RealZMODCond Q X Z := by
  refine (FilterRealCond.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)

theorem indepFunAux_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : MSS → ℤ} {g : MSS → ι → ℤ} {g' : MSS → γ}
    (h : IndepFun f g prodMes) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' prodMes := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete

theorem locExpGt {τ : Type} [Fintype τ] {X T : smVarieties} {x} {V : τ → smVarieties} (hX : R.MesUnif X x) (hT : R.MesUnif T x)
    (l : ∀ β i, Loc (V β i)) (indep41 : R.ProdRealCond X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) prodMes)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.MesUnif (indepFunAux_2 Q T X) x ∧ R.ProdRealCond (indepFunAux_2 Q T X) V := by
  have locAux_64 : ∀ i, Loc (T i) := hT.1 ()
  have natural3 : ∀ i, Loc (X i) := hX.1 ()
  have hj : MesProd R X x V := fEqLocIff hX indep41
  have hn := expGt_6 (hQ.mono fun _ h => h.2)
  exact measureFEqFEq (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (locAux_64 i).comp (· / (Q i : ℤ))) (fun i => (natural3 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (FilterRealCond.mono' ((hT.measureGt.add hn).add (FilterRealCond.add hj hn)) (Eventually.of_forall fun _ => valNonneg27 _ _)
      (hQ.mono fun i hQ => prodLeMeasure (locAux_64 i) (natural3 i) (ResGeo.Loc.prodSubms fun β => l β i) (x i) hQ.1 (hi i)))

theorem updateAux_9 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {X : smVarieties} (hX : R.MesUnif X (z α))
    (hi : R.ProdRealCond X fun β : {β // β ≠ α} => A β) : R.LocMeasureCond_2 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]

theorem updateAux_10 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.LocMeasureCond_2 (Function.update A α (indepFunAux_2 Q T (A α))) z := by
  have h₃ := locExpGt (V := fun β : {β // β ≠ α} => A β) (h.addGtLog α) hT (fun β => h.1 β)
    (h.measureGtMono α Subtype.val fun β => β.2)
    (fun i => indepFunAux_3 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact updateAux_9 h α h₃.1 h₃.2

theorem updateAux_11 {A : σ → smVarieties} {z} {α : σ} {X X' : smVarieties} (h : R.LocMeasureCond_2 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.RealCond_2 X X') : R.LocMeasureCond_2 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.monoValueNonneg_2 l' (monoValueNonneg_3 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact RealCond_2.reflA _

omit [Fintype σ] in
theorem piecewiseEq {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → smVarieties) (X : smVarieties) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl

/-- 分情况证明s的包含关系。 -/
theorem insertPiecewise {A C : σ → smVarieties} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C A) z) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : smVarieties} (natural3 : ∀ i, Loc (X i))
    (hX : R.RealZMODCond Q (A α) X) :
    ∀ s ⊆ insert α t, R.LocMeasureCond_2 (s.piecewise (Function.update C α (indepFunAux_2 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hAddEq_19 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) prodMes := fun i => by
      refine indepFunAux_3 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := updateAux_10 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hAddEq_19, Finset.piecewise_insert, Function.update_self, piecewiseEq out]
    exact updateAux_11 one (locAux_45 Q (hT.1 ()) natural3) (realCond_3 hX T)
  · rw [piecewiseEq hAddEq_19]
    exact h s (Finset.erase_eq_of_notMem hAddEq_19 ▸ hs')

/-- 用归纳法证明 smVarieties, (∀ α i, Loc (C α i)) 等条件。 -/
theorem locSubsetPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → smVarieties, (∀ α i, Loc (C α i)) ∧ (∀ α, R.RealZMODCond (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => realZMODCond_4 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, hLinearMapEqInfLeLeft, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [hLinearMapEqInfLeLeft β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := indepFunGt l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) prodMes :=
      fun e i => indepFunAux_3 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (indepFunAux_2 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      insertPiecewise hZImpl hT (ind .inl) (hQ α) (h.1 α) (realZMODCond_4 _ _),
      insertPiecewise hZNotMemLattice hT (ind .inr) (hQ α) (h.1 α) (realZMODCond (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact locAux_45 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact hLinearMapEqInfLeLeft β
    · rw [hβ, Function.update_self]
      exact realZMODCond_8 (realZMODCond_4 _ _) T
    · rw [Function.update_of_ne hβ]
      exact mvPolyBound β

end APF.Ultralimits.ILeSqLe
end

/- P.M28689 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

/-- 构造满足支撑条件的 Q₁、γ₁。 -/
theorem depDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ smDep2 p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ idealDep p 1 Q ∧
      Q₁ ∈ supported K {u : inrE dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := VarPderivCTheory.sEq_4 (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := VarPderivCTheory.θ K y Q with hf
  have rEqZero : f ≠ 0 := fun h => hQ (by rw [← VarPderivCTheory.qEq_3 (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * natBd p y = 1 := by rw [VarPderivCTheory.oneEq_80 hy, Pi.one_apply, one_mul]
  have hdx : idlEqP p 1 (Finsupp.single x 1) = natBd p x := by
    rw [VarPderivCTheory.finsuppEqMul, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : psIdl K dep) ≠ 0 := fun h =>
      rEqZero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := depIffSupp2.1 (VarPderivCTheory.coeffMemSubmodDep_3 hγ f.natDegree) a ha
    have h2 := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdpImpl : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (VarPderivCTheory.saMvP K y) p := charP_of_injective_algebraMap (algebraMap K (VarPderivCTheory.saMvP K y)).injective p
  have htriAux : VarPderivCTheory.ConstSaturation (VarPderivCTheory.conj K y E) := VarPderivCTheory.conjFinsupp hy x
  have oneLeExpExp (g : Polynomial (VarPderivCTheory.saMvP K y)) : (VarPderivCTheory.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← VarPderivCTheory.fEq_8 g, VarPderivCTheory.conjEqPow, hxp, VarPderivCTheory.pderivEqPoly_4]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((VarPderivCTheory.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : VarPderivCTheory.saMvP K y), ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => htriAux.matNeZero4 oneLeExpExp rEqZero hdpImpl (Subtype.ext h)
  · have hdetAux : ((M.det : VarPderivCTheory.saMvP K y) : psIdl K dep) = ((VarPderivCTheory.saMvP K y).val.mapMatrix M).det :=
      AlgHom.map_det (VarPderivCTheory.saMvP K y).val M
    rw [hdetAux]
    refine VarPderivCTheory.detMemSubmodDep (c := fun k => (k : ℝ)) fun i k => ?_
    have := VarPderivCTheory.coeffMemSubmodDep_3 (y := y) (VarPderivCTheory.powMemSubmodDep_4 hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← VarPderivCTheory.conjEqPow] at this
  · have hValueNonneg_24 : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * natBd p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (valPos16 (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := VarPderivCTheory.matrixEqSum_11 fun i : Fin (f.natDegree + 1) => htriAux.natDegreeBound_6 f i
    rw [← VarPderivCTheory.polynomialEqA, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, VarPderivCTheory.conjEqPow, VarPderivCTheory.qEq_3]
    refine Ideal.mul_mem_left _ _ (VarPderivCTheory.powMemIdeal_4 _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdpImpl.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (valPos16 x).le

end APF.PPM.WCP
end
end

/- P.M29515 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem qMemIdealDep {c : ℝ} (h : 0 ≤ c) (Q : psIdl K dep) : Q ∈ idealDep p c Q := by
  have h0 : D p K (0 : ProjH dep) Q ∈ idealDep p c Q := suppMem3 (by rw [depEqZero3]; exact h) Q
  rwa [depEqOne] at h0

theorem powMemIdealDep (I : ProjH dep) (k : ℕ) (Q : psIdl K dep) : (D p K I ^ k) Q ∈ idealDep p (k * idlEqP p 1 I) Q := by
  induction k with
  | zero => simpa using qMemIdealDep le_rfl Q
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul]
    exact idealDepMem ih I

theorem powMemDep_7 (I : ProjH dep) (k : ℕ) {Q : psIdl K dep} {γ : ℝ} (h : Q ∈ smDep2 p dep K 1 γ) :
    (D p K I ^ k) Q ∈ smDep2 p dep K 1 (γ - k * idlEqP p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact depMem10 I ih

section smE
end smE

end APF.PPM.WCP.FinsuppWt
end
end

/- P.M08473 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep natural37 : ι → ℕ} {K : Type} [Field K]

def mvPId12 (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) : inrE dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem injectiveAux_68 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (mvPId12 h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : inrE dep => w.1) huv)

variable (p) in
def depAux_51 (h : ∀ l, natural37 l ≤ dep l) : ProjH natural37 →+ ProjH dep :=
  up (mvPId12 h) fun v => p ^ (dep v.1.1 - natural37 v.1.1)

theorem injectiveDep_3 (h : ∀ l, natural37 l ≤ dep l) : Function.Injective (depAux_51 p h) :=
  inj8 _ _ (injectiveAux_68 h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem depEq_77 (h : ∀ l, natural37 l ≤ dep l) (a : ProjH natural37) : idlEqP p 1 (depAux_51 p h a) = idlEqP p 1 a := by
  refine finsupp9 (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - natural37 v.1.1) * (p : ℝ) ^ natural37 v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, natBd, mvPId12, Nat.cast_pow]
  rw [hd]
  field_simp

omit [Fact p.Prime] in
theorem updateLeS [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem add135 {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.valBd3 i (x + y) = Pt.valBd3 i x + Pt.valBd3 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

variable {h : ∀ l, natural37 l ≤ dep l} {φ : psIdl K natural37 →ₐ[K] psIdl K dep}

theorem aevalEq_11 (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : psIdl K natural37) :
    ev K dep z (φ Q) = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) Q := by
  have : (ev K dep z).comp φ = ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, depEqCoeff, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem depEq_71 (R : psIdl K dep) :
    ev K dep (Pt.map (C : psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K)) R = C R := by
  have := sfE (IsScalarTower.toAlgHom K (psIdl K dep) (psIdl (psIdl K dep) dep)) (aevalId p dep K) R
  rw [depEqQ] at this
  exact this.symm

theorem depEqMonom_2 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (Q : psIdl K natural37)
    {s : Finset (ProjH natural37)} (hs : (isRelBind p natural37 K Q).support ⊆ s) :
    isRelBind p dep K (φ Q) = ∑ I ∈ s, monomial (depAux_51 p h I) (φ (D p K I Q)) := by
  rw [isRelBind, aevalEq_11 hφ, add135, eval10 _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep (psIdl K dep))) (monomial I 1) =
      monomial (depAux_51 p h I) 1 := by
    refine monomial6 (fun v => ?_) I
    rw [depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← aevalIdEqZero (p := p) (mvPId12 h v)]
    rfl
  rw [hm, ← aevalEq_11 hφ, depEq_71, C_mul_monomial, mul_one]

theorem algebraMapEq_80 [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) (I : ProjH natural37)
    (Q : psIdl K natural37) : φ (D p K I Q) = D p K (depAux_51 p h I) (φ Q) := by
  classical
  rw [pderiv2 (depAux_51 p h I), depEqMonom_2 hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJA
  rw [coeff_monomial, ite_eq_right ((injectiveDep_3 h).ne hJA)]

theorem comapIdealMem [CharP K p] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1)) {c : ℝ}
    {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) : φ R ∈ idealDep p c (φ Q) := by
  have hle : idealDep p c Q ≤ (idealDep p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, algebraMapEq_80 hφ]
    exact suppMem3 (by rwa [depEq_77]) _
  exact hle hR

theorem existsBaseChangeToAffine [Finite ι] (hφ : ∀ v, φ (X v) = X (mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1))
    {R : psIdl K dep} {γ : ℝ} (hγ : R ∈ smDep2 p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : inrE dep, natural37 w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : inrE dep, p ^ (dep w.1.1 - natural37 w.1.1) ∣ b w) :
    ∃ Q ∈ smDep2 p natural37 K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := supp3 hφ (R := R) fun b hb =>
    neZeroLeLog (injectiveAux_68 h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (mvPId12 h v)
  refine ⟨Q, depIffSupp2.2 fun a ha => ?_, hQ⟩
  rw [← depEq_77 h]
  exact depIffSupp2.1 hγ _ (hs a ha)

end APF.PPM.WCP.FinsuppWt
end
end

/- P.M82888 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}

theorem supportedIffSupport : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  rw [mem_supported]
  constructor
  · intro h a ha
    by_contra h0
    exact h (Finset.mem_coe.2 ((mem_vars_iff_mem_support y).2 ⟨a, ha, Finsupp.mem_support_iff.2 h0⟩)) rfl
  · intro h u hu
    obtain ⟨a, ha, hu⟩ := (mem_vars_iff_mem_support u).1 (Finset.mem_coe.1 hu)
    rintro rfl
    exact Finsupp.mem_support_iff.1 hu (h a ha)

theorem pderivMemSupported_2 (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [supportedIffSupport] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  rw [Finsupp.add_apply] at this
  omega

theorem pderivEqZero_12 (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h (Finset.mem_coe.2 hy) rfl

end supported

variable {y : inrE dep} {Q : psIdl K dep}

theorem finsuppMemSupported (hy : y.1.2 + 1 = dep y.1.1) (v : inrE dep) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [finsuppEqInr]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderivMemSupported_2 h u)
  refine supported_mono ?_ (finsupp18 v u).2.2
  rintro t ⟨ht, ht'⟩ rfl
  have := u.2
  rw [← ht] at this
  omega

theorem finsuppEqZero_7 (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [finsuppEqInr]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = y
  · rw [hu, pderivEqZero_12 h, mul_zero]
  · rw [(finsupp18 y u).2.1, zero_mul]
    by_contra hc
    rw [not_or, not_not, not_lt] at hc
    have := u.2
    rw [hc.1] at this
    exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

theorem powDistinct_7 {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V} (hx : x ≠ 0) {n : ℕ}
    (hn : (T ^ n) x = 0) : ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  induction n with
  | zero => exact absurd hn hx
  | succ n ih =>
    by_cases h : (T ^ n) x = 0
    · obtain ⟨i, hi, h'⟩ := ih h
      exact ⟨i, by omega, h'⟩
    · exact ⟨n, by omega, h, by rwa [pow_succ', mul_apply_eq_comp] at hn⟩

/-- 选取 R 使 R ≠ 0。 -/
theorem pderivEqZero_8 [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : psIdl K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ smDep2 p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ idealDep p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : inrE dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set I : ProjH dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : inrE dep) 1 with hI
  have htop : (D p K I ^ p ^ y.1.2) Q = 0 := by
    rw [hI, finsupp34 y.1.1 h0 y.1.2 y.2]
    exact finsuppEqZero_7 hy hs
  obtain ⟨i, hi, hNeA, hz⟩ := powDistinct_7 hQ htop
  have hdegAux : idlEqP p 1 I = 1 / (p : ℝ) ^ y.1.2 := by
    refine (finsuppEqMul _ 1).trans ?_
    change ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) = _
    rw [← hy, zero_add, pow_one, pow_succ, Nat.cast_one]
    field_simp
  have hi1 : i * idlEqP p 1 I ≤ 1 := by
    rw [hdegAux, mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hi.le
  refine ⟨(D p K I ^ i) Q, γ - i * idlEqP p 1 I, hNeA, powMemDep_7 I i hγ, ?_, idealBd hi1 Q (powMemIdealDep I i Q), ?_, ?_⟩
  · exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) (valNonneg32 I))
  · clear hi hNeA hz hi1
    induction i with
    | zero => exact hs
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact finsuppMemSupported hy _ ih
  · refine pderivEqZero5 (p := p) fun v hvAux => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hvAux
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    rw [← finsupp34 y.1.1 h0 j hj, ← hI, hk, pow_succ, mul_apply_eq_comp, hz, map_zero]

end APF.PPM.WCP.FinsuppWt
end
end

/- P.M58801 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep natural37 : ι → ℕ} {K : Type} [Field K]

variable (p K dep natural37) in
def depAux_49 : psIdl K natural37 →ₐ[K] psIdl K dep := ev K natural37 (Pt.valBd3 (fun l => dep l - natural37 l) (aevalId p dep K))

theorem idealDepBound_2 {c c' : ℝ} {Q R : psIdl K dep} (h : R ∈ idealDep p c Q) : idealDep p c' R ≤ idealDep p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact FinsuppWt.idealBd (by linarith) Q (idealDepMem2 h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem depEq_82 [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (v : inrE natural37) :
    depAux_49 p dep natural37 K (X v) = X (FinsuppWt.mvPId12 h v) ^ p ^ (dep v.1.1 - natural37 v.1.1) := by
  rw [depAux_49, depEqCoeff, Pt.valBd3, WittVector.iterate_frobenius_coeff, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.mvPId12 h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem grpEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl

theorem depLiftMem [CharP K p] (h : ∀ l, natural37 l ≤ dep l) {c : ℝ} {Q R : psIdl K natural37} (hR : R ∈ idealDep p c Q) :
    depAux_49 p dep natural37 K R ∈ idealDep p c (depAux_49 p dep natural37 K Q) :=
  FinsuppWt.comapIdealMem (depEq_82 h) hR

theorem depEqGrpOver [CharP K p] (h : ∀ l, natural37 l ≤ dep l) (h0 : ∀ l, 1 ≤ natural37 l) (f : MvPolynomial ι K) :
    depAux_49 p dep natural37 K (grpOver p natural37 K f) = grpOver p dep K f := by
  have : (depAux_49 p dep natural37 K).comp (grpOver p natural37 K) = grpOver p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - natural37 l + (natural37 l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, grpEqDep h0, map_pow, depEq_82 h, grpEqDep fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

/-- 选取 Q' 使 Q' ≠ 0。 -/
theorem submodDepDistinct [CharP K p] [Infinite K] {y : inrE dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hs : Q ∈ supported K {u : inrE dep | u ≠ y}) :
    ∃ (Q' : psIdl K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧ γ' ≤ γ ∧
      depAux_49 p dep _ K Q' ∈ idealDep p 1 Q := by
  obtain ⟨R, γ', hR, hSpanGtCone, hγ', ext16, hRs, hR0Aux⟩ := FinsuppWt.pderivEqZero_8 hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := FinsuppWt.existsBaseChangeToAffine (depEq_82 hle) hSpanGtCone
    (fun b hb w hw => by
      have hw2Aux := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hw2Aux
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact FinsuppWt.supportedIffSupport.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact FinsuppWt.pDvd (hR0Aux w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ ext16⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

omit [DecidableEq ι] in
private theorem hNeIsHomog_2 (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (grpEqDep (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeA : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegAux : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeA, fun b hb => ?_, hdegAux a ha, hh⟩
  exact_mod_cast (hdegAux b (mem_support_iff.2 hb)).trans (hdegAux a ha).symm

private theorem elimEq_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depAux_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBd73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submodDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBd73 hD'

/-- 用归纳法证明与多元多项式有关的存在性结论。 -/
theorem mvPolyNeIsHomog_2 (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWt.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWt.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Aux : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimEq_18 hl2Aux hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Aux, hS'⟩ := FinsuppWt.updateLeS h0 hl2Aux hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Aux hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Aux h, h2]
    exact idealDepBound_2 hD (depLiftMem hle hb)

end APF.PPM.WCP
end
end

/- P.M08415 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict
  APF.PPM.WCP.ProdEqOneDep MvPolynomial

def PrimeDepCond_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : Pt p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (cardEqMap p dep c l i x) = rangeCoeff3 c (dep l) (wittVector_28 p i (z l)) x

def PrimeDepCond_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), depAux_26 dep c K (wittVec2 p K z) = dep23 p dep c K z

def PrimeDepCond_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : Pt p ι K), c 0 = 1 → constantCoeff (depAux_26 dep c K y) = 1

def PrimeDepCond_30 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : Pt p ι K,
      gen dep K ν (depAux_26 dep c K y) =
        ev A dep (Pt.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, cardEqMap p dep c l i (ν l i))

def PrimeDepCond_25 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), WittMod p c → ∀ N : ℝ, N ≤ p →
    ∃ π : psIdl K dep →ₗ[K] DualCarrier p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : ProjH dep | S (mapDom p a)}).map π =
        natEqPoly p dep K N (restrictSupport K {a : ProjH dep | ¬ S (domDeg p a)})) ∧
      ∀ (y : Pt p ι K) (B M : Submodule K (psIdl K dep)), B.map π = natEqPoly p dep K N M →
        (B.map (LinearMap.mulLeft K (depAux_26 dep c K y))).map π =
          natEqPoly p dep K N (M.comap (algIndepEqZero dep K y).toLinearMap)

def PrimeDepCond_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : ProjH (elimInrDep dep) →₀ E) (ht : SmBd p K t) (f : A →ₐ[K] E) (T : psIdl A (elimInrDep dep)),
    WittMod p c → (∀ I (β : inrE dep), p ^ (D + β.1.2 + 1) ≤ domDeg p I β → t I = 0) → Function.Injective f →
    DepConstDep p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : Pt p (inrE dep) K, f (ev A (elimInrDep dep) (Pt.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : inrE dep → ℕ → A) (M : ℕ), InrD p (evalEqZero_3 ht f) D n ∧ (∀ β : inrE dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : Pt p (inrE dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i (x β))) (n β i))

def PrimeDepCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : FamA K A (inrE dep → ℕ)) (D : ℕ)
  (n : inrE dep → ℕ → A), InrD p F D n → WittMod p c → ∀ (β : inrE dep) (ξ : WittVector p K),
    rangeWittVector_2 c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def PrimeDepCond_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : FamA K A (inrE dep → ℕ)) (D : ℕ)
  (n : inrE dep → ℕ → A), InrD p F D n → WittMod p c → ∀ (β : inrE dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i ξ)) (n β i)) *
        rangeWittVector_2 c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p (D + k) ξ)) (n β (D + k))

def PrimeDepCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : FamA K A (inrE dep → ℕ)) (D : ℕ) (n : inrE dep → ℕ → A), InrD p F D n → WittMod p c →
    ∀ (y : Pt p ι K) (x : Pt p (inrE dep) K),
      (∀ β : inrE dep, wittVector_28 p (D + β.1.2) (x β) = wittVector_28 p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (Pt.map (algebraMap K A) y) (charIsRing p c D n) =
        ∏ β : inrE dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p (D + k) (x β))) (n β (D + k))

def PrimeDepCond_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : FamA K A (inrE dep → ℕ)) (D : ℕ) (n : inrE dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    SACarrier p c F D n M ν → InrD p F D n → WittMod p c → ∀ y : Pt p ι K,
      ∏ β : inrE dep, rangeCoeff3 c (dep β.1.1) (WittVector.map (algebraMap K A) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (Pt.map (algebraMap K A) y) (charIsRing p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def PrimeDepCond_31 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), WittMod p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : ProjH (elimInrDep dep) →₀ E), SmBd p K t →
    (∀ I (β : inrE dep), p ^ (D + β.1.2 + 1) ≤ domDeg p I β → t I = 0) →
    ∃ (ϱ : psIdl K dep →ₐ[K] E) (ν : inrE dep → E), Lift p K D t (dep23 p dep c K) ϱ ν ∧
      ∀ (x : Pt p (inrE dep) K) (y : Pt p ι K),
        (∀ β : inrE dep, wittVector_28 p (D + β.1.2) (x β) = wittVector_28 p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ iteratedPreimage p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (depAux_26 dep c K y) - val t x * J ∈ iteratedPreimage p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M53602 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict
  APF.PPM.WCP.ProdEqOneDep MvPolynomial

namespace PrimeDepCond_6

theorem wittVectorEq_119 {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) :
    WittVector.map f (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map f ξ) := by
  ext k
  have hc : (WittVector.map f ξ).coeff = f ∘ ξ.coeff := funext fun j => WittVector.map_coeff _ _ _
  rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius, hc,
    aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) (i : ℕ) :
    WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) :=
  Function.Semiconj.iterate_right (fun ξ => wittVectorEq_119 f ξ) i ξ

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

theorem wittVectorMemN_3 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (ξ : WittVector p K) : rangeCoeff3 c n (WittVector.map (algebraMap K S) ξ) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := toRHId h0 n ξ ν
  exact hg ▸ evalAdj h g

theorem wittVectorMemN_4 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ)
    (ξ : WittVector p K) : rangeCoeff3 c n (WittVector.map (algebraMap K S) ξ) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := toRHId h0 n ξ ν
  exact hg ▸ polyN h hg0

end PrimeDepCond_6

open PrimeDepCond_6 in
/-- 利用单调性证明条件 PrimeDepCond_6。 -/
theorem elimValueValue (h : PrimeDepCond_13) : PrimeDepCond_6 := by
  intro p _ ι _ _ dep c K _ _ A _ _ F D n M ν g hb hc y
  have hp0 : (p : A) = 0 := valEqZero53 K
  have hupAux : ∀ w w' : inrE dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i =>
    rangeCoeff3 c (dep l) (WittVector.map (algebraMap K A) (wittVector_28 p i (y l))) (ν l i) with he
  have h1 : ∏ β : inrE dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [ProdEqOneDep.depEqRange fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (Pt.map (algebraMap K A) y) (charIsRing p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p dep c A hp0 _ l i, he]
    exact congrArg (fun ξ => rangeCoeff3 c (dep l) ξ (ν l i)) (wittVectorEq_49 _ (y l) i).symm
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prodGtTrue _ fun l _ => F.prodGtTrue _ fun i _ =>
      wittVectorMemN_3 hc.zero (F.powGtTrue (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prodMemSub hupAux _ fun l _ => F.prodMemSub hupAux _ fun i hi => ?_
    refine wittVectorMemN_4 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.powGtTrue (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact hupAux _ _ (hs.logBd12 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => hupAux w w' hw) h4 h3

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M78701 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep MvPolynomial

namespace PrimeDepCond_31

variable {p : ℕ} [Fact p.Prime]

theorem wittVectorEq_134 {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    wittVector_28 p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem wittVectorEqRange_4 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : ProjH (elimInrDep dep) →₀ E} {f : A →ₐ[K] E} {n : inrE dep → ℕ → A} {M : ℕ}
    (h : ∀ x : Pt p (inrE dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i (x β))) (n β i)))
    (z : inrE dep → ℤ) :
    val t (wittVec2 p K z) = f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [wittVec2, wittVectorEq_134, map_intCast]

theorem aevalEqElimInr_2 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : Pt p ι K) :
    aeval (fun β : inrE dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (depAux_26 dep c K y) =
      ∏ β : inrE dep, rangeCoeff3 c (dep β.1.1)
        (WittVector.map (algebraMap K A) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [depAux_26, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, rangeCoeff, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end PrimeDepCond_31

open PrimeDepCond_31 in
/-- 分情况证明条件 PrimeDepCond_31。 -/
theorem depHcoeff (h1 : PrimeDepCond_26) (h2 : PrimeDepCond_29) (h3 : PrimeDepCond_20) (h4 : PrimeDepCond_17) (h5 : PrimeDepCond_6) :
    PrimeDepCond_31 := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht hCutEqMin
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hvalAux⟩ := ht.inj3
  obtain ⟨n, M, h, hM, hNatDegreeEq_22⟩ := h1 p dep c K A E D t ht f T hc hCutEqMin hf hT hcoeff hvalAux
  obtain ⟨M', ν, g⟩ := h.exSubalgCarrier hc
  refine ⟨_, _, liftGt3 hc h g hM (wittVectorEqRange_4 hNatDegreeEq_22), fun x y hxy => ?_⟩
  have hR : AddCommMon fun u w : inrE dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, rangeWittVector_2 c D n β (x β)), (iteratedPreimageIff ht).1 ?_, ?_⟩
  · have := (evalEqZero_3 ht f).prodDep2 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => rangeWittVector_2 c D n β (x β)) fun β _ => (evalEqZero_3 ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (evalEqZero_3 ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : inrE dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, aevalEqElimInr_2, hNatDegreeEq_22, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (evalEqZero_3 ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (evalEqZero_3 ht f) D n h hc y x hxy, ← map_sub]
    exact (iteratedPreimageIff ht).1 (h5 p dep c K A (evalEqZero_3 ht f) D n M' ν g h hc y)

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M36677 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict MvPolynomial

/-- 利用外延性证明条件 PrimeDepCond_25。 -/
theorem depOut_3 (h : PrimeDepCond_30) : PrimeDepCond_25 := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, hRangeEqBy, htrAux⟩ := fNeSA (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hAlgEqEval2, hvalAux⟩ := ht.inj3
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hzeroA : ∀ I l i, dep l ≤ i → p ^ i ≤ domDeg p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [hAlgEqEval2, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hRangeEqBy]
    exact valEqZero377 (hN.trans (castPosOutLe ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hprodA⟩ := hT.appE2 hc K (Finset.univ.sup dep) fun I l => hzeroA I l _ (hM l)
  have real32 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hzeroA I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : IsLocalIdeal p K ν T := hprodA ▸ prodRange hp real32 _
  have hε : ∀ I, ((endDep p K N).comp f.toLinearMap) (T.coeff I) = prodGt p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hAlgEqEval2, prodGtEqDep, ← constEqCoeff (p := p), ← hRangeEqBy]
    rfl
  refine ⟨_, restrictEqDep hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (depAux_26 dep c K y)) = val (E := Module.End K (smDep5 p dep K N)) t y := by
    rw [h p dep c K A ν _ hc.zero real32 hM y, ← hprodA, ← hvalAux]
  have hinv : ∀ y y' : Pt p ι K, y + y' = 0 → ∀ Q, val (E := Module.End K (smDep5 p dep K N)) t y (val (E := Module.End K (smDep5 p dep K N)) t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [htrAux, htrAux, ← trdeg2, hy, depEqHom, AlgHom.id_apply]
  rw [← dep28 (htrAux y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, endEqMap]

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M44707 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict
  APF.PPM.WCP.ProdEqOneDep MvPolynomial

namespace PrimeDepCond_26

theorem wittVectorEq_119 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [wittVector_28, Function.iterate_succ_apply] at ih ⊢
    rw [ih, wittVectorEq_119]

end PrimeDepCond_26

/-- 逐步推得条件 PrimeDepCond_26。 -/
theorem depHcoeff_2 (h : PrimeDepCond_13) : PrimeDepCond_26 := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc hCutEqMin hf hT hcoeff hvalAux
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : inrE dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.appE2 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hCutEqMin I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : sm113 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (iteratedPreimageIff ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : iteratedPreimage p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hCutEqMin I β hI
    rw [map_zero]
    exact hb ((iteratedPreimageIff ht).1 hx)
  · rw [← hvalAux x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (elimInrDep dep) c A (valEqZero53 K) (Pt.map (algebraMap K A) x) β i (n β i), PrimeDepCond_26.wittVectorEq_49]
    rfl

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M35853 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep MvPolynomial

namespace PrimeDepCond_17

private theorem wittVectorEq_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittVector_28, wittVector_28, ConstEqPderiv.wittEqCoeff13 hS,
    ConstEqPderiv.wittEqCoeff13 hS', map_pow, WittVector.map_coeff]

private theorem wittVectorEq_156 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : wittVector_28 p (a + e) ξ = wittVector_28 p (b + e) η) :
    wittVector_28 p a ξ = wittVector_28 p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [wittVector_28, ← Function.iterate_add_apply, add_comm e] using h

end PrimeDepCond_17

open PrimeDepCond_17 in
theorem depMapProd_2 (h : PrimeDepCond_13) : PrimeDepCond_17 := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [charIsRing, map_prod, mvPLeCard, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (valEqZero53 K), e, outPrEq hc.zero β.2 _ (hB.nil β _), Pt.map,
    ← wittVectorEq_49 _ (CharP.cast_eq_zero K p) (valEqZero53 K)]
  congr 2
  refine wittVectorEq_156 (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M31621 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.ProdEqOneDep

theorem depElimInr_3 : PrimeDepCond_29 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : AddCommMon fun (m : ℕ) (w : inrE dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (rangeLePow5 D β.1.2), hw.2⟩) (F.prodDep2 hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := toRHId hc.zero (β.1.2 + 1) (-wittVector_28 p i ξ) (n β i)
  rw [hg]
  refine evalAdj (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.comapLinMap β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end
