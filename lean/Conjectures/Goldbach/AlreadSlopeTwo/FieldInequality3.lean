import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality2
import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders5

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 把维特向量的各分量作为多项式变量，记录截断深度与权。 -/

section -- P.M61432
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
variable [CardAbs]
section chain
variable {ι κ φ : Type} {n s k : ℕ}
/-- 求出 null p (ResGeo.PFC p) n k r τ γ U (j + 1) 的等价表达式。 -/ theorem nullEq_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
    null p (ResGeo.PFC p) n k r τ γ U (j + 1) = null p (ResGeo.PFC p) n k r τ γ U j ⊔ submodSubfield_8 p n k r τ γ U j := rfl
/-- 分情况证明与子域有关的存在性结论。 -/ theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (w : Pt p ι (ResGeo.PFC p)) :
    ∀ (j : ℕ) (F : psIdl (ResGeo.PFC p) fun _ : ι => n), F ∈ null p (ResGeo.PFC p) n k r τ γ U j → ev (ResGeo.PFC p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodSubfield_8 p n k r τ γ U i, ev (ResGeo.PFC p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeA => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeA (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeA => by
    rw [nullEq_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Aux : ev (ResGeo.PFC p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResGeo.PFC p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeA (by rw [map_add, h, hb0Aux, add_zero])
      obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Aux⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Aux⟩
/-- 逐点验证ev的等式。 -/ theorem subfieldWittVector (p : ℕ) [Fact p.Prime] (y : sgA ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : psIdl (ResGeo.PFC p) fun _ : ι => n) :
    ev (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) (wittVec2 p (ResGeo.PFC p) y) (supId (κ := κ) (φ := φ) (s := s) p n F) =
      ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F := by
  unfold supId ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := wittVecE5 (p := p) (S := ResGeo.PFC p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact DepVec.wittIffCoeff.1 ht v.1.2 v.2
/-- 证明 subgroupAux_11 ι κ φ n s l ≤ n。 -/ private theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u
  all_goals first | exact le_rfl | exact hn
end chain
section constants
/-- 分情况证明 mvPolyBound k s j 非负。 -/ private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ mvPolyBound k s j := by
  unfold mvPolyBound mvPolyGt eCImpl
  split_ifs
  · exact le_rfl
  · positivity
/-- 证明 eCImpl k 非负。 -/ theorem valueNonneg_99 (k : ℕ) : 0 ≤ eCImpl k := by
  unfold eCImpl; positivity
/-- 给出 intermediateFieldAux_2 k s 的上界。 -/
theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < intermediateFieldAux_2 k s) (j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s j := by
  unfold intermediateFieldIoc
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)
/-- 给出 intermediateFieldAux_2 k s 的上界。 -/ theorem intermediateFieldBound_2 (k s j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc_2 k s j := by
  unfold intermediateFieldIoc_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold mvPolyGt; positivity
/-- 用线性估计证明 arTuple k s i ≤ arTuple k s j。 -/ theorem unfoldDivLeDivOfNonnegRightLe {k s i j : ℕ} (hij : i ≤ j) : arTuple k s i ≤ arTuple k s j := by
  unfold arTuple
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (valueNonneg_52 k s 1) (valueNonneg_99 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eCImpl k) := div_nonneg (sq_nonneg _) (by have := valueNonneg_99 k; positivity)
  linarith
/-- 借助整数运算证明 (0 : ℝ) < CardAbs.sz k。 -/
private theorem arithmeticConstantTupleLtForRules1 (k : ℕ) : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
end constants
section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 利用外延性证明差的等式。 -/ theorem univMemFilter (hs : 0 < s) : subgroupAux_10 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | castGt | matrixMvPoly | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrixMvPoly.1.isLt; simp only; omega)
  · trivial
/-- 以 (4 * k ^ 2 + 2 * k + 1) * k 为上界。 -/ theorem cardLePow_7 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : inrE (subgroupAux_11 ι κ φ n s) ≃ Σ l, Fin (subgroupAux_11 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, subgroupAux_11, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith
/-- 改写后证明维数的比较关系。 -/ theorem finrankPos_2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : psIdl (ResGeo.PFC p) dep) ∈ smDep5 p dep (ResGeo.PFC p) N := by
    rw [depIffSupp4]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [idlEqP] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
/-- 分情况证明 R ∈ smDep p dep K (valLtOne2 T) (μ * N) 等条件。 -/ theorem rMemSubmodDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : psIdl K dep} (hR : R ∈ smDep6 p dep K 1 (θ * N)) :
    R ∈ smDep p dep K (valLtOne2 T) (μ * N) ∧ R ∈ smDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupp]
    intro a ha
    have h1 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a := suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith [(depIffSupp4.1 hR) a ha]
  · rw [depIffSupp]
    intro a ha
    linarith [(depIffSupp4.1 hR) a ha]
end count
section htdefLeTrans
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 逐步推得乘方的归属条件。 -/ theorem inrInl_35 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ)
    (hc : CoreH p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ subgroupAux_10 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ subgroupAux_11 ι κ φ n s l] := by
  intro l hl
  have key : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | castGt | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [eisensteinSeriesUpperHalfPlane, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (addBound_32 hn l)) h
/-- 用反证法证明条件 EvalDistinctCardCond。 -/ theorem hcongAux : EvalDistinctCardCond := by
  intro h1 lamAux_79 h1f h2 h9Aux h10Aux ι κ φ _ _ _ n s k hι hκ hφ hn0Aux hnk hAddLeL z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    hPowBd4 hcong hdpImpl hMatBd hOneBound_44 elimSym_2 F hF
  -- 假设相反的条件 hNeA，以下推出矛盾。
  by_contra hNeA
  obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p _ τ γ _ _ s F hF hNeA
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hAddLeL.le
  have hθ := hAddLeL.pos
  have hCountEq := hAddLeL.count
  have hPowEqBy_19 : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.facBd k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (arithmeticConstantTupleLtForRules1 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have hLeIffValLeVal := h9Aux ι κ φ n s k hι hκ hφ hn0Aux hnk hAddLeL z ρ u g τ γ x p N y' elimSym_2 (fun c => (hρ c).1) hu hp hN hPowBd4
    hcong i' (fun _ => G) (fun _ => hG)
  have htRank : ev (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) (wittVec2 p (ResGeo.PFC p) (y' (.inr (.inl L))))
      (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [subfieldWittVector p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0Aux
  have hE := lamAux_79 p (subgroupAux_11 ι κ φ n s) N y' (.inr (.inl L)) (intermediateFieldAux_2 k s) (sgElim κ n x i')
    (∏ _a : Fin (max6 k s (i' + 1) N), supId (κ := κ) (φ := φ) (s := s) p n G) htRank hθ
    (fun R hR => hLeIffValLeVal R
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_3 hθ _) hR).1
      (rMemSubmodDep p _ (subgroupAux_10 (ι := ι) (φ := φ) κ i') hNpos.le (intermediateFieldBound_2 k s _) hR).2)
  have hL : (sm6.atom (IhCases.t (.inr (.inl L)) Finset.univ (intermediateFieldAux_2 k s)) :
      sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = submodSubgroup_2 κ n L := by
    simp only [submodSubgroup_2, L, univMemFilter hs]
  rw [hL] at hE
  have hAddNonneg_4 := h10Aux h1 h1f h2 ι κ φ n s k hι hκ hφ hn0Aux hnk hAddLeL z ρ u x p N y' dp dq hρ hu hp hN hPowBd4 hcong
    hdpImpl hMatBd hOneBound_44 i'
  have hMem_22 : smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n i') ≤ smSm3 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n L) := by
    have hsub : subgroupAux_10 (ι := ι) (φ := φ) κ i' ⊆ subgroupAux_10 (ι := ι) (φ := φ) κ L := by
      rw [show subgroupAux_10 (ι := ι) (φ := φ) κ L = Finset.univ from univMemFilter hs]; exact Finset.subset_univ _
    have hInrEq_21 := h1f p (subgroupAux_11 ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (subgroupAux_10 (ι := ι) (φ := φ) κ i') (subgroupAux_10 (ι := ι) (φ := φ) κ L)
      (intermediateFieldAux_2 k s * N) (inrInl_35 p hn0Aux z ρ u y' hcong i' L hiL) hsub
    exact fun Q hQ => hInrEq_21 hQ
  have hcomapA := h1 p (subgroupAux_11 ι κ φ n s) N y' (submodSubgroup_2 κ n L) (submodSubgroup_2 κ n i') (sgElim κ n x i')
  have hzeroA := hcomapA.2.2.2.2.1 hMem_22
  have htriAux := hcomapA.2.2.2.2.2.1
  have hcard := cardLePow_7 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) : ℝ) ≤ N := (Nat.cast_le.2 (hcard.trans hPowEqBy_19)).trans hN
  have hR := cardLeFinrank_2 (p := p) (dep := subgroupAux_11 ι κ φ n s) (K := ResGeo.PFC p) hθ hNpos hb
  have hD := finrankPos_2 p (subgroupAux_11 ι κ φ n s) hNpos
  have hlowAux : (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤
      (Module.finrank (ResGeo.PFC p) (smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 (intermediateFieldAux_2 k s * N)) : ℝ) /
        Module.finrank (ResGeo.PFC p) (DualCarrier p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) N) := (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have bAux_3 : arTuple k s (i' : ℕ) / (CardAbs.sz k : ℝ) ≤ arTuple k s s / (CardAbs.sz k : ℝ) :=
    div_le_div_of_nonneg_right (unfoldDivLeDivOfNonnegRightLe (by simp only [i']; omega)) (arithmeticConstantTupleLtForRules1 k).le
  linarith
end htdefLeTrans
end Arithmetic.ConstTuple.RuleSystem
end
end

section -- P.M63186
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS
section UFRep
variable {n : Type} [Fintype n] [Nonempty n]
/-- 化简后得到 (Fintype.card n : ℝ≥0∞) 非零。 -/ theorem cardNeZero_12 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]
omit [Nonempty n] in
/-- 证明 (Fintype.card n : ℝ≥0∞) ≠ ∞。 -/ theorem cardDistinct_3 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
omit [Nonempty n] in
/-- 化简后得到 a / Fintype.card n = 0 ↔ a = 0。 -/ theorem cardIff_4 {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]
/-- 化简后得到 a / Fintype.card n ≠ ∞ ↔ a ≠ ∞。 -/ theorem cardIff_5 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, cardNeZero_12 (n := n)]
/-- 证明有限类型的基数的比较关系。 -/ theorem cardEqA_2 (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel cardNeZero_12 cardDistinct_3
/-- 化简后得到极限的等价条件。 -/ theorem tendstoIff {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [cardEqA_2] using ENNReal.Tendsto.const_mul h (Or.inr (cardDistinct_3 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (cardNeZero_12 (n := n)))
end UFRep
section CMS
variable (N : CMS.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]
/-- 用有限类型的基数定义 relFlat。 -/ def relFlat {ι : Type} [Fintype ι] (A B : (N.toSMS.exSubalgAlgIndep n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n
omit [Nonempty n] in
/-- 改写后证明关于SMSMap2的断言。 -/ theorem relFlat_2 : SMSMap2 (N.toSMS.exSubalgAlgIndep n) (relFlat N n) where
  relEqZero h := by rw [relFlat, N.rel_eq_zero_of_le (flat.monotone h), ENNReal.zero_div]
  hRelE A B := by rw [relFlat, relFlat, OrderIso.map_inf, N.rel_inf]
  rel_add h h' := by
    rw [relFlat, relFlat, relFlat, N.rel_add (flat.monotone h) (flat.monotone h'), ENNReal.add_div]
  rel_map t A B := by rw [relFlat, relFlat, OrderIso.map_sup, flatmap, flat2, N.rel_map]
/-- 给出 exSubalgAlgIndep 的逐点定义。 -/ def CMS.exSubalgAlgIndep : CMS.{0} ℤ where
  toMSys := MSys.srMap (N.toSMS.exSubalgAlgIndep n) (relFlat N n) (relFlat_2 N n)
  strict h := flat.le_iff_le.1 (N.strict (cardIff_4.1 h))
  complete :=
    { up := fun A mono fin => by
        have powLeAck : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ := (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞)) atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB
      down := fun A anti fin => by
        have powLeAck : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ := (cardIff_5 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k)) (flat.monotone.comp_antitone anti) powLeAck
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞)) atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendstoIff.2 hB }
/-- 求出 (CMS.exSubalgAlgIndep N n).rel A B 的等价表达式。 -/ theorem CMS.relEq_110 {ι : Type} [Fintype ι] (A B : (N.toSMS.exSubalgAlgIndep n).Sub ι) :
    (CMS.exSubalgAlgIndep N n).rel A B = N.rel (flat A) (flat B) / Fintype.card n := rfl
end CMS
section Equiv
variable (N : LatSys.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 证明 X.comap (selA ℤ e) ∈ N.L ι。 -/ theorem LatSys.comapSubmodMembership_2 (e : κ ≃ ι) {X : N.toSMS.Sub κ} (hX : X ∈ N.L κ) :
    X.comap (selA ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selEqOne e)).2 X hX
/-- 证明左端表达式等于 (N.shift s κ X).1.comap (selA ℤ e)。 -/ theorem LatSys.shiftEq_23 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, LatSys.comapSubmodMembership_2 N e X.2⟩).1 = (N.shift s κ X).1.comap (selA ℤ e) := by
  classical
  exact (N.shift_map_and_comap s _ _ (selEqOne e) X).2
/-- 求出 (N.shift s ι ⟨X, hX⟩).1 的等价表达式。 -/ theorem LatSys.shiftEq_4 (s : ℝ) {X Y : N.toSMS.Sub ι} (h : X = Y) (hX : X ∈ N.L ι) (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv
section LatSys
variable (N : LatSys.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
/-- 用carrier定义 sublatticeSub_5。 -/ def sublatticeSub_5 (ι : Type) [Fintype ι] : Sublattice ((N.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB
omit [DecidableEq n] [Nonempty n] in
/-- 证明A的等价条件。 -/ theorem sublatticeSubIffFlat {ι : Type} [Fintype ι] {A : (N.toSMS.exSubalgAlgIndep n).Sub ι} :
    A ∈ sublatticeSub_5 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl
/-- 用toFun定义 sublatticeSub_11。 -/ def sublatticeSub_11 (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le
/-- 用sublatticeSub_11定义 sublatticeSub_7。 -/ def sublatticeSub_7 (s : ℝ) (ι : Type) [Fintype ι] : sublatticeSub_5 N n ι ≃o sublatticeSub_5 N n ι :=
  (sublatticeSub_11 N n ι).trans ((N.shift s (ι × n)).trans (sublatticeSub_11 N n ι).symm)
variable {N n}
omit [DecidableEq n] [Nonempty n] in
/-- 求出 flat (sublatticeSub_7 N n s ι A).1 的等价表达式。 -/ theorem flatEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    flat (sublatticeSub_7 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 := flat.apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 证明sublatticeSub_11的等式。 -/ theorem sublatticeSubEqShift (s : ℝ) {ι : Type} [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_11 N n ι (sublatticeSub_7 N n s ι A) = N.shift s (ι × n) (sublatticeSub_11 N n ι A) := (sublatticeSub_11 N n ι).apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 求出 flat ((subAux_106 n N.o).pow ι) 的等价表达式。 -/ theorem flatEq_8 (ι : Type) [Fintype ι] : flat ((subAux_106 n N.o).pow ι) = N.o.pow (ι × n) :=
  flatEq_9 N.o
variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明左端元素属于 sublatticeSub_5 N n ι。 -/ theorem sublatticeSubMembership_3 (ι : Type) [Fintype ι] : (subAux_106 n N.o).pow ι ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, flatEq_8]
  exact N.pow_mem _
omit [DecidableEq n] in
/-- 改写后证明relFlat的不等关系。 -/ theorem relFlatDistinct (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι) :
    relFlat N.toCMS n A ((subAux_106 n N.o).pow ι) ≠ ∞ ∧ relFlat N.toCMS n ((subAux_106 n N.o).pow ι) A ≠ ∞ := by
  rw [relFlat, relFlat, flatEq_8, cardIff_5, cardIff_5]
  exact N.fin _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明 A ⊓ B.comap t ∈ sublatticeSub_5 N n ι。 -/
theorem comapSubmodMemSublatticeSub (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A ⊓ B.comap t ∈ sublatticeSub_5 N n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_inf, flat2]
  exact N.inf_comap_mem _ _ hA _ hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明 A.map t ⊔ B ∈ sublatticeSub_5 N n κ。 -/
theorem sublatticeSubMembership_5 (t : Matrix κ ι ℤ) (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι)
    (B : (N.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_5 N n κ) : A.map t ⊔ B ∈ sublatticeSub_5 N n κ := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatmap]
  exact N.map_sup_mem _ _ hA _ hB
omit [Nonempty n] in
/-- 改写后证明A的归属条件。 -/ theorem sublatticeSubMembership_16 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ sublatticeSub_5 N n ι, A.map t ∈ sublatticeSub_5 N n κ) ∧ ∀ A ∈ sublatticeSub_5 N n ι, A.comap s ∈ sublatticeSub_5 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [sublatticeSubIffFlat, flatmap]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).1 _ hA
  · rw [sublatticeSubIffFlat, flat2]
    exact (N.map_mem' _ _ (matrixEqOne_47 h)).2 _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明左端元素属于 sublatticeSub_5 N n (ι ⊕ κ)。 -/
theorem directSumSubmodsMemSublattice_2 (A : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 N n ι) (B : (N.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_5 N n κ) : A.directSum B ∈ sublatticeSub_5 N n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat, flatEq_4]
  exact LatSys.comapSubmodMembership_2 N _ (N.directSum_mem _ hA _ hB)
omit [DecidableEq n] in
/-- 化简后得到 B ∈ sublatticeSub_5 N n ι。 -/
theorem bMemSublatticeSub (A : ℕ → (N.toSMS.exSubalgAlgIndep n).Sub ι) (B : (N.toSMS.exSubalgAlgIndep n).Sub ι) (hA : ∀ k, A k ∈ sublatticeSub_5 N n ι)
    (hB : Tendsto (fun k => relFlat N.toCMS n (A k) B + relFlat N.toCMS n B (A k)) atTop (𝓝 0)) : B ∈ sublatticeSub_5 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendstoIff (n := n)).1 ?_)
  simpa only [relFlat, ENNReal.add_div] using hB
omit [DecidableEq n] [Nonempty n] in
/-- 求出 sublatticeSub_7 N n (s + t) ι A 的等价表达式。 -/ theorem sublatticeSubEq_6 (s t : ℝ) (ι : Type) [Fintype ι] (A : sublatticeSub_5 N n ι) :
    sublatticeSub_7 N n (s + t) ι A = sublatticeSub_7 N n s ι (sublatticeSub_7 N n t ι A) :=
  (sublatticeSub_11 N n ι).injective <| by rw [sublatticeSubEqShift, sublatticeSubEqShift, sublatticeSubEqShift, N.shift_add]
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明左端表达式等于 relFlat N.toCMS n A.1 B.1。 -/ theorem relFlatEq (s : ℝ) (ι : Type) [Fintype ι] (A B : sublatticeSub_5 N n ι) :
    relFlat N.toCMS n (sublatticeSub_7 N n s ι A).1 (sublatticeSub_7 N n s ι B).1 = relFlat N.toCMS n A.1 B.1 := by
  rw [relFlat, relFlat, flatEqShift, flatEqShift, N.rel_shift_shift]
omit [DecidableEq n] in
/-- 改写后证明有限类型的基数的比较关系。 -/ theorem sublatticeSubEqENNReal_2 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (subAux_106 n N.o).pow ι ≤ (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ∧
      relFlat N.toCMS n (sublatticeSub_7 N n s ι ⟨_, sublatticeSubMembership_3 N n ι⟩).1 ((subAux_106 n N.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((subAux_106 n N.o).pow ι), sublatticeSubMembership_3 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.pow_mem (ι × n)⟩).1 := LatSys.shiftEq_4 N s (flatEq_8 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flatEqShift, e, flatEq_8]
    exact (N.pow_le_shift_and_rel_eq s (ι × n) hs).1
  · rw [relFlat, flatEqShift, e, flatEq_8, (N.pow_le_shift_and_rel_eq s (ι × n) hs).2, Fintype.card_prod, Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.mul_div_cancel_right cardNeZero_12 cardDistinct_3]
omit [DecidableEq n] [Nonempty n] in
/-- 逐步推得上确界的等式。 -/ theorem sublatticeSubEq_3 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s κ ⟨_, sublatticeSubMembership_5 N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1.map t ⊔ (sublatticeSub_7 N n s κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_sup, flatmap]) _
    (N.map_sup_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_map_sup s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flatmap, flatEqShift, flatEqShift]
omit [DecidableEq n] [Nonempty n] in
/-- 逐步推得下确界的等式。 -/ theorem sublatticeSubEq_2 (s : ℝ) (t : Matrix κ ι ℤ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n s ι ⟨_, comapSubmodMemSublatticeSub N n t A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n s ι A).1 ⊓ (sublatticeSub_7 N n s κ B).1.comap t := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N s (by rw [OrderIso.map_inf, flat2]) _
    (N.inf_comap_mem (mat307 n t) _ A.2 _ B.2)).trans
    ((N.shift_inf_comap s (mat307 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat2, flatEqShift, flatEqShift]
omit [Nonempty n] in
/-- 逐步推得sublatticeSub_7的等式。 -/ theorem sublatticeSubEq_4 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1)
    (A : sublatticeSub_5 N n ι) : (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).1 A.1 A.2⟩).1 = (sublatticeSub_7 N n r ι A).1.map t ∧
      (sublatticeSub_7 N n r κ ⟨_, (sublatticeSubMembership_16 N n t s h).2 A.1 A.2⟩).1 = (sublatticeSub_7 N n r ι A).1.comap s := by
  have h' := matrixEqOne_47 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flatmap t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flatmap, flatEqShift]
  · rw [flatEqShift]
    refine (LatSys.shiftEq_4 N r (flat2 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.shift_map_and_comap r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat2, flatEqShift]
omit [DecidableEq n] [Nonempty n] in
/-- 逐步推得sublatticeSub_7的等式。 -/ theorem sublatticeSubEq_5 (r : ℝ) (A : sublatticeSub_5 N n ι) (B : sublatticeSub_5 N n κ) :
    (sublatticeSub_7 N n r (ι ⊕ κ) ⟨_, directSumSubmodsMemSublattice_2 N n A.1 A.2 B.1 B.2⟩).1 =
      (sublatticeSub_7 N n r ι A).1.directSum (sublatticeSub_7 N n r κ B).1 := flat.injective <| by
  rw [flatEqShift]
  refine (LatSys.shiftEq_4 N r (flatEq_4 A.1 B.1) _
    (LatSys.comapSubmodMembership_2 N _ (N.directSum_mem (flat A.1) A.2 (flat B.1) B.2))).trans
    ((LatSys.shiftEq_23 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.directSum_mem (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.shift_directSum r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flatEq_4, flatEqShift, flatEqShift]
/-- 给出 exSubalgAlgIndep 的逐点定义。 -/ def LatSys.exSubalgAlgIndep : LatSys.{0} ℤ where
  toCMS := CMS.exSubalgAlgIndep N.toCMS n
  o := subAux_106 n N.o
  L := sublatticeSub_5 N n
  pow_mem := sublatticeSubMembership_3 N n
  fin := relFlatDistinct N n
  inf_comap_mem := comapSubmodMemSublatticeSub N n
  map_sup_mem := sublatticeSubMembership_5 N n
  map_mem' := sublatticeSubMembership_16 N n
  directSum_mem := directSumSubmodsMemSublattice_2 N n
  closed := bMemSublatticeSub N n
  shift := sublatticeSub_7 N n
  shift_add := sublatticeSubEq_6 N n
  rel_shift_shift := relFlatEq N n
  pow_le_shift_and_rel_eq := sublatticeSubEqENNReal_2 N n
  shift_map_sup := fun s {_ _} [_] [_] t A B => sublatticeSubEq_3 N n s t A B
  shift_inf_comap := fun s {_ _} [_] [_] t A B => sublatticeSubEq_2 N n s t A B
  shift_map_and_comap := fun r {_ _} [_] [_] [_] t s h A => sublatticeSubEq_4 N n r t s h A
  shift_directSum := fun r {_ _} [_] [_] A B => sublatticeSubEq_5 N n r A B
end LatSys
end Arithmetic.AllDegreesForm
end
end

section -- P.M42885
open Filter Topology
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF SMS
section Closed
variable (T : CSys) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
/-- 改写后证明 X.comap (selA ℤ e) ∈ T.C ι。 -/ theorem ClA.comapSubmodMembership_2 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap (selA ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.comapSmE (selEqOne e) (by simpa using selEqOne e.symm)]
  exact T.map_mem_C _ X hX
/-- 用carrier定义 sublatticeSub_10。 -/ def sublatticeSub_10 (ι : Type) [Fintype ι] : Sublattice ((T.toSMS.exSubalgAlgIndep n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB
/-- 以 flat.symm (T.scale t (flat A)) 定义此量。 -/
def subAux_165 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : (T.toSMS.exSubalgAlgIndep n).Sub ι := flat.symm (T.scale t (flat A))
variable {ι κ : Type} [Fintype ι] [Fintype κ]
omit [DecidableEq n] [Nonempty n] in
/-- 证明A的等价条件。 -/ theorem sublatticeSubIffFlat_2 {A : (T.toSMS.exSubalgAlgIndep n).Sub ι} : A ∈ sublatticeSub_10 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl
omit [DecidableEq n] [Nonempty n] in
/-- 求出 flat (subAux_165 T n t A) 的等价表达式。 -/ theorem flatEq_12 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) : flat (subAux_165 T n t A) = T.scale t (flat A) :=
  flat.apply_symm_apply _
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明左端表达式等于 T.scale t (T.o.pow (ι × n))。 -/ theorem flatEq_16 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (subAux_165 T n t ((subAux_106 n T.o).pow ι)) = T.scale t (T.o.pow (ι × n)) := by
  rw [flatEq_12, flatEq_8]
omit [DecidableEq n] [Nonempty n] in
/-- 给出 sublatticeSub_5 T.toLatSys n ι 的上界。 -/ theorem sublatticeSubBound_2 (ι : Type) [Fintype ι] : sublatticeSub_5 T.toLatSys n ι ≤ sublatticeSub_10 T n ι :=
  fun _ hA => T.L_le_C _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明 ⊥ ∈ sublatticeSub_10 T n ι。 -/ theorem botMemSublatticeSub (ι : Type) [Fintype ι] : ⊥ ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_bot]
  exact T.bot_mem' _
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明 A.map t ∈ sublatticeSub_10 T n κ。 -/
theorem sublatticeSubMembership_4 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) : A.map t ∈ sublatticeSub_10 T n κ := by
  rw [sublatticeSubIffFlat_2, flatmap]
  exact T.map_mem_C _ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明 A ⊓ B.comap t ∈ sublatticeSub_10 T n ι。 -/
theorem comapSubmodMemSublatticeSub_2 (t : Matrix κ ι ℤ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι)
    (B : (T.toSMS.exSubalgAlgIndep n).Sub κ) (hB : B ∈ sublatticeSub_10 T n κ) : A ⊓ B.comap t ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, OrderIso.map_inf, flat2]
  exact T.inf_comap_mem_C _ _ hA _ hB
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明左端元素属于 sublatticeSub_10 T n (ι ⊕ κ)。 -/
theorem directSumSubmodsMemSublattice (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) (B : (T.toSMS.exSubalgAlgIndep n).Sub κ)
    (hB : B ∈ sublatticeSub_10 T n κ) : A.directSum B ∈ sublatticeSub_10 T n (ι ⊕ κ) := by
  rw [sublatticeSubIffFlat_2, flatEq_4]
  exact ClA.comapSubmodMembership_2 T _ (T.directSum_mem_C _ hA _ hB)
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明左端元素属于 sublatticeSub_10 T n ι。 -/ theorem sublatticeSubMembership_10 (t : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ∈ sublatticeSub_10 T n ι := by
  rw [sublatticeSubIffFlat_2, flatEq_12]
  exact T.scaleC t _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 求出 subAux_165 T n t A.1 的等价表达式。 -/ theorem flatInjectiveEq (t : ℝ) (A : sublatticeSub_5 T.toLatSys n ι) :
    subAux_165 T n t A.1 = (sublatticeSub_7 T.toLatSys n (-t) ι A).1 := flat.injective <| by
  rw [flatEq_12, flatEqShift]
  exact T.scale_eq_shift_neg t ⟨flat A.1, A.2⟩
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明 subAux_165 T n t A ≤ A。 -/ theorem aBound_12 (t : ℝ) (ht : 0 ≤ t) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ≤ A := by
  rw [← flat.le_iff_le, flatEq_12]
  exact T.scale_le t ht _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明上确界的等式。 -/ theorem subEq_150 (t φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    subAux_165 T n t A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) = subAux_165 T n t (A ⊔ subAux_165 T n (φ - t) ((subAux_106 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flatEq_12, flatEq_16, flatEq_12, OrderIso.map_sup, flatEq_16]
  exact T.scale_sup_scale t φ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 改写后证明左端元素属于 sublatticeSub_5 T.toLatSys n ι。 -/ theorem orderIsoMapSupMem (φ : ℝ) (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) :
    A ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι) ∈ sublatticeSub_5 T.toLatSys n ι := by
  rw [sublatticeSubIffFlat, OrderIso.map_sup, flatEq_16]
  exact T.sup_scale_mem_L φ _ hA
omit [DecidableEq n] [Nonempty n] in
/-- 求出 relFlat T.toCMS n A B 的等价表达式。 -/
theorem orderIsoMapSupEq_2 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_10 T n ι) (B : (T.toSMS.exSubalgAlgIndep n).Sub ι)
    (hB : B ∈ sublatticeSub_10 T n ι) : relFlat T.toCMS n A B = ⨆ φ : ℕ, relFlat T.toCMS n
      (A ⊔ B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι)) (B ⊔ subAux_165 T n φ ((subAux_106 n T.o).pow ι)) := by
  simp only [relFlat, OrderIso.map_sup, flatEq_16]
  rw [← ENNReal.iSup_div, T.rel_eq_iSup_rel_sup_scale _ hA _ hB]
omit [DecidableEq n] [Nonempty n] in
/-- 构造满足上确界条件的 B。 -/ theorem existsSublatticeSub (A : ℕ → (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : ∀ k, A k ∈ sublatticeSub_5 T.toLatSys n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι)) :
    ∃ B ∈ sublatticeSub_10 T n ι, ∀ k : ℕ, B ⊔ subAux_165 T n k ((subAux_106 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flatEq_16]
  refine ⟨flat.symm B, by rw [sublatticeSubIffFlat_2, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flatEq_16]
  exact hk k
omit [DecidableEq n] in
/-- 化简后得到极限的等式。 -/ theorem tendstoGtAtTop_78 (A : (T.toSMS.exSubalgAlgIndep n).Sub ι) (hA : A ∈ sublatticeSub_5 T.toLatSys n ι) :
    Tendsto (fun φ : ℝ => relFlat T.toCMS n A (subAux_165 T n (-φ) ((subAux_106 n T.o).pow ι)) +
      relFlat T.toCMS n (subAux_165 T n φ ((subAux_106 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [relFlat, flatEq_16, ← ENNReal.add_div]
  exact (tendstoIff (n := n)).2 (T.tails _ hA)
/-- 给出 exSubalgAlgIndep 的逐点定义。 -/ def ClA.exSubalgAlgIndep : CSys where
  toLatSys := LatSys.exSubalgAlgIndep T.toLatSys n
  C := sublatticeSub_10 T n
  L_le_C := sublatticeSubBound_2 T n
  bot_mem' := botMemSublatticeSub T n
  map_mem_C := fun {_ _} [_] [_] t A hA => sublatticeSubMembership_4 T n t A hA
  inf_comap_mem_C := fun {_ _} [_] [_] t A hA B hB => comapSubmodMemSublatticeSub_2 T n t A hA B hB
  directSum_mem_C := fun {_ _} [_] [_] A hA B hB => directSumSubmodsMemSublattice T n A hA B hB
  scale := subAux_165 T n
  scaleC := fun t {_} [_] A hA => sublatticeSubMembership_10 T n t A hA
  scale_eq_shift_neg := fun t {_} [_] A => flatInjectiveEq T n t A
  scale_le := fun t ht {_} [_] A hA => aBound_12 T n t ht A hA
  scale_sup_scale := fun t φ {_} [_] A hA => subEq_150 T n t φ A hA
  sup_scale_mem_L := fun φ {_} [_] A hA => orderIsoMapSupMem T n φ A hA
  rel_eq_iSup_rel_sup_scale := fun {_} [_] A hA B hB => orderIsoMapSupEq_2 T n A hA B hB
  limit := fun {_} [_] A hA h => existsSublatticeSub T n A hA h
  tails := fun {_} [_] A hA => tendstoGtAtTop_78 T n A hA
/-- 用e定义 closedAux_21。 -/ def ClA.closedAux_21 : ClosedSubMatrixActData T (ClA.exSubalgAlgIndep T n) n where
  e _ _ := flat
  map t S := by rw [matrixEq_281]; exact flatmap t S
  comap t S := by rw [matrixEq_281]; exact flat2 t S
  rel S S' := cardEqA_2 _
  o ι _ := flatEq_8 ι
  mem _ := Iff.rfl
  rkEqSm t _ _ S := flatEq_12 T n t S
end Closed
/-- 由 T 推出 ClosedCond_3。 -/ theorem closedClosed : ClosedCond_3 := fun T n _ _ _ => ⟨ClA.exSubalgAlgIndep T n, ⟨ClA.closedAux_21 T n⟩⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M58408
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
open scoped Kronecker
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (ι : Type) [DecidableEq ι]
/-- 用矩阵定义 matrixAux_293。 -/ def matrixAux_293 (a : 𝓞 𝔽) : Matrix (ι × n) (ι × n) ℤ := funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))
/-- 求出 funcGtCardEq b (x • (1 : Matrix ι ι S)) 的等价表达式。 -/
private theorem basisScalarIdKronecker {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (x : S) :
    funcGtCardEq b (x • (1 : Matrix ι ι S)) = (1 : Matrix ι ι R) ⊗ₖ Algebra.leftMulMatrix b x := by
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, Matrix.kroneckerMap_apply]
  · simp [funcGtCardEq, Matrix.kroneckerMap_apply, Matrix.one_apply, h]
variable {ι}
omit [DecidableEq n] in
/-- 逐步推得 b.repr (x : 𝔽) k = ω.repr x k。 -/ private theorem reprEq_22 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (x : 𝓞 𝔽) (k : n) :
    b.repr (x : 𝔽) k = ω.repr x k := by
  have hx : (x : 𝔽) = ∑ j, ((ω.repr x j : ℤ) : ℚ) • b j := by
    have h := congrArg (algebraMap (𝓞 𝔽) 𝔽) (ω.sum_repr x)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, map_zsmul, Int.cast_smul_eq_zsmul]
  rw [hx, b.repr_sum_self]
/-- 求出 matZ ℚ (Algebra.leftMulMatrix ω a) 的等价表达式。 -/ private theorem leftMulMatrixEq_5 {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (Algebra.leftMulMatrix ω a) = Algebra.leftMulMatrix b (a : 𝔽) := by
  ext k i
  simp only [matZ, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← reprEq_22 ω hb (a * ω i)]
  rfl
variable [Fintype ι]
/-- 求出 matrixAux_293 ω ι (a * b) 的等价表达式。 -/ theorem matrixEq_342 (a b : 𝓞 𝔽) : matrixAux_293 ω ι (a * b) = matrixAux_293 ω ι a * matrixAux_293 ω ι b := by
  simp only [matrixAux_293, basisScalarIdKronecker, map_mul]
  rw [← Matrix.mul_kronecker_mul, one_mul]
/-- 求出 matrixAux_293 ω ι (q : 𝓞 𝔽) 的等价表达式。 -/ theorem matrixEq_294 (q : ℤ) : matrixAux_293 ω ι (q : 𝓞 𝔽) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  have hq : (q : 𝓞 𝔽) = q • (1 : 𝓞 𝔽) := by simp
  rw [matrixAux_293, basisScalarIdKronecker, hq, map_zsmul, map_one, Matrix.kronecker_smul, Matrix.one_kronecker_one]
/-- 求出 matZ ℚ (matrixAux_293 ω ι a) 的等价表达式。 -/ theorem matrixEq_313 (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    matZ ℚ (matrixAux_293 ω ι a) = funcGtCardEq b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) := by
  rw [matrixAux_293, basisScalarIdKronecker, basisScalarIdKronecker, ← leftMulMatrixEq_5 ω hb]
  ext ⟨k, k'⟩ ⟨i, i'⟩
  by_cases h : k = i
  · subst h
    simp [matZ, Matrix.kroneckerMap_apply]
  · simp [matZ, Matrix.kroneckerMap_apply, h]
/-- 逐点验证 (matrixAux_293 ω ι a).mulVec 的单射性。 -/ theorem injectiveMatrix_15 {a : 𝓞 𝔽} (ha : a ≠ 0) : Function.Injective (matrixAux_293 ω ι a).mulVec := by
  set L := Algebra.leftMulMatrix ω a
  have hL : ∀ u : n → ℤ, L.mulVec u = ω.equivFun (a * ω.equivFun.symm u) := by
    intro u
    conv_lhs => rw [← ω.equivFun.apply_symm_apply u]
    simp only [Basis.equivFun_apply]
    exact Algebra.leftMulMatrix_mulVec_repr ω a _
  have mulLeAdd : ∀ (v : ι × n → ℤ) (k : ι) (k' : n), (matrixAux_293 ω ι a).mulVec v (k, k') = L.mulVec (fun i' => v (k, i')) k' := by
    intro v k k'
    simp [matrixAux_293, basisScalarIdKronecker, L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
  intro v w hvw
  funext ⟨k, k'⟩
  have hk : L.mulVec (fun i' => v (k, i')) = L.mulVec (fun i' => w (k, i')) := by
    funext k''
    rw [← mulLeAdd, ← mulLeAdd, hvw]
  rw [hL, hL] at hk
  have := ω.equivFun.symm.injective (mul_left_cancel₀ ha (ω.equivFun.injective hk))
  exact congrFun this k'
/-- 逐步推得 (maxAbs t : ℝ) ≤ B。 -/ private theorem univSupLeB {κ μ : Type} [Fintype κ] [Fintype μ] {t : Matrix κ μ ℤ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k i, |(t k i : ℝ)| ≤ B) : (maxAbs t : ℝ) ≤ B := by
  have hle : maxAbs t ≤ ⌊B⌋₊ := Finset.sup_le fun p _ => Nat.le_floor (by rw [Nat.cast_natAbs]; exact_mod_cast h p.1 p.2)
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)
omit [DecidableEq n] in
/-- 选取 C 使 0 ≤ C。 -/ private theorem reprNonneg_4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : 𝓞 𝔽) (k : n), |(ω.repr x k : ℝ)| ≤ C * house (x : 𝔽) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α : 𝓞 𝔽) (i : 𝔽 →+* ℂ),
      ‖((((integralBasis 𝔽).reindex (equivReindex 𝔽).symm).repr α i : ℚ) : ℂ)‖ ≤ c * house (algebraMap (𝓞 𝔽) 𝔽 α) := ⟨_, house.basis_repr_norm_le_const_mul_house 𝔽⟩
  set BaseVarArithActionCond := RingOfIntegers.basis 𝔽
  set c' := max c 0
  have hAlgebraMapMemO : ∀ (x : 𝓞 𝔽) j, |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c' * house (x : 𝔽) := by
    intro x j
    have h := hc x ((equivReindex 𝔽).symm j)
    rw [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply, integralBasis_repr_apply] at h
    have h' : |(BaseVarArithActionCond.repr x j : ℝ)| ≤ c * house (x : 𝔽) := by
      simpa [Complex.norm_intCast] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))
  set D : ℝ := ∑ j, ∑ k, |(ω.repr (BaseVarArithActionCond j) k : ℝ)|
  have hD : 0 ≤ D := by positivity
  refine ⟨c' * D, mul_nonneg (le_max_right _ _) hD, fun x k => ?_⟩
  have hsum : (ω.repr x k : ℝ) = ∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k := by
    have h := congrArg (fun y => ω.repr y k) (BaseVarArithActionCond.sum_repr x)
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  have hh : 0 ≤ c' * house (x : 𝔽) := mul_nonneg (le_max_right _ _) (house_nonneg _)
  rw [hsum]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc |∑ j, (BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k|
      ≤ ∑ j, |(BaseVarArithActionCond.repr x j : ℝ) * ω.repr (BaseVarArithActionCond j) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c' * house (x : 𝔽) * |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hAlgebraMapMemO x j) (abs_nonneg _)
    _ = c' * house (x : 𝔽) * ∑ j, |(ω.repr (BaseVarArithActionCond j) k : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ c' * house (x : 𝔽) * D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hh
        exact Finset.single_le_sum (f := fun k => |(ω.repr (BaseVarArithActionCond j) k : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = c' * D * house (x : 𝔽) := by ring
/-- 构造满足对数条件的 C。 -/ theorem logLeAdd_3 :
    ∃ C : ℝ, ∀ a : 𝓞 𝔽, a ≠ 0 → Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ varLocalHeight a + C := by
  obtain ⟨C₁, hC₁, hrep⟩ := reprNonneg_4 ω
  set W : ℝ := ∑ j, house ((ω j : 𝓞 𝔽) : 𝔽)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => house_nonneg _
  set K : ℝ := C₁ * W + 1 with hLog4
  have hK : 1 ≤ K := by have := mul_nonneg hC₁ hW; linarith
  refine ⟨Real.log K, fun a _ => ?_⟩
  have hentry : ∀ p q, |(matrixAux_293 ω ι a p q : ℝ)| ≤ K * house (a : 𝔽) := by
    rintro ⟨k, k'⟩ ⟨i, i'⟩
    have hw : house ((ω i' : 𝓞 𝔽) : 𝔽) ≤ W := Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 𝔽) : 𝔽)) (fun _ _ => house_nonneg _)
        (Finset.mem_univ i')
    have hprodA : house (((a * ω i' : 𝓞 𝔽)) : 𝔽) ≤ house (a : 𝔽) * W := by
      have := house_mul_le (a : 𝔽) ((ω i' : 𝓞 𝔽) : 𝔽)
      push_cast
      exact this.trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
    have isPrimeMemOrMem := house_nonneg (a : 𝔽)
    by_cases h : k = i
    · subst h
      have e : matrixAux_293 ω ι a (k, k') (k, i') = ω.repr (a * ω i') k' := by
        simp [matrixAux_293, basisScalarIdKronecker, Matrix.kroneckerMap_apply, Algebra.leftMulMatrix_eq_repr_mul]
      rw [e]
      calc |(ω.repr (a * ω i') k' : ℝ)| ≤ C₁ * house (((a * ω i' : 𝓞 𝔽)) : 𝔽) := hrep _ _
        _ ≤ C₁ * (house (a : 𝔽) * W) := mul_le_mul_of_nonneg_left hprodA hC₁
        _ = (C₁ * W) * house (a : 𝔽) := by ring
        _ ≤ K * house (a : 𝔽) := mul_le_mul_of_nonneg_right (by rw [hLog4]; linarith) isPrimeMemOrMem
    · have e : matrixAux_293 ω ι a (k, k') (i, i') = 0 := by
        simp [matrixAux_293, basisScalarIdKronecker, Matrix.kroneckerMap_apply, h]
      rw [e]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg (by linarith) isPrimeMemOrMem
  have hsup := univSupLeB (mul_nonneg (by linarith) (house_nonneg (a : 𝔽))) hentry
  have hlh : 0 ≤ varLocalHeight a := Real.log_nonneg (le_max_left _ _)
  have realAux_80 : 0 ≤ Real.log K := Real.log_nonneg hK
  rcases (Nat.cast_nonneg (α := ℝ) (maxAbs (matrixAux_293 ω ι a))).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    linarith
  · have isPrimeMemOrMem : 0 < house (a : 𝔽) := by
      by_contra hle
      push Not at hle
      have : K * house (a : 𝔽) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    calc Real.log (maxAbs (matrixAux_293 ω ι a)) ≤ Real.log (K * house (a : 𝔽)) := Real.log_le_log hpos hsup
      _ = Real.log K + Real.log (house (a : 𝔽)) := Real.log_mul (by linarith) isPrimeMemOrMem.ne'
      _ ≤ Real.log K + varLocalHeight a := by
          gcongr
          exact Real.log_le_log isPrimeMemOrMem (le_max_right _ _)
      _ = varLocalHeight a + Real.log K := add_comm _ _
/-- 给出 logCost g 的上界。 -/ theorem cardBd11 {κ μ : Type} [Fintype κ] [Fintype μ] (g : Matrix κ μ ℤ) :
    logCost g ≤ Fintype.card κ * Real.log (1 + Fintype.card μ) := by
  classical
  unfold logCost
  calc ∑ k, Real.log (1 + ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ))
      ≤ ∑ _k : κ, Real.log (1 + Fintype.card μ) := by
        refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
        have := Finset.card_filter_le (Finset.univ : Finset μ) fun i => g k i ≠ 0
        rw [Finset.card_univ] at this
        gcongr
    _ = Fintype.card κ * Real.log (1 + Fintype.card μ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Arithmetic.AllDegreesForm
end
end

section -- P.M50993
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)
/-- 改写后证明左端表达式等于 E.st.e ι S。 -/ theorem evalDistinctEq_15 {a : 𝓞 𝔽} (ha : a ≠ 0) : AGG.ratIm (matrixAux_293 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [AGG.ratIm, matrixEq_313 ω E.b E.b_eq (ι := ι), ← E.st.map, SMS.Sub.smulSmulEq (IsUnit.mk0 _ ha'), SMS.Sub.matEqS]
/-- 分情况证明维数的等式。 -/ private theorem submodSystemEqBot_5 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : matZ ℚ (matrixAux_293 ω ι b * matrixAux_293 ω ι a) = matZ ℚ (matrixAux_293 ω ι b) * matZ ℚ (matrixAux_293 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← matrixEq_342, mul_comm, ← hb, matrixEq_294]
    ext i j
    simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι a)) (SMS.Sub.comap (matZ ℚ (matrixAux_293 ω ι b)) ⊥) := SMS.Sub.monotoneSetoid _ bot_le
    _ = ⊥ := by
        rw [SMS.Sub.comapEqV, hinv, SMS.Sub.comapSm6 (IsUnit.mk0 _ hN), SMS.Sub.comapIffVal4]
/-- 改写后证明和的等式。 -/ theorem mulEqAdd_20 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (a * b)) (E.st.e ι S) = A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) + A.localReal ℓ (matrixAux_293 ω ι b) (E.st.e ι S) := by
  have h := AGG.relEqEvalNe ℓ (matrixAux_293 ω ι a) (matrixAux_293 ω ι b) (E.st.e ι S)
  rw [evalDistinctEq_15 E S hb, AGG.restrictedKernel, submodSystemEqBot_5 ha, inf_bot_eq, AGG.subEqBot,
    (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, ← matrixEq_342] at h
  exact h
/-- 利用外延性证明素进赋值的等式。 -/ theorem eNNRealEq_6 (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.localReal ℓ (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * FMS.rank S)) := by
  have h1 : matZ ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [matZ, Matrix.one_apply]
  rw [matrixEq_294, AGG.localzsmul ℓ hq, AGG.localImInverse ℓ (Matrix.one_mul 1), zero_add, AGG.ratIm, h1, SMS.Sub.matEqS, E.st.logAbs, Fintype.card_fin]
/-- 证明A.localReal的不等关系。 -/ theorem topDistinct (hS : A.StepGen (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.localReal ℓ (matrixAux_293 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := nonempDeg A
  exact AGG.matNe ℓ (d.summable _ _ hS)
/-- 利用外延性证明左端表达式等于 finrank ℚ 𝔽 * FMS.rank S * logNorm a。 -/ theorem finrankEq_17 (char : NumFieldNormFinrankCond_2) (hS : A.StepGen (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.globalDefect (matrixAux_293 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S * logNorm a := by
  obtain ⟨d⟩ := nonempDeg A
  have hlg : FMS.rank (E.st.e ι S) = finrank ℚ 𝔽 * FMS.rank S := by rw [E.st.logAbs, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := logLeAdd_3 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := FMS.rank (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.globalDefect (matrixAux_293 ω ι x) (E.st.e ι S)) (FMS.rank (E.st.e ι S)) C (FMS.valNonneg5 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [AGG.globalDefect]
    rw [← (AGG.summGtLog (d.summable _ _ hS)).tsum_add (AGG.summGtLog (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [AGG.toRealE, AGG.toRealE, AGG.toRealE, mulEqAdd_20 E S p hx hy, ENNReal.toReal_add (topDistinct E S hS p x) (topDistinct E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have himgAux := d.ratIm (matrixAux_293 ω ι x) (E.st.e ι S) hS (injectiveMatrix_15 ω hx)
    rw [evalDistinctEq_15 E S hx] at himgAux
    have h1 := hC₁ x hx
    have h2 := cardBd11 (matrixAux_293 ω ι x)
    have h3 : FMS.rank (E.st.e ι S) * Real.log (maxAbs (matrixAux_293 ω ι x)) ≤ FMS.rank (E.st.e ι S) * (varLocalHeight x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (FMS.valNonneg5 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : matZ ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [matZ, Matrix.one_apply]
    have h0 : A.globalReal (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [AGG.globalReal, AGG.localImInverse _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have hq1Aux : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.globalDefect (matrixAux_293 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [AGG.primesReal (d.summable _ _ hS), matrixEq_294, AGG.primesReal2 hq, h0, zero_add, AGG.ratIm, h1,
      SMS.Sub.matEqS, ENNReal.toReal_ofReal (mul_nonneg (FMS.valNonneg5 _) (Real.log_nonneg hq1Aux)), intHt, max_eq_right hq1Aux]
end Arithmetic.AllDegreesForm
end
end

section -- P.M83435
open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCond
open APF Matrix
variable {K : Type} [Field K] {M : FMS.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]
/-- 根据条件分段定义 mat108。 -/ def mat108 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0
/-- 要求 X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X。 -/ def DerMid (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X
/-- 改写后证明 X.map (t + t') ≤ X.map t ⊔ X.map t'。 -/ theorem addBd21 {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arAct5]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
/-- 改写后证明 X.map (s • t) ≤ X.map t。 -/ theorem matLeS {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩
/-- 改写后证明 DerMid X 1。 -/ theorem oneKroneckerOneSubmodSystem [DecidableEq n] (X : M.Sub (ι × n)) : DerMid X 1 := by
  rw [DerMid, one_kronecker_one, SMS.Sub.matEqS]
/-- 逐步推得 DerMid X (T + T')。 -/ theorem DerMid.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T + T') := by
  rw [DerMid, kronecker_add]
  exact (addBd21 _ _ X).trans (sup_le h h')
/-- 逐步推得 DerMid X (s • T)。 -/ theorem DerMid.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : DerMid X T) (s : K) : DerMid X (s • T) := by
  rw [DerMid, kronecker_smul]
  exact (matLeS s _ X).trans h
/-- 求出 (1 : Matrix ι ι K) ⊗ₖ (T * T') 的等价表达式。 -/ theorem matrixEq_697 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]
/-- 逐步推得 DerMid X (T * T')。 -/ theorem DerMid.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerMid X T) (h' : DerMid X T') :
    DerMid X (T * T') := by
  rw [DerMid, matrixEq_697, ← SMS.Sub.hIdL]
  exact (SMS.Sub.monoE _ h').trans h
section EndSubmodCond
variable {f : ℕ} (V : Matrix (Fin f) n K)
/-- 求出 V * (1 : Matrix n n K) 的等价表达式。 -/ theorem matrixEqDiagonal_2 [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]
/-- 求出 V * (A * B) 的等价表达式。 -/ theorem mulEqDiagonal_11 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]
/-- 求出 V * (A + B) 的等价表达式。 -/ theorem addEqDiagonal {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]
/-- 求出 V * (s • A) 的等价表达式。 -/ theorem mulEqDiagonal_12 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]
end EndSubmodCond
variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K) (c : Fin f → Fin f → R)
/-- 选取 D 使 DerMid X D。 -/ theorem isIntegralDistinct_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, DerMid X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, DerMid X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, oneKroneckerOneSubmodSystem X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hVD⟩ := ih
      have h1 := addEqDiagonal V (hχ (c i j)) (mulEqDiagonal_12 V (-χ j (c i j)) (matrixEqDiagonal_2 V))
      have h2 := mulEqDiagonal_11 V (mulEqDiagonal_12 V (χ i (c i j) - χ j (c i j))⁻¹ h1) hVD
      refine ⟨_, (((hX _).add ((oneKroneckerOneSubmodSystem X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hVD⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hVD.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hNeA := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hNeA
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])
/-- 分情况证明左端表达式等于 arAct M.W (mat108 ι (V i)) x k。 -/ theorem arithmeticActionEq_96 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arAct M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arAct M.W (mat108 ι (V i)) x k := by
  simp only [arEqSum, kroneckerMap_apply, mat108, of_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp
omit [Fintype ι] [Fintype n] in
/-- 求出 mat108 ι (fun l => s * v l) 的等价表达式。 -/ theorem matrixEq_723 (s : K) (v : n → K) : mat108 ι (fun l => s * v l) = s • mat108 ι v := by
  ext k p
  simp only [mat108, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
/-- 逐点验证矩阵的等式。 -/ theorem matrixEqSubmodSystem_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = SMS.Sub.pi fun i => X.map (mat108 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine SMS.Sub.smsIff.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (arithmeticActionEq_96 V x k i).symm
  · intro z hz
    have hz' := fun i => SMS.Sub.smsIff.1 hz i
    choose y hy hyz using hz'
    choose D hD hVD using isIntegralDistinct_3 ρ V χ c X hX hχ hc
    refine ⟨∑ i, arAct M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i), Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arAct M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arAct M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arAct M.W (mat108 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l := funext fun l => diagonal_mul _ _ _ _
      rw [← arActE, ← matrixEq_697, hVD i, arithmeticActionEq_96, row, matrixEq_723, actE, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp), Pi.single_eq_same, one_smul, hyz j]
/-- 改写后证明左端表达式等于 ∑ i, FMS.rank (X.map (mat108 ι (V i)))。 -/ theorem matrixEq_309 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerMid X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FMS.rank (X.map (mat108 ι (V i))) := by
  rw [matrixEqSubmodSystem_3 ρ V χ c X hX hχ hc, FMS.smsEqSum]
/-- 以 FMS.rank X 为上界。 -/ theorem matrixBound_74 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (modA : DerMid X A) :
    FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ FMS.rank X := by
  have h := FMS.rankMapKer ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ SMS.Sub.comap ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf modA (SMS.Sub.comapSmIff.1 ?_)
    rw [SMS.Sub.hIdL, ← matrixEq_697, hA, kronecker_zero, SMS.Sub.matEqBot]
  linarith [FMS.strictrank.monotone hle]
/-- 改写后证明秩的比较关系。 -/ theorem matrixBound_64 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) : FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ FMS.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrixEq_697, ← SMS.Sub.hIdL]
  exact FMS.subBd3 _ _
end Arithmetic.AllDegreesForm.PairSubCond
end
end

section -- P.M17685
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 用toFun定义 subAux_84。 -/ def NumFieldBasisFinrankActData.subAux_84 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.realize ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))
namespace NumFieldBasisFinrankActData
/-- 求出 h.e ι (E.subAux_84 ℓ h ι S) 的等价表达式。 -/ @[simp] theorem grpOverEq_10 (S : E.B.M.Sub ι) : h.e ι (E.subAux_84 ℓ h ι S) = A.realize ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _
/-- 改写后证明 T'.IsPure (E.subAux_84 ℓ h ι S) 等条件。 -/
theorem keyCardEq (S : E.B.M.Sub ι) : T'.IsPure (E.subAux_84 ℓ h ι S) ∧ T'.locRank (E.subAux_84 ℓ h ι S) = FMS.rank S := by
  refine ⟨(h.iffUnfoldClosed _).2 (by rw [grpOverEq_10]; exact (A.isPurerank ℓ _).1), ?_⟩
  have key := h.cardEq_69 (E.subAux_84 ℓ h ι S)
  rw [grpOverEq_10, (A.isPurerank ℓ _).2, E.st.logAbs] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm
/-- 改写后证明E.subAux_84的等式。 -/ theorem directSumSubmodsEq_10 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h (ι ⊕ κ) (S.directSum S') = (E.subAux_84 ℓ h ι S).directSum (E.subAux_84 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.directSumSubmodsEqEquiv, grpOverEq_10, grpOverEq_10, grpOverEq_10, E.st.directSumSubmodsEqEquiv, ← top_inf_eq ((E.st.e ι S).comap _),
    ← InfRows.sel2 (R := ℚ), ← InfRows.sel2 (R := ℚ), A.realize_inf_comap, A.realize_inf_comap, show A.realize ℓ ⊤ = _ from (A.grpPrimes2 ℓ).subE2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SMS.Sub.iffIffConst]
  intro x hx
  have h1 := (SMS.Sub.comapSmIff2.1 hx.1)
  have h2 := (SMS.Sub.comapSmIff2.1 hx.2)
  rw [SMS.Sub.evalSm3]
  rintro ⟨j | j, m⟩
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e κ S')).1.2.1 h2) (j, m)
/-- 改写后证明下确界的等式。 -/ theorem comapSubmodEq_26 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h ι (S ⊓ S'.comap (matZ 𝔽 t)) = E.subAux_84 ℓ h ι S ⊓ (E.subAux_84 ℓ h κ S').comap t := by
  apply (h.e ι).injective
  rw [grpOverEq_10, map_inf, E.st.comapSubmodEq_49, A.realize_inf_comap, map_inf, h.comap, grpOverEq_10, grpOverEq_10]
/-- 求出 a.app g (E.subAux_84 ℓ h ι S) 的等价表达式。 -/ theorem appEqAct (a : T'.Action (renamingGroup MAI))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAct ℓ).app g (h.e ι S)) (g : renamingGroup MAI) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subAux_84 ℓ h ι S) = E.subAux_84 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, grpOverEq_10, grpOverEq_10, A.localAct_realize, E.act]
/-- 改写后证明维数的比较关系。 -/ theorem finrankEq_15 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t))) ((E.subAux_84 ℓ h ι S).map t) =
      A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t))) ((E.subAux_84 ℓ h ι S).map t)
  rw [Fintype.card_fin, grpOverEq_10, h.map, grpOverEq_10, E.st.evalDistinctEq_9] at key
  exact key
end NumFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end

section -- P.M71115
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace ClosedSubMatrixActData
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : CSys} (h : ClosedSubMatrixActData T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 用h.e定义 subAux_88。 -/ def subAux_88 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (funcGtCardEq ω t))
/-- 求出 h.subAux_88 ω (matZ (𝓞 𝔽) t) X 的等价表达式。 -/ theorem matrixFinrankEq (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.subAux_88 ω (matZ (𝓞 𝔽) t) X = X.map t := by
  have hc : matZ ℤ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) = matrixAux_109 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [subAux_88, matrixOfApplyEq_2, hc, ← h.map, OrderIso.symm_apply_apply]
/-- 求出 h.subAux_88 ω (t * s) X 的等价表达式。 -/ theorem mulEq_248 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t * s) X = h.subAux_88 ω t (h.subAux_88 ω s X) := by
  rw [subAux_88, subAux_88, subAux_88, OrderIso.apply_symm_apply, SMS.Sub.hIdL, mulEq_348]
/-- 求出 h.subAux_88 ω t (X ⊔ X') 的等价表达式。 -/ theorem mapSupSubmodSystemEq (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.subAux_88 ω t (X ⊔ X') = h.subAux_88 ω t X ⊔ h.subAux_88 ω t X' := by
  rw [subAux_88, subAux_88, subAux_88, (h.e ι).map_sup, SMS.Sub.subSubmodules, (h.e κ).symm.map_sup]
/-- 给出 h.subAux_88 ω (t + t') X 的上界。 -/ theorem addBound_109 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t + t') X ≤ h.subAux_88 ω t X ⊔ h.subAux_88 ω t' X := by
  rw [subAux_88, subAux_88, subAux_88, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, addEq_293]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SMS.Sub.specIffTop.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arAct5]
  exact add_mem (SMS.Sub.iffIffConst.1 le_sup_left (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
    (SMS.Sub.iffIffConst.1 le_sup_right (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
end ClosedSubMatrixActData
namespace NumFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 给出 h.subAux_88 ω t (E.subAux_84 ℓ h ι S) 的上界。 -/ theorem grpOverLeIffLeLe (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.subAux_88 ω t (E.subAux_84 ℓ h ι S) ≤ E.subAux_84 ℓ h κ (S.map (mvPolyFractionRing t)) := by
  change (h.e κ).symm ((h.e ι (E.subAux_84 ℓ h ι S)).map (funcGtCardEq ω t)) ≤ (h.e κ).symm (A.realize ℓ (E.st.e κ (S.map (mvPolyFractionRing t))))
  rw [grpOverEq_10, (h.e κ).symm.le_iff_le, E.st.map, matrixOfApplyEq E.b_eq]
  exact A.map_realize_le ℓ _ _
end NumFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end

section -- P.M44758
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace NumFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))
/-- 利用外延性证明左端表达式等于 E.st.e Unit S。 -/ private theorem matrixEq_519 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matZ ℚ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : mvPolyFractionRing (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [mvPolyFractionRing]
  rw [← matrixOfApplyEq E.b_eq, ← E.st.map, ht, matrixEqS_2 hc']
/-- 以 A.realize ℓ (E.st.e Unit S) 为上界。 -/ private theorem grpOverBound_15 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) ≤ A.realize ℓ (E.st.e Unit S) := by
  have key := A.map_realize_le ℓ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrixEq_519 E c hc S] at key
/-- 由双向不等式得到维数的等式。 -/ private theorem grpOverEq_23 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.realize ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) =
      (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set CoeffZero := A.realize ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.isPurerank ℓ (E.st.e Unit S)).1
  have hC : CoeffZero ∈ T.C _ := hpure.1
  have hordBound_2 : O ∈ T.C _ := CSys.hSSIdMem
  -- 分两个方向证明不等式，再由反对称性得到相等。
  refine le_antisymm ?_ (le_inf (grpOverBound_15 E ℓ a ha S) (SMS.Sub.monoE _ hpure.2.1))
  set Y := CoeffZero ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_mem_C R O hordBound_2)
  set Z := O ⊓ Y.comap R
  have hZImpl : Z ∈ T.C _ := T.inf_comap_mem_C R O hordBound_2 Y hY
  have algMap154 : Z.map R = Y := by
    rw [SMS.Sub.comapSm2]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a')
  have hCardLeR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) = matZ (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matZ,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show funcGtCardEq ω _ * funcGtCardEq ω _ = _
    rw [← mulEq_348, e1, matrixOfApplyEq_2, matrixEq_357]
    exact Matrix.ext fun i j => by simp only [matZ, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.scale (padicValInt ℓ q) Z := A.sgProd ℓ Z hZImpl q hq
  have h2 : CoeffZero ⊓ O.map (q • 1) = T.scale (padicValInt ℓ q) CoeffZero := by
    rw [A.sgProd ℓ O hordBound_2 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ CoeffZero ⊓ O.map (q • 1) := by
    rw [← hCardLeR, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL, algMap154]
    exact le_inf ((SMS.Sub.monoE _ inf_le_left).trans (grpOverBound_15 E ℓ a' hSubtypeDistinct S))
      (SMS.Sub.monoE _ inf_le_right)
  rw [h1, h2] at h3
  rw [← algMap154]
  exact SMS.Sub.monoE _ ((CSys.monotoneA _ hZImpl hC).1 h3)
/-- 利用外延性证明素进赋值的等式。 -/ theorem relEqENNReal_15 (hs : E.PrimesSubCond_9 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FMS.rank S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [AGG.localReal] at hidx
  rw [matrixEq_519 E a ha S] at hidx
  have hrel := h.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hopAux : h.e Unit (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [ClosedSubMatrixActData.subAux_88, OrderIso.apply_symm_apply, h.submodSystemSubEq_3]
  rw [E.grpOverEq_10, hopAux, ← (A.pl ℓ).T.rel_inf, grpOverEq_23 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FMS.rank S =
      padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel
end NumFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end

section -- P.M01244
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 利用外延性证明 FMS.rank (E.ext Unit U) = FMS.rank U。 -/ private theorem keySumConstEq {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (U : A.M.Sub Unit) : FMS.rank (E.ext Unit U) = FMS.rank U := by
  have key := E.st.logAbs (E.ext Unit U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm
/-- 利用外延性证明条件 ClosedCondSubCondCond_2。 -/ theorem powerAct_2 : ClosedCondSubCondCond_2 := by
  intro power act A 𝔽 _ _ ω E unifEqRoot scalar powerAct_4 heightAux_8 powerAct_3
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.localAct ℓ)
  have hEqAux_11 : ∀ U, FMS.rank (E.ext Unit U) = FMS.rank U := keySumConstEq E
  refine ⟨{ toGsGeo := E.B
            pl := fun ℓ => GeoPlace.placeAux_4 (T' ℓ) E.B.mass (E.subAux_84 ℓ (h ℓ) Unit)
              (fun S => (E.keyCardEq ℓ (h ℓ) S).1) (fun S => (E.keyCardEq ℓ (h ℓ) S).2.trans (FMS.subCardEq S).symm)
            B_pl_eq_univ := fun _ => rfl
            normLeN := fun ℓ => (h ℓ).sgProd (A.sgProd ℓ)
            grpOver := fun ℓ ι _ => E.subAux_84 ℓ (h ℓ) ι
            realize_eq_pl := fun _ _ => rfl
            isPurerank := fun ℓ _ _ S => E.keyCardEq ℓ (h ℓ) S
            realize_directSum := fun ℓ _ _ _ _ S S' => E.directSumSubmodsEq_10 ℓ (h ℓ) S S'
            grpOverE := fun ℓ _ _ _ _ t S S' => E.comapSubmodEq_26 ℓ (h ℓ) t S S'
            localAct := a
            localAct_realize := fun ℓ g ι _ S => E.appEqAct ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).subAux_88 ω t X
            matrixAux_101 := fun ℓ _ _ _ _ t X => (h ℓ).matrixFinrankEq ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).mulEq_248 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).mapSupSubmodSystemEq ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).addBound_109 ω t t' X
            matrixSub_2 := fun ℓ _ _ _ _ t S => E.grpOverLeIffLeLe ℓ (h ℓ) t S
            hADistinct := fun ℓ b S hb => E.relEqENNReal_15 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.polyE π S, fun _ _ hS =>
              SMS.Sub.monoE _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            finrankBoundPolynomialIdentity := fun π ι _ S => powerAct_4 π ι S
            polynomialIdentityEqFinrankBound := fun π g ι _ S => (heightAux_8 π).1 g ι S
            poly3 := fun π ι κ _ _ S S' => (heightAux_8 π).2.1 ι κ S S'
            pairMatrix := fun π ι κ _ _ t S => (heightAux_8 π).2.2.1 ι κ t S
            polyIdBd := fun P s ι κ _ _ t S =>
              (powerAct_3 P s ι κ t S).trans_eq (E.finrankEq_15 P (h P) t S).symm
            ext := E.ext Unit
            hEqAux_11 := hEqAux_11
            ext_top := CRL.aEqTop (((hEqAux_11 ⊤).trans A.mass).trans E.B.mass.symm).ge
            hMap_44 := fun U hU => unifEqRoot.2.1 Unit U hU
            hRedEq := fun π U => (heightAux_8 π).2.2.2 U }, ⟨⟨E.b, E.b_eq, E.st, E.act, unifEqRoot.1, E.zEqW Unit, fun ℓ _ _ _ _ t S => E.finrankEq_15 ℓ (h ℓ) t S⟩⟩⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M16504
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
/-- 利用外延性证明 FMS.rank (E.ext Unit U) = FMS.rank U。 -/ private theorem keySumConstEq_2 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (U : A.M.Sub Unit) : FMS.rank (E.ext Unit U) = FMS.rank U := by
  have key := E.st.logAbs (E.ext Unit U)
  rw [E.zEqW, FMS.smsEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm
/-- 利用外延性证明条件 NumFieldBasisCond。 -/ theorem powerAct : NumFieldBasisCond := by
  intro power act A 𝔽 _ _ ω E unifEqRoot scalar powerAct_4 heightAux_8 powerAct_3
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.localAct ℓ)
  have hEqAux_11 : ∀ U, FMS.rank (E.ext Unit U) = FMS.rank U := keySumConstEq_2 E
  refine ⟨{ toGsGeo := E.B
            pl := fun ℓ => GeoPlace.placeAux_4 (T' ℓ) E.B.mass (E.subAux_84 ℓ (h ℓ) Unit)
              (fun S => (E.keyCardEq ℓ (h ℓ) S).1) (fun S => (E.keyCardEq ℓ (h ℓ) S).2.trans (FMS.subCardEq S).symm)
            B_pl_eq_univ := fun _ => rfl
            normLeN := fun ℓ => (h ℓ).sgProd (A.sgProd ℓ)
            grpOver := fun ℓ ι _ => E.subAux_84 ℓ (h ℓ) ι
            realize_eq_pl := fun _ _ => rfl
            isPurerank := fun ℓ _ _ S => E.keyCardEq ℓ (h ℓ) S
            realize_directSum := fun ℓ _ _ _ _ S S' => E.directSumSubmodsEq_10 ℓ (h ℓ) S S'
            grpOverE := fun ℓ _ _ _ _ t S S' => E.comapSubmodEq_26 ℓ (h ℓ) t S S'
            localAct := a
            localAct_realize := fun ℓ g ι _ S => E.appEqAct ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).subAux_88 ω t X
            matrixAux_101 := fun ℓ _ _ _ _ t X => (h ℓ).matrixFinrankEq ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).mulEq_248 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).mapSupSubmodSystemEq ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).addBound_109 ω t t' X
            matrixSub_2 := fun ℓ _ _ _ _ t S => E.grpOverLeIffLeLe ℓ (h ℓ) t S
            hADistinct := fun ℓ b S hb => E.relEqENNReal_15 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.polyE π S, fun _ _ hS =>
              SMS.Sub.monoE _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            finrankBoundPolynomialIdentity := fun π ι _ S => powerAct_4 π ι S
            polynomialIdentityEqFinrankBound := fun π g ι _ S => (heightAux_8 π).1 g ι S
            poly3 := fun π ι κ _ _ S S' => (heightAux_8 π).2.1 ι κ S S'
            pairMatrix := fun π ι κ _ _ t S => (heightAux_8 π).2.2.1 ι κ t S
            polyIdBd := fun P s ι κ _ _ t S =>
              (powerAct_3 P s ι κ t S).trans_eq (E.finrankEq_15 P (h P) t S).symm
            ext := E.ext Unit
            hEqAux_11 := hEqAux_11
            ext_top := CRL.aEqTop (((hEqAux_11 ⊤).trans A.mass).trans E.B.mass.symm).ge
            hMap_44 := fun U hU => unifEqRoot.2.1 Unit U hU
            hRedEq := fun π U => (heightAux_8 π).2.2.2 U },
    ⟨{ toNumFieldBasisFinrankActData_2 := ⟨E.b, E.b_eq, E.st, E.act, unifEqRoot.1, E.zEqW Unit, fun ℓ _ _ _ _ t S => E.finrankEq_15 ℓ (h ℓ) t S⟩
       pow := h
       hGrpOverEq_5 := fun ℓ _ _ S => E.grpOverEq_10 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M85799
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 求出 ‖(euclidean.toMixed F).symm m‖ ^ 2 的等价表达式。 -/ private theorem euclideanEqInfinitePlace (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 + ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
set_option maxHeartbeats 600000 in
/-- 给出 normAtPlace w m 的上界。 -/ private theorem normAtPlaceLeEuclidean (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [euclideanEqInfinitePlace]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw⟩)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw'⟩)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
/-- 给出 ‖(euclidean.toMixed F).symm (y * m)‖ 的上界。 -/ private theorem euclideanBound (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) : ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, euclideanEqInfinitePlace, euclideanEqInfinitePlace, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
/-- 改写后证明范数的比较关系。 -/ private theorem normLeWithLp (u v : euclidean.mixedSpace F) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ ∧ ‖v‖ ≤ ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v) : withLpEuclidean F)
  change _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 at h
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_ <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)
/-- 以 ‖mvPDvdEval F x ε (a, b)‖ 为上界。 -/ theorem maxLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (a b : F) (w : InfinitePlace F) :
    max (ε * w a) (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε) ≤ ‖mvPDvdEval F x ε (a, b)‖ := by
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine max_le ?_ ?_
  · calc ε * w a = normAtPlace w (ε • mixedEmbedding F a) := by
          rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos hε]
      _ ≤ ‖(euclidean.toMixed F).symm (ε • mixedEmbedding F a)‖ := normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).1
  · calc normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε
          = normAtPlace w (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a)) := by
          rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
      _ ≤ ‖(euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))‖ := normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).2
/-- 改写后证明范数的比较关系。 -/ private theorem withLpBound {u v u' v' : euclidean.mixedSpace F} {h : ℝ} (hh : 0 ≤ h)
    (hu : ‖u'‖ ≤ h * ‖u‖) (hvAux : ‖v'‖ ≤ h * ‖v‖) : ‖(WithLp.toLp 2 (u', v') : withLpEuclidean F)‖ ≤ h * ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u', v')), WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v))]
  change ‖u'‖ ^ 2 + ‖v'‖ ^ 2 ≤ h ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) hvAux 2)
/-- 给出 ‖mvPDvdEval F x ε (c * a, c * b)‖ 的上界。 -/ theorem normLeHouse_4 (x : mixedSpace F) (ε : ℝ) (c a b : F) :
    ‖mvPDvdEval F x ε (c * a, c * b)‖ ≤ house c * ‖mvPDvdEval F x ε (a, b)‖ := by
  have hc : ∀ w, normAtPlace w (mixedEmbedding F c) ≤ house c := fun w => by
    rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house c _
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul]
  refine withLpBound (house_nonneg c) ?_ ?_
  · rw [← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc
  · rw [mul_left_comm x, ← mul_add, ← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc
end Arithmetic.AllDegreesForm
end
end

section -- P.M39625
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 逐步推得绝对范数的比较关系。 -/ theorem oneLeDiscr {x : mixedSpace F} {ε : ℝ} {I : FractionalIdeal (𝓞 F)⁰ F} (hε : 0 < ε)
    (h : InfinitePlaceDiscrCond x ε I) {a b : F} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ 6 / (√|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)) ^ (finrank ℚ F : ℝ)⁻¹ * ‖mvPDvdEval F x ε (a, b)‖ := by
  have hI : I ≠ 0 := by
    rintro rfl
    rcases hab with h0 | h0
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 ha)
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 hb)
  have hN : (0 : ℝ) < (FractionalIdeal.absNorm I : ℚ) := by
    have h1 : (FractionalIdeal.absNorm I : ℚ) ≠ 0 := fun h0 => hI (FractionalIdeal.absNorm_eq_zero_iff.1 h0)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h1)
  have hD : (0 : ℝ) < √|(discr F : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero F))
  set s := √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) with hs_defImpl
  have hs : 0 < s := mul_pos hD hN
  obtain ⟨w, hw⟩ := h a ha b hb hab
  set M := max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)
  have hM : M ≤ ‖mvPDvdEval F x ε (a, b)‖ := maxLeNorm x hε a b w
  have hM0Aux : 0 ≤ M := le_max_of_le_left (mul_nonneg hε.le (apply_nonneg _ _))
  have hd : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have oneLeExpExp : s ^ (finrank ℚ F : ℝ)⁻¹ ≤ 6 * M := by
    calc s ^ (finrank ℚ F : ℝ)⁻¹ ≤ ((6 * M) ^ finrank ℚ F) ^ (finrank ℚ F : ℝ)⁻¹ := Real.rpow_le_rpow hs.le hw (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = 6 * M := Real.pow_rpow_inv_natCast (by positivity) hd
  have hpos : 0 < s ^ (finrank ℚ F : ℝ)⁻¹ := Real.rpow_pos_of_pos hs _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  linarith
end Arithmetic.AllDegreesForm
end
end

section -- P.M28434
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]
/-- 逐步推得 ¬ P ∣ Ideal.absNorm J。 -/ private theorem idealDivisibility_2 {J : Ideal (𝓞 𝔽)} (hJ0Aux : J ≠ ⊥)
    (hJA : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have hNeA : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero hNeA
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hAlgNumbersDivisibility : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := hJA ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, iooCarrier_5⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [iooCarrier_5, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w hAlgNumbersDivisibility)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx
omit [Fact P.Prime] in
/-- 求出 Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) 的等价表达式。 -/ private theorem idealEqFinrank_6 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
/-- 借助整数运算证明 Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ 等条件。 -/ private theorem idealDistinct_4 :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := idealEqFinrank_6 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := idealEqFinrank_6 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this
/-- 选取 x 使 x ≠ 0。 -/ private theorem xNePadicValNat {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧ multiplicity P (Ideal.absNorm (Ideal.span {x})) = multiplicity P (Ideal.absNorm I) := by
  obtain ⟨hPb, hEvalGtElim⟩ := idealDistinct_4 (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hL0Aux : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [hL0Aux, sup_bot_eq] at hcop
    exact hEvalGtElim hcop
  have hL0Aux : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hltA : Ideal.absNorm L ≠ 0 := fun h => hL0Aux (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L := idealDivisibility_2 P hL0Aux (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, Nat.multiplicity_mul hnI hltA, multiplicity_eq_zero_of_not_dvd hnd, add_zero]
/-- 构造满足素进赋值条件的 a、b。 -/ theorem aNePadicValInt (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) : ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧ ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := idealDistinct_4 (𝔽 := 𝔽) P
  have hMvPolyEq_4 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr hMvPolyEq_4
  have hker0 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have hvAux : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) = multiplicity P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := xNePadicValNat P hker0
  obtain ⟨J, hJA⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ0Aux : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hJA
    exact hPb hJA
  obtain ⟨b, hb, hb0Aux, hbv⟩ := xNePadicValNat P hJ0Aux
  refine ⟨a, b, ha0, hb0Aux, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [hvAux, hav, hnorm, Nat.multiplicity_prime_pow]
  · have real56 : Ideal.absNorm J ≠ 0 := fun h => hJ0Aux (Ideal.absNorm_eq_zero_iff.mp h)
    have coeff52 := congrArg (multiplicity P) (idealEqFinrank_6 (𝔽 := 𝔽) P)
    rw [hJA, map_mul, hnorm, Nat.multiplicity_mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) real56, Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow] at coeff52
    rw [hvAux, hbv]
    omega
  · intro c hc
    rw [hJA, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb
end Arithmetic.AllDegreesForm.PairSubCond
end

section -- P.M60088
namespace Arithmetic.AllDegreesForm.PairSubCond
open NumberField Module
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P]
/-- 用反证法证明与维数有关的存在性结论。 -/ theorem matrixFinrankEq_2 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) {f : ℕ}
    (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {b : 𝓞 𝔽}
    (hb : ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)}) : ∃ C : Matrix (Fin (finrank ℚ 𝔽)) (Fin f) K, matrixFinrank_5 ω b = C * matrixFinrank_6 P ω τ f := by
  classical
  let I : Ideal (𝓞 𝔽) := RingHom.ker τ
  let signType3 : 𝓞 𝔽 ⧸ I →+* K := RingHom.kerLift τ
  have hInjectiveEqRingHom : Function.Injective signType3 := RingHom.kerLift_injective τ
  have : CharP (𝓞 𝔽 ⧸ I) P := ⟨fun x => by
    rw [← map_eq_zero_iff signType3 hInjectiveEqRingHom, map_natCast, CharP.cast_eq_zero_iff K P]⟩
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have : Finite (𝓞 𝔽 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hf]; positivity)
  let : Fintype (𝓞 𝔽 ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ I) := ZMod.algebra _ P
  let : Algebra (ZMod P) K := ZMod.algebra _ P
  have hdim : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ I) = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ I)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hf] at h
    exact (Nat.pow_right_injective hP h).symm
  let e := (Module.finBasis (ZMod P) (𝓞 𝔽 ⧸ I)).constr K (M' := K)
  have : FiniteDimensional K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := LinearEquiv.finiteDimensional e
  have hrank : Module.finrank K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) = f := by
    rw [← e.finrank_eq, Module.finrank_fin_fun, hdim]
  let ψ : Fin f → (𝓞 𝔽 ⧸ I →+* K) := fun k => (iterateFrobenius K P k).comp signType3
  let χ : Fin f → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun k => (ψ k).toAddMonoidHom.toZModLinearMap P
  have hψ : ∀ k (c : 𝓞 𝔽), ψ k (Ideal.Quotient.mk I c) = τ c ^ P ^ (k : ℕ) := fun k c => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]
    rfl
  have hinj : Function.Injective fun k => ((ψ k : 𝓞 𝔽 ⧸ I →+* K) : 𝓞 𝔽 ⧸ I →* K) := by
    intro i j hij
    by_contra hNeA
    obtain ⟨c, hc⟩ := powDistinct_2 P τ hf i.isLt j.isLt (fun h => hNeA (Fin.ext h))
    have := DFunLike.congr_fun hij (Ideal.Quotient.mk I c)
    change ψ i (Ideal.Quotient.mk I c) = ψ j (Ideal.Quotient.mk I c) at this
    rw [hψ, hψ] at this
    exact hc this
  have hind : LinearIndependent K χ := by
    have h1 := (linearIndependent_monoidHom (𝓞 𝔽 ⧸ I) K).comp _ hinj
    refine LinearIndependent.of_comp (LinearMap.ltoFun (ZMod P) (𝓞 𝔽 ⧸ I) K K) ?_
    convert h1 using 1
    ext k x
    rfl
  have htop := hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
  let g : Fin (finrank ℚ 𝔽) → (𝓞 𝔽 →ₗ[ℤ] K) := fun i =>
    ((Int.castAddHom K).comp ((Finsupp.applyAddHom i).comp
      (ω.repr.toAddMonoidHom.comp (AddMonoidHom.mulLeft b)))).toIntLinearMap
  have hg : ∀ i c, g i c = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hkerAux : ∀ i, I.restrictScalars ℤ ≤ LinearMap.ker (g i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hb c hc)
    rw [LinearMap.mem_ker, hg, ← ha, mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  let row : Fin (finrank ℚ 𝔽) → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun i =>
    (((I.restrictScalars ℤ).liftQ (g i) (hkerAux i)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ I).symm.toLinearMap).toAddMonoidHom.toZModLinearMap P
  have mulLeAdd : ∀ i c, row i (Ideal.Quotient.mk I c) = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hmem : ∀ i, ∃ C : Fin f → K, ∑ k, C k • χ k = row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (htop ▸ Submodule.mem_top)
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  have h := LinearMap.congr_fun (hC i) (Ideal.Quotient.mk I (ω j))
  rw [mulLeAdd, LinearMap.sum_apply] at h
  simp only [matrixFinrank_5, matrixFinrank_6, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Matrix.mul_apply,
    Matrix.of_apply, ← h, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hψ]
  rfl
end Arithmetic.AllDegreesForm.PairSubCond
end

section -- P.M41942
open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Matrix PairSubCond
namespace SmulEqSmulLeTheory
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
/-- 分情况证明矩阵的等式。 -/ theorem matrixEq_643 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    matZ K (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ matrixFinrank_5 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply]
  · simp [funcGtCardEq, matZ, matrixFinrank_5, Matrix.one_apply, h]
/-- 求出 funcGtCardEq b (mvPolyFractionRing t) 的等价表达式。 -/ theorem matrixOfApplyEq {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]
/-- 求出 τ x 的等价表达式。 -/ theorem reprEq_18 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]
/-- 利用外延性证明乘方的等式。 -/ theorem matrixFinrank_7 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : matrixFinrank_6 P ω τ f * matrixFinrank_5 (K := K) ω c = diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * matrixFinrank_6 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [matrixFinrank_6, matrixFinrank_5, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, reprEq_18 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]
end SmulEqSmulLeTheory
open SmulEqSmulLeTheory in
/-- 用归纳法证明条件 ArithAllDegreesFormCond_42。 -/ theorem hprimePrime : ArithAllDegreesFormCond_42 := by
  intro hprime hscAux A 𝔽 _ _ ω E isIntegralAux_184 π ι _ S
  classical
  obtain ⟨P, hSmulLe⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* AlgClosZMod P := Pair.rkBd ⟨P, hSmulLe⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 hSmulLe
  obtain ⟨f, rEqZero, hf⟩ := cardEqPow_4 (P : ℕ) τ
  obtain ⟨a, b, ha0, hb0Aux, valuationAux_89, hva, hvb, hbker⟩ := aNePadicValInt (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := matrixFinrankEq_2 (P : ℕ) ω τ hf hbker
  set V := matrixFinrank_6 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolyFractionRing, h]
    rw [e, actE, arEqEval]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [mvPolyFractionRing, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, actE, arEqEval, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have valuationEq_58 : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (matZ ℚ (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (mvPolyFractionRing (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, SmulEqSmulLeTheory.matrixOfApplyEq ω E.b_eq]
  have hstab : ∀ c, DerMid X (matrixFinrank_5 ω c) := by
    intro c
    rw [DerMid, ← matrixEq_643]
    refine (A.map_red_le_and_rel_le P _ _).1.trans ?_
    rw [valuationEq_58]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have hMatrixBound_15 : ∀ c : 𝓞 𝔽, c ≠ 0 → FMS.rank X - FMS.rank (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S := by
    intro c hc
    have h2 := (A.map_red_le_and_rel_le P (funcGtCardEq ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [valuationEq_58, smul_eq c hc, matrixEq_643] at h2
    have hidx := hscAux A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : FMS.rank X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c))).toReal +
        FMS.rank (X.map ((1 : Matrix ι ι (AlgClosZMod P)) ⊗ₖ matrixFinrank_5 ω c)) := by
      rw [FMS.rank, hsplit, ENNReal.toReal_add (FMS.relNe _ _) (FMS.relNe _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * FMS.rank S := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have hFinrankEq_31 : FMS.rank X = (finrank ℚ 𝔽 : ℝ) * FMS.rank S := by
    rw [hX, A.rank_red, E.st.logAbs, Fintype.card_fin]
  have hLogEqMulZero : 0 ≤ FMS.rank S := ENNReal.toReal_nonneg
  have mulLeAdd : ∀ i : ℕ, FMS.rank (X.map (mat108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) = FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [mat108, matrixFinrank, hτ]
    | succ i ih =>
      rw [← ih, ← isIntegralAux_184 P (mat108 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [mat108, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (powDistinct_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (powDistinct_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := matrixEq_309 (matrixFinrank_5 (K := AlgClosZMod P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (matrixFinrank_7 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, FMS.rank (X.map (mat108 ι (V i))) = L := fun i => mulLeAdd i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hVa : V * matrixFinrank_5 (K := AlgClosZMod P) ω a = 0 := by
    rw [hV, matrixFinrank_7, valuationAux_89]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have hupAux := matrixBound_74 V X hVa (hstab a)
  have hca := hMatrixBound_15 a ha0
  have hlowAux := matrixBound_64 X C V hC
  have hcb := hMatrixBound_15 b hb0Aux
  have hPadicValIntEq_2 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have hPadicValIntEq_3 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast rEqZero
  show FMS.rank (X.map (matrixFinrank ω ⟨P, hSmulLe⟩ ι)) = FMS.rank S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * FMS.rank S := by nlinarith
  have h2 : (f : ℝ) * FMS.rank S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')
end Arithmetic.AllDegreesForm
end
end

section -- P.M07727
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
/-- 改写后证明 x.coeff 0 非零。 -/ private lemma WittVectorSubfieldCarrier.coeffNeZero_2 (P : Nat.Primes) {x : WittVectorSubfieldCarrier P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : WittVectorSubfieldCarrier P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero
/-- 分情况证明维特向量的等价条件。 -/ theorem WittVectorSubfieldCarrier.idealIffCoeff (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) :
    x ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (WittVectorSubfieldCarrier.coeffNeZero_2 P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : WittVectorSubfieldCarrier P), mul_assoc]
      exact dvd_mul_right _ _
/-- 证明IsUnit x ↔ x.coeff 0 非零。 -/ theorem WittVectorSubfieldCarrier.isUnitIffCoeff (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) : IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨WittVectorSubfieldCarrier.coeffNeZero_2 P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩
/-- 用反证法证明 x = 0。 -/
theorem WittVectorSubfieldCarrier.xEqZero_25 (P : Nat.Primes) (x : WittVectorSubfieldCarrier P) (h : ∀ k : ℕ, ((P : ℕ) : WittVectorSubfieldCarrier P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : WittVectorSubfieldCarrier P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : WittVectorSubfieldCarrier P) ∣ (b : WittVectorSubfieldCarrier P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)
end Arithmetic.AllDegreesForm
end
end

section -- P.M53931
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module Polynomial
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 逐步推得 s.card ≤ finrank ℚ 𝔽。 -/ theorem cardLeFinrank_6 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) ≃ (𝓞 𝔽 →ₐ[ℤ] WittVectorSubfieldCarrier P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* WittVectorSubfieldCarrier P) := (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] WittVectorSubfieldCarrier P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (WittVectorSubfieldCarrier P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽
end Arithmetic.AllDegreesForm
end
end
