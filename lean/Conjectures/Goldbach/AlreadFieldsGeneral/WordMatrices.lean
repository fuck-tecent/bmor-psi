import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeWeightedDegrees

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M62650 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
variable {A : AGG} (d : ArakDeg A)
/-- 沿滤子验证d.PrimesLog3。 -/
theorem atTopAux_19 : ∀ᶠ C in atTop, d.PrimesLog3 C := by
  obtain ⟨C₀, hC₀⟩ := d.atTopAux_5.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨PadicPure.rangeA2 E, PadicPure.rangeNonneg2 E, PadicPure.rangeLeLog d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => PadicPure.padicValBd2 d E ℓ h₀ hu hoff fin hz⟩
end ArakDeg
end APF
end
end

/- P.M28359 -/
/- 比较不交支集上各部分的质量。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 由BinFm.add推出E''.h恒等式。 -/
theorem AGG.eEqMass (A : AGG) {k} (E E' E'' : BinFm.Data A.M k) (I I' : Finset MAI) (hI : Disjoint I I')
    (h : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = (APF.RMA.box (E.z v) (E'.z v))) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).fiber p = (APF.RMA.box ((E.h A.mass).fiber p) ((E'.h A.mass).fiber p)) :=
  BinFm.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp
end APF
end
end

/- P.M63793 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (x : F) : w x ≤ house x := by
  rw [← w.norm_embedding_eq x]
  exact norm_embedding_le_house x w.embedding
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeX {F : Type} [Field F] [NumberField F] {x : F}
    {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h _
/-- 改写后证明logRootDiscriminant非负。 -/
private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] :
    0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h
/-- 由多项式不等式推出维数的上界。 -/
private theorem unfoldFinrankLe (F : Type) [Field F] [NumberField F] :
    2 ≤ finrankExp F := by
  unfold finrankExp
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_11 F)
  have h3 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ h1
  nlinarith
/-- 用反证法证明house。 -/
private theorem houseBound_24 (hb : NumberFieldFinrankExpCond) (F : Type) [Field F] [NumberField F]
    {R : ℝ} (hR : 0 < R) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  by_contra h
  have hc := hb F R hR.le
  rw [Set.Infinite.ncard h, Nat.cast_zero] at hc
  have hμ := unfoldFinrankLe F
  have : 0 < (R / (4 * finrankExp F)) ^ finrank ℚ F := by positivity
  linarith
/-- 由多项式不等式推出指数的上界。 -/
private theorem aLeExp {a r R ε : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hε : 0 < ε)
    (h1 : a ≤ R) (h2 : a * r ≤ 2 * ε) :
    a ≤ 2 * R * Real.exp (-Real.posLog (R * r / ε)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases le_or_gt (R * r / ε) 1 with h | h
  · rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact h),
      Real.exp_zero]
    linarith
  · rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact h.le),
      Real.exp_log (by linarith), mul_div_assoc', div_le_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h2 hR]
/-- 由多项式不等式推出指数的上界。 -/
private theorem expStrictBound_13 {L D ε : ℝ} (hL : 0 ≤ L) (hD : 2 * L + 5 ≤ D)
    (hε : ε ≤ Real.exp (-9 * D)) : 8 * Real.exp (7 * D) * ε < Real.exp (-L) := by
  have h1 : Real.exp (10 + 7 * D + -9 * D) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_add] at h1
  have h2 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp 10]
  have h3 : 0 < Real.exp (7 * D) * Real.exp (-9 * D) := by positivity
  have h4 : Real.exp (7 * D) * ε ≤ Real.exp (7 * D) * Real.exp (-9 * D) :=
    mul_le_mul_of_nonneg_left hε (Real.exp_pos _).le
  nlinarith
/-- 由多项式不等式推出指数的上界。 -/
private theorem expStrictBound_2 {A μ L D : ℝ} (hA : 2 ≤ A) (hμ : 2 ≤ μ) (hL : 0 ≤ L)
    (hD : 2 * Real.log A + 2 * (Real.log (3 * μ) + L) + 5 ≤ D) :
    A ^ 2 * (1 + 8 * Real.exp (6 * D)) < Real.exp (7 * D) / 2 / (4 * μ) := by
  have hA0Core : 0 < A := by linarith
  have h3μ : 0 < 3 * μ := by linarith
  have hExpEqBy_37 : A * A * (3 * μ * (3 * μ)) * Real.exp 5 ≤ Real.exp D := by
    have h := Real.exp_le_exp.mpr (show (Real.log A + Real.log A) +
      (Real.log (3 * μ) + Real.log (3 * μ)) + 5 ≤ D by linarith)
    simp only [Real.exp_add, Real.exp_log hA0Core, Real.exp_log h3μ] at h
    linarith
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  have hμA : 0 < μ * A ^ 2 := by positivity
  have s1 : A * A * (3 * μ * (3 * μ)) * 6 ≤ A * A * (3 * μ * (3 * μ)) * Real.exp 5 :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have s2 : 72 * μ * A ^ 2 < A * A * (3 * μ * (3 * μ)) * 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hμ hμA.le]
  have hlACore := Real.log_nonneg (show (1 : ℝ) ≤ A by linarith)
  have realAux_36 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * μ by linarith)
  have hE : 1 ≤ Real.exp (6 * D) := Real.one_le_exp (by linarith)
  have s3A : A ^ 2 * (1 + 8 * Real.exp (6 * D)) * (2 * (4 * μ)) ≤
      72 * μ * A ^ 2 * Real.exp (6 * D) := by
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 8 * μ * A ^ 2)]
  have s4A : 72 * μ * A ^ 2 * Real.exp (6 * D) < Real.exp D * Real.exp (6 * D) :=
    mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
  rw [div_div, lt_div_iff₀ (by positivity), show 7 * D = D + 6 * D by ring, Real.exp_add]
  linarith
section Dual
variable {F : Type} [Field F] [NumberField F]
/-- 整理多项式得TraceHouseCond。 -/
private theorem arithAllDegreesForm_56 {ι : Type} (b : ι → 𝓞 F) (x : 𝓞 F) {z : F}
    (hz : TraceHouseCond (id : 𝓞 F → 𝓞 F) z) : TraceHouseCond b ((x : F) * z) := fun i => by
  obtain ⟨m, hm⟩ := hz (x * b i)
  exact ⟨m, by rw [← hm]; congr 1; simp only [id]; push_cast; ring⟩
/-- 整理多项式得TraceHouseCond。 -/
private theorem addMulMapAddMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x + y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
/-- 整理多项式得TraceHouseCond。 -/
private theorem subMulMapSubMap {ι : Type} {b : ι → 𝓞 F} {x y : F} (hx : TraceHouseCond b x)
    (hy : TraceHouseCond b y) : TraceHouseCond b (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩
end Dual
/-- 用反证法证明指数的上界。 -/
private theorem houseLeCard_3 (hb : NumberFieldFinrankExpCond) (hi : NumberFieldIdealCond_7) (hn : NumberFieldHouseCond_4)
    (hm : NumberFieldExpCond_6) {F : Type} [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (T : Finset F) (hT : ∀ l, TraceHouseCond b l → ∃ t ∈ T, TraceHouseCond (id : 𝓞 F → 𝓞 F) (l - t))
    (t : F) {D ε : ℝ} (hε : 0 < ε)
    (finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscriminant F))
    (hUnivGtGood : ¬ IdealLogCond t (Real.exp (7 * D)) ε D) :
    (({s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      HouseFinrankCond b ((s : F) * t) ε}.ncard : ℕ) : ℝ) ≤
      T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
  have hR0Aux : 0 < Real.exp (7 * D) := Real.exp_pos _
  have h1 := hn F b T t (Real.exp (7 * D) / 2) ε hT
  rw [show 2 * (Real.exp (7 * D) / 2) = Real.exp (7 * D) by ring] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  obtain ⟨y, I, hI, hmem, hLogBd36⟩ :=
    hm F t (Real.exp (7 * D)) (2 * ε) hR0Aux.le (by positivity) (by linarith)
  set ρ : InfinitePlace F → ℝ := fun w =>
    2 * Real.exp (7 * D) * Real.exp (-Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) with hρ
  have kAux : ∀ w, 0 ≤ ρ w := fun w => by positivity
  have hExpEqMinLeRight : ∀ w, ρ w ≤ 2 * Real.exp (7 * D) := fun w =>
    mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr Real.posLog_nonneg))
  have hsub : {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) ∧ ∃ η,
      TraceHouseCond (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * t - η) ≤ 2 * ε} ⊆
      {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} := by
    rintro s ⟨hs, hη⟩
    obtain ⟨hsICore, hst⟩ := hLogBd36 s hs hη
    refine ⟨hsICore, fun w => aLeExp (by positivity) hR0Aux.le hε
      ((houseBound w _).trans hs) ?_⟩
    rw [← map_mul]
    exact (houseBound w _).trans hst
  have hfin : {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.Finite :=
    (houseBound_24 hb F (R := 2 * Real.exp (7 * D)) (by positivity)).subset fun s hs =>
      houseLeX fun w => (hs.2 w).trans (hExpEqMinLeRight w)
  have hN : (0 : ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hFinrankLtLog : (finrank ℚ F : ℝ) * D < Real.log (Ideal.absNorm I) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε) := by
    by_contra hle
    exact hUnivGtGood ⟨y, I, hI, hmem, not_lt.mp hle⟩
  have hprodA : ∏ w, ρ w ^ w.mult = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
      Real.exp (-∑ w : InfinitePlace F,
        w.mult * Real.posLog (Real.exp (7 * D) * w (t - y) / ε)) := by
    rw [hρ, Finset.prod_congr rfl (fun w _ => mul_pow _ _ _), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Finset.prod_congr rfl (fun w _ => (Real.exp_nat_mul _ _).symm), ← Real.exp_sum,
      ← Finset.sum_neg_distrib]
    simp only [mul_neg]
  have hkeyAux : (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) ≤
      (2 * Real.exp (6 * D)) ^ finrank ℚ F := by
    have e1 : (2 * Real.exp (6 * D)) ^ finrank ℚ F = (2 * Real.exp (7 * D)) ^ finrank ℚ F *
        Real.exp (-((finrank ℚ F : ℝ) * D)) := by
      rw [show -((finrank ℚ F : ℝ) * D) = (finrank ℚ F : ℝ) * (-D) by ring, Real.exp_nat_mul,
        ← mul_pow, mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hprodA, div_le_iff₀ hN, e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.exp_log hN, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd0Aux : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hClosedBallMembership : 0 ≤ (∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ) :=
    div_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (kAux w) _) (Nat.cast_nonneg _)
  have oneLeExpExp : ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹) ≤
      2 * Real.exp (6 * D) := by
    calc _ ≤ ((2 * Real.exp (6 * D)) ^ finrank ℚ F) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow hClosedBallMembership hkeyAux (by positivity)
      _ = _ := Real.pow_rpow_inv_natCast (by positivity) hd0Aux
  refine (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans
    ((hi F I ρ hI kAux).trans (pow_le_pow_left₀ (by positivity) ?_ _))
  linarith
/-- 用反证法证明该结论。 -/
theorem valueNonnegFinrank : ArithAllDegreesFormCond_64 := by
  intro hb hc hi hn hm F _ _ b G D ε hG hbG hD hε hPowEqMulLeMulOfNonnegLeft_6
  classical
  obtain ⟨T, isPreconnected12, hEqAux_35, hT⟩ := hc F b G hbG
  have hL := valueNonneg_11 F
  have hμ := unfoldFinrankLe F
  have hd1Core : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd0Aux : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have hA : 2 ≤ 2 * (finrank ℚ F : ℝ) * G := by nlinarith
  have hLogLeAdd_3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * finrank ℚ F * G by linarith)
  have hLogEq_5 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * finrankExp F by linarith)
  unfold logAux_4 at hD
  have finsuppSingle_53 : 8 * Real.exp (7 * D) * ε < Real.exp (-logRootDiscriminant F) :=
    expStrictBound_13 hL (by linarith) hPowEqMulLeMulOfNonnegLeft_6
  set suppLeLog := T.filter (fun t => ¬ IdealLogCond t (Real.exp (7 * D)) ε D) with hUnivGtGood
  have hex : ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) / 2 ∧
      ∀ t ∈ suppLeLog, ¬ HouseFinrankCond b ((s : F) * t) ε := by
    by_contra hcon
    push Not at hcon
    have hfin := houseBound_24 hb F (R := Real.exp (7 * D) / 2) (by positivity)
    set S : F → Set (𝓞 F) := fun t =>
      {s : 𝓞 F | house (s : F) ≤ Real.exp (7 * D) / 2 ∧ HouseFinrankCond b ((s : F) * t) ε} with hS
    have hFilterEqBy_2 : hfin.toFinset ⊆ suppLeLog.biUnion (fun t => hfin.toFinset.filter (· ∈ S t)) := by
      intro s hs
      obtain ⟨t, ht, hst⟩ := hcon s (hfin.mem_toFinset.mp hs)
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hs, hfin.mem_toFinset.mp hs, hst⟩⟩
    have hcardS : ∀ t ∈ suppLeLog, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) ≤
        T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by
      intro t ht
      have heq : ((hfin.toFinset.filter (· ∈ S t) : Finset (𝓞 F)) : Set (𝓞 F)) = S t := by
        ext s
        rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      rw [← Set.ncard_coe_finset, heq]
      exact houseLeCard_3 hb hi hn hm b T hT t hε finsuppSingle_53 (Finset.mem_filter.mp ht).2
    have hball := hb F (Real.exp (7 * D) / 2) (by positivity)
    rw [Set.ncard_eq_toFinset_card _ hfin] at hball
    have hupAux : (hfin.toFinset.card : ℝ) ≤
        suppLeLog.card * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) := by
      calc (hfin.toFinset.card : ℝ)
          ≤ ((suppLeLog.biUnion (fun t => hfin.toFinset.filter (· ∈ S t))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hFilterEqBy_2
        _ ≤ ∑ t ∈ suppLeLog, ((hfin.toFinset.filter (· ∈ S t)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ suppLeLog, (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            Finset.sum_le_sum hcardS
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hCardEqCardFilterLe_3 : (suppLeLog.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_filter_le _ _
    have hY : (0 : ℝ) ≤ (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F := by positivity
    have hlowAux : (suppLeLog.card : ℝ) * (T.card * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) ≤
        ((2 * finrank ℚ F * G) ^ 2 * (1 + 8 * Real.exp (6 * D))) ^ finrank ℚ F := by
      calc _ ≤ (2 * (finrank ℚ F : ℝ) * G) ^ finrank ℚ F *
            ((2 * finrank ℚ F * G) ^ finrank ℚ F * (1 + 8 * Real.exp (6 * D)) ^ finrank ℚ F) :=
            mul_le_mul (hCardEqCardFilterLe_3.trans isPreconnected12) (mul_le_mul_of_nonneg_right isPreconnected12 hY)
              (by positivity) (by positivity)
        _ = _ := by
            have e : ∀ (a y : ℝ) (n : ℕ), a ^ n * (a ^ n * y ^ n) = (a ^ 2 * y) ^ n := by
              intro a y n
              rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
              ring
            exact e _ _ _
    have hlt := pow_lt_pow_left₀ (expStrictBound_2 hA hμ hL hD) (by positivity) hd0Aux
    linarith
  obtain ⟨s, hs, hPosLog_14⟩ := hex
  refine ⟨s, hs.trans (by linarith [Real.exp_pos (7 * D)]), fun g hg valuationAlgebraMap_5 => ?_⟩
  obtain ⟨t, htT, hgt⟩ := hT g hg
  have hnt : HouseFinrankCond b ((s : F) * t) ε := by
    obtain ⟨h, hh, hhs⟩ := valuationAlgebraMap_5
    refine ⟨h - (s : F) * (g - t), subMulMapSubMap hh (arithAllDegreesForm_56 b s hgt), ?_⟩
    rw [show (s : F) * t - (h - (s : F) * (g - t)) = (s : F) * g - h by ring]
    exact hhs
  have hden : IdealLogCond t (Real.exp (7 * D)) ε D := by
    by_contra hno
    exact hPosLog_14 t (Finset.mem_filter.mpr ⟨htT, hno⟩) hnt
  obtain ⟨y, I, hI, hmem, hsum⟩ := hden
  refine ⟨y + (g - t), I, hI, fun x => ?_, ?_⟩
  · rw [hmem x]
    constructor
    · intro h
      rw [mul_add]
      exact addMulMapAddMap h (arithAllDegreesForm_56 id x hgt)
    · intro h
      have h' := subMulMapSubMap h (arithAllDegreesForm_56 id x hgt)
      rwa [mul_add, add_sub_cancel_right] at h'
  · rw [show g - (y + (g - t)) = t - y by ring]
    exact hsum
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明LinearIndependent。 -/
private theorem linearIndependentAux_14 {v w : Fin (finrank ℚ F) → F}
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun x => Algebra.trace ℚ F (x * w j)) hc
  simpa [Finset.sum_mul, map_sum, smul_mul_assoc, h] using this
/-- 改写后证明v.repr恒等式。 -/
private theorem reprEqTrace (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * w j) = if i = j then 1 else 0)
    (x : F) (i : Fin (finrank ℚ F)) : v.repr x i = Algebra.trace ℚ F (x * w i) := by
  have key : Algebra.trace ℚ F ((∑ j, v.repr x j • v j) * w i) = v.repr x i := by
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, h, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [v.sum_repr] at key
  exact key.symm
/-- 用归纳法证明TraceHouseCond。 -/
private theorem unfoldAddSubgroup {ι : Type} (c : ι → 𝓞 F) {S : Set F}
    (hS : ∀ x ∈ S, TraceHouseCond c x) {g : F} (hg : g ∈ AddSubgroup.closure S) : TraceHouseCond c g := by
  unfold TraceHouseCond at hS ⊢
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact hS x hx
  | zero =>
    intro i
    exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by rw [add_mul, map_add, hm, hn]; push_cast; ring⟩
  | neg x _ hx =>
    intro i
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by rw [neg_mul, map_neg, hm]; push_cast; ring⟩
/-- 改写后证明属于AddSubgroup.closure。 -/
private theorem gMemAddSubgroup_2 (v : Basis (Fin (finrank ℚ F)) ℚ F)
    (w : Fin (finrank ℚ F) → 𝓞 F)
    (h : ∀ i j, Algebra.trace ℚ F (v i * (w j : F)) = if i = j then 1 else 0) {g : F}
    (hg : TraceHouseCond w g) : g ∈ AddSubgroup.closure (Set.range v) := by
  rw [← v.sum_repr g]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ := hg i
  rw [reprEqTrace v (fun j => (w j : F)) h g i, hm, Int.cast_smul_eq_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m
/-- 逐步推得Algebra.trace的上界。 -/
private theorem traceLeFinrank (x : F) :
    |((Algebra.trace ℚ F x : ℚ) : ℝ)| ≤ finrank ℚ F * house x := by
  classical
  have h2 : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ σ : F →ₐ[ℚ] ℂ, σ x := by
    rw [← trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ), eq_ratCast]
  calc |((Algebra.trace ℚ F x : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F x : ℚ) : ℂ)‖ :=
        (Complex.norm_ratCast _).symm
    _ = ‖∑ σ : F →ₐ[ℚ] ℂ, σ x‖ := by rw [h2]
    _ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ x‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house x :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house x σ.toRingHom
    _ = finrank ℚ F * house x := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
/-- 由线性关系推出判别式的上界。 -/
private theorem discrFinrank (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ)
    (hb : ∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) (hG : 0 ≤ G) :
    |((Algebra.discr ℚ (fun i => (b i : F)) : ℚ) : ℝ)| ≤
      (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := by
  have hentry : ∀ i j, |((Algebra.traceMatrix ℚ (fun i => (b i : F))).map
      (Rat.castHom ℝ) i j)| ≤ finrank ℚ F * (2 * G) ^ 2 := by
    intro i j
    rw [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, Rat.coe_castHom]
    refine (traceLeFinrank _).trans ?_
    gcongr
    calc house ((b i : F) * b j) ≤ house (b i : F) * house (b j : F) := house_mul_le _ _
      _ ≤ (2 * G) * (2 * G) := mul_le_mul (hb i) (hb j) (house_nonneg _) (by linarith)
      _ = (2 * G) ^ 2 := (sq _).symm
  have hdetAux := Matrix.det_le (abv := AbsoluteValue.abs) hentry
  rw [Fintype.card_fin, nsmul_eq_mul] at hdetAux
  rw [Algebra.discr_def, ← Rat.coe_castHom, RingHom.map_det]
  exact hdetAux
/-- 逐点验证该结论。 -/
theorem finrankFinrankPos_10 : NumberFieldFinrankCond_158 := by
  classical
  intro F _ _ b G hb
  obtain ⟨logMax_18, b', hSpanGtWithLp, -⟩ := hb
  have hd : 0 < finrank ℚ F := finrank_pos
  have : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, hd⟩⟩
  have hG : 0 ≤ G := by
    have := logMax_18 ⟨0, hd⟩
    linarith [house_nonneg ((b ⟨0, hd⟩ : 𝓞 F) : F)]
  have hcard : Fintype.card (Fin (finrank ℚ F)) = finrank ℚ F := Fintype.card_fin _
  have hTraceEq_4 : ∀ i j, Algebra.trace ℚ F ((b i : F) * b' j) = if i = j then 1 else 0 := by
    intro i j
    rw [mul_comm, hSpanGtWithLp j i]
    simp [eq_comm]
  let bbA : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependentAux_14 hSpanGtWithLp) hcard
  let coeffEqSign : Basis (Fin (finrank ℚ F)) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependentAux_14 hTraceEq_4) hcard
  have hbbCore : ∀ i, bbA i = b' i := fun i => by simp [bbA]
  have hbf : ⇑coeffEqSign = fun i => (b i : F) := by ext i; simp [coeffEqSign]
  have hTraceEq_10 : ∀ i j, Algebra.trace ℚ F (bbA i * (b j : F)) = if i = j then 1 else 0 := by
    intro i j
    rw [hbbCore]
    exact hSpanGtWithLp i j
  let rulesCore : Basis (Fin (finrank ℚ F)) ℚ F :=
    (integralBasis F).reindex ((integralBasis F).indexEquiv bbA)
  let Bd : Basis (Fin (finrank ℚ F)) ℚ F :=
    (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) rulesCore
  have hBd : ∀ i j, Algebra.trace ℚ F (rulesCore i * Bd j) = if i = j then 1 else 0 := by
    intro i j
    have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) rulesCore j i
    rw [Algebra.traceForm_apply, mul_comm] at this
    exact this
  have hByEq_329 : ∀ j, TraceHouseCond (id : 𝓞 F → 𝓞 F) (Bd j) := by
    intro j y
    refine ⟨(RingOfIntegers.basis F).repr y (((integralBasis F).indexEquiv bbA).symm j), ?_⟩
    change Algebra.trace ℚ F (Bd j * (y : F)) = _
    rw [mul_comm, ← reprEqTrace rulesCore Bd hBd]
    simp [rulesCore]
  set L₁ : AddSubgroup F := AddSubgroup.closure (Set.range Bd) with addSubgroupClosure_2
  set L₂ : AddSubgroup F := AddSubgroup.closure (Set.range bbA) with addSubgroupClosure
  have hmem : ∀ g, TraceHouseCond b g → g ∈ L₂ := fun g hg =>
    gMemAddSubgroup_2 bbA b hTraceEq_10 hg
  have hinAux : ∀ g ∈ L₂, TraceHouseCond b g := fun g hg => unfoldAddSubgroup b (by
    rintro _ ⟨i, rfl⟩ j
    exact ⟨if i = j then 1 else 0, by rw [hTraceEq_10]; split_ifs <;> simp⟩) hg
  have hToMatrix : ∀ g ∈ L₁, TraceHouseCond (id : 𝓞 F → 𝓞 F) g := fun g hg =>
    unfoldAddSubgroup id (by rintro _ ⟨j, rfl⟩; exact hByEq_329 j) hg
  have hL : L₁ ≤ L₂ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨j, rfl⟩
    exact hmem _ fun i => hByEq_329 j (b i))
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ hL Bd bbA rfl rfl
  have hA : Matrix.mulVec ((bbA.toMatrix Bd).map (algebraMap ℚ F)) ⇑rulesCore = fun i => (b i : F) := by
    funext i
    conv_rhs => rw [← rulesCore.sum_repr (b i : F)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Basis.toMatrix_apply,
      Algebra.smul_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [reprEqTrace bbA (fun j => (b j : F)) hTraceEq_10, reprEqTrace rulesCore Bd hBd,
      mul_comm (Bd k)]
  have hdisc : Algebra.discr ℚ (fun i => (b i : F)) =
      (bbA.toMatrix Bd).det ^ 2 * (discr F : ℚ) := by
    rw [← hA, Algebra.discr_of_matrix_mulVec, coe_discr, Basis.coe_reindex,
      Algebra.discr_reindex]
  have hNeA : Algebra.discr ℚ (fun i => (b i : F)) ≠ 0 := by
    rw [← hbf]
    exact Algebra.discr_not_zero_of_basis ℚ coeffEqSign
  have hD : (bbA.toMatrix Bd).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hdisc
    exact hNeA hdisc
  have hD' : |((bbA.toMatrix Bd).det : ℝ)| ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have h2 := discrFinrank b G logMax_18 hG
    rw [hdisc, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow] at h2
    have h3 : |((bbA.toMatrix Bd).det : ℝ)| ^ 2 ≤
        ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by
      have hf : ((finrank ℚ F).factorial : ℝ) ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F := by
        exact_mod_cast Nat.factorial_le_pow _
      calc |((bbA.toMatrix Bd).det : ℝ)| ^ 2
          ≤ |((bbA.toMatrix Bd).det : ℝ)| ^ 2 * |(discr F : ℝ)| :=
            le_mul_of_one_le_right (by positivity) h1
        _ ≤ (finrank ℚ F).factorial * (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F := h2
        _ ≤ (finrank ℚ F : ℝ) ^ finrank ℚ F *
              (finrank ℚ F * (2 * G) ^ 2) ^ finrank ℚ F :=
            mul_le_mul_of_nonneg_right hf (by positivity)
        _ = ((finrank ℚ F * (2 * G)) ^ finrank ℚ F) ^ 2 := by
            generalize 2 * G = a
            ring
        _ = ((2 * finrank ℚ F * G) ^ finrank ℚ F) ^ 2 := by ring_nf
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 h3
  have hrel : L₁.relIndex L₂ ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, eq_comm, abs_eq_zero, Basis.det_apply] at hidx
    exact hD hidx
  have : Finite (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Nat.finite_of_card_ne_zero hrel
  let _ : Fintype (↥L₂ ⧸ L₁.addSubgroupOf L₂) := Fintype.ofFinite _
  refine ⟨Finset.univ.image
    (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F)), ?_, ?_, ?_⟩
  · have h1 : (Finset.univ.image
        (fun q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ => ((Quotient.out q : ↥L₂) : F))).card ≤
        L₁.relIndex L₂ :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_eq_nat_card]; rfl)
    have h2 : (L₁.relIndex L₂ : ℝ) = |((bbA.toMatrix Bd).det : ℝ)| := by
      rw [← Basis.det_apply, ← Rat.cast_abs, ← hidx, Rat.cast_natCast]
    calc _ ≤ (L₁.relIndex L₂ : ℝ) := by exact_mod_cast h1
      _ = |((bbA.toMatrix Bd).det : ℝ)| := h2
      _ ≤ _ := hD'
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact hinAux _ (Quotient.out q).2
  · intro g hg
    set q : ↥L₂ ⧸ L₁.addSubgroupOf L₂ := QuotientAddGroup.mk ⟨g, hmem g hg⟩
    refine ⟨((Quotient.out q : ↥L₂) : F), Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have hq : (QuotientAddGroup.mk (Quotient.out q) : ↥L₂ ⧸ L₁.addSubgroupOf L₂) =
        QuotientAddGroup.mk ⟨g, hmem g hg⟩ := QuotientAddGroup.out_eq' q
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    apply hToMatrix
    convert hq using 1
    push_cast
    abel
end Arithmetic.AllDegreesForm
end
end

/- P.M43336 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordMatrices
open AGG SMS.Sub Matrix
/-- 汇集ι、S等数据。 -/
structure WordFamily (A : AGG) (σ : WordScale) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.StepGen (S J)
  cardGt2 : SmSmH2 σ fun J => Fintype.card (ι J)
/-- 给出Fintype的实例。 -/
instance {A : AGG} {σ : WordScale} (X : WordFamily A σ) (J : ℕ) : Fintype (X.ι J) := X.fin J
variable {A : AGG} {σ : WordScale} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
namespace WordFamily
/-- 取matrixSymplecticGroup为∀ J, Matrix ρ (X.ι J) ℚ。 -/
abbrev matrixSymplecticGroup (X : WordFamily A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ
/-- 化简后证明SmSmH2。 -/
theorem cardGt_14 (X Y : WordFamily A σ) : SmSmH2 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.cardGt2.add Y.cardGt2
/-- 化简后证明SmSmH2。 -/
theorem cardGt_17 (X : κ → WordFamily A σ) : SmSmH2 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using SmSmH2.mprA Finset.univ fun i => (X i).cardGt2
/-- 逐点定义top。 -/
abbrev top (A : AGG) (σ : WordScale) (ρ : Type) [Fintype ρ] : WordFamily A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => sub24, kGt σ _⟩
/-- 逐点定义xGtCols。 -/
abbrev xGtCols (X Y : WordFamily A σ) : WordFamily A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => dirSp (X.S J) (Y.S J), fun J => smsSubmodules (X.word J) (Y.word J), cardGt_14 X Y⟩
/-- 用下确界定义matGt2。 -/
abbrev matGt2 (X : κ → WordFamily A σ) : WordFamily A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap (selA ℚ (Sigma.mk i)),
    fun J => smsSub fun i => comapSmSub _ ((X i).word J), cardGt_17 X⟩
/-- 改写后证明属于matGt2。 -/
theorem matrixGtIff {X : κ → WordFamily A σ} {J : ℕ} {x} :
    x ∈ ((matGt2 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (infIff (M := A.M.toSMS)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact comapSmIff2
end WordFamily
/-- 逐点定义detNeZero2。 -/
def detNeZero2 {X : κ → WordFamily A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) : (WordFamily.matGt2 X).matrixSymplecticGroup ρ := fun J => of fun j p => t p.1 J j p.2
omit [Fintype ρ] in
/-- 逐点验证arAct恒等式。 -/
theorem arithActionEq_91 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    arAct A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, arAct A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [arEqSum, Finset.sum_apply, Fintype.sum_sigma, of_apply]
omit [Fintype ρ] in
/-- 验证arAct恒等式。 -/
theorem arithActionEq_127 {X : κ → WordFamily A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arAct A.M.W (detNeZero2 t J) x = ∑ i, arAct A.M.W (t i J) fun a => x ⟨i, a⟩ := arithActionEq_91 (fun i => t i J) x
open Classical in
/-- 由expAux_19构造matrixAux_241。 -/
def matrixAux_241 (σ : WordScale) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := expAux_19 (σ.u J) (-φ) • 1
open Classical in
omit [Fintype ρ] in
/-- 化简后证明matrixAux_241恒等式。 -/
theorem matrixEq_384 (φ : ℝ) (J : ℕ) (k j : ρ) : matrixAux_241 σ ρ φ J k j = if k = j then expAux_19 (σ.u J) (-φ) else 0 := by
  simp [matrixAux_241, Matrix.one_apply]
/-- 改写后证明arAct恒等式。 -/
theorem arithActionEq_34 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : arAct A.M.W (matrixAux_241 σ ρ φ J) x = expAux_19 (σ.u J) (-φ) • x := by
  classical
  rw [matrixAux_241, actE, arEqEval]
/-- 要求所需的g存在。 -/
def MatrixFilterCond (a : ℝ) (X' : WordFamily A σ) (t' : X'.matrixSymplecticGroup ρ) (X : WordFamily A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, FilterExpCond σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arAct A.M.W (g J) x ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (arAct A.M.W (g J) x)
section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : WordFamily A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ} {t'' : X''.matrixSymplecticGroup ρ} {s : Y.matrixSymplecticGroup ρ}
/-- 化简后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.ofForall (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (x ∘ f J)) : MatrixFilterCond 0 X' t' X t :=
  ⟨_, selGt_2 f, .of_forall fun J x hx => by simpa only [arAct7] using h J x hx⟩
/-- 改写后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.ofeqA {t t' : X.matrixSymplecticGroup ρ} (h : ∀ J, t' J = t J) : MatrixFilterCond 0 X t' X t :=
  .ofForall (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩
/-- 由定义得MatrixFilterCond。 -/
theorem MatrixFilterCond.reflA (X : WordFamily A σ) (t : X.matrixSymplecticGroup ρ) : MatrixFilterCond 0 X t X t := .ofeqA fun _ => rfl
/-- 由h.imp推出MatrixFilterCond。 -/
theorem MatrixFilterCond.mono (h : MatrixFilterCond a X' t' X t) (le : a ≤ b) : MatrixFilterCond b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩
/-- 沿滤子验证MatrixFilterCond。 -/
theorem MatrixFilterCond.trans' (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond b X' t' X t) : MatrixFilterCond (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.cardGt2 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [arActE, e']
  exact h _ m'
/-- 由add_zero推出MatrixFilterCond。 -/
theorem MatrixFilterCond.trans (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond 0 X' t' X t) : MatrixFilterCond a X'' t'' X t :=
  (add_zero) a ▸ h'.trans' h
/-- 化简后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.zero : MatrixFilterCond a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrixGt_19, .of_forall fun J x _ => by simp⟩
/-- 沿滤子验证MatrixFilterCond。 -/
theorem MatrixFilterCond.add {t₁ t₂ : X'.matrixSymplecticGroup ρ} (h₁ : MatrixFilterCond a X' t₁ X t) (h₂ : MatrixFilterCond a X' t₂ X t) :
    MatrixFilterCond a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [arAct5, arAct5, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩
/-- 用归纳法证明MatrixFilterCond。 -/
theorem MatrixFilterCond.mprA {I : Type} (s : Finset I) {t' : I → X'.matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a X' (t' i) X t) :
    MatrixFilterCond a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using MatrixFilterCond.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
/-- 改写后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.squareAlt {t t' : X.matrixSymplecticGroup ρ} {c : ℕ → ℚ} (hc : FilterExpCond_4 σ a c) (h : ∀ J, t' J = c J • t J) :
    MatrixFilterCond a X t' X t := by
  refine ⟨_, add_zero a ▸ (selGt_2 fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, actE, actE, arAct7, map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩
/-- 改写后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.mul [Fintype ρ] (h : MatrixFilterCond a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    MatrixFilterCond a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [arActE, arActE, (hJA x hx).2]⟩⟩
/-- 改写后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.smul (h : MatrixFilterCond a X' t' X t) (c : ℕ → ℚ) : MatrixFilterCond a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [actE, actE, (hJA x hx).2]⟩⟩
/-- 沿滤子验证MatrixFilterCond。 -/
theorem MatrixFilterCond.xGtCols (h' : MatrixFilterCond a X' t' X t) (h'' : MatrixFilterCond a X'' t'' X t) :
    MatrixFilterCond a (X'.xGtCols X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.matrixGt_21 n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := dirIffInl.1 hx
  rw [arAct6, arAct6, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩
/-- 沿滤子验证MatrixFilterCond。 -/
theorem MatrixFilterCond.matGt2 {X' : κ → WordFamily A σ} {t' : ∀ i, (X' i).matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a (X' i) (t' i) X t) :
    MatrixFilterCond a (WordFamily.matGt2 X') (detNeZero2 t') X t := by
  choose g n h using h
  refine ⟨_, FilterExpCond.matGt2 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [arithActionEq_127, arithActionEq_91 fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (WordFamily.matrixGtIff.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (WordFamily.matrixGtIff.1 hx i)).2⟩
/-- 用外延性验证MatrixFilterCond。 -/
theorem MatrixFilterCond.fromColsGt (X Y : WordFamily A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 X t (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩
/-- 用外延性验证MatrixFilterCond。 -/
theorem MatrixFilterCond.fromColsGt_2 (X Y : WordFamily A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 Y s (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩
/-- 分情形证明MatrixFilterCond。 -/
theorem MatrixFilterCond.mvPId12 (X : κ → WordFamily A σ) (t : ∀ i, (X i).matrixSymplecticGroup ρ) (i : κ) : MatrixFilterCond 0 (X i) (t i) (WordFamily.matGt2 X) (detNeZero2 t) := by
  classical
  refine ⟨_, (selGt_2 fun J => Sigma.mk (β := fun i => (X i).ι J) i).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => arAct A.M.W (selA ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [arEqSum, selA]
    · simp [arEqSum, selA, h]
  rw [arithActionEq_127, WordFamily.matrixGtIff]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus
end WordMatrices
end APF
end
end

/- P.M52287 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordMatrices
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : WordScale} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ArakDeg A)
  {a : ℝ} {X X' : WordFamily A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ}
/-- 取intE为d.ratDefect (X.S J) (t J)。 -/
def intE (X : WordFamily A σ) (t : X.matrixSymplecticGroup ρ) (J : ℕ) : ℝ := d.ratDefect (X.S J) (t J)
/-- 要求X.S恒等式。 -/
def PowModel (X : WordFamily A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤
/-- 沿滤子验证PowModel。 -/
theorem MatrixFilterCond.smMem2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') : PowModel X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩
/-- 改写后证明秩恒等式。 -/
theorem rankmass (A : AGG) (ρ : Type) [Fintype ρ] : FMS.rank (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FMS.rankmass, A.mass, mul_one]
/-- 由线性关系推出FilterCond_4。 -/
theorem MatrixFilterCond.integralEqGt_2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') :
    FilterCond_4 σ (intE d X' t') fun J => intE d X t J + Fintype.card ρ * a * σ.u J := by
  have algebraicNumbersIffAdjoin := h.smMem2 full
  obtain ⟨g, n, h⟩ := h
  refine .aAux (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, algebraicNumbersIffAdjoin, n ε hε, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J h full algebraicNumbersIffAdjoin n lamBinEnt
  have := d.optionLeftEqZero (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (comapSmIff3.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, (h x hx).2, sub_self])
    (full.trans algebraicNumbersIffAdjoin.symm)
  rw [algebraicNumbersIffAdjoin, rankmass, Real.log_exp] at this
  unfold intE
  linarith
/-- 化简后证明x'的上界。 -/
theorem MatrixFilterCond.limBd (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => intE d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.integralEqGt_2 d full).limBd h' (by simpa only [add_div] using h''.add (tendstoGtMul_2 σ _))
/-- 化简后证明FilterCond_4。 -/
theorem MatrixFilterCond.integralEq_7 (h : MatrixFilterCond 0 X' t' X t) (full : PowModel X' t') : FilterCond_4 σ (intE d X' t') (intE d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.integralEqGt_2 d full
/-- 由线性关系推出FilterCond_4。 -/
theorem integralEqGt {s : X'.matrixSymplecticGroup ρ'} (w : X'.matrixSymplecticGroup ρ) (full : PowModel X t) (algebraicNumbersIffAdjoin : PowModel X' s) :
    FilterCond_4 σ (fun J => intE d X t J + intE d X' s J) (intE d (X.xGtCols X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, algebraicNumbersIffAdjoin, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J full algebraicNumbersIffAdjoin lamBinEnt
  have := d.triA (X.word J) (X'.word J) (w J) full algebraicNumbersIffAdjoin
  unfold intE
  linarith
/-- 用外延性验证d.ratDefect恒等式。 -/
theorem submSystemSubEq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.ratDefect S' t' = d.ratDefect S t := by
  have key : ∀ z : ι → A.M.W, arAct A.M.W (reindexMat ℚ e) z = fun k => z (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i h => by simp [reindexMat, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = reindexSp e S := aEqB fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl ρ) hS]
/-- 改写后证明PowModel。 -/
theorem fullTop (φ : ℝ) : PowModel (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) := .of_forall fun J => by
  classical
  rw [matrixAux_241, smulSmulEq (expPos_2 _ _).ne'.isUnit, SMS.Sub.matEqS]
/-- 改写后证明Tendsto。 -/
theorem tendstoGtIntegralEq_2 (φ : ℝ) :
    Tendsto (fun J => intE d (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendstoGtLog_9 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := expPos_2 (σ.u J) (-φ)
  rw [intE, matrixAux_241, d.add31 sub24 _ pos.ne', d.matEqZero11 sub24, SMS.Sub.matEqS, rankmass, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]
omit [Fintype ρ] in
/-- 改写后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.belowMax (t : X.matrixSymplecticGroup ρ) (ϑ sumSubtypeAddSumSubtype : ℝ) :
    MatrixFilterCond (sumSubtypeAddSumSubtype - ϑ) X (fun J => expAux_19 (σ.u J) sumSubtypeAddSumSubtype • t J) X fun J => expAux_19 (σ.u J) ϑ • t J :=
  .squareAlt ((expGt_9 σ sumSubtypeAddSumSubtype).mul (expGt_7 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (expPos_2 _ _).ne']
/-- 由线性关系推出MatrixFilterCond。 -/
theorem topMatrix_2 (φ φ' : ℝ) : MatrixFilterCond (φ - φ') (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ') (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  classical
  exact (MatrixFilterCond.belowMax (X := WordFamily.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
/-- 由线性关系推出MatrixFilterCond。 -/
theorem FilterExpCond.topMatrix {c : ℝ} (h : FilterExpCond σ c t) : MatrixFilterCond 0 X t (WordFamily.top A σ ρ) (matrixAux_241 σ ρ (-c)) := by
  refine ⟨_, (h.smul (expGt_7 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [arithActionEq_34, actE, smul_smul, mul_inv_cancel₀ (expPos_2 _ _).ne', one_smul]
/-- 由tendstoGt_20推出Tendsto。 -/
theorem tendstoGtIntegralEq_3 {φ φ' : ℝ} (h : MatrixFilterCond 0 (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) X t)
    (h' : MatrixFilterCond 0 X t (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ')) :
    Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => intE d X t J / σ.u J)) :=
  tendstoGt_20 (h.integralEq_7 d (fullTop φ)) (h'.integralEq_7 d (h.smMem2 (fullTop φ)))
    (tendstoGtIntegralEq_2 d φ) (tendstoGtIntegralEq_2 d φ')
end WordMatrices
end APF
end
end

/- P.M74341 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordMatrices
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : WordScale} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}
section monotoneL
variable {X X' : WordFamily A σ} {t : X.matrixSymplecticGroup Unit} {t' : X'.matrixSymplecticGroup Unit}
/-- 逐点定义rectProd。 -/
def rectProd (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : X.matrixSymplecticGroup ρ := fun J => of fun j i => v j * t J () i
omit [Fintype ρ] in
/-- 用外延性验证rectProd恒等式。 -/
theorem singleEqEqMul (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : rectProd v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [rectProd, Matrix.mul_apply]
omit [Fintype ρ] in
/-- 化简后证明MatrixFilterCond。 -/
theorem MatrixFilterCond.rectProd (h : MatrixFilterCond a X' t' X t) (v : ρ → ℤ) : MatrixFilterCond a X' (rectProd v t') X (rectProd v t) := by
  simpa only [singleEqEqMul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)
/-- 化简后证明FilterExpCond。 -/
theorem FilterExpCond.rectProd (h : FilterExpCond σ a t) (v : ρ → ℤ) : FilterExpCond σ a (rectProd v t) := by
  simpa only [singleEqEqMul, zero_add] using (pGt (of fun j (_ : Unit) => (v j : ℚ))).mul (kGt σ _) h
/-- 改写后证明MatrixFilterCond。 -/
theorem topSingleEq (v : ρ → ℤ) (φ : ℝ) :
    MatrixFilterCond 0 (WordFamily.top A σ Unit) (rectProd (X := WordFamily.top A σ Unit) v (matrixAux_241 σ Unit φ)) (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  refine ⟨_, pGt (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [singleEqEqMul, arActE, arithActionEq_34, arithActionEq_34, map_smul]
/-- 用外延性验证MatrixFilterCond。 -/
theorem topMatrix_5 [DecidableEq ρ] {φ : ℝ} {s : X.matrixSymplecticGroup ρ} (h : ∀ j, MatrixFilterCond a (WordFamily.top A σ Unit)
    (rectProd (X := WordFamily.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)) X s) :
    MatrixFilterCond a (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) X s := by
  let col (j : ρ) := rectProd (X := WordFamily.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)
  have one : ∀ j, MatrixFilterCond 0 (WordFamily.top A σ ρ) (fun J => col j J * selA ℚ fun _ : Unit => j) (WordFamily.top A σ Unit) (col j) :=
    fun j => .ofForall (fun _ _ => j) fun J x _ => ⟨xMemSub _, by rw [arActE, arAct7]⟩
  have sum := MatrixFilterCond.mprA Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, rectProd, matrixAux_241, selA, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]
end monotoneL
variable {X : κ → WordFamily A σ} {X' : κ' → WordFamily A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {t' : ∀ i, (X' i).matrixSymplecticGroup Unit}
/-- 逐点定义evalEqZero_3。 -/
def evalEqZero_3 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (WordFamily.matGt2 X).matrixSymplecticGroup ρ := detNeZero2 fun i => rectProd (v · i) (t i)
/-- 由WordFamily.matGt2构造matrixGtTop。 -/
abbrev matrixGtTop (ρ : Type) [Fintype ρ] (X : κ → WordFamily A σ) : WordFamily A σ := (WordFamily.matGt2 X).xGtCols (WordFamily.top A σ ρ)
/-- 逐点定义subA。 -/
def subA (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (matrixGtTop ρ X).matrixSymplecticGroup ρ :=
  fun J => fromCols (evalEqZero_3 v t J) (matrixAux_241 σ ρ φ J)
/-- 由and_iff_left推出属于matrixGtTop。 -/
theorem inlIff_6 {J : ℕ} {x} :
    x ∈ ((matrixGtTop ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (xMemSub _)).trans WordFamily.matrixGtIff
/-- 由fromColsGt推出MatrixFilterCond。 -/
theorem matrixGt_43 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (WordFamily.matGt2 X) (evalEqZero_3 v t) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt _ (WordFamily.top A σ ρ) _ _
/-- 由fromColsGt_2推出MatrixFilterCond。 -/
theorem topMatrix_4 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt_2 _ (WordFamily.top A σ ρ) _ _
/-- 由mvPId12推出MatrixFilterCond。 -/
theorem singleEq_46 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    MatrixFilterCond 0 (X i) (rectProd (v · i) (t i)) (matrixGtTop ρ X) (subA φ v t) :=
  (MatrixFilterCond.mvPId12 X (fun i => rectProd (v · i) (t i)) i).trans (matrixGt_43 φ v)
/-- 由topMatrix_4推出PowModel。 -/
theorem fullAux_3 (φ : ℝ) (v : Matrix ρ κ ℤ) : PowModel (matrixGtTop ρ X) (subA φ v t) := (topMatrix_4 φ v).smMem2 (fullTop φ)
/-- 由matGt2推出MatrixFilterCond。 -/
theorem matGt10 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : WordFamily A σ} {s : Y.matrixSymplecticGroup ρ}
    (h : ∀ i, MatrixFilterCond a (X i) (rectProd (v · i) (t i)) Y s) (h' : MatrixFilterCond a (WordFamily.top A σ ρ) (matrixAux_241 σ ρ φ) Y s) :
    MatrixFilterCond a (matrixGtTop ρ X) (subA φ v t) Y s :=
  (MatrixFilterCond.matGt2 h).xGtCols h'
/-- 由线性关系推出MatrixFilterCond。 -/
theorem topMatrix_3 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, FilterExpCond σ c (t i)) (hc : -c ≤ φ) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ v t) (WordFamily.top A σ ρ) (matrixAux_241 σ ρ (-c)) :=
  matGt10 (fun i => ((h i).rectProd _).topMatrix) ((topMatrix_2 _ _).mono (by linarith))
/-- 分情形证明MatrixFilterCond。 -/
theorem matrixGtTopMatrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → MatrixFilterCond a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    MatrixFilterCond a (matrixGtTop ρ X') (subA φ' (v * q) t') (matrixGtTop ρ X) (subA φ v t) := by
  refine matGt10 (fun i' => ?_) (((topMatrix_2 φ φ').mono hφ).trans (topMatrix_4 φ v))
  have term : ∀ i, MatrixFilterCond a (X' i') (fun J => (q i i' : ℚ) • rectProd (v · i) (t' i') J) (matrixGtTop ρ X) (subA φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using MatrixFilterCond.zero
    · have := (MatrixFilterCond.squareAlt (xGt σ (q i i')) fun _ => rfl).trans' ((h i i' hq).rectProd (v · i))
      rw [zero_add] at this
      exact this.trans (singleEq_46 φ v i)
  convert MatrixFilterCond.mprA Finset.univ term using 2 with J
  ext j k
  simp [rectProd, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]
/-- 由线性关系推出MatrixFilterCond等条件同时成立。 -/
theorem fromColsGtInl [DecidableEq ρ] {X : κ ⊕ ρ → WordFamily A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, MatrixFilterCond 0 (X (.inr j)) (t (.inr j)) (WordFamily.top A σ Unit) (matrixAux_241 σ Unit φ))
    (h' : ∀ j, MatrixFilterCond 0 (WordFamily.top A σ Unit) (matrixAux_241 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) ∧
    MatrixFilterCond 0 (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) := by
  refine ⟨matGt10 ?_ (((topMatrix_2 φ φ').mono (by linarith)).trans (topMatrix_4 φ v)),
    matGt10 (fun i => singleEq_46 φ' (fromCols v 1) (.inl i))
      (topMatrix_5 fun j => ((h' j).rectProd _).trans (singleEq_46 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact singleEq_46 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).rectProd _).trans (topSingleEq _ φ)).trans (topMatrix_4 φ v)
/-- 用外延性验证FilterCond_4。 -/
theorem filterCondIntegralEq (d : ArakDeg A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    FilterCond_4 σ (intE d (matrixGtTop ρ X) (subA φ (p * v) t)) (intE d (matrixGtTop ρ X) (subA φ v t)) := by
  have le : MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ (p * v) t) (matrixGtTop ρ X) fun J => matZ ℚ p * subA φ v t J := by
    refine matGt10 (fun i => .trans (.ofeqA fun J => ?_) ((singleEq_46 φ v i).mul fun _ => matZ ℚ p))
      (.trans ⟨_, pGt (matZ ℚ p'), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
        ((topMatrix_4 φ v).mul fun _ => matZ ℚ p))
    · ext j k
      simp [rectProd, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : matZ ℚ p * matZ ℚ p' = 1 := by
        rw [matZ, matZ, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [arActE, arithActionEq_34, arithActionEq_34, map_smul, arAct4, this, arEqEval]
  have isUnitSubring : (matZ ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.integralEq_7 d (fullAux_3 φ _)).trans fun ε hε => ?_
  filter_upwards [fullAux_3 (t := t) φ v, cLeMul σ 0 hε] with J full hJA
  rw [intE, d.mulEqLog ((matrixGtTop ρ X).word J) full (isUnitSubring ▸ one_ne_zero), isUnitSubring]
  simpa [intE] using hJA
/-- 化简后证明intE恒等式。 -/
theorem integralEqEq_16 (d : ArakDeg A) {X : κ ⊕ κ' → WordFamily A σ} (t : ∀ i, (X i).matrixSymplecticGroup Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    intE d (matrixGtTop (ρ ⊕ ρ') X) (subA φ (fromBlocks v w 0 v') t) J =
      intE d ((matrixGtTop ρ fun i => X (.inl i)).xGtCols (matrixGtTop ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (subA φ v (fun i => t (.inl i)) J) (fromCols (evalEqZero_3 w (fun i => t (.inr i)) J) 0) 0
          (subA φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine submSystemSubEq d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (WordFamily.word _ J) (fun x => ?_) ?_
  · refine inlIff_6.trans (Sum.forall.trans (dirIffInl.trans ?_).symm)
    exact and_congr (inlIff_6 (X := fun i => X (.inl i))) (inlIff_6 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [subA, evalEqZero_3, detNeZero2, rectProd, matrixEq_384]
end WordMatrices
end APF
end
end

/- P.M17746 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace CSys
variable {C : CSys} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
/-- 由C.pow_mem推出C.scale恒等式。 -/
private theorem app8 (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatSys.sub45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩
/-- 由le_antisymm推出S'恒等式。 -/
private theorem sE16 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subA φ S = C.subA φ S') : S = S' :=
  le_antisymm (sBd hS hS' fun φ => h φ ▸ le_sup_left) (sBd hS' hS fun φ => h φ ▸ le_sup_left)
/-- 由scale_sup_scale推出C.subA恒等式。 -/
private theorem sub22 (t φ : ℝ) (hS : S ∈ C.C ι) : C.subA φ (C.scale t S) = C.scale t (C.subA (φ - t) S) :=
  C.scale_sup_scale t φ S hS
/-- 改写后证明C.subA恒等式。 -/
private theorem appEqSupEqLeftEq {φ : ℝ} (h : 0 ≤ φ) : C.subA φ C.o = C.o := by
  rw [subA, app8, sup_eq_left]
  simpa only [DepCondL.negZeroEq, SMS.Sub.nId] using DepCondL.antitoneGt (N := C.toLatSys) (ι := Unit) h
end CSys
namespace PreShift
variable {T : Type} [Preorder T] (τ : PreShift T)
namespace Real
variable {τ} (R : τ.Real)
/-- 由le_antisymm推出R.U恒等式。 -/
private theorem leAntisymmMonoEq_2 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)
/-- 化简后证明SMS.Sub.isUnitGtElim恒等式。 -/
private theorem submSystemEq_29 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SMS.Sub.isUnitGtElim v fun i => R.C.subA (φ i) (R.U (l i))) = SMS.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [SupLeSupLeLeft.matEqInl, h₁, h₂, CSys.subA, DepCondL.unfoldUniv, SMS.Sub.nId]
/-- 改写后证明R.C.toLatSys.logIdx恒等式。 -/
private theorem int7 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (CSys.tendstoGtInt hl)
    ((CSys.tendstoGtInt hl').congr fun φ => by rw [R.value, R.value, h])
end Real
/-- 改写后证明所需的a存在。 -/
theorem Real.subEqApp {τ : PreShift T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hsh : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.scale t (R.U (ψ g l)) := fun g t l => by
    rw [R.leAntisymmMonoEq_2 (shift g _ l), R.hEq6, neg_neg]
  have hIcoInclusion : ∀ t φ l, R.C.subA (φ + t) (R.C.scale t (R.U l)) = R.C.scale t (R.C.subA φ (R.U l)) := fun t φ l => by
    rw [CSys.sub22 _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.subEqApp (fun p : T × ℝ => R.C.subA p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.leAntisymmMonoEq_2 (one p.1)]) (fun g h p => by simp only [R.leAntisymmMonoEq_2 (mul g h p.1)])
    (fun g ρ κ _ _ v α hvAux => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submSystemEq_29 v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.hEq6, neg_neg, R.unitA]
      have e₂ := R.submSystemEq_29 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, hsh, R.leAntisymmMonoEq_2 (base g), R.unitA]
      rw [e₁, e₂]
      exact R.int7 _ (e₂ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.toLatSys.smsMem hvAux fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.unitA, CSys.appEqSupEqLeftEq le_rfl], fun g => by
      simp only [R.leAntisymmMonoEq_2 (base g), R.unitA, CSys.appEqSupEqLeftEq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.hEq6, neg_neg, hIcoInclusion], fun g => by simp only [hsh, hIcoInclusion]⟩
  refine ⟨a, fun g l => CSys.sE16 (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), CSys.subA, CSys.subA, a.sup g _ (R.mem l) _ (R.C.scaleC _ _ CSys.hSSIdMem),
    a.scale g _ _ CSys.hSSIdMem, a.o]
end PreShift
end APF
end
end

/- P.M12190 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 由expPos_2推出expAux_19为正。 -/
theorem valuePos_42 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := WordMatrices.expPos_2 u ϑ
/-- 由logBound_138推出对数的上界。 -/
theorem logBound_154 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  WordMatrices.logBound_138 hu ϑ
/-- 汇集m、S等数据。 -/
structure MatrixWindow (A : AGG) (σ : WordScale) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.StepGen (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))
namespace MatrixWindow
open AGG WordMatrices
variable {A : AGG} {σ : WordScale}
/-- 要求所需的g存在。 -/
def Le (l' l : MatrixWindow A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SMS.Sub.comap (l'.t J - l.t J * g J) ⊥
/-- 化简后证明WordMatrices.SmSmH2。 -/
private theorem cardGt2 (l : MatrixWindow A σ) : WordMatrices.SmSmH2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, WordMatrices.SmSmH2] using l.rank
/-- 逐点定义eval2。 -/
private abbrev eval2 (l : MatrixWindow A σ) : WordFamily A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.cardGt2⟩
/-- 改写后证明Le的等价刻画。 -/
private theorem aevalEqIff_2 {l' l : MatrixWindow A σ} : Le l' l ↔ MatrixFilterCond 0 l'.eval2 l'.t l.eval2 l.t := by
  refine exists_congr fun g => and_congr (by simp only [FilterExpCond, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [SMS.Sub.comapSmIff]
  simp only [SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
/-- 由l.norm.imp推出所需的c存在。 -/
private theorem existsNormImp (l : MatrixWindow A σ) : ∃ c, FilterExpCond σ c l.t := l.norm.imp fun _ => filterUpwardsLamBound
/-- 由aevalEqIff_2.2推出Le。 -/
theorem Le.reflA (l : MatrixWindow A σ) : Le l l := aevalEqIff_2.2 (.reflA _ _)
/-- 由aevalEqIff_2.2推出Le。 -/
theorem Le.trans {l₁ l₂ l₃ : MatrixWindow A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aevalEqIff_2.2 ((aevalEqIff_2.1 h).trans (aevalEqIff_2.1 h'))
/-- 给出Preorder的实例。 -/
instance : Preorder (MatrixWindow A σ) where
  le := Le
  le_refl := Le.reflA
  le_trans _ _ _ := Le.trans
/-- 由h.imp推出所需的c存在。 -/
theorem existsFilterSubmatrix {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      StepLog2 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ hJA k _ => hJA k _
/-- 逐点定义srMap。 -/
def srMap {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.StepGen (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) : MatrixWindow A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => reindexSp (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => sub16 _ (word J), rank, existsFilterSubmatrix norm⟩
/-- 由kGt推出所需的c存在。 -/
theorem filterLeMul2 (σ : WordScale) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := kGt σ _
/-- 化简后证明所需的c存在。 -/
theorem existsFilterMatrix (σ : WordScale) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
/-- 逐点定义midFldGt。 -/
def midFldGt (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : MatrixWindow A σ :=
  srMap (ι := fun _ => Unit) S (fun _ => 1) h (filterLeMul2 σ) (existsFilterMatrix σ)
/-- 逐点定义o。 -/
def o : MatrixWindow A σ := midFldGt (fun _ => ⊤) fun _ => sub24
/-- 由l.existsNormImp推出所需的c存在。 -/
theorem existsFilterExp (ϑ : ℝ) (l : MatrixWindow A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (expAux_19 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.existsNormImp
  ⟨_, h.smul (expGt_9 σ ϑ) 1 one_pos⟩
/-- 逐点定义mvPPoly2。 -/
def mvPPoly2 (ϑ : ℝ) (l : MatrixWindow A σ) : MatrixWindow A σ :=
  ⟨l.m, l.S, fun J => expAux_19 (σ.u J) ϑ • l.t J, l.word, l.rank, existsFilterExp ϑ l⟩
/-- 逐点定义valStrictBd。 -/
def valStrictBd (g : ℕ → renamingGroup MAI) (l : MatrixWindow A σ) : MatrixWindow A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => actApp _ (l.word J), l.rank, l.norm⟩
/-- 要求所需的φ存在。 -/
def WordCond (l : MatrixWindow A σ) : Prop := ∃ φ, mvPPoly2 (-φ) o ≤ l
/-- 改写后证明MatrixFilterCond。 -/
private theorem aevalEqTop_2 (φ : ℝ) :
    MatrixFilterCond 0 (mvPPoly2 (-φ) (o : MatrixWindow A σ)).eval2 (mvPPoly2 (-φ) o).t (WordFamily.top A σ Unit) (matrixAux_241 σ Unit φ) :=
  .ofForall (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SMS.Sub.xMemSub _, by
    rw [arithActionEq_34]
    exact (actE _ _ x).trans (congrArg _ ((arAct18 _ _ _ x).trans (arEqEval _)))⟩
/-- 改写后证明MatrixFilterCond。 -/
private theorem topAevalEq (φ : ℝ) :
    MatrixFilterCond 0 (WordFamily.top A σ Unit) (matrixAux_241 σ Unit φ) (mvPPoly2 (-φ) (o : MatrixWindow A σ)).eval2 (mvPPoly2 (-φ) o).t :=
  .ofForall (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SMS.Sub.xMemSub _, arAct10 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [arithActionEq_34]
      refine ((actE _ _ _).trans (congrArg _ ((arAct18 _ _ _ _).trans ?_))).symm
      exact arEqEval (R := ℚ) x⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
/-- 按条件分段定义sub87。 -/
def sub87 (ρ : Type) [Fintype ρ] (l : κ → MatrixWindow A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  dirSp (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
/-- 逐点定义matrixAux_418。 -/
def matrixAux_418 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expAux_19 (σ.u J) (-φ) • 1)
variable (d : ArakDeg A)
/-- 逐点定义r。 -/
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) : ℝ :=
  Fintype.card ρ * φ + ultralimit σ.𝒰 fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J
/-- 由smsSubmodules推出A.StepGen。 -/
theorem wordAux_4 (l : κ → MatrixWindow A σ) (J : ℕ) : A.StepGen (sub87 ρ l J) :=
  smsSubmodules (smsSub fun i => comapSmSub _ ((l i).word J)) sub24
/-- 逐点定义integralEqAevalEq。 -/
private abbrev integralEqAevalEq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) : ℕ → ℝ :=
  intE d (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)
/-- 用外延性验证d.ratDefect恒等式。 -/
private theorem matrixEq_554 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) (J : ℕ) :
    d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) = integralEqAevalEq d φ v l J := by
  have : sub87 ρ l J = (matrixGtTop ρ fun i => (l i).eval2).S J := by
    refine congrArg (dirSp · ⊤) (iInf_congr fun i => congrArg (SMS.Sub.comap · _) ?_)
    ext a p
    simp [selA]
  rw [this]
  rfl
/-- 化简后证明Tendsto。 -/
private theorem tendstoGtCard_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) :
    Tendsto (fun J => integralEqAevalEq d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).existsNormImp
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, matrixEq_554]
  exact tendstoGtIntegralEq_3 d (topMatrix_4 φ v) (topMatrix_3 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
/-- 由线性关系推出φ'的上界。 -/
private theorem heightBound_7 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → MatrixWindow A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → MatrixWindow A σ} (h : MatrixFilterCond a (matrixGtTop ρ fun i => (l' i).eval2) (subA φ' v' fun i => (l' i).t)
      (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.limBd d (fullAux_3 φ' v') (tendstoGtCard_2 d φ' v' l') (tendstoGtCard_2 d φ v l)]
/-- 化简后证明Tendsto。 -/
theorem tendstoGtMatrix_9 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) :
    Tendsto (fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [matrixEq_554] using tendstoGtCard_2 d φ v l
/-- 逐点验证valStrictBd恒等式。 -/
theorem actAppGt (g : ℕ → renamingGroup MAI) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) :
    r d φ v (fun i => valStrictBd g (l i)) = r d φ v l := by
  have sub : ∀ J, sub87 ρ (fun i => valStrictBd g (l i)) J = (A.act.hom (g J)).app _ (sub87 ρ l J) := fun J => by
    rw [sub87, sub87, SMS.Hom.app9, SMS.Hom.appEqTop, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (dirSp · ⊤) (((A.act.hom (g J)).appEqInf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).app_comap _ _
  refine congrArg (_ + ultralimit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.actEq_9 (g J) (wordAux_4 l J) _
end Family
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtMul {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendstoGt_13 (f := fun _ => 0) (fun ε hε => ?_) (SmSmH2.filterCondGtZero h) (by simp)
  filter_upwards [cLeMul σ 0 hε] with J hJA using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (valNonneg22 _)) hJA
/-- 由定义得MatrixFilterCond。 -/
private theorem aevalEq_293 (ϑ : ℝ) (l : MatrixWindow A σ) : MatrixFilterCond ϑ (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t l.eval2 l.t :=
  .squareAlt (X := l.eval2) (expGt_9 σ ϑ) fun _ => rfl
/-- 由squareAlt推出MatrixFilterCond。 -/
private theorem aevalEq_413 (ϑ : ℝ) (l : MatrixWindow A σ) : MatrixFilterCond (-ϑ) l.eval2 l.t (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t :=
  .squareAlt (X := l.eval2) (expGt_7 σ ϑ) fun _ => (inv_smul_smul₀ (valuePos_42 _ _).ne' _).symm
variable (d : ArakDeg A)
/-- 由aevalEqIff_2.2推出Monotone。 -/
theorem monotone6 (ϑ : ℝ) : Monotone (mvPPoly2 ϑ : MatrixWindow A σ → MatrixWindow A σ) :=
  fun _ _ h => aevalEqIff_2.2 ((aevalEqIff_2.1 h).smul _)
/-- 由线性关系推出mvPPoly2的上界。 -/
theorem addBd27 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : MatrixWindow A σ) : mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) ≤ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ∧ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ≤ mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) :=
  ⟨aevalEqIff_2.2 ((((aevalEq_293 sumSubtypeAddSumSubtype _).trans' (aevalEq_293 ϑ l)).trans' (aevalEq_413 (ϑ + sumSubtypeAddSumSubtype) l)).mono (by linarith)),
    aevalEqIff_2.2 ((((aevalEq_293 (ϑ + sumSubtypeAddSumSubtype) l).trans' (aevalEq_413 ϑ l)).trans' (aevalEq_413 sumSubtypeAddSumSubtype _)).mono (by linarith))⟩
/-- 由aevalEqIff_2.2推出mvPPoly2的上界。 -/
theorem lBd (l : MatrixWindow A σ) : mvPPoly2 0 l ≤ l := aevalEqIff_2.2 (aevalEq_293 0 l)
/-- 由aevalEqIff_2.2推出mvPPoly2的上界。 -/
theorem lBd2 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : MatrixWindow A σ) : l ≤ mvPPoly2 ϑ l := aevalEqIff_2.2 ((aevalEq_413 ϑ l).mono (neg_nonpos.2 h))
/-- 由线性关系推出两项为零。 -/
private theorem valueEqZero_546 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → MatrixWindow A σ}
    (h : ∀ i, FilterExpCond σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendstoGtCard_2 d φ v l
  have h₁ := (topMatrix_4 φ v).limBd d (fullTop φ) (tendstoGtIntegralEq_2 d φ) lim
  have h₂ := (topMatrix_3 (X := fun i => (l i).eval2) v h (neg_neg φ).le).limBd d (fullAux_3 φ v) lim
    (tendstoGtIntegralEq_2 d _)
  linarith
/-- 由valueEqZero_546推出两项为零。 -/
theorem valEqZero86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) :
    r d φ v l = 0 := valueEqZero_546 d v isEmptyElim
/-- 由线性关系推出φ'恒等式。 -/
theorem matEqCard3 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → MatrixWindow A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPPoly2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := fromColsGtInl (X := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).eval2)
    (t := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).t) h v (fun _ => aevalEqTop_2 φ) fun _ => topAevalEq φ
  linarith [heightBound_7 d (l := l) h₁, heightBound_7 d (l' := l) h₂]
/-- 用反证法证明差恒等式。 -/
theorem subE32 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ) :
    r d (φ - ϑ) v (fun i => mvPPoly2 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := heightBound_7 d (l := l) (l' := fun i => mvPPoly2 ϑ (l i)) (matrixGtTopMatrix (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_293 ϑ (l i)) (by linarith))
  have h₂ := heightBound_7 d (l := fun i => mvPPoly2 ϑ (l i)) (l' := l) (matrixGtTopMatrix (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_413 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
/-- 用外延性验证Matrix.fromBlocks恒等式。 -/
theorem matEqAdd7 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → MatrixWindow A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MatrixWindow A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, integralEqAevalEq d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J := by
    intro J
    refine (integralEqEq_16 d _ φ v 0 v' J).trans (.trans (congrArg (d.ratDefect _) ?_)
      (d.matEqAdd5 (WordFamily.word _ J) (WordFamily.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendstoGtCard_2 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))]
/-- 化简后证明乘积的上界。 -/
theorem mulBd37 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → MatrixWindow A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → MatrixWindow A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using heightBound_7 d (matrixGtTopMatrix (φ := φ) (φ' := φ) v q (fun i i' hq => aevalEqIff_2.1 (h i i' hq)) (sub_self φ).le)
/-- 逐点验证和式的上界。 -/
theorem addLeMat3 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → MatrixWindow A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MatrixWindow A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have triA : FilterCond_4 σ (fun J => integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J)
      (integralEqAevalEq d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [integralEqAevalEq, integralEqAevalEq, integralEqAevalEq, funext (integralEqEq_16 d _ φ v w v')]
    exact integralEqGt d _ (fullAux_3 φ v) (fullAux_3 φ v')
  have := triA.limBd (by simpa only [add_div] using (tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))
    (tendstoGtCard_2 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
/-- 用反证法证明乘积的上界。 -/
theorem mulBd36 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → MatrixWindow A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → MatrixWindow A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := addLeMat3 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := mulBd37 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (filterCondIntegralEq d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).limBd
    (tendstoGtCard_2 d φ _ l) (tendstoGtCard_2 d φ _ l)
  have h₄ := mulBd37 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := matEqAdd7 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [valEqZero86 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtBot (l : MatrixWindow A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.existsNormImp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (valueEqZero_546 d _ fun _ => hc.mono (le_neg.1 hφ)).symm
/-- 逐点定义liEqInl。 -/
def liEqInl (σ : WordScale) : PreShift (MatrixWindow A σ) where
  o := o
  sh := mvPPoly2
  monotone6 := monotone6
  addBd27 := addBd27
  lBd := lBd
  lBd2 := lBd2
  r φ := fun v l => r d φ v l
  valEqZero86 := valEqZero86 d
  matEqCard3 := matEqCard3 d
  subE32 := subE32 d
  matEqAdd7 := matEqAdd7 d
  mulBd37 := mulBd37 d
  mulBd36 := mulBd36 d
  addLeMat3 := addLeMat3 d
  tendstoGtBot := tendstoGtBot d
variable {d} (R : (liEqInl d σ).Real)
/-- 逐点验证所需的a存在。 -/
theorem subEqApp : ∃ a : R.C.Action (ℕ → renamingGroup MAI), ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l) := by
  refine R.subEqApp valStrictBd (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => actAppGt d g φ
  · simp only [valStrictBd, Pi.one_apply, A.act.one]
  · simp only [valStrictBd, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [liEqInl, valStrictBd, o, midFldGt, srMap]
    congr
    exact funext fun J => ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).appEqTop)
/-- 由h.imp推出所需的φ存在。 -/
private theorem WordCond.topBound_14 {l : MatrixWindow A σ} (h : l.WordCond) :
    ∃ φ, mvPPoly2 (-φ) o ≤ l ∧ MatrixFilterCond 0 (WordFamily.top A σ Unit) (matrixAux_241 σ Unit φ) l.eval2 l.t :=
  h.imp fun φ hφ => ⟨hφ, (topAevalEq φ).trans (aevalEqIff_2.1 hφ)⟩
/-- 由hφ推出l.S恒等式。 -/
theorem WordCond.subEqTop_9 {l : MatrixWindow A σ} (h : l.WordCond) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.topBound_14
  hφ.smMem2 (fullTop φ)
/-- 用外延性验证属于R.C.L。 -/
theorem WordCond.U {l : MatrixWindow A σ} (h : l.WordCond) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale (-φ) R.C.o) ∧
    Tendsto (fun J => d.ratDefect (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.topBound_14
  obtain ⟨c, hc⟩ := l.existsNormImp
  have hMemEq : R.C.o ∈ R.C.C Unit := R.unitA ▸ R.mem _
  have hWord_2 : ∀ ψ, R.U (mvPPoly2 (-ψ) o) = R.C.scale ψ R.C.o := fun ψ => by
    rw [← R.unitA]
    exact (R.hEq6 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.scale φ R.C.o ≤ R.U l := hWord_2 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.scale (-c) R.C.o :=
    hWord_2 (-c) ▸ R.mono (aevalEqIff_2.2 ((hc.topMatrix (X := l.eval2)).trans (topAevalEq (-c))))
  have shift13 : R.C.subA φ (R.U l) = R.U l := by rwa [CSys.subA, CSys.nId, sup_eq_left]
  refine ⟨shift13 ▸ R.C.sup_scale_mem_L φ _ (R.mem l), ⟨max φ c, (CSys.subNonnegLe (le_max_left _ _) hMemEq).trans low,
    high.trans (CSys.subNonnegLe (neg_le_neg (le_max_right _ _)) hMemEq)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : SMS.Sub.isUnitGtElim v (fun _ => R.U l) = R.U l := by
    rw [SMS.Sub.isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
    exact SMS.Sub.matEqS (R.U l)
  have one : ∀ J, rectProd (X := l.eval2) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [rectProd, v]
  have up := (MatrixFilterCond.ofeqA fun J => (one J).symm).trans
    (singleEq_46 (X := fun _ => l.eval2) (t := fun _ => l.t) φ v ())
  have down := matGt10 (X := fun _ => l.eval2) (t := fun _ => l.t) (v := v) (fun _ => .ofeqA one) floor
  rw [← shift13, ← span, R.value]
  exact tendstoGt_13 (down.integralEq_7 d (fullAux_3 φ v)) (up.integralEq_7 d (floor.smMem2 (fullTop φ)))
    (tendstoGtCard_2 d φ v fun _ => l)
end MatrixWindow
end APF
end
end

/- P.M14304 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale}
section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
/-- 逐点验证属于reindexSp。 -/
theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, APF.arAct A.M.W (reindexMat ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [arEqSum, reindexMat, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩
/-- 用外延性验证d.ratDefect恒等式。 -/
theorem submSystemSubEq (d : ArakDeg A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.StepGen S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.ratDefect S' t' = d.ratDefect S t := by
  have h₁ : S' = reindexSp e S := SMS.Sub.ext fun x => (hm x).trans iffSub.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl κ) hS]
/-- 要求属于S.1。 -/
def NullH (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, APF.arAct A.M.W g x ∈ S.1 ∧ APF.arAct A.M.W t' x = APF.arAct A.M.W t (APF.arAct A.M.W g x)
variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}
/-- 改写后证明NullH的等价刻画。 -/
theorem nullCondIffSub {g : Matrix ι ι' ℚ} : NullH g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SMS.Sub.comap (t' - t * g) ⊥ := by
  rw [SMS.Sub.comapSmIff]
  simp only [NullH, SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
/-- 逐点验证NullH的等价刻画。 -/
theorem nullCondIff_2 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    NullH g (reindexSp e S') (t'.submatrix id e.symm) S t ↔ NullH (g.submatrix id e) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx
/-- 化简后证明NullH的等价刻画。 -/
theorem nullCondIff_3 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    NullH g S' t' (reindexSp e S) (t.submatrix id e.symm) ↔ NullH (g.submatrix e id) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm
section BelowA
variable {ι ι' κ κ' : ℕ → Type}
/-- 要求StepLog2。 -/
def MatDer (σ : WordScale) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))
/-- 验证σ.u为正。 -/
theorem atTopA (σ : WordScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoGtHyperfilter.eventually_gt_atTop 0
/-- 沿滤子验证MatDer。 -/
theorem filterUpwardsAtTop {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : MatDer σ g := by
  intro ε hε
  filter_upwards [atTopA σ] with J hJA k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))
/-- 化简后证明MatDer。 -/
theorem selGt (f : ∀ J, ι J → ι' J) : MatDer σ fun J => selA ℚ (f J) :=
  filterUpwardsAtTop fun J k i => by unfold selA; split_ifs <;> simp
/-- 化简后证明MatDer。 -/
theorem matrixGt_11 : MatDer σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := filterUpwardsAtTop fun J k i => by simp
/-- 化简后证明MatDer。 -/
theorem MatDer.exAlgClos {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) : MatDer σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hJA k i => by simpa using hJA k i
/-- 沿滤子验证MatDer。 -/
theorem MatDer.matrixGt_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatDer σ g)
    (h' : MatDer σ g') : MatDer σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hJA hJ' k i
  cases k with
  | inl k => exact hJA k i
  | inr k => exact hJ' k i
/-- 由hε推出MatDer。 -/
theorem MatDer.submatrixGt {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : MatDer σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ hJA _ _ => hJA _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]
/-- 要求所需的g存在。 -/
def BelowA (σ : WordScale) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, MatDer σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), NullH (g J) (S' J) (t' J) (S J) (t J)
/-- 化简后证明l'的上界。 -/
theorem belowIff_5 {l' l : MatrixWindow A σ} : l' ≤ l ↔ BelowA σ l'.S l'.t l.S l.t := by
  simp only [BelowA, nullCondIffSub]
  rfl
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}
/-- 化简后证明BelowA的等价刻画。 -/
theorem belowIff_6 (e : ∀ J, ι' J ≃ κ' J) :
    BelowA σ (fun J => reindexSp (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun _ => id) fun J => e J, h.mono fun J => (nullCondIff_2 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun _ => id) fun J => (e J).symm, h.mono fun J hJA => (nullCondIff_2 (e J)).2 ?_⟩
    simpa using hJA
/-- 化简后证明BelowA的等价刻画。 -/
theorem belowIff_9 (e : ∀ J, ι J ≃ κ J) :
    BelowA σ S' t' (fun J => reindexSp (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun J => e J) fun _ => id, h.mono fun J => (nullCondIff_3 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun J => (e J).symm) fun _ => id, h.mono fun J hJA => (nullCondIff_3 (e J)).2 ?_⟩
    simpa using hJA
/-- 由trans推出srMap的上界。 -/
theorem belowIff_3 {w r n} {l : MatrixWindow A σ} : srMap S t w r n ≤ l ↔ BelowA σ S t l.S l.t :=
  belowIff_5.trans (belowIff_6 _)
/-- 由trans推出srMap的上界。 -/
theorem belowIff_7 {w r n} {l : MatrixWindow A σ} : l ≤ srMap S t w r n ↔ BelowA σ l.S l.t S t :=
  belowIff_5.trans (belowIff_9 _)
/-- 由trans推出srMap的上界。 -/
theorem belowIff_4 {w r n w' r' n'} : (srMap S' t' w' r' n' : MatrixWindow A σ) ≤ srMap S t w r n ↔ BelowA σ S' t' S t :=
  belowIff_3.trans (belowIff_9 _)
/-- 由trans推出mvPPoly2的上界。 -/
theorem belowIff {φ : ℝ} {l : MatrixWindow A σ} : mvPPoly2 (-φ) o ≤ l ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => expAux_19 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)
/-- 由belowIff.trans推出mvPPoly2的上界。 -/
theorem belowIff_2 {φ : ℝ} {w r n} : mvPPoly2 (-φ) o ≤ (srMap S t w r n : MatrixWindow A σ) ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) S t :=
  belowIff.trans (belowIff_9 _)
/-- 由d.submatId6推出d.ratDefect恒等式。 -/
theorem equivFinEquivEq (d : ArakDeg A) {w r n} (J : ℕ) :
    d.ratDefect ((srMap S t w r n : MatrixWindow A σ).S J) ((srMap S t w r n : MatrixWindow A σ).t J) = d.ratDefect (S J) (t J) :=
  d.submatId6 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end BelowA
section Window
variable {κ : Type} [Fintype κ]
/-- 逐点验证属于sub87。 -/
theorem inlIff4 (l : κ → MatrixWindow A σ) (J : ℕ) (x) :
    x ∈ (sub87 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [sub87, SMS.Sub.dirIffInl, ← Finset.inf_univ_eq_iInf, and_iff_left (SMS.Sub.xMemSub _)]
  refine (SMS.Sub.infIff (M := A.M.toSMS)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SMS.Sub.sysActIff.trans ?_
  congr! 1
  funext a
  simp [APF.arAct]
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 用外延性验证Tendsto。 -/
theorem tendstoGtMatrix_20 (φ : ℝ) (l : κ → MatrixWindow A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SMS.Sub.isUnitGtElim (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => SMS.Sub.matEqS (R.U (l i)) ▸ congrArg (SMS.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendstoGtMatrix_9 d φ _ l).congr fun J => ?_
  congr 1
  refine (submSystemSubEq d ((e J).sumCongr (Equiv.refl Unit)) (wordAux_4 l J) (fun x => ?_) ?_).symm
  · rw [inlIff4, SMS.Sub.dirIffInl, and_iff_left (SMS.Sub.xMemSub _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixAux_418, ht, Matrix.fromCols]
/-- 逐点验证Tendsto。 -/
theorem tendstoGtMatrix_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U (srMap S t w r n))))) := by
  have h := tendstoGtMatrix_20 R φ (fun _ : Unit => srMap S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ iffSub.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm
/-- 改写后证明Tendsto。 -/
theorem tendstoGtMatrix_11 (φ : ℝ) (l l' : MatrixWindow A σ) :
    Tendsto (fun J => d.ratDefect (dirSp (dirSp (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendstoGtMatrix_20 R φ (fun b => cond b l l') e (fun J => dirSp (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window
end MatrixWindow
end APF
namespace APF.WordScale
export APF.MatrixWindow (atTopA)
end APF.WordScale
end
end

/- P.M37816 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale}
/-- 由线性关系推出所需的c存在。 -/
theorem filterLeMul_4 (l l' : MatrixWindow A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith
/-- 借助单调性证明所需的c存在。 -/
theorem existsFilterMatrix_2 (l l' : MatrixWindow A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.atTopA] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)
/-- 化简后证明所需的c存在。 -/
theorem existsFilterMatrix_3 (l l' : MatrixWindow A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i
/-- 逐点定义xGtCols。 -/
def xGtCols (l l' : MatrixWindow A σ) : MatrixWindow A σ :=
  srMap (fun J => dirSp (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => smsSubmodules (l.word J) (l'.word J)) (filterLeMul_4 l l') (existsFilterMatrix_2 l l')
/-- 由dirSp构造subAux_158。 -/
def subAux_158 (l l' : MatrixWindow A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  dirSp (l.S J) (l'.S J) ⊓ SMS.Sub.comap (Matrix.fromCols (l.t J) (l'.t J)) ⊥
/-- 改写后证明属于subAux_158。 -/
theorem inlIff_5 {l l' : MatrixWindow A σ} {J : ℕ} {x} : x ∈ (subAux_158 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      APF.arAct A.M.W (l.t J) (x ∘ .inl) + APF.arAct A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [subAux_158, SMS.Sub.iffIff, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6]
  rfl
/-- 由smsInf推出A.StepGen。 -/
theorem wordAux_5 (l l' : MatrixWindow A σ) (J : ℕ) : A.StepGen (subAux_158 l l' J) :=
  smsInf (smsSubmodules (l.word J) (l'.word J)) (comapSmSub _ sub21)
/-- 逐点定义cellLeExp。 -/
def cellLeExp (l l' : MatrixWindow A σ) : MatrixWindow A σ :=
  srMap (subAux_158 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (wordAux_5 l l') (filterLeMul_4 l l') (existsFilterMatrix_3 l l')
/-- 改写后证明xGtCols的上界。 -/
theorem lBound_4 (l l' : MatrixWindow A σ) : l ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, (selGt fun _ => id).matrixGt_20 matrixGt_11, .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩
/-- 改写后证明l'的上界。 -/
theorem belowIffMatrixGtLe (l l' : MatrixWindow A σ) : l' ≤ xGtCols l l' :=
  belowIff_7.2 ⟨_, matrixGt_11.matrixGt_20 (selGt fun _ => id), .of_forall fun J x hx => by
    rw [arEqElim, arAct7, arEqZero, arAct6]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩
/-- 改写后证明cellLeExp的上界。 -/
theorem lBound_13 (l l' : MatrixWindow A σ) : cellLeExp l l' ≤ l :=
  belowIff_3.2 ⟨_, (selGt fun _ => .inl).exAlgClos, .of_forall fun J x hx => by
    rw [arAct11, arAct7, arAct6, arEqZero, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (inlIff_5.1 hx).1.1, eq_neg_of_add_eq_zero_right (inlIff_5.1 hx).2⟩⟩
/-- 改写后证明cellLeExp的上界。 -/
theorem belowIffSelGtLe (l l' : MatrixWindow A σ) : cellLeExp l l' ≤ l' :=
  belowIff_3.2 ⟨_, selGt fun _ => .inr, .of_forall fun J x hx => by
    rw [arAct7, arAct6, arEqZero, zero_add]
    exact ⟨(inlIff_5.1 hx).1.2, rfl⟩⟩
/-- 由h.imp推出l'.WordCond。 -/
theorem WordCond.mono {l l' : MatrixWindow A σ} (h : l.WordCond) (le : l ≤ l') : l'.WordCond :=
  h.imp fun _ hφ => hφ.trans le
/-- 改写后证明MatrixWindow。 -/
theorem negZeroLBound : (o : MatrixWindow A σ).WordCond := ⟨0, by rw [neg_zero]; exact lBd o⟩
/-- 化简后证明mvPPoly2的上界。 -/
theorem lBoundSubNonnegLe (l : MatrixWindow A σ) {ϑ sumSubtypeAddSumSubtype : ℝ} (h : ϑ ≤ sumSubtypeAddSumSubtype) : mvPPoly2 ϑ l ≤ mvPPoly2 sumSubtypeAddSumSubtype l :=
  (lBd2 (sumSubtypeAddSumSubtype - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (addBd27 ϑ (sumSubtypeAddSumSubtype - ϑ) l).1)
/-- 沿滤子验证cellLeExp。 -/
theorem WordCond.cellLeExp {l l' : MatrixWindow A σ} (h : l.WordCond) (h' : l'.WordCond) : (cellLeExp l l').WordCond := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := belowIff.1 ((lBoundSubNonnegLe o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', belowIff_2.2 ⟨_, hg.exAlgClos.matrixGt_20 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [arEqElim, arAct11, inlIff_5, arAct6, arEqZero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩
/-- 用外延性验证交恒等式。 -/
theorem submSystemEqMatrix_3 (d : ArakDeg A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) (hS' : A.StepGen S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.ratDefect S t + d.ratDefect S' t' - d.ratDefect (dirSp S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have arithActionEq_36 : ∀ x, APF.arAct A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [arAct6, arEqZero, arEqEval, zero_add]
  have wK : A.StepGen K := smsInf (smsSubmodules hS hS') (comapSmSub _ sub21)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have gEqInl : (K.map pr : A.M.Sub ι') = S' := by
    refine SMS.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, arithActionEq_36]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -APF.arAct A.M.W t' y ∈ (S.map t).1 := ht ▸ SMS.Sub.xMemSub _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, SMS.Sub.sysActIff.2 (SMS.Sub.subIff3.2 ?_)⟩, arithActionEq_36 _⟩
      rw [arAct6]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ SMS.Sub.comap (t' * pr) ⊥ = dirSp (S ⊓ SMS.Sub.comap t ⊥) (S' ⊓ SMS.Sub.comap t' ⊥) := by
    refine SMS.Sub.ext fun x => ?_
    simp only [hK, SMS.Sub.iffIff, SMS.Sub.dirIffInl, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct6, arActE, arithActionEq_36]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.StepGen X → A.StepGen X' → d.ratDefect (dirSp X X') pr = 0 := by
    intro X X' hX hX'
    have := d.matEqSubmSys hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.valEqZero62 hX (by simp), d.valEqZero62 (smsSubmodules hX hX') (by simp),
      SMS.Sub.comapEqTop, inf_top_eq] at this
    linarith
  have h₁ := d.matEqSubmSys hS hS' t t' (ht ▸ le_top)
  have h₂ := d.smsEqSub2 wK t' pr
  rw [ker, zero (smsInf hS (comapSmSub _ sub21)) (smsInf hS' (comapSmSub _ sub21)), gEqInl, mul] at h₂
  linarith
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
set_option maxHeartbeats 800000 in
/-- 由le推出R.U恒等式。 -/
theorem supLeMonoEq (l l' : MatrixWindow A σ) : R.U (xGtCols l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (xGtCols l l') := sup_le (R.mono (lBound_4 l l')) (R.mono (belowIffMatrixGtLe l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (CSys.sBd (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.subA φ (R.U (xGtCols l l'))) ?_)
  have intE : _ = R.C.toLatSys.logIdx (R.C.subA φ (R.U (xGtCols l l'))) :=
    tendsto_nhds_unique (tendstoGtMatrix_11 R φ l l') (tendstoGtMatrix_6 R φ)
  exact congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
    (a := ⟨_, R.C.sup_scale_mem_L φ _ mem⟩) (b := ⟨_, R.C.sup_scale_mem_L φ _ (R.mem _)⟩) (sup_le_sup_right le _) intE.ge)
/-- 沿滤子验证R.U恒等式。 -/
theorem leInfMonoEq {l l' : MatrixWindow A σ} (h : l.WordCond) (h' : l'.WordCond) : R.U (cellLeExp l l') = R.U l ⊓ R.U l' := by
  have le : R.U (cellLeExp l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (lBound_13 l l')) (R.mono (belowIffSelGtLe l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, hMonoLBound⟩ := (h.mono (lBound_4 l l')).U R
  obtain ⟨hWord_4, -, colEqInl⟩ := (h.cellLeExp h').U R
  have intE := tendsto_nhds_unique colEqInl (((lim.add lim').sub hMonoLBound).congr' ?_)
  · have val_sup_add_val_inf := LatSys.add78 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [supLeMonoEq] at intE
    refine congrArg Subtype.val (RLat.aEqB3 (L := R.C.L Unit)
      (a := ⟨_, hWord_4⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' val_sup_add_val_inf).le.trans intE.ge
  · filter_upwards [h.subEqTop_9] with J hJA
    rw [cellLeExp, xGtCols, equivFinEquivEq, equivFinEquivEq, subAux_158, submSystemEqMatrix_3 d (l.word J) (l'.word J) _ hJA, sub_div, add_div]
/-- 改写后证明valStrictBd的上界。 -/
theorem monoActLe (g : ℕ → renamingGroup MAI) {l l' : MatrixWindow A σ} (h : l ≤ l') : valStrictBd g l ≤ valStrictBd g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J hJA => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).app_map _ _).ge.trans ((A.act.hom (g J)).mono hJA.1)
  · refine ((A.act.hom (g J)).mono hJA.2).trans_eq ?_
    rw [SMS.Hom.app_comap, SMS.Hom.appEqBot]
    rfl
/-- 逐点验证valStrictBd恒等式。 -/
theorem actEq_7 (g : ℕ → renamingGroup MAI) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    (valStrictBd g (midFldGt S h) : MatrixWindow A σ) = midFldGt (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => actApp _ (h J) := by
  simp only [valStrictBd, midFldGt, srMap]
  congr
  exact funext fun J => (A.act.hom (g J)).app_map _ _
/-- 改写后证明valStrictBd恒等式。 -/
theorem oEq (g : ℕ → renamingGroup MAI) : (valStrictBd g o : MatrixWindow A σ) = o := by
  rw [o, actEq_7]
  simp only [SMS.Hom.appEqTop]
end MatrixWindow
end APF
end
end

/- P.M06998 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 化简后证明expAux_19至多为一。 -/
theorem oneBound_193 (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : expAux_19 u (-φ) ≤ 1 := by
  unfold expAux_19
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))
/-- 由const_div_atTop推出Tendsto。 -/
theorem WordScale.tendstoGt_6 (σ : WordScale) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tendstoGtHyperfilter.const_div_atTop c
/-- 借助单调性证明Tendsto。 -/
theorem WordScale.tendstoGt_31 (σ : WordScale) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendstoGt_6 c))
  filter_upwards [h, σ.atTopA] with J hJA pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr
/-- 沿滤子验证Tendsto。 -/
theorem WordScale.tendstoGtLog_10 (σ : WordScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendstoGt_31 (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.atTopA.mono fun J hJA => logBound_154 hJA.le ϑ)
  filter_upwards [σ.atTopA] with J hJA using (mul_div_cancel_right₀ _ hJA.ne').symm
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale}
/-- 整理多项式得对数的上界。 -/
theorem subMatrix_3 (d : ArakDeg A) {S : A.M.Sub Unit} (hS : A.StepGen S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FMS.rank S) * Real.log n| ≤ 3 * lamBinEnt 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have intE : ∀ {U : A.M.Sub Unit}, A.StepGen U → d.ratDefect U (n • (1 : Matrix Unit Unit ℚ)) = FMS.rank U * Real.log n :=
    fun hU => by rw [d.add31 hU _ h₀.ne', d.matEqZero11 hU, SMS.Sub.matEqS, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.ratDefect (dirSp S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.ratDefect (dirSp (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    submSystemSubEq d (Equiv.sumComm _ _) (smsSubmodules sub24 hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.matLeCard2 (t := n • (1 : Matrix Unit Unit ℚ)) sub24
    (by rw [SMS.Sub.smulSmulEq unit, SMS.Sub.matEqS]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [ArakDeg.suppGtLog, top_inf_eq, SMS.Sub.comapSm6 unit, SMS.Sub.comapIffVal4, intE hS, intE sub24,
    ← swap] at key
  have mass : FMS.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring
/-- 改写后证明midFldGt的上界。 -/
theorem selOfForallLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (le : ∀ J, S J ≤ S' J) : (midFldGt S h : MatrixWindow A σ) ≤ midFldGt S' h' :=
  belowIff_4.2 ⟨fun _ => selA ℚ id, selGt _, .of_forall fun J x hx => by
    rw [arAct7]
    exact ⟨le J hx, rfl⟩⟩
/-- 由selOfForallLe推出midFldGt的上界。 -/
theorem oBound {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : (midFldGt S h : MatrixWindow A σ) ≤ o :=
  selOfForallLe h _ fun _ => le_top
/-- 改写后证明Tendsto。 -/
theorem tendstoGt9 (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => FMS.rank (S J))) :=
  tendstoTendstoGt σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FMS.valNonneg5 _), ← A.mass]
    exact FMS.powSucc le_top)
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 改写后证明R.U的上界。 -/
theorem closedMonoLe {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.U (midFldGt S h) ≤ R.C.o.pow Unit := by
  rw [CSys.nId, ← R.unitA]
  exact R.mono (oBound h)
/-- 整理多项式得R.C.normLeN恒等式。 -/
theorem mulEq_497 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.normLeN (R.U (midFldGt S h)) φ = φ * ultralimit σ.𝒰 fun J => FMS.rank (S J) := by
  have lim := σ.tendstoGt_31 (a := (1 - ultralimit σ.𝒰 fun J => FMS.rank (S J)) * -φ) ?_
    (.of_forall fun J => subMatrix_3 d (h J) (valuePos_42 (σ.u J) (-φ)) (oneBound_193 _ hφ))
  · have intE := tendsto_nhds_unique (tendstoGtMatrix_6 R φ (w := h) (r := filterLeMul2 σ) (n := existsFilterMatrix σ)) lim
    have hPrimrecSuccEqZero_10 := R.C.pow_mem Unit
    rw [CSys.normLeN, ← MSys.relE, CSys.relEqIntegralEq (R.C.sup_scale_mem_L φ _ (R.mem _))
      (CSys.hSTendstoMem φ hPrimrecSuccEqZero_10) le_sup_right, CSys.intE6 φ hPrimrecSuccEqZero_10, LatSys.intEqZero]
    refine (congrArg (· - _) intE).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendstoGt9 S)).mul (σ.tendstoGtLog_10 (-φ))
/-- 由mulEq_497推出R.C.locRank恒等式。 -/
theorem mulEqZeroLeOneGt {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) :
    R.C.locRank (R.U (midFldGt S h)) = ultralimit σ.𝒰 fun J => FMS.rank (S J) :=
  (mulEq_497 R h zero_le_one).trans (one_mul _)
/-- 改写后证明R.C.IsPure。 -/
theorem closedMem_2 {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) : R.C.IsPure (R.U (midFldGt S h)) :=
  (CSys.mul63 (R.mem _) (closedMonoLe R h)).2 fun φ hφ => by rw [mulEq_497 R h hφ, mulEqZeroLeOneGt]
/-- 改写后证明交恒等式。 -/
theorem closedMemMonoGt {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (midFldGt (fun J => S J ⊓ S' J) fun J => smsInf (h J) (h' J)) = R.U (midFldGt S h) := by
  refine (closedMem_2 R _).sId3 (closedMem_2 R h) (R.mono (selOfForallLe _ _ fun _ => inf_le_left)) ?_
  rw [mulEqZeroLeOneGt, mulEqZeroLeOneGt]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendstoGt9 S).sub (tendstoGt9 fun J => S J ⊓ S' J)) e)).le
end MatrixWindow
end APF
end
end

/- P.M38286 -/
/- 通过矩阵描述子模序列，比较其秩与极限。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace MatrixWindow
open AGG
variable {A : AGG} {σ : WordScale} {d : ArakDeg A} (R : (liEqInl d σ).Real)
/-- 由closedMem_2推出R.C.IsPure等条件同时成立。 -/
theorem tendstoGt_14 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) :
    R.C.IsPure (R.U (midFldGt S h)) ∧ Tendsto (fun J => FMS.rank (S J)) σ.𝒰 (𝓝 (R.C.locRank (R.U (midFldGt S h)))) :=
  ⟨closedMem_2 R h, mulEqZeroLeOneGt R h ▸ tendstoGt9 S⟩
/-- 由closedMemMonoGt推出R.U的上界。 -/
theorem monoInfLeRightLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.StepGen (S J)) (h' : ∀ J, A.StepGen (S' J))
    (e : Tendsto (fun J => RLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) : R.U (midFldGt S h) ≤ R.U (midFldGt S' h') :=
  (closedMemMonoGt R h h' e).ge.trans (R.mono (selOfForallLe _ _ fun _ => inf_le_right))
/-- 由xGtCols推出所需的l''存在。 -/
theorem lId3 {l : MatrixWindow A σ} (h : l.WordCond) (l' : MatrixWindow A σ) :
    ∃ l'' : MatrixWindow A σ, l''.WordCond ∧ R.U l'' = R.U l ⊔ R.U l' :=
  ⟨xGtCols l l', h.mono (lBound_4 l l'), supLeMonoEq R l l'⟩
/-- 由cellLeExp推出所需的l''存在。 -/
theorem valEqS {l l' : MatrixWindow A σ} (h : l.WordCond) (h' : l'.WordCond) :
    ∃ l'' : MatrixWindow A σ, l''.WordCond ∧ R.U l'' = R.U l ⊓ R.U l' :=
  ⟨cellLeExp l l', h.cellLeExp h', leInfMonoEq R h h'⟩
/-- 由线性关系推出mvPPoly2。 -/
theorem WordCond.mvPPoly2 {l : MatrixWindow A σ} (h : l.WordCond) (ϑ : ℝ) : (mvPPoly2 ϑ l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, (lBoundSubNonnegLe o (by linarith)).trans ((addBd27 (-φ) ϑ o).2.trans (monotone6 ϑ hφ))⟩
/-- 由hφ推出valStrictBd。 -/
theorem WordCond.valStrictBd {l : MatrixWindow A σ} (h : l.WordCond) (g : ℕ → renamingGroup MAI) : (valStrictBd g l).WordCond := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, oEq (A := A) (σ := σ) g ▸ monoActLe g hφ⟩
/-- 由MatrixWindow构造pointsCore。 -/
def pointsCore : Set R.C.X := {x | ∃ l : MatrixWindow A σ, l.WordCond ∧ x.pt.1 = R.U l}
/-- 由定义得R.C.DerMid。 -/
private theorem midNumbers : R.C.DerMid {n | ∃ l : MatrixWindow A σ, l.WordCond ∧ n = R.U l} where
  mem := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).1
  bdd := by rintro _ ⟨l, h, rfl⟩; exact (h.U R).2.1
  sup := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', -, rfl⟩; exact (lId3 R h l').imp fun _ e => ⟨e.1, e.2.symm⟩
  inf := by rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩; exact (valEqS R h h').imp fun _ e => ⟨e.1, e.2.symm⟩
  scale := by rintro _ ⟨l, h, rfl⟩ ϑ; exact ⟨_, h.mvPPoly2 (-ϑ), (neg_neg ϑ ▸ R.hEq6 (-ϑ) l :).symm⟩
  ne := ⟨_, o, negZeroLBound, rfl⟩
/-- 由midNumbers推出ClNonemp。 -/
theorem closurePoints : ClNonemp (closure (pointsCore R)) := (midNumbers R).closureMembership_2
/-- 由midNumbers推出属于closure。 -/
theorem xMemClosure {x : R.C.X} (hx : x ∈ closure (pointsCore R)) (h0 : R.C.toLatSys.logIdx x.pt.1 = 0) :
    x ∈ closure {x' ∈ pointsCore R | R.C.toLatSys.logIdx x'.pt.1 = 0} :=
  (midNumbers R).xMemClosure hx h0
variable {𝔏 : Type} [CRL 𝔏] (𝔘 : CRL.UFProd σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
/-- 改写后证明totalRank为一。 -/
theorem oneEq_196 : totalRank 𝔏 = 1 := by
  rw [totalRank, ← 𝔘.idealIncEqTop]
  exact tendsto_nhds_unique (𝔘.tendstoGtTop8 ⊤) (tendsto_const_nhds.congr fun _ => A.mass.symm)
/-- 由定义得所需的S'存在。 -/
theorem subEqS (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.StepGen (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' word opTgt using fun J : ℕ => A.dense Unit (S₀ J) (1 / ((J : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨S', word, (RLat.aEqB5 (tendsto_nhds_unique (𝔘.tendstoGtStep2 S₀ S') ?_)).symm⟩
  exact squeeze_zero (fun _ => RLat.valNonneg8 _ _) (fun J => (opTgt J).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left σ.le)
/-- 由rep推出所需的realize存在。 -/
theorem sub26 : ∃ grpOver : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.IsPure (grpOver S)) ∧ (∀ S, R.C.locRank (grpOver S) = val S) ∧
    ∀ S (h : ∀ J, A.StepGen (S J)), grpOver (𝔘.cls S) = R.U (midFldGt S h) := by
  choose rep word cls using subEqS 𝔘
  refine ⟨⟨fun S => R.U (midFldGt (rep S) (word S)), fun S S' le => ?_⟩, fun S => (tendstoGt_14 R _ _).1, fun S => ?_,
    fun S h => le_antisymm ?_ ?_⟩
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (by rwa [cls, cls]))
  · exact (tendsto_nhds_unique (tendstoGt_14 R _ (word S)).2 (𝔘.tendstoGtTop8 (rep S))).trans (congrArg val (cls S))
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).le)
  · exact monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (cls _).ge)
/-- 由GeoPlace.placeAux_4构造placeAux_13。 -/
def placeAux_13 : GeoPlace 𝔏 := GeoPlace.placeAux_4 R.C (oneEq_196 𝔘) (sub26 R 𝔘).choose (sub26 R 𝔘).choose_spec.1
  (sub26 R 𝔘).choose_spec.2.1
/-- 由定义得所需的l存在。 -/
private theorem placeEq_7 (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale (-β) ((placeAux_13 R 𝔘).realize S) = R.U l := by
  obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
  exact ⟨mvPPoly2 β (midFldGt S h), (congrArg (R.C.scale (-β)) ((sub26 R 𝔘).choose_spec.2.2 S h)).trans (R.hEq6 β _).symm⟩
/-- 化简后证明属于closure。 -/
private theorem placeMemClosure_2 {y : L2F 𝔏} (hy : (Set.range y.step).Finite) {r : ℝ} (hr : y.LowS r) :
    (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (pointsCore R) := by
  have lub := (placeAux_13 R 𝔘).isLUB_realizeFilt y hy
  have low : R.U (mvPPoly2 (-r) o) ≤ ((placeAux_13 R 𝔘).realizeFiltration y).pt.1 := by
    refine le_of_eq_of_le ?_ (lub.1 ⟨-r, rfl⟩)
    simp only [hr.low _ le_rfl, GeoPlace.subE2]
    exact (R.hEq6 (-r) o).trans (congrArg _ R.unitA)
  refine (midNumbers R).xIndep (φ := r) (lub.2 ?_) ⟨_, ⟨_, negZeroLBound.mvPPoly2 _, rfl⟩, low⟩ fun b hb => lub.2 ?_
  · rintro _ ⟨β, rfl⟩
    rcases le_or_gt β r with h | h
    · have pure := (placeAux_13 R 𝔘).pure (y.step β)
      exact ((CSys.monotoneA _ pure.1 CSys.lubMem).2 (pure.2.1.trans_eq (CSys.nId _))).trans
        (CSys.subNonnegLe (neg_le_neg h) CSys.lubMem)
    · simp only [hr.high _ h, GeoPlace.subEqBot, CSys.subEqBot4]
      exact bot_le
  · rintro _ ⟨β, rfl⟩
    obtain ⟨l, e⟩ := placeEq_7 R 𝔘 β (y.step β)
    obtain ⟨l', h', e'⟩ := lId3 R (negZeroLBound.mvPPoly2 (-r)) l
    exact (e.le.trans (le_sup_right.trans e'.ge)).trans
      (hb _ ⟨l', h', rfl⟩ (e'.le.trans (sup_le low (e.ge.trans (lub.1 ⟨β, rfl⟩)))))
/-- 由dense推出属于closure。 -/
theorem placeMemClosure (y : L2F 𝔏) : (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (pointsCore R) := by
  have dense : y ∈ closure {y : L2F 𝔏 | (placeAux_13 R 𝔘).realizeFiltration y ∈ closure (pointsCore R)} :=
    Metric.mem_closure_iff.2 fun ε hε =>
      let ⟨y', _, fin, hr, opTgt⟩ := y.rangeStrictBd hε
      ⟨y', placeMemClosure_2 R 𝔘 fin hr, opTgt⟩
  exact (isClosed_closure.preimage (placeAux_13 R 𝔘).continuous_realizeFiltration).closure_subset dense
/-- 由placeAux_13构造surjIffVal。 -/
def surjIffVal : GeoPlace 𝔏 :=
  { placeAux_13 R 𝔘 with
    B := closure (pointsCore R), closedConvex := closurePoints R, realizeFiltration_mem := placeMemClosure R 𝔘 }
/-- 由sub26推出surjIffVal恒等式。 -/
theorem grpOverEq_16 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : (surjIffVal R 𝔘).realize (𝔘.cls S) = R.U (midFldGt S h) :=
  (sub26 R 𝔘).choose_spec.2.2 S h
/-- 逐点验证所需的γ₀存在。 -/
private theorem clsEqTop (g : ℕ → renamingGroup MAI) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧ (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  have logAbs : ∀ J (S : A.M.Sub Unit), val ((A.act.hom (g J)).app Unit S : A.M.Sub Unit) = val S :=
    fun J => A.rank_act (g J) Unit
  obtain ⟨γ₀, cls, -⟩ := 𝔘.injEqIsPushout 𝔘 (fun J S => (A.act.hom (g J)).app Unit S) 1
    (.of_forall fun J => ⟨fun _ _ => (A.act.hom (g J)).mono, fun a b _ => by rw [logAbs, logAbs, one_mul]⟩)
  refine ⟨γ₀, cls, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [cls, 𝔘.hClsEqTendstoGt, logAbs]
  · rw [← 𝔘.idealIncEqTop, cls]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appEqTop)
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    rw [← InfHomClass.map_inf, cls, cls, cls, ← InfHomClass.map_inf]
    exact congrArg 𝔘.cls (funext fun J => (A.act.hom (g J)).appE _ _)
/-- 用外延性验证所需的γ₀存在。 -/
theorem clsEq_4 (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : L2F 𝔏 → L2F 𝔏), (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (surjIffVal R 𝔘).isUnitIffEval (γ y) = a.shiftBdSubty g ((surjIffVal R 𝔘).isUnitIffEval y) ∧
        (surjIffVal R 𝔘).b (γ y) (a.shiftBdSubty g n) = (surjIffVal R 𝔘).b y n := by
  obtain ⟨γ₀, cls, hvAux, ht, hi⟩ := clsEqTop 𝔘 g
  have iso : Isometry (L2F.mapRank γ₀ hvAux ht) := .of_dist_eq (L2F.dist30 γ₀ hvAux ht hi)
  have grpOver : ∀ S, (surjIffVal R 𝔘).realize (γ₀ S) = a.app g ((surjIffVal R 𝔘).realize S) := fun S => by
    obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
    rw [cls, grpOverEq_16 R 𝔘 S h, grpOverEq_16 R 𝔘 _ fun J => actApp _ (h J), ha, actEq_7]
  refine ⟨γ₀, L2F.mapRank γ₀ hvAux ht, cls, fun _ _ => rfl, iso, (surjIffVal R 𝔘).contPlaceEq _ (a.iso3 g) _
    iso.continuous (L2F.lipschitzOneEq γ₀ hvAux ht) (fun y => ?_) fun y hy => ?_⟩
  · rw [L2F.negShift, L2F.negShift, L2F.msSndEq]
    rfl
  · have lub := (surjIffVal R 𝔘).isLUB_realizeFilt (L2F.mapRank γ₀ hvAux ht y)
      ((hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩))
    simp only [L2F.stepE2, grpOver] at lub
    refine L2Pt.ext (Subtype.ext (a.app16 g (fun β => R.C.scaleC _ _ ((surjIffVal R 𝔘).pure _).1)
      (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration y).pt.2) (R.C.L_le_C _ ((surjIffVal R 𝔘).realizeFiltration _).pt.2) ((surjIffVal R 𝔘).isLUB_realizeFilt y hy) ?_))
    simp only [a.scale g _ _ ((surjIffVal R 𝔘).pure _).1]
    exact lub
/-- 由map_mem_closure推出属于closure。 -/
theorem closureMembership (a : R.C.Action (ℕ → renamingGroup MAI)) (ha : ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l)) (g : ℕ → renamingGroup MAI)
    {x : R.C.X} (hx : x ∈ closure (pointsCore R)) : a.shiftBdSubty g x ∈ closure (pointsCore R) :=
  map_mem_closure (a.iso3 g).continuous hx fun _ ⟨l, h, e⟩ =>
    ⟨valStrictBd g l, h.valStrictBd g, (congrArg (a.app g) e).trans (ha g l)⟩
end MatrixWindow
end APF
end
end
