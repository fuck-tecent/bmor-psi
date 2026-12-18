import Conjectures.Goldbach.AlreadFourTerm.Abc.LimitDecomposition
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinatesChange
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M62512 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
private theorem valueNonneg_235 (τ : S.valLePow3.CharZeroInj) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.filterGtLog.2 dist_nonneg).trans (τ.hValBd ⟨0, hm⟩)
private theorem boundNonneg (τ : S.valLePow3.CharZeroInj) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [LimitGeometry.CharZeroInj.bound, hm]
  · exact mul_nonneg (by positivity) (S.valueNonneg_235 τ hm)
private theorem pairwiseEqValBound (τ : S.valLePow3.CharZeroInj) :
    ∃ (g : ProjVarsAux) (I : Fin τ.m → ℕ → Finset MAI) (n : Fin τ.m → S.MvPolyAevalCond),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IntegralEqFilterCond (τ.u k) (n k) ∧
        S.mvPEqEval (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ valEqZero7 (τ.u k i), ∀ h ∈ adjLeSm (coordPart (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.existsLinkFin (τ.ok k)
    (fun i => (adjLeSm (coordPart (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n valLePow e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨valLePow k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh
theorem filterLeBound (τ : S.valLePow3.CharZeroInj) : ∃ ν : ℕ → AGG.CharZeroInj S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.InlH y x.1 → Tendsto (fun i => S.d.suppLog (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.mvP4 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧
      BinFm.IntStep (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ RMA.radius (y i).negShift ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.suppLog (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [ArakDeg.trivE, LimitGeometry.CharZeroInj.mvP4] using (IntLog.tendstoBound_3 hy.1).1
    · filter_upwards [hy, S.lamPos] with i hi pos
      simp only [ArakDeg.trivE, LimitGeometry.CharZeroInj.bound, hm]
      have := S.d.valNonneg4 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.pairwiseEqValBound τ
  choose ν detCol mem pts sum using fun i =>
    suppEqSum hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have isRelBind : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.disjointSpan h
    have lim := (IntLog.tendstoBound_3 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendstoGtLog_11 (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [isRelBind] with i hi
    rw [ArakDeg.suppLog, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.valueNonneg_235 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.distLeLam2 (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.hValBd k).trans_lt ha)
    filter_upwards [hy, size, S.oneLeLam_3, S.logBound_146 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, hJA, _⟩ err
    have ssAux := S.hA.clsA5 τ.m (fun k => I k i) (g i) (ν i) (detCol i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => pts i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [pts i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1
theorem ssAux (τ : S.valLePow3.CharZeroInj) (x : S.X) : -S.D x + τ.mvP4 x ≤ τ.bound * idealEqLog x := by
  obtain ⟨ν, -, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨y, hy, least⟩ := S.inlCondEq x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.powBoundAux_359 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.oneLeLam_3] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.mvP4 x) ≤ τ.bound * (idealEqLog x + ε) + ε := fun ε hε => by
    have norm := S.lamBound_33 hy.tendstoGtLam.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (idealEqLog x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.lamPos] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (idealEqLog x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith
private theorem monoLeTrans {a c : ℕ → ℕ} (hc : R.FilterExp2 (coeffEqSupp c)) (h : ∀ i, a i ≤ c i) : R.FilterExp2 (coeffEqSupp a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i
theorem mvPolyLeValSubring {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.FilterExp2 (coeffEqSupp c)) : ∀ (τ : S.valLePow3.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.isBddGtFm A₀ → z₁ ∈ S.isBddGtFm A₀ → existsEqNegOfNatSmul ∈ S.isBddGtFm A₀ → y ∈ S.isBddGtFm A₁ →
    -S.D y + τ.mvP4 y + S.tendstoGtMvPoly a y z₀ + S.tendstoGtMvPoly b y z₁ + S.tendstoGtMvPoly c y existsEqNegOfNatSmul + S.infLog a c y z₀ ≤
      (valSr.fin c).depth R * (idealEqLog y * (S.SSImpl z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.mvP4 z₀) + (S.D z₁ - τ.mvP4 z₁) + (S.D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ existsEqNegOfNatSmul y isRelBind b₀ b₁ bi hEdivLtOfLtMulEq
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.inlCondEqSupportMonom b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.inlCondEqSupportMonom b₁
  obtain ⟨xiA, relIndexNeZero, condInr, ii⟩ := S.inlCondEqSupportMonom bi
  obtain ⟨w, rw, vAddRingChar, smAux59⟩ := S.inlCondEqSupportMonom hEdivLtOfLtMulEq
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendstoGtMax_2 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendstoGtMax_2 A₁
  have int : ∀ i v, BinFm.IntStep (![x₀ i, x₁ i, xiA i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (smAux59 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.IsFinGenerated (![x₀ i, x₁ i, xiA i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, relIndexNeZero.1.fin i, rw.1.fin i]
  choose h' powLeAck isIntIff hFinIdx3 elimBd4 using fun i =>
    supportMonomLeSupp S.hA.cls4 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 isRelBind] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendstoGtLam_15 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.lamBound_33 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.lamBound_33 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendstoGtMvPoly_2 (monoLeTrans hc fun i => (hac i).2) rw r₀)).add
    (S.tendstoGtMvPoly_2 (monoLeTrans hc hbc) rw r₁)).add (S.tendstoGtMvPoly_2 hc rw relIndexNeZero)).add real
  have right := (hc.filterGtLog.1.mul ((rw.tendstoGtLam.2.1.mul ((S.tendstoGtTri r₀ r₁ relIndexNeZero).add rw.tendstoGtLam.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim existsEqNegOfNatSmul xiA relIndexNeZero))
  rw [e₀, e₁, condInr] at right
  rw [vAddRingChar] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.lamBound_33 total (lt_add_of_pos_right _ hε)
    have ssAux := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.oneLeLam_3,
        R.powBoundAux_359 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ hJA
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨powLeAck i, isIntIff i, by linarith, (hFinIdx3 i).trans hi⟩)
    filter_upwards [ssAux, off, range, S.rLeLam_2 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.oneLeLam_3]
      with i ssAux off range err ⟨hl, hJA, _⟩
    have := elimBd4 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [triA]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.boundNonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.logLeRk2 (fun i => Real.log (c i)) * (RMA.radius y.1 * (_ + RMA.radius y.1) + _) + _ + _
  linarith
end IndepH
end APF.Ultralimits
end
end
/- P.M68131 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem resGtEvalEq {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.IntLog (y v)) :
    S.SuccH (fun p => S.A.reduceFil p.2 (S.triA (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (fun v => S.A.reduceFil p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine isBigOOfBound ((filterLeOne one_le_two fun v => submodCond_7 (h v)).2.mono fun p hp => ?_)
  rwa [← triE] at hp
theorem filterNeFilterPrimes {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.FilterPrimesPrimes Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.filterPrimes, Indep (fun ω α => E p α ω) (ResGeo.pairV (sigmaAux (q p.1) (l₁ p.1)) (sigmaAux (q p.1) (l₂ p.1)))) ∧
      S.SuccH (fun p => evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
          (fun v => (APF.RMA.box (isHomogDvdCastRingHom (S.ζ p) (E p) v) (filterAux_4 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)))
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => (APF.RMA.box (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _) (isHomogDvdCastRingHom (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2))) (labSigma (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)))) := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  obtain ⟨I, hI⟩ := hE.pairwiseGtDisjoint
  have adm : ∀ v, S.IntLog (S.rep (S.adjoinEqA Z v)) := fun v => (S.inlCondRep _).1
  choose I' hI' using fun v i => ((adm v).fin i).exElimInrSr
  choose q odd hq using fun i => addBound_174 (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => pairwiseGtDisjoint (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have minpolyIdentity : S.distLeAdd q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2), S.logLeLam_2] with i h lq ⟨hJA, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    minpolyIdentity.eval8 adm hd (fun i v => hI' v i _ ?_) (S.resGt_2 hZImpl hz hE)⟩
  · exact ResGeo.indepA hp dependsOnA ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right
theorem tendstoGtEvalEq {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.FilterPrimesPrimes Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => RMA.radius (evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (onePt2 _)
        (isHomogDvdCastRingHom (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.filterPrimes
      (𝓝 (S.SSImpl (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)))) := by
  have rep := fun v => S.inlCondRep (S.adjoinEqA Z v)
  have lim := (S.tendstoGtTri (rep 0) (rep 1) (rep 2)).comp R.tendstoFilterPrimes
  have evalBd : S.SuccH (fun p => resAux_9 S.A p.2 fun v => S.A.reduceFil p.2 (S.rep (S.adjoinEqA Z v) p.1))
      fun p => resAux_9 S.A p.2 (isHomogDvdCastRingHom (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (distBd22 p.2 injectiveOnePoint _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.resGt_2 hZImpl hz hE v)
  refine ((S.resGtEvalEq fun v => (rep v).1).trans evalBd).tendstoGtLam ?_
  simp only [AGG.res3]
  exact lim
theorem filterLeLog (hn : 0 < R.n) : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.SSImpl (S.valLePow3.ζ 1 (Z 0)) (S.valLePow3.ζ 1 (Z 0 + Z 1)) (S.valLePow3.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z hZImpl _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, opTgt⟩ := S.filterNeFilterPrimes hZImpl hz
  have e := IsLittleO.tendsto_div_nhds_zero opTgt
  have N := S.tendstoGtEvalEq hZImpl hz hE
  have k := S.hTendstoGtLam.comp R.tendstoFilterPrimes
  have k₁ := S.hTendstoGtLam_2.comp R.tendstoFilterPrimes
  have g := R.tendstoGtFilter_3.comp R.tendstoFilterPrimes
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have binBd := S.binEntropyBound_3 (by positivity) (UFTopUnif.logBound_14 (hq.mono fun i h => h.2.2))
  filter_upwards [S.lam3, hE.1, hi, tendsto_comap.eventually R.aMembershipEventuallyMem, R.tendstoFilterPrimes.eventually
    (hq.and (binBd.and ((UFTopUnif.tendstoFilter.eventually_ge_atTop 2).and (S.tendstoGtLam_11.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, NumFieldIsCMCond, analyticAtA⟩
  have J0A : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.prLePow hw (by linarith)).2.2.2
  have colEqMemValSubring : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have q2A : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' J0A]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (evalEqOnePoint_2 hζ hu)
  refine powLeLog_7 analyticAtA f₁ f₂ (mulLeLog_6 hζ hu q2A hl hi hε (one_div_le_one_div_of_le two_pos NumFieldIsCMCond) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((distBd _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end IndepH
end APF.Ultralimits
end
end
/- P.M94539 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
theorem suppMonomialBd {A : AGG} {d : ArakDeg A} {C : ℝ} (hG : d.PrimesLog3 C) {k : ℕ} (hk : 2 ≤ k) (E : AGG.SuppDeg A k)
    (off : E.saMvP (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.saMvP (atTopElim (ℓ, 1)) → A.IsFinGenerated z' → BinFm.IntStep z' ρ →
      RMA.radius (E.rHBd (atTopElim (0, 1))).negShift ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.rHBd (atTopElim (0, 1))) * RMA.radius (E.rHBd (atTopElim (0, 1))).negShift - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.rHBd (atTopElim (ℓ, 1))) ((A.pl ℓ).isUnitIffEval z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ sumFinAux fin int => ?_⟩
  simp only [atTopElim, Int.cast_zero, Int.cast_one] at sumFinAux ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) sumFinAux fin int
  have addBd2 := BinFm.addBd2 A.mass E.toData hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := L2F.distBd2 (A.pl ℓ).totalRank_eq_one z' ((k : ℝ≥0)⁻¹ • E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at addBd2
  linarith [mul_le_mul_of_nonneg_right short (RMA.valNN (E.rHBd (0, 1)).negShift)]
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ProjectiveVarietiesRealCondData Z α γ w k N a)
theorem dAux3 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).saMvP (atTopElim (s, 1)) := by
  refine ⟨fun e => by simpa [atTopElim] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).degNeEval v (atTopElim (s, 1)) = (s - N v : ℤ) := by
    simp [BinFm.Data.degNeEval, (F.E i).cast, F.exIsFac, matZ, atTopElim, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)
theorem logLePow_57 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).sumR ^ 2 * Real.log (2 * (F.E i).H * (F.E i).sumR) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto UFTopUnif.tendstoFilter).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((logEqFilter F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.actAbsEq _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := TransIsLtOne.addEqFilter (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((TransIsLtOne.lamEqFilter S).const_mul_left _) 0
    refine .of_bound' ((sqrtBd4 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [BinFm.Data.sumR, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).sumR : ℝ) = (2 * F.H * (F.E i).sumR : ℕ) := by norm_cast
    rw [F.diteEqLeftConstEq, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine powBoundAux_252 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀
theorem filterLeFin (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.InlH y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).rHBd (atTopElim (0, 1))) : R.FilterH fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.InlH y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).rHBd (atTopElim (P i, 1))) →
      idealEqLog x₀ ^ 2 / k - dist (S.inlLeDist a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * idealEqLog x₀ ≤
        (S.surjIffVal (.fin P)).limTop x ((S.surjIffVal (.fin P)).ν (S.inlLeDist a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    suppMonomialBd S.hA.stepBd2 hk (F.E i) (by simpa [atTopElim] using dAux3 F (fun v => (hN v).ne') i)
  have small := R.powBoundAux_58 τ₀ (.of_forall nonneg) ((logLePow_57 F).mono fun i hi s => (sum i s).trans hi)
  refine ((UFTopUnif.primesEq small).depGt UFTopUnif.filterCondGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, opTgt, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (idealEqLog x₀)) := hy₀.tendstoGtLam.2.1
  have completionE := (IndepH.InlH.tendstoGtDist_5 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (TransIsLtOne.tendstoGtLam_2 S))
  have left := (((norm.pow 2).div_const k).sub (completionE.mul norm)).sub (tendstoGtLam_19 S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_22 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, sqrtBd4 hρ, TransIsLtOne.oneBound_6 R] with i ⟨eq, hτ⟩ e e₀ h₁ hJA
  have main := law i (ℓ i) (F.mvPolyAux_7 i) (ρ i) (dAux3 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hJA two_ne_zero
  have triA := mul_le_mul_of_nonneg_right ((dist_triangle (F.mvPolyAux_7 i) (y' i) _).trans (add_le_add le_rfl (opTgt i)))
    (RMA.valNN (y₀ i).negShift)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := RMA.radius (y₀ i).negShift ^ 2 / k -
    (dist (F.mvPolyAux_7 i) (y' i) + 2) * RMA.radius (y₀ i).negShift - 2) (by linarith) (by positivity))
  ring
end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end
/- P.M01460 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}
def HeightGap (R : UFTopUnif) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)
theorem HeightGap.logBd {w w' : ℕ → ℝ} (h : HeightGap R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hu hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring
theorem HeightGap.logBound_298 {w w' : ℕ → ℝ} (h : HeightGap R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have hJA := UFTopUnif.tendstoFilter (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := hJA.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.logBd one, hJA] with i hi hJA
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]
omit [DecidableEq σ] in
theorem HeightGap.addGtLog (h : HeightGap R (z α) (z γ)) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : R.MesUnif (Z α + coeffEqSupp P • Z γ) (z α) := by
  refine hZImpl.monoOfForall hNeA (h.logBd ?_)
  filter_upwards [hP, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.prLePow hi hJA).2.2.2
def oneA (S : IndepH R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.inlLeDist a z₀) + √(2 * m / k)
theorem tendstoGtLam7 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => oneA S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendstoGtAtTop_11 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [oneA, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root
theorem finGt_3 (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : HeightGap R (z α) (z γ))
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.FilterH fun P =>
    idealEqLog (S.K Z w) ^ 2 - 6 * oneA S (S.K Z w) (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)) k a *
      idealEqLog (S.K Z w) ≤
    S.valLePow3.limTop (.fin P) (S.K (Function.update Z α (Z α + coeffEqSupp P • Z γ)) w) (S.valLePow3.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA completionE.logBound_298 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, distLeMul2⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw 0 1 (UFTopUnif.cGt 0)
    (UFTopUnif.cGt 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using hZImpl.addGtLog α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at distLeMul2
  refine ((filterLeFin F hk neg hy₀ (e₀.mono fun _ => And.left)).depGt UFTopUnif.filterCondGtFilter).mono
    fun P ⟨stepBd2, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  obtain ⟨x, y, hy, e, -, -, opTgt⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw (coeffEqSupp P) 1 hP.2.1 (UFTopUnif.cGt 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at opTgt
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.valLePow3.powBoundAux_276 hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w) ?_ distLeMul2 opTgt
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.shortLipschitzWithLe a _) ?_
  · rw [MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.valLePow3.natAbsEqMul _ _ _ _ hP, MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (stepBd2 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring
theorem finGt (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : HeightGap R (z α) (z γ)) :
    R.FilterH fun P => S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | SubMem (fun j => w (α, j)) fun j => w (γ, j)}
  have rangeUnion := UFTopUnif.FilterH.tailGt count fun w hw => UFTopUnif.FilterH.all fun j : ℕ =>
    finGt_3 (S := S) hn hZImpl hNeA completionE (sub hw) (Nat.le_add_left 2 j) j
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  refine S.valLePow3.updateCond_3 hP evalEqZero_3 hNeA ⟨_, size⟩ dense fun w hw => ?_
  refine S.valLePow3.distLeAntisymmEq hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendstoGtLam7 (S.K Z w) _).const_mul 6).mul_const (idealEqLog (S.K Z w))).const_sub (idealEqLog (S.K Z w) ^ 2)
end DivAtTopTendstoConstNhdsTheory
end APF.Ultralimits
end
end
/- P.M59450 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
private theorem existsEmptyElim {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.FilterLogCond (z α)) :
    ∃ Z, R.LocMeasureCond_2 Z z :=
  (UFTopUnif.elimGt_3 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left
private theorem filterCond_8 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.LocMeasureCond_2 Z z → R.FilterH (Q m Z z)) : R.FilterH fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z P := by
  refine .all fun m => .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => ?_
  obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
  exact (h m Z z hZImpl).mono fun P hP => ⟨Z, hZImpl, hP⟩
private theorem existsEquivFinCompDef {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → smVarieties), R.LocMeasureCond_2 Z₀ (z ∘ e.symm) ∧ R.LocMeasureCond_2 (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, dependsOnAux_13, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => hZImpl.2.1 _
  exact ⟨_, e, Z₀, dependsOnAux_13, by simpa [Function.comp_def] using dependsOnAux_13.comp e.toEmbedding, hQ⟩
variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count
private theorem filterCondGtFin_4 : R.FilterH fun P => S.valLePow3.RangeValSubringCond (.fin P) 𝔖 := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z _ P => S.valLePow3.RampProfiles (.fin P) (Set.range (S.K Z)))
    fun _ _ _ hZImpl => DivAtTopTendstoConstNhdsTheory.filterCondGtFin_2 (.famAux_2 hZImpl)
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ σ _ Z z hZImpl hz => ?_
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, clean⟩ := existsEquivFinCompDef h hZImpl hz
  exact S.valLePow3.rangeAux_48 hP dependsOn15 hZImpl (S.valLePow3.rangeAux_37 (.famAux_2 dependsOnAux_13) e clean)
private theorem filterLeExp : R.FilterH fun P => ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.valLePow3.RampProfiles (.fin P) (Set.range (S.valLePow3.K ![Z 0 + Z 1, Z 0])) := by
  have rangeUnion : R.FilterH fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.FilterLogCond (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.LocMeasureCond_2 Z z ∧ S.valLePow3.RampProfiles (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => .instMaxAux fun completionE => ?_
    obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
    exact (DivAtTopTendstoConstNhdsTheory.filterCondGtFin_2 (LimitGeometry.famAux_22 hZImpl completionE)).mono fun P hP => ⟨Z, hZImpl, hP⟩
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ Z z hZImpl hz completionE => ?_
  obtain ⟨Z₀, dependsOnAux_13, clean⟩ := h z hz hZImpl.2.1 completionE
  exact S.valLePow3.rangeAux_46 hP dependsOnAux_13 hZImpl completionE clean
private theorem filterCondFin (hn : 0 < R.n) : R.FilterH fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    DivAtTopTendstoConstNhdsTheory.HeightGap R w w' → S.valLePow3.MatIsSymmCases (.fin P) 𝔖 w w' := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → DivAtTopTendstoConstNhdsTheory.HeightGap R (z α) (z γ) →
      S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ)
    fun _ _ _ hZImpl => .all fun _ => .all fun _ => .instMaxAux fun hNeA => .instMaxAux fun completionE => DivAtTopTendstoConstNhdsTheory.finGt hn hZImpl hNeA completionE
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ w hw w' hw' completionE σ _ _ Z z α γ a hNeA hZImpl hα hγ sumSm2 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact sumSm2 δ h₁ h₂
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, step⟩ := existsEquivFinCompDef h hZImpl hz
  have size := Exists.intro _ (completionE.addGtLog dependsOn15 hNeA subA)
  exact S.valLePow3.updateCond_2 (UFTopUnif.finAux_4 subA) dependsOn15 hZImpl hNeA size (S.valLePow3.updateCond (.famAux_2 dependsOnAux_13) e hNeA
    size (step _ _ (e.injective.ne hNeA) (by simpa using completionE))) a ha
omit count in
theorem algebE (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.valLePow3.ValH 𝔖 P := fun _ count =>
  ((S.filterCondGtFin_4 count).depGt ((S.filterLeExp count).depGt (S.filterCondFin count hn))).jLeRk
end IndepH
end APF.Ultralimits
end
end
/- P.M64596 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable (T : Arithmetic.FinRules)
instance : Zero (Pt T) := ⟨(T.o, false)⟩
def unifEqRoot (s : UFRep) : List (sm6 (RelativeAt T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]
def ArithPrimeCond (s : UFRep) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → Arithmetic.intHt M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, Arithmetic.E.AdmRules T Q J q y e →
    ∃ L : RelativeAr T s m (fun v l => Arithmetic.intHt (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : ResGeo.ResGG p) (ζ : Ultralimits.BotCases W T.n) (σ : ℝ)
          (E : G.mat2 T.dep → ResGeo.MSS → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ PPM.ValMvP ζ (σ ^ 2) ∧
          ResGeo.LocU (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, Arithmetic.E.ZMODH q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.DepAll2 T (unifEqRoot T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))
variable {T}
variable (T)
end Arithmetic.E.AtomRulesTh
end
end
/- P.M02966 -/
section
end
/- P.M33434 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}
def FilterLam (S : IndepH R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.LowS (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i
theorem filterUpwardsLamBound_2 (h : S.InlH y x.1) : FilterLam S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.supEqEq_11.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.lamBound_3] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.hySumMem y i).truncate c, mul_comm (c : ℝ) _ ▸ (lowEqLeft _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [RMA.distE, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
theorem filterE2 (h : S.IntLog y) (ht : FilterLam S y) : ∃ x : S.X, S.InlH y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.InlH y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine IntLog.idealBd2 h ⟨1 + c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => ?_⟩
    have short := hvAux.filterLeB (by positivity) (TransIsLtOne.matE7 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add opTgt short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => (distBound_41 hvAux _).trans (by linarith)⟩
theorem xEq_120 (h : S.InlH y x.1) (h' : S.InlH y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)
theorem tendstoGtDist_8 (h : S.InlH y x.1) (h' : S.InlH y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).negShift (t • (y' i).negShift) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, opTgt, -⟩ := h'.smul t
  have err := (h.tendstoGtLam.2.2.add (h'.tendstoGtLam.2.2.const_mul (t : ℝ))).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendstoGtDist rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).negShift), opTgt i, RMA.distE t (y' i) (y' i).negShift]
variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}
private theorem addEqFilter_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (TransIsLtOne.lamEqFilter S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi
private theorem filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height
private theorem filterEq_23 (y : ℕ → S.A.M.F) :
    (fun i => (midNatAbs (a i) (k i) (y i)).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (.of_forall fun _ => oneBound_101 _ _ _ (TransIsLtOne.matE7 S.A)))
theorem inlCondGtInl (h : S.IntLog y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 := by
  obtain ⟨ρ, lab, -⟩ := h.range
  have fin := fun i => subBoundNatAbs (a i) (k i) (h.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonom_26 _ _ (TransIsLtOne.matE7 S.A) (lab i), addEqFilter_2 hk⟩,
    filterEq_23 y, filterEq_10 h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (castNegAbsNeg _ (k i) _ (TransIsLtOne.matE7 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs_2 (a i) (k i) (h.fin i))]
theorem inlCondGt_3 (h : S.InlH y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ ofRealMulVec : S.X, S.InlH (fun i => natAbsShift (a i) (k i) (y i)) ofRealMulVec.1 := by
  obtain ⟨ρ, lab, hρ⟩ := h.1.range
  have fin := fun i => subBoundNatAbs_2 (a i) (k i) (h.1.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonom_24 _ _ (TransIsLtOne.matE7 S.A) (lab i), ?_⟩, ?_,
    filterEq_10 h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (addEqFilter_2 hk)
  · refine (h.1.mean.sub (filterEq_23 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← addE, yEq_20]
  · linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := filterUpwardsLamBound_2 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, hvAux, opTgt⟩ hi
    obtain ⟨w, hw, valuationIff_2⟩ := distBound_120 (a i) (k i) (y i) (TransIsLtOne.matE7 S.A) hvAux
    exact ⟨w, hw.mono (by push_cast; linarith), valuationIff_2.trans opTgt⟩
theorem inlEq_29 (h : S.InlH y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 ∧ ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      S.ht (fun i => midNatAbs (a i) (k i) (y i)) ≤ S.indepCond inlAux z := by
  obtain ⟨inlAux, hm⟩ := inlCondGtInl (a := a) h.1 hk
  obtain ⟨ofRealMulVec, hr⟩ := inlCondGt_3 (a := a) h hk
  refine ⟨inlAux, hm, fun z top valuationPrimesMulVecLin => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (natAbsShift (a i) (k i) (y i)) (midNatAbs (a i) (k i) (y i)) :=
    .of_forall fun i => stepCond_13 _ _ _
  have rootA := hr.addEq_210 hm chain
  have sum := (hr.box hm).1
  simp only [yEq_20] at rootA sum
  obtain rfl : x = (APF.Ultralimits.MetricCone.box ofRealMulVec inlAux) := xEq_120 h sum
  have sumSm2 : S.indepCond ofRealMulVec z ≤ S.D ofRealMulVec := top ofRealMulVec
  linarith [hr.addEq_196 hm chain z, S.csInfLeInlCondLe hr, show S.ht (fun i => y i) = S.ht y from rfl]
end APF.Ultralimits.AMAlg
end
end
/- P.M09881 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x inlAux z : S.X} {y : ℕ → S.A.M.F} {T : S.sa3}
theorem subLeDist_19 (x x' z : S.X) : S.indepCond x z - S.indepCond x' z ≤ dist x x' * Ultralimits.idealEqLog z :=
  (S.valLePow3.subLeDist_12 valuationSubringEqOne.1 x x' _).trans_eq (congrArg _ (S.valLePow3.hDistEq_3 _ z valuationSubringEqOne.1))
theorem mulEq_329 (t : ℝ≥0) (x z : S.X) : S.indepCond (t • x) z = t * S.indepCond x z := S.valLePow3.natAbsEqMul _ t x _ valuationSubringEqOne.1
theorem tendstoGtLam6 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (TransIsLtOne.tendstoGtLam_5 S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.lamBound_3.mono fun i hi => ?_)
  field_simp
  ring
theorem matrixBound_70 (h : S.IntLog y) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) (word : ∀ i, S.A.StepGen (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.mat24 T ∧ -(ϱ * S.rHEqSupp T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.lamBound_3, TransIsLtOne.oneBound_6 R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.mat24 T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (IntLog.tendstoBound_3 h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ hLamBd3]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendstoGtDeg.const_mul ϱ).neg (IntLog.tendstoBound_3 h).1
    (quot.mono fun _ => And.right)⟩
theorem distLeStep_3 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.InlH (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.mat24 fun i => (y i).step (j i)) :
    dist inlAux (ϱ • S.isAlgIsRing fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.idlInc fun i => (y i).step (a i)) - val (S.idlInc fun i => (y i).step (a i + k i))) := by
  have bound := ((tendstoGtLam6 hk).mul ((S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i)).sub
    (S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i + k i))).sqrt).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_8 hm tm.inlCond_3 ϱ) bound fun i => ?_
  rw [lamAbs, natAbs6 (TransIsLtOne.matE7 S.A), ← eqNeSimpEq, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((distLeStep_4 _ _ _ (TransIsLtOne.matE7 S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2
end APF.Ultralimits.AMAlg
end
end
/- P.M17323 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat AMAlg
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
theorem supEqEq_20 (x : S.X) (β : ℝ) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) : ∃ T, S.mat24 T ∧
    (S.supId x).step (β + 2 * ϱ) ≤ S.idlInc T ∧ S.idlInc T ≤ (S.supId x).step (β - ϱ) ∧
    ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      -(idealEqLog z * √(val ((S.supId x).step (β - ϱ)) - val ((S.supId x).step (β + 2 * ϱ)))) ≤ S.matrixPowerSeries z T := by
  lift ϱ to ℝ≥0 using hLamBd3.le
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨ρ, lab, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.idealInclusionLeCls (tendstoGtLam6 ha) (sub_le_self β hLamBd3.le)
  have low := rep.supEqLeIdealInclusion (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendstoGtLam6 ha).add (tendstoGtLam6 hk')) (by linarith)
  obtain ⟨inlAux, hm, valuationPrimesMulVecLin⟩ := inlEq_29 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.lamBound_3.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' powMemO using fun i => aLtDeg (a i) (k i) (rep.1.fin i) (lab i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := matrixBound_70 hm.1 hLamBd3 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (powMemO i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have opTgt := (distLeStep_3 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (strictMonotoneLe high) (strictMonotoneLe low))) hLamBd3.le)
  have evalBd := (subLeDist_19 inlAux _ z).trans (mul_le_mul_of_nonneg_right opTgt dist_nonneg)
  rw [mulEq_329] at evalBd
  refine le_of_mul_le_mul_left ?_ hLamBd3
  rw [matrixPowerSeries]
  linarith [valuationPrimesMulVecLin z top e]
private theorem mat24.subBound_43 (h : S.mat24 T) (z : S.X) : S.matrixPowerSeries z T - idealEqLog z ≤ S.rHEqSupp T := by
  have one : dist (S.isAlgIsRing T) 0 ≤ 1 := by
    refine (supEq_8.idealEqLog _).ge.trans (h.supEqEqIdealInclusion ▸ (L2F.rBd2 oneEq_61 _).trans ?_)
    exact (sq_le_one_iff₀ (valNN _)).1 ((L2F.pow5 _).trans_le ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  have zero : S.indepCond 0 z = 0 := by simpa only [MetricCone.zero_smul', NNReal.coe_zero, zero_mul] using mulEq_329 0 0 z
  have evalBd := (subLeDist_19 (S.isAlgIsRing T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [matrixPowerSeries]
  linarith
private theorem filterLePow_2 {T : ℕ → S.sa3} (tm : ∀ n, S.mat24 (T n)) {s : S.SubGtCarrier}
    (lim : Tendsto (fun n => rkDist (S.idlInc (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.rHEqSupp (T n)) :
    ∃ V, S.mat24 V ∧ S.idlInc V = s ∧ ∀ δ, Tendsto (fun n => S.rHEqSupp (T n)) atTop (𝓝 δ) → S.rHEqSupp V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := tendstoBd2 R.U R.hU (fun n i =>
      dist (S.rHEqSupp (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      rkDist (T n i) (S.matAckMem s i) ≤ rkDist (S.idlInc (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have opTgt := S.hyperfilterNeMul.tendstoGtStep2 (T n) (S.matAckMem s)
    rw [S.idealInclusionEqT] at opTgt
    exact ((Metric.tendsto_nhds.1 (tm n).tendstoGtDeg _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (opTgt.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have hMatrixEqBy_28 : S.mat24 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.lamBound_3, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, hMatrixEqBy_28, ?_, fun δ hδ => tendsto_nhds_unique hMatrixEqBy_28.tendstoGtDeg ((hδ.comp top).congr_dist ?_)⟩
  · refine (aEqB5 (tendsto_nhds_unique (S.hyperfilterNeMul.tendstoGtStep2 _ (S.matAckMem s)) ?_)).trans (S.idealInclusionEqT s)
    exact squeeze_zero' (.of_forall fun _ => valNonneg8 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)
theorem rkEqSpan (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) {z₀ : S.X}
    (h₀ : S.valLePow3.Top (P₀ R) z₀) (e₀ : S.indepCond x z₀ = S.D x) : ∃ T, S.idlInc T = (S.supId x).step β ∧
    ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x → S.valPrimes z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => supEqEq_20 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.supId x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.supId x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have opTgt : ∀ n, rkDist (S.idlInc (T n)) ((S.supId x).step β) ≤ ε n := fun n =>
    sub_le_sub (strictMonotoneLe (sup_le (high n) ((S.supId x).anti (by linarith [pos n]))))
      (strictMonotoneLe (le_inf (low n) ((S.supId x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  obtain ⟨V, hMatrixEqBy_28, cls, deg⟩ := filterLePow_2 tm (squeeze_zero (fun _ => valNonneg8 _ _) opTgt hε)
    (C := 2 * idealEqLog z₀) fun n => by
      linarith [(tm n).subBound_43 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ idealEqLog z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨hMatrixEqBy_28, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.matrixPowerSeries z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (idealEqLog z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).valueNonpos_14 top
  have limTop : Tendsto (fun n => S.indepCond (S.isAlgIsRing (T n)) z) atTop (𝓝 (S.indepCond (S.isAlgIsRing V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (idealEqLog z)))
    have close : dist (S.isAlgIsRing (T n)) (S.isAlgIsRing V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).distLeIdealInclusion hMatrixEqBy_28).trans (cls ▸ opTgt n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ idealEqLog z)
    exact abs_sub_le_iff.2 ⟨(subLeDist_19 _ _ z).trans this, (subLeDist_19 _ _ z).trans (dist_comm (S.isAlgIsRing V) _ ▸ this)⟩
  rw [matrixPowerSeries, deg _ (by simpa only [matrixPowerSeries, add_sub_cancel_right] using psi.sub limTop), zero_sub, neg_add_cancel]
end IndepH
end APF.Ultralimits
end
end
/- P.M33352 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
abbrev arithmeticAux_59 (d r m : ℕ) : LtA r × Fin d → ℕ := fun _ => m + 1
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)
def aevalAevalEq : Pt p (Fin 7) (psIdl K (arithmeticAux_2 r m)) := fun j => aeval (aevalId p (arithmeticAux_2 r m) K) (rel r j)
def aevalAevalEq_8 : Pt p (Fin 7 × Fin d) (psIdl K (arithmeticAux_59 d r m)) :=
  fun x => aeval (fun y => aevalId p (arithmeticAux_59 d r m) K (y, x.2)) (rel r x.1)
def submodAux_76 (k : ℕ) : Submodule K (psIdl K (arithmeticAux_2 r m)) := sm15 p K (m + 1) k (aevalAevalEq p K r m)
def submodAux_128 (k : ℕ) : Submodule K (psIdl K (arithmeticAux_59 d r m)) := sm15 p K (m + 1) k (aevalAevalEq_8 p K d r m)
def boxAux_3 (i : Fin d) : psIdl K (arithmeticAux_2 r m) →ₐ[K] psIdl K (arithmeticAux_59 d r m) :=
  ev (p := p) K (arithmeticAux_2 r m) (fun y => aevalId p (arithmeticAux_59 d r m) K (y, i))
def aevalEqCoeffGt : Pt p (Fin 2) (psIdl K (arithmeticAux_2 r m)) :=
  ![aevalId p (arithmeticAux_2 r m) K LtA.coeffGt ^ r * aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff, aevalId p (arithmeticAux_2 r m) K LtA.equivPerm_2 ^ r * aevalId p (arithmeticAux_2 r m) K LtA.b0A]
def grpOver_2 (y : LtA r) : psIdl K (arithmeticAux_2 r m) := grpOver p (arithmeticAux_2 r m) K (X y)
end
section
variable (K : Type) [Field K] (d r : ℕ)
def mvPolyAux_63 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  aeval ![X (LtA.a, i), X (LtA.c, i) - X (LtA.a, i)] h
def subgroupEquivMvPoly (κ : ℕ) (i : Fin d) : ℕ := sgEquiv d κ ((i : ℕ) + 1)
def mvPolyAux_82 (κ δ : ℕ) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  X (LtA.c, i) ^ δ * X (LtA.m, i) ^ subgroupEquivMvPoly d κ i * (∏ i' ∈ Finset.univ.erase i, X (LtA.c, i')) ^ subgroupEquivMvPoly d κ i
def mvPolyAux_43 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (LtA r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvPolyAux_63 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), mvPolyAux_82 K d r κ δ i
def mvPolyAux_297 (j : Fin 7) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end
def submodUniv_2 (r s l m : ℕ) : ℕ := sm26 m * ((r - 1) * l - s * r)
def submodUniv_3 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * sm26 m * (l + s))
def univErase_4 (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, subgroupEquivMvPoly d κ i'
def arithmeticAux_115 (d κ : ℕ) (i : Fin d) : ℕ := subgroupEquivMvPoly d κ i
end Arithmetic.A
end
end
/- P.M63488 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
def SubmodUnivCond_2 : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < powEqMul d r s l m κ ∧ κ < powEqMul d r s l m κ ∧ submodUniv_3 r s l m ≤ powEqMul d r s l m κ
def PrimeCharPCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  grpOver p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (map (Int.castRingHom _) (rel r j)) ∈ submodAux_76 p (APF.ResGeo.PFC p) r m k
def PrimeSubmodCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (submodAux_76 p (APF.ResGeo.PFC p) r m k).map (boxAux_3 p (APF.ResGeo.PFC p) d r m i).toLinearMap ≤
      submodAux_128 p (APF.ResGeo.PFC p) d r m k ∧
    (∀ f : MvPolynomial (LtA r) (APF.ResGeo.PFC p), boxAux_3 p _ d r m i (grpOver p (arithmeticAux_2 r m) _ f) =
      grpOver p (arithmeticAux_59 d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : LtA r → ℝ) (x : ℝ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), Q ∈ smDep p (arithmeticAux_2 r m) _ τ x →
      boxAux_3 p _ d r m i Q ∈ smDep p (arithmeticAux_59 d r m) _ (fun y => τ y.1) x
def PrimeSubfieldCond_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ sm14 p (APF.ResGeo.PFC p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m),
    ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P =
      (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff}) ((sm26 m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.b0A}) ((sm26 m * (l + s) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.coeffGt}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.equivPerm_2}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0
def PrimeSubfieldCond_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1)))
  (Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → submodUniv_3 r s l m ≤ k →
  P ∈ sm14 p (APF.ResGeo.PFC p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P =
      (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt →
  Pt ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ (sm26 m * (l - (2 * s + 1)))} ⊔
    submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m)
def PrimeLocalResolutionDataCond : Prop := SubmodUnivCond_2 → PrimeCharPCond_15 → PrimeSubmodCond_2 → PrimeSubfieldCond_19 → PrimeSubfieldCond_24 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  grpOver p _ (APF.ResGeo.PFC p) h ∈ sm123 p (APF.ResGeo.PFC p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) →
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ 0) ∈
    (submodAux_180 p (APF.ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k) * smDep p (arithmeticAux_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ)
def MvPolyIsHomogCond_16 : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (LtA r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (LtA.c, i) ^ δ * X (LtA.m, i) ^ G =
      mvPolyAux_63 K d r h i * Q₁ + X (LtA.c, i) ^ G * Q₂ + mvPolyAux_297 K d r 4 i * Q₃ + mvPolyAux_297 K d r 5 i * Q₄
def PrimeMvPolyCond_41 : Prop := PrimeCharPCond_15 → PrimeSubmodCond_2 → MvPolyIsHomogCond_16 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ (j + 1)) ∈
    (Submodule.span (APF.ResGeo.PFC p) {(∏ i, grpOver p (arithmeticAux_59 d r m) _ (X (LtA.c, i))) ^ sgEquiv d κ (j + 1)} ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k ⊔
      Submodule.span (APF.ResGeo.PFC p) {grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j)}) *
    smDep p (arithmeticAux_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ)
def PrimeMvPolyCond_48 : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (APF.ResGeo.PFC p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j) ∈ smDep p (arithmeticAux_59 d r m) _ 1 (powEqMul d r s l m κ : ℝ) ∧
  grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j) ∈
    smDep p (arithmeticAux_59 d r m) _ (fun x => τ x.1) (gam d r s l m κ τ j)
def PrimeSubfieldCond_28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k kkA : ℕ) (τ : LtA r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → psIdl (APF.ResGeo.PFC p) (arithmeticAux_59 d r m)), 1 ≤ d → 2 * kkA ≤ k →
  F 0 ∈ (submodAux_180 p (APF.ResGeo.PFC p) d r m k τ γ g 1 ⊔ submodAux_128 p (APF.ResGeo.PFC p) d r m k) *
    smDep p (arithmeticAux_59 d r m) _ 1 (kkA : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (APF.ResGeo.PFC p) {(∏ i, grpOver p (arithmeticAux_59 d r m) _ (X (LtA.c, i))) ^ g (j + 1)} ⊔
      submodAux_128 p (APF.ResGeo.PFC p) d r m k ⊔ Submodule.span (APF.ResGeo.PFC p) {F j}) * smDep p (arithmeticAux_59 d r m) _ 1 (kkA : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ smDep p (arithmeticAux_59 d r m) _ 1 (k : ℝ) ∧ F j ∈ smDep p (arithmeticAux_59 d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ submodAux_180 p (APF.ResGeo.PFC p) d r m k τ γ g (d + 1)
def MvPolyMvPolyCond : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  mvPolyAux_43 K d r h κ δ d = ∏ i, X (LtA.c, i) ^ univErase_4 d κ δ i * X (LtA.m, i) ^ arithmeticAux_115 d κ i
end Arithmetic.A
end
end
/- P.M80970 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
def mvPolyAux_269 (r : ℕ) : MvPolynomial (LtA r) ℤ := rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2))
def mvPolyAux_246 (r : ℕ) : MvPolynomial (LtA r) ℤ := rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2))
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def isoLin : psIdl K (arithmeticAux_2 r m) →ₐ[K] psIdl K (arithmeticAux_2 r m) :=
  ev (p := p) K (arithmeticAux_2 r m) fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A + aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
def mvPolyAux_72 : psIdl K (arithmeticAux_2 r m) →ₐ[K] psIdl K (arithmeticAux_2 r m) :=
  ev (p := p) K (arithmeticAux_2 r m) fun y => if y = LtA.aevalEqCoeff then aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_269 r)
    else if y = LtA.b0A then aevalId p (arithmeticAux_2 r m) K LtA.b0A - aeval (aevalId p (arithmeticAux_2 r m) K) (mvPolyAux_246 r) else aevalId p (arithmeticAux_2 r m) K y
end
def elimInr_44 {r m : ℕ} (y : LtA r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
def SubmodElimInrCond (p r s l m : ℕ) (a : ProjH (arithmeticAux_2 r m)) : Prop :=
  1 ≤ idlEqP p (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.ex r j →
      (APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory.ex r j - 1) * (sm26 m * (l - (2 * s + 1))) * p ^ m ≤ a (elimInr_44 (LtA.u v j))
def PrimeMvPolyCond_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, mvPolyAux_72 p (APF.ResGeo.PFC p) r m (isoLin p (APF.ResGeo.PFC p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), mvPolyAux_72 p (APF.ResGeo.PFC p) r m (X ⟨(LtA.aevalEqCoeff, j), hj⟩) = (aevalAevalEq p _ r m 0).coeff j ∧
    mvPolyAux_72 p (APF.ResGeo.PFC p) r m (X ⟨(LtA.b0A, j), hj⟩) = (aevalAevalEq p _ r m 1).coeff j) ∧
  (∀ (y : LtA r) (j : ℕ) (hj : j < m + 1), y ≠ LtA.aevalEqCoeff → y ≠ LtA.b0A →
    mvPolyAux_72 p (APF.ResGeo.PFC p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 0 ≤ x → Q ∈ smDep p (arithmeticAux_2 r m) _ 1 x →
    mvPolyAux_72 p (APF.ResGeo.PFC p) r m Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 0 ≤ y → Q ∈ smDep p (arithmeticAux_2 r m) _ 1 x →
    Q ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y →
    isoLin p (APF.ResGeo.PFC p) r m Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      isoLin p (APF.ResGeo.PFC p) r m Q ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) y
def PrimeSubfieldCond_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : psIdl (APF.ResGeo.PFC p) (depA 2 (m + 1)))
  (Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ sm14 p (APF.ResGeo.PFC p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P =
      (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ submodUniv_2 r s l m * Pt →
  ∀ a ∈ (isoLin p (APF.ResGeo.PFC p) r m Pt).support, SubmodElimInrCond p r s l m a
def PrimeSubfieldCond_34 : Prop := PrimeCharPCond_15 → PrimeMvPolyCond_57 → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → submodUniv_3 r s l m ≤ k →
  Q ∈ smDep p (arithmeticAux_2 r m) _ 1 (((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ) →
  Q ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) ((2 * sm26 m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (isoLin p (APF.ResGeo.PFC p) r m Q).support, SubmodElimInrCond p r s l m a) →
  Q ∈ (Submodule.span (APF.ResGeo.PFC p) {grpOver_2 p _ r m LtA.maxLeRange ^ (sm26 m * (l - (2 * s + 1)))} ⊔
    submodAux_76 p (APF.ResGeo.PFC p) r m k) * smDep p (arithmeticAux_2 r m) _ 1 (submodUniv_3 r s l m)
def PrimeSubfieldCond_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (Pt : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff}) ((sm26 m * (l + s) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.b0A}) ((sm26 m * (l + s) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.coeffGt}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.equivPerm_2}) ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0 →
  Pt ∈ smDep p (arithmeticAux_2 r m) _ 1 (((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ) ∧
    Pt ∈ smDep p (arithmeticAux_2 r m) _ (valLtOne2 {LtA.aevalEqCoeff, LtA.b0A}) ((2 * sm26 m * (l + s) : ℕ) : ℝ)
def PrimeSubfieldCond_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (Pt succPos_3 : psIdl (APF.ResGeo.PFC p) (arithmeticAux_2 r m)),
  (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ g * Pt = (grpOver_2 p _ r m LtA.coeffGt * grpOver_2 p _ r m LtA.equivPerm_2) ^ g * succPos_3 → Pt = succPos_3
theorem hESubmodUniv (hR : PrimeCharPCond_15) (depAux_133 : PrimeMvPolyCond_57) (factAux_2 : PrimeSubfieldCond_39) (hA : PrimeSubfieldCond_34) (hF : PrimeSubfieldCond_19) (hcomapEq : PrimeSubfieldCond_35)
    (hU : PrimeSubfieldCond_37) : PrimeSubfieldCond_24 := by
  intro p _ r s l m k P Pt hr hl hp hk hP hE
  obtain ⟨succPos_3, hEImpl, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : Pt = succPos_3 := hU p r m (submodUniv_2 r s l m) Pt succPos_3 (hE.symm.trans hEImpl)
  subst e
  obtain ⟨hAlgebraMapEqHd, hDistGtInl⟩ := hcomapEq p r s l m Pt hr hl h1 h2 h3 h4 h5
  exact hA hR depAux_133 p r s l m k Pt hr hl hk hAlgebraMapEqHd hDistGtInl (factAux_2 p r s l m P Pt hr hl hp hP hE)
end Arithmetic.A
end
end
/- P.M09696 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM (sig)
namespace CoeffMonomMulSigTheory
theorem mvPolyEq_26 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
theorem depEq_18 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : Pt p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : psIdl K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (aevalId p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun k => ?_) Q
  rw [Pt.map, mvPolyEq_26, mvPolyEq_26, mvPolyEq_26]
  congr 2
  funext i
  exact wittVecE2 (K := K) (dep := fun _ : ι => n) z i
theorem mBound_7 {ι : Type} {dep : ι → ℕ} {A : psIdl K dep} {v : inrE dep} {M : ℕ} (h : X v ^ M ∣ A) {a : ProjH dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := suppEqAdd ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp
theorem finsuppMemSupport_2 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} (v : inrE dep) (k : ℕ) {a : ProjH dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha
theorem coeffDvdSig {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : Pt p (Fin 3) S)
    {Q : psIdl K (depA 2 (m + 1))} (hQ : ev K _ (sigA p K m v e) Q ∈ sm101 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (depA 2 (m + 1)) (fun k => sig v e z (SigDep.differentiableOnE k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (succPos m) ^ M ∣ ev K _ (sigA p K m v e) Q := SigDep.powDvdA2 fun a ha => by
    have h2 : g ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (depA 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) = sig v e y (SigDep.differentiableOnE k) := by
    intro A _ y k
    have := SigDep.sigE v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : sigA p K m v e = fun k => aeval (aevalId p (depA 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (SigDep.differentiableOnE k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, depEqCoeff, h3, depEq_18] at h2
  simp only [key] at h2
  exact h2
theorem sigEq_7 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (SigDep.differentiableOnE k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (SigDep.differentiableOnE k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl
variable {r m : ℕ}
def evalIff_4 (y : LtA r) : inrE (arithmeticAux_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩
theorem aevalEqEq_51 (y : LtA r) : (aevalId p (arithmeticAux_2 r m) K y).coeff 0 = X (evalIff_4 y) := by
  simp [aevalId, WittVector.coeff_mk, evalIff_4]
theorem powEq_367 (y : LtA r) : grpOver_2 p K r m y = X (evalIff_4 y) ^ p ^ m := by
  rw [grpOver_2, grpOver, aeval_X, aevalEqEq_51]
  rfl
theorem evalIff_54 : (evalIff_4 (r := r) (m := m) LtA.coeffGt) ≠ evalIff_4 LtA.equivPerm_2 := by
  intro h
  have := congrArg (fun v : inrE (arithmeticAux_2 r m) => v.1.1) h
  simp [evalIff_4] at this
theorem evalIffDvdAdd_2 {M : ℕ} {g : ℝ} {P : psIdl K (depA 2 (m + 1))} (hvAux : P ∈ sm122 p K m 0 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (evalIff_4 LtA.coeffGt) ^ M ∣ ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P := by
  have h0 := smIffSig.1 hvAux 0
  have hd : idlEqP p (1 : Fin 2 → ℝ) (0 : ProjH (depA 2 (m + 1))) = 0 := map_zero _
  rw [depEqOne, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeffDvdSig (![aevalEqCoeffGt p K r m 1, aevalId p (arithmeticAux_2 r m) K LtA.coeffGt, aevalId p (arithmeticAux_2 r m) K LtA.aevalEqCoeff] :
    Pt p (Fin 3) (psIdl K (arithmeticAux_2 r m))) h0 hM
  rw [(sigEq_7 r _ _ _).1] at h
  rw [← aevalEqEq_51 (p := p) (K := K)]
  exact h
theorem evalIffDvdAdd {M : ℕ} {g : ℝ} {P : psIdl K (depA 2 (m + 1))} (hvAux : P ∈ sm122 p K m 1 r g)
    (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) : X (evalIff_4 LtA.equivPerm_2) ^ M ∣ ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P := by
  have h0 := smIffSig.1 hvAux 0
  have hd : idlEqP p (1 : Fin 2 → ℝ) (0 : ProjH (depA 2 (m + 1))) = 0 := map_zero _
  rw [depEqOne, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeffDvdSig (![aevalEqCoeffGt p K r m 0, aevalId p (arithmeticAux_2 r m) K LtA.equivPerm_2, aevalId p (arithmeticAux_2 r m) K LtA.b0A] :
    Pt p (Fin 3) (psIdl K (arithmeticAux_2 r m))) h0 hM
  rw [(sigEq_7 r _ _ _).2] at h
  rw [← aevalEqEq_51 (p := p) (K := K)]
  exact h
theorem depAevalEq (U : Finset (LtA r)) (y : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) (if y ∈ U then 1 else 0) m (aevalId p (arithmeticAux_2 r m) K y) := by
  have h := depMem3 (p := p) (dep := arithmeticAux_2 r m) (K := K) (n := m + 1) U y m
  simpa [arithmeticAux_2] using h
theorem depMemAevalEq (U : Finset (LtA r)) (y y' : LtA r) :
    WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (aevalId p (arithmeticAux_2 r m) K y ^ r * aevalId p (arithmeticAux_2 r m) K y') :=
  ((depAevalEq U y).pow r).mul (depAevalEq U y')
theorem addMembership_63 (U : Finset (LtA r)) (c0 c1 : ℕ)
    (h0 : WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) (c0 : ℤ) m (aevalEqCoeffGt p K r m 0))
    (h1 : WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) (c1 : ℤ) m (aevalEqCoeffGt p K r m 1))
    {B : ℝ} {P : psIdl K (depA 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ smDep p _ K (valLtOne2 {i}) B) :
    ev K (depA 2 (m + 1)) (aevalEqCoeffGt p K r m) P ∈ smDep p (arithmeticAux_2 r m) K (valLtOne2 U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hc : ∀ i : Fin 2, WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) K (m + 1) U) ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m
      (aevalEqCoeffGt p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have htwAux : ∀ a ∈ P.support, ∀ i : Fin 2, (domDeg p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := depIffSupp.1 (hP i) a ha
    rw [depE, Finset.sum_eq_single i (fun b _ hb => by simp [valLtOne2, hb]) (by simp)] at h
    simp only [valLtOne2, Finset.mem_singleton_self, ↓reduceIte, one_mul, depA] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have hfil := depMem7 (Q := P) (dep4 p (arithmeticAux_2 r m) K (m + 1) U) SigDep.monotoneDep SigDep.algDep
    (z := aevalEqCoeffGt p K r m) (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have pairIdentity := mul_le_mul_of_nonneg_left (htwAux a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (htwAux a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      push_cast
      nlinarith
  have h3 := SigDep.qDep4 (fun _ => le_refl _) hfil
  refine depIffSupp.2 fun a ha => (depIffSupp.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m)) hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith
theorem finsuppSingle_38 (ω : LtA r → ℝ) (y : LtA r) (g : ℕ) :
    idlEqP p ω (Finsupp.single (evalIff_4 (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [SigDep.finsuppEqMul, natBd]
  simp only [evalIff_4, arithmeticAux_2, zero_add, pow_one]
  push_cast
  field_simp
  ring
end CoeffMonomMulSigTheory
open CoeffMonomMulSigTheory
theorem outPrime_27 : PrimeSubfieldCond_19 := by
  classical
  intro p _ r s l m P hr hl _ hP
  obtain ⟨hPi, hvAux⟩ := pMemSm.1 hP
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = (submodUniv_2 r s l m : ℝ) := by
    simp only [submodUniv_2, sm26]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have hv0Aux := hvAux 0 r hr1 (by nlinarith)
  have hv1 := hvAux 1 r hr1 (by nlinarith)
  rw [hg] at hv0Aux hv1
  have hM : ((p ^ m * submodUniv_2 r s l m : ℕ) : ℝ) ≤ (submodUniv_2 r s l m : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := evalIffDvdAdd_2 hv0Aux hM
  have distCone : ∀ b ∈ F.support, p ^ m * submodUniv_2 r s l m ≤ b (evalIff_4 LtA.equivPerm_2) := by
    intro b hb
    have h := mBound_7 (evalIffDvdAdd hv1 hM) (by rw [hF]; exact finsuppMemSupport_2 (evalIff_4 LtA.coeffGt) _ hb)
    rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg evalIff_54, zero_add] at h
  obtain ⟨Pt, hEvalGtElim⟩ := SigDep.powDvdA2 distCone
  rw [hEvalGtElim] at hF
  have hsupp : ∀ b ∈ Pt.support, Finsupp.single (evalIff_4 LtA.coeffGt) (p ^ m * submodUniv_2 r s l m) +
      (Finsupp.single (evalIff_4 LtA.equivPerm_2) (p ^ m * submodUniv_2 r s l m) + b) ∈
        (ev (p := p) (APF.ResGeo.PFC p) (depA 2 (m + 1)) (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m) P).support := by
    intro b hb
    rw [hF]
    exact finsuppMemSupport_2 _ _ (finsuppMemSupport_2 _ _ hb)
  have hB : ∀ (U : Finset (LtA r)) (c0 c1 : ℕ),
      WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) U) (c0 : ℤ) m (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m 0) →
      WVD.AnalyticAtH (dep4 p (arithmeticAux_2 r m) (APF.ResGeo.PFC p) (m + 1) U) (c1 : ℤ) m (aevalEqCoeffGt p (APF.ResGeo.PFC p) r m 1) →
      ∀ b ∈ Pt.support, valLtOne2 U LtA.coeffGt * (submodUniv_2 r s l m : ℝ) + (valLtOne2 U LtA.equivPerm_2 * (submodUniv_2 r s l m : ℝ) + idlEqP p (valLtOne2 U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := depIffSupp.1 (addMembership_63 U c0 c1 h0 h1 hPi) _ (hsupp b hb)
    rwa [mLeAdd, mLeAdd, finsuppSingle_38, finsuppSingle_38] at h
  have eT : ∀ x : ℕ, ((sm26 m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) := by
    intro x; rw [sm26, Nat.cast_mul]
  refine ⟨Pt, by rw [hF, powEq_367, powEq_367, mul_pow, ← pow_mul, ← pow_mul, mul_assoc], ?_, ?_, ?_, ?_, ?_⟩
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.aevalEqCoeff} 1 0 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.b0A} 0 1 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.coeffGt} r 0 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.coeffGt} : Finset (LtA r)) LtA.coeffGt = 1 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.coeffGt} : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.equivPerm_2} 0 r ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp)) ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.equivPerm_2} : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.equivPerm_2} : Finset (LtA r)) LtA.equivPerm_2 = 1 := by simp [valLtOne2]
    rw [i1A, i2A, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine depIffSupp.2 fun b hb => ?_
    have h := hB {LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ 0 0 ((depMemAevalEq _ LtA.coeffGt LtA.aevalEqCoeff).ofeqA (by simp))
      ((depMemAevalEq _ LtA.equivPerm_2 LtA.b0A).ofeqA (by simp)) b hb
    have i1A : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) LtA.coeffGt = 0 := by simp [valLtOne2]
    have i2A : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) LtA.equivPerm_2 = 0 := by simp [valLtOne2]
    rw [i1A, i2A] at h
    push_cast at h
    linarith
end Arithmetic.A
end
end
/- P.M35531 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
theorem qMemDep_6 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) (h : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h
theorem hcertSubfield (dep135 : SubmodUnivCond_2) (hR : PrimeCharPCond_15) (depAux_139 : PrimeSubmodCond_2) (depAux_134 : PrimeSubfieldCond_19) (depAux_136 : PrimeSubfieldCond_24)
    (hS1 : PrimeLocalResolutionDataCond) (hL0Aux : MvPolyIsHomogCond_16) (hSt : PrimeMvPolyCond_41) (lKCond : PrimeMvPolyCond_48) (pderiv11 : PrimeSubfieldCond_28) (hOrderOfEqP : MvPolyMvPolyCond) : CardPrimeCond := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := dep135 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, hcert⟩ := hC p (APF.ResGeo.PFC p) (r ^ 2) (by omega) (by omega)
  refine ⟨univErase_4 d κ δ, arithmeticAux_115 d κ, ?_⟩
  rw [← hOrderOfEqP (APF.ResGeo.PFC p) d r κ δ h]
  exact pderiv11 p d r m k (powEqMul d r s l m κ / 2) τ (gam d r s l m κ τ) (germFilter d s l m κ)
    (fun j => grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j)) hd (by omega)
    (hS1 dep135 hR depAux_139 depAux_134 depAux_136 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ hcert τ hτ)
    (fun j hj => hSt hR depAux_139 hL0Aux s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨qMemDep_6 (lKCond s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (lKCond s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)
end Arithmetic.A
end
end
/- P.M33215 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
def inlInr_3 (n k : ℕ) (τ : ι → ℝ) : ArithCarrier ι φ s → ℝ
  | Sum.inl l => zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0
def tendstoAtTop (n : ℕ) (hn : 0 < n) : inrE (fun _ : ArithCarrier ι φ s => n) := ⟨(evalIff5, 0), hn⟩
def inlInr_14 (n k : ℕ) (τ : ι → ℝ) : ArithCarrier ι φ s → ℕ
  | Sum.inl l => zilberHeights n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0
def dep3 (n k : ℕ) (τ : ι → ℝ) (a : ProjH (fun _ : ArithCarrier ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : inrE (fun _ : ArithCarrier ι φ s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2) a
def BinFm (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) : psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) (F.coeff a)
def supportMonom_2 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) : psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  BinFm p K n k hn τ (p ^ (n - 1) * E) F
def wittVector_26 (n : ℕ) : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(evalIff5, j), h.2⟩ else 0
def wittVector_5 (n kkA : ℕ) : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kkA + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * wittVector_26 (ι := ι) (φ := φ) (s := s) p K n ^ i
def aevalEqInl_3 (n k : ℕ) (τ : ι → ℝ) : psIdl K (fun _ : ι => n) →ₐ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n (zilberHeights n k τ l))
def arithmeticAux_15 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(mvPolySupport n k : ℝ) * γ j⌉₊ + n * k
def subfieldAux_49 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)
def subfieldAux_33 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def subfieldAux_16 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (ArithCarrier_3 κ φ s) (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n) :=
  fun i => aeval (aevalId p (fun _ : ArithCarrier ι φ s => n) (ResGeo.PFC p)) (mvPolyAux_53 n k τ ρ u i)
def subfieldAux_30 (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (inrAevalIff s j f))) ^ g j f
end
def CardMvPolyCond_10 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (AevalEqSubmodSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ ConstTuple.submodSubfield_8 p n k (subfieldAux_49 p n ρ) τ γ (subfieldAux_33 p n u g) i,
    aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P ∈ smDep p _ (ResGeo.PFC p) (inlInr_3 (s := s) n k τ) (arithmeticAux_15 n k γ i) ∧
    supportMonom_2 (s := s) p (ResGeo.PFC p) n k hn τ (arithmeticAux_15 n k γ i) (aevalEqInl_3 (s := s) p (ResGeo.PFC p) n k τ P) ∈
      null p (ResGeo.PFC p) n (trEqMul k) (subfieldAux_16 (s := s) p n k τ ρ u) (inlSubgroup (s := s) n k τ u) (inrAevalIff_2 k γ) (subfieldAux_30 (s := s) p n g) (i + 1)
def MvPolyPrimeCond_12 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : psIdl (ResGeo.PFC p) (fun _ : ι => n)),
    aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P ∈ smDep p _ (ResGeo.PFC p) (inlInr_3 (s := s) n k τ) E →
  ∀ z' : ArithCarrier ι φ s → ℤ, ZMODH q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (ResGeo.PFC p) _ (wittVec2 p (ResGeo.PFC p) z') (supportMonom_2 (s := s) p (ResGeo.PFC p) n k hn τ E (aevalEqInl_3 (s := s) p (ResGeo.PFC p) n k τ P)) = 0 →
    ev (ResGeo.PFC p) _ (wittVec2 p (ResGeo.PFC p) z) P = 0
def ArithCond_329 : Prop := CardMvPolyCond_10 → MvPolyPrimeCond_12 → CardMvPolyCond_4
end Arithmetic.E.ConstStmt
end
end
/- P.M38878 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def submodAux_141 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  restrictSupport K {a | dep3 p n k τ a ≤ N}
def submodAux_111 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (psIdl K (fun _ : ArithCarrier ι φ s => n)) :=
  restrictSupport K {a | dep3 p n k τ a = N}
open Classical in
def pNeTotalDegree (n : ℕ) (hn : 0 < n) : psIdl K (fun _ : ArithCarrier ι φ s => n) →ₐ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) :=
  aeval fun v => if v = tendstoAtTop n hn then 1 else X v
def algebraicIndependent_2 : ArithCarrier ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def inrInl_9 (n : ℕ) (hn : 0 < n) : psIdl K (fun _ : ArithCarrier ι φ s => n) := X (tendstoAtTop n hn) ^ p ^ (n - 1)
def inrInl_8 (n : ℕ) : Pt p (ArithCarrier ι φ s) (psIdl K (fun _ : ArithCarrier ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + wittVector_26 p K n
  | l => aevalId p (fun _ : ArithCarrier ι φ s => n) K l
end
def arithmeticAux_29 (n k : ℕ) : ℕ := 3 * mvPolySupport n k * k ^ 3
def PrimeSubmodCond : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)),
  (F ∈ submodAux_141 p K n k τ N → G ∈ submodAux_141 p K n k τ N' → BinFm p K n k hn τ (N + N') (F * G) = BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G) ∧
  BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (tendstoAtTop n hn) ^ N' ∧
  BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G ∧
  (∀ c : K, BinFm p K n k hn τ N (c • F) = c • BinFm p K n k hn τ N F) ∧
  (F ∈ submodAux_141 p K n k τ N → BinFm p K n k hn τ N F ∈ submodAux_111 p K n k τ N) ∧
  (∀ d : ℝ, F ∈ smDep p _ K 1 d → BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d → BinFm p K n k hn τ N F ∈ smDep p _ K algebraicIndependent_2 d) ∧
  (∀ E : ℕ, F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ submodAux_111 p K n k τ N → BinFm p K n k hn τ N (pNeTotalDegree K n hn G) = G)
def PrimeRestrictSupportCond : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : psIdl K (fun _ : ι => n)),
  aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (tendstoAtTop n hn) = 0} ∧
  aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K algebraicIndependent_2 0 ∧
  (∀ d e : ℝ, P ∈ smDep p _ K 1 d → P ∈ smDep p _ K (fun l => (zilberHeights n k τ l : ℝ)) e →
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K (inlInr_3 n k τ) (e + (n - 1) * d) ∧
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ smDep p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, aevalEqInl_3 (s := s) (φ := φ) p K n k τ (grpOver p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    grpOver p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → ArithCarrier ι φ s) U))
def MvPolyPrimeCond_6 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ).toRingHom (subfieldAux_49 p n ρ i)).coeff j =
    (wittVector_5 p (ResGeo.PFC p) n (supportSup (zilberHeights n k τ) (ρ i)) *
      aeval (inrInl_8 p (ResGeo.PFC p) n) (hom (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i))).coeff j ∧
  pNeTotalDegree (ResGeo.PFC p) n hn ((subfieldAux_16 (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (inrInl_8 p (ResGeo.PFC p) n) (hom (s := s) (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i))).coeff j
def MvPolyPrimeCond_8 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ submodAux_111 p (ResGeo.PFC p) n k τ (supportSup (zilberHeights n k τ) (ρ i) * p ^ j)
def MvPolyPrimeCond_11 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ sm15 p (ResGeo.PFC p) n k (subfieldAux_49 p n ρ), ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (c * A) ∈ smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) (arithmeticAux_29 n k) ∧
    supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_29 n k) (aevalEqInl_3 (s := s) p (ResGeo.PFC p) n k τ (c * A)) ∈
      sm15 p (ResGeo.PFC p) n (trEqMul k) (subfieldAux_16 (s := s) p n k τ ρ u) * smDep p _ (ResGeo.PFC p) 1 (2 * (arithmeticAux_29 n k : ℝ))
def PrimeWittVectorCond_5 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (kkA : ℕ), ∀ j < n,
  (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff j ∈ submodAux_141 p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : ProjH (fun _ : ArithCarrier ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧ 0 < v.1.2}
def PrimeWittVectorCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0
def ArithCond_230 : Prop := PrimeSubmodCond → PrimeRestrictSupportCond → PrimeWittVectorCond_5 → PrimeWittVectorCond_7 → MvPolyPrimeCond_6 → MvPolyPrimeCond_8 → MvPolyPrimeCond_11
def NumFieldGermCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A) ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) (arithmeticAux_29 n k) ∧
    supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_29 n k) (aevalEqInl_3 (s := s) p (ResGeo.PFC p) n k τ (subfieldAux_33 p n u g j f * A)) ∈
      (Submodule.span _ {subfieldAux_30 (s := s) p n g j f} ⊔ sm15 p (ResGeo.PFC p) n (trEqMul k) (subfieldAux_16 (s := s) p n k τ ρ u)) *
        smDep p _ (ResGeo.PFC p) 1 (2 * (arithmeticAux_29 n k : ℝ))
def MvPolyPrimeCond_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι φ s => n),
    α ∈ smDep p _ _ 1 (2 * (a + G)) ∧ β ∈ smDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ smDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrA j f 0)) ^ G * β +
      ((subfieldAux_16 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ
def MvPolyPrimeCond_5 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : ArithCarrier_3 κ φ s),
  ((subfieldAux_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      grpOver p _ (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_53 n k τ ρ u i)) ∧
    ((subfieldAux_16 (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ sm15 p (ResGeo.PFC p) n (trEqMul k) (subfieldAux_16 (s := s) p n k τ ρ u)
def LangCond_2 : Prop := PrimeSubmodCond → PrimeRestrictSupportCond → MvPolyPrimeCond_5 → NumFieldGermCond
def CardMvPolyCond_19 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (AevalEqSubmodSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (zilberHeights n k τ l : ℝ) ≤ mvPolySupport n k * τ l + 1 ∧ zilberHeights n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (mvPolySupport n k : ℝ) * γ i + n * k ≤ arithmeticAux_15 n k γ i ∧
    n * k + arithmeticAux_15 n k γ i ≤ arithmeticAux_29 n k ∧ subgroupAux_14 n k * arithmeticAux_15 n k γ i ≤ inrAevalIff_2 k γ i) ∧
  4 * arithmeticAux_29 n k + 2 * k ≤ trEqMul k
def ArithCond_330 : Prop := PrimeSubmodCond → PrimeRestrictSupportCond → MvPolyPrimeCond_11 → NumFieldGermCond → MvPolyPrimeCond_4 → MvPolyPrimeCond_5 → CardMvPolyCond_19 → CardMvPolyCond_10
end Arithmetic.E.ConstStmt
end
end
/- P.M63757 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
namespace CardMvPolyCond_3
theorem arithmeticBound (a b : ℤ) : intHt (a * b) ≤ intHt a + intHt b := by
  unfold intHt
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  apply max_le
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le
theorem prodLeSum_2 {α : Type} (t : Finset α) (x : α → ℤ) : intHt (∏ i ∈ t, x i) ≤ ∑ i ∈ t, intHt (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [intHt]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (arithmeticBound _ _).trans (by linarith)
theorem totalDegreeBound_10 {ι : Type} (w : ι → ℕ) (U : MvPolynomial ι ℤ) (B : ℕ) (hw : ∀ i, w i ≤ B) :
    supportSup w U ≤ U.totalDegree * B := by
  unfold supportSup
  apply Finset.sup_le
  intro a ha
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)
theorem valuePos_74 (k : ℕ) (hk : 1 ≤ k) : 0 < mvPolySupport_3 k ∧ mvPolySupport_3 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h6Aux : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold mvPolySupport_3
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
theorem valuePos_87 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (mvPolySupport n k : ℝ) ∧ 1 / (mvPolySupport n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h8Aux : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [powEq_111]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) h8Aux⟩
theorem subgroupNonneg_3 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ subgroupAux_14 n k := by
  have := valuePos_74 k hk
  have := valuePos_87 n k hk
  unfold subgroupAux_14
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)
theorem subgroupLeMul (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have extAux_14 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have hKneImpl : (k : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < k).ne'
  have inlInr : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k = (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold subgroupAux_14 mvPolySupport_3 mvPolySupport_2
    rw [powEq_111]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
  gcongr
  linarith
end CardMvPolyCond_3
open CardMvPolyCond_3 in
theorem logNonneg_4 : CardMvPolyCond_3 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs AevalEqSubmodSystem J z ρ u g τ γ M hJA hC hM lam80
  obtain ⟨hz, hρ, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hscAux : (mvPolySupport_2 k : ℝ) = 4 * k := by simp [mvPolySupport_2]
  have hkH : (trEqMul k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [trEqMul]
  have hT0Aux := subgroupNonneg_3 n k hk
  have hT := subgroupLeMul n k hk hnk
  obtain ⟨he0, he1⟩ := valuePos_74 k hk
  obtain ⟨hr0, hr1⟩ := valuePos_87 n k hk
  have hOrderBd : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by
    gcongr
    linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hw : ∀ l, 0 ≤ inlSubgroup (s := s) n k τ u l ∧ inlSubgroup (s := s) n k τ u l ≤ 1 / 4 := by
    intro l
    rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · show 0 ≤ (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ∧ (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ≤ 1 / 4
      have real51 : (zilberHeights n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
        exact_mod_cast powLeRightLeTransLe n k τ l (hz l).2
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hT0Aux, ?_⟩
      calc (zilberHeights n k τ l : ℝ) * subgroupAux_14 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k :=
            mul_le_mul_of_nonneg_right real51 hT0Aux
        _ ≤ 1 / 4 := by linarith
    · show 0 ≤ subgroupAux_14 n k ∧ subgroupAux_14 n k ≤ 1 / 4
      have := mul_le_mul_of_nonneg_right hN1 hT0Aux
      exact ⟨hT0Aux, by linarith⟩
    · fin_cases a
      · show 0 ≤ 1 / (4 * (mvPolySupport_2 k : ℝ)) ∧ 1 / (4 * (mvPolySupport_2 k : ℝ)) ≤ 1 / 4
        rw [hscAux]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · show 0 ≤ (supportSup (zilberHeights n k τ) (u j f) : ℝ) * subgroupAux_14 n k ∧ (supportSup (zilberHeights n k τ) (u j f) : ℝ) * subgroupAux_14 n k ≤ 1 / 4
        have hSupportSupLeMul : (supportSup (zilberHeights n k τ) (u j f) : ℝ) ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have h1 := totalDegreeBound_10 (zilberHeights n k τ) (u j f) ((n + 1) * k ^ 2) (fun l => powLeRightLeTransLe n k τ l (hz l).2)
          have h2 : (u j f).totalDegree ≤ k := ((hu j j.isLt).1 f).1.1
          have h3 := Nat.mul_le_mul_right ((n + 1) * k ^ 2) h2
          exact_mod_cast h1.trans h3
        refine ⟨mul_nonneg (Nat.cast_nonneg _) hT0Aux, ?_⟩
        calc (supportSup (zilberHeights n k τ) (u j f) : ℝ) * subgroupAux_14 n k ≤ (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2) * subgroupAux_14 n k :=
              mul_le_mul_of_nonneg_right hSupportSupLeMul hT0Aux
          _ = (k : ℝ) * (((n : ℝ) + 1) * (k : ℝ) ^ 2 * subgroupAux_14 n k) := by ring
          _ ≤ (k : ℝ) * (3 / (40 * (k : ℝ))) := mul_le_mul_of_nonneg_left hT hK0.le
          _ = 3 / 40 := by field_simp
          _ ≤ 1 / 4 := by norm_num
      · show 0 ≤ (1 / 4 + mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) ∧ (1 / 4 + mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) ≤ 1 / 4
        rw [hscAux]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
      · show 0 ≤ (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) ∧
          (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) ≤ 1 / 4
        rw [hscAux]
        refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
        rw [div_le_iff₀ (by linarith)]
        linarith
  have hplAux : ∀ j < s, (∀ f, g j f ≤ trEqMul k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      intHt (eval z (u j f)) ≤ (mvPolySupport_2 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ inrAevalIff_2 k γ j ∧
      inrAevalIff_2 k γ j + 1 / (trEqMul k : ℝ) ≤ ∑ f, g j f * (intHt (eval z (u j f)) / (mvPolySupport_2 k * J)) := by
    intro j hj
    obtain ⟨hf, hAevalEqPow, hValueNonneg_24, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hAevalEqPow, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold trEqMul
      omega
    · unfold M'
      have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      have h2 : (∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f')) ∣ ∏ j' : Fin s, ∏ f', eval z (u j' f') :=
        Finset.dvd_prod_of_mem (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _)
      exact dvd_mul_of_dvd_right (h1.trans h2) M
    · rw [hscAux]
      have := mul_le_mul_of_nonneg_right hK hJA.le
      linarith [(hf f).2.2.2]
    · unfold inrAevalIff_2
      rw [hscAux]
      have : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    · have hsum : ∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / (mvPolySupport_2 k * J)) =
          (∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro f _
        rw [hscAux]
        ring
      rw [hsum]
      unfold inrAevalIff_2
      rw [hscAux, hkH]
      have finsuppSingle_53 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
        have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith
      have e : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) = (γ j + 1 / k) / (4 * k) := by
        ring
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
            ≤ (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (2 * k) / (4 * k) := by linarith
        _ = (γ j + 1 / k) / (4 * k) := e
        _ ≤ _ := by gcongr
  refine ⟨hw, hplAux, ?_, ?_⟩
  · unfold M'
    refine mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun f _ => ?_)
    exact ((hu j j.isLt).1 f).2.2.1.ne'
  · unfold M'
    have hprodA : intHt (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, intHt (eval z (u j f)) :=
      (prodLeSum_2 _ _).trans (Finset.sum_le_sum fun j _ => prodLeSum_2 _ _)
    have hSumLeN : ∑ j : Fin s, ∑ f, intHt (eval z (u j f)) ≤ ∑ j : Fin s, ∑ _f : φ, J / 4 :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
    have hcountA : ∑ _j : Fin s, ∑ _f : φ, J / 4 = (s : ℝ) * (Fintype.card φ : ℝ) * (J / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring
    have hsK : (s : ℝ) ≤ k := by exact_mod_cast hs
    have hOneEq_17 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
    have hPowEqLeSelfPow_26 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    have hPowEqPowLePowRight_141 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 9 := pow_le_pow_right₀ hK (by norm_num)
    have hCardEqMulLeMulLeft : (s : ℝ) * (Fintype.card φ : ℝ) ≤ (k : ℝ) ^ 9 := by
      have := mul_le_mul hsK hOneEq_17 (Nat.cast_nonneg _) hK0.le
      nlinarith
    have hA := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_26 hJA.le
    have hB := mul_le_mul_of_nonneg_right hCardEqMulLeMulLeft (by linarith : (0 : ℝ) ≤ J / 4)
    have hC0Aux : (0 : ℝ) ≤ (k : ℝ) ^ 9 * J := mul_nonneg (by positivity) hJA.le
    have hMLeP := arithmeticBound M (∏ j : Fin s, ∏ f, eval z (u j f))
    rw [hkH, hscAux]
    nlinarith
end Arithmetic.E.ConstStmt
end
end
/- P.M46731 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
structure Frobenius {A : AGG} (d : ArakDeg A) (n : ℕ) where
  c₀ : ℝ
  hA : d.NumMap c₀
  W : Finset Nat.Primes
  pmin : ℕ
  real18 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ real18
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  hValueNonneg_3 : 0 ≤ κ
  eXA : ℝ
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n
  lam3 : ∀ P ∈ W, SmOnePt (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), LocU (fun ω α => E α ω) → ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, PPM.ValMvP (ζ' P) κ'
  opTgt : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    LocU (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ eXA * ∑ q, (a q : ℝ)
  srScale2 : ℕ → ℝ → ℝ
  cbA : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin → Ar5 (ζ P) κ α γ a k (srScale2 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  hZNonneg : ∀ z ∈ sizes, 0 ≤ z
  hEvenA : ℕ
  hL : ℝ
  logAck : ℝ
  eL : ℝ
  real26 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.IsFinGenerated (lift z j) ∧ BinFm.IntStep (lift z j) hEvenA ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + logAck ∧
    ∀ P ∈ W, ∃ E, ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E real26 ∧
      dist (A.reduceFil P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η
namespace Frobenius
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n)
def SmH (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y S.ratFuncSubmodule ∧ d.D y ≤ S.TrdegOverCondition
def lamBinEntropy_2 : ℝ := 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η
def algIndepEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
def binBd (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.real18))
def EvalGtNcard (m : ℝ) (q : Nat.Primes → Prop) : Prop := ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end Frobenius
variable {A : AGG} {d : ArakDeg A} {n : ℕ}
structure PowSqLe (S : Frobenius d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  subA : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  real18 : S.real18 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  zilberHeights : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  eXA : 0 ≤ S.eXA ∧ S.eXA ≤ √(2 * n) * S.lam / t ^ 2
  srScale2 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.srScale2 k s ∧ S.srScale2 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  hEvenA : (S.hEvenA : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  logAck : 0 ≤ S.logAck ∧ S.logAck ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  real26 : 0 ≤ S.real26 ∧ S.real26 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  ratFuncSubmodule : S.ratFuncSubmodule = ⌊J ^ (1 / 4 : ℝ)⌋₊
  TrdegOverCondition : S.TrdegOverCondition = J ^ 3
  η : S.η = J⁻¹ ^ 2
end Arithmetic.E
end
end
/- P.M52549 -/
section
namespace Arithmetic.E.PosMatSubD
theorem abcStatementEqLog (x : ℚ) : AbcStatement.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one, ← Rat.mulHeight₁_eq_max]
  rfl
theorem coprimeCoprimeSelfAddRight : CoprimeAbcStatementCond := by
  intro a b c ha hb hab habc
  subst habc
  have hac : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.2 hab
  have hc0 : (0 : ℤ) < ((a + b : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < a + b)
  have hcop : Nat.Coprime ((a : ℤ)).natAbs (((a + b : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hac
  have hx : ((a : ℚ) / ((a + b : ℕ) : ℚ)) = (((a : ℤ) : ℚ) / (((a + b : ℕ) : ℤ) : ℚ)) := by
    push_cast; rfl
  have hnum : ((a : ℚ) / ((a + b : ℕ) : ℚ)).num = (a : ℤ) := by
    rw [hx]; exact Rat.num_div_eq_of_coprime hc0 hcop
  have hden : ((((a : ℚ) / ((a + b : ℕ) : ℚ)).den : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by
    rw [hx]; exact Rat.den_div_eq_of_coprime hc0 hcop
  have hProdEqDerivation : ((a : ℚ) / ((a + b : ℕ) : ℚ)).den = a + b := by exact_mod_cast hden
  rw [abcStatementEqLog, hnum, hProdEqDerivation, Int.natAbs_natCast, max_eq_right (by omega)]
theorem oneLeAbcStatement (m : ℕ) : 1 ≤ AbcStatement.naturalRadical m := by
  unfold AbcStatement.naturalRadical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
theorem expLePow_3 (A : ℕ) : Real.exp (A : ℝ) ≤ (3 : ℝ) ^ A := by
  have h1 : Real.exp (A : ℝ) = Real.exp 1 ^ A := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  have h2 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  exact pow_le_pow_left₀ (Real.exp_pos 1).le h2 A
theorem hcposDivNeZero : AbcStatementRelativeInequalityAt_6 := by
  intro hHt hLogBound ε A hε isInt181 a b c ha hb hab habc
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hx0 : ((a : ℚ) / c) ≠ 0 := div_ne_zero (by exact_mod_cast ha.ne') hc0
  have hx1 : ((a : ℚ) / c) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hc0] at h
    have : a = c := by exact_mod_cast h
    omega
  have h := isInt181 ℚ (Module.finrank_self ℚ) ((a : ℚ) / c) hx0 hx1
  have hd : Real.log |((NumberField.discr ℚ : ℤ) : ℝ)| = 0 := by
    rw [NumberField.discr_rat]; simp
  rw [hHt a b c ha hb hab habc, hd] at h
  have hN := hLogBound a b c ha hb hab habc
  set R : ℝ := (AbcStatement.naturalRadical (a * b * c) : ℝ) with hR
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast oneLeAbcStatement _
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have diffExp : Real.log c ≤ (1 + ε) * Real.log R + A := by
    have := mul_le_mul_of_nonneg_left hN (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  have hexpAux : (c : ℝ) ≤ Real.exp (A : ℝ) * R ^ (1 + ε) := by
    rw [Real.rpow_def_of_pos hIdealEqPosOfNeZero, ← Real.exp_add]
    calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hcpos).symm
      _ ≤ Real.exp (A + Real.log R * (1 + ε)) := by
        apply Real.exp_le_exp.2; linarith
  have arithmeticCond_166 : 0 ≤ R ^ (1 + ε) := (Real.rpow_pos_of_pos hIdealEqPosOfNeZero _).le
  calc (c : ℝ) ≤ Real.exp (A : ℝ) * R ^ (1 + ε) := hexpAux
    _ ≤ (3 : ℝ) ^ A * R ^ (1 + ε) := mul_le_mul_of_nonneg_right (expLePow_3 A) arithmeticCond_166
    _ = ((3 ^ A : ℕ) : ℝ) * R ^ (1 + ε) := by push_cast; rfl
end Arithmetic.E.PosMatSubD
end
/- P.M12169 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.modularCard
theorem arithmeticAux_232 (hP : PrimrecCond) (hC : PrimcodableComputableCond) (hK : ComputableLamEqCond) (hA : ComputableMatrixCond_7) : Arithmetic.E.BlockSizeComputableCond := by
  intro blockSize cF blockSizeAux_15 hcF hO hF extraAux hG mvPolyAux_1030 placeCarrier_2
  obtain ⟨s, memSupportIffCoeffSum, kf, hmf, hkf, hc⟩ := mvPolyAux_1030
  obtain ⟨F, hFc, hF'⟩ := placeCarrier_2
  have hk : Computable₂ fun d t => powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) :=
    hK hP hC s memSupportIffCoeffSum kf hmf hkf
  have hS : Computable₂ fun d t => blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))) :=
    blockSizeAux_15.comp₂ hk
  have hJA : Computable₂ fun d t => F (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ hJA (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)))) + 1) *
      blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF hJA hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) hd (unfoldLe d t)
  obtain ⟨k, hk⟩ : ∃ k, k = powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  have hcalc := hF' (LtA (lamEqMatrix d t) × Fin d) (Fin 7 × Fin d) Unit (memSupportIffCoeffSum (lamE s d t) + 1) (d + 1) (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl)
  have hOneBound_27 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 hcalc
  rw [hk] at hOneBound_27
  exact hG cF hF extraAux s (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t)) d t _ _ hd (hc _) hOneBound_27
theorem arithmeticAux_221 (hP : PrimrecCond) (hH : CoprimeAbcStatementCond) (hV : HeightOneSpectrumIdealCond) (hI : InjectiveHeightOneSpectrumCond) (hN : ArithCond_185) (hQ : AbcStatementRelativeInequalityAt_6) :
    Arithmetic.E.AbcStatementComputableRelativeAbc := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)
end Arithmetic.E.PosMatSubD
end
