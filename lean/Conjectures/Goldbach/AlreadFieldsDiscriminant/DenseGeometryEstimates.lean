import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc
import Conjectures.Goldbach.AlreadFieldsDiscriminant.DerivativeIdealElimination
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits5

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M60367 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {w w' Θ : S.X}
/-- 由线性关系推出S.matrixPowerSeries非正。 -/
theorem mat24.valueNonpos_14 (h : S.mat24 T) (hz : S.valLePow3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  have h₁ : S.indepCond (S.isAlgIsRing T) z ≤ S.D (S.isAlgIsRing T) := hz _
  have h₂ := h.inlCondTransEqLe
  rw [matrixPowerSeries]
  linarith
/-- 由线性关系推出S.valPrimes等条件同时成立。 -/
theorem valPrimes.valuationPrimesEqZero (hz : S.valLePow3.Top (P₀ R) z) (h : S.valPrimes z T) (h' : S.valPrimes z T') :
    S.valPrimes z (T ⊔ T') ∧ S.valPrimes z (T ⊓ T') ∧ S.withZeroMultiplicative T T' = 0 := by
  have h₁ := h.1.addBound_204 h'.1 z
  have h₂ := (h.1.smEqTop h'.1).valueNonpos_14 hz
  have h₃ := (h.1.degLeN h'.1).valueNonpos_14 hz
  have h₄ := h.1.valueNonneg_75 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.smEqTop h'.1, by linarith⟩, ⟨h.1.degLeN h'.1, by linarith⟩, by linarith⟩
/-- 改写后证明S.valPrimes的等价刻画。 -/
theorem valuationPrimesIff (e : S.valLePow3.ν (P₀ R) w = S.valLePow3.ν (P₀ R) w') : S.valPrimes w T ↔ S.valPrimes w' T := by
  unfold valPrimes matrixPowerSeries indepCond
  rw [e]
/-- 由线性关系推出T'的上界。 -/
theorem relBound_45 (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.cPair w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box (w') (Θ)) : S.X) = (APF.Ultralimits.MetricCone.box (w) (Θ))) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') :
    S.withZeroMultiplicative T T' ≤ (c₁ - c₀) * rel (S.idlInc T) (S.idlInc T') := by
  have up : ∀ {V : S.sa3}, S.mat24 V → S.matrixPowerSeries ((APF.Ultralimits.MetricCone.box (w) (Θ))) V ≤ RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) := fun {V} hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) ((APF.Ultralimits.MetricCone.box (w) (Θ))) ≤ S.D (S.isAlgIsRing V) + MetricCone.cPair (S.isAlgIsRing V) Θ :=
      hw.logLeRk3 valRingEqOne.1 valRingEqOne.2 hD hi (S.isAlgIsRing V)
    have h₂ := hV.inlCondTransEqLe
    rw [matrixPowerSeries, ← hV.matrixEq_370]
    linarith
  have low : ∀ {v : S.X} {V : S.sa3}, S.valLePow3.SmMat3 (P₀ R) v Θ → S.valPrimes v V →
      RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) ≤ S.matrixPowerSeries ((APF.Ultralimits.MetricCone.box (v) (Θ))) V := fun {v V} hr hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) v + MetricCone.cPair (S.isAlgIsRing V) Θ ≤ S.indepCond (S.isAlgIsRing V) ((APF.Ultralimits.MetricCone.box (v) (Θ))) := hr _
    have h₂ := hV.2
    rw [matrixPowerSeries] at h₂ ⊢
    rw [← hV.1.matrixEq_370]
    linarith
  have h₁ := h.1.addBound_204 h'.1 ((APF.Ultralimits.MetricCone.box (w) (Θ)))
  have h₂ := up (h.1.smEqTop h'.1)
  have h₃ := up (h.1.degLeN h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := L2F.matLeMul2 le_sup_right hi'
  have h₇ := L2F.mulLeMat2 (inf_le_left (b := S.idlInc T')) lo
  rw [e] at h₄
  rw [idealInc] at h₂
  rw [idealInc2] at h₃
  rw [← relEqSub2] at h₆
  rw [← rel] at h₇
  linarith
/-- 由线性关系推出和式的上界。 -/
theorem finLeSum (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.cPair w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box (w') (Θ)) : S.X) = (APF.Ultralimits.MetricCone.box (w) (Θ))) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    (∑ f, (valSr.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.idlInc T) (S.idlInc T') ≤ ∑ f, S.lengthA (u f) (g f) T T' := by
  have h₁ := relBound_45 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.finBound_3 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith
end IndepH
end APF.Ultralimits
end
end

/- P.M36259 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
section
variable {d n : ℕ}
end
section
variable {d n : ℕ}
end
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}
end
end Arithmetic.WittVan
end
end
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 用反证法证明两项为零。 -/
private theorem qEqZero_11 {Q : psIdl K (depA 1 n)} {y : Pt p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ smDep p _ K 1 0) (hy : Q ∈ smDep4 _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra hvAux
    have h1 := depIffSupp.1 hQ a ha
    have h2 : (a v : ℝ) * natBd p v ≤ idlEqP p 1 a := by
      rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 hvAux
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * natBd p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (valPos16 (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * natBd p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hvAux)) (valPos16 v)
    linarith
  have h0 := (depEqZero2.1 hy) 0 (by simpa [idlEqP] using hθ.le)
  rw [depEqOne, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]
/-- 用归纳法证明属于smDep。 -/
private theorem powMemDep_4 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} {γ : ℝ}
    (h : Q ∈ smDep p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ smDep p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep ih h
/-- 用归纳法证明属于smDep7。 -/
private theorem powMemSubmDep_5 {ι : Type} {dep : ι → ℕ} {Q : psIdl K dep} {θ : ℝ}
    (h : Q ∈ smDep7 p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ smDep7 p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mulDep6 ih (depIffSupp3.2 fun a ha => (depIffSupp5.1 h a ha).le)
/-- 用反证法证明Fac2。 -/
theorem leRflCastNonneg : Fac2 := by
  intro hZImpl hI hL n M p _ hB K _ _ _ θ Q hθ hQ hspecA
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ arIneq 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (inrE (depA 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine qEqZero_11 hθ (depIffSupp.2 fun a _ => ?_) (hspecA 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [idlEqP]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact qEqZero_11 hθ (by simpa using hQ) (hspecA 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hAevalGtElim
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have inlInr : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ inlInr, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have isIntegralAux_183 : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have hdmemAux : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have hDistEqTransLe : x - 1 < δ := Nat.sub_one_lt_floor x
  have hSubMemIdeal_2 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have vecMulVecAux : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have hLe_74 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast hdmemAux.trans (h1.trans (isIntegralAux_183.le.trans (h2.trans hSubMemIdeal_2)))
  have hNumberFieldEqBy : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left hDistEqTransLe (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← isIntegralAux_183]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : arIneq 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [arIneq, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ smDep p _ K 1 (γ : ℝ) := by
    refine depIffSupp.2 fun a ha => (depIffSupp.1 (powMemDep_4 hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := hSubMemIdeal_2
  obtain ⟨ρ, R, hρ, hR0Aux, hRs, hNsmulMemEq, hDegreeLeMul⟩ :=
    hZImpl p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ hAevalGtElim) hQi hδ1 hLe_74 hNumberFieldEqBy hp
  refine hR0Aux (hL p K m (arIneq 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine depIffSupp.2 fun a ha => (depIffSupp.1 hDegreeLeMul a ha).trans ?_
    have hMulEq_197 : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ arIneq 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (depA 1 (m + 1)) (wittVec2 p K ω)) with hq
    have hSubmDepEqBy_10 : Q ^ i ∈ smDep4 _ K (wittVec2 p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact powMemSubmDep_5 (Submodule.mem_comap.1 (hspecA ω hω)) hi1
    have valRingAux_116 : ∀ c : ℝ, c ≤ i * θ → idealDep p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((depEqZero2.1 hSubmDepEqBy_10) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left hdmemAux inlInr.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := isIntegralAux_183
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (valRingAux_116 _ hc) hNsmulMemEq
    exact depEqZero2.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')
end Arithmetic.WittVan
end
end
end

/- P.M26972 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
namespace DvdSubModModLe
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
end DvdSubModModLe
end Arithmetic.WittVan
end
end
end

/- P.M85002 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
noncomputable section
namespace Arithmetic.WittVan
/-- 先推导导数理想条件，再将一次情形提升至任意次数。 -/
theorem arithAux_132 (d : ℕ) : PrIsCl3 d := by
  have hp := hshiftHcoeff (mvPPoly6 mvPMvP asSumMem leftNeZeroRightNeZeroMul2 (hnormHcomapEq cardinalLeMvP finIffFg)) coeffZero
  have hz := hdropHstart hp (dvdTwo suppSubalg leftNeZeroRightNeZeroMul2 idealSubsetSpan wtFinsupp hp baseEqAddLe (outPr5 wtFinsupp) pushNot2)
  exact wittSupp amEquiv (leNonneg hz baseEqAddLe elimInrPoly) d
end Arithmetic.WittVan
end
end

/- P.M84298 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
/-- 取matrixAux_236为!![0, 1; 1, θ]。 -/
def matrixAux_236 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]
/-- 要求所需的P存在。 -/
def PrimeCharPCond_50 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        WVD.elim2 B' m (l * T) ((l + c) * T) T P
/-- 要求所需的P存在。 -/
def PrimeInfiniteCond (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ submAux_78 p K m θ r l T s
/-- 要求所需的h存在。 -/
def PrimeCharPCond_31 (m N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] (Q : psIdl K (depA 2 (m + 1)))
      (γ : ℝ),
    Q ≠ 0 → Q ∈ smDep2 p _ K 1 γ → γ ≤ N₁ → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧
        h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ idealDep p (2 * ((2 : ℕ) * m) + 1 + (2 : ℕ)) Q
/-- 取arithMonicCond_2为q + 4。 -/
def arithMonicCond_2 (q : ℕ) : ℕ := q + 4
/-- 取arithMonicCond_4为3 * q + 16。 -/
def arithMonicCond_4 (q : ℕ) : ℕ := 3 * q + 16
/-- 由arithMonicCond_2构造arithMonicCond_3。 -/
def arithMonicCond_3 (q : ℕ) : ℕ := arithMonicCond_2 q + 1 + 2 * arithMonicCond_4 q
/-- 取arithMonicCond为arithMonicCond_3 q + 3。 -/
def arithMonicCond (q : ℕ) : ℕ := arithMonicCond_3 q + 3
/-- 用幂运算定义sizeDepthFactorial。 -/
def sizeDepthFactorial (q l : ℕ) : ℕ := 4 ^ ((l + arithMonicCond_2 q + 1) / 2) - 1
/-- 用幂运算定义arithMonicCond_5。 -/
def arithMonicCond_5 (q l : ℕ) : ℕ :=
  (2 * (8 * (sizeDepthFactorial q l + 1) ^ 2 * (l + (arithMonicCond_3 q + 2))) + 1) ^ (4 * sizeDepthFactorial q l + 2)
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
end

/- P.M80774 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
/-- 要求维数恒等式。 -/
def PrimeWittVectorCond_27 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : psIdl K (depA 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (finrankEqDep p K m θ e) =
      WVD.arActA (matrixAux_236 θ)
        ![Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 1 ^ e *
            Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 2,
          Pt.map (φ : psIdl K (depA 3 (m + 1)) →+* S) (aevalId p (depA 3 (m + 1)) K) 0]
/-- 要求乘积的上界。 -/
def PrimeCharPCond_93 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : psIdl K (depA 2 (m + 1))),
    WVD.elim2 (fun v => matrixAux_236 (θ v)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : ProjH (depA 2 (m + 1))) (a : ProjH (depA 3 (m + 1))),
      a ∈ (ev K _ (finrankEqDep p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * XNeZeroWt.wt p I ≤ a (succPos m)
/-- 要求idlEqP恒等式。 -/
def PrimeFinsuppCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : ProjH (depA 2 (m + 1))),
    idlEqP p 1 a = (Finsupp.weight (WVD.dep15 p) (a.mapDomain fun v : inrE (depA 2 (m + 1)) => v.1) :
            ℝ) / (p : ℝ) ^ m
/-- 要求PrimeInfiniteCond。 -/
def ArithMonicCondCond : Prop := ∀ q c m l : ℕ, PrimeCharPCond_50 2 q c m l → PrimeInfiniteCond q (c + 2) m l
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
/-- 要求属于submAux_78。 -/
def PrimeWittVectorCond_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (I : ProjH (depA 2 (m + 1))),
    P ∈ submAux_78 p K m θ r l T s → 2 * (m + 1) * idlEqP p 1 I ≤ T →
        D p K I P ∈ submAux_78 p K m θ r l T (s + 1)
/-- 要求所需的P₁存在。 -/
def PrimeWittVectorCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))), P ∈ submAux_78 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : psIdl K (depA 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ submAux_78 p K m θ r l T s ∧
        P₁ ∈ smDep2 p _ K 1 γ
/-- 要求PrimeInfiniteCond_2。 -/
def FactorialCond : Prop :=
  ∀ q s m l κ : ℕ, PrimeInfiniteCond q s m l → PrimeCharPCond_31 m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    PrimeInfiniteCond_2 q (s + 1) l m κ
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
/-- 由多项式不等式推出IhCasesCond。 -/
theorem zeroLe (hA : ArithMonicCondCond) (hC : FactorialCond)
    (naturalAux_51 : ∀ q l : ℕ, PrimeCharPCond_50 2 q (arithMonicCond_3 q) (sizeDepthFactorial q l) l)
    (naturalAux_54 : ∀ m N : ℕ, 2 * m + 3 ≤ N → PrimeCharPCond_31 m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    IhCasesCond q (arithMonicCond q) (sizeDepthFactorial q) (arithMonicCond_5 q) := fun l =>
  hC q (arithMonicCond_3 q + 2) (sizeDepthFactorial q l) l (arithMonicCond_5 q l)
      (hA q (arithMonicCond_3 q) (sizeDepthFactorial q l) l (naturalAux_51 q l))
    (naturalAux_54 _ _ (by nlinarith [Nat.zero_le ((sizeDepthFactorial q l + 1) ^ 2 * (l + arithMonicCond_3 q))]))
end Arithmetic.HomogSquarefreeCond.MonicCond
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
namespace PrimeWittVectorCond_27
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEq_121 {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
end PrimeWittVectorCond_27
/-- 逐点验证该结论。 -/
theorem finCasesArithAction : PrimeWittVectorCond_27 := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [finrankEqDep, matrixAux_236, WVD.arActA, WVD.coeffEqSupp, Matrix.mulVec, dotProduct, Pt.map,
        Fin.sum_univ_two]
  · simp [finrankEqDep, matrixAux_236, WVD.arActA, WVD.coeffEqSupp, Matrix.mulVec, dotProduct, Pt.map,
        Fin.sum_univ_two,
      PrimeWittVectorCond_27.wittVectorEq_121]
    ring
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
namespace PrimeCharPCond_93
/-- 用外延性验证乘积为一。 -/
theorem mulEqOne_70 {A : Type} [CommRing A] (θ : A) :
    matrixAux_236 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixAux_236]
end PrimeCharPCond_93
/-- 改写后证明PrimeCharPCond_93。 -/
theorem infiniteOfInjective (hF : PrimeWittVectorCond_27) : PrimeCharPCond_93 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (XNeZeroWt.BindD K m) :=
    Infinite.of_injective _ (algebraMap K (XNeZeroWt.BindD K m)).injective
  refine XNeZeroWt.mLeSuccPos ?_ ha
  have hNeA : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, hF p K m _ (XNeZeroWt.polynomialMapAlgHom K m) (θ v) e]
  refine XNeZeroWt.polynomialDvdArithAction hP v (PrimeCharPCond_93.mulEqOne_70 (θ v)) he ?_ ?_ ?_ I
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.succPosEqPoly
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.evalNeZero_16 (hNeA 2 (by decide))
  · rw [XNeZeroWt.aevalEqEqSuccPos_3]; exact XNeZeroWt.evalNeZero_16 (hNeA 0 (by decide))
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
/-- 清分母后证明PrimeFinsuppCond。 -/
theorem castNeZeroOut : PrimeFinsuppCond := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [WVD.dep15, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
/-- 由多项式不等式推出ArithMonicCondCond。 -/
theorem mulLeMulRightSupp (hL : PrimeCharPCond_93) (hD : PrimeFinsuppCond) : ArithMonicCondCond := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => matrixAux_236 (θ v))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [submAux_78, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨depIffSupp.2 fun a ha => ?_, fun v e he torsionPoints_2 => ?_⟩
  · have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [submAux_85, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
namespace PrimeWittVectorCond_15
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
/-- 整理多项式得属于submAux_85。 -/
theorem addMembership_28 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : psIdl K (depA 2 (m + 1))}
    (h : P ∈ submAux_85 p K m θ e g) (I : ProjH (depA 2 (m + 1))) :
    D p K I P ∈ submAux_85 p K m θ e (g - (e + m + 1) * idlEqP p 1 I) := by
  simp only [submAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, mulEqDep, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdegAux : idlEqP p 1 L = idlEqP p 1 J + idlEqP p 1 I := by
    have htwAux : domDeg p L = domDeg p J + domDeg p I := by simpa using hL
    simp only [depE, htwAux, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [sm101, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hdegAux]; ring
end PrimeWittVectorCond_15
open PrimeWittVectorCond_15 in
/-- 由多项式不等式推出该结论。 -/
theorem degreeNonnegZeroLeOne : PrimeWittVectorCond_15 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [submAux_78, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hvAux⟩ := hP
  refine ⟨?_, fun v e he torsionPoints_2 => ?_⟩
  · have h := depMem I hd
    rw [depIffSupp] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := addMembership_28 (hvAux v e he torsionPoints_2) I
    simp only [submAux_85, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hJA := h J
    rw [sm101, mem_restrictSupport_iff] at hJA ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hJA ha)
    have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
namespace FactorialCond
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLePow_13 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith
end FactorialCond
/-- 由多项式不等式推出FactorialCond。 -/
theorem supportNonemptySubmod : ∀ (_ : PrimeWittVectorCond_15) (_ : PrimeWittVectorCond_2), FactorialCond := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hCardEqPowMem⟩ := hκ p hp K P₁ γ h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hCardEqPowMem)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have valRingAux_116 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact FactorialCond.addLePow_13 hIc)
  simpa using valRingAux_116
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
/-- 要求乘积的上界。 -/
def ArithMonicCondCond_5 : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ arithMonicCond_2 q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((arithMonicCond_2 q + 1) * 2) ≤
      2 ^ arithMonicCond_4 q
end Arithmetic.HomogSquarefreeCond.MonicCond
end
section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
namespace ArithMonicCondCond_5
/-- 由lt_two_pow_self推出和式的上界。 -/
theorem addLeLog_4 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
end ArithMonicCondCond_5
/-- 整理多项式得ArithMonicCondCond_5。 -/
theorem unfoldMulLeMulLeft : ArithMonicCondCond_5 := by
  intro q
  have h := ArithMonicCondCond_5.addLeLog_4 q
  unfold arithMonicCond_2 arithMonicCond_4
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end

/- P.M48805 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.MonicCond
open APF APF.PPM.WCP MvPolynomial
namespace PrimeWittVectorCond_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
variable (p m) in
/-- 按条件分段定义depAux_41。 -/
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2
omit [Fact p.Prime] in
/-- 分情形证明WVD.AnalyticAtH。 -/
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m
        (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) 0 m
        (WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 整理多项式得WVD.AnalyticAtH。 -/
private theorem mulGt_18 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (finrankEqDep p K m θ e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((wittVectorGt_3 σ θ).mul h0).ofeqA (zero_add σ)
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl
/-- 由线性关系推出Finsupp.weight恒等式。 -/
private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (finrankEqDep p K m θ e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v)
          (WVD.monotoneMvP _)
        (fun c => ?_) (z := finrankEqDep p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact mulGt_18 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith
/-- 整理多项式得所需的a存在。 -/
private theorem finsuppEq_32 {θ : WittVector p K} {e : ℕ} {I : ProjH (depA 2 (m + 1))}
    {P : psIdl K (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      idlEqP p 1 a = (Finsupp.weight (depAux_41 p m) b : ℤ) *
              ((p : ℝ) / (p : ℝ) ^ (m + 1)) + idlEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb']
  simp only [depE, htwAux, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring
/-- 改写后证明属于submAux_85。 -/
private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : psIdl K (depA 2 (m + 1))}
    (h : P + P' ∈ submAux_85 p K m θ e g) (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ submAux_85 p K m θ e g := by
  simp only [submAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankEqDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb
end PrimeWittVectorCond_2
open PrimeWittVectorCond_2 in
/-- 改写后证明该结论。 -/
theorem supportNonemptyWeightedHomogeneous : PrimeWittVectorCond_2 := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (idlEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, idlEqP p 1 a = idlEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, idlEqP p 1 a ≠ idlEqP p 1 a₀ := fun a ha hdegAux => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegAux, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, ?_, depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [submAux_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupp.2 fun a ha => depIffSupp.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2
end Arithmetic.HomogSquarefreeCond.MonicCond
end
end
namespace Arithmetic.HomogSquarefreeCond.MonicCond
/-- 由整数约束推出PrimeCharPCond_31。 -/
theorem factorialMulLeMulRight (m N : ℕ) (hN : 2 * m + 3 ≤ N) : PrimeCharPCond_31 m N ((N + 1) ^ (4 * m + 2)) := by
  have le : WittVan.fac5 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := WittVan.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩
/-- 由zeroLe推出IhCasesCond。 -/
theorem factorialAux_40 (q : ℕ) : IhCasesCond q (arithMonicCond q) (sizeDepthFactorial q) (arithMonicCond_5 q) :=
  zeroLe (mulLeMulRightSupp (infiniteOfInjective finCasesArithAction) castNeZeroOut)
      (supportNonemptySubmod degreeNonnegZeroLeOne supportNonemptyWeightedHomogeneous)
    (fun q l => Arithmetic.E.MonicCond.WinWt.outPrime_3 2 q _ _ l
      (Arithmetic.E.MonicCond.WinWt.arithBoundedDegree 2 (q + 1) (arithMonicCond_2 q) (arithMonicCond_4 q) (unfoldMulLeMulLeft q).1
          (unfoldMulLeMulLeft q).2 l))
    factorialMulLeMulRight q
end Arithmetic.HomogSquarefreeCond.MonicCond
end

/- P.M17004 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
namespace Arithmetic.HomogSquarefreeCond
namespace CardMaxCandidateOrderCond
/-- 由多项式不等式推出和式的上界。 -/
theorem addBound_404 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith
/-- 由整数约束推出submMaxBeta_3的上界。 -/
theorem addBound_261 {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    submMaxBeta_3 d q s l m κ j ≤ submMaxBeta q s l m + submMaxBeta_3 d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : submAux_77 s l m ≤ submMaxBeta_2 q m * submAux_77 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold submMaxBeta_2; positivity)
    simp only [submMaxBeta_3, submMaxBeta]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [submMaxBeta_3]
    exact le_add_left (Nat.mul_le_mul_right _ h)
/-- 由整数约束推出乘积的上界。 -/
theorem mulLeAdd_42 {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ submMaxBeta_3 d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ submMaxBeta_5 q s l m κ := by unfold submMaxBeta_5; omega
  simp only [submMaxBeta_3]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * submMaxBeta_5 q s l m κ := Nat.le_mul_of_pos_right _ h₂
end CardMaxCandidateOrderCond
open CardMaxCandidateOrderCond in
/-- 由多项式不等式推出该结论。 -/
theorem maxCandidateOrderUnfold : CardMaxCandidateOrderCond := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ maxCandidateOrder q t := by unfold maxCandidateOrder; nlinarith
  have hl : 5 * s + 2 ≤ cardMaxCandidateOrder s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold cardMaxCandidateOrder
    omega
  have hK : 12 ≤ submMaxBeta_2 q m := by unfold submMaxBeta_2; nlinarith
  have hlast := mulLeAdd_42 (q := q) (s := s) (l := cardMaxCandidateOrder s q t) (m := m) (κ := κ) hd
  have hC : arithAbelianHeights_8 s m κ d q t = 100 * d * q * maxCandidateOrder q t ^ 4 *
      (submMaxBeta_2 q m + submMaxBeta_4 s (cardMaxCandidateOrder s q t) m + submMaxBeta q s (cardMaxCandidateOrder s q t) m +
        submMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1)) := rfl
  generalize maxCandidateOrder q t = r at hr hC ⊢
  generalize cardMaxCandidateOrder s q t = l at hl hC hlast ⊢
  generalize hS : submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 d q s l m κ
      (d + 1) = S at hC
  have hSK : submMaxBeta_2 q m + submMaxBeta_3 d q s l m κ (d + 1) ≤ S := by omega
  have hMvPolyEq_18 : ∀ j ≤ d, submMaxBeta_3 d q s l m κ j ≤ S := fun j hj => by
    have := addBound_261 (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd
        (by omega : j ≤ d + 1)
    omega
  have hr4 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC hr4 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hDLtQ : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMulLeM : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ hDLtQ
  have hNatDegreeLeN : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ hMulLeM
  have realAux_31 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have err14 : 100 * d * q * R ≤ arithAbelianHeights_8 s m κ d q t := by
    rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ arithAbelianHeights_8 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (hMvPolyEq_18 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ submMaxBeta_2 q m := by unfold submMaxBeta_2; nlinarith
    omega
  · have h := addBound_404 (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (submMaxBeta_2 q m + 8 * d) ≤ arithAbelianHeights_8 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M05060 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM (sig)
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex mulMemBall)
namespace SigCoeffMonomialMul
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {r m : ℕ}
variable (p K r m) in
/-- 用幂运算定义algMap。 -/
def algMap : Pt p (Fin 2) (psIdl K (arithAux_2 r m)) :=
  ![aevalId p (arithAux_2 r m) K LtA.coeffGt ^ r * aeval (aevalId p (arithAux_2 r m) K) (mvPolyAux_269 r),
    aevalId p (arithAux_2 r m) K LtA.equivPerm_2 ^ r * aeval (aevalId p (arithAux_2 r m) K) (mvPolyAux_246 r)]
end SigCoeffMonomialMul
open SigCoeffMonomialMul
end Arithmetic.A
end
end

/- P.M13015 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF APF.PPM.WCP MvPolynomial
namespace UnivSupCond_2
/-- 由ha推出smDep的上界。 -/
theorem depBound (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h
end UnivSupCond_2
/-- 由整数约束推出PrimeMvPolyCond_20。 -/
theorem subfieldInl (h₁ : PrimeCond_18) (h₂ : PrimeSubmDepCond_2) (h₃ : PrimeWittVectorCond_16)
    (h₄ : PrimeSubfieldCond_18)
    (h₅ : PrimeCond_12) (h₆ : PrimeGrpOverCond) (h₇ : PrimeMvPolyCond_11) : PrimeMvPolyCond_20 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := renameElimInr (ResGeo.PFC p) n (Sum.inl : ι → ArithAllDegreesFormCarrier_2 ι s) with hψ
  have hkkCore : k ≤ k' := by omega
  have hd : (smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k).map ψ.toLinearMap ≤
      smDep p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p) 1 k := by
    have := (h₂ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k).map ψ.toLinearMap ≤
      smDep p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p) 1 k' :=
    hd.trans (UnivSupCond_2.depBound p _ _ _ (by exact_mod_cast hkkCore))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (aevalId p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p))
      (mvPolyAux_129 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) := fun i =>
    h₇ p ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) κ (ArithAllDegreesFormCarrier_3 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p))
        (mvPolyAux_129 ρ u m i))
    hkkCore hr
  have hmapAux := h₁ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) κ (ArithAllDegreesFormCarrier_3 κ s) Unit n k k' s ψ _ _ τ
      (elimAux_28 τ) γ
    (fun j => γ j / 2) (fun j _ => grpOver p _ _ (X (u j)) ^ g j)
    (fun j _ => grpOver p _ _ (X (inrInl_11 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ submSubfield_6 p n k' (mvPolyAux_129 ρ u m) (inrInl_11 u s) g (elimAux_28 τ)
        (fun j => γ j / 2) s :=
      hmapAux (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (ResGeo.PFC p) ι (ArithAllDegreesFormCarrier_2 ι s) n Sum.inl τ (elimAux_28 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [elimAux_28]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (grpOver p _ _ (X (u j)) ^ g j) = grpOver p (fun _ : ArithAllDegreesFormCarrier_2 ι s => n) (ResGeo.PFC p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : inrInl_11 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [inrInl_11, hj]
    rw [hb]
    refine h₄ p (ArithAllDegreesFormCarrier_2 ι s) (ArithAllDegreesFormCarrier_3 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvPolyAux_129]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard
/-- 由多项式不等式推出乘积的上界。 -/
private lemma xLeMul_3 {x t J L : ℝ} (hJA : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith
/-- 由线性关系推出该结论。 -/
theorem arithAllDegreesForm_19 : NumberFieldLogCond_12 := by
  intro F _ _ ι s J z u τ U V hJA hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change localHeight (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change localHeight (U j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJA hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change localHeight (V j) ≤ 1 / 4 * (2 * J)
      exact xLeMul_3 hJA hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open APF MvPolynomial NumberField modularCard
namespace CharZeroH
variable {F : Type} [Field F] [NumberField F]
/-- 由Real.log_nonneg推出localHeight非负。 -/
theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ localHeight x :=
  Real.log_nonneg (le_max_left _ _)
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_33 : localHeight (0 : 𝓞 F) = 0 := by
  simp [localHeight, house]
/-- 化简后证明localHeight为零。 -/
theorem valueEqZero_589 : localHeight (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [localHeight, h]
/-- 分情形证明rename等条件至少一项成立。 -/
theorem renameEqZero_3 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)
/-- 由多项式不等式推出TotalDegreeCoeffCond。 -/
theorem renameInl_3 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (hJA : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : TotalDegreeCoeffCond k Q J P) :
    TotalDegreeCoeffCond (arithAllDegreesForm_12 k) Q' (2 * J) (rename (Sum.inl : ι → ArithAllDegreesFormCarrier_2 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold arithAllDegreesForm_12
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * localHeight x ≤ J → (Q' : ℝ) * localHeight x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * localHeight x ≤ Q * localHeight x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valueNonneg_7 x)
      linarith
    rcases renameEqZero_3 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, valueEqZero_33]; linarith
/-- 分情形证明系数恒等式。 -/
theorem mvPolyEq_298 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have ec2 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, ec2, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]
end CharZeroH
open CharZeroH in
/-- 由多项式不等式推出该结论。 -/
theorem renameInlMvPoly : NumberFieldMvPolyCond_57 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ hJA hρ hm i
  rcases i with i | j
  · refine ⟨renameInl_3 hk hQ hJA (ρ i) (hρ i).1, ?_⟩
    simp only [mvPolyAux_129, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvPolyAux_129, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold arithAllDegreesForm_12; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold arithAllDegreesForm_12; nlinarith
    · simp only [mvPolyAux_129, Sum.elim_inr]
      rcases mvPolyEq_298 (m j) (x := (Sum.inl (u j) : ArithAllDegreesFormCarrier_2 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, valueEqZero_589]; linarith
      · rw [h, valueEqZero_33]; linarith
    · simp [mvPolyAux_129, elimAux_25, (hm j).1]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
open NumberField
/-- 改写后证明乘积的上界。 -/
private theorem arithBound (a b : ℤ) : Arithmetic.intHt (a * b) ≤ Arithmetic.intHt a + Arithmetic.intHt b := by
  unfold Arithmetic.intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))
/-- 借助单调性证明秩的上界。 -/
private theorem normFinrankBound_2 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    normFinrank (x * y) ≤ normFinrank x + normFinrank y := by
  unfold normFinrank
  rw [map_mul, ← add_div]
  gcongr
  exact arithBound _ _
/-- 用归纳法证明乘积的上界。 -/
private theorem normFinrankBound_4 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : normFinrank (∏ i ∈ t, f i) ≤ ∑ i ∈ t, normFinrank (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [normFinrank, Arithmetic.intHt]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (normFinrankBound_2 _ _).trans (add_le_add le_rfl ih)
/-- 化简后证明幂恒等式。 -/
private theorem powEq_391 (k : ℕ) : (arithAllDegreesForm_12 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [arithAllDegreesForm_12]
/-- 分情形证明该结论。 -/
theorem mulNeZeroProdNeZeroIff_2 : NumberFieldLogCond_11 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hJA hL hXMemBound hM hMJ hm
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkAux : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hCardLeG_3⟩ := hXMemBound j hj
    obtain ⟨-, hbal_2, diffExp, -⟩ := hm ⟨j, hj⟩
    have hptAux : elimAux_25 z U V (inrInl_11 u s j) = U ⟨j, hj⟩ := by simp [inrInl_11, hj, elimAux_25]
    rw [hptAux]
    refine ⟨?_, hbal_2, div_nonneg hγ zero_le_two, ?_⟩
    · unfold arithAllDegreesForm_12
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (normFinrank (U ⟨j, hj⟩) / J) := by
        refine hCardLeG_3.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (normFinrank (U ⟨j, hj⟩) / (2 * J)) = g j * (normFinrank (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [powEq_391, h3]
      linarith
  · have hsum : ∑ j, normFinrank (m j) ≤ J := by
      calc ∑ j, normFinrank (m j) ≤ ∑ _j : Fin s, Real.log (9 * finrankExp_3 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * finrankExp_3 F ^ 2) := by simp
        _ ≤ J := by
          by_cases hL0Aux : 0 ≤ Real.log (9 * finrankExp_3 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hL0Aux).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc normFinrank (M * ∏ j, m j) ≤ normFinrank M + ∑ j, normFinrank (m j) :=
          (normFinrankBound_2 _ _).trans (add_le_add le_rfl (normFinrankBound_4 _ _))
      _ ≤ k * J + J := add_le_add hMJ hsum
      _ ≤ (arithAllDegreesForm_12 k : ℝ) * (2 * J) := by
        rw [powEq_391]
        nlinarith [mul_nonneg (sub_nonneg.2 hk1Aux) hJA.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hk1Aux) (sub_nonneg.2 hk1Aux)) hJA.le]
end Arithmetic.AllDegreesForm.IsPoslyHomog.SizeCond
end
end
end

/- P.M26213 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.E
open modularCard AbcStatement
namespace LamStmt
/-- 用归纳法证明和式的上界。 -/
theorem towerBoundAux_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith
/-- 由定义得tower的上界。 -/
theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundAux_2 h y c)
/-- 化简后证明tower的上界。 -/
theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundAux_2 h 0 y)
/-- 要求幂的上界。 -/
def BelowA (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)
variable {h y c c' a b : ℕ}
/-- 由ha.trans推出BelowA。 -/
theorem BelowA.mono (ha : BelowA h y c a) (hc : c ≤ c') : BelowA h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
/-- 由hb.trans推出BelowA。 -/
theorem BelowA.lam2 (ha : BelowA h y c a) (hb : b ≤ a) : BelowA h y c b := hb.trans ha
/-- 由ha.trans推出BelowA。 -/
theorem belowAux (ha : a ≤ 2 ^ (y + c)) : BelowA h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
/-- 由belowAux推出BelowA。 -/
theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowA h y 0 a :=
  belowAux (ha.trans (Nat.pow_le_pow_right two_pos hy))
/-- 改写后证明BelowA。 -/
theorem BelowA.pow (ha : BelowA h y c a) (e : ℕ) : BelowA h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_
      (Nat.pow_le_pow_right two_pos (towerBoundAux_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
/-- 由BelowA.pow推出BelowA。 -/
theorem BelowA.mul (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a * b) :=
  (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
/-- 改写后证明BelowA。 -/
theorem BelowA.add (ha : BelowA h y c a) (hb : BelowA h y c' b) :
    BelowA h y (max c c' + 2) (a + b) := by
  refine (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
/-- 由ha推出BelowA。 -/
theorem BelowA.isTranscendenceBasisA (ha : BelowA h y c a) : BelowA h (y + c) 0 a := ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk
omit hy hk
end LamStmt
open LamStmt
end Arithmetic.E
end
