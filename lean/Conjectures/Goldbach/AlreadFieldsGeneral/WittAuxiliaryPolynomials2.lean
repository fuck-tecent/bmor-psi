import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits4
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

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

/- P.M85575 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
namespace PolyMvPolyCond_5
/-- 由整数约束推出BddDegA。 -/
theorem boundedDegree_6 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g Q) :
    BddDegA (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := Arithmetic.submoduleMatrix.CoreNatAbs.supportCoeffBound_3 P Q
  have h' : Arithmetic.submoduleMatrix.CoreNatAbs.supportCoeff P + Arithmetic.submoduleMatrix.CoreNatAbs.supportCoeff Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold Arithmetic.submoduleMatrix.CoreNatAbs.supportCoeff
    omega
  exact h.trans h'
/-- 改写后证明BddDegA。 -/
theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g' Q) :
    BddDegA (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (Arithmetic.submoduleMatrix.CoreNatAbs.supportCoeffBound_2 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2
/-- 由hP.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
end PolyMvPolyCond_5
end Arithmetic.V.EffectiveForm.CardAbs
end
end
end

/- P.M51990 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.SuperellipticCore
open NumberField IsDedekindDomain Module Polynomial AbcStatement
section
variable {F : Type} [Field F] [NumberField F]
/-- 以求和定义l1Aux。 -/
def l1Aux (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)
variable (F) in
/-- 取对数定义logDiscr_14。 -/
def logDiscr_14 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F
end
/-- 要求两项恒等式。 -/
def HyperbolicCore (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m
/-- 要求ht的上界。 -/
def HyperbolicNumberFieldCond (m d : ℕ) (C : ℝ) : Prop := ∀ N, HyperbolicCore N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * logDiscr_14 F + 200 * m ^ 2 * (l1Aux f + 1) + C
/-- 要求所需的C存在。 -/
def LeadInlCarrier : Prop := ∀ m d, ∃ C, HyperbolicNumberFieldCond m d C
end Arithmetic.SuperellipticCore
end
end
end

/- P.M23031 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Fintype (card)
/-- 取elimInr_2为⟨(i, 0), Nat.succ_pos m⟩。 -/
def elimInr_2 {ι : Type} (m : ℕ) (i : ι) : inrE fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩
/-- 组合各分量定义elimInr_6。 -/
def elimInr_6 {ι : Type} (m : ℕ) (v : ι × Fin m) : inrE fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩
/-- 以求和定义supportRename。 -/
def supportRename (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) : MatCoeffCarrier K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b) *
    (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    ∏ v ∈ b.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b v
/-- 用幂运算定义submMvPoly_2。 -/
def submMvPoly_2 (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}
/-- 逐点定义mvPolyWittVector_7。 -/
def mvPolyWittVector_7 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)
/-- 逐点定义mvPolyAux_85。 -/
def mvPolyAux_85 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))
/-- 以求和定义mvPolyAux_86。 -/
def mvPolyAux_86 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 要求幂的上界。 -/
def ArithCond_80 : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y
/-- 要求所需的q存在。 -/
def PrimeCharPCond_63 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), SubmCoeffCond p K → ComputableAddSubgroupCond →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * analyticAtMatrix p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ submMvPoly_2 p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    PolyH (analyticAtMatrix p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (aevalInlEq p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (mvPolyAux_86 p K D (W * p ^ m) (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η
          q).coeff b = 0
/-- 要求domDeg的上界。 -/
def PrimeMvPolyCond_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ submMvPoly_2 p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) →
    ∀ a ∈ (supportRename p K e m D q).support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m
/-- 要求supportRename非零。 -/
def PrimeMvPolyCond_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) → q ≠ 0 → supportRename p K e m D q ≠ 0
/-- 要求card。 -/
def PrimeCharPCond_66 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff
        0 ^ (2 * analyticAtMatrix p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_7 e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : mvPolyWittVector_2 (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ (2 ^ l)) → PolyH (analyticAtMatrix p) w q →
  (∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (mvPolyAux_86 p K D w (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q).coeff b = 0) →
  AevalEqMatrixDependent p (2 ^ l) K ρ (card ν * (l - y - 4)) (supportRename p K e (2 ^ l) D q)
/-- 要求SubmCoeffCond_3等条件同时成立。 -/
def PrimeCharPCond_70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  SubmCoeffCond_3 p K ∧ SubmCoeffCond_2 p K ∧ SubmCoeffCond_4 p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ submMvPoly_2 p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) → PolyH (analyticAtMatrix p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (aevalInlEq p _ m e' i₀ q)) →
  ∀ e' ε N, IntMetricSpaceMulActionDepClass p D W e' ε N →
    SubmDepWittVectorCond p m K (supportRename p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N
/-- 要求PrimeCharPCond_40。 -/
def ArithCond_102 : Prop := PrimeCharPCond_63 → PrimeMvPolyCond_15 → PrimeMvPolyCond_12 →
  PrimeCharPCond_66 → PrimeCharPCond_70 → PrimeCharPCond_40
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]
/-- 逐点定义expAux_29。 -/
def expAux_29 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : MatCoeffCarrier K (m + 1) ι :=
  (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j
/-- 取coeffAux_4为(x v.1.1).coeff v.1.2。 -/
def coeffAux_4 (x : Pt p ι Ω) (v : inrE fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2
/-- 按条件分段定义mvPolyElimInr_3。 -/
def mvPolyElimInr_3 (T : Finset ι) (x : Pt p ι Ω) :
    MatCoeffCarrier K (m + 1) ι →ₐ[K] MvPolynomial (inrE fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (coeffAux_4 (m := m) x v) else X v
end Defs
/-- 要求和式恒等式。 -/
def PrimeCharPCond_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (expAux_29 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j
/-- 要求所需的s'存在。 -/
def PrimeInjectiveCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (MatCoeffCarrier K (m + 1) ι)) (f : MatCoeffCarrier K (m + 1) ι) (s : MvPolynomial (inrE fun _ : ι => m + 1) Ω),
    eval (coeffAux_4 x) s ≠ 0 →
    s * mvPolyElimInr_3 T x f ∈ Ideal.span (mvPolyElimInr_3 T x '' G) →
    ∃ s' : MatCoeffCarrier K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G
/-- 要求ArithCond_28。 -/
def ArithCondCond_9 : Prop := PrimeCharPCond_39 → PrimeInjectiveCond_2 → ArithCond_28
end Arithmetic.V.SubIffFam
end
end
end

/- P.M18600 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_9
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
section Weight
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]
/-- 由Nat.zero_le推出HermiteH。 -/
theorem zeroLe_3 (P : psIdl S fun _ : ι => m + 1) : HermiteH p m 0 P :=
  fun _ _ => Nat.zero_le _
/-- 由ha推出HermiteH。 -/
theorem HermiteH.mono {w w' : ℕ} {P : psIdl S fun _ : ι => m + 1} (h : w ≤ w')
    (hP : HermiteH p m w' P) : HermiteH p m w P :=
  fun a ha => h.trans (hP a ha)
/-- 由ha推出HermiteH。 -/
theorem HermiteH.add {w : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P)
    (hQ : HermiteH p m w Q) : HermiteH p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 改写后证明HermiteH。 -/
theorem HermiteH.mul {w w' : ℕ} {P Q : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P)
    (hQ : HermiteH p m w' Q) : HermiteH p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q ha)
  rw [map_add]
  exact add_le_add (hP b hb) (hQ c hc)
/-- 化简后证明HermiteH。 -/
theorem HermiteH.exAlgClos {w : ℕ} {P : psIdl S fun _ : ι => m + 1} (hP : HermiteH p m w P) :
    HermiteH p m w (-P) := by
  intro a ha
  exact hP a (by simpa using ha)
/-- 逐点定义idealAux_11。 -/
def idealAux_11 (w : ℕ) : Ideal (psIdl S fun _ : ι => m + 1) := {
  carrier := {P | HermiteH p m w P}, add_mem' := HermiteH.add
  zero_mem' := fun a ha => by simp at ha
  smul_mem' c P hP := by
    simpa using HermiteH.mul (zeroLe_3 (p := p) c) hP }
/-- 由整数约束推出和式至少为一。 -/
theorem oneLeFinsupp_2 [Fact p.Prime] {a : inrE (fun _ : ι => m + 1) →₀ ℕ} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 ha
  have hw : 1 ≤ depAux_2 p m v.1.2 := by
    have : v.1.2 < m + 1 := v.2
    unfold depAux_2
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (by omega))
  have := Finsupp.le_weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)
    (s := v) (by omega) a
  have hv' : a v ≠ 0 := by simpa using hvAux
  omega
/-- 化简后证明HermiteH。 -/
theorem mvPolyMemSupportIff [Fact p.Prime] {P : psIdl S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : HermiteH p m 1 P := by
  intro a ha
  refine oneLeFinsupp_2 (p := p) fun h0 => ?_
  subst h0
  exact (MvPolynomial.mem_support_iff.1 ha) (by simpa [constantCoeff_eq] using h)
/-- 用反证法证明constantCoeff为零。 -/
theorem constantCoeffEqZero {w : ℕ} (hw : 0 < w) {P : psIdl S fun _ : ι => m + 1}
    (hP : HermiteH p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h
  have := hP 0 (MvPolynomial.mem_support_iff.2 h)
  simp at this
  omega
end Weight
section Unit
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι Ω : Type} [Field Ω]
/-- 用归纳法证明HermiteH。 -/
theorem HermiteH.aAux {t : ℕ} {s q : psIdl Ω fun _ : ι => m + 1} (hs : constantCoeff s ≠ 0)
    (h : HermiteH p m t (s * q)) : HermiteH p m t q := by
  set c := constantCoeff s
  set n := s - C c
  have hn : HermiteH p m 1 n := mvPolyMemSupportIff (by simp [n, c])
  have hq : q = C c⁻¹ * (s * q) - C c⁻¹ * (n * q) := by
    simp only [n]
    rw [← mul_sub, sub_mul, sub_sub_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
  suffices ∀ k ≤ t, HermiteH p m k q from this t le_rfl
  intro k
  induction k with
  | zero => exact fun _ => zeroLe_3 q
  | succ k ih =>
    intro hk
    have h1 : HermiteH p m (k + 1) (C c⁻¹ * (s * q)) := by
      simpa using HermiteH.mul (zeroLe_3 (p := p) (C c⁻¹)) (HermiteH.mono hk h)
    have h2 : HermiteH p m (k + 1) (C c⁻¹ * (n * q)) := by
      have := HermiteH.mul (zeroLe_3 (p := p) (C c⁻¹)) (HermiteH.mul hn (ih (by omega)))
      simpa [add_comm] using this
    rw [hq, sub_eq_add_neg]
    exact HermiteH.add h1 (HermiteH.exAlgClos h2)
end Unit
section Local
variable {Ω V : Type} [Field Ω]
/-- 用归纳法证明属于Ideal.span。 -/
theorem evalMemIdeal_2 (a : V → Ω) (q : MvPolynomial V Ω) :
    q - C (eval a q) ∈ Ideal.span (Set.range fun w => X w - C (a w)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr =>
    rw [map_add, C_add, add_sub_add_comm]
    exact Ideal.add_mem _ hq hr
  | mul_X q v hq =>
    have e : q * X v - C (eval a (q * X v)) =
        (q - C (eval a q)) * X v + C (eval a q) * (X v - C (a v)) := by
      simp only [map_mul, eval_X]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hq)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩))
/-- 逐点验证所需的s存在。 -/
theorem mulMemIdeal [Fintype V] [DecidableEq V] (E : V → MvPolynomial V Ω)
    (a : V → Ω) (hE : ∀ v, eval a (E v) = 0)
    (hdetAux : (Matrix.of fun v w => eval a (pderiv w (E v))).det ≠ 0) :
    ∃ s, eval a s ≠ 0 ∧ ∀ q, eval a q = 0 → s * q ∈ Ideal.span (Set.range E) := by
  set D : V → MvPolynomial V Ω := fun w => X w - C (a w)
  have hD : ∀ q, eval a q = 0 → q ∈ Ideal.span (Set.range D) := fun q hq => by
    simpa [hq] using evalMemIdeal_2 a q
  choose G hG using fun v => (Ideal.mem_span_range_iff_exists_fun).1 (hD (E v) (hE v))
  have hPolyEqZero_2 : ∀ v u, eval a (pderiv u (E v)) = eval a (G v u) := by
    intro v u
    rw [← hG v, map_sum, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, D, map_sub, pderiv_X, pderiv_C,
      sub_zero, eval_X, eval_C, sub_self]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hw
      simp [hw.symm]
    · simp
  refine ⟨(Matrix.of G).det, ?_, fun q hq => ?_⟩
  · rw [RingHom.map_det]
    convert hdetAux using 2
    ext v w
    simp [hPolyEqZero_2]
  · have hDE : ∀ w, (Matrix.of G).det * D w ∈ Ideal.span (Set.range E) := by
      intro w
      have e : (Matrix.of G).det * D w =
          ∑ v, (Matrix.of G).adjugate w v * E v := by
        have h1 : (Matrix.of G).adjugate.mulVec ((Matrix.of G).mulVec D) =
            (Matrix.of G).det • D := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h2 := congrFun h1 w
        have h3 : (Matrix.of G).mulVec D = E := by
          funext v
          simp [Matrix.mulVec, dotProduct, hG v]
        rw [h3] at h2
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
        exact h2.symm
      rw [e]
      exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hD q hq)
    rw [← hc, Finset.mul_sum]
    refine Ideal.sum_mem _ fun w _ => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hDE w)
end Local
section Eval
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι : Type} [Field K]
/-- 逐点验证系数恒等式。 -/
theorem aevalEqEqCoeff {S : Type} [CommRing S] [Algebra K S] (x : Pt p ι S)
    (F : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < m + 1) :
    ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F).coeff j) =
      (mvPolyWittVector p K x F).coeff j := by
  set mvPMonomial := (ev K (fun _ : ι => m + 1) x).toRingHom
  have h1 : ev K (fun _ : ι => m + 1) x ((mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F).coeff j) =
      (WittVector.map mvPMonomial (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  have hf : ((WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mvPMonomial)).comp
      (WittVector.map (algebraMap K (psIdl K fun _ : ι => m + 1))) =
      (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map (algebraMap K S)) := by
    refine RingHom.ext fun w => TruncatedWittVector.ext fun i => ?_
    simp only [RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact (ev K (fun _ : ι => m + 1) x).commutes _
  have hg : (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mvPMonomial) ∘
      aevalId p (fun _ : ι => m + 1) K = (WittVector.truncate (p := p) (m + 1)) ∘ x := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, RingHom.comp_apply, WittVector.coeff_truncate,
      WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left i.2]
    exact aeval_X _ _
  have key : WittVector.truncate (p := p) (m + 1) (WittVector.map mvPMonomial
      (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) F)) =
      WittVector.truncate (m + 1) (mvPolyWittVector p K x F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [← RingHom.comp_apply, MvPolynomial.eval₂_comp_left, hf, hg, MvPolynomial.eval₂_comp_left]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) key
  simpa only [WittVector.coeff_truncate] using this
/-- 用外延性验证系数恒等式。 -/
theorem constantCoeffEqCoeff_4 {Ω κ : Type} [CommRing Ω] [Fintype κ] {x : Pt p ι Ω}
    {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : CharZeroIntermediateFieldCond_2 p m x J x') (l : ι) {j : ℕ}
    (hj : j < m + 1) : constantCoeff ((x' l).coeff j) = (x l).coeff j := by
  set d := x' l - WittVector.map C (x l)
  have hd : ∀ j < m + 1, constantCoeff (d.coeff j) = 0 := by
    intro j hj
    have h0 := constantCoeffEqZero (Nat.succ_pos _) (h ⟨(l, j), hj⟩)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, degNeEval]
    erw [aeval_X]
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    erw [constantCoeff_X]
    exact mul_zero _
  have hx : WittVector.map constantCoeff (x' l) =
      x l + WittVector.map (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) d := by
    have e : x' l = WittVector.map C (x l) + d := by simp [d]
    rw [e, map_add]
    congr 1
    ext n
    simp [WittVector.map_coeff]
  have ht : WittVector.truncate (m + 1) (WittVector.map constantCoeff (x' l)) =
      WittVector.truncate (m + 1) (x l) := by
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (constantCoeff : (psIdl Ω fun _ : κ => m + 1) →+* Ω) d) = 0 := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.map_coeff, hd i i.2]
      simp
    rw [hx, map_add, h0, add_zero]
  have := congrArg (fun w => w.coeff (⟨j, hj⟩ : Fin (m + 1))) ht
  simpa only [WittVector.coeff_truncate, WittVector.map_coeff] using this
/-- 用归纳法证明和式恒等式。 -/
theorem constantCoeffEqAdd_2 {Ω κ : Type} [CommRing Ω] [Algebra K Ω] [Fintype κ]
    {x : Pt p ι Ω} {J : ι → κ → Ω} {x' : Pt p ι (psIdl Ω fun _ : κ => m + 1)} (h : CharZeroIntermediateFieldCond_2 p m x J x')
    (f : MatCoeffCarrier K (m + 1) ι) :
    constantCoeff (ev K (fun _ : ι => m + 1) x' f) = ev K (fun _ : ι => m + 1) x f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [ev, aeval_X]
    exact constantCoeffEqCoeff_4 h v.1.1 v.2
end Eval
end Arithmetic.V.SubIffFam.PrimeCharPCond_9
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
/-- 用归纳法证明和式恒等式。 -/
private theorem evalEq_132 {R S σ : Type} [CommRing R] [CommRing S]
    [DecidableEq σ] (f : R →+* S) (x : σ → S) (l : σ) {d : S} (hd : d * d = 0)
    (F : MvPolynomial σ R) :
    eval₂ f (fun v => x v + if v = l then d else 0) F =
      eval₂ f x F + d * eval₂ f x (pderiv l F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval₂_add, map_add, ha, hb]; ring
  | mul_X a v ha =>
    simp only [eval₂_mul, eval₂_X, ha, Derivation.leibniz, smul_eq_mul, eval₂_add, pderiv_X]
    by_cases h : v = l
    · subst h
      simp only [ite_true, Pi.single_eq_same, eval₂_one, mul_one]
      linear_combination (eval₂ f x (pderiv v a)) * hd
    · simp only [h, ite_false, Pi.single_apply, eval₂_zero, mul_zero, add_zero]
      ring
/-- 用归纳法证明幂恒等式。 -/
private theorem wittVectorEq_16 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (c e : WittVector p R) (j : ℕ) :
    WittVector.verschiebung^[j] (c + e) =
      WittVector.verschiebung^[j] c + WittVector.verschiebung^[j] e := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]
/-- 分情形证明verschiebung等条件同时成立。 -/
private theorem wittVectorEqCoeff_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (z w : WittVector p R) (j : ℕ) :
    (∀ k < j, (z + WittVector.verschiebung^[j] w).coeff k = z.coeff k) ∧
      (z + WittVector.verschiebung^[j] w).coeff j = z.coeff j + w.coeff 0 := by
  classical
  set a : WittVector p R := WittVector.mk p fun k => if k < j then z.coeff k else 0
  set b : WittVector p R := WittVector.mk p fun k => z.coeff (k + j)
  have hdis : ∀ c : WittVector p R, ∀ n,
      a.coeff n = 0 ∨ (WittVector.verschiebung^[j] c).coeff n = 0 := by
    intro c n
    by_cases hn : n < j
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero c hn)
    · left; simp [a, hn]
  have hcoeff : ∀ c : WittVector p R, ∀ n, (a + WittVector.verschiebung^[j] c).coeff n =
      a.coeff n + (WittVector.verschiebung^[j] c).coeff n :=
    fun c n => WittVector.coeff_add_of_disjoint n _ _ (hdis c)
  have hz : z = a + WittVector.verschiebung^[j] b := by
    ext n
    rw [hcoeff]
    by_cases hn : n < j
    · simp [a, hn, WittVector.iterate_verschiebung_coeff_eq_zero b hn]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff]
      simp [a, b, hn]
  have hsum : z + WittVector.verschiebung^[j] w = a + WittVector.verschiebung^[j] (b + w) := by
    rw [wittVectorEq_16, ← add_assoc, ← hz]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hsum, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
    conv_rhs => rw [hz, hcoeff, WittVector.iterate_verschiebung_coeff_eq_zero _ hk]
  · rw [hsum, hcoeff]
    have h0 := WittVector.iterate_verschiebung_coeff (b + w) j 0
    rw [zero_add] at h0
    rw [h0, WittVector.add_coeff_zero]
    simp [a, b]
/-- 改写后证明系数恒等式。 -/
private theorem coeffEqAeval_3 {p : ℕ} [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] (x : Pt p ι Ω) (G : MvPolynomial ι (WittVector p K)) :
    (mvPolyWittVector p K x G).coeff 0 =
      aeval (fun l => (x l).coeff 0) (G.map WittVector.constantCoeff) := by
  have h1 : (mvPolyWittVector p K x G).coeff 0 = WittVector.constantCoeff (mvPolyWittVector p K x G) := rfl
  rw [h1, mvPolyWittVector, coe_eval₂Hom, eval₂_comp_left, aeval_def, eval₂_map]
  congr 1
/-- 分情形证明PrimeCharPCond_39。 -/
theorem charPCharPOfInjectiveAlgebraMap : PrimeCharPCond_39 := by
  intro p _ m K Ω ι _ _ _ _ ρ x i l j hj
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (DualNumber Ω) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom Ω Ω) TrivSqZeroExt.inl_injective p
  set dualNumber_37 : Ω →ₐ[K] DualNumber Ω := TrivSqZeroExt.inlAlgHom K Ω Ω with hAlgebraMapNeRoot
  set F := ρ i with hF
  set v0 : inrE (fun _ : ι => m + 1) := ⟨(l, j), hj⟩ with hv0Aux
  set P := expAux_29 (m := m) ρ i j with hP
  set b : inrE (fun _ : ι => m + 1) → Ω := fun v => (x v.1.1).coeff v.1.2 with hb
  set x' : Pt p ι (DualNumber Ω) := fun l' => WittVector.map (dualNumber_37 : Ω →+* DualNumber Ω) (x l')
  set d : WittVector p (DualNumber Ω) :=
    WittVector.verschiebung^[j] (WittVector.teichmuller p DualNumber.eps) with hd
  set y : Pt p ι (DualNumber Ω) := fun l' => x' l' + if l' = l then d else 0 with hy
  set y2 : Pt p ι (DualNumber Ω) := fun l' => WittVector.mk p fun k =>
    dualNumber_37 ((x l').coeff k) + if l' = l ∧ k = j then DualNumber.eps else 0 with hy2
  have hι : ∀ Q : psIdl K (fun _ : ι => m + 1), aeval (fun v => dualNumber_37 (b v)) Q = dualNumber_37 (aeval b Q) := by
    intro Q
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 : ev K (fun _ : ι => m + 1) y2 P =
      dualNumber_37 (ev K (fun _ : ι => m + 1) x P) +
        DualNumber.eps * dualNumber_37 (ev K (fun _ : ι => m + 1) x (pderiv v0 P)) := by
    have hptAux : (fun v : inrE (fun _ : ι => m + 1) => (y2 v.1.1).coeff v.1.2) =
        fun v => dualNumber_37 (b v) + if v = v0 then DualNumber.eps else 0 := by
      funext v
      have hiff : v = v0 ↔ (v.1.1 = l ∧ v.1.2 = j) := by
        constructor
        · rintro rfl
          simp [hv0Aux]
        · rintro ⟨e1, e2⟩
          exact Subtype.ext (Prod.ext e1 e2)
      simp only [hy2, WittVector.coeff_mk, hb]
      by_cases h : v.1.1 = l ∧ v.1.2 = j
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.1 h))]
    have e1 : ev K (fun _ : ι => m + 1) y2 P =
        eval₂ (algebraMap K (DualNumber Ω)) (fun v => dualNumber_37 (b v) + if v = v0 then DualNumber.eps
          else 0) P := by
      rw [← hptAux]; rfl
    rw [e1, evalEq_132 _ _ _ DualNumber.eps_mul_eps, ← aeval_def, ← aeval_def,
      hι, hι]
    rfl
  have h2 : ev K (fun _ : ι => m + 1) y2 P = (mvPolyWittVector p K y2 F).coeff j :=
    PrimeCharPCond_9.aevalEqEqCoeff y2 F hj
  have ht : ∀ l', WittVector.truncate (j + 1) (y2 l') = WittVector.truncate (j + 1) (y l') := by
    intro l'
    refine TruncatedWittVector.ext fun k => ?_
    simp only [WittVector.coeff_truncate, hy2, hy, WittVector.coeff_mk]
    by_cases hl : l' = l
    · subst hl
      have hc := wittVectorEqCoeff_4 (x' l') (WittVector.teichmuller p DualNumber.eps) j
      simp only [ite_true, true_and]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k.2) with hk | hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hk)), add_zero, hc.1 _ hk]
        simp [x', WittVector.map_coeff]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hc.2, WittVector.teichmuller_coeff_zero]
        simp [x', WittVector.map_coeff]
    · simp [hl, x', WittVector.map_coeff]
  have h3 : (mvPolyWittVector p K y2 F).coeff j = (mvPolyWittVector p K y F).coeff j := by
    have key : WittVector.truncate (j + 1) (mvPolyWittVector p K y2 F) =
        WittVector.truncate (j + 1) (mvPolyWittVector p K y F) := by
      simp only [mvPolyWittVector, coe_eval₂Hom]
      rw [eval₂_comp_left, eval₂_comp_left]
      congr 1
      funext l'
      exact ht l'
    have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using this
  have hdd : d * d = 0 := by
    rw [hd, WittVector.iterate_verschiebung_mul, ← iterate_map_mul, ← map_mul,
      DualNumber.eps_mul_eps, WittVector.teichmuller_zero, iterate_map_zero, iterate_map_zero]
  have h4 : mvPolyWittVector p K y F = mvPolyWittVector p K x' F + d * mvPolyWittVector p K x' (pderiv l F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    exact evalEq_132 _ x' l hdd F
  have h5 : ∀ G, mvPolyWittVector p K x' G =
      WittVector.map (dualNumber_37 : Ω →+* DualNumber Ω) (mvPolyWittVector p K x G) := by
    intro G
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [eval₂_comp_left]
    congr 1
  set submAux_24 := mvPolyWittVector p K x F
  set uniformPointsIffValRing := mvPolyWittVector p K x (pderiv l F)
  have h6Aux : (mvPolyWittVector p K y F).coeff j =
      dualNumber_37 (submAux_24.coeff j) + DualNumber.eps * dualNumber_37 (uniformPointsIffValRing.coeff 0 ^ p ^ j) := by
    rw [h4, h5, h5, hd, WittVector.iterate_verschiebung_mul_left,
      (wittVectorEqCoeff_4 _ _ j).2, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, WittVector.iterate_frobenius_coeff,
      WittVector.map_coeff, WittVector.map_coeff, map_pow]
    rfl
  have h7 := congrArg TrivSqZeroExt.snd (h1.symm.trans (h2.trans (h3.trans h6Aux)))
  simp only [hAlgebraMapNeRoot, TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, DualNumber.fst_eps,
    DualNumber.snd_eps] at h7
  simp only [smul_eq_mul, mul_zero, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul,
    zero_add, MulOpposite.op_pow, MulOpposite.unop_pow] at h7
  rw [pderiv_map, ← coeffEqAeval_3]
  exact h7
end Arithmetic.V.SubIffFam
end
end
end

/- P.M01435 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Arithmetic.V.SubIffFam.PrimeCharPCond_9
section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]
/-- 按条件分段定义mvPolyElimInr_7。 -/
private def mvPolyElimInr_7 (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (v : inrE fun _ : ι => m + 1) : MvPolynomial (inrE fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (coeffAux_4 (m := m) x v)
  else mvPolyElimInr_3 T x (expAux_29 (m := m) ρ v.1.1 v.1.2)
omit [Fact p.Prime] in
/-- 用归纳法证明系数恒等式。 -/
private theorem evalEqAdd_2 (T : Finset ι) (x : Pt p ι Ω) (q : MatCoeffCarrier K (m + 1) ι) :
    eval (coeffAux_4 x) (mvPolyElimInr_3 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [mvPolyElimInr_3, ev, aeval_X]
    split_ifs <;> simp [coeffAux_4]
omit [Fact p.Prime] in
/-- 由aeval_X推出mvPolyElimInr_3恒等式。 -/
private theorem aevalX_3 (T : Finset ι) (x : Pt p ι Ω) (u : inrE fun _ : ι => m + 1) :
    mvPolyElimInr_3 (K := K) T x (X u) = if u.1.1 ∈ T then C (coeffAux_4 x u) else X u :=
  aeval_X _ _
omit [Fact p.Prime] in
/-- 用归纳法证明pderiv为零。 -/
private theorem pderivEqZero_9 (T : Finset ι) (x : Pt p ι Ω)
    (q : MatCoeffCarrier K (m + 1) ι) {w : inrE fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (mvPolyElimInr_3 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, aevalX_3]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]
omit [Fact p.Prime] in
/-- 用归纳法证明pderiv恒等式。 -/
private theorem pderivEq_11 (T : Finset ι) (x : Pt p ι Ω)
    (q : MatCoeffCarrier K (m + 1) ι) {w : inrE fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (mvPolyElimInr_3 T x q) = mvPolyElimInr_3 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, aevalX_3]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]
omit [DecidableEq ι] in
/-- 逐点验证系数恒等式。 -/
private theorem coeffEq_44 {S : Type} [CommRing S] [Algebra K S] {y y' : Pt p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (mvPolyWittVector p K y F).coeff j = (mvPolyWittVector p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (mvPolyWittVector p K y F) =
      WittVector.truncate (j + 1) (mvPolyWittVector p K y' F) := by
    simp only [mvPolyWittVector, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this
omit [DecidableEq ι] in
/-- 用归纳法证明pderiv为零。 -/
private theorem pderivExp (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : inrE fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (expAux_29 (m := m) ρ i j) = 0 := by
  classical
  set ψ : MatCoeffCarrier K (m + 1) ι →ₐ[K] MatCoeffCarrier K (m + 1) ι := aeval fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (expAux_29 (m := m) ρ i j) = expAux_29 (m := m) ρ i j := by
    have e1 : ψ (expAux_29 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)) =
        mvPolyWittVector p K (fun l => WittVector.map ψ.toRingHom (aevalId p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [mvPolyWittVector, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, expAux_29]
    refine coeffEq_44 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : inrE (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]
/-- 分情形证明系数非零。 -/
private theorem matrixNeZero_31 [CharP K p] [Fintype ι] [Fintype (inrE fun _ : ι => m + 1)]
    [DecidableEq (inrE fun _ : ι => m + 1)] (wittVector_118 : PrimeCharPCond_39)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : Pt p ι Ω)
    (hEt : AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : inrE (fun _ : ι => m + 1) =>
      eval (coeffAux_4 x) (pderiv w (mvPolyElimInr_7 T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (inrE fun _ : ι => m + 1) =>
    eval (coeffAux_4 x) (pderiv w (mvPolyElimInr_7 T ρ x v)) with hM
  have pderiv11 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (inrE fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w hvAux
    simp [hM, mvPolyElimInr_7, hvAux, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (inrE fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (expAux_29 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w hvAux
    simp only [hM, Matrix.of_apply, mvPolyElimInr_7, ite_eq_right hvAux]
    split_ifs with hw
    · rw [pderivEqZero_9 T x _ hw, map_zero]
    · rw [pderivEq_11 T x _ hw, evalEqAdd_2]
  let b : (inrE fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have hlev : ∀ v : (inrE fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases hvAux : v.1.1 ∈ T
    · rw [hT v w hvAux, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w hvAux]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right hvAux, ite_eq_right hw] at hvw
          have := hlev v; have := hlev w
          omega
        rw [pderivExp ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let matrixFderiv : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have reflAux_10 : matrixFderiv.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := hEt.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, matrixFderiv, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v hvAux
    have h1 := hlev v
    have h2 := hlev v₀
    simp only [b] at hvAux
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at hvAux ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have hvAux : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (hvAux v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (hvAux v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (matrixFderiv.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (hvAux v).1, ite_eq_right (hvAux w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (hvAux ⟨_, hvb⟩).2
      obtain rfl : j' = L := (hvAux ⟨_, hwb⟩).2
      exact wittVector_118 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show matrixFderiv.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix matrixFderiv from rfl,
      ← RingHom.map_det]
    exact fun h => reflAux_10 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))
omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
/-- 用归纳法证明所需的s存在。 -/
private theorem existsMvPolySupported [CharP K p] [Fintype ι] (wittVector_118 : PrimeCharPCond_39)
    (wittVector_117 : PrimeInjectiveCond_2) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
    (hEqCore : ∀ i ∉ T, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0)
    (hEt : AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : MatCoeffCarrier K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : MatCoeffCarrier K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := inrE fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := mulMemIdeal (mvPolyElimInr_7 (m := m) T ρ x) (coeffAux_4 x)
    (fun v => by
      unfold mvPolyElimInr_7
      split_ifs with h
      · simp
      · rw [evalEqAdd_2, expAux_29, aevalEqEqCoeff x (ρ v.1.1) v.2]
        simpa using hEqCore v.1.1 h v.1.2 v.2)
    (matrixNeZero_31 wittVector_118 T ρ x hEt)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (coeffAux_4 (m := m) x v) else X v
  have hWittVector_2 : ∀ q : MatCoeffCarrier K (m + 1) ι, σ (mvPolyElimInr_3 T x q) = mvPolyElimInr_3 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [mvPolyElimInr_3, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [mvPolyElimInr_3, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have hEvalEq_18 : ∀ q, eval (coeffAux_4 x) (σ q) = eval (coeffAux_4 x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine wittVector_117 p m K Ω ι T x hInj G f (σ s₀) (by rwa [hEvalEq_18]) ?_
  have h1 := hmul (mvPolyElimInr_3 T x f) (by rw [evalEqAdd_2, hf])
  have h2 : σ (s₀ * mvPolyElimInr_3 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (mvPolyElimInr_7 (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, hWittVector_2, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold mvPolyElimInr_7
  split_ifs with h
  · simp [σ, h]
  · rw [hWittVector_2]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩
end Key
/-- 用外延性验证ArithCondCond_9。 -/
theorem charPCharPOfInjectiveAlgebraMap_2 : ArithCondCond_9 := by
  intro wittVector_118 wittVector_117 ihxAux_2 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J hEqCore hEt hInj hSubmCompletionWitt t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with hLamBd4
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, rowAux (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', mvPolyWittVector, MvPolynomial.eval_map] using hEqCore i hi
  have h2 : AevalPderivCond T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v hvAux hkerAux => hEt.2 v hvAux fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact hEt.1 i hi
    · have := hkerAux i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, mvPolyWittVector] using hSubmCompletionWitt i hi k
  obtain ⟨x', hgateAux, hAb⟩ := ihxAux_2 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', hgateAux, fun f hf => ?_⟩
  obtain ⟨s, hs, hsfCore⟩ := existsMvPolySupported wittVector_118 wittVector_117 T ρ x hEqCore hEt hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (mvPolyWittVector p K (aevalId p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (idealAux_11 (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change HermiteH p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [aevalEqEqCoeff x' (ρ i) hj]
    have := hAb i hi j (by omega)
    convert this using 2
    simp only [ρ', mvPolyWittVector, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : HermiteH p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle hsfCore
  rw [map_mul] at hmem
  refine HermiteH.aAux ?_ hmem
  rw [constantCoeffEqAdd_2 hgateAux]
  exact hs
end Arithmetic.V.SubIffFam
end
end
end

/- P.M51214 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond
open Fintype (card)
/-- 由hd推出PolyH。 -/
private theorem polynomialCond_5 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : PolyH w a P) (hab : a ≤ b) : PolyH w b P := fun d hd => (h d hd).trans hab
/-- 改写后证明PolyH。 -/
private theorem polynomialCond_4 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : PolyH w a P) (hQ : PolyH w b Q) : PolyH w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)
/-- 改写后证明PolyH。 -/
private theorem polynomialCondMvPoly {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    PolyH w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]
/-- 改写后证明PolyH。 -/
private theorem polynomialCondMvPoly_2 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    PolyH w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp
/-- 用归纳法证明PolyH。 -/
private theorem polynomialCond_2 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : PolyH w a P) (k : ℕ) : PolyH w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using polynomialCondMvPoly_2 (R := R) w 1
  | succ k ih => exact polynomialCond_5 (by rw [pow_succ]; exact polynomialCond_4 ih h) (by rw [Nat.succ_mul])
/-- 用归纳法证明PolyH。 -/
private theorem polynomialCondMemProd {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, PolyH w (f i) (g i)) :
    PolyH w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialCondMvPoly_2 (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact polynomialCond_4 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 逐点定义arithAux_147。 -/
private abbrev arithAux_147 (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1
/-- 组合各分量定义elimInr_39。 -/
private def elimInr_39 {ι : Type} (m : ℕ) (o : Option ι) : inrE (arithAux_147 ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩
/-- 定义elimInr_37的取值规则。 -/
private def elimInr_37 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : jacAux n m → inrE (arithAux_147 ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩
/-- 取elimInrDep_3为p ^ v.1.2。 -/
private def elimInrDep_3 (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : inrE dep) : ℕ := p ^ v.1.2
/-- 化简后证明elimInrDep_3恒等式。 -/
private theorem elimInrEq_5 (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v : jacAux n m) :
    elimInrDep_3 p (elimInr_37 e v) = smoothTransitionLog p v := by
  rcases v with v | i
  · rfl
  · simp [elimInrDep_3, elimInr_37, smoothTransitionLog]
/-- 清分母后证明idlEqP恒等式。 -/
private theorem finsuppEq_43 {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : ProjH (arithAux_147 ι m)) :
    idlEqP p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (elimInrDep_3 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, natBd, elimInrDep_3, arithAux_147, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring
/-- 改写后证明ev恒等式。 -/
private theorem depEqCoeff {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (v : inrE dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [APF.PPM.WCP.ev, aeval_X]
/-- 改写后证明ev恒等式。 -/
private theorem powerSeriesEqAeval {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : Pt p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [APF.PPM.WCP.ev, aeval_C]
/-- 改写后证明ev恒等式。 -/
private theorem mvPolyEq_32 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : Pt p κ A) (g : τ → inrE dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [APF.PPM.WCP.ev, aeval_rename]
  rfl
/-- 化简后证明系数恒等式。 -/
private theorem elimEqElimCoeff {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v : jacAux n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (elimInr_37 e v).1.1).coeff (elimInr_37 e v).1.2 =
      elimCoeff p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [elimInr_37, elimCoeff, WittVector.teichmuller_coeff_zero]
/-- 用归纳法证明系数恒等式。 -/
private theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 由c.toNat构造toNatAux_5。 -/
private def toNatAux_5 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)
/-- 由整数约束推出toNatAux_5的上界。 -/
private theorem toNatLeNatAbs {P k : ℕ} (c : ℤ) (hk : k ≤ P) : toNatAux_5 P c k ≤ 2 * P * c.natAbs := by
  rw [toNatAux_5, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring
/-- 由整数约束推出幂恒等式。 -/
private theorem natAbsEqToNat {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ toNatAux_5 P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, toNatAux_5]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring
/-- 以求和定义depthAux_10。 -/
private def depthAux_10 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : psIdl K (arithAux_147 ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (elimInr_39 m none) ^ toNatAux_5 P (c i) (a i) *
    X (elimInr_39 m (some (e.symm i))) ^ a i
/-- 改写后证明幂恒等式。 -/
private theorem elimEqCoeff {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ submMvPoly_2 p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (arithAux_147 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (depthAux_10 K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, depthAux_10, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, depEqCoeff, powerSeriesEqAeval, aeval_monomial]
  simp only [elimInr_39, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (natAbsEqToNat _ _ _ _ (hsupp a ha i) (h i)).symm
/-- 整理多项式得PolyH。 -/
private theorem polynomialCondNatAbs {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ submMvPoly_2 p K n m) :
    PolyH (elimInrDep_3 p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (depthAux_10 K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine PolyH.mprA fun a ha => ?_
  refine polynomialCond_5 (polynomialCond_4 (polynomialCondMvPoly_2 _ _) (polynomialCondMemProd (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine polynomialCond_5 (polynomialCond_4 (polynomialCond_2 (polynomialCondMvPoly _ _) _) (polynomialCond_2 (polynomialCondMvPoly _ _) _)) ?_
  simp only [elimInrDep_3, elimInr_39, pow_zero, mul_one]
  exact Nat.add_le_add (toNatLeNatAbs _ (hsupp a ha i)) (hsupp a ha i)
/-- 以求和定义elimInrSubalgebraEnd。 -/
private def elimInrSubalgebraEnd (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K)) :
    psIdl K (arithAux_147 ι m) :=
  X (elimInr_39 m none) ^ N₀ * ∑ b ∈ subalgebraEnd_3.support, depthAux_10 K m P e c (subalgebraEnd_3.coeff b) *
    ∏ v ∈ b.support, X (elimInr_37 e v) ^ b v
/-- 整理多项式得幂恒等式。 -/
private theorem elimEqCoeff_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K))
    (hSubalgebraEndMembership : ∀ b, subalgebraEnd_3.coeff b ∈ submMvPoly_2 p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (arithAux_147 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (elimInrSubalgebraEnd K m (p ^ m) N₀ e c subalgebraEnd_3) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (elimCoeff p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) subalgebraEnd_3 := by
  rw [elimInrSubalgebraEnd, map_mul, map_pow, depEqCoeff, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, elimEqCoeff m e c _ (hSubalgebraEndMembership b) u u' t x h, map_prod]
  simp only [map_pow, depEqCoeff, elimEqElimCoeff, elimInr_39, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring
/-- 化简后证明PolyH。 -/
private theorem polynomialCondNatAbs_2 {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (subalgebraEnd_3 : MvPolynomial (jacAux n m) (MvPolynomial (Fin n) K))
    (hSubalgebraEndMembership : ∀ b, subalgebraEnd_3.coeff b ∈ submMvPoly_2 p K n m) (hW : PolyH (smoothTransitionLog p) κ subalgebraEnd_3) :
    PolyH (elimInrDep_3 p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (elimInrSubalgebraEnd K m (p ^ m) N₀ e c subalgebraEnd_3) := by
  refine polynomialCond_4 (polynomialCond_5 (polynomialCond_2 (polynomialCondMvPoly _ _) N₀) (by simp [elimInrDep_3, elimInr_39])) ?_
  refine PolyH.mprA fun b hb => polynomialCond_4 (polynomialCondNatAbs m e c _ (hSubalgebraEndMembership b)) ?_
  refine polynomialCond_5 (polynomialCondMemProd fun v _ => polynomialCond_2 (polynomialCondMvPoly _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [elimInrEq_5, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
/-- 改写后证明属于b.support。 -/
private theorem supportEqFinsupp_3 {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [mvPolynomialWittVector_3, Ne.symm hi]) (by simp)]
  simp only [mvPolynomialWittVector_3, ↓reduceIte]
  rw [← pow_mul, mul_comm]
/-- 整理多项式得和式恒等式。 -/
private theorem supportRenameEqCoeff {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) (x : Pt p ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (supportRename p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [supportRename, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
    rw [supportEqFinsupp_3, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, depEqCoeff, mvPolyEq_32]
  simp only [elimInr_2, elimInr_6, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring
/-- 由整数约束推出supportRename。 -/
private theorem supportRename_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) (c : ι → ℤ) (ε N κ N' N₀ : ℕ)
    (hC : SubalgebraEndMvPolyCond p K (submMvPoly_2 p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    SubmDepWittVectorCond p m K (supportRename p K e m D q) D k c ε N := by
  obtain ⟨subalgebraEnd_3, hSubalgebraEnd_3, hSubalgebraEnd_2, hSubalgebraEndMembership⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨elimInrSubalgebraEnd K m (p ^ m) N₀ e (fun i => c (e.symm i)) subalgebraEnd_3, ?_, ?_⟩
  · have hW := polynomialCondNatAbs_2 N₀ κ e (fun i => c (e.symm i)) subalgebraEnd_3 hSubalgebraEnd_3 hSubalgebraEnd_2
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change idlEqP p 1 a ≤ _
    rw [finsuppEq_43, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have hlev : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffEq_4,
        coeffEq_4] at h0
    have hform := hSubalgebraEndMembership A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [supportRenameEqCoeff e m D q hD x _ hx',
      elimEqCoeff_2 N₀ e (fun i => c (e.symm i)) subalgebraEnd_3 hSubalgebraEnd_3 u u' t _ (fun i => hlev (e.symm i)),
      ← hform, hsum, hN]
    ring
/-- 由整数约束推出PrimeCharPCond_70。 -/
theorem hchartNatAbs : PrimeCharPCond_70 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ hOneLeLogDiscr hnW hV coeffCond_101 hqW hchart e' ε N hK
  obtain ⟨hZImpl, hF, hCr⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have hnPAux : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ hnW
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine supportRename_2 e m D _ q coeffCond_101 0 0 0 (2 * (W * p ^ m)) 0 0
      (hZImpl _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have hSubEq_3 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (hchart _ _)
    rw [hsum] at hSubEq_3
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at hSubEq_3
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine supportRename_2 e m D _ q coeffCond_101 e' 0            _ _ _ N₀ hSubEq_3 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine supportRename_2 e m D _ q coeffCond_101 e' 1 _ _ _ 0 (hCr _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega
end Arithmetic.V.SubIffFam
end
end
end

/- P.M28179 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
section Weight
variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)
/-- 要求Finsupp.weight的上界。 -/
private def SupportFinsuppCond_2 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a
/-- 化简后证明SupportFinsuppCond_2。 -/
private lemma mvPolyAux_413 (n : ℕ) : SupportFinsuppCond_2 wt n (0 : MvPolynomial σ S) := by
  simp [SupportFinsuppCond_2]
/-- 由ha推出SupportFinsuppCond_2。 -/
private lemma memUnionSupportAdd_2 {n : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCond_2 wt n P)
    (hQ : SupportFinsuppCond_2 wt n Q) : SupportFinsuppCond_2 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]
/-- 由ha推出SupportFinsuppCond_2。 -/
private lemma arithAux_173 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : SupportFinsuppCond_2 wt n' P) : SupportFinsuppCond_2 wt n P :=
  fun a ha => h.trans (hP a ha)
/-- 改写后证明SupportFinsuppCond_2。 -/
private lemma memAddSupportMul_2 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : SupportFinsuppCond_2 wt n P)
    (hQ : SupportFinsuppCond_2 wt n' Q) : SupportFinsuppCond_2 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)
/-- 用归纳法证明SupportFinsuppCond_2。 -/
private lemma sumMembership_34 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, SupportFinsuppCond_2 wt n (f i)) : SupportFinsuppCond_2 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyAux_413 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memUnionSupportAdd_2 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 由ha推出SupportFinsuppCond_2。 -/
private lemma memSupportIff {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : SupportFinsuppCond_2 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge
/-- 用反证法证明wt为零。 -/
private lemma weightedHomogeneousComponentEqZero {n : ℕ} {P : MvPolynomial σ S} (h : SupportFinsuppCond_2 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra hNeA
      have := h d (mem_support_iff.2 hNeA)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]
/-- 要求wt等条件同时成立。 -/
private def PrimeAlgebraicNumbersPadicAlgClMul (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ SupportFinsuppCond_2 wt (n + 1) (P - Q)
/-- 化简后证明SupportFinsuppCond_2。 -/
private lemma PrimeAlgebraicNumbersPadicAlgClMul.evalEqZero3 {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgebraicNumbersPadicAlgClMul wt n P Q) :
    SupportFinsuppCond_2 wt n P := by
  have := memUnionSupportAdd_2 wt (memSupportIff wt h.1) (arithAux_173 wt n.le_succ h.2)
  simpa using this
/-- 由整数约束推出wt。 -/
private lemma PrimeAlgebraicNumbersPadicAlgClMul.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : PrimeAlgebraicNumbersPadicAlgClMul wt n P Q)
    (h' : PrimeAlgebraicNumbersPadicAlgClMul wt n' P' Q') : PrimeAlgebraicNumbersPadicAlgClMul wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine memUnionSupportAdd_2 wt ?_ ?_
  · exact arithAux_173 wt (by omega) (memAddSupportMul_2 wt h.2 (h'.evalEqZero3 wt))
  · exact arithAux_173 wt (by omega) (memAddSupportMul_2 wt (memSupportIff wt h.1) h'.2)
/-- 用归纳法证明wt。 -/
private lemma PrimeAlgebraicNumbersPadicAlgClMul.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : PrimeAlgebraicNumbersPadicAlgClMul wt n P Q) (k : ℕ) :
    PrimeAlgebraicNumbersPadicAlgClMul wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact mvPolyAux_413 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h
variable (maxAbsoluteValue : τ → ℕ)
/-- 用归纳法证明maxAbsoluteValue。 -/
private lemma finsuppWeight_12 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C maxAbsoluteValue c, by rw [sub_self]; exact mvPolyAux_413 maxAbsoluteValue _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow maxAbsoluteValue k).mul maxAbsoluteValue ih
/-- 整理多项式得SupportFinsuppCond_2等条件同时成立。 -/
private lemma monomialEqWeightedHomogeneous (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    SupportFinsuppCond_2 maxAbsoluteValue n (f (monomial a c)) ∧ weightedHomogeneousComponent maxAbsoluteValue n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := finsuppWeight_12 wt maxAbsoluteValue f g hX a c
  refine ⟨arithAux_173 maxAbsoluteValue ha (hc.evalEqZero3 maxAbsoluteValue), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, weightedHomogeneousComponentEqZero maxAbsoluteValue hc.2,
      (add_zero)]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact weightedHomogeneousComponentEqZero maxAbsoluteValue (arithAux_173 maxAbsoluteValue h (hc.evalEqZero3 maxAbsoluteValue))
/-- 改写后证明SupportFinsuppCond_2等条件同时成立。 -/
private lemma weightedHomogeneousComponentAux (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, PrimeAlgebraicNumbersPadicAlgClMul maxAbsoluteValue (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : SupportFinsuppCond_2 wt n P) :
    SupportFinsuppCond_2 maxAbsoluteValue n (f P) ∧
      weightedHomogeneousComponent maxAbsoluteValue n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨sumMembership_34 maxAbsoluteValue _ _ fun a ha => (monomialEqWeightedHomogeneous wt maxAbsoluteValue f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (monomialEqWeightedHomogeneous wt maxAbsoluteValue f g hX a _ (hP a ha)).2⟩
end Weight
/-- 用外延性验证系数恒等式。 -/
private lemma coeffEq_34 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 用外延性验证系数恒等式。 -/
private lemma wittVectorEqCoeff_20 {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : Pt p ι S) (x' : Pt p ι (psIdl S fun _ : κ => m + 1))
    (φ : psIdl S (fun _ : ι => m + 1) →+* psIdl S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (hXv : ∀ v : inrE (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + aevalId p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeffEq_34 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact hXv ⟨(l, i), hi⟩
/-- 逐点验证PrimeShiftCond。 -/
theorem aevalWittVector : PrimeShiftCond := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ hlinAux
  let φ : psIdl S (fun _ : ι => m + 1) →ₐ[S] psIdl S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have htRank : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, sfE]
    unfold ev
    congr 2
    funext v
    exact (wittVectorEqCoeff_20 x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : inrE (fun _ : ι => m + 1),
      PrimeAlgebraicNumbersPadicAlgClMul (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2) (depAux_2 p m v.1.2)
        (φ (X v)) (degNeEval p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [degNeEval, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
          _).C_mul _
    · change HermiteH p m (depAux_2 p m v.1.2 + 1) (φ (X v) - degNeEval p m J (X v))
      simpa [φ, aeval_X] using hlinAux v
  rw [htRank]
  exact weightedHomogeneousComponentAux (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) _ φ (degNeEval p m J)
    hX hQ
end Arithmetic.V.SubIffFam
end
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP
section EtaleCoordinates_2
variable {F Ω V : Type}
/-- 由AddMonoidAlgebra.map构造mvPolyAux_436。 -/
private def mvPolyAux_436 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _
/-- 由定义得系数恒等式。 -/
private theorem mvPolyEqCoeff_12 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mvPolyAux_436 l q).coeff n = l (q.coeff n) :=
  rfl
/-- 用外延性验证乘积恒等式。 -/
private theorem mvPolyEq_163 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mvPolyAux_436 l (c * map (algebraMap F Ω) g) = mvPolyAux_436 l c * g := by
  classical
  ext n
  rw [mvPolyEqCoeff_12, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, mvPolyEqCoeff_12, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]
open Classical in
/-- 分情形证明该结论。 -/
private theorem basisOfVectorSpace [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mvPolyAux_436 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, mvPolyEqCoeff_12, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]
open Classical in
/-- 用反证法证明所需的q存在。 -/
private theorem evalNeIdeal_2 [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mvPolyAux_436 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [basisOfVectorSpace (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mvPolyAux_436 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← mvPolyEq_163, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, mvPolyEq_163]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))
end EtaleCoordinates_2
section NumberFieldInfinitePlaceCond_5
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]
omit [IsDomain R] [IsFractionRing R F] in
/-- 改写后证明所需的q'存在。 -/
private theorem dNeMvPoly (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have hqnCore : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ hqnCore
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr
open Classical in
/-- 改写后证明所需的t存在。 -/
private theorem evalNeIdeal (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    dNeMvPoly (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hb0Aux : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hb0Aux) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))
end NumberFieldInfinitePlaceCond_5
open Classical in
/-- 逐点验证所需的t存在。 -/
private theorem evalNeIdeal_3 {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have hmapAux : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have hfunCore : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext hmapAux
  rw [hmapAux, hfunCore] at hmem
  obtain ⟨q, hq, hMaximalIdealEq⟩ := evalNeIdeal_2
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, htmemCore⟩ := evalNeIdeal S f₀ q a hq hMaximalIdealEq
  exact ⟨t, by rwa [hcomp] at ht, htmemCore⟩
section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)
/-- 组合各分量定义elimInr_46。 -/
private def elimInr_46 (v : inrE fun _ : ι => m + 1) (h : v.1.1 ∈ T) : inrE fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩
/-- 取elimInr_41为⟨(w.1.1.1, w.1.2), w.2⟩。 -/
private def elimInr_41 (w : inrE fun _ : T => m + 1) : inrE fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩
/-- 按条件分段定义mvPolyElimInr。 -/
private def mvPolyElimInr [DecidableEq ι] :
    MvPolynomial (inrE fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (elimInr_46 T v h)) else X v
/-- 由eval₂Hom构造mvPolyElimInr_8。 -/
private def mvPolyElimInr_8 :
    MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K) →+*
      MvPolynomial (inrE fun _ : ι => m + 1) K :=
  eval₂Hom (rename (elimInr_41 T)).toRingHom X
/-- 用归纳法证明mvPolyElimInr_8恒等式。 -/
private theorem qEq_10 [DecidableEq ι] (q : MvPolynomial (inrE fun _ : ι => m + 1) K) :
    mvPolyElimInr_8 T (mvPolyElimInr T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolyElimInr, mvPolyElimInr_8, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolyElimInr, mvPolyElimInr_8, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [mvPolyElimInr, mvPolyElimInr_8, h]
end Variables
/-- 由aeval_X推出ev恒等式。 -/
private theorem wittCoordinateSpecialization {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : Pt p ι S) (v : inrE d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
/-- 用归纳法证明mvPolyElimInr_3恒等式。 -/
private theorem toRingHomEq_3 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : Pt p ι Ω)
    (q : MvPolynomial (inrE fun _ : ι => m + 1) K) :
    mvPolyElimInr_3 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolyElimInr T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvPolyElimInr_3, mvPolyElimInr, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvPolyElimInr_3, coeffAux_4, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        mvPolyElimInr, elimInr_46, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (wittCoordinateSpecialization K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [mvPolyElimInr_3, mvPolyElimInr, h]
/-- 用归纳法证明和式恒等式。 -/
private theorem addEqEval_2 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : Pt p ι Ω)
    (u : MvPolynomial (inrE fun _ : ι => m + 1) (MvPolynomial (inrE fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (mvPolyElimInr_8 T u) =
      eval (coeffAux_4 x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (elimInr_41 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, wittCoordinateSpecialization]
      rfl
    simp only [mvPolyElimInr_8, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [mvPolyElimInr_8, ev, coeffAux_4]
/-- 逐点验证PrimeInjectiveCond_2。 -/
theorem htmemToRingHom : PrimeInjectiveCond_2 := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, htmemCore⟩ := evalNeIdeal_3
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (mvPolyElimInr T '' G) (mvPolyElimInr T f) s
    (coeffAux_4 x) hs (by
      have hfunCore : ⇑(mvPolyElimInr_3 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvPolyElimInr T q) :=
        funext (toRingHomEq_3 T x)
      rw [hfunCore] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨mvPolyElimInr_8 T t, ?_, ?_⟩
  · rw [addEqEval_2]
    exact ht
  · have h := Ideal.mem_map_of_mem (mvPolyElimInr_8 T) htmemCore
    rw [Ideal.map_span, Set.image_image] at h
    simp only [qEq_10, Set.image_id'] at h
    rwa [map_mul, qEq_10] at h
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
/-- 由htmemToRingHom推出ArithCond_28。 -/
theorem arithCond_17 : ArithCond_28 :=
  charPCharPOfInjectiveAlgebraMap_2 charPCharPOfInjectiveAlgebraMap htmemToRingHom
end Arithmetic.V.SubIffFam
end
end
