import Conjectures.Goldbach.AlreadFieldsFixed.CoefficientSpecialization
import Conjectures.Goldbach.AlreadFieldsFixed.SupportFiltrations
import Conjectures.Goldbach.AlreadFieldsFixed.CoefficientCounts
import Conjectures.Goldbach.AlreadFieldsFixed.WittCoefficientSelection
import Conjectures.Goldbach.AlreadFieldsFixed.TruncatedCoordinateMaps

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 用维特矩阵传递相邻层的条件，处理空指标情形。 -/

/- P.M79257 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
open ArithFixedDegreeCond
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由idlEqP推出和式恒等式。 -/
private lemma unfoldMapAddEq (a b : ProjH fun _ : Fin 1 => m + 1) :
    idlEqP p (1 : Fin 1 → ℝ) (a + b) = idlEqP p (1 : Fin 1 → ℝ) a + idlEqP p (1 : Fin 1 → ℝ) b := by
  unfold idlEqP
  exact map_add _ _ _
/-- 用归纳法证明属于给定集合。 -/
private lemma coeffMemMul {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : psIdl S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))
omit [Fact p.Prime] in
/-- 用归纳法证明属于给定集合。 -/
private lemma coeffMemDep_2 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : psIdl S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, idlEqP p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, idlEqP p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J hJA
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using hJA)
    have h1Impl : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb h1Impl
  | succ c ih =>
    intro J hJA
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have haddAux : idlEqP p (1 : Fin 1 → ℝ) J = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by
      rw [← hq]; exact unfoldMapAddEq _ _
    by_cases hChartEqIdeal : idlEqP p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ hChartEqIdeal)
        (coeffMemMul N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : idlEqP p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at hJA ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addBound_251 (bGt : MonotoneCondCond) (m d e : ℕ)
    (he : e ≤ exLogCard (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ exLogCard (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := bGt (m + 2)
  obtain ⟨hitAux, -, hsum, -⟩ := hG _ hF
  unfold exLogCard at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := arithmeticAux (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := hitAux 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ arithmeticAux (m + 2) d
    unfold arithmeticAux
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := hitAux _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := hitAux _ 81 d d (by norm_num) le_rfl
  have h6Aux : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := h6Aux
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5
/-- 用归纳法证明属于给定集合。 -/
private lemma powMemMul_12 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring
/-- 改写后证明属于给定集合。 -/
private lemma mulMemAdd_17 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1
/-- 用归纳法证明ArithFixedDegreeCond。 -/
theorem spanBGt : ArithFixedDegreeCond := by
  intro span bGt elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := addBound_251 bGt m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ hdegAux hlowAux
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (mapDomainAux_2 (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, hLogEq_17⟩ : ∃ α, α = filterAux_20 l b₀ := ⟨_, rfl⟩
  have hFinsuppEq_2 : Finsupp.weight (mapDomainAux_2 (p := p) l) α =
      Finsupp.weight (mapDomainAux_2 (p := p) l) b₀ := by
    have h := finsuppEqB l b₀
    rw [← hLogEq_17] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (mapDomainAux_2 (p := p) l)
        (Finsupp.mapDomain (elimInr7 l) (mulEq_44 l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [mapDomainAux_2, elimInr7]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (mapDomainAux_2 (p := p) l) b ≤
      Finsupp.weight (mapDomainAux_2 (p := p) l) α := fun b hb => hFinsuppEq_2 ▸ hmax b hb
  have hElimInrGtAdd : ∀ v : inrE (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v hvAux
    simp [hLogEq_17, filterAux_20, hvAux]
  obtain ⟨f, hfdefImpl⟩ : ∃ f, f = supportFilter_3 l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [hfdefImpl, hLogEq_17]; exact supportFilterNeZero l Q hb₀
  have hPowEqHfdef : ∀ a ∈ f.support, domDeg p a 0 ≤ d * p ^ m := hfdefImpl ▸ powBoundAux_340 l α Q hdegAux
  have hfdegImpl : ∀ a ∈ f.support, idlEqP p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [PrimeCharPCond_7.depE, Fin.sum_univ_one, div_le_iff₀ hpmAux]
    exact_mod_cast hPowEqHfdef a ha
  have hSubmodDepEq : ∀ n : ℕ, f ^ n ∈ smDep p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine depIffSupp.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [idlEqP]
    | succ n ih =>
      rw [pow_succ]
      have := mulDep ih (depIffSupp.2 hfdegImpl)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, listHeightLog, hTotalDegreeEq, hEq34, hJA⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using hSubmodDepEq (4 * (m + 1)))
  obtain ⟨y, hydef⟩ : ∃ y : Pt p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, ratFunc_83⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨hMonotoneE, hHahnSeriesEq, hSpan_4, hGenEqTop_2, -, -, -, hSpan⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, hSpan_2, -, -, -, hSpan_3⟩ := span p K (m + 1) ι S x
  obtain ⟨evalEqAbove, hWittVector_27⟩ : ∃ evalEqAbove : Unit → WittVector p S,
      evalEqAbove = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨hPowEqPowLePowRight_66, cofNorm, hCoeffNormSpan_2, hCoeffNormSpan, -, -, -, -⟩ := span p K (m + 1) Unit S evalEqAbove
  have hYX : ∀ k : ℝ, submodAux_17 p K (m + 1) y k ≤ submodAux_17 p K (m + 1) x k := by
    intro k
    have := hSpan_3 (Fin 1) y 1 k (fun _ => by simpa [hydef] using hSpan_2 l)
    simpa using this
  have hTY : ∀ k : ℝ, submodAux_17 p K (m + 1) evalEqAbove k ≤ submodAux_17 p K (m + 1) y k := by
    intro k
    have := hSpan Unit evalEqAbove 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [hWittVector_27, WittVector.teichmuller_coeff_zero]
        simpa [hydef] using hGenEqTop_2 0 0 (Nat.succ_pos m)
      · simp only [hWittVector_27, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have hzT : ∀ k : ℕ, z ^ k ∈ submodAux_17 p K (m + 1) evalEqAbove k := by
    intro k
    have h0 := hCoeffNormSpan () 0 (Nat.succ_pos m)
    have e0 : (evalEqAbove ()).coeff 0 = (x l).coeff 0 := by rw [hWittVector_27, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := powMemMul_12 _ cofNorm hCoeffNormSpan_2 h0 (p ^ m * k)
    rw [ratFunc_83, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, hPdef⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => hPdef ▸ PrimeCharPCond_7.mvPolyEqCoeff_2 y f I
  have hPN : ∀ I, P.coeff I ∈ submodAux_17 p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, depIffSupp.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := add12 ha
    have h1 := hPowEqHfdef b hb
    have h2 : domDeg p a 0 ≤ domDeg p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [PrimeCharPCond_7.depE, Fin.sum_univ_one, div_le_iff₀ hpmAux]
    exact_mod_cast h2.trans h1
  have logHt8 : ∀ I, idlEqP p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, hydef, hfdefImpl, finsuppWeight_7 l x Q α hα hElimInrGtAdd I, ← PrimeCharPCond_7.mvPolyEqCoeff_2]
    refine hlowAux _ ?_
    have := finsuppMapDomain_3 (p := p) l I b₀ (hdegAux b₀ hb₀)
    rw [← hLogEq_17] at this
    push_cast at this ⊢
    linarith
  have hpowA := coeffMemDep_2 _ hMonotoneE hHahnSeriesEq hSpan_4 𝔅 d P hPN logHt8 (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at hpowA
  have hGrpOverEqAeval : ev K (fun _ : Fin 1 => m + 1) y (grpOver p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [grpOver]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, ratFunc_83]
    congr 1
    have hu := PrimeCharPCond_7.evalEqInr (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : inrE fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, hydef]
    exact aeval_X _ _
  have cardFinset : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * submodAux_17 p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← hGrpOverEqAeval, hEq34, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ submodAux_17 p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (hJA i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← PrimeCharPCond_7.mvPolyEqCoeff_2, hPdef, hfdefImpl, shift, shift, map_pow]
    rw [hD]
    have hJA := (hJA i).1
    have := mulMemAdd_17 _ hSpan_4 𝔅 hA (hpowA (J i) (by push_cast at hJA ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, hminAux⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp listHeightLog))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have hprodA : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨hNeA, hs⟩ := Finset.mem_erase.mp hs
    have h1 := hminAux s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      hNeA (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, hprodA, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, hprodA, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have hSubmodEqBy_13 : w₀ ∈ submodAux_17 p K (m + 1) evalEqAbove e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (hPowEqPowLePowRight_66 ?_ (hzT _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have hABound_7 : ∀ a b : ℝ, a ≤ b →
      𝔅 * submodAux_17 p K (m + 1) y a ≤ 𝔅 * submodAux_17 p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hMonotoneE hab hw)
  have lenAux_12 : ∀ n : ℕ, ∃ q ∈ submodAux_17 p K (m + 1) evalEqAbove (n * e : ℕ),
      ∃ β ∈ 𝔅 * submodAux_17 p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using cofNorm, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, hZcLeLog_2⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have hSumUnivOne := hle s₀ hs₀
      have hk1Aux : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have hk2Aux : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine hPowEqPowLePowRight_66 ?_ (hCoeffNormSpan_2 _ _ _ _ hSubmodEqBy_13 hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (hABound_7 _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have hzkImpl : z ^ k * q ∈ submodAux_17 p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            hSpan_4 _ _ _ _ (hTY _ (hzT k)) (hTY _ hq)
          refine hABound_7 _ _ ?_ (mulMemAdd_17 _ hSpan_4 𝔅 hzkImpl cardFinset)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [hZcLeLog_2, hk1Aux, hk2Aux, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, hZcLeLog_2⟩ := lenAux_12 t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [ratFunc_83, ← pow_mul, mul_comm]
  rw [hxz, hxz, hZcLeLog_2]
  obtain ⟨G, logSc⟩ : ∃ G, G = exLogCard (m + 2) 2 d := ⟨_, rfl⟩
  rw [← logSc] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := hPowEqPowLePowRight_66 (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [hWittVector_27] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (hMonotoneE ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由整数约束推出SubmodLenCond_2。 -/
theorem lenHlast : SubmodLenCond_2 := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have hyCImpl : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left hyCImpl : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier maxIdealId)
namespace PrimeCharPCond_54
/-- 由ha推出smDep3的上界。 -/
private theorem depBound_23 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    smDep3 p dep K 1 t ≤ smDep3 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha
/-- 由ha推出smDep的上界。 -/
private theorem depBound_11 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    smDep p dep K 1 k ≤ smDep p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h
/-- 由map_mono推出maxIdealId的上界。 -/
private theorem submodMapMonoLe_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : Pt p κ (MatCoeffCarrier K n ι)) :
    maxIdealId p K n t k r ≤ maxIdealId p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (depBound_23 ht) (depBound_11 (by exact_mod_cast hk)))
end PrimeCharPCond_54
open PrimeCharPCond_54 in
/-- 由θ'推出PrimeCharPCond_54。 -/
theorem mulLeMulDepBound : PrimeCharPCond_54 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (submodMapMonoLe_3 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (depBound_11 (by exact_mod_cast hk)) hQ⟩
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
/-- 逐点验证PrimeShiftCond_2。 -/
theorem wittVectorMatrix : PrimeShiftCond_2 := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* psIdl S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * aevalId p
          (fun _ : ι => m + 1) S k) =
      Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.RelativeForm
namespace NumFieldHeightCond_6
/-- 逐点定义emptyElim_2。 -/
private noncomputable def emptyElim_2 (d : ℕ) : IsAlgClosedCharZeroCond_2 (Fin d) 0 :=
  IsAlgClosedCharZeroCond_2.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0
/-- 化简后证明属于Finset.map。 -/
private theorem iMemEmptyElim (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (emptyElim_2 d).e Finset.univ := by
  simp only [emptyElim_2, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩
/-- 化简后证明emptyElim_2。 -/
private theorem sizeAux_11 (d : ℕ) : (emptyElim_2 d).CardAbs 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [emptyElim_2, BddDegA]
/-- 化简后证明height为一。 -/
private theorem heightEqOne_3 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    height c = 1 := by
  simp [height]
/-- 逐点验证LamAevalCond。 -/
private theorem emptyElim_7 (k : Type) [Field k] (d : ℕ) (c : (emptyElim_2 d).γ → k)
    (a : Fin d → k) : LamAevalCond (emptyElim_2 d) c a := by
  refine ⟨fun i hi => absurd (iMemEmptyElim d i) hi, fun v hvAux _ => funext fun l => hvAux l (iMemEmptyElim d l)⟩
end NumFieldHeightCond_6
open NumFieldHeightCond_6 in
/-- 由定义得NumFieldHeightCond_6。 -/
theorem emptyElimEmpty : NumFieldHeightCond_6 := fun k _ _ d =>
  ⟨emptyElim_2 d, Empty.elim, rfl, sizeAux_11 d, heightEqOne_3 k _, emptyElim_7 k d _⟩
end Arithmetic.FixedDegree
end

/- P.M70845 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open Arithmetic.One (lead AbsValMatrixCond MatrixLeadCond_2 factorialAux_3)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
open Fintype (card)
namespace CardCondLenCondCond_3
/-- 由h.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : BddDegA g Q) (hg : g ≤ g') :
    BddDegA g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 由h.1.trans推出CardAbs。 -/
theorem boundedDegree_42 {σ : Type} {r : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} {g g' : ℕ} (h : 𝓛.CardAbs g) (hg : g ≤ g') :
    𝓛.CardAbs g' :=
  ⟨h.1.trans hg, fun i => boundedDegree (h.2.1 i) hg, fun i => boundedDegree (h.2.2 i) hg⟩
/-- 由boundedDegree推出CardAbs。 -/
theorem boundedDegree_60 {γ ι ζ φ μ κ : Type} {𝒜 : MvPLenD γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.CardAbs g)
    (hg : g ≤ g') :
    𝒜.CardAbs g' :=
  ⟨boundedDegree h.1 hg, fun j f i => boundedDegree (h.2.1 j f i) hg, fun j f =>
      boundedDegree (h.2.2.1 j f) hg,
    fun i => boundedDegree (h.2.2.2 i) hg⟩
variable {s r : ℕ} {φ R : Type} [CommRing R] {P : ShapeKind s r φ} {z : IterateClass s r φ R}
/-- 由h.1推出P.NumHt。 -/
theorem lenAux_9 {W T θ g g' : ℕ} (h : P.NumHt W T θ g) (hg : g ≤ g') : P.NumHt W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩
/-- 由hq推出FieldEqSubmatrixCond。 -/
theorem lenAux_2 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.FieldEqSubmatrixCond z q) : P.FieldEqSubmatrixCond z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩
omit [CommRing R] in
/-- 由hq推出P.EvalEqShapeCond。 -/
theorem lenAux_8 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.EvalEqShapeCond z q) :
    P.EvalEqShapeCond z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩
/-- 改写后证明z.β非零。 -/
theorem valueNeZero_159 {F : Type} [Field F] {P : ShapeKind s r φ} {z : IterateClass s r φ F} {D W T e t : ℕ}
    (hz : P.SignVec z D W T e t) (hu : P.FieldEqSubmatrixCond z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm
/-- 由多项式不等式推出和式的上界。 -/
theorem cardBound_49 {s r K : ℕ} (hK : s + r ≤ K) : card (LeadCarrier s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith
/-- 由线性关系推出幂的上界。 -/
theorem lenLeY {K s r l D W len hContDiffEqContDiffFst twoAux_2 subalgebraMatrixOfReal Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (hAddBound_27 : hContDiffEqContDiffFst ≤ (twoAux_2 + 1) * (s + r + 2) ^ 3)
    (hAddBound_29 : twoAux_2 ≤ (W + 2) ^ (4 * K)) (hAddBound_21 : subalgebraMatrixOfReal + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + hContDiffEqContDiffFst + r * (s + 1) + (s + 1 + 1) * (twoAux_2 + 1) * (subalgebraMatrixOfReal + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : hContDiffEqContDiffFst ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := hAddBound_27.trans (by gcongr)
  have c3A : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have ofNatH : (s + 1 + 1) * (twoAux_2 + 1) * (subalgebraMatrixOfReal + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hAddBound_21
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith
/-- 改写后证明subst的上界。 -/
theorem totalDegreeBound_2 {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX
/-- 化简后证明subst恒等式。 -/
theorem unfoldMvPolyGt {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this
/-- 用外延性验证matrixDependent恒等式。 -/
theorem unfoldMvPolyGt_2 {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (matrixDependent ρ).map f = matrixDependent fun i => (ρ i).map f := by
  unfold matrixDependent
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]
section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}
/-- 借助单调性证明OfEquivEquivCond。 -/
theorem gcongrAux_2 (hL : UniformlyEncardCond.PrimeCharPCond_2) {c c' : ℕ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n w c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)
/-- 化简后证明OfEquivEquivCond。 -/
private theorem wittVector_27 (hL : UniformlyEncardCond.PrimeCharPCond_2) (c : ℕ) (m : ℤ) :
    OfEquivEquivCond p K n w c (m : WittVector p S) :=
  gcongrAux_2 hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVectorAlgebraMap_2 (hL : UniformlyEncardCond.PrimeCharPCond_2) (a : WittVector p K) :
    OfEquivEquivCond p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1
/-- 由hL推出OfEquivEquivCond。 -/
private theorem lenAux (hL : UniformlyEncardCond.PrimeCharPCond_2) {c c' : ℕ} {a b : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a)
    (hb : OfEquivEquivCond p K n w c' b) : OfEquivEquivCond p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb
/-- 化简后证明OfEquivEquivCond。 -/
private theorem sumMembership_4 (hL : UniformlyEncardCond.PrimeCharPCond_2) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, OfEquivEquivCond p K n w c (f i)) : OfEquivEquivCond p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCond p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using wittVector_27 hL (w := w) c 0) h
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem wittVectorSucc (hL : UniformlyEncardCond.PrimeCharPCond_2) {c : ℕ} {a : WittVector p S}
    (ha : OfEquivEquivCond p K n w c a) (m : ℕ) :
    OfEquivEquivCond p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenAux hL ih ha
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem cardMembership_2 (hL : UniformlyEncardCond.PrimeCharPCond_2) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, OfEquivEquivCond p K n w (c i) (f i)) :
    OfEquivEquivCond p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_27 hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact lenAux hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Span
/-- 改写后证明OfEquivEquivCond。 -/
theorem elimGt_23 (hL : UniformlyEncardCond.PrimeCharPCond_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    OfEquivEquivCond p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * derivationAux_2 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have hvar : ∀ v : γ ⊕ ι, OfEquivEquivCond p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact gcongrAux_2 hL (wittVectorAlgebraMap_2 hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : OfEquivEquivCond p K n w (A.totalDegree : ℝ)
      (derivationAux_2 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold derivationAux_2
    rw [coe_eval₂Hom, eval₂_eq]
    refine sumMembership_4 hL _ _ fun d hd => ?_
    refine gcongrAux_2 hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (lenAux hL (wittVector_27 hL _ _)
          (cardMembership_2 hL _ _ _ fun i _ => wittVectorSucc hL (hvar i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact lenAux hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA
/-- 由hE推出k'。 -/
theorem depRestrictSupportMono {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)}
    (h : AevalEqMatrixDependent_2 p m ρ θ k Q) (hk : k ≤ k') : AevalEqMatrixDependent_2 p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), smDep p dep K 1 (k : ℝ) ≤ smDep p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩
end CardCondLenCondCond_3
open CardCondLenCondCond_3 CardCondLenCondCond_3.NumHt in
/-- 用反证法证明该结论。 -/
theorem factorialAux_99 : CardCondLenCondCond_3 := by
  intro hSLImpl optionEquivLeftAux_8 spanAux_20 naturalAux_51 hNatural hPlainEq lenAux_17 orderAux_33 F _ _ K k L s r 𝓛 c x V A J hk hKStrictBound hs hr hK
      modelCond_11 isInt181 hJA hRkE
  by_contra hno
  obtain ⟨submodSubfield_4, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * submodSubfield_4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + submodSubfield_4) + 1 := ⟨_, rfl⟩
  obtain ⟨submodZMod_12, hyP⟩ : ∃ n, n = K * (K * (10 * K + 15 + submodSubfield_4) + submodSubfield_4 + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, uniformPoints_2, hbalanced, hTSubsetIcc, hKW, hθ, ncardAux_5, hB, hUniformPointsHbalanced⟩ :=
      addLtCard hk hKStrictBound hs hr hK hyA hl hD hW hT hyP
  obtain ⟨constAux_2, hgPImpl⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨sa8, monicAux_33⟩ : ∃ n, n = exLogCard (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, hG2Aux⟩ : ∃ n, n = exLogCard 0 2 constAux_2 := ⟨_, rfl⟩
  have hSubalgebraEq_12 : sa8 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      monicAux_33 ▸ (optionEquivLeftAux_8 _).2.1 _ _
  have hFinrankEqBy_3 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      hG2Aux ▸ hgPImpl ▸ (optionEquivLeftAux_8 _).2.1 _ _
  obtain ⟨mvPolynomialInl, hSmSF2⟩ : ∃ n, n = s + r + D + W + T + sa8 + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨maxAux_7, hMaxEqAdd⟩ : ∃ n, n = (mvPolynomialInl + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨equivFinAux, constantH⟩ : ∃ n, n = (maxAux_7 + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, hYLeMax⟩ := towerA hk hKStrictBound hs hr hK hyA hl hD hW hSubalgebraEq_12 hFinrankEqBy_3 (hT ▸ hSmSF2) hMaxEqAdd hY constantH
  have hXC : mvPolynomialInl + 2 ≤ maxAux_7 := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (mvPolynomialInl + 2); rw [hMaxEqAdd]; omega
  have hCF : maxAux_7 + 2 ≤ equivFinAux := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (maxAux_7 + 2); rw [constantH]; omega
  have hEquivFinEq_3 : equivFinAux + 2 ≤ 2 ^ 2 ^ factorialAux_16 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have hLen_3 : G2 ≤ mvPolynomialInl := by rw [hSmSF2]; omega
  have logAux_160 : 2 ^ 2 ^ L ≤ mvPolynomialInl := by rw [hSmSF2]; omega
  have hDivNonnegEq_4 : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have carrier15 : 0 ≤ height c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => hDivNonnegEq_4 _)
  have hfe : 1 ≤ cfAux_2 F := (hSLImpl F).1 ▸ ((hSLImpl F).2 1).1
  have hLogFinrankEq_3 : cfAux_2 F ≤ logFinrank (2 ^ factorialAux_16 K k L s) F :=
    (hSLImpl F).1 ▸ ((hSLImpl F).2 1).2.2 _ Nat.one_le_two_pow
  have hJ0Aux : 0 ≤ J := le_trans (by have := ((hSLImpl F).2 (2 ^ factorialAux_16 K k L s)).1; positivity) hJA
  have hNormEqLtOfLeOfLt_3 : 0 < 2 ^ 2 ^ L := by positivity
  have hExpEq_7 : 0 < 2 ^ l := by positivity
  have hHeightEqBy_2 : ((exLogCard 0 2 constAux_2 : ℕ) : ℝ) * (height c + cfAux_2 F) ≤ J := by
    refine le_trans ?_ hJA
    rw [← hG2Aux]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ factorialAux_16 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, hLen_8⟩ := hNatural (2 ^ l) D
  obtain ⟨φ, hφ, P, hSubmodSubfieldSubmodZMod, hquotAux_2, hTraceMatrixEq⟩ :=
      lenAux_17 F K k s r D W T (r * (l - submodSubfield_4 - 4)) submodZMod_12 constAux_2 𝓛 c x V A J hk hs hK hbalanced
    hTSubsetIcc hKW hθ ncardAux_5 (hgPImpl ▸ Nat.le_add_right _ _)
            (boundedDegree_42 modelCond_11 (hgPImpl ▸ Nat.le_add_left _ _)) isInt181 hHeightEqBy_2 hRkE hno
  rw [← hG2Aux] at hquotAux_2
  obtain ⟨z₀, a₀, b₀, hzx, hElimEq_2, hunits, hHunitsHorder, hrel, hinf, hfin, horder⟩ := hTraceMatrixEq e
  replace he : e ≤ sa8 := by rw [monicAux_33]; exact he
  obtain ⟨ι, hι, 𝒜, hCardEqHbound, h𝒜, hcl1, hcl2⟩ := hPlainEq s r D W T (r * (l - submodSubfield_4 - 4)) e G2 mvPolynomialInl φ P 𝓛
    (lenAux_9 hquotAux_2 hLen_3) (boundedDegree_42 modelCond_11 logAux_160) (by rw [hSmSF2]; omega)
  obtain ⟨len, hlen, evalEqZero_3, hfam, hLenSubmodSubfield⟩ := hLen_8 s r W T (r * (l - submodSubfield_4 - 4)) (2 ^ l) G2 maxAux_7 φ P
    (lenAux_9 hquotAux_2 (by omega)) hbalanced hB (by
      beta_reduce; rw [← monicAux_33]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (mvPolynomialInl + 2); omega)
  have hTotalDegreeEq_11 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (totalDegreeBound_2 c' _).trans (modelCond_11.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], equivFinAux < p → ∀ c', 𝒜.SubfieldWittVectorCond_2 p (2 ^ l + 1) equivFinAux len evalEqZero_3 c' := by
    intro p _ hp c' S _ _ RowSm E
    dsimp only
    intro hE
    have hPowLeJ_6 : maxAux_7 < p := by omega
    obtain ⟨z, hLen_12, hLen_9, hLen_10, hLen_11, hLatticeEqHL, hNormEq_2⟩ :=
      hcl1 (WittVector p S) (fun g => WittVector.map (algebraMap (APF.ResGeo.PFC p) S)
          (c' g)) RowSm E hE
    obtain ⟨Q, hQa, comapAlgebraMap_11, hNatDegreeLeN_2⟩ := naturalAux_51 p (APF.ResGeo.PFC p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l submodSubfield_4 (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => hTotalDegreeEq_11 c' i)
          (by omega) le_rfl uniformPoints_2 hUniformPointsHbalanced
    rw [Fintype.card_fin, ← hW] at hQa comapAlgebraMap_11
    rw [← hD] at hQa
    have argumentAux : T - 1 = l + K * (10 * K + 15 + submodSubfield_4) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (mvPolynomialInl + 2) ^ 20 ∧
        a = E * derivationAux_2 (fun g => WittVector.map (algebraMap (APF.ResGeo.PFC p) S) (c' g)) RowSm A) →
        OfEquivEquivCond p (APF.ResGeo.PFC p) (2 ^ l + 1) (fun o : Option ι => o.elim E RowSm) (maxAux_7 : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact gcongrAux_2 spanAux_20 (elimGt_23 spanAux_20 p _ _ c' RowSm E A') (by omega)
    have hjeqImpl : mvPolyWittVector p (APF.ResGeo.PFC p) z.x (matrixDependent fun i => subst c' (𝓛.ρ i)) =
        eval z.x (matrixDependent fun i => subst
            (fun g => WittVector.map (algebraMap (APF.ResGeo.PFC p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [mvPolyWittVector, coe_eval₂Hom, eval₂_eq_eval_map, unfoldMvPolyGt_2, unfoldMvPolyGt]
    have hc := hLenSubmodSubfield p hPowLeJ_6 (APF.ResGeo.PFC p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E RowSm) (fun i => (hTotalDegreeEq_11 c' i).trans (by omega)) hQa
      (depRestrictSupportMono comapAlgebraMap_11 (by omega)) (by rw [argumentAux]; exact hNatDegreeLeN_2) hLen_12
      (lenAux_2 (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) hLen_9)
      (by obtain ⟨h1, a', h2, h3⟩ := hLen_10; rw [hjeqImpl]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (lenAux_8 hq hLen_11) equivFinAux (by omega)
    have e1 : evalEqZero_4 (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (APF.ResGeo.PFC p) S))) z =
        fun i => derivationAux_2 (fun g => WittVector.map (algebraMap (APF.ResGeo.PFC p) S) (c' g)) RowSm
            (𝒜.ρ i) := by
      funext i; simp only [unfoldMvPolyGt]; exact hNormEq_2 i
    have hAddBd15 := fun j f => (hLatticeEqHL j f).1
    have hBBound_7 : ∀ j f, P.evalE2 z j f = fun i =>
        E * derivationAux_2 (fun g => WittVector.map (algebraMap (APF.ResGeo.PFC p) S) (c' g)) RowSm
            (𝒜.z j f i) :=
      fun j f => funext (hLatticeEqHL j f).2
    rw [e1] at hc
    simp only [hAddBd15, hBBound_7] at hc
    simpa only [add_tsub_cancel_right] using hc
  rw [← hG2Aux] at hElimEq_2 hHunitsHorder
  obtain ⟨t, cardLeOfAddLeRight, hD0, hBGtEq, hMaximalIdealEqIdeal⟩ := hcl2 F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) hElimEq_2 hunits
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using isInt181.hAevalNeZero) hHunitsHorder
  have hInfinitePlaceEq_8 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (LeadCarrier s r) + 1) ≤ Y := by
    have := lenLeY hK hY hlen hCardEqHbound hSubmodSubfieldSubmodZMod (cardBound_49 (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have err15 : (G2 : ℝ) ≤ equivFinAux := by exact_mod_cast (by omega : G2 ≤ equivFinAux)
  refine orderAux_33 𝓛.γ ι (LeadCarrier s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y equivFinAux evalEqZero_3
    (Nat.succ_pos _) hInfinitePlaceEq_8 (by omega) (by have := modelCond_11.1; omega)
        (boundedDegree_60 h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (cardLeOfAddLeRight i).trans (mul_le_mul_of_nonneg_right err15 hJ0Aux)) hD0 ?_
    (fun i => (hMaximalIdealEqIdeal i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((equivFinAux : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ factorialAux_16 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((hSLImpl F).2 _).2.2 _ hYLeMax
    refine le_trans ?_ hJA
    have h3 : 0 ≤ height c + logFinrank ((Y + 2) ^ 10 ^ 20) F :=
        (add_nonneg) carrier15 (by linarith [((hSLImpl F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (hBGtEq j f).1
    rw [h, zero_div] at this
    exact valueNeZero_159 hElimEq_2 hunits j f this.symm
  · intro j w i; rw [(hBGtEq j _).2 i]; exact hinf j w i
  · intro j w i; rw [(hBGtEq j _).2 i]; exact hfin j w i
  · intro i _
    have hfunAux : (fun f => derivationAux_2 c t (𝒜.β (evalEqZero_3 i) f) / derivationAux_2 c t 𝒜.D) = z₀.β (evalEqZero_3 i) :=
        funext fun f => (hBGtEq _ f).1
    rw [hfunAux]
    exact horder (evalEqZero_3 i) fun j' h => hfam i j' h
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
open Arithmetic.V.SubIffFam
/-- 由lt_of_lt_of_le推出幂的上界。 -/
private lemma mLtPow (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)
/-- 由多项式不等式推出和式的上界。 -/
private lemma addLePow_53 (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
private lemma logBound_6 (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have e3A : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 e3A)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
/-- 改写后证明幂的上界。 -/
private lemma powBoundAux_566 (hF : MonotoneCondCond) (d L : ℕ) :
    arithmeticFixedDegree_5 d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h
/-- 由整数约束推出该结论。 -/
theorem leTransOneLePow_2 : ArithFixedDegreeCond_33 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (mLtPow (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := addLePow_53 _ _ _ _ (powBoundAux_566 hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have hMatBd : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + arithmeticFixedDegree_3 d := by
    simp only [arithmeticFixedDegree_3]; omega
  calc (arithmeticFixedDegree_5 d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (logBound_6 _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + arithmeticFixedDegree_3 d) := by rw [hMatBd]
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open AbcStatement (ht)
namespace ArithFixedDegreeCond_4
/-- 由div_nonneg推出ht非负。 -/
private theorem valNonneg2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由线性关系推出height非负。 -/
private theorem heightNonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height c := by
  unfold height
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valNonneg2 (c j)]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_695 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_645 (hlev : ArithFixedDegreeCond_8) (d L : ℕ) : 2 ^ 2 ^ L ≤ arithmeticFixedDegree_5 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (hlev d _)
end ArithFixedDegreeCond_4
open ArithFixedDegreeCond_4 in
/-- 由整数约束推出该结论。 -/
theorem hnextHdown : ArithFixedDegreeCond_4 := by
  intro _ hnext hdownImpl hlev hHsizeEq hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize ofPowerSeriesAux hL
      hexc hFieldTermLeMul
  have hrel : MvPolyAevalCond_2 (arithmeticFixedDegree_5 d L) (arithmeticFixedDegree_5 d L * height c)
      (lmulCharpoly k d x₀ ∘ 𝓛.e) :=
    hdownImpl k F d n L x₀ 𝓛 c hd h0 h1 hsize ofPowerSeriesAux (by omega) hL hexc hFieldTermLeMul
  obtain ⟨renameAux_8, c', hsz', hst', hs', hRkE⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (powBoundAux_645 hlev d L) hsize) ofPowerSeriesAux hrel
  refine ⟨renameAux_8, c', by omega, hmono _ _ renameAux_8 _ _ (hHsizeEq d L) hsz', hst', ?_⟩
  exact hRkE.trans (powBoundAux_695 _ d (heightNonneg c))
end Arithmetic.FixedDegree
end
end

/- P.M77598 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
namespace PrimeCharPCond_43
section metDist
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]
/-- 逐点定义LaurentPolyCarrier。 -/
private abbrev LaurentPolyCarrier (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  psIdl (psIdl (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1
variable (p m) in
/-- 逐点定义laurentPoly_2。 -/
private def laurentPoly_2 (R ι : Type) [CommRing R] :
    psIdl R (fun _ : ι => m + 1) →+* psIdl (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (toAffinePoint_24 fun v : inrE (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)
variable (p m) in
/-- 按条件分段定义elimInrLaurentPoly。 -/
private def elimInrLaurentPoly [DecidableEq κ] (k : κ) :
    psIdl (psIdl R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* LaurentPolyCarrier R ι κ m :=
  (toAffinePoint_24 fun v : inrE (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (laurentPoly_2 p m R ι))
omit [Fact p.Prime] in
/-- 改写后证明laurentPoly_2恒等式。 -/
private theorem laurentPolyEq (r : R) :
    laurentPoly_2 p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [laurentPoly_2, RingHom.comp_apply, map_C, toAffinePoint_24, eval₂Hom_C]
omit [Fact p.Prime] in
/-- 改写后证明laurentPoly_2恒等式。 -/
private theorem laurentPolyEq_2 (v : inrE fun _ : ι => m + 1) :
    laurentPoly_2 p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [laurentPoly_2, RingHom.comp_apply, map_X, toAffinePoint_24, eval₂Hom_X']
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
private theorem addEqLaurentPoly_2 [DecidableEq κ] (k : κ) (s : psIdl R fun _ : ι => m + 1) :
    elimInrLaurentPoly p m k (C s : psIdl (psIdl R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (laurentPoly_2 p m R ι s) := by
  rw [elimInrLaurentPoly, RingHom.comp_apply, map_C, toAffinePoint_24, eval₂Hom_C]
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
private theorem addEqLaurentPoly [DecidableEq κ] (k : κ) (v : inrE fun _ : κ => m + 1) :
    elimInrLaurentPoly p m k (X v : psIdl (psIdl R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [elimInrLaurentPoly, RingHom.comp_apply, map_X, toAffinePoint_24, eval₂Hom_X']
omit [Fact p.Prime] in
/-- 整理多项式得系数恒等式。 -/
private theorem coeffEqLaurentPoly [DecidableEq κ] (k : κ)
    (g : psIdl (psIdl R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : ProjH fun _ : κ => m + 1)
    (c : ProjH fun _ : ι => m + 1) :
    ((elimInrLaurentPoly p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((domDeg p I k : ℤ) -
        (Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [elimInrLaurentPoly, RingHom.comp_apply, coeffEqProd, coeff_map,
    prodEqFinsupp I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    laurentPoly_2, RingHom.comp_apply, coeffEqProd, coeff_map,
    prodEqFinsupp c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [domDeg, mul_one, mul_neg]
  ring
end metDist
section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}
variable (R ι κ m) in
/-- 由addSubgroupMvPoly_3构造addSubgroupAux_10。 -/
private def addSubgroupAux_10 (D : ℤ) : AddSubgroup (LaurentPolyCarrier R ι κ m) :=
  addSubgroupMvPoly_3 (addSubgroupMvPoly_3 (addSubgroupLaurentPoly R D))
/-- 由hx推出属于addSubgroupAux_10。 -/
private theorem boundedDegree_3 {D E : ℤ} {g h : LaurentPolyCarrier R ι κ m} (hg : g ∈ addSubgroupAux_10 R ι κ m D)
    (hh : h ∈ addSubgroupAux_10 R ι κ m E) : g * h ∈ addSubgroupAux_10 R ι κ m (D + E) :=
  mulMembership_11 (fun _ hx _ hy => mulMembership_11 (fun _ ha _ hb => mulMemAdd_9 ha hb) hx hy) hg hh
/-- 由ltOfLeOfLtLe推出addSubgroupAux_10的上界。 -/
private theorem boundedDegree {D E : ℤ} (h : D ≤ E) : addSubgroupAux_10 R ι κ m D ≤ addSubgroupAux_10 R ι κ m E :=
  addSubgroupBound_2 (addSubgroupBound_2 (ltOfLeOfLtLe h))
/-- 化简后证明属于给定集合。 -/
private theorem laurentPolyMembership_3 : (1 : LaurentPolynomial R) ∈ addSubgroupLaurentPoly R 0 := by
  simpa using laurentPolyMembership_2 (1 : R)
/-- 由hb推出属于addSubgroupAux_10。 -/
private theorem addSubgroupMembership_17 {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ addSubgroupLaurentPoly R D) :
    (C (C b) : LaurentPolyCarrier R ι κ m) ∈ addSubgroupAux_10 R ι κ m D :=
  mvPolyMembership_14 (mvPolyMembership_14 hb)
/-- 化简后证明属于addSubgroupAux_10。 -/
private theorem addSubgroupMembership_18 (v : inrE fun _ : κ => m + 1) :
    (X v : LaurentPolyCarrier R ι κ m) ∈ addSubgroupAux_10 R ι κ m 0 :=
  mvPolyMembership_17 (by simpa using mvPolyMembership_14 (σ := inrE fun _ : ι => m + 1) laurentPolyMembership_3) v
/-- 验证属于addSubgroupAux_10。 -/
private theorem addSubgroupMembership_15 (v : inrE fun _ : ι => m + 1) :
    (C (X v) : LaurentPolyCarrier R ι κ m) ∈ addSubgroupAux_10 R ι κ m 0 :=
  mvPolyMembership_14 (mvPolyMembership_17 laurentPolyMembership_3 v)
/-- 用归纳法证明属于addSubgroupAux_10。 -/
private theorem powMemAddSubgroup {D : ℤ} {g : LaurentPolyCarrier R ι κ m} (hg : g ∈ addSubgroupAux_10 R ι κ m D)
    (e : ℕ) : g ^ e ∈ addSubgroupAux_10 R ι κ m (e * D) := by
  induction e with
  | zero => simpa using addSubgroupMembership_17 (R := R) (ι := ι) (κ := κ) (m := m) laurentPolyMembership_3
  | succ e ih =>
    rw [pow_succ]
    have := boundedDegree_3 ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this
/-- 用归纳法证明属于addSubgroupAux_10。 -/
private theorem prodMemAddSubgroup_2 {α : Type} (s : Finset α) (f : α → LaurentPolyCarrier R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ addSubgroupAux_10 R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ addSubgroupAux_10 R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using addSubgroupMembership_17 (R := R) (ι := ι) (κ := κ) (m := m) laurentPolyMembership_3
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact boundedDegree_3 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
variable (R ι κ m) in
/-- 由carrier构造subringAux_171。 -/
private def subringAux_171 : Subring (LaurentPolyCarrier R ι κ m) :=
  { carrier := addSubgroupAux_10 R ι κ m 0
    mul_mem' hg hh := by simpa using boundedDegree_3 hg hh
    one_mem' := by simpa using addSubgroupMembership_17 (R := R) (ι := ι) (κ := κ) (m := m) laurentPolyMembership_3
  , add_mem' := (addSubgroupAux_10 R ι κ m 0).add_mem
    zero_mem' := (addSubgroupAux_10 R ι κ m 0).zero_mem
    neg_mem' := (addSubgroupAux_10 R ι κ m 0).neg_mem }
end Bounded
section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]
variable (m) in
/-- 由C.comp构造valuationSubringAux_18。 -/
private def valuationSubringAux_18 (R ι κ : Type) [CommRing R] : R →+* LaurentPolyCarrier R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)
variable (p m) in
/-- 逐点定义aevalEqLaurentPoly_2。 -/
private def aevalEqLaurentPoly_2 (R ι κ : Type) [CommRing R] : Pt p κ (LaurentPolyCarrier R ι κ m) :=
  aevalId p (fun _ : κ => m + 1) (psIdl (LaurentPolynomial R) fun _ : ι => m + 1)
variable (p m) in
/-- 逐点定义aevalEqLaurentPoly。 -/
private def aevalEqLaurentPoly (R ι κ : Type) [CommRing R] : Pt p ι (LaurentPolyCarrier R ι κ m) :=
  Pt.map C (aevalId p (fun _ : ι => m + 1) (LaurentPolynomial R))
variable (p m) in
/-- 由teichmuller构造wittVector_91。 -/
private def wittVector_91 (R ι : Type) [CommRing R] (k : κ) : WittVector p (LaurentPolyCarrier R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : LaurentPolyCarrier R ι κ m) *
    aevalEqLaurentPoly_2 p m R ι κ k
variable (p m) in
/-- 以求和定义zMod_75。 -/
private def zMod_75 (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    Pt p ι (LaurentPolyCarrier R ι κ m) := fun l =>
  WittVector.map (valuationSubringAux_18 m R ι κ) (x l) + aevalEqLaurentPoly p m R ι κ l * aevalEqLaurentPoly_2 p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (valuationSubringAux_18 m R ι κ) (ν l k') *
      aevalEqLaurentPoly_2 p m R ι κ k'
omit [Fact p.Prime] [Fintype κ] in
/-- 用外延性验证elimInrLaurentPoly恒等式。 -/
private theorem valuationSubringEq_18 (k : κ) :
    (elimInrLaurentPoly p m k).comp (C.comp C) = valuationSubringAux_18 m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [addEqLaurentPoly_2, laurentPolyEq, valuationSubringAux_18]
omit [Fintype κ] in
/-- 分情形证明和式恒等式。 -/
private theorem wittVectorEq_117 [CharP (LaurentPolyCarrier R ι κ m) p] (k k' : κ) :
    WittVector.map (elimInrLaurentPoly p m k) (aevalId p (fun _ : κ => m + 1) (psIdl R fun _ : ι => m + 1) k') =
      if k' = k then wittVector_91 p m R ι k else aevalEqLaurentPoly_2 p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, aevalIdEqZero]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, wittVector_91, wittVectorEqCoeff_11, aevalEqLaurentPoly_2, aevalIdEqZero]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [addEqLaurentPoly]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, aevalEqLaurentPoly_2, aevalIdEqZero]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [addEqLaurentPoly]
      simp [hk]
    · simp [hj]
omit [Fintype κ] in
/-- 用外延性验证和式恒等式。 -/
private theorem wittVectorEq_120 [CharP (LaurentPolyCarrier R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((elimInrLaurentPoly p m k).comp C) (aevalId p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : LaurentPolyCarrier R ι κ m) *
        aevalEqLaurentPoly p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, wittVectorEqCoeff_11, aevalEqLaurentPoly, Pt.map, WittVector.map_coeff,
    aevalIdEqZero, aevalIdEqZero]
  split_ifs with hj
  · rw [RingHom.comp_apply, addEqLaurentPoly_2, laurentPolyEq_2, map_mul, map_pow, map_pow]
    rfl
  · simp
end Points
section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]
omit [Fact p.Prime] [Fintype κ] in
/-- 化简后证明和式恒等式。 -/
private theorem algebraMapEq_232 (k : κ) (r : K) :
    elimInrLaurentPoly p m k (algebraMap K (psIdl (psIdl R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (LaurentPolyCarrier R ι κ m) r := by
  simp [addEqLaurentPoly_2, laurentPolyEq,
    LaurentPolynomial.algebraMap_apply]
/-- 逐点验证elimInrLaurentPoly恒等式。 -/
private theorem filterEqZMod [CharP (LaurentPolyCarrier R ι κ m) p] (Q : MatCoeffCarrier K (m + 1) ι)
    (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    elimInrLaurentPoly p m k (filter3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q) =
      ev K _ (fun l => zMod_75 p m x ν k l + (a l : WittVector p _) * wittVector_91 p m R ι k)
        Q := by
  rw [filter3, sfE _ (algebraMapEq_232 k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : LaurentPolyCarrier R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : LaurentPolyCarrier R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hrestA : ∑ k' ∈ Finset.univ.erase k, WittVector.map (elimInrLaurentPoly p m k)
      (WittVector.map C (matrixWittVector_6 p m a k ν l k') *
        aevalId p (fun _ : κ => m + 1) (psIdl R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (valuationSubringAux_18 m R ι κ) (ν l k') *
        aevalEqLaurentPoly_2 p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hNeA := Finset.ne_of_mem_erase hk'
    simp only [matrixWittVector_6, hNeA, ↓reduceIte, map_mul, wittVectorEq_41, valuationSubringEq_18,
      wittVectorEq_117]
  have hk : WittVector.map (elimInrLaurentPoly p m k) (WittVector.map C (matrixWittVector_6 p m a k ν l k) *
      aevalId p (fun _ : κ => m + 1) (psIdl R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : LaurentPolyCarrier R ι κ m) * aevalEqLaurentPoly p m R ι κ l) *
        wittVector_91 p m R ι k := by
    simp only [matrixWittVector_6, ↓reduceIte, map_mul, map_add, map_natCast, wittVectorEq_41,
      wittVectorEq_120, wittVectorEq_117]
  simp only [Pt.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hrestA, hk, wittVectorEq_41,
    wittVectorEq_41, RingHom.comp_assoc, valuationSubringEq_18, zMod_75, wittVector_91]
  linear_combination (aevalEqLaurentPoly p m R ι κ l * aevalEqLaurentPoly_2 p m R ι κ k) * hBA
end Expansion
section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]
variable (p m K) in
/-- 逐点定义evalAeval_3。 -/
private def evalAeval_3 (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    psIdl (psIdl K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* LaurentPolyCarrier R ι κ m :=
  eval₂Hom (aeval fun v : inrE (fun _ : ι => m + 1) => (zMod_75 p m x ν k v.1.1).coeff v.1.2 :
      psIdl K (fun _ : ι => m + 1) →ₐ[K] LaurentPolyCarrier R ι κ m).toRingHom
    fun v => (wittVector_91 p m R ι k).coeff v.1.2
omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
/-- 化简后证明algebraMap恒等式。 -/
private theorem algebraMapEqLaurentPoly (r : K) :
    algebraMap K (LaurentPolyCarrier R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]
/-- 化简后证明evalAeval_3恒等式。 -/
private theorem evalAevalEqAlgebraMap (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : evalAeval_3 p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [evalAeval_3, MvPolynomial.algebraMap_eq]
/-- 逐点验证和式恒等式。 -/
private theorem evalAevalEqWittVector [CharP (LaurentPolyCarrier R ι κ m) p] (Q : MatCoeffCarrier K (m + 1) ι)
    (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    evalAeval_3 p m K x ν k (filter3 p m (aevalId p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (zMod_75 p m x ν k l) +
        (a l : WittVector p _) * wittVector_91 p m R ι k) Q := by
  rw [filter3, sfE _ (evalAevalEqAlgebraMap x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (evalAeval_3 p m K x ν k)
      (WittVector.map C (aevalId p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (zMod_75 p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, aevalIdEqZero, wittVectorEqCoeff_7]
    split_ifs with hj
    · simp [evalAeval_3]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (evalAeval_3 p m K x ν k)
      (aevalId p (fun _ : Unit => m + 1) (psIdl K fun _ : ι => m + 1) u) = wittVector_91 p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, aevalIdEqZero]
    split_ifs with hj
    · simp [evalAeval_3]
    · rw [wittVector_91, wittVectorEqCoeff_11, aevalEqLaurentPoly_2, aevalIdEqZero]
      simp [hj]
  simp only [Pt.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]
/-- 改写后证明属于WittVector.map。 -/
private theorem zModMemWittVector (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    zMod_75 p m x ν k l ∈ (WittVector.map (p := p) (subringAux_171 R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (valuationSubringAux_18 m R ι κ) w ∈
      (WittVector.map (p := p) (subringAux_171 R ι κ m).subtype).range := fun w =>
    powerSeriesIff_2.2 fun j => by
      rw [WittVector.map_coeff]
      exact addSubgroupMembership_17 (laurentPolyMembership_2 _)
  have hz : aevalEqLaurentPoly p m R ι κ l ∈
      (WittVector.map (p := p) (subringAux_171 R ι κ m).subtype).range :=
    powerSeriesIff_2.2 fun j => by
      rw [aevalEqLaurentPoly, Pt.map, WittVector.map_coeff, aevalIdEqZero]
      split_ifs
      · exact addSubgroupMembership_15 _
      · rw [map_zero]
        exact (subringAux_171 R ι κ m).zero_mem
  have hu : ∀ k', aevalEqLaurentPoly_2 p m R ι κ k' ∈
      (WittVector.map (p := p) (subringAux_171 R ι κ m).subtype).range := fun k' =>
    powerSeriesIff_2.2 fun j => by
      rw [aevalEqLaurentPoly_2, aevalIdEqZero]
      split_ifs
      · exact addSubgroupMembership_18 _
      · exact (subringAux_171 R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))
omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
/-- 用归纳法证明属于subringAux_171。 -/
private theorem aevalMemSubring_3 (g : inrE (fun _ : ι => m + 1) → LaurentPolyCarrier R ι κ m)
    (hg : ∀ v, g v ∈ subringAux_171 R ι κ m) (q : psIdl K fun _ : ι => m + 1) :
    aeval g q ∈ subringAux_171 R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, algebraMapEqLaurentPoly]
    exact addSubgroupMembership_17 (laurentPolyMembership_2 _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)
omit [Fintype κ] [DecidableEq κ] in
/-- 改写后证明属于addSubgroupAux_10。 -/
private theorem wittVectorMemAddSubgroup [CharP (LaurentPolyCarrier R ι κ m) p] (k : κ) (j : ℕ) :
    (wittVector_91 p m R ι k).coeff j ∈ addSubgroupAux_10 R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [wittVector_91, wittVectorEqCoeff_11]
  have h1 := powMemAddSubgroup (addSubgroupMembership_17 (ι := ι) (κ := κ) (m := m)
    (laurentPolyMembership (R := R) 1)) (p ^ j)
  have h2 : (aevalEqLaurentPoly_2 p m R ι κ k).coeff j ∈ addSubgroupAux_10 R ι κ m 0 := by
    rw [aevalEqLaurentPoly_2, aevalIdEqZero]
    split_ifs
    · exact addSubgroupMembership_18 _
    · exact (addSubgroupAux_10 R ι κ m 0).zero_mem
  simpa using boundedDegree_3 h1 h2
omit [Fact p.Prime] in
/-- 化简后证明domDeg恒等式。 -/
private theorem supportEq_18 (γ : ProjH fun _ : Unit => m + 1) :
    ((domDeg p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [domDeg, Finsupp.weight_apply, Finsupp.sum]
/-- 改写后证明属于addSubgroupAux_10。 -/
private theorem evalAevalMemAddSubgroup [CharP (LaurentPolyCarrier R ι κ m) p] (x : Pt p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : psIdl (psIdl K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, domDeg p γ () ≤ D) : evalAeval_3 p m K x ν k P ∈ addSubgroupAux_10 R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [evalAeval_3, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := aevalMemSubring_3 (K := K) _
    (fun v => powerSeriesIff_2.1 (zModMemWittVector x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := prodMemAddSubgroup_2 γ.support
    (fun v => (wittVector_91 p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => powMemAddSubgroup (wittVectorMemAddSubgroup k v.1.2) (γ v))
  rw [← supportEq_18] at h2
  have h3 := boundedDegree_3 h1 h2
  rw [zero_add] at h3
  exact boundedDegree (by exact_mod_cast hP γ hγ) h3
end Universal
end PrimeCharPCond_43
open PrimeCharPCond_43 in
/-- 用反证法证明PrimeCharPCond_43。 -/
theorem subsingletonOrNontrivialAbsurd : PrimeCharPCond_43 := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (LaurentPolyCarrier R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : elimInrLaurentPoly p m k (filter3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q) ∈
      addSubgroupAux_10 R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := evalId5L (K := K) (n := m)
      (z := fun l => zMod_75 p m x ν k l + (a l : WittVector p _) * wittVector_91 p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (zMod_75 p m x ν k l) +
        (a l : WittVector p _) * wittVector_91 p m R ι k)
      (fun _ _ hj => (wittVectorEqCoeff_15 hj).symm) Q
    rw [filterEqZMod, e, ← evalAevalEqWittVector]
    exact evalAevalMemAddSubgroup x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have hcoefA : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((elimInrLaurentPoly p m k
      (filter3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [coeffEqLaurentPoly] at hcoefA
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (domDeg p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := hcoefA ((domDeg p I k : ℤ) -
    (Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由hxFilter推出该结论。 -/
theorem hxFilter_2 : ArithFixedDegreeCond_2 :=
  hfinCompHspanMap hxFilter subsingletonOrNontrivialAbsurd injectiveCard existsDualMapEqBotOfNotMem hmonoWittVector
end Arithmetic.FixedDegree
end

/- P.M65102 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.elim2 WVD
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Fintype (card)
/-- 改写后证明M.det.totalDegree的上界。 -/
private lemma detLeMul_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodA : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]
/-- 改写后证明pderiv的上界。 -/
private lemma pderivLeTotalDegree_2 {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))
/-- 由totalDegree推出map的上界。 -/
private lemma algebraMapLeTotalDegree {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)
/-- 由mvPolyAux_85推出mvPolyAux_85的上界。 -/
private lemma mvPolyAux_655 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n d : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (mvPolyAux_85 (p := p) f).totalDegree ≤ n * d := by
  unfold mvPolyAux_85
  exact (algebraMapLeTotalDegree _ _).trans
    (detLeMul_2 _ _ fun i j => (pderivLeTotalDegree_2 _ _).trans (hf i))
/-- 化简后证明mvPolyWittVector_7的上界。 -/
private lemma totalDegreeLePow_3 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n δ : ℕ}
    (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ) (i : Fin n) : (mvPolyWittVector_7 e ρ i).totalDegree ≤
        2 ^ δ := by
  unfold mvPolyWittVector_7
  rcases e.symm i with s | k
  · simp only [Sum.elim_inl, totalDegree_X]
    exact Nat.one_le_two_pow
  · simp only [Sum.elim_inr]
    exact (totalDegree_rename_le _ _).trans (hρ k)
/-- 改写后证明mvPolyWittVector_11至多为一。 -/
private lemma totalDegreeUnfold {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) (i : Fin n) :
    (mvPolyWittVector_11 (p := p) (K := K) hn a i).totalDegree ≤ 1 := by
  unfold mvPolyWittVector_11
  split_ifs
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
/-- 定义mvPolyWittVector_14的取值规则。 -/
private noncomputable def mvPolyWittVector_14 {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n B : ℕ}
    (hn : 0 < n) (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K)
  | none => mvPolyWittVector_7 e ρ
  | some a => mvPolyWittVector_11 hn fun i => (a i : ℕ) + 1
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addBound_310 {n g l y : ℕ} (hn : 0 < n) (hg : n ≤ g) (uniformPoints_2 : y + 4 ≤ l) :
    n * (l + 10 * g + 10 + 1) ≤ (l + g * (10 * g + 15 + y)) + (n - 1) * (l - y - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, l = t + y + 4 := ⟨l - y - 4, by omega⟩
  subst ht
  rw [show t + y + 4 - y - 4 = t by omega]
  nlinarith
/-- 逐点验证该结论。 -/
theorem hTsubCUniformPoints : NcardCondCardCondCond := by
  intro hTsubC hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y B hν hg hρ hp hB uniformPoints_2 hy
  set n := card (σ ⊕ ν) with denAux_13
  set e := Fintype.equivFin (σ ⊕ ν)
  have hn : 0 < n := by
    rw [denAux_13, Fintype.card_sum]
    omega
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  let sys : Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K) :=
    mvPolyWittVector_14 hn e ρ
  have hEval6 : ∀ o i, (sys o i).totalDegree ≤ 2 ^ δ := by
    rintro (_ | a) i
    · exact totalDegreeLePow_3 e ρ hρ i
    · exact (totalDegreeUnfold (p := p) (K := K) hn (fun i => (a i : ℕ) + 1) i).trans
        Nat.one_le_two_pow
  choose η hη using fun o => hinv p K n (2 ^ l) (2 ^ δ) (sys o) (hEval6 o)
  have hΔ : ∀ o, (mvPolyAux_85 (p := p) (sys o)).totalDegree ≤ n * 2 ^ δ :=
    fun o => mvPolyAux_655 _ (hEval6 o)
  have hAddLeFoldl := powBoundAux_349 g δ l y n B hg hB (by nlinarith)
  have hcardJ : Fintype.card (Option (Fin n → Fin B)) = B ^ n + 1 := by
    simp [Fintype.card_option]
  obtain ⟨q, hq0Aux, hc, ht, hw, hbasisAux_3, hk⟩ := natAbsLtPow p K hTsubC n l y g (2 ^ δ)
    (Option (Fin n → Fin B)) (fun o => mvPolyAux_85 (p := p) (sys o)) η
    (fun o v => (hη o).1 v) hΔ hn hg hp (by rw [hcardJ]; exact hAddLeFoldl)
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨supportRename p K e (2 ^ l) D q, ⟨neZeroIffMvPoly p K _ _ e _ _ q ht' hq0Aux,
    elimInrFinsupp p K _ _ e _ _ q hc ht',
    aevalEqCard p K σ ν ρ l y _ _ e (η none) (hη none).2 q ht' hw (hk none), ?_⟩,
    ?_, ?_⟩
  · exact hchartNatAbs p K ⟨Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_5 p K Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_6 p K (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree,
      Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeCharP_4 p K (Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.primeAux_4 p) Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.rangeNatDegree⟩
      _ e l g _ _ _ q hg (by omega)
      (le_trans hg (by rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
      hc ht' hw hbasisAux_3
  · exact coeffCard p K σ ν ρ g δ l y e (η none) (hη none).2
      (fun v => (hη none).1 v) hg hρ q hc hw (hk none)
  · intro a ha
    have hpos : ∀ i, 0 < a (e.symm i) := fun i => (ha _).1
    let a' : Fin n → Fin B := fun i => ⟨a (e.symm i) - 1, by have := ha (e.symm i); omega⟩
    have ha' : (fun i => ((a' i : ℕ) + 1)) = a ∘ e.symm := by
      funext i
      simp only [a', Function.comp_apply]
      have := hpos i
      omega
    have hSysEq : sys (some a') = mvPolyWittVector_11 hn (a ∘ e.symm) := by
      simp only [sys, mvPolyWittVector_14]
      rw [ha']
    have hp2 : 2 ^ l < p := by have := Nat.one_le_two_pow (n := l); omega
    have ha0 : (a (e.symm ⟨0, hn⟩) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hdvd
      have h1 := (ha (e.symm ⟨0, hn⟩)).1
      have h2 := (ha (e.symm ⟨0, hn⟩)).2
      have := Nat.le_of_dvd h1 hdvd
      omega
    intro I hI
    have key := coeffFilter p K (σ ⊕ ν) hn e (2 ^ l) D
      (W * p ^ 2 ^ l) (l - y - 4) a ha0 (η (some a'))
      (by intro A _ _ x v; have := (hη (some a')).2 A x v; rwa [hSysEq] at this) q hc ht' hw
      (by
        intro b hb
        have := hk (some a') b
        rw [hSysEq] at this
        refine this ?_
        obtain ⟨i, hi⟩ := hb
        refine ⟨i, ?_⟩
        have : (l - y - 4) * p ^ 2 ^ l + (y + 4) * p ^ 2 ^ l = l * p ^ 2 ^ l := by
          rw [← add_mul]; congr 1; omega
        omega) I hI
    have hnum := addBound_310 hn hg uniformPoints_2
    have h2 := Nat.mul_le_mul_right (p ^ 2 ^ l) hnum
    calc domDeg p I () ≤ n * ((D + 1) * p ^ 2 ^ l) - (n - 1) * ((l - y - 4) * p ^ 2 ^ l) := by omega
      _ ≤ (l + g * (10 * g + 15 + y)) * p ^ 2 ^ l := by
        rw [← mul_assoc, ← mul_assoc, Nat.sub_le_iff_le_add]
        rw [add_mul] at h2
        simpa [hD, mul_comm, mul_assoc, mul_left_comm] using h2
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP
namespace PhaseSurjectiveSurjectivePhaseData
variable {K S σ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 逐点定义mvPolyAux_97。 -/
private def mvPolyAux_97 (Φ : ℤ → Submodule K S) (ω : σ → ℤ) (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) : WVD.MulSubgroups (MvPolynomial σ S) where
  F d :=
    { carrier := {f | ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d)}
    , add_mem' := fun {a b} ha hb I => by
        have e : (a + b).coeff I = a.coeff I + b.coeff I := by simp
        rw [e]
        exact add_mem (ha I) (hb I)
      zero_mem' := fun I => by simp
      neg_mem' := fun ha I => by rw [coeff_neg]; exact neg_mem (ha I) }
  one I := by
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  mul {x y a b} ha hb I := by
    classical
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' : q.1 + q.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have h := hmul _ _ (Submodule.mul_mem_mul (ha q.1) (hb q.2))
    rw [← hq', map_add]
    convert h using 2
    ring
/-- 由定义得属于mvPolyAux_97。 -/
private theorem mvPolyIffCoeff_3 {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {d : ℤ} {f : MvPolynomial σ S} :
    f ∈ (mvPolyAux_97 Φ ω h1 hmul).F d ↔ ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d) :=
  Iff.rfl
/-- 由线性关系推出Monotone。 -/
private theorem monotoneMvPoly_8 {Φ : ℤ → Submodule K S} (hΦ : Monotone Φ) (ω : σ → ℤ)
    (h1 : (1 : S) ∈ Φ 0) (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) :
    Monotone (mvPolyAux_97 Φ ω h1 hmul).F := fun d e hde f hf I =>
  hΦ (by linarith) (mvPolyIffCoeff_3.mp hf I)
/-- 用归纳法证明属于Ψ.F。 -/
private theorem prodMemSum_4 {R ι : Type} [CommRing R] (Ψ : WVD.MulSubgroups R) (t : Finset ι) (f : ι → R)
    (d : ι → ℤ) (h : ∀ i ∈ t, f i ∈ Ψ.F (d i)) : ∏ i ∈ t, f i ∈ Ψ.F (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
/-- 整理多项式得CoeffCond_6的等价刻画。 -/
private theorem arithmeticIffCoeff {p : ℕ} {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {m : ℕ} {γ : ℤ} {a : WittVector p (MvPolynomial σ S)} :
    Arithmetic.submoduleMatrix.elim2.CoeffCond_6 p (mvPolyAux_97 Φ ω h1 hmul) 2 (-γ) m a ↔
      ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j)) := by
  refine forall₂_congr fun j _ => ?_
  rw [mvPolyIffCoeff_3]
  refine forall_congr' fun I => ?_
  rw [show Finsupp.weight ω I + (-γ + ((2 : ℕ) : ℤ) * j) * (p : ℤ) ^ j
      = Finsupp.weight ω I - p ^ j * (γ - 2 * j) by push_cast; ring]
end PhaseSurjectiveSurjectivePhaseData
open PhaseSurjectiveSurjectivePhaseData in
/-- 整理多项式得该结论。 -/
theorem mvPolyAux_50 : PhaseSurjectiveSurjectivePhaseData := by
  intro p _ m K S κ _ _ _ _ Φ ω hΦ h1 hmul N
  rcases subsingleton_or_nontrivial S with hS | hS
  · have hallAux : ∀ (x : S) d, x ∈ Φ d := fun x d => by
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    exact ⟨fun _ _ _ _ _ => ⟨fun _ _ _ => hallAux _ _, fun _ _ _ => hallAux _ _⟩,
      fun _ _ _ _ _ _ => fun _ _ _ => hallAux _ _, fun _ _ _ _ _ _ => hallAux _ _⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set mvPolyAux_1063 := mvPolyAux_97 Φ ω h1 hmul
  obtain ⟨Ψ, -, hΨ⟩ := (Arithmetic.submoduleMatrix.elim2.primeArith p (psIdl S fun _ : κ => m + 1) mvPolyAux_1063 2 m
    (monotoneMvPoly_8 hΦ ω h1 hmul)).1
  have hN : ∀ γ a, N γ a ↔ a ∈ Ψ.F (-γ) := fun γ a => by
    rw [hΨ, arithmeticIffCoeff]
  refine ⟨fun γ a b ha hb => ⟨?_, ?_⟩, fun γ γ' a b ha hb => ?_, fun ι γ η hη I' I => ?_⟩
  · rw [hN] at ha hb ⊢
    exact add_mem ha hb
  · rw [hN] at ha ⊢
    exact neg_mem ha
  · rw [hN] at ha hb ⊢
    rw [neg_add]
    exact Ψ.mul ha hb
  · have hmem : ∀ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v ∈
        mvPolyAux_1063.F (I' v * -((p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2))) := by
      intro v _
      refine mvPolyAux_1063.pow ?_ _
      rw [mvPolyIffCoeff_3]
      intro J
      have := hη v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2) J
      convert this using 2
      ring
    have h := mvPolyIffCoeff_3.mp (prodMemSum_4 mvPolyAux_1063 I'.support _ _ hmem) I
    have e : ev K (fun _ : ι => m + 1) η (monomial I' (1 : K))
        = ∏ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v := by
      simp [ev, aeval_monomial, Finsupp.prod]
    rw [e]
    convert h using 2
    rw [sub_eq_add_neg]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nsmul_eq_mul]
    ring
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial
variable {K : Type} [Field K]
/-- 逐点定义mvPolyAux_300。 -/
private abbrev mvPolyAux_300 {σ : Type} (a : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun l => C (a l) + X l
/-- 以求和定义polynomialAux_60。 -/
private def polynomialAux_60 {n : ℕ} (β : Fin n →₀ ℕ) (q : Polynomial (MvPolynomial (Fin n) K)) :
    Polynomial K :=
  ∑ j ∈ q.support, Polynomial.monomial j ((q.coeff j).coeff β)
/-- 改写后证明系数恒等式。 -/
private theorem polynomialEqCoeff_6 {n : ℕ} (β : Fin n →₀ ℕ)
    (q : Polynomial (MvPolynomial (Fin n) K)) (j : ℕ) :
    (polynomialAux_60 β q).coeff j = (q.coeff j).coeff β := by
  classical
  simp only [polynomialAux_60, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at h
    rw [h]
    rfl
/-- 用外延性验证和式恒等式。 -/
private theorem polynomialEq_76 {n : ℕ} (β : Fin n →₀ ℕ)
    (p q : Polynomial (MvPolynomial (Fin n) K)) :
    polynomialAux_60 β (p + q) = polynomialAux_60 β p + polynomialAux_60 β q := by
  ext j
  simp [polynomialEqCoeff_6]
/-- 用外延性验证polynomialAux_60恒等式。 -/
private theorem polynomialEq_95 {n : ℕ} (β : Fin n →₀ ℕ) (j : ℕ) (r : MvPolynomial (Fin n) K) :
    polynomialAux_60 β (Polynomial.monomial j r) = Polynomial.monomial j (r.coeff β) := by
  ext k
  rw [polynomialEqCoeff_6, Polynomial.coeff_monomial, Polynomial.coeff_monomial, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp
/-- 用归纳法证明polynomialAux_60恒等式。 -/
private theorem polynomialEq_89 {n : ℕ} (β : Fin n →₀ ℕ) (c : K)
    (q : Polynomial (MvPolynomial (Fin n) K)) :
    polynomialAux_60 β (Polynomial.taylor (C c) q) = Polynomial.taylor c (polynomialAux_60 β q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, polynomialEq_76, polynomialEq_76, hp, hq, map_add]
  | monomial j r =>
    rw [polynomialEq_95, Polynomial.taylor_monomial, Polynomial.taylor_monomial]
    ext k
    have hpowA : (Polynomial.X + Polynomial.C (C c) : Polynomial (MvPolynomial (Fin n) K)) ^ j =
        ((Polynomial.X + Polynomial.C c) ^ j).map (C : K →+* MvPolynomial (Fin n) K) := by
      simp [Polynomial.map_pow]
    rw [polynomialEqCoeff_6, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hpowA,
      Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
/-- 用归纳法证明和式恒等式。 -/
private theorem polynomialEq_50 {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (c : K)
    (a : Fin n → K) :
    finSuccEquiv K n (mvPolyAux_300 (Fin.cons c a : Fin (n + 1) → K) f) =
      Polynomial.taylor (C c) ((finSuccEquiv K n f).map (mvPolyAux_300 a).toRingHom) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply, Polynomial.taylor_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.taylor_mul, hp]
    refine congrArg (HMul.hMul _) ?_
    induction i using Fin.cases with
    | zero => simp [Polynomial.taylor_X, add_comm, finSuccEquiv_apply]
    | succ j => simp [Polynomial.taylor_C, finSuccEquiv_apply]
/-- 改写后证明Finsupp.cons恒等式。 -/
private theorem finsuppEqDegree {n : ℕ} (k : ℕ) (β : Fin n →₀ ℕ) :
    (Finsupp.cons k β).degree = k + β.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp
/-- 用归纳法证明两项为零。 -/
private theorem fEqZero_23 (A : Finset K) (n : ℕ) : ∀ (d t : ℕ) (f : MvPolynomial (Fin n) K),
    f.totalDegree ≤ d → n * d < A.card * t →
    (∀ a : Fin n → K, (∀ l, a l ∈ A) → ∀ b ∈ (mvPolyAux_300 a f).support, t ≤ b.degree) → f = 0 := by
  induction n with
  | zero =>
    intro d t f _ hdt hordAux
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h] at hdt
      · exact h
    by_contra hf
    have hx : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [eq_C_of_isEmpty f, h0, map_zero]
    have h0 : (0 : Fin 0 →₀ ℕ) ∈ (mvPolyAux_300 (fun l => l.elim0) f).support := by
      rw [eq_C_of_isEmpty f]
      simpa [mvPolyAux_300] using hx
    have := hordAux (fun l => l.elim0) (fun l => l.elim0) 0 h0
    simp at this
    omega
  | succ n ih =>
    intro d t f hdegAux hdt hordAux
    by_contra hf
    set P := finSuccEquiv K n f with hPdef
    have hP : P ≠ 0 := fun h => hf ((finSuccEquiv K n).injective (by rw [map_zero]; exact h))
    set e := P.natDegree with he
    have hg : P.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hgeAux : (P.coeff e).totalDegree + e ≤ f.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le f e hg
    have hToRealEqENNReal : 0 < A.card := by
      rcases Nat.eq_zero_or_pos A.card with h | h
      · simp [h] at hdt
      · exact h
    set q := e / A.card with hq
    apply hg
    refine ih (d - e) (t - q) (P.coeff e) (by omega) ?_ ?_
    · have h1 : A.card * q ≤ e := Nat.mul_div_le e A.card
      have h2 : n * (d - e) ≤ n * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : A.card * (t - q) = A.card * t - A.card * q := mul_tsub _ _ _
      have h4 : (n + 1) * d = n * d + d := by ring
      omega
    · intro a ha β hβ
      by_contra hlt
      rw [not_le] at hlt
      set s := β.degree with hs
      set Q := P.map (mvPolyAux_300 a).toRingHom with hQ
      set h := polynomialAux_60 β Q with hh
      have hcoeff : ∀ j, h.coeff j = (mvPolyAux_300 a (P.coeff j)).coeff β := by
        intro j
        rw [hh, polynomialEqCoeff_6, hQ, Polynomial.coeff_map]
        rfl
      have hNeA : h ≠ 0 := by
        intro h0
        have := hcoeff e
        rw [h0, Polynomial.coeff_zero] at this
        exact (mem_support_iff.mp hβ) this.symm
      have coeffAux_54 : h.natDegree ≤ e := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), map_zero]
        rfl
      have hmult : ∀ c ∈ A, t - s ≤ h.rootMultiplicity c := by
        intro c hc
        rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
        refine Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero _ _).not.mpr hNeA) ?_
        intro k hk
        rw [hh, ← polynomialEq_89, polynomialEqCoeff_6, hQ, ← polynomialEq_50,
          finSuccEquiv_coeff_coeff]
        by_contra hk0Aux
        have hptAux : ∀ l, (Fin.cons c a : Fin (n + 1) → K) l ∈ A := by
          intro l
          induction l using Fin.cases with
          | zero => simpa using hc
          | succ j => simpa using ha j
        have := hordAux _ hptAux (Finsupp.cons k β) (mem_support_iff.mpr hk0Aux)
        rw [finsuppEqDegree] at this
        omega
      have hroots : (t - s) • A.val ≤ h.roots := by
        classical
        rw [Multiset.le_iff_count]
        intro c
        rw [Multiset.count_nsmul, Polynomial.count_roots]
        by_cases hc : c ∈ A
        · rw [Multiset.count_eq_one_of_mem A.nodup hc, mul_one]
          exact hmult c hc
        · rw [Multiset.count_eq_zero.mpr hc, mul_zero]
          exact Nat.zero_le _
      have hcard := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' h)
      rw [Multiset.card_nsmul, Finset.card_val] at hcard
      have hle : t - s ≤ q := (Nat.le_div_iff_mul_le hToRealEqENNReal).mpr (by omega)
      omega
/-- 逐点验证该结论。 -/
theorem equivFinKey : MvPolyTotalDegreeCond_15 := by
  intro K ι _ _ A d t f hdegAux hdt hordAux
  classical
  let σ := Fintype.equivFin ι
  have key := fEqZero_23 A (Fintype.card ι) d t (rename σ f)
    ((totalDegree_rename_le _ _).trans hdegAux) hdt ?_
  · exact rename_injective σ σ.injective (by rw [key, map_zero])
  · intro a ha b hb
    have hshift : mvPolyAux_300 a (rename σ f) = rename σ (mvPolyAux_300 (fun l => a (σ l)) f) := by
      simp only [mvPolyAux_300, aeval_rename]
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun g => aeval g f) (funext fun l => by simp [rename_X])
    rw [hshift, support_rename_of_injective σ.injective] at hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [Finsupp.degree_mapDomain]
    exact hordAux _ (fun l => ha _) b' hb'
end Arithmetic.FixedDegree
end
end
