import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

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

/- P.M19226 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
namespace APF.PPM.WCP.VarPderivC
open Polynomial
section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
/-- 组合各分量定义inrBd。 -/
def inrBd (W : Submodule A M) : Submodule A M :=
  { carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
    zero_mem' := ⟨1, one_ne_zero, by simp⟩, add_mem' := by
      rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
      refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
      have : (a * b) • (x + y) = b • a • x + a • b • y := by
        rw [smul_add, smul_smul, smul_smul, mul_comm b a]
      rw [this]
      exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
    smul_mem' := by
      rintro c x ⟨a, ha, hx⟩
      exact ⟨a, ha, by rw [smul_comm]; exact W.smul_mem _ hx⟩ }
/-- 化简后证明inrBd的上界。 -/
theorem iLeInrBound (W : Submodule A M) : W ≤ inrBd W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
/-- 由hb推出属于inrBd。 -/
theorem xMemInrBound {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ inrBd W) : x ∈ inrBd W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩
/-- 用归纳法证明所需的m存在。 -/
theorem inrBoundMembership {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  induction n with
  | zero => exact absurd linearIndependent_empty_type h
  | succ n ih =>
    by_cases hn : LinearIndependent A fun i : Fin n => v i
    · refine ⟨n, n.lt_succ_self, ?_⟩
      by_contra hvAux
      refine h ?_
      have hs : (fun i : Fin (n + 1) => v i) = Fin.snoc (fun i : Fin n => v i) (v n) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [hs]
      refine hn.finSnoc' _ _ fun c x hx hc => ?_
      by_contra hc0
      refine hvAux ⟨c, hc0, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ hx
    · obtain ⟨m, hm, hvAux⟩ := ih hn
      exact ⟨m, hm.trans n.lt_succ_self, hvAux⟩
/-- 用归纳法证明属于inrBd。 -/
theorem powMemInrBound (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ inrBd (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x) with hW
  have hle : ∀ i ≤ m, T^[i] x ∈ inrBd W := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact iLeInrBound W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact hm
  have hspanA : ∀ z ∈ W, T z ∈ inrBd W := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have := hle (i + 1) i.2
      rwa [Function.iterate_succ_apply'] at this
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact (inrBd W).add_mem hy hz
    | smul a z hz' hz =>
      obtain ⟨b, hb⟩ := hT a
      rw [hb]
      exact (inrBd W).add_mem ((inrBd W).smul_mem _ hz) ((inrBd W).smul_mem _ (iLeInrBound W hz'))
  have hsatAux : ∀ z ∈ inrBd W, T z ∈ inrBd W := fun z hz => by
    obtain ⟨a, ha, hHouseEqBy⟩ := id hz
    obtain ⟨b, hb⟩ := hT a
    have h1 := hspanA _ hHouseEqBy
    rw [hb] at h1
    exact xMemInrBound ha ((Submodule.add_mem_iff_left _ ((inrBd W).smul_mem b hz)).1 h1)
  induction k with
  | zero => exact hle 0 m.zero_le
  | succ k ih => rw [Function.iterate_succ_apply']; exact hsatAux _ ih
/-- 改写后证明大小关系。 -/
theorem nLeM {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ inrBd (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg i
    have := hw (fun i => g i * a i) (by simpa [mul_smul] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (ha i)
  have h1 := linearIndependent_le_span_aux' _ hli (Set.range v) (by rintro _ ⟨i, rfl⟩; exact haw i)
  have h2 := Fintype.card_range_le v
  simp only [Fintype.card_fin] at h1 h2
  exact h1.trans (by convert h2)
end saturation
section polynomial
variable {A : Type*} [CommRing A]
/-- 汇集mul、const等数据。 -/
structure ConstSaturation (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c
variable {T : A[X] →+ A[X]}
/-- 改写后证明所需的b存在。 -/
theorem ConstSaturation.smul (h : ConstSaturation T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩
/-- 用归纳法证明幂的上界。 -/
theorem ConstSaturation.natDegreeLeK (h : ConstSaturation T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.const 1
    rw [pow_zero, ← C_1, hb, natDegree_C]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.var
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans k.le_succ)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := A)
      omega
/-- 改写后证明natDegree的上界。 -/
theorem ConstSaturation.minpolyBd (h : ConstSaturation T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← smul_eq_C_mul, hb]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((h.natDegreeLeK k).trans hk')
  · exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le k).trans hk')
/-- 用归纳法证明幂的上界。 -/
theorem ConstSaturation.natDegreeBound_6 (h : ConstSaturation T) (f : A[X]) (i : ℕ) : (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.minpolyBd _).trans ih
/-- 改写后证明和式恒等式。 -/
theorem sumEqMonomial {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hvAux i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]
/-- 改写后证明所需的g存在。 -/
theorem matrixEqSum_11 {d : ℕ} {v : Fin (d + 1) → A[X]} (hvAux : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A, C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  rw [sumEqMonomial hvAux, ← hM]
  have h (k : Fin (d + 1)) : Matrix.vecMul (M.adjugate 0) M k = if 0 = k then M.det else 0 := by
    have := congrFun (congrFun (Matrix.adjugate_mul M) 0) k
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  simp only [h]
  rw [Fin.sum_univ_succ]
  simp [(Fin.succ_ne_zero _).symm]
variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]
/-- 用归纳法证明LinearIndependent。 -/
theorem linearIndependentGtDerivative {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
  have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
  have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
  simp only [finsetSum_coeff, Polynomial.coeff_smul, coeff_zero, coeff_iterate_derivative] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Nat.sub_add_cancel hi, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact h
    · rw [CharP.cast_eq_zero_iff A p] at h
      have hd := h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
      exact absurd (((Fact.out : p.Prime).dvd_factorial).1 hd) (not_le.2 hp)
    · exact absurd h (mt leadingCoeff_eq_zero.1 hf)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [ih j hj, zero_smul]
    · have hj' : (i : ℕ) < j := hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]
  · simp
/-- 用反证法证明LinearIndependent。 -/
theorem ConstSaturation.linearIndependentGtPow (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra hDepPos_3
  obtain ⟨m, hm, hvAux⟩ := inrBoundMembership (fun i => T^[i] f) hDepPos_3
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (nLeM (v := fun i : Fin m => T^[i] f) (linearIndependentGtDerivative hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact powMemInrBound T h.smul hvAux _
/-- 逐点验证系数非零。 -/
theorem ConstSaturation.matNeZero4 (h : ConstSaturation T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, hGLeM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1 (h.linearIndependentGtPow hT hf hp) g ?_))
  rw [sumEqMonomial fun i => h.natDegreeBound_6 f i, hGLeM]
  simp
end polynomial
end APF.PPM.WCP.VarPderivC
end

/- P.M21827 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}
/-- 用外延性验证Function.Injective。 -/
theorem inj8 (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) : Function.Injective (up f e) := by
  intro a b h
  ext v
  have := DFunLike.congr_fun h (f v)
  rw [mul229 hf, mul229 hf] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v)) this
variable {K : Type} [CommRing K]
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M95557 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
section
variable {I : Type*} {𝒰 : Ultrafilter I} {f g : I → ℝ}
end
/-- 由hn推出所需的m存在。 -/
private theorem exFilter7 {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) : ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := by
  refine ⟨fun i => ⨆ (n : ℕ) (_ : ∀ k < n, p k i), (n : ℕ∞), fun n => ?_, fun i n hn => ?_⟩
  · have hallAux : ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ Set.Iio n, p k i :=
      (eventually_all_finite (Set.finite_Iio n)).2 fun k _ => hp k
    exact hallAux.mono fun i hi => le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∀ k < n, p k i) => (n : ℕ∞)) n hi le_rfl
  · obtain ⟨n', hn'⟩ := lt_iSup_iff.1 hn
    obtain ⟨hp', hlt⟩ := lt_iSup_iff.1 hn'
    exact hp' n (Nat.cast_lt.1 hlt)
/-- 由整数约束推出所需的m存在。 -/
private theorem tendstoBound_27 {I : Type*} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (p : ℕ → I → Prop) (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) :
    ∃ m : I → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter I), ∀ n ≤ m i, p n i := by
  obtain ⟨s, hs, hempty⟩ := hc
  obtain ⟨m, hm, hmp⟩ := exFilter7 𝒰 (fun n i => p n i ∧ i ∈ s n) fun n => (hp n).and (hs n)
  have hfin : ∀ i, m i ≠ ⊤ := fun i htop => by
    have hi : i ∈ ⋂ n, s n := Set.mem_iInter.2 fun n => (hmp i n (htop ▸ ENat.natCast_lt_top n)).2
    rw [hempty] at hi
    exact hi
  lift m to I → ℕ using hfin
  refine ⟨fun i => m i - 1, tendsto_atTop.2 fun n => (hm (n + 1)).mono fun i hi => ?_,
    (hm 1).mono fun i hi n hn => (hmp i n ?_).1⟩
  · have : n + 1 ≤ m i := Nat.cast_le.1 hi
    omega
  · have : 1 ≤ m i := Nat.cast_le.1 hi
    have : n ≤ m i - 1 := hn
    exact Nat.cast_lt.2 (by omega)
/-- 由tendstoBound_27推出所需的m存在。 -/
theorem tendstoBd2 (𝒰 : Ultrafilter ℕ) (h : (𝒰 : Filter ℕ) ≤ atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter ℕ), p n i) :
    ∃ m : ℕ → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter ℕ), ∀ n ≤ m i, p n i := by
  refine tendstoBound_27 𝒰 ⟨fun n => Set.Ici n, fun n => h (eventually_ge_atTop n), ?_⟩ p hp
  refine Set.eq_empty_of_forall_notMem fun i hi => ?_
  exact Nat.not_succ_le_self i (Set.mem_iInter.1 hi (i + 1))
end APF
end
end

/- P.M62246 -/
/- 研究超积中的度量与代数运算。 -/
section
open Filter Topology
noncomputable section
namespace APF.LatInfComm
open RLat
universe u
variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CRL (L i)]
variable {𝒰 L}
/-- 由squeeze_zero推出SuccH。 -/
theorem SuccH.lam2 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, rkDist (a i) (b i) ≤ f i) :
    SuccH 𝒰 L a b := squeeze_zero (fun _ => valNonneg8 ..) h hf
/-- 由lam2推出SuccH。 -/
theorem SuccH.symm {a b : ∀ i, L i} (h : SuccH 𝒰 L a b) : SuccH 𝒰 L b a := .lam2 h fun _ => (supInfCommEq ..).le
/-- 化简后证明SuccH。 -/
theorem SuccH.trans {a b c : ∀ i, L i} (h : SuccH 𝒰 L a b) (h' : SuccH 𝒰 L b c) : SuccH 𝒰 L a c :=
  .lam2 (by simpa using Tendsto.add h h') fun i => relBd4 _ (b i) _
/-- 改写后证明SuccH。 -/
theorem SuccH.smEqTop {a a' b b' : ∀ i, L i} (h : SuccH 𝒰 L a a') (h' : SuccH 𝒰 L b b') : SuccH 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : SuccH 𝒰 L (a ⊔ b) (a' ⊔ b) := .lam2 h fun _ => relLeAddLe2 ..
  have h₂ : SuccH 𝒰 L (b ⊔ a') (b' ⊔ a') := .lam2 h' fun _ => relLeAddLe2 ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂
/-- 改写后证明SuccH。 -/
theorem SuccH.degLeN {a a' b b' : ∀ i, L i} (h : SuccH 𝒰 L a a') (h' : SuccH 𝒰 L b b') : SuccH 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : SuccH 𝒰 L (a ⊓ b) (a' ⊓ b) := .lam2 h fun _ => relLeAddLe ..
  have h₂ : SuccH 𝒰 L (b ⊓ a') (b' ⊓ a') := .lam2 h' fun _ => relLeAddLe ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂
variable (𝒰 L)
/-- 逐点定义setoidAux_17。 -/
def setoidAux_17 : Setoid (∀ i, L i) := ⟨SuccH 𝒰 L, fun _ => .tendstoCongr (.of_forall fun _ => rfl), .symm, .trans⟩
/-- 取QuotientSetoidCarrier为Quotient (setoidAux_17 𝒰 L)。 -/
def QuotientSetoidCarrier : Type u := Quotient (setoidAux_17 𝒰 L)
variable {L}
/-- 由Quotient.mk构造mk。 -/
def QuotientSetoidCarrier.mk (a : ∀ i, L i) : QuotientSetoidCarrier 𝒰 L := Quotient.mk (setoidAux_17 𝒰 L) a
variable {𝒰}
/-- 由mk_surjective推出Function.Surjective。 -/
theorem QuotientSetoidCarrier.surjectiveAux_10 : Function.Surjective (QuotientSetoidCarrier.mk 𝒰 (L := L)) := Quotient.mk_surjective
/-- 由Quotient.eq推出mk恒等式。 -/
theorem QuotientSetoidCarrier.finsuppEqS {a b : ∀ i, L i} : QuotientSetoidCarrier.mk 𝒰 a = QuotientSetoidCarrier.mk 𝒰 b ↔ SuccH 𝒰 L a b := Quotient.eq
/-- 给出Max的实例。 -/
instance : Max (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => SuccH.smEqTop h h'⟩
/-- 给出Min的实例。 -/
instance : Min (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => SuccH.degLeN h h'⟩
/-- 由定义得并恒等式。 -/
theorem QuotientSetoidCarrier.strictEq (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 a ⊔ QuotientSetoidCarrier.mk 𝒰 b := rfl
/-- 由定义得交恒等式。 -/
theorem QuotientSetoidCarrier.strictEq_2 (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊓ b) = QuotientSetoidCarrier.mk 𝒰 a ⊓ QuotientSetoidCarrier.mk 𝒰 b := rfl
/-- 给出Lattice的实例。 -/
instance : Lattice (QuotientSetoidCarrier 𝒰 L) :=
  Lattice.mk'
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_comm a b))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_assoc a b c))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_comm a b))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_assoc a b c))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) sup_inf_self)
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) inf_sup_self)
variable (𝒰 L) in
/-- 组合各分量定义idlInc。 -/
def QuotientSetoidCarrier.idlInc : LatticeHom (∀ i, L i) (QuotientSetoidCarrier 𝒰 L) := ⟨⟨QuotientSetoidCarrier.mk 𝒰, QuotientSetoidCarrier.strictEq⟩, QuotientSetoidCarrier.strictEq_2⟩
/-- 由mono推出Monotone。 -/
theorem QuotientSetoidCarrier.monotoneAux_43 : Monotone (QuotientSetoidCarrier.mk 𝒰 (L := L)) := OrderHomClass.mono (QuotientSetoidCarrier.idlInc 𝒰 L)
/-- 由sup_eq_right.1推出mk的上界。 -/
theorem QuotientSetoidCarrier.supEqRightMonoLe {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    QuotientSetoidCarrier.mk 𝒰 a ≤ QuotientSetoidCarrier.mk 𝒰 b :=
  sup_eq_right.1 (QuotientSetoidCarrier.finsuppEqS.2 (.tendstoCongr (h.mono fun _ hi => sup_eq_right.2 hi)))
/-- 给出BoundedOrder的实例。 -/
instance : BoundedOrder (QuotientSetoidCarrier 𝒰 L) where
  top := QuotientSetoidCarrier.mk 𝒰 ⊤
  le_top := QuotientSetoidCarrier.surjectiveAux_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneAux_43 le_top
  bot := QuotientSetoidCarrier.mk 𝒰 ⊥
  bot_le := QuotientSetoidCarrier.surjectiveAux_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneAux_43 bot_le
/-- 由hm推出所需的b存在。 -/
theorem filterLeAdd_3 {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := exFilter3 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CRL.isLUBGt mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (strictMonotoneLe (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)
/-- 由hm推出所需的b存在。 -/
theorem filterBd {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := exFilter3 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CRL.isGLBGt anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (strictMonotoneLe (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le
/-- 用归纳法证明所需的a存在。 -/
theorem QuotientSetoidCarrier.monotoneEq_4 {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveAux_10 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, QuotientSetoidCarrier.strictEq, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)
/-- 用归纳法证明所需的a存在。 -/
theorem QuotientSetoidCarrier.antitoneEq {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveAux_10 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [QuotientSetoidCarrier.strictEq_2, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)
variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C)
include hC
/-- 由sub_eq_zero.1推出ultralimit恒等式。 -/
theorem SuccH.subEqZeroAbsNonposIffGt {a b : ∀ i, L i} (h : SuccH 𝒰 L a b) :
    (ultralimit 𝒰 fun i => val (a i)) = ultralimit 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendstoGt25 hC a).sub (tendstoGt25 hC b)).abs h fun _ => subBd ..
/-- 逐点定义val。 -/
def QuotientSetoidCarrier.val : QuotientSetoidCarrier 𝒰 L → ℝ := Quotient.lift (fun a => ultralimit 𝒰 fun i => APF.val (a i)) fun _ _ h => SuccH.subEqZeroAbsNonposIffGt hC h
/-- 由tendstoGt25推出Tendsto。 -/
theorem QuotientSetoidCarrier.tendstoGtTop8 (a : ∀ i, L i) : Tendsto (fun i => APF.val (a i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
  tendstoGt25 hC a
/-- 由定义得交恒等式。 -/
theorem QuotientSetoidCarrier.val_sup_add_val_inf (A B : QuotientSetoidCarrier 𝒰 L) : QuotientSetoidCarrier.val hC (A ⊔ B) + QuotientSetoidCarrier.val hC (A ⊓ B) = QuotientSetoidCarrier.val hC A + QuotientSetoidCarrier.val hC B := by
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 B
  exact tendsto_nhds_unique ((QuotientSetoidCarrier.tendstoGtTop8 hC (a ⊔ b)).add (QuotientSetoidCarrier.tendstoGtTop8 hC (a ⊓ b)))
    (((QuotientSetoidCarrier.tendstoGtTop8 hC a).add (QuotientSetoidCarrier.tendstoGtTop8 hC b)).congr fun i => (RLat.val_sup_add_val_inf (a i) (b i)).symm)
/-- 改写后证明StrictMono。 -/
theorem QuotientSetoidCarrier.strict : StrictMono (QuotientSetoidCarrier.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 B
  have hb : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => rkDist (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a ⊔ b)) - QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
    ((QuotientSetoidCarrier.tendstoGtTop8 hC (a ⊔ b)).sub (QuotientSetoidCarrier.tendstoGtTop8 hC a)).congr fun i => (subE3 le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => valNonneg8 ..).lt_of_ne fun h => hAB.ne (QuotientSetoidCarrier.finsuppEqS.2 ?_))
  rwa [← h] at hd
/-- 逐点验证所需的B存在。 -/
theorem QuotientSetoidCarrier.up (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.monotoneEq_4 hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvAux⟩ := filterLeAdd_3 ha (fun n => QuotientSetoidCarrier.tendstoGtTop8 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) ≤ QuotientSetoidCarrier.mk 𝒰 b := fun n => QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨆ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((QuotientSetoidCarrier.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (QuotientSetoidCarrier.tendstoGtTop8 hC b) (hvAux k)).trans (add_le_add_right hk.le _)
/-- 逐点验证所需的B存在。 -/
theorem QuotientSetoidCarrier.transitionMapA (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.antitoneEq hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvAux⟩ := filterBd ha (fun n => QuotientSetoidCarrier.tendstoGtTop8 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 b ≤ QuotientSetoidCarrier.mk 𝒰 (a n) := fun n => QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨅ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((QuotientSetoidCarrier.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (QuotientSetoidCarrier.tendstoGtTop8 hC b) (hvAux k))
/-- 由val构造sub125。 -/
abbrev QuotientSetoidCarrier.sub125 : RLat (QuotientSetoidCarrier 𝒰 L) where
  val := QuotientSetoidCarrier.val hC
  val_sup_add_val_inf := QuotientSetoidCarrier.val_sup_add_val_inf hC
  strict := QuotientSetoidCarrier.strict hC
  up := QuotientSetoidCarrier.up hC
  down := QuotientSetoidCarrier.transitionMapA hC
/-- 由congr推出val为零。 -/
theorem QuotientSetoidCarrier.valAux_2 : QuotientSetoidCarrier.val hC ⊥ = 0 :=
  subEqZeroAbsNonposIffGt (tendsto_const_nhds.congr fun _ => CRL.val_bot.symm)
/-- 由CRL.sSupInf构造strictAux。 -/
abbrev QuotientSetoidCarrier.strictAux : CRL (QuotientSetoidCarrier 𝒰 L) := @CRL.sSupInf _ _ _ (QuotientSetoidCarrier.sub125 hC) (QuotientSetoidCarrier.valAux_2 hC)
end APF.LatInfComm
end
end

/- P.M97898 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 由定义得所需的N存在。 -/
theorem CRL.exLimUniv {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CRL (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C) :
    ∃ (N : Type u) (_ : CRL N), Nonempty (CRL.UFProd 𝒰 L N) :=
  letI := LatInfComm.QuotientSetoidCarrier.strictAux h
  ⟨LatInfComm.QuotientSetoidCarrier 𝒰 L, this, ⟨⟨LatInfComm.QuotientSetoidCarrier.idlInc 𝒰 L, LatInfComm.QuotientSetoidCarrier.surjectiveAux_10, fun _ => rfl, C, h⟩⟩⟩
/-- 由CRL.exLimUniv推出所需的N存在。 -/
theorem CRL.subGt {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CRL (L i)] (C : ℝ)
    (h : ∀ i, totalRank (L i) ≤ C) : ∃ (N : Type u) (_ : CRL N), Nonempty (CRL.UFProd 𝒰 L N) :=
  CRL.exLimUniv 𝒰 L C (.of_forall h)
namespace CRL.UFProd
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
  (U : CRL.UFProd 𝒰 L N)
end CRL.UFProd
end APF
end
end

/- P.M80787 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R : Type} [CommRing R] {M N P : SMS.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
namespace Sub
/-- 由定义得A.1的上界。 -/
theorem iffIffConst {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
end Sub
namespace Hom
variable (φ : M.Hom N)
end Hom
namespace GeneratedBy
variable {𝒰 : Set (M.Sub Unit)}
end GeneratedBy
namespace Action
variable {G : Type} [Group G] (a : Action G M)
end Action
end SMS
end APF
end
end

/- P.M08261 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 汇集val、bdd等数据。 -/
structure UltrafilterMetricSpaceBddData {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace UltrafilterMetricSpaceBddData
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
/-- 逐点定义distTendsto。 -/
def distTendsto (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) : ℝ := ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
/-- 借助单调性证明Tendsto。 -/
private theorem tendstoGtDist_11 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (distTendsto x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendstoTendstoGt 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
/-- 化简后证明distTendsto为零。 -/
theorem distTendstoEqZero (x : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x x = 0 := by simp [distTendsto]
/-- 化简后证明distTendsto恒等式。 -/
theorem distTendstoEq (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x y = distTendsto y x := by simp only [distTendsto, dist_comm]
/-- 借助单调性证明distTendsto的上界。 -/
theorem distTendstoBound (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x z ≤ distTendsto x y + distTendsto y z := by
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_11 x z) ((tendstoGtDist_11 x y).add (tendstoGtDist_11 y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end UltrafilterMetricSpaceBddData
/-- 给出PseudoMetricSpace的实例。 -/
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (UltrafilterMetricSpaceBddData 𝒰 X o s) where
  dist x y := ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := UltrafilterMetricSpaceBddData.distTendstoEqZero
  dist_comm := UltrafilterMetricSpaceBddData.distTendstoEq
  dist_triangle := UltrafilterMetricSpaceBddData.distTendstoBound
/-- 由SeparationQuotient构造该量。 -/
abbrev separationQuotientUltrafilter {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (UltrafilterMetricSpaceBddData 𝒰 X o s)
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
/-- 取mk为SeparationQuotient.mk x。 -/
abbrev mk (x : UltrafilterMetricSpaceBddData 𝒰 X o s) : separationQuotientUltrafilter 𝒰 X o s := SeparationQuotient.mk x
/-- 由dist_mk推出距离恒等式。 -/
theorem dist35 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    dist (mk x) (mk y) = ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end separationQuotientUltrafilter
end APF
end
end

/- P.M36969 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MetricLimit
open separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s s' : I → ℝ}
/-- 借助单调性证明所需的C存在。 -/
theorem filterLeC (x : UltrafilterMetricSpaceBddData 𝒰 X o s) {y : ∀ i, X i} {D : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (x.val i) ≤ D) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (o i) ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨D + C, (h.and hC).mono fun i hi => ?_⟩
  calc |s i| * dist (y i) (o i) ≤ |s i| * (dist (y i) (x.val i) + dist (x.val i) (o i)) := by
        gcongr; exact dist_triangle _ _ _
    _ ≤ D + C := by rw [mul_add]; exact add_le_add hi.1 hi.2
/-- 借助单调性证明Tendsto。 -/
theorem tendstoGtDist (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  rw [dist35]
  refine tendstoTendstoGt 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
/-- 由tendstoGtDist推出距离的上界。 -/
theorem distBound_108 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (x.val i) (y.val i) ≤ dist (mk x) (mk y) + 1 :=
  (tendstoGtDist x y).eventually_le_const (lt_add_one _)
/-- 改写后证明mk恒等式。 -/
theorem mk_eq_mkCore {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ tendstoGtDist x y, fun h => tendsto_nhds_unique (tendstoGtDist x y) h⟩
/-- 化简后证明mk恒等式。 -/
theorem mk_congrCore {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  mk_eq_mkCore.2 (tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi]))
/-- 改写后证明所需的F存在。 -/
theorem lipschitzWithEq (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s, ∃ y : UltrafilterMetricSpaceBddData 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hbdd : ∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s,
      ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (x.val i)) (o' i) ≤ C := fun x => by
    obtain ⟨C, hC⟩ := x.bdd
    refine filterLeC ⟨fun i => f i (o i), ho⟩ (D := K * C) ((hf.and hC).mono fun i hi => ?_)
    exact (hi.1 _ _).trans (mul_le_mul_of_nonneg_left hi.2 K.2)
  let φ : UltrafilterMetricSpaceBddData 𝒰 X o s → UltrafilterMetricSpaceBddData 𝒰 Y o' s' := fun x => ⟨fun i => f i (x.val i), hbdd x⟩
  have hφ : ∀ x y, dist (mk (φ x)) (mk (φ y)) ≤ K * dist (mk x) (mk y) := fun x y =>
    le_of_tendsto_of_tendsto (tendstoGtDist (φ x) (φ y)) ((tendstoGtDist x y).const_mul _)
      (hf.mono fun i hi => hi _ _)
  refine ⟨SeparationQuotient.lift (fun x => mk (φ x)) fun x y hxy => ?_, LipschitzWith.of_dist_le_mul fun p q => ?_,
    fun x => ⟨φ x, fun _ => rfl⟩, fun x y hy => (mk_congrCore hy).symm⟩
  · have h0 : dist (mk x) (mk y) = 0 := dist_eq_zero.2 (SeparationQuotient.mk_eq_mk.2 hxy)
    exact dist_le_zero.1 ((hφ x y).trans_eq (by rw [h0, mul_zero]))
  · obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    exact hφ x y
end APF.MetricLimit
end
end

/- P.M14327 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MetricLimit
open separationQuotientUltrafilter CAT0
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
/-- 清分母后证明所需的y存在。 -/
theorem distLePow_32 {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (c : ℝ) (z : ℕ → Z)
    (h : ∀ n, |c| * dist (z n) (z (n + 1)) ≤ 1 / 2 ^ n) : ∃ y, ∀ n, |c| * dist (z n) y ≤ 2 / 2 ^ n := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨z 0, fun n => by rw [abs_zero, zero_mul]; positivity⟩
  have hpos : 0 < |c| := abs_pos.2 hc
  have hstepA : ∀ n, dist (z n) (z (n + 1)) ≤ 2 / |c| / 2 / 2 ^ n := fun n =>
    ((le_div_iff₀' hpos).2 (h n)).trans_eq (by field_simp)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hstepA)
  refine ⟨y, fun n => (le_div_iff₀' hpos).1 ?_⟩
  exact (dist_le_of_le_geometric_two_of_tendsto hstepA hy n).trans_eq (by field_simp)
/-- 改写后证明所需的y存在。 -/
theorem filterLePow_2 [∀ i, CompleteSpace (X i)] (u : ℕ → ∀ i, X i)
    (hu : ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (u (n + 1) i) ≤ 1 / 2 ^ n) :
    ∃ y : ∀ i, X i, ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (y i) ≤ 2 / 2 ^ n := by
  obtain ⟨m, hm, hstepA⟩ := exFilter3 𝒰 _ hu
  have hCutEqMin : ∀ i (n : ℕ), n ≤ m i → (min (n : ℕ∞) (m i)).toNat = n := fun i n hn => by
    rw [min_eq_left hn, ENat.toNat_natCast]
  have valuationAlgebraMap_5 : ∀ i, ∃ y, ∀ n : ℕ, |s i| * dist (u (min (n : ℕ∞) (m i)).toNat i) y ≤ 2 / 2 ^ n := fun i => by
    refine distLePow_32 (s i) (fun n : ℕ => u (min (n : ℕ∞) (m i)).toNat i) fun n => ?_
    rcases lt_or_ge (n : ℕ∞) (m i) with hn | hn
    · rw [hCutEqMin i n hn.le, hCutEqMin i (n + 1) (Order.add_one_le_of_lt hn)]
      exact hstepA i n hn
    · rw [min_eq_right hn, min_eq_right (hn.trans (Nat.cast_le.2 n.le_succ)), dist_self, mul_zero]
      positivity
  choose y hy using valuationAlgebraMap_5
  exact ⟨y, fun n => (hm n).mono fun i hi => by simpa only [hCutEqMin i n hi] using hy i n⟩
/-- 逐点验证CompleteSpace。 -/
theorem completeSpaceAux [∀ i, CompleteSpace (X i)] : CompleteSpace (separationQuotientUltrafilter 𝒰 X o s) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 1 / 2 ^ n) (fun n => by positivity)
    fun p hp => ?_
  choose u hu using fun n => SeparationQuotient.surjective_mk (p n)
  obtain rfl : p = fun n => mk (u n) := funext fun n => (hu n).symm
  obtain ⟨y, hy⟩ := filterLePow_2 (s := s) (fun n => (u n).val) fun n =>
    (tendstoGtDist (u n) (u (n + 1))).eventually_le_const (hp n n (n + 1) le_rfl n.le_succ)
  let q : UltrafilterMetricSpaceBddData 𝒰 X o s := ⟨y, filterLeC (u 0) ((hy 0).mono fun i hi => by rwa [dist_comm])⟩
  refine ⟨mk q, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => le_of_tendsto (tendstoGtDist (u n) q) (hy n)) ?_)⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
end APF.MetricLimit
end
end

/- P.M08623 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology Set
namespace APF.CAT0.MetMid
variable {X : Type*} [MetricSpace X]
section
variable [CAT0 X]
end
/-- 由线性关系推出CAT0。 -/
theorem midpointEuclideanGeometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    CAT0 E := ⟨fun x y => ⟨midpoint ℝ x y, fun z => by
  linarith [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z x y]⟩⟩
end APF.CAT0.MetMid
end

/- P.M03765 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace CAT0
variable {X : Type*} [MetricSpace X] [CAT0 X]
/-- 由tendstoGt7推出Tendsto。 -/
theorem tendstoGt7 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geodesicPt (x i) (y i) (t i)) l (𝓝 (geodesicPt a b τ)) :=
  MetMid.tendstoGt7 hx hy ht h hτ
/-- 由hx推出IsGeodesicallyConvex。 -/
theorem IsGeodesicallyConvex.eval24 {K K' : Set X} (h : IsGeodesicallyConvex K) (h' : IsGeodesicallyConvex K') : IsGeodesicallyConvex (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
/-- 由h.closed.inter推出ClNonemp。 -/
theorem ClNonemp.eval24 {K K' : Set X} (h : ClNonemp K) (h' : ClNonemp K') (ne : (K ∩ K').Nonempty) : ClNonemp (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.eval24 h'.convex, ne⟩
/-- 由haveI推出haveI恒等式。 -/
theorem ClNonemp.haveIAux {K : Set X} (h : ClNonemp K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.iccI; geodesicPt x y t : K) : X) = geodesicPt (x : X) y t :=
  haveI := h.iccI; lipschitzEqEq isometry_subtype_coe x y ht
/-- 给出CAT0的实例。 -/
instance (priority := 100) midpointEuclideanGeometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : CAT0 E :=
  MetMid.midpointEuclideanGeometry
end CAT0
end APF
end
end

/- P.M08834 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MetricLimit
open CAT0
/-- 整理多项式得geodesicPt恒等式。 -/
theorem pEq_9 {X : Type*} [MetricSpace X] [CAT0 X] {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = geodesicPt x y t := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine pId ht (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht.1 dist_nonneg)).2
    (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht' dist_nonneg)).2
  · have hx := h x
    rw [dist_self] at hx
    exact hx.trans_eq (by ring)
  · have hy := h y
    rw [dist_self, dist_comm y p, dist_comm y x] at hy
    exact hy.trans_eq (by ring)
end APF.MetricLimit
end
end

/- P.M44549 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 改写后证明距离恒等式。 -/
private theorem distEq_127 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] (p q : PiLp 2 X) :
    dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (by positivity)
/-- 给出CAT0的实例。 -/
instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)] :
    CAT0 (PiLp 2 X) where
  exists_mid_dist_sq_le p q := by
    choose m hm using fun i => CAT0.exists_mid_dist_sq_le (p.ofLp i) (q.ofLp i)
    refine ⟨WithLp.toLp 2 m, fun z => ?_⟩
    simp only [distEq_127, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hm i (z.ofLp i)
/-- 取metricSpaceDist为X。 -/
def metricSpaceDist (_c : {c : ℝ // 0 < c}) (X : Type*) := X
/-- 给出MetricSpace的实例。 -/
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (metricSpaceDist c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := by rw [dist_self (α := X), mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le
  eq_of_dist_eq_zero h := eq_of_dist_eq_zero (γ := X) ((mul_eq_zero.1 h).resolve_left c.2.ne')
/-- 给出CAT0的实例。 -/
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [CAT0 X] : CAT0 (metricSpaceDist c X) := by
  have hd : ∀ x y : X, dist (α := metricSpaceDist c X) x y = c.1 * dist x y := fun _ _ => rfl
  let e : X → metricSpaceDist c X := id
  have hlip : LipschitzWith ⟨c.1, c.2.le⟩ e := LipschitzWith.of_dist_le_mul fun x y => (hd x y).le
  have hanti : AntilipschitzWith ⟨c.1⁻¹, inv_nonneg.2 c.2.le⟩ e :=
    AntilipschitzWith.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge
  have : CompleteSpace (metricSpaceDist c X) :=
    ((hanti.isUniformInducing hlip.uniformContinuous).completeSpace_congr Function.surjective_id).1 inferInstance
  refine ⟨fun x y => ?_⟩
  obtain ⟨m, hm⟩ := CAT0.exists_mid_dist_sq_le (X := X) x y
  refine ⟨m, fun (z : X) => ?_⟩
  change (c.1 * dist (α := X) z m) ^ 2 ≤ ((c.1 * dist (α := X) z x) ^ 2 + (c.1 * dist (α := X) z y) ^ 2) / 2 -
    (c.1 * dist (α := X) x y) ^ 2 / 4
  nlinarith [mul_le_mul_of_nonneg_left (hm z) (sq_nonneg c.1)]
namespace CAT0
/-- 改写后证明geodesicPt恒等式。 -/
theorem ofLpEq {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (geodesicPt x y t).ofLp i = geodesicPt (x.ofLp i) (y.ofLp i) t := by
  rw [← MetricLimit.pEq_9 (p := WithLp.toLp 2 fun i => geodesicPt (x.ofLp i) (y.ofLp i) t) ht fun z => ?_]
  simp only [distEq_127, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => distle (x.ofLp i) (y.ofLp i) (z.ofLp i) ht
/-- 由多项式不等式推出geodesicPt恒等式。 -/
theorem pEqDist (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [CAT0 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : geodesicPt (X := metricSpaceDist c X) x y t = geodesicPt (X := X) x y t := by
  refine (MetricLimit.pEq_9 (X := metricSpaceDist c X) ht fun (z : X) => ?_).symm
  change (c.1 * dist z (geodesicPt x y t)) ^ 2 ≤
    (1 - t) * (c.1 * dist z x) ^ 2 + t * (c.1 * dist z y) ^ 2 - t * (1 - t) * (c.1 * dist x y) ^ 2
  nlinarith [mul_le_mul_of_nonneg_left (distle (X := X) x y z ht) (sq_nonneg c.1)]
end CAT0
end APF
end
end

/- P.M64211 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace CAT0
variable {X : Type*} [MetricSpace X] [CAT0 X]
/-- 由distLeR2推出所需的p存在。 -/
theorem distLeR2 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X} (hK : ClNonemp K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetConvex.distLeR2 hK x r hx h
section distAux_18
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
end distAux_18
end CAT0
end APF
end
end

/- P.M96839 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MetricLimit
open separationQuotientUltrafilter CAT0
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, CAT0 (X i)]
omit [∀ i, CAT0 (X i)] in
/-- 化简后证明Tendsto。 -/
theorem tendstoGtDist_10 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendstoGtDist x y).pow 2
/-- 改写后证明所需的z存在。 -/
theorem distBd37 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = geodesicPt (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => geodesicPt (x.val i) (y.val i) t,
    filterLeC x ((distBound_108 x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, dist13 _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)
/-- 整理多项式得距离的上界。 -/
theorem distBound_106 (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = geodesicPt (x.val i) (y.val i) t) (p : separationQuotientUltrafilter 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_10 w z) ((((tendstoGtDist_10 w x).const_mul (1 - t)).add
    ((tendstoGtDist_10 w y).const_mul t)).sub ((tendstoGtDist_10 x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (distle (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)
/-- 整理多项式得CAT0。 -/
theorem toCompleteSpaceCompleteSpace : CAT0 (separationQuotientUltrafilter 𝒰 X o s) where
  toCompleteSpace := completeSpaceAux
  exists_mid_dist_sq_le p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := distBd37 x y ht
    exact ⟨mk z, fun w => (distBound_106 x y z ht hz w).trans_eq (by ring)⟩
end APF.MetricLimit
end
end

/- P.M87442 -/
/- 构造度量超极限，并比较缩放前后的几何量。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 给出CAT0的实例。 -/
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : CAT0 (separationQuotientUltrafilter 𝒰 X o s) := MetricLimit.toCompleteSpaceCompleteSpace
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
/-- 改写后证明所需的F存在。 -/
theorem injEqIsPushout (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) → F (mk x) = mk y := by
  obtain ⟨F, hF, -, hmkCore⟩ := MetricLimit.lipschitzWithEq (s := s) (s' := s) f K (.of_forall fun i a b => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)) ho
  exact ⟨F, hF, fun x y hy => hmkCore x y (.of_forall hy)⟩
/-- 由pEq_9推出CAT0.geodesicPt恒等式。 -/
theorem pEqSurjectiveEq [∀ i, CAT0 (X i)] (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = CAT0.geodesicPt (x.val i) (y.val i) t) : CAT0.geodesicPt (mk x) (mk y) t = mk z :=
  (MetricLimit.pEq_9 ht (MetricLimit.distBound_106 x y z ht h)).symm
/-- 由surjective_mk推出Function.Surjective。 -/
theorem surjectiveAux_2 : Function.Surjective (mk : UltrafilterMetricSpaceBddData 𝒰 X o s → separationQuotientUltrafilter 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
/-- 由tendstoGtDist推出Tendsto。 -/
theorem tendstoGtDist (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := MetricLimit.tendstoGtDist x y
/-- 由mk_eq_mkCore推出mk恒等式。 -/
theorem mk_eq_mkCore {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := MetricLimit.mk_eq_mkCore
/-- 由mk_congrCore推出mk恒等式。 -/
theorem mk_congrCore {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  MetricLimit.mk_congrCore h
/-- 由lipschitzWithEq推出所需的F存在。 -/
theorem lipschitzWithEq {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s, ∃ y : UltrafilterMetricSpaceBddData 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := MetricLimit.lipschitzWithEq f K hf ho
/-- 由distBd37推出所需的z存在。 -/
theorem distBd37 [∀ i, CAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = CAT0.geodesicPt (x.val i) (y.val i) t := MetricLimit.distBd37 x y ht
end separationQuotientUltrafilter
end APF
end
end

/- P.M63999 -/
/- 研究超积中的度量与代数运算。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RMA (X i)] {s : I → ℝ}
/-- 改写后证明所需的C存在。 -/
theorem filterLeC_5 (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := RMA.val3 a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
/-- 逐点定义distTendstoNhdsUnique。 -/
def distTendstoNhdsUnique (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, filterLeC_5 a x⟩
/-- 整理多项式得距离恒等式。 -/
private theorem distEq_143 (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    dist (mk (distTendstoNhdsUnique a x)) (mk (distTendstoNhdsUnique a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendstoGtDist _ _) (((tendstoGtDist x y).const_mul (a : ℝ)).congr fun i => by
    simp only [distTendstoNhdsUnique, RMA.distE]; ring)
/-- 改写后证明mk恒等式。 -/
theorem separationQuotientMkEqMkEq (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (distTendstoNhdsUnique a x) = mk (distTendstoNhdsUnique a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [distEq_143, hxy, dist_self, mul_zero])
/-- 逐点定义smul。 -/
def smul (a : ℝ≥0) : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s → separationQuotientUltrafilter 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (distTendstoNhdsUnique a x)) (separationQuotientMkEqMkEq a)
/-- 逐点定义aevalIff。 -/
def aevalIff : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
/-- 由定义得smul恒等式。 -/
theorem smulEqX (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact mk_congrCore (.of_forall fun i => one_smul ℝ≥0 (x.val i))
/-- 由定义得乘积恒等式。 -/
theorem smulEq_14 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact mk_congrCore (.of_forall fun i => mul_smul a b (x.val i))
/-- 由定义得smul恒等式。 -/
theorem zero_smul' (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 0 x = aevalIff := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact mk_congrCore (.of_forall fun i => RMA.valEqZero3 (x.val i))
/-- 由定义得距离恒等式。 -/
theorem dist_smul_eq_mul (a : ℝ≥0) (x y : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  obtain ⟨y, rfl⟩ := surjectiveAux_2 y
  exact distEq_143 a x y
/-- 整理多项式得距离恒等式。 -/
theorem distEq_153 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x aevalIff := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact tendsto_nhds_unique (tendstoGtDist (distTendstoNhdsUnique a x) (distTendstoNhdsUnique b x))
    (((tendstoGtDist x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [distTendstoNhdsUnique, RMA.dist_smul_smul_eq_abs_sub]; ring)
end separationQuotientUltrafilter
/-- 给出RMA的实例。 -/
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, RMA (X i)]
    (s : I → ℝ) : RMA (separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) where
  zero := separationQuotientUltrafilter.aevalIff
  smul := separationQuotientUltrafilter.smul
  one_smul := separationQuotientUltrafilter.smulEqX
  mul_smul := separationQuotientUltrafilter.smulEq_14
  zero_smul' := separationQuotientUltrafilter.zero_smul'
  dist_smul_eq_mul := separationQuotientUltrafilter.dist_smul_eq_mul
  dist_smul_smul_eq_abs_sub := separationQuotientUltrafilter.distEq_153
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RMA (X i)] {s : I → ℝ}
open RMA
/-- 由定义得mk恒等式。 -/
theorem subfieldEqEq (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : a • mk x = mk (distTendstoNhdsUnique a x) := rfl
/-- 由定义得mk恒等式。 -/
theorem const2 : (0 : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
/-- 化简后证明Tendsto。 -/
theorem tendstoGtLam (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * radius (x.val i)) 𝒰 (𝓝 (radius (mk x))) := tendstoGtDist x ⟨fun _ => 0, 0, by simp⟩
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtLim (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * cPair (x.val i) (y.val i)) 𝒰 (𝓝 (cPair (mk x) (mk y))) := by
  refine (((((tendstoGtLam x).pow 2).add ((tendstoGtLam y).pow 2)).sub ((tendstoGtDist x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [cPair, mul_pow, sq_abs]
  ring
/-- 改写后证明所需的z存在。 -/
theorem existsDistBoundBox [∀ i, CAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s, (∀ i, z.val i = (APF.RMA.box (x.val i) (y.val i))) ∧ (APF.RMA.box (mk x) (mk y)) = mk z := by
  obtain ⟨m, hm⟩ := distBd37 x y (t := 1 / 2) (by norm_num)
  refine ⟨distTendstoNhdsUnique 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, CAT0.mid, pEqSurjectiveEq x y m (by norm_num) hm, subfieldEqEq]
end separationQuotientUltrafilter
end APF
end
end

/- P.M88553 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2Pt
variable {L : Type*} [Lattice L] [ShiftLat L]
/-- 用反证法证明CAT0.geodesicPt恒等式。 -/
theorem integralEqEq_36 (F G : L2Pt L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (CAT0.geodesicPt F G τ).intE = (1 - τ) * F.intE + τ * G.intE := by
  by_contra ne
  set M := CAT0.geodesicPt F G τ
  set e := (1 - τ) * F.intE + τ * G.intE - M.intE with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := CAT0.distle F G (F.shift s) h
    rw [dist43, dist43, dist43, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
/-- 整理多项式得CAT0.ClNonemp。 -/
theorem integralEqEq_5 {c : ℝ} (ne : ∃ F : L2Pt L, F.intE = c) : CAT0.ClNonemp {F : L2Pt L | F.intE = c} where
  closed := isClosed_eq contInt continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [integralEqEq_36 F G h, hF, hG]; ring
  ne := ne
end L2Pt
end APF
end
end

/- P.M70840 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RLat
variable {L : Type*} [CRL L]
/-- 汇集bot_mem、top_mem等数据。 -/
structure SublatticeBotMemTopMemIioData (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  existsIdealWellFoundedGt : ∀ T c, (∀ ε > 0, ∃ S ∈ P, rkDist S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C
/-- 要求属于val。 -/
def IioCond (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S
/-- 逐点定义matrixGtUpperBounds。 -/
def matrixGtUpperBounds (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)
variable {P : Sublattice L} {d : L → ℝ}
/-- 由线性关系推出S'的上界。 -/
theorem IioCond.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : IioCond P d a S) (hS' : IioCond P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [val_sup_add_val_inf S' S]
  rw [h₄] at h₁
  refine aLeB (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith
/-- 用反证法证明非正。 -/
private theorem aNonpos2 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)
namespace SublatticeBotMemTopMemIioData
variable (hd : SublatticeBotMemTopMemIioData P d)
include hd
/-- 由hε推出属于给定集合。 -/
theorem andLimMem {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => rkDist (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.existsIdealWellFoundedGt T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩
/-- 由线性关系推出BddAbove。 -/
theorem bddAboveGtMul (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * totalRank L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (CRL.padicNonneg S)
  have h₂ := mul_le_mul_of_nonneg_left (CRL.leTopNonnegLe S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith
/-- 由定义得乘积的上界。 -/
theorem mulBoundAux_172 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ matrixGtUpperBounds P d a :=
  le_csSup (hd.bddAboveGtMul a) ⟨S, hS, rfl⟩
/-- 由定义得所需的S存在。 -/
theorem genEqEval (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (matrixGtUpperBounds P d a) hε)
  exact ⟨S, hS, h⟩
/-- 由定义得Antitone。 -/
theorem antitoneAux_12 : Antitone (matrixGtUpperBounds P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (CRL.padicNonneg S)) _).trans (hd.mulBoundAux_172 a hS)
/-- 由线性关系推出所需的ε存在。 -/
theorem valuationEqOne_71 {a r : ℝ} (h : HasDerivAt (matrixGtUpperBounds P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS opTgt => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.mulBoundAux_172 (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (matrixGtUpperBounds P d (a + t) - matrixGtUpperBounds P d a - t * -r)]
  · have := hd.mulBoundAux_172 (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (matrixGtUpperBounds P d (a + -t) - matrixGtUpperBounds P d a - -t * -r)]
/-- 由线性关系推出所需的ε存在。 -/
theorem mulBd54 {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S → matrixGtUpperBounds P d a - ε < d T - a * val T →
      rkDist S T < η := by
  obtain ⟨ε, hε, opTgt⟩ := hd.valuationEqOne_71 (a := a) (r := -deriv (matrixGtUpperBounds P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, val_sup_add_val_inf, mul_add]
  have h₅ := hd.mulBoundAux_172 a (P.sup_mem hS hT)
  have h₆ := hd.mulBoundAux_172 a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (opTgt _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (opTgt _ (P.inf_mem hS hT) (by linarith))
  rw [rkDist]
  linarith [h₇.2, h₈.1]
/-- 由线性关系推出所需的S存在。 -/
theorem existsOneDivPosOfNatTendstoOneDivAdd {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) : ∃ S, IioCond P d a S := by
  choose S hS opTgt using fun n : ℕ => hd.genEqEval a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hTendstoGtSub := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := exLimSig S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.mulBd54 h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hTendstoGtSub.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [opTgt m, hk m hm])
      (by linarith [opTgt n, hk n hn])⟩
  have hTendstoEq_19 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => subBd _ _) hT)
  have := hd.andLimMem (u := fun n : ℕ => matrixGtUpperBounds P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [opTgt n]⟩) hT ((hTendstoGtSub.const_sub _).add (hTendstoEq_19.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.mulBoundAux_172 a hU, this.2]⟩
/-- 沿滤子验证Dense。 -/
theorem denseAux_12 : Dense {a | ∃ S, IioCond P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.antitoneAux_12.neg.ae_differentiableAt] with a ha
  exact hd.existsOneDivPosOfNatTendstoOneDivAdd (differentiableAt_neg_iff.1 ha)
/-- 由线性关系推出IioCond。 -/
theorem iioMembership {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, IioCond P d b (m b)) (a : ℝ) :
    IioCond P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have ballContinuousAt := CRL.isGLBGt dir
  rw [iInf_subtype''] at ballContinuousAt
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at ballContinuousAt ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have hTendstoEq_19 : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (strictMonotoneLe (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (strictMonotoneLe (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have hTendstoEqBy_8 : Tendsto (fun b => rkDist (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ hTendstoEq_19.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (subE3 (le b hb)).symm.trans (supInfCommEq _ _)
  have hTendstoEqTendstoNhdsWithinOf : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.andLimMem (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b (hb : b ∈ G ∩ Iio a) => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) hTendstoEqBy_8
      (((hTendstoEqTendstoNhdsWithinOf.mul_const _).const_sub _).add (hTendstoEqTendstoNhdsWithinOf.mul hTendstoEq_19))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩
/-- 由线性关系推出所需的s存在。 -/
theorem evalEqTotalDeg : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, IioCond P d a (s a) := by
  have hG := hd.denseAux_12
  generalize hG' : {a | ∃ S, IioCond P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, IioCond P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.iioMembership hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    CRL.aEqTop ?_, CRL.aEqBot ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (aNonpos2 (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (strictMonotoneLe (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [totalRank]
    linarith [hC _ (max (-n)).1]
  · refine aNonpos2 (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (strictMonotoneLe (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, CRL.val_bot] at h₁
    linarith [hC _ (max n).1]
end SublatticeBotMemTopMemIioData
end ValBotLiminfLe
end APF
end
end

/- P.M59505 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
/-- 由定义得stepStepGt恒等式。 -/
@[simp] theorem stepEq_40 {L' : Type*} [CRL L'] (f : L →o L') (C hvAux ht hb) (x : L2F L) (a : ℝ) :
    (stepStepGt f C hvAux ht hb x).step a = f (x.step a) := rfl
section shiftAux_8
variable {L' : Type*} [CRL L'] (f : L →o L') (hvAux : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
end shiftAux_8
end L2F
end APF
end
end

/- P.M79233 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F.IntAemeasurable
variable {L : Type*} [CRL L]
section Comp
variable {φ : ℝ → ℝ} (h : PrimesPmin φ) (x : L2F L) {a : ℝ}
end Comp
/-- 化简后证明convolution恒等式。 -/
theorem addEq_190 (φ ψ : ℝ → ℝ) (hφ : PrimesPmin φ) (hψ : PrimesPmin ψ) (h : PrimesPmin (φ + ψ)) (x : L2F L) :
    convolution (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [constEqAbs2, natAbsEqX] using add306 φ ψ hφ hψ h x (const 0)
end L2F.IntAemeasurable
end APF
end
end

/- P.M99878 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
/-- 改写后证明和式的上界。 -/
theorem ioiDegBound_3 (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : L2F L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDeg deg x + integratedDeg deg y ≤ integratedDeg deg ((APF.RMA.box (x) (y))) := by
  rw [distIffEq]
  exact degBd2 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem addEq_330 (φ ψ : ℝ → ℝ) (hφ : PrimesPmin φ) (hψ : PrimesPmin ψ) (h : PrimesPmin (φ + ψ)) (x : L2F L) :
    (APF.RMA.box (comp φ hφ x) (comp ψ hψ x)) = comp (φ + ψ) h x := by rw [distIffEq, IntAemeasurable.addEq_190]
end L2F
end APF
end
end

/- P.M81167 -/
/- 比较滤过的一阶矩，再由积分相等恢复各水平的子模。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L : Type*} [CRL L]
/-- 由inf_le_inf_left推出交的上界。 -/
private theorem stepIntegrandMono (S : L) {x y : L2F L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (strictMonotoneLe (inf_le_inf_left S (h a))) _
/-- 改写后证明两项恒等式。 -/
theorem xEqY7 {x y : L2F L} (h : x ≤ y) (hm : y.mom1 ≤ x.mom1) : x = y := by
  rw [← top3, ← top3, stepE3, stepE3] at hm
  have ae := fEqVolume (intgGtStep ⊤ x) (intgGtStep ⊤ y)
    (.of_forall (stepIntegrandMono ⊤ h)) hm
  refine xEqY3 (Measure.dense_of_ae ae) fun a ha => RLat.aEqB3 (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge
/-- 由线性关系推出cPair的上界。 -/
private theorem sLeStep_9 (x : L2F L) (S : L) : cPair (ofLatEl S) x ≤ cPair (ofLatEl (x.step 0)) x ∧
    (cPair (ofLatEl (x.step 0)) x ≤ cPair (ofLatEl S) x → S ≤ x.step 0) := by
  have int := fun U => intgGtStep U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (strictMonotoneLe inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (strictMonotoneLe inf_le_right) _
  simp only [stepE3]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := fEqVolume (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (RLat.aLeB (by rw [RLat.rel]; linarith)).trans (x.anti hbc.le)
/-- 化简后证明乘积的上界。 -/
theorem sLeStep_2 (x : L2F L) (a : ℝ) (S : L) :
    cPair (ofLatEl S) x - a * val S ≤ cPair (ofLatEl (x.step a)) x - a * val (x.step a) ∧
    (cPair (ofLatEl (x.step a)) x - a * val (x.step a) ≤ cPair (ofLatEl S) x - a * val S → S ≤ x.step a) := by
  simpa only [matE26, matIdEq, natAbsEqStep, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    sLeStep_9 (x.shift (-a)) S
end APF.L2F.InfEqLeftStep
end
end

/- P.M17602 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace L2F
variable {L : Type*} [CRL L]
open RMA
/-- 由xEqY7推出两项恒等式。 -/
theorem xEqY7 {x y : L2F L} (h : x ≤ y) (hm : y.mom1 ≤ x.mom1) : x = y := InfEqLeftStep.xEqY7 h hm
/-- 由sLeStep_2推出乘积的上界。 -/
theorem sLeStep_2 (x : L2F L) (a : ℝ) (S : L) :
    cPair (ofLatEl S) x - a * val S ≤ cPair (ofLatEl (x.step a)) x - a * val (x.step a) ∧
    (cPair (ofLatEl (x.step a)) x - a * val (x.step a) ≤ cPair (ofLatEl S) x - a * val S → S ≤ x.step a) := InfEqLeftStep.sLeStep_2 x a S
section Shift
variable {n n' x y z : L2F L} (h : IsOpp n n')
include h
end Shift
section shiftAux_8
variable {L' : Type*} [CRL L'] (f : L →o L') (hvAux : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
end shiftAux_8
end L2F
end APF
end
end

/- P.M36691 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L : Type*} [CRL L]
/-- 改写后证明integratedDeg的上界。 -/
theorem degEqPairEqLe {f g : L → ℝ} (pairEq : f ⊥ = 0) (g0A : g ⊥ = 0) {x : L2F L} (hx : (range x.step).Finite)
    (pos : ∀ a > 0, f (x.step a) ≤ g (x.step a)) (neg : ∀ a ≤ 0, f (x.step a) - f ⊤ ≤ g (x.step a) - g ⊤) :
    integratedDeg f x ≤ integratedDeg g x := by
  rw [deg2 (intgGtStep10 pairEq hx), deg2 (intgGtStep10 g0A hx)]
  refine integral_mono (intgGtStep10 pairEq hx) (intgGtStep10 g0A hx) fun a => ?_
  dsimp only
  split_ifs with h
  exacts [neg a h, by simpa using pos a (not_le.1 h)]
/-- 改写后证明range。 -/
theorem rangeStep_5 (S : L) : (range (ofLatEl S).step).Finite :=
  (toFinite {⊤, S, ⊥}).subset (range_subset_iff.2 fun a => by rw [stepEqBot2]; split_ifs <;> simp)
/-- 分情形证明integratedDeg恒等式。 -/
theorem stepIocEq {f : L → ℝ} (h0 : f ⊥ = 0) (S : L) : integratedDeg f (ofLatEl S) = f S := by
  have e : (fun a => f ((ofLatEl S).step a) - if a ≤ 0 then f ⊤ else 0) = (Ioc (0 : ℝ) 1).indicator fun _ => f S := by
    funext a
    rw [stepEqBot2]
    by_cases h₀ : a ≤ 0 <;> by_cases h₁ : a ≤ 1 <;> simp [indicator, h₀, h₁, h0, not_le.1, not_lt.2]
  rw [deg2 (intgGtStep10 h0 (rangeStep_5 S)), e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 用归纳法证明x.step恒等式。 -/
private theorem stepEqIoc_6 {x : L2F L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) {f : L → ℝ} (h0 : f ⊥ = 0) {a : ℝ} (ha : β 0 < a) :
    f (x.step a) = ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := by
  by_cases h : ∃ i : Fin n, a ∈ Ioc (β i.castSucc) (β i.succ)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (fun hj' => ?_) _) (by simp), indicator_of_mem hi]
    · congr 1
      refine le_antisymm ((hx a).trans_le (iSup₂_le fun j hj => x.anti (hβ.monotone ?_))) (x.anti hi.2)
      exact Fin.castSucc_lt_iff_succ_le.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj))
    · have h₁ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj'.2))
      have h₂ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hj'.1.trans_le hi.2))
      exact hj (le_antisymm h₂ h₁)
  · have high : ∀ i, β i < a := fun i => by
      induction i using Fin.induction with
      | zero => exact ha
      | succ i ih => exact not_le.1 fun hi => h ⟨i, ih, hi⟩
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _, hx a, ← h0]
    congr 1
    exact le_bot_iff.1 (iSup₂_le fun i hi => absurd hi (high i).not_ge)
/-- 分情形证明integratedDeg恒等式。 -/
theorem succEq_4 {x : L2F L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β) (top : x.step (β 0) = ⊤)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) (fin : (range x.step).Finite) {f : L → ℝ}
    (h0 : f ⊥ = 0) :
    integratedDeg f x = β 0 * f ⊤ + ∑ i : Fin n, (β i.succ - β i.castSucc) * f (x.step (β i.succ)) := by
  have int : ∀ (u v c : ℝ), Integrable ((Ioc u v).indicator fun _ => c) := fun u v c =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have e : ∀ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) =
      ((Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a) +
      ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := fun a => by
    rcases le_or_gt a (β 0) with h | h
    · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hi => (hi.1.trans_le h).not_ge (hβ.monotone (Fin.zero_le _))) _, top_le_iff.1 (top.ge.trans (x.anti h))]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, not_le.1, not_lt.2]
    · rw [← stepEqIoc_6 hβ hx h0 h]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, h.not_ge, sub_eq_neg_add]
  rw [deg2 (intgGtStep10 h0 fin)]
  simp only [e]
  have isIntIff : Integrable fun a => (Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a :=
    (int _ _ _).sub (int _ _ _)
  rw [integral_add isIntIff (integrable_finsetSum _ fun i _ => int _ _ _),
    integral_sub (int _ _ _) (int _ _ _), integral_finsetSum _ fun i _ => int _ _ _]
  simp only [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  congr 1
  · rw [Real.volume_real_Ioc, Real.volume_real_Ioc, ← sub_mul, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_real_Ioc_of_le (hβ i.castSucc_lt_succ).le]
/-- 改写后证明积分的上界。 -/
private theorem eNNRealBound_46 (x : L2F L) {f : ℝ → ℝ} (hf : ∀ a, f a ^ (2 : ℝ) ≤ a ^ 2) :
    ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂x.rankMes ≤ ENNReal.ofReal (radius x ^ 2) := by
  rw [powEqInt, ofReal_integral_eq_lintegral_ofReal (memLpA x).integrable_sq (.of_forall fun a => sq_nonneg a)]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hf a)
/-- 改写后证明积分的上界。 -/
private theorem lelengthzero {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t > 0, g t = μ.real (s t)) : ∫⁻ t in Ioi 0, ENNReal.ofReal (t * g t) ≤
      ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left zero_le (by simp))
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num
/-- 用外延性验证积分的上界。 -/
theorem ioiLeReal (x : L2F L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * val (x.step t)) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (eNNRealBound_46 x (f := fun a => max a 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      (by fun_prop) two_pos]
    refine lelengthzero fun t ht => ?_
    rw [← rankstep]
    congr 1
    ext a
    simp [ht.not_ge]
  · rcases le_total a 0 with h | h <;> simp [h, sq_nonneg]
/-- 用外延性验证积分的上界。 -/
theorem ioiLeReal2 (x : L2F L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * (totalRank L - val (x.step (-t)))) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (eNNRealBound_46 x (f := fun a => max (-a) 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) (by fun_prop) two_pos]
    refine lelengthzero fun t ht => ?_
    rw [← realEqStep2]
    congr 1
    ext a
    simp [ht.le.not_gt, lt_neg]
  · rcases le_total a 0 with h | h <;> simp [h]
end ValBotLiminfLe
end APF
end
end

/- P.M00188 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
/-- 用外延性验证属于Finset.Ioc。 -/
theorem iocEq_22 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]
/-- 用归纳法证明属于Finset.Ioc。 -/
theorem iocEqAdd (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iocEq_22, ih]
    push_cast
    ring_nf
/-- 用归纳法证明属于Finset.Ioc。 -/
theorem iocSucc {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (evalBd : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (evalBd s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [iocEq_22, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring
namespace L2F
open RMA RLat
variable {L : Type*} [CRL L]
/-- 改写后证明x.discretize的上界。 -/
theorem stepBoundAux_7 (x : L2F L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.discretize δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _
/-- 由线性关系推出LowS。 -/
theorem LowS.discretize {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) : LowS (x.discretize δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((stepBoundAux_7 x hδ a).trans (h.high a (by linarith)).le)
/-- 由rangeInlBd推出range。 -/
theorem LowS.rangeInlBound_2 {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  have := rangeInlBd x 0 hδ (R + δ).toNNReal
  rwa [((h.discretize hδ).mono (Real.le_coe_toNNReal _)).lamE2] at this
/-- 改写后证明积分恒等式。 -/
theorem LowS.inlBoundEqIoc {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have normLePow : ∀ i : ℤ, (x.discretize δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [inlEqStep, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.discretize hδ).mono hK
  rw [intEqIoc hδ (r := K) (fun a => by rw [normLePow, inlEqStep, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, normLePow]
/-- 用反证法证明属于Finset.Ioc。 -/
theorem LowS.stepIoc {x : L2F L} {R φ ε δ : ℝ} (h : LowS x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (evalBd : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * totalRank L + 2 * K * ε) := by
  have int := intgGtStep3 fin χ h₀ h₁
  have main := iocSucc hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => strictMonotoneLe (x.anti hab)) evalBd (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [leTopNonnegLe (x.step (-(K * δ))), padicNonneg (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]
/-- 由线性关系推出距离的上界。 -/
theorem distBound_103 (hm : totalRank L = 1) (x y : L2F L) : dist x.negShift y.negShift ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.negShift (y.shift (-x.mom1)) y.negShift
  have h₂ : dist x.negShift (y.shift (-x.mom1)) = dist x y := dist17 x y _
  have h₃ : dist (y.shift (-x.mom1)) y.negShift = |y.mom1 - x.mom1| := by
    rw [← dist14 hm y.negShift, negShift, natAbsE]
    congr 2
    ring
  have h₄ := subLeDist2 hm y x
  rw [dist_comm] at h₄
  linarith
end L2F
end APF
end
end

/- P.M31527 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L : Type*} [CRL L] {P : Sublattice L} {d : L → ℝ}
/-- 用归纳法证明差的上界。 -/
theorem subLeIntegral {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := mulLeInt2 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this
/-- 由线性关系推出乘积恒等式。 -/
theorem mulEqIntegral_3 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, IioCond P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := subEqIntg (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => strictMonotoneLe (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith
/-- 由trivial推出IioCond。 -/
theorem topGtMatrix (x : L2F L) (a : ℝ) : IioCond ⊤ (fun S => cPair (ofLatEl S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (sLeStep_2 x a S).1⟩
/-- 改写后证明cPair的上界。 -/
theorem matBd113 (S : L) (x : L2F L) : cPair (ofLatEl S) x ≤ radius x * √(val S) := by
  have := matTop S ⊥ x
  rw [matEqZero16, sub_zero, RLat.supInfCommEq, RLat.subE3 bot_le, CRL.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this
/-- 由线性关系推出IsL2Fil的上界。 -/
theorem readGt2 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    IsL2Fil fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have hAddEqZero : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨hAddEqZero, fun a => le_antisymm (le_iInf₂ fun b hb => hAddEqZero (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (intOnGtIoi hAddEqZero low high).1, (intOnGtIoi hAddEqZero low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)
section Cut
variable {s : ℝ → L} (hd : SublatticeBotMemTopMemIioData P d) (anti : Antitone s) (max : ∀ a, IioCond P d a (s a)) {R : ℝ} {x : L2F L}
  (hx : LowS x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid
/-- 由线性关系推出cPair的上界。 -/
theorem matrixBound_129 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    cPair (ofLatEl (s a)) x ≤ d (s a) ∧ cPair (ofLatEl (s a)) x - cPair (ofLatEl ⊤) x ≤ d (s a) - d ⊤ := by
  have statement_eq_proof_type : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv hvAux => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans hvAux)]
  constructor
  · have e₁ := mulEqIntegral_3 anti max h₂
    have e₂ := mulEqIntegral_3 x.anti (topGtMatrix x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : cPair (ofLatEl (s R)) x ≤ R * val (s R) := by
      refine (matBd49 _ (y := const R) fun b => ?_).trans_eq (by rw [matE, matEqMul, matIdEq])
      rcases le_or_gt b R with h | h
      · rw [constEqTop2 h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [statement_eq_proof_type a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, CRL.val_bot] at h₃
    linarith
  · have e₁ := mulEqIntegral_3 anti max h₁.le
    have e₂ := mulEqIntegral_3 x.anti (topGtMatrix x) h₁.le
    rw [statement_eq_proof_type (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]
/-- 由多项式不等式推出radius的上界。 -/
theorem memStepLe (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) : radius x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, cPair (ofLatEl (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (matrixBound_129 hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, matEqZero16, hd.bot]
  have neg : ∀ a ≤ 0, cPair (ofLatEl (x.step a)) x - cPair (ofLatEl ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (matrixBound_129 hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), cPair (x.discretize δ 0 hδ) x ≤ B * radius (x.discretize δ 0 hδ) := fun δ hδ => by
    rw [degTopGt]
    refine (degEqPairEqLe (matEqZero16 x) hd.bot (hx.rangeInlBound_2 hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.rangeInlBound_2 hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.discretize (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (distLeMul _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(totalRank L)
  have sq : cPair x x ≤ B * radius x := le_of_tendsto_of_tendsto'
    (((contGtMat.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [matEqPow] at sq
  nlinarith [le_abs_self B, valNN x, abs_nonneg B]
end Cut
/-- 由线性关系推出IntegrableOn等条件同时成立。 -/
theorem integrableOnGtIoi_10 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → L2F L} (hx : ∀ n, radius (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (totalRank L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have measGt : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => strictMonotoneLe (ht h)
  have eNNRealLeB : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (radius (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (valNN _) (hx n) 2)))
  refine ⟨eNNRealLeB (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (measGt _ (x n).anti))
    (measurable_id.mul (measGt _ anti)) (fun a ha => mul_nonneg ha.le (padicNonneg _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => ioiLeReal _, ?_⟩
  have neg := eNNRealLeB (fun n a => a * (totalRank L - val ((x n).step (-a)))) (fun a => a * (totalRank L - val (s (-a))))
    (fun n => measurable_id.mul (((measGt _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((measGt _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (leTopNonnegLe _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => ioiLeReal2 _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg
section Max
variable (hd : SublatticeBotMemTopMemIioData P d) {h : L2F L} (max : ∀ a, IioCond P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB
/-- 用外延性验证cPair的上界。 -/
theorem matrixBound_172 {S : L} (hS : S ∈ P) : d S ≤ cPair (ofLatEl S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => strictMonotoneLe (inf_le_inf_left S (h.anti e))
  have botBotGt : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := RLat.val_sup_add_val_inf (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := subLeIntegral (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) botBotGt
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (strictMonotoneLe inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (padicNonneg (S ⊓ h.step n))
    have hAddEqZero : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, padicNonneg S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (RLat.val_sup_add_val_inf S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable hAddEqZero.intervalIntegrable, h₆]
    linarith
  have lim := (((tendstoGtStep6 h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (intgGtStep S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← stepE3] at lim
  exact ge_of_tendsto' lim bound
omit hB in
/-- 由线性关系推出cPair的上界。 -/
theorem matrixLeStep_4 (a : ℝ) : cPair (ofLatEl (h.step a)) h ≤ d (h.step a) := by
  have lim := (((tendstoGtStep6 h).sqrt).const_mul (radius h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := mulEqIntegral_3 h.anti max hn
  have e₂ := mulEqIntegral_3 h.anti (topGtMatrix h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := matBd113 (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (padicNonneg (h.step n))
  rw [hd.bot, CRL.val_bot] at h₃
  linarith
end Max
/-- 改写后证明乘积的上界。 -/
theorem mulBoundAux_101 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (ofLatEl S) (rangeStep_5 S) fun a => by rw [stepEqBot2]; split_ifs <;> assumption
  rwa [stepIocEq h0, ← Real.sqrt_sq (valNN _), pow5] at this
/-- 用外延性验证所需的h存在。 -/
theorem SublatticeBotMemTopMemIioData.filterEqLim (hd : SublatticeBotMemTopMemIioData P d) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) :
    ∃ h : L2F L, (∀ S ∈ P, d S ≤ cPair (ofLatEl S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = cPair (ofLatEl (h.step a)) h) ∧
      radius h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.evalEqTotalDeg
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → L2F L := fun n => .ofIsFil _ (readGt2 anti left (pos n).le)
  have exComputableCase : ∀ n, LowS (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, radius (x n) ≤ |B| := fun n => memStepLe hd anti max (exComputableCase n) (mid n) (pos n) hB
  have int := integrableOnGtIoi_10 anti norm mid
  let h : L2F L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ cPair (ofLatEl S) h := fun S hS =>
    matrixBound_172 (h := h) hd max (fun _ => mulBoundAux_101 hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (matrixLeStep_4 (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.truncate (n + 1 : ℕ) = x n := fun n => by
    refine L2F.ext (funext fun a => ?_)
    rw [stepE, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((tendstoGtDist2 h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))
end ValBotLiminfLe
end APF
end
end

/- P.M26543 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial
/-- 以乘积定义mvPolyAux_221。 -/
def mvPolyAux_221 {K : Type} [Field K] {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    MvPolynomial (Fin 2) K :=
  C g₀ * ∏ w ∈ Finset.univ.erase v, (X 1 - C (θ w) * X 0)
/-- 要求所需的h存在。 -/
def InjectiveMvPolyCond_2 : Prop :=
  ∀ (K : Type) [Field K] (q C N : ℕ) (g₀ : K) (θ : Fin q → K), 1 ≤ q → g₀ ≠ 0 →
      Function.Injective θ → q * C ≤ N →
    ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous N →
      ∃ h : Fin q → MvPolynomial (Fin 2) K, (∀ v, (h v).IsHomogeneous (N - (q - 1) * C)) ∧
        P = ∑ v, h v * mvPolyAux_221 g₀ θ v ^ C
end Arithmetic.HomogSquarefreeCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open Finset
section OneVariable
open Polynomial
variable {K : Type} [Field K]
/-- 分情形证明所需的r存在。 -/
theorem natDegreeEqUniv {q : ℕ} (e N : ℕ) (θ : Fin q → K) (v₀ : Fin q)
    (hθ : Function.Injective θ) (hN : q * e ≤ N) (p : K[X]) (hp : p.natDegree ≤ N) :
    ∃ r : Fin q → K[X], (∀ v, (r v).natDegree ≤ N - (q - 1) * e) ∧
      p = ∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e := by
  classical
  have : Nonempty (Fin q) := ⟨v₀⟩
  have hq : 1 ≤ q := Fin.pos v₀
  have hqe : (q - 1) * e + e = q * e := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega]
    ring
  set L : Fin q → K[X] := fun w => (X - C (θ w)) ^ e
  have hmonAux : ∀ w, (L w).Monic := fun w => (monic_X_sub_C _).pow _
  have hCastRingHomEqBy : ∀ w, (L w).natDegree = e := fun w => by simp [L]
  have hcop : Pairwise (Function.onFun IsCoprime L) := fun a b hab =>
    (pairwise_coprime_X_sub_C hθ hab).pow
  obtain ⟨μ, hμ⟩ := exists_sum_eq_one_iff_pairwise_coprime'.mpr hcop
  set f : Fin q → K[X] := fun v => ∏ w ∈ univ.erase v, L w
  have hμ' : ∑ v, μ v * f v = 1 := by simpa [f, Finset.compl_singleton] using hμ
  have hMonicEqMonicProdOfMonic_2 : ∀ v, (f v).Monic := fun v => monic_prod_of_monic _ _ fun w _ => hmonAux w
  have hfdegCore : ∀ v, (f v).natDegree = (q - 1) * e := fun v => by
    rw [natDegree_prod_of_monic _ _ fun w _ => hmonAux w]
    simp [hCastRingHomEqBy, Finset.card_erase_of_mem]
  have hF : ∀ v, L v * f v = ∏ w, L w := fun v => Finset.mul_prod_erase _ _ (mem_univ v)
  set R : Fin q → K[X] := fun v => (Polynomial.modByMonic (p * μ v) (L v))
  set Q : Fin q → K[X] := fun v => (p * μ v) /ₘ L v
  set S : K[X] := (∑ v, Q v) * L v₀
  set r : Fin q → K[X] := fun v => R v + if v = v₀ then S else 0
  have hsum : p = ∑ v, r v * f v := by
    calc p = p * ∑ v, μ v * f v := by rw [hμ', mul_one]
      _ = ∑ v, (p * μ v) * f v := by
            rw [Finset.mul_sum]
            simp only [mul_assoc]
      _ = ∑ v, (R v + L v * Q v) * f v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [modByMonic_add_div]
      _ = ∑ v, R v * f v + (∑ v, Q v) * ∏ w, L w := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← hF v]; ring
      _ = ∑ v, r v * f v := by
            simp only [r, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', mem_univ, ite_true, S, ← hF v₀]
            ring
  have hDegreeLeMul : ∀ v, (R v).natDegree + (q - 1) * e ≤ N := fun v => by
    by_cases h0 : R v = 0
    · rw [h0, natDegree_zero]; omega
    · have := natDegree_lt_natDegree h0 (degree_modByMonic_lt (p * μ v) (hmonAux v))
      rw [hCastRingHomEqBy] at this
      omega
  refine ⟨r, fun v => ?_, hsum⟩
  by_cases hvAux : v = v₀
  · subst hvAux
    have hrestA : r v * f v = p - ∑ w ∈ univ.erase v, R w * f w := by
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [hsum]
      rw [← Finset.add_sum_erase _ _ (mem_univ v)]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [r, Finset.ne_of_mem_erase hw]
    have hle : (r v * f v).natDegree ≤ N := by
      rw [hrestA]
      refine (natDegree_sub_le _ _).trans (max_le hp ?_)
      refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
      exact (natDegree_mul_le).trans (by rw [hfdegCore]; exact hDegreeLeMul w)
    by_cases h0 : r v = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · rw [natDegree_mul h0 (hMonicEqMonicProdOfMonic_2 v).ne_zero, hfdegCore] at hle
      omega
  · have : r v = R v := by simp [r, hvAux]
    rw [this]
    have := hDegreeLeMul v
    omega
end OneVariable
open MvPolynomial
variable {K : Type} [Field K]
/-- 取mvPolyPoly_5为aeval ![1, Polynomial.X]。 -/
def mvPolyPoly_5 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![1, Polynomial.X]
/-- 以求和定义aevalEq_19。 -/
def aevalEq_19 (M : ℕ) : Polynomial K →ₗ[K] MvPolynomial (Fin 2) K where
  toFun p := ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i
  map_add' p p' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum, smul_eq_C_mul, mul_assoc]
/-- 由定义得aevalEq_19恒等式。 -/
theorem aevalEqEqRange (M : ℕ) (p : Polynomial K) :
    aevalEq_19 M p = ∑ i ∈ range (M + 1), C (p.coeff i) * X 0 ^ (M - i) * X 1 ^ i := rfl
/-- 由整数约束推出aevalEq_19。 -/
theorem aevalEqHomog (M : ℕ) (p : Polynomial K) : (aevalEq_19 M p).IsHomogeneous M := by
  rw [aevalEqEqRange]
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have := ((isHomogeneous_C (Fin 2) (p.coeff i)).mul
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) (M - i))).mul
    (isHomogeneous_X_pow (R := K) (1 : Fin 2) i)
  convert this using 1
  omega
/-- 改写后证明mvPolyPoly_5恒等式。 -/
theorem aevalEqEqP {M : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ M) :
    mvPolyPoly_5 (aevalEq_19 M p) = p := by
  rw [aevalEqEqRange, map_sum]
  conv_rhs => rw [p.as_sum_range' (M + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mvPolyPoly_5, Polynomial.C_mul_X_pow_eq_monomial]
/-- 改写后证明mvPolyPoly_5的上界。 -/
theorem aevalEqLeM (M : ℕ) (p : Polynomial K) :
    (mvPolyPoly_5 (aevalEq_19 M p)).natDegree ≤ M := by
  rw [aevalEqEqRange, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simpa [mvPolyPoly_5, Polynomial.C_eq_algebraMap] using
    (Polynomial.natDegree_C_mul_X_pow_le (p.coeff i) i).trans hi'
/-- 由整数约束推出aevalEq_19恒等式。 -/
theorem aevalEqEqP_2 {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    aevalEq_19 M (mvPolyPoly_5 P) = P := by
  classical
  conv_rhs => rw [P.as_sum]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegAux : d 0 + d 1 = M := by
    have := hP (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [Fin.sum_univ_two] using this
  have hMonomialEqPoly : mvPolyPoly_5 (monomial d (P.coeff d)) =
      Polynomial.C (P.coeff d) * Polynomial.X ^ (d 1) := by
    simp [mvPolyPoly_5, aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
        Polynomial.C_eq_algebraMap]
  rw [hMonomialEqPoly, aevalEqEqRange, Finset.sum_eq_single (d 1)]
  · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      show M - d 1 = d 0 by omega, mul_assoc]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h
/-- 改写后证明mvPolyPoly_5的上界。 -/
theorem natDegreeLeTotalDegree_2 {M : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous M) :
    (mvPolyPoly_5 P).natDegree ≤ M := by
  rw [← aevalEqEqP_2 hP]
  exact aevalEqLeM M _
/-- 化简后证明mvPolyPoly_5恒等式。 -/
theorem polynomialEq_102 {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    mvPolyPoly_5 (mvPolyAux_221 g₀ θ v) =
      Polynomial.C g₀ * ∏ w ∈ univ.erase v, (Polynomial.X - Polynomial.C (θ w)) := by
  simp [mvPolyPoly_5, mvPolyAux_221, map_prod, Polynomial.C_eq_algebraMap]
/-- 化简后证明mvPolyAux_221。 -/
theorem isHomogeneousAux_57 {q : ℕ} (g₀ : K) (θ : Fin q → K) (v : Fin q) :
    (mvPolyAux_221 g₀ θ v).IsHomogeneous (q - 1) := by
  have hlinAux : ∀ w, (X 1 - C (θ w) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := fun w =>
    (isHomogeneous_X K 1).sub (by simpa using (isHomogeneous_C (Fin 2) (θ w)).mul
                                    (isHomogeneous_X K 0))
  have := (isHomogeneous_C (Fin 2) g₀).mul (IsHomogeneous.prod (univ.erase v)
      (fun w => X 1 - C (θ w) * X 0) (fun _ => 1) fun w _ => hlinAux w)
  unfold mvPolyAux_221
  convert this using 1
  simp [Finset.card_erase_of_mem]
/-- 由整数约束推出该结论。 -/
theorem mvPolyAevalEq_2 : InjectiveMvPolyCond_2 := by
  intro K _ q e N g₀ θ hq hg₀ hθ hN P hP
  classical
  set v₀ : Fin q := ⟨0, hq⟩
  obtain ⟨r, hr, hsum⟩ := natDegreeEqUniv e N θ v₀ hθ hN (mvPolyPoly_5 P)
    (natDegreeLeTotalDegree_2 hP)
  set h : Fin q → MvPolynomial (Fin 2) K :=
    fun v => aevalEq_19 (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v) with hh
  refine ⟨h, fun v => aevalEqHomog _ _, ?_⟩
  have hdegAux : ∀ v, (Polynomial.C (g₀ ^ e)⁻¹ * r v).natDegree ≤ N - (q - 1) * e := fun v =>
    (Polynomial.natDegree_C_mul_le _ _).trans (hr v)
  have hRHSCore : (∑ v, h v * mvPolyAux_221 g₀ θ v ^ e).IsHomogeneous N := by
    refine IsHomogeneous.sum _ _ _ fun v _ => ?_
    have := (aevalEqHomog (N - (q - 1) * e) (Polynomial.C (g₀ ^ e)⁻¹ * r v)).mul
      ((isHomogeneousAux_57 g₀ θ v).pow e)
    convert this using 1
    have : (q - 1) * e ≤ q * e := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  rw [← aevalEqEqP_2 hP, ← aevalEqEqP_2 hRHSCore]
  congr 1
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hNeA : g₀ ^ e ≠ 0 := pow_ne_zero _ hg₀
  rw [map_mul, map_pow, hh, aevalEqEqP (hdegAux v), polynomialEq_102, mul_pow,
    Finset.prod_pow, ← Polynomial.C_pow, mul_comm (Polynomial.C (g₀ ^ e)⁻¹) (r v), mul_assoc,
    ← mul_assoc (Polynomial.C (g₀ ^ e)⁻¹), ← Polynomial.C_mul, inv_mul_cancel₀ hNeA, Polynomial.C_1,
    one_mul]
end Arithmetic.HomogSquarefreeCond
end
end
end

/- P.M79885 -/
/- 追踪维特向量运算对加权滤过的影响。 -/
section
section
open Polynomial
namespace Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc
section Weights
open MvPolynomial
variable (p : ℕ) [Fact p.Prime]
/-- 用归纳法证明该结论。 -/
theorem isWeightedHomogeneous_4 {σ : Type} (w : σ → ℕ) (e : ℕ)
    (F R : ℕ → MvPolynomial σ ℤ) (hF : ∀ n, bind₁ F (wittPolynomial p ℤ n) = R n)
    (hR : ∀ n, IsWeightedHomogeneous w (R n) (e * p ^ n)) (n : ℕ) :
    IsWeightedHomogeneous w (F n) (e * p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hsum : bind₁ F (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ F), bind₁_X_right]
  rw [hF, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hsum
  have hlowAux : IsWeightedHomogeneous w (∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i)) (e * p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((ih i hi').pow (p ^ (n - i)))
    convert h using 1
    rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  have heq : MvPolynomial.C ((p : ℤ) ^ n) * F n = R n - ∑ i ∈ Finset.range n,
      MvPolynomial.C ((p : ℤ) ^ i) * F i ^ p ^ (n - i) := by
    rw [hsum]
    ring
  have htop : MvPolynomial.C ((p : ℤ) ^ n) * F n ∈ weightedHomogeneousSubmodule ℤ w
      (e * p ^ n) := by
    rw [heq]
    exact Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr (hR n))
      ((mem_weightedHomogeneousSubmodule ℤ w _ _).mpr hlowAux)
  intro m hm
  apply (mem_weightedHomogeneousSubmodule ℤ w _ _).mp htop
  rw [MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm
/-- 按条件分段定义arithAllDegreesForm_10。 -/
def arithAllDegreesForm_10 (δ ε : ℕ) : Fin 2 × ℕ → ℕ := fun x => (if x.1 = 0 then δ else ε) * p ^ x.2
omit [Fact p.Prime] in
/-- 改写后证明rename。 -/
theorem isWeightedHomogeneousEqPow (δ ε : ℕ) (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithAllDegreesForm_10 p δ ε) (rename (Prod.mk b) (wittPolynomial p ℤ n))
      ((if b = 0 then δ else ε) * p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, rename_C, map_pow (rename (Prod.mk b)), rename_X]
  have h := (isWeightedHomogeneous_C (arithAllDegreesForm_10 p δ ε) ((p : ℤ) ^ i)).mul
    ((isWeightedHomogeneous_X ℤ (arithAllDegreesForm_10 p δ ε) (b, i)).pow (p ^ (n - i)))
  convert h using 1
  simp only [arithAllDegreesForm_10]
  rw [zero_add, smul_eq_mul, mul_left_comm, ← pow_add, Nat.sub_add_cancel hi']
/-- 改写后证明WittVector.wittAdd。 -/
theorem isWeightedHomogeneousWittVector_2 (δ n : ℕ) :
    IsWeightedHomogeneous (arithAllDegreesForm_10 p δ δ) (WittVector.wittAdd p n) (δ * p ^ n) := by
  refine isWeightedHomogeneous_4 p (arithAllDegreesForm_10 p δ δ) δ (WittVector.wittAdd p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) + rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 + X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_add, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogeneousEqPow p δ δ 0 n
    have h1 := isWeightedHomogeneousEqPow p δ δ 1 n
    rw [ite_self] at h0 h1
    exact h0.add h1
/-- 改写后证明WittVector.wittMul。 -/
theorem isWeightedHomogeneousWittVector (δ ε n : ℕ) :
    IsWeightedHomogeneous (arithAllDegreesForm_10 p δ ε) (WittVector.wittMul p n) ((δ + ε) * p ^ n) := by
  refine isWeightedHomogeneous_4 p (arithAllDegreesForm_10 p δ ε) (δ + ε)
      (WittVector.wittMul p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 * X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_mul, bind₁_X_right, bind₁_X_right]
  · have h0 := isWeightedHomogeneousEqPow p δ ε 0 n
    have h1 := isWeightedHomogeneousEqPow p δ ε 1 n
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by decide)] at h1
    rw [add_mul]
    exact h0.mul h1
variable {p} {σ k : Type} [CommRing k]
end Weights
end Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc
end
end

/- P.M31342 -/
/- 多项式除法的加权支集界沿用已导入的 Arithmetic.WittVan.asSumMem。 -/

/- P.M90617 -/
/- 消元所需的支集与理想引理已由同一命名空间的 leftNeZeroRightNeZeroMul2 和 idealSubsetSpan 给出。 -/
