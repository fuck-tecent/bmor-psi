import Conjectures.Goldbach.AlreadRationalInjection.Foundation.FieldTransfer3
import Conjectures.Goldbach.AlreadRationalInjection.VanishingInputs
import Conjectures.Goldbach.AlreadRationalInjection.IdealNormBounds

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
逐层估计辅助常数，累积各步骤的幂塔开销。研究维特坐标多项式的求值及平移。设定根基、幂塔和高度的记号。用素分解及无穷位估计理想的对数范数。
-/

/- P.M71997 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix
variable {K : Type} [Field K]
/-- 逐步推得abv的上界。 -/
theorem abvLeFactorial (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, abv (A i j) ≤ c) :
    abv A.det ≤ k n.factorial * c ^ n := by
  rw [Matrix.det_apply]
  have h := hk (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => Equiv.Perm.sign σ • ∏ i, A (σ i) i) (c ^ n) (pow_nonneg hc n) (fun σ _ => by
      rw [abv.map_units_int_smul, abv.map_prod]
      calc ∏ i, abv (A (σ i) i) ≤ ∏ _i : Fin n, c :=
            Finset.prod_le_prod₀ (fun i _ => abv.nonneg _) (fun i _ => hA _ _)
        _ = c ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
/-- 整理多项式得乘积的上界。 -/
theorem abvLeFactorial_2 (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (hk0Aux : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hA : ∀ i j, abv (A i j) ≤ c) (x : Fin n → K)
    {Y : ℝ} (hY0Aux : 0 ≤ Y) (hY : ∀ i, abv ((A *ᵥ x) i) ≤ Y) (i : Fin n) :
    abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n) * Y := by
  classical
  have hM : (0 : ℝ) ≤ max 1 c := le_max_of_le_left zero_le_one
  have hadj : ∀ a b, abv (A.adjugate a b) ≤ k n.factorial * max 1 c ^ n := by
    intro a b
    rw [Matrix.adjugate_apply]
    refine abvLeFactorial abv k hk _ hM fun r s => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · rw [Pi.single_apply]
      split_ifs
      · rw [abv.map_one]; exact le_max_left _ _
      · rw [abv.map_zero]; exact hM
    · exact (hA r s).trans (le_max_right _ _)
  have periodPair : A.adjugate *ᵥ (A *ᵥ x) = A.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heq : A.det * x i = ∑ j, A.adjugate i j * (A *ᵥ x) j := by
    have h := congrFun periodPair i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    rfl
  have hB : 0 ≤ k n.factorial * max 1 c ^ n * Y :=
    mul_nonneg (mul_nonneg (hk0Aux _) (pow_nonneg hM _)) hY0Aux
  have h := hk (Finset.univ : Finset (Fin n)) (fun j => A.adjugate i j * (A *ᵥ x) j) _ hB
    (fun j _ => by
      rw [abv.map_mul]
      exact mul_le_mul (hadj i j) (hY j) (abv.nonneg _) (mul_nonneg (hk0Aux _) (pow_nonneg hM _)))
  rw [Finset.card_univ, Fintype.card_fin, ← heq, abv.map_mul] at h
  calc abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n * Y) := h
    _ = k n * (k n.factorial * max 1 c ^ n) * Y := by ring
/-- 用反证法证明所需的fr存在。 -/
theorem existsInjectiveRange {q n : ℕ} (hnq : n ≤ q) (g : Fin q → ℝ) :
    ∃ fr : Fin n → Fin q, Function.Injective fr ∧ ∀ j, j ∉ Set.range fr → ∀ i, g (fr i) ≤ g j := by
  refine ⟨fun i => Tuple.sort g (Fin.castLE hnq i), fun a b h => ?_, fun j hj i => ?_⟩
  · exact Fin.castLE_injective hnq ((Tuple.sort g).injective h)
  · have hm : n ≤ ((Tuple.sort g).symm j : ℕ) := by
      by_contra hlt
      push_neg at hlt
      refine hj ⟨⟨_, hlt⟩, ?_⟩
      show Tuple.sort g (Fin.castLE hnq ⟨_, hlt⟩) = j
      rw [show Fin.castLE hnq ⟨_, hlt⟩ = (Tuple.sort g).symm j from Fin.ext rfl]
      exact Equiv.apply_symm_apply _ _
    have hle : Fin.castLE hnq i ≤ (Tuple.sort g).symm j := by
      rw [Fin.le_iff_val_le_val]
      exact le_trans (le_of_lt i.2) hm
    have h := Tuple.monotone_sort g hle
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
/-- 由线性关系推出对数的上界。 -/
theorem logBound_150 (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (hk0Aux : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K) (x : Fin n → K) (hx : x ≠ 0)
    (hOneLeLog : ∀ j, L j ⬝ᵥ x ≠ 0) (fr : Fin n → Fin q) (hfr : Function.Injective fr)
    (hsmImpl : ∀ j, j ∉ Set.range fr → ∀ i, abv (L (fr i) ⬝ᵥ x) ≤ abv (L j ⬝ᵥ x))
    (hD : 0 < abv (Matrix.of fun i j => L (fr i) j).det) (hκ : 0 < k n * k n.factorial) :
    ∑ j, Real.log ((⨆ i, abv (x i)) * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ∑ i, Real.log ((⨆ i', abv (x i')) / abv (L (fr i) ⬝ᵥ x)) +
        ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, ⨆ i, abv (L j i))) +
        ((q - n : ℕ) : ℝ) * (Real.log (k n * k n.factorial) -
          Real.log (abv (Matrix.of fun i j => L (fr i) j).det)) := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (fr i) j with hAEqAdd
  set rangeIoiDivisorsImage_2 : ℝ := ⨆ i, abv (x i) with abvAux
  set M : ℝ := max 1 (⨆ j, ⨆ i, abv (L j i)) with hMdefA
  set κ : ℝ := k n * k n.factorial with hLog6
  set D : ℝ := abv A.det with den12
  have isIntegralAux_183 : 0 < rangeIoiDivisorsImage_2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [abvAux]
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (x i))) i)
  have hL0Aux : ∀ j, L j ≠ 0 := fun j h => hOneLeLog j (by rw [h, zero_dotProduct])
  have hNlt : ∀ j, 0 < ⨆ i, abv (L j i) := by
    intro j
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hL0Aux j)
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i)
  have hAbvEq_3 : ∀ j, (⨆ i, abv (L j i)) ≤ M := fun j => by
    rw [hMdefA]
    exact le_max_of_le_right (le_ciSup (Finite.bddAbove_range (fun j => ⨆ i, abv (L j i))) j)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0Aux : 0 < M := lt_of_lt_of_le one_pos hM1
  have hNormLeX : ∀ j i, abv (L j i) ≤ M := fun j i =>
    (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i).trans (hAbvEq_3 j)
  have hpos : ∀ j, 0 < abv (L j ⬝ᵥ x) := fun j => abv.pos (hOneLeLog j)
  have hsplit : ∀ j, Real.log (rangeIoiDivisorsImage_2 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      Real.log (rangeIoiDivisorsImage_2 / abv (L j ⬝ᵥ x)) + Real.log (⨆ i, abv (L j i)) := by
    intro j
    rw [mul_div_right_comm, Real.log_mul (div_pos isIntegralAux_183 (hpos j)).ne' (hNlt j).ne']
  have hframe : ∀ j, Real.log (rangeIoiDivisorsImage_2 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log (rangeIoiDivisorsImage_2 / abv (L j ⬝ᵥ x)) + Real.log M := by
    intro j
    rw [hsplit j]
    linarith [Real.log_le_log (hNlt j) (hAbvEq_3 j)]
  have hotherImpl : ∀ j, j ∉ Set.range fr → Real.log (rangeIoiDivisorsImage_2 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log M + (Real.log κ + n * Real.log M - Real.log D) := by
    intro j hj
    have hcrAux : ∀ i, D * abv (x i) ≤ κ * M ^ n * abv (L j ⬝ᵥ x) := by
      intro i
      have h := abvLeFactorial_2 abv k hk0Aux hk A (c := M) (fun a b => hNormLeX (fr a) b) x
        (abv.nonneg _) (fun a => hsmImpl j hj a) i
      rw [max_eq_right hM1] at h
      calc D * abv (x i) ≤ k n * (k n.factorial * M ^ n) * abv (L j ⬝ᵥ x) := h
        _ = κ * M ^ n * abv (L j ⬝ᵥ x) := by rw [hLog6]; ring
    have hAbvEqBy : rangeIoiDivisorsImage_2 ≤ κ * M ^ n * abv (L j ⬝ᵥ x) / D := by
      rw [abvAux]
      exact ciSup_le fun i => (le_div_iff₀ hD).mpr (by rw [mul_comm]; exact hcrAux i)
    have h1 : rangeIoiDivisorsImage_2 / abv (L j ⬝ᵥ x) ≤ κ * M ^ n / D := by
      rw [div_le_div_iff₀ (hpos j) hD]
      exact (le_div_iff₀ hD).mp hAbvEqBy
    have h2 : Real.log (rangeIoiDivisorsImage_2 / abv (L j ⬝ᵥ x)) ≤ Real.log κ + n * Real.log M - Real.log D := by
      have h3 := Real.log_le_log (div_pos isIntegralAux_183 (hpos j)) h1
      rwa [Real.log_div (mul_pos hκ (pow_pos hM0Aux n)).ne' hD.ne', Real.log_mul hκ.ne' (pow_pos hM0Aux n).ne',
        Real.log_pow] at h3
    rw [hsplit j]
    linarith [Real.log_le_log (hNlt j) (hAbvEq_3 j)]
  set s : Finset (Fin q) := Finset.univ.image fr with hsdef
  have hsum : ∑ j, Real.log (rangeIoiDivisorsImage_2 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      ∑ i, Real.log (rangeIoiDivisorsImage_2 * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) +
        ∑ j ∈ sᶜ, Real.log (rangeIoiDivisorsImage_2 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) := by
    rw [← Finset.sum_add_sum_compl s, hsdef, Finset.sum_image (fun a _ b _ h => hfr h)]
  have hcard : sᶜ.card = q - n := by
    rw [Finset.card_compl, hsdef, Finset.card_image_of_injective _ hfr, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hA1 : ∑ i, Real.log (rangeIoiDivisorsImage_2 * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) ≤
      ∑ i, Real.log (rangeIoiDivisorsImage_2 / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M := by
    calc _ ≤ ∑ i, (Real.log (rangeIoiDivisorsImage_2 / abv (L (fr i) ⬝ᵥ x)) + Real.log M) :=
          Finset.sum_le_sum fun i _ => hframe (fr i)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA2 : ∑ j ∈ sᶜ, Real.log (rangeIoiDivisorsImage_2 * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) := by
    calc _ ≤ ∑ _j ∈ sᶜ, (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) :=
          Finset.sum_le_sum fun j hj => hotherImpl j fun ⟨i, hi⟩ =>
            (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum]
  calc _ ≤ (∑ i, Real.log (rangeIoiDivisorsImage_2 / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M) +
        ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) := add_le_add hA1 hA2
    _ = _ := by ring
end Arithmetic.Roth.Subspace
end
end

/- P.M78252 -/
/- 逐层估计辅助常数，累积各步骤的幂塔开销。 -/
section
namespace Arithmetic.Roth.Subspace
/-- 取kappa32为2 * d * (d + 1)。 -/
def kappa32 (d : ℕ) : ℕ := 2 * d * (d + 1)
/-- 逐点定义kappa33。 -/
def kappa33 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d
/-- 用幂运算定义kappa34。 -/
def kappa34 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))
/-- 用幂运算定义kappa35。 -/
def kappa35 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3
/-- 取kappa36为2 * d + 2。 -/
def kappa36 (d : ℕ) : ℕ := 2 * d + 2
/-- 用幂运算定义factorialAux_55。 -/
def factorialAux_55 (d : ℕ) : ℕ := 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2)
end Arithmetic.Roth.Subspace
end

/- P.M73235 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
noncomputable section
namespace Arithmetic.Roth
open scoped ENNReal
open WVD WVD.Count
/-- 要求所需的x存在。 -/
def WittVectorCond_10 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p) (fun a => WVD.ProjH.wt (WVD.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p) (fun a => (l + c) * T < WVD.ProjH.wt (WVD.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < WVD.ProjH.wt (WVD.wyA p i0) a))
    < WVD.eNNRealLeMetric (n := n) (m := m) x (WVD.wittVector_10 p) (fun _ => True)
/-- 用反证法证明WittVectorCond_10。 -/
theorem unfoldOneLePow (n q b c' l : ℕ) (hb : 8 * q * n ≤ 2 ^ b)
    (hc' : 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c') :
    WittVectorCond_10 n q (b + 1 + 2 * c') (4 ^ ((l + b + 1) / 2) - 1) l := by
  unfold WittVectorCond_10
  intro p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Impl : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtImpl⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Impl]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Impl, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Aux : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtImpl (by norm_num)
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)
end Arithmetic.Roth
end
end

/- P.M48776 -/
/- 设定根基、幂塔和高度的记号。 -/
section
namespace Corollaries
open AbcStatement
/-- 取naturalRadicalNatAbs为naturalRadical n.natAbs。 -/
def naturalRadicalNatAbs (n : ℤ) : ℕ := naturalRadical n.natAbs
/-- 要求幂为正。 -/
def PrimeCond_6 (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n
/-- 要求幂为正。 -/
def ArithAbelianHeightsCond_11 (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n
/-- 要求所需的x存在。 -/
def CorollariesCond_550 (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ n = x ^ m
/-- 要求两条件的等价刻画。 -/
def QualitativeNaturalAbcCond_2 : Prop := QualitativeNaturalAbc ↔ APF.RationalAbcWithUnspecifiedConstant
/-- 要求所需的c存在。 -/
def CorollariesCond_274 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|
/-- 要求s.1。 -/
def CorollariesCond_440 : Prop :=
  ∀ A B k : ℤ, A ≠ 0 → B ≠ 0 → k ≠ 0 →
    {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 2 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
      (s.2.2.1, s.2.2.2) ≠ (2, 2) ∧ A * (s.1 : ℤ) ^ s.2.2.1 - B * (s.2.1 : ℤ) ^ s.2.2.2 = k}.Finite
/-- 要求所需的c存在。 -/
def CorollariesCond_356 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < u → u < v → CorollariesCond_550 u → CorollariesCond_550 v →
    c * (v : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ (v : ℝ) - u
/-- 要求Int.gcd。 -/
def GcdCond_9 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    {t : ℤ × ℤ × ℤ | ∃ (x y z : ℤ) (p q r : ℕ), 0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 : ℚ) / p + 1 / q + 1 / r < 1 ∧ x * y * z ≠ 0 ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      A * x ^ p + B * y ^ q = C * z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite
/-- 要求Nat.gcd。 -/
def GcdCond_10 : Prop :=
  {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧
    Nat.gcd (Nat.gcd x y) z = 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite
/-- 要求所需的n₀存在。 -/
def GcdCond_8 : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y z : ℤ,
    x * y * z ≠ 0 → Int.gcd (Int.gcd x y) z = 1 → A * x ^ n + B * y ^ n = C * z ^ n →
      |x * y * z| = 1
/-- 要求所需的k存在。 -/
def NaturalRadicalCond_7 : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, naturalRadical (x + i) = naturalRadical (y + i)) → x = y
/-- 要求P.eval。 -/
def PolyNatDegreeCond_8 : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree →
    {s : ℤ × ℕ | P.eval s.1 = (Nat.factorial s.2 : ℤ)}.Finite
/-- 要求Nat.factorial。 -/
def FactorialCond_22 : Prop := {s : ℕ × ℕ | Nat.factorial s.1 + 1 = s.2 ^ 2}.Finite
/-- 要求所需的c存在。 -/
def LogRangeCond : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤ (((Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card : ℝ)
/-- 要求PrimeCond_6。 -/
def PrimeCondCond_28 : Prop := {n : ℕ | PrimeCond_6 n ∧ PrimeCond_6 (n + 1) ∧ PrimeCond_6 (n + 2)}.Finite
/-- 要求所需的c存在。 -/
def CorollariesCond_66 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (a : ℤ) ^ n + b ≠ 0 → c * (a : ℝ) ^ ((n : ℝ) * (1 - δ)) ≤ naturalRadicalNatAbs ((a : ℤ) ^ n + b)
/-- 要求PrimeCond_6。 -/
def PrimeCondNatAbsCond : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → {n : ℕ | PrimeCond_6 ((a : ℤ) ^ n + b).natAbs}.Finite
/-- 要求PrimeCond_6。 -/
def PrimeCondFactorialCond : Prop :=
  ∀ b : ℤ, b ≠ 0 → {n : ℕ | PrimeCond_6 ((Nat.factorial n : ℤ) + b).natAbs}.Finite
/-- 要求所需的c存在。 -/
def FibNaturalRadicalCond_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ naturalRadical (Nat.fib n)
/-- 要求PrimeCond_6。 -/
def PrimeCondFibCond : Prop := {n : ℕ | PrimeCond_6 (Nat.fib n)}.Finite
/-- 要求p.Prime。 -/
def PrimeFibCond_3 : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite
/-- 要求s.1。 -/
def RangeCond_18 : Prop :=
  {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 3 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
    ∑ i ∈ Finset.range s.2.2.1, s.1 ^ i = s.2.1 ^ s.2.2.2}.Finite
/-- 要求所需的k₀存在。 -/
def CorollariesCond_394 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℤ, ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q|
/-- 要求所需的k₀存在。 -/
def CorollariesCond_454 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k
/-- 要求所需的κ存在。 -/
def NaturalRadicalCond_9 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ a b : ℕ, 0 < a → 0 < b → naturalRadical a = naturalRadical (a + b) →
    κ * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ b
/-- 要求所需的C存在。 -/
def CoprimePrimeCond_2 : Prop :=
  ∃ C : ℝ, ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) → ((a + b : ℕ) : ℝ) ≤ Real.exp (C * y)
/-- 要求所需的n₀存在。 -/
def PrimeCond_32 : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p
/-- 要求CorollariesCond_274。 -/
def QualitativeNaturalAbcCond_12 : Prop := QualitativeNaturalAbc → CorollariesCond_274
/-- 要求CorollariesCond_440。 -/
def QualitativeNaturalAbcCond_26 : Prop := QualitativeNaturalAbc → CorollariesCond_440
/-- 要求CorollariesCond_356。 -/
def QualitativeNaturalAbcCond_23 : Prop := QualitativeNaturalAbc → CorollariesCond_356
/-- 要求GcdCond_9。 -/
def QualitativeNaturalAbcGcdCond_2 : Prop := QualitativeNaturalAbc → GcdCond_9
/-- 要求GcdCond_10。 -/
def QualitativeNaturalAbcGcdCond_3 : Prop := QualitativeNaturalAbc → GcdCond_10
/-- 要求GcdCond_8。 -/
def QualitativeNaturalAbcGcdCond : Prop := QualitativeNaturalAbc → GcdCond_8
/-- 要求NaturalRadicalCond_7。 -/
def QualitativeNaturalAbcCond_19 : Prop := QualitativeNaturalAbc → NaturalRadicalCond_7
/-- 要求PolyNatDegreeCond_8。 -/
def QualitativeNaturalAbcCond_15 : Prop := QualitativeNaturalAbc → PolyNatDegreeCond_8
/-- 要求FactorialCond_22。 -/
def QualitativeNaturalAbcFactorial : Prop := QualitativeNaturalAbc → FactorialCond_22
/-- 要求LogRangeCond。 -/
def QualitativeNaturalAbcCond_10 : Prop := QualitativeNaturalAbc → LogRangeCond
/-- 要求PrimeCondCond_28。 -/
def QualitativeNaturalAbcCond_11 : Prop := QualitativeNaturalAbc → PrimeCondCond_28
/-- 要求CorollariesCond_66。 -/
def QualitativeNaturalAbcCond_28 : Prop := QualitativeNaturalAbc → CorollariesCond_66
/-- 要求PrimeCondNatAbsCond。 -/
def QualitativeNaturalAbcCond_8 : Prop := QualitativeNaturalAbc → PrimeCondNatAbsCond
/-- 要求该结论。 -/
def QualitativeNaturalAbcCond_5 : Prop := QualitativeNaturalAbc → PrimeCondFactorialCond
/-- 要求该结论。 -/
def QualitativeNaturalAbcCond_30 : Prop := QualitativeNaturalAbc → FibNaturalRadicalCond_2
/-- 要求PrimeCondFibCond。 -/
def QualitativeNaturalAbcCond_25 : Prop := QualitativeNaturalAbc → PrimeCondFibCond
/-- 要求PrimeFibCond_3。 -/
def QualitativeNaturalAbcCond_22 : Prop := QualitativeNaturalAbc → PrimeFibCond_3
/-- 要求RangeCond_18。 -/
def QualitativeNaturalAbcRangeCond : Prop := QualitativeNaturalAbc → RangeCond_18
/-- 要求CorollariesCond_394。 -/
def QualitativeNaturalAbcCond_32 : Prop := QualitativeNaturalAbc → CorollariesCond_394
/-- 要求CorollariesCond_454。 -/
def QualitativeNaturalAbcCond_29 : Prop := QualitativeNaturalAbc → CorollariesCond_454
/-- 要求NaturalRadicalCond_9。 -/
def QualitativeNaturalAbcCond_27 : Prop := QualitativeNaturalAbc → NaturalRadicalCond_9
/-- 要求CoprimePrimeCond_2。 -/
def QualitativeNaturalAbcCond_20 : Prop := QualitativeNaturalAbc → CoprimePrimeCond_2
/-- 要求PrimeCond_32。 -/
def QualitativeNaturalAbcPrimeCond : Prop := QualitativeNaturalAbc → PrimeCond_32
end Corollaries
end

/- P.M91011 -/
/- 设定根基、幂塔和高度的记号。 -/
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
/-- 要求所需的G存在。 -/
def MvPolyIsHomogCond_15 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
/-- 要求所需的G存在。 -/
def NumFieldMvPolyCond_32 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0
/-- 汇集K、M等数据。 -/
structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0
/-- 取CarrierProjection91011为T。 -/
private abbrev CarrierProjection91011 {T : Sort*} (_ : T) := T
/-- 给出Pair.field的实例。 -/
instance instFieldProjection91011Part1 : CarrierProjection91011 @Pair.field := @Pair.field
/-- 给出Pair.charZero的实例。 -/
instance instFieldProjection91011Part2 : CarrierProjection91011 @Pair.charZero := @Pair.charZero
namespace Pair
variable (P : Pair)
/-- 逐点定义chartA。 -/
def chartA (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)
/-- 要求所需的s存在。 -/
def ChartAsIdealCond (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b)) (y : P.K) : Prop :=
  ∃ s : P.chartA b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chartA b
/-- 要求求值不等。 -/
def AevalCond_8 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.ChartAsIdealCond b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.ChartAsIdealCond b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)
/-- 逐点定义matrixDet。 -/
noncomputable def matrixDet (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.evalEqPoly j (u i) / u i).det
/-- 要求所需的t存在。 -/
def AevalCondMatrixDetCond (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.ChartAsIdealCond b q (c a)) ∧ (∀ a e i, P.AevalCond_8 b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.matrixDet (u a e)
/-- 以求和定义heightOneSpectrumVal。 -/
noncomputable def heightOneSpectrumVal {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
/-- 汇集A、fg等数据。 -/
structure SubalgebraPairData {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  singleMemAntidiagonalTupleMem : ∀ i, P.x i ∈ A
  fMembership_4 : ∀ i, f i ∈ A
/-- 要求对数高度的上界。 -/
def NumFieldFinrankCond_43 (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.SubalgebraPairData f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.fMembership_4 i⟩) / d ≤ m * P.heightOneSpectrumVal (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair
/-- 要求所需的U存在。 -/
def PairCond_2 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SubalgebraPairData f) (C : ℝ), P.NumFieldFinrankCond_43 m k U d ε fun L => C * (1 + L)
/-- 要求所需的U存在。 -/
def PairCond_4 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ ε > 0, ∃ U : P.SubalgebraPairData f, ∀ d, ∃ C : ℝ, P.NumFieldFinrankCond_43 m k U d ε fun L => C * (1 + L)
/-- 要求所需的U存在。 -/
def PairCond_3 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalCondMatrixDetCond m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SubalgebraPairData f) (C : ℝ), P.NumFieldFinrankCond_43 m k U d ε fun L => m * (L / d) + C
/-- 要求所需的U存在。 -/
def IsCMCondCurvesCond : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.AevalCondMatrixDetCond m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.SubalgebraPairData f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.heightOneSpectrumVal fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩
end AbcStatement
end

/- P.M05909 -/
/- 设定根基、幂塔和高度的记号。 -/
section
namespace Corollaries
open AbcStatement MvPolynomial
/-- 要求属于给定集合。 -/
def NoVanishingSubsum {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0
/-- 要求乘积的上界。 -/
def UnivGcdCond_3 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → NoVanishingSubsum a →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ κ
/-- 要求所需的κ存在。 -/
def CorollariesCond_249 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, UnivGcdCond_3 n κ C
/-- 要求所需的N₀存在。 -/
def UnivCond_9 : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y
/-- 要求所需的f存在。 -/
def MvPolyInjectiveCond_2 : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f
/-- 要求所需的N₀存在。 -/
def OddInjectiveCond : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N
/-- 要求Fin。 -/
def UnivGcdCond_18 : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ NoVanishingSubsum ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite
/-- 要求所需的G存在。 -/
def MvPolyIsHomogCond_97 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, ArithAbelianHeightsCond_11 (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite
/-- 要求所需的κ存在。 -/
def CorollariesCond_634 : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ UnivGcdCond_3 4 κ C
/-- 要求CorollariesCond_249。 -/
def PairCondCond_3 : Prop := PairCond_2 → CorollariesCond_249
/-- 要求UnivCond_9。 -/
def UnivCondCond_3 : Prop := CorollariesCond_249 → UnivCond_9
/-- 要求该结论。 -/
def CorollariesCond_639 : Prop := CorollariesCond_249 → MvPolyInjectiveCond_2
/-- 要求UnivGcdCond_18。 -/
def CorollariesCond_648 : Prop := CorollariesCond_634 → UnivGcdCond_18
/-- 要求MvPolyIsHomogCond_97。 -/
def CorollariesCond_630 : Prop := MvPolyIsHomogCond_15 → MvPolyIsHomogCond_97
/-- 要求UnivGcdCond_3。 -/
def CorollariesCond_603 : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → UnivGcdCond_3 n κ C → UnivGcdCond_3 n κ' C
/-- 要求Finset.univ.gcd。 -/
def UnivGcdCond_26 : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i
/-- 要求幂的上界。 -/
def UnivGcdCond_19 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → NoVanishingSubsum (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ
/-- 要求UnivGcdCond_19。 -/
def CorollariesCond_591 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → UnivGcdCond_26 → UnivGcdCond_3 n κ C → UnivGcdCond_19 n κ C
/-- 要求Fin。 -/
def UnivGcdCond_23 (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      NoVanishingSubsum (fun i => c i * x i ^ N)}.Finite
/-- 要求UnivGcdCond_23。 -/
def CorollariesCond_504 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → UnivGcdCond_19 n κ C → UnivGcdCond_23 n κ
/-- 要求所需的B存在。 -/
def PairwiseDisjointBiUnionCond : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0
/-- 要求两项恒等式。 -/
def UnivCondCond_5 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    NoVanishingSubsum a → n = 2
/-- 要求UnivCondCond_3。 -/
def CorollariesCond_562 : Prop :=
  CorollariesCond_591 → UnivGcdCond_26 → CorollariesCond_603 → PairwiseDisjointBiUnionCond → UnivCondCond_5 →
    UnivCondCond_3
/-- 要求CorollariesCond_648。 -/
def CorollariesCond_623 : Prop :=
  CorollariesCond_591 → UnivGcdCond_26 → CorollariesCond_603 → CorollariesCond_504 → CorollariesCond_648
/-- 要求幂不等。 -/
def CorollariesCond_499 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3
/-- 要求OddInjectiveCond。 -/
def CorollariesCond_576 : Prop :=
  CorollariesCond_591 → UnivGcdCond_26 → CorollariesCond_603 → PairwiseDisjointBiUnionCond → CorollariesCond_499 →
    CorollariesCond_249 → OddInjectiveCond
/-- 要求该结论。 -/
def CorollariesCond_580 : Prop := OddInjectiveCond → MvPolyInjectiveCond_2
/-- 要求naturalRadical的上界。 -/
def NaturalRadicalCond_10 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → ArithAbelianHeightsCond_11 k m → (naturalRadical m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)
/-- 要求乘积的上界。 -/
def NaturalRadicalNatAbsCond : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), naturalRadical (∏ i, u i).natAbs ≤ ∏ i, naturalRadical (u i).natAbs
/-- 要求CorollariesCond_630。 -/
def CorollariesCond_611 : Prop :=
  NaturalRadicalCond_10 → NaturalRadicalNatAbsCond → CorollariesCond_630
end Corollaries
end

/- P.M02726 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
/-- 定义tower的取值规则。 -/
def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | m + 1, n => 2 ^ tower m n
end Arithmetic.E.PosMatSubD
end

/- P.M79687 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
/-- 要求Primrec₂。 -/
def PrimrecCond : Prop := Primrec₂ fun a b : ℕ => a ^ b
/-- 要求Computable等条件同时成立。 -/
def PrimcodableComputableCond : Prop :=
  ∀ (α : Type) [Primcodable α] (f g : α → ℕ), Computable f → Computable g →
    Computable (fun x => f x + g x) ∧ Computable (fun x => f x * g x) ∧ Computable (fun x => f x ^ g x) ∧
      Computable (fun x => max (f x) (g x)) ∧ Computable (fun x => f x - g x)
/-- 要求Computable。 -/
def PrimcodableComputableCond_2 : Prop :=
  ∀ (α : Type) [Primcodable α] (f : ℕ → ℕ) (m n : α → ℕ), Computable f → Computable m → Computable n →
    Computable fun x => f^[m x] (n x)
/-- 要求Computable₂。 -/
def ComputableTowerCond : Prop := Computable₂ tower
/-- 要求幂的上界。 -/
def TowerCond_12 : Prop :=
  ∀ m m' n n' : ℕ, n ≤ tower m n ∧ (m ≤ m' → n ≤ n' → tower m n ≤ tower m' n') ∧
    tower m (tower m' n) = tower (m + m') n ∧
    ∀ a b : ℕ, a ≤ tower m n → b ≤ tower m n →
      a + b ≤ tower (m + 3) n ∧ a * b ≤ tower (m + 3) n ∧ a ^ b ≤ tower (m + 3) n
end Arithmetic.E.PosMatSubD
end

/- P.M45407 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.AbcPoly
section ContainsSpecialLinearTopCondition
variable {x y a b : ℕ}
/-- 由Nat.mul_le_mul推出乘积的上界。 -/
private theorem eNNRealBound_2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
/-- 由pow_le_pow_left推出幂的上界。 -/
private theorem powBoundAux_45 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
/-- 由h.trans推出幂的上界。 -/
private theorem xLePow3 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
/-- 由整数约束推出和式的上界。 -/
private theorem eNNRealBd (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := xLePow3 h' hab
  rw [pow_succ]
  omega
/-- 由eNNRealBd推出和式的上界。 -/
private theorem addLePow9 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := eNNRealBd h (b := 0) le_rfl (Nat.zero_le a)
end ContainsSpecialLinearTopCondition
/-- 由le推出幂的上界。 -/
private theorem indicatorE4 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 由整数约束推出towerSz的上界。 -/
theorem arithmeticLePow {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    towerSz ar7 a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [towerSz, RationalAbc.ar16, towerSz3, constConst2, RationalAbc.towerSz2]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have nlA : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have hUNotMemP : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have frame7 := powBoundAux_45 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    xLePow3 (eNNRealBd (eNNRealBound_2 (show 2 ≤ 2 ^ 1 by norm_num) (eNNRealBound_2 (show 1000 ≤ 2 ^ 10 by norm_num) frame7))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact xLePow3 (powBoundAux_45 hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : ar27 s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    xLePow3 (powBoundAux_45 hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have submodAux_24 : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : logLog c n (ar27 s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := eNNRealBound_2 (c₁.trans (eNNRealBound_2 (le_refl (2 ^ 20)) (powBoundAux_45 (indicatorE4 P) 5))) nlA
    have hd : sqrtLog (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (powLeAdd6 (eNNRealBound_2 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) nlA).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := xLePow3 (b := 2 ^ 28 * (P * n * P)) (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (eNNRealBound_2 (show 128 ≤ 2 ^ 7 by norm_num)
      (powBoundAux_45 nlA 3)) (hd.trans (indicatorE4 _))) (powBoundAux_45 hb 4)) (powBoundAux_45 hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact xLePow3 (eNNRealBound_2 (eNNRealBound_2 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (powBoundAux_45 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize logLog c n (ar27 s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := xLePow3 (b := 2 ^ 62 * W) (eNNRealBound_2 (powBoundAux_45 (eNNRealBound_2 (show 100 ≤ 2 ^ 7 by norm_num)
    (powBoundAux_45 (eNNRealBound_2 (addLePow9 hR) (powBoundAux_45 hD 2)) 3)) 200) (powBoundAux_45 (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : ar7 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    xLePow3 (powBoundAux_45 hQ _) ((Nat.mul_le_mul_left _ (maxLePow2 hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact xLePow3 (powBoundAux_45 (eNNRealBound_2 (eNNRealBound_2 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) frame7) (addLePow9 (eNNRealBound_2 (addLePow9 hL) hR))) 2)
    (by omega)
end Arithmetic.AbcPoly
end

/- P.M77983 -/
/- 研究高度估计所需的辅助条件。 -/
section
namespace Arithmetic.V.DerivationCharZeroTheory
section Defs
variable {K : Type} [Field K] [CharZero K]
/-- 要求属于给定集合。 -/
def ArithCond_47 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ
/-- 要求两项为零。 -/
def ArithCond_24 (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0
/-- 逐点定义matrixDet。 -/
noncomputable def matrixDet {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det
/-- 要求ArithCond_24等条件同时成立。 -/
def DetEqCond (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K) (T : ι → K) : Prop :=
  (∀ i, ArithCond_24 κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0
end Defs
/-- 要求所需的D存在。 -/
def CharZeroIntermediateFieldCond_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) [DecidableEq ι]
  (T : ι → K), IsTranscendenceBasis κ T → ∃ D : ι → Derivation ℚ K K, DetEqCond κ D T
/-- 要求两项为零。 -/
def CharZeroIntermediateFieldCond_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (L : Type) [Field L] [CharZero L]
  [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T → ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) →
  (∀ i, d (T i) = 0) → d = 0
/-- 要求商至多为一。 -/
def CharZeroValCond_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → d q = 0 → ∀ x : K, v (d x / x) ≤ 1
/-- 要求所需的s存在。 -/
def FamIndep : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T ∧ (∀ a ∈ A, IsIntegral (Algebra.adjoin κ (Set.range T)) a) ∧
    ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ
/-- 要求所需的q存在。 -/
def CharZeroIntermediateFieldCond_12 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T → ∀ ρ : K,
  ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧ (∀ b ∈ B, v b ≤ 1) ∧
    ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a
/-- 要求所需的O存在。 -/
def CharZeroIntermediateFieldCond_14 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ A : Subalgebra κ K, A.FG → ∀ ρ : K, ¬ IsIntegral A ρ →
  ∃ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) ∧ ρ ∉ O ∧
    ∀ δ, ArithCond_47 κ δ → ∃ E, ArithCond_24 κ E ∧ ∀ x : K, (δ - E) x / x ∈ O
/-- 要求IsIntegral。 -/
def CharZeroIntermediateFieldCond_22 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K),
  (∀ a, ArithCond_47 κ (δ a)) → (∀ E, ArithCond_24 κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), matrixDet D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      matrixDet D (ξ ∘ B) / matrixDet D (ξ ∘ B₀)))
    (matrixDet (Sum.elim δ D) ξ / matrixDet D (ξ ∘ B₀))
/-- 要求所需的B₀存在。 -/
def CharZeroDerivationCond_11 : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K), matrixDet (Sum.elim δ D) ξ ≠ 0 →
  ∃ B₀ : Fin s → Fin c ⊕ Fin s, matrixDet D (ξ ∘ B₀) ≠ 0
/-- 要求所需的c存在。 -/
def CharZeroIntermediateFieldCond_11 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (evalEqPoly : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → DetEqCond κ D (ι ∘ T) →
  ∃ (c : ℕ) (e : Fin c ⊕ Fin s ≃ Fin n) (δ : Fin c → Derivation ℚ K K) (ψ : K), ψ ≠ 0 ∧ (∀ a, ArithCond_47 κ (δ a)) ∧
    ∀ u : Fin n → K₀, matrixDet (Sum.elim δ D) (ι ∘ u ∘ e) = ψ * ι (matrixDet evalEqPoly u)
/-- 要求所需的S存在。 -/
def CharZeroIntermediateFieldCond_9 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (ι : Type) (y : ι → K) (ρ : K),
  IsIntegral (Algebra.adjoin κ (Set.range y)) ρ →
  ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A) (hρ : ρ ∈ A)
    (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
    (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) →
    w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m)
/-- 要求所需的ψ存在。 -/
def CharZeroIntermediateFieldCond_47 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (K₀ : Type) [Field K₀]
  [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → κ.FG → (⊤ : IntermediateField κ K).FG → ∀ (ι : K₀ →+* K) (n s : ℕ)
  (evalEqPoly : Module.Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T : Fin s → K₀) (D : Fin s → Derivation ℚ K K),
  IsTranscendenceBasis κ (ι ∘ T) → DetEqCond κ D (ι ∘ T) → ∀ (β : Type) [Finite β] (u : β → Fin n → K₀),
  ∃ (ψ : K) (S G : Finset K) (N : ℕ), ψ ≠ 0 ∧ (∀ c ∈ S, c ∈ κ) ∧ S ⊆ G ∧
    ∀ A : Subring K, (∀ g ∈ G, g ∈ A) → ∀ (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → ∀ a, matrixDet evalEqPoly (u a) ≠ 0 → ∃ (B : Fin s → Fin n) (x y : A),
        (x : K) = ψ * ι (matrixDet evalEqPoly (u a)) ∧ (y : K) = matrixDet D (ι ∘ u a ∘ B) ∧ φ y ≠ 0 ∧
        w (φ x) ≤ N * m * w (φ y) ∧ (IsNonarchimedean w → w (φ x) ≤ m * w (φ y))
/-- 要求该结论。 -/
def ArithCond_526 : Prop := CharZeroIntermediateFieldCond_5 → CharZeroValCond_2 → FamIndep → CharZeroIntermediateFieldCond_12 → CharZeroIntermediateFieldCond_14
/-- 要求该结论。 -/
def ArithCond_474 : Prop := CharZeroIntermediateFieldCond_14 → CharZeroIntermediateFieldCond_22
/-- 要求该结论。 -/
def ArithCond_515 : Prop := CharZeroIntermediateFieldCond_5 → CharZeroIntermediateFieldCond_3 → CharZeroIntermediateFieldCond_11
/-- 要求该结论。 -/
def ArithCond_518 : Prop := CharZeroIntermediateFieldCond_3 → CharZeroIntermediateFieldCond_22 → CharZeroDerivationCond_11 → CharZeroIntermediateFieldCond_11 → CharZeroIntermediateFieldCond_9 → CharZeroIntermediateFieldCond_47
/-- 用外延性验证该结论。 -/
theorem framesPlace (dual : CharZeroIntermediateFieldCond_5) (ext : CharZeroIntermediateFieldCond_3) (loc : CharZeroValCond_2) (norm : FamIndep)
    (pole : CharZeroIntermediateFieldCond_12) (minor : CharZeroDerivationCond_11) (root : CharZeroIntermediateFieldCond_9) (place : ArithCond_526) (arithmeticCond_172 : ArithCond_474)
    (contraction : ArithCond_515) (frames : ArithCond_518) : CharZeroIntermediateFieldCond_47 :=
  frames ext (arithmeticCond_172 (place dual loc norm pole)) minor (contraction dual ext) root
end Arithmetic.V.DerivationCharZeroTheory
end

/- P.M41728 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic.modularCard
/-- 要求Computable₂。 -/
def ComputableLamEqCond : Prop :=
  PrimrecCond → PrimcodableComputableCond → ∀ (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ), Computable memSupportIffCoeffSum → Computable kf →
    Computable₂ fun d t => powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
/-- 要求Computable₂。 -/
def ComputableMatrixCond_7 : Prop :=
  PrimrecCond → PrimcodableComputableCond → ∀ cF J Q : ℕ → ℕ → ℕ, Computable₂ cF → Computable₂ J → Computable₂ Q →
    Computable₂ fun d t => matrixAux_63 cF d t (J d t) (Q d t)
/-- 要求Computable。 -/
def ComputableBlockSizeCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable blockSize
/-- 要求Computable。 -/
def ComputableConstantTupleCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable ConstTuple.constantSizeC
/-- 要求Computable₂。 -/
def ComputableArithCond : Prop := PrimrecCond → PrimcodableComputableCond → Computable₂ Arithmetic.F.arithmeticAux_18
end Arithmetic.E.PosMatSubD
end

/- P.M69720 -/
/- 限制标量，将数域中的数据转回有理数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
/-- 由hm推出ComputableLamEqCond。 -/
theorem computableComputableGt_4 : ComputableLamEqCond := fun _ _ s _ _ hm hk =>
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)
/-- 由hc推出该结论。 -/
theorem computableAux_30 : ComputableMatrixCond_7 := fun _ _ _ _ _ hc hJA hQ => computableGtMatrix_2 hc Computable.fst Computable.snd hJA hQ
/-- 由coeffMemW推出该结论。 -/
theorem coeffEqComputable : ComputableBlockSizeCond := fun _ _ =>
  coeffMemW (coeffMemW (computableGtC 32) (computableGtPow (coeffEq Computable.id (computableGtC 1)) (computableGtC 2)))
    (coeffEq (coeffEq (coeffMemW (coeffMemW (computableGtC 128) (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 2)))
      (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 5))) (coeffMemW (computableGtC 16) (computableGtPow (coeffEq Computable.id (computableGtC 2)) (computableGtC 5))))
      (coeffMemW (computableGtC 16) (computableGtPow (coeffEq Computable.id (computableGtC 1)) (computableGtC 3))))
/-- 由computableGtPow推出该结论。 -/
theorem coeffEqComputable_3 : ComputableConstantTupleCond := fun _ _ =>
  computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (computableGtPow (computableGtC 2) (coeffEq Computable.id (computableGtC 4))))
/-- 由coeffMemW推出ComputableArithCond。 -/
theorem coeffEqComputable_4 : ComputableArithCond := fun _ _ =>
  coeffMemW (computableGtC 100) (coeffEq (coeffMemW (computableGtC 100) (computableGtPow (coeffEq Computable.fst (computableGtC 1)) (computableGtC 3)))
    (coeffMemW (coeffEq Computable.fst (computableGtC 1)) (computableGtPow Computable.snd (computableGtC 4))))
end Arithmetic.E.PosMatSubD
end

/- P.M34892 -/
/- 研究高度估计所需的辅助条件。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial
/-- 要求所需的p存在。 -/
def NumFieldMvPolyCond_109 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, intHt (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, CharZeroH k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroH k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intHt (eval z (u j f)) ≤ k * J) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intHt (eval z (u j f)) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResGeo.PFC p) n k (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F = 0
/-- 同时增大次数上界、除以正实数缩放权重，逐层比较生成的子模。 -/
theorem nullBound_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, smDep p (fun _ : ν => n) K 1 k ≤ smDep p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, smDep p (fun _ : ι => n) K τ x ≤ smDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupp.2 fun a ha => ?_
    have e : idlEqP p (fun l => τ l / c) a = idlEqP p τ a / c := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupp.1 h a ha) hc.le
  have rel : sm15 p K n k r ≤ sm15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))
/-- 把高度参数放大到 4k 倍并缩放权重，将一般结论归约到四分之一阈值。 -/
theorem oneLeCastCastNonneg_2 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q : ℕ} (hk : 0 < k)
    (h : IntegerPrimeVanishingCriterion ι κ φ n s (4 * k ^ 2) J₀ Q) : NumFieldMvPolyCond_109 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M hJA hz hρ hu hM hMJ
  have k1A : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hc : (0 : ℝ) < 4 * k := by positivity
  have J0A : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJA
  have hkkImpl : k ≤ 4 * k ^ 2 := by nlinarith
  have hJJ : J ≤ 4 * k * J := by nlinarith
  have castNonnegDivNonneg : ∀ {F : MvPolynomial ι ℤ}, CharZeroH k Q J F → CharZeroH (4 * k ^ 2) Q (4 * k * J) F := fun hF =>
    ⟨hF.1.trans hkkImpl, fun a => (hF.2 a).trans hJJ⟩
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M
    (hJA.trans hJJ)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨castNonnegDivNonneg (hρ i).1, (hρ i).2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨fun f => ⟨castNonnegDivNonneg (h₁ f).1, (h₁ f).2.1.trans hkkImpl, (h₁ f).2.2.1, by linarith [(h₁ f).2.2.2]⟩, h₂,
        div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
        push_cast
        field_simp
      have e₂ : ∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / (4 * k * J)) =
          (∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun f _ => by rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hMJ.trans (mul_le_mul (Nat.cast_le.2 hkkImpl) hJJ J0A (Nat.cast_nonneg _)))
  exact ⟨p, hp, hPDvdM, hkkImpl.trans_lt hkp, fun F hF' => hF F (nullBound_2 p _ n hkkImpl hc _ τ γ _ s hF')⟩
end Arithmetic.submoduleMatrix.Core
end
end
