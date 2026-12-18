import Conjectures.Goldbach.AlreadFieldsFixed.PolynomialSizeBounds
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeConstants

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 比较数域中的和式和相应的实数界，记录对数高度估计所用的非负性。 -/

/- P.M85080 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 由Submodule.span构造maxIdealMem。 -/
def maxIdealMem (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})
end Arithmetic.Roth.Subspace
end
end
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix
/-- 要求所需的π存在。 -/
def MatrixEquivCond : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0
end Arithmetic.Roth.Subspace
end
end
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Matrix Filter Topology
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
/-- 定义submodAux_213的取值规则。 -/
def submodAux_213 (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => submodAux_213 g k ⊔ K ∙ g (submodAux_213 g k)
omit [NumberField K] in
/-- 由整数约束推出维数恒等式。 -/
theorem finrankEqK (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (submodAux_213 g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := finrankEqK g hg k (by omega)
    have hNeA : submodAux_213 g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ hNeA
    have hy0 : g (submodAux_213 g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : submodAux_213 g k ⊓ K ∙ g (submodAux_213 g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (submodAux_213 g k) (K ∙ g (submodAux_213 g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h
omit [NumberField K] in
/-- 用外延性验证maxIdealMem恒等式。 -/
theorem submodEq_53 (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, maxIdealMem (fun i : Fin n => g (submodAux_213 g i.val)) k = submodAux_213 g k
  | 0, _ => by simp [maxIdealMem, submodAux_213]
  | k + 1, hk => by
    have ih := submodEq_53 g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold maxIdealMem at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl
end Arithmetic.Roth.Subspace
end
end
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField NumberField.mixedEmbedding Matrix Finset MeasureTheory
open scoped Classical Kronecker
section EtaleCoordinates_2
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
/-- 由stdBasis构造mvPolyIdeal。 -/
def mvPolyIdeal : (Fin n → K) →+ (index K × Fin n → ℝ) where
  toFun z p := (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp
/-- 由定义得mvPolyIdeal恒等式。 -/
theorem mixedEmbeddingEq (z : Fin n → K) (p : index K × Fin n) :
    mvPolyIdeal K n z p = (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1 := rfl
end EtaleCoordinates_2
section stdBasisAux
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end stdBasisAux
end Arithmetic.Roth.Subspace
end
end
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Matrix MeasureTheory Finset
/-- 由线性关系推出volume恒等式。 -/
private theorem volumeEqENNReal_4 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) =
      ENNReal.ofReal (|G.det|⁻¹ * ∏ p, (2 * ρ p)) := by
  have hdetAux : LinearMap.det (Matrix.toLin' G) = G.det := LinearMap.det_toLin' G
  rw [Measure.addHaar_preimage_linearMap _ (by rwa [hdetAux]), Real.volume_pi_Ioo, hdetAux]
  have h2 : ∀ p, ρ p - -ρ p = 2 * ρ p := fun p => by ring
  simp only [h2]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => by linarith [hρ p]),
    ← ENNReal.ofReal_mul (by positivity), abs_inv]
/-- 用反证法证明乘积的上界。 -/
theorem prodLeDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(G *ᵥ y) p| < ρ p) → y = 0) :
    ∏ p, ρ p ≤ |G.det| * ZLattice.covolume L := by
  classical
  by_contra hlt
  push_neg at hlt
  set s : Set (ι → ℝ) := Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have hdpImpl : 0 < |G.det| := abs_pos.mpr hG
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L volume hF
  have hVolumeNeTop : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hVolumeEq : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume L) := by
    rw [hcov, measureReal_def, ENNReal.ofReal_toReal hVolumeNeTop]
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' G)
  have hZLatticeEq := ZLattice.covolume_pos L volume
  have hlt2 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, volumeEqENNReal_4 G hG ρ hρ, hVolumeEq, Module.finrank_fintype_fun_eq_card,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul hZLatticeEq.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.2 hdpImpl)
          (prod_pos fun p _ => by linarith [hρ p])),
      prod_mul_distrib, prod_const, card_univ]
    have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
    have h3 : ZLattice.covolume L < |G.det|⁻¹ * ∏ p, ρ p := by
      rw [lt_inv_mul_iff₀ hdpImpl]
      exact hlt
    calc ZLattice.covolume L * 2 ^ Fintype.card ι < (|G.det|⁻¹ * ∏ p, ρ p) * 2 ^ Fintype.card ι :=
          mul_lt_mul_of_pos_right h3 h2
      _ = |G.det|⁻¹ * (2 ^ Fintype.card ι * ∏ p, ρ p) := by ring
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv hlt2
  apply hx0
  have prodMulDistribHprod : ∀ p, |(G *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 prodMulDistribHprod)
end Arithmetic.Roth.Subspace
end
end
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open Finset Matrix
/-- 化简后证明和式恒等式。 -/
theorem sumEq_203 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (t : Fin n → ℂ) (r : Fin n) :
    (M *ᵥ ∑ i, t i • x i) r = ∑ i, t i * (M *ᵥ x i) r := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]
/-- 分情形证明所需的p存在。 -/
theorem eraseEq_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ t : Fin n → ℂ, (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤ ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
  classical
  have hjn : S.card - 1 < n := by
    have h1 := S.card_le_univ
    have h2 := hS.card_pos
    simp only [Fintype.card_fin] at h1
    omega
  let u : S → (Fin (S.card - 1) → ℂ) := fun r l => (M *ᵥ x (Fin.castLE hjn.le l)) r
  have hDepPos_3 : ¬ LinearIndependent ℂ u := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h
    have h2 := hS.card_pos
    omega
  obtain ⟨c, hc, r₀, hr₀⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  haveI : Nonempty S := hS.to_subtype
  obtain ⟨p, hp⟩ := Finite.exists_max (fun r : S => ‖c r‖)
  let c' : Fin n → ℂ := fun r => if h : r ∈ S then c ⟨r, h⟩ else 0
  have hHnext : c' p = c p := by simp [c', p.2]
  have hcp : c p ≠ 0 := by
    intro h0
    have h := hp r₀
    rw [h0, norm_zero] at h
    exact hr₀ (norm_le_zero_iff.mp h)
  have hmax : ∀ r ∈ S, ‖c' r‖ ≤ ‖c' p‖ := by
    intro r hr
    have h := hp ⟨r, hr⟩
    simpa [c', hr, p.2] using h
  have hinner : ∀ i : Fin n, i.val < S.card - 1 → ∑ r ∈ S, c' r * (M *ᵥ x i) r = 0 := by
    intro i hi
    have h := congrFun hc ⟨i.val, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h
    rw [← Finset.sum_coe_sort S]
    convert h using 2 with r
    simp [c', r.2]
  refine ⟨p, p.2, fun t ht => ?_⟩
  have hrel : ∑ r ∈ S, c' r * (M *ᵥ ∑ i, t i • x i) r = 0 := by
    simp_rw [sumEq_203, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < S.card - 1
    · calc ∑ r ∈ S, c' r * (t i * (M *ᵥ x i) r) = t i * ∑ r ∈ S, c' r * (M *ᵥ x i) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hinner i hi, mul_zero]
    · simp [ht i (by omega)]
  have hsplit := Finset.add_sum_erase S (fun r => c' r * (M *ᵥ ∑ i, t i • x i) r) p.2
  rw [hrel] at hsplit
  have hneg : c' p * (M *ᵥ ∑ i, t i • x i) p =
      -∑ r ∈ S.erase p, c' r * (M *ᵥ ∑ i, t i • x i) r := by
    linear_combination hsplit
  have key : ‖c' p‖ * ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤
      ‖c' p‖ * ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    rw [← norm_mul, hneg, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax r (Finset.mem_of_mem_erase hr)) (norm_nonneg _)
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr (by rwa [hHnext]))
/-- 用归纳法证明和式的上界。 -/
theorem sumBound_79 {n : ℕ} (A : Fin n → ℝ) (k : ℕ)
    (hA : ∀ j : Fin n, k ≤ j.val → A j ≤ ∑ i : Fin n, if i.val < j.val then A i else 0)
    (j : Fin n) (hkj : k ≤ j.val) :
    A j ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
  have hB : ∀ m, k ≤ m → m ≤ n → (∑ i : Fin n, if i.val < m then A i else 0) ≤
      2 ^ (m - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
    intro m injRingHom
    induction m, injRingHom using Nat.le_induction with
    | base => intro _; simp
    | succ m injRingHom ih =>
      intro hmn
      have hm : m < n := by omega
      have htermA : ∀ i : Fin n, (if i.val < m + 1 then A i else 0) =
          (if i.val < m then A i else 0) + (if i = ⟨m, hm⟩ then A i else 0) := by
        intro i
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, hm⟩ := fun h => by subst h; simp at h1
          simp [h1, h2, show i.val < m + 1 by omega]
        · by_cases h3 : i.val = m
          · have h4 : i = ⟨m, hm⟩ := Fin.ext h3
            subst h4
            simp
          · have h2 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
            simp [h1, h2, show ¬ i.val < m + 1 by omega]
      have hsplit : (∑ i : Fin n, if i.val < m + 1 then A i else 0) =
          (∑ i : Fin n, if i.val < m then A i else 0) + A ⟨m, hm⟩ := by
        rw [Finset.sum_congr rfl (fun i _ => htermA i), Finset.sum_add_distrib]
        simp
      have h1 : A ⟨m, hm⟩ ≤ ∑ i : Fin n, if i.val < m then A i else 0 := hA ⟨m, hm⟩ injRingHom
      have h2 := ih (by omega)
      rw [hsplit, show m + 1 - k = m - k + 1 by omega, pow_succ]
      nlinarith [h1, h2]
  exact (hA j hkj).trans (hB j.val hkj j.isLt.le)
/-- 用归纳法证明MatrixEquivCond。 -/
theorem eqZeroOrPosEquiv : MatrixEquivCond := by
  intro n M x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl _, fun _ _ _ j => j.elim0⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  classical
  have hstepA := fun S hS => eraseEq_2 M x S hS
  let f : Finset (Fin n) → Fin n := fun S => if hS : S.Nonempty then (hstepA S hS).choose else 0
  have hf : ∀ S : Finset (Fin n), S.Nonempty → f S ∈ S ∧ ∀ t : Fin n → ℂ,
      (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (f S)‖ ≤ ∑ r ∈ S.erase (f S), ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    intro S hS
    simp only [f, dif_pos hS]
    exact (hstepA S hS).choose_spec
  let g : ℕ → Finset (Fin n) := fun m =>
    Nat.rec (motive := fun _ => Finset (Fin n)) Finset.univ (fun _ T => T.erase (f T)) m
  have hgs : ∀ m, g (m + 1) = (g m).erase (f (g m)) := fun _ => rfl
  have hMultisetEqNatDegreeEqCardRoots : ∀ m, (g m).card = n - m := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [hgs]
      by_cases hNeA : (g m).Nonempty
      · rw [Finset.card_erase_of_mem (hf _ hNeA).1, ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hNeA
        rw [hNeA] at ih ⊢
        simp only [Finset.erase_empty, Finset.card_empty] at ih ⊢
        omega
  have hAntitoneEqAntitoneNatOfSuccLe : Antitone g := antitone_nat_of_succ_le fun m => by
    rw [hgs]; exact Finset.erase_subset _ _
  let π₀ : Fin n → Fin n := fun j => f (g (n - 1 - j.val))
  have hNeA : ∀ j : Fin n, (g (n - 1 - j.val)).Nonempty := by
    intro j; rw [← Finset.card_pos, hMultisetEqNatDegreeEqCardRoots]; omega
  have hmem : ∀ j : Fin n, π₀ j ∈ g (n - 1 - j.val) := fun j => (hf _ (hNeA j)).1
  have hnext : ∀ j : Fin n, g (n - j.val) = (g (n - 1 - j.val)).erase (π₀ j) := by
    intro j
    rw [show n - j.val = (n - 1 - j.val) + 1 by omega]
  have hlt : ∀ i j : Fin n, i.val < j.val → π₀ i ∈ g (n - j.val) := fun i j h =>
    hAntitoneEqAntitoneNatOfSuccLe (show n - j.val ≤ n - 1 - i.val by omega) (hmem i)
  have hinj : Function.Injective π₀ := by
    intro i j hij
    by_contra hij'
    rcases Nat.lt_or_gt_of_ne (fun h => hij' (Fin.ext h)) with h | h
    · have h' := hlt i j h
      rw [hij, hnext j] at h'
      exact (Finset.mem_erase.mp h').1 rfl
    · have h' := hlt j i h
      rw [← hij, hnext i] at h'
      exact (Finset.mem_erase.mp h').1 rfl
  have himage : ∀ j : Fin n,
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).image π₀ = g (n - j.val) := by
    intro j
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact hlt i j (Finset.mem_filter.mp hi).2
    · rw [hMultisetEqNatDegreeEqCardRoots, Finset.card_image_of_injective _ hinj, Fin.card_filter_val_lt]
      omega
  have hsum : ∀ (a : Fin n → ℝ) (j : Fin n),
      ∑ r ∈ g (n - j.val), a r = ∑ i : Fin n, if i.val < j.val then a (π₀ i) else 0 := by
    intro a j
    rw [← himage j, Finset.sum_image hinj.injOn, Finset.sum_filter]
  have mulLeAdd : ∀ (j : Fin n) (t : Fin n → ℂ), (∀ i : Fin n, j.val ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ i : Fin n, if i.val < j.val then ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖ else 0 := by
    intro j t ht
    have hc : (g (n - 1 - j.val)).card - 1 = j.val := by rw [hMultisetEqNatDegreeEqCardRoots]; omega
    have h : ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ r ∈ (g (n - 1 - j.val)).erase (π₀ j), ‖(M *ᵥ ∑ i, t i • x i) r‖ :=
      (hf _ (hNeA j)).2 t (by rw [hc]; exact ht)
    rw [← hnext j, hsum (fun r => ‖(M *ᵥ ∑ l, t l • x l) r‖) j] at h
    exact h
  refine ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro k t ht j hkj
  exact sumBound_79 (fun i => ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖) k
    (fun j' hj' => mulLeAdd j' t (fun i hi => ht i (by omega))) j hkj
end Arithmetic.Roth.Subspace
end
end
end

/- P.M08586 -/
/- 通过整系数模型和范数界控制分母。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module
/-- 要求对数非负。 -/
def NumFieldLogCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscr F ∧
  (∀ B B' : ℕ, B ≤ B' → sizeMvPoly B F ≤ sizeMvPoly B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ sizeMvPoly B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscr F) ≤ sizeMvPoly B F) ∧
  ∀ B c : ℕ, c * sizeMvPoly B F ≤ sizeMvPoly (c * B) F
end Arithmetic.AllDegreesForm
end
end

/- P.M16670 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 改写后证明logRootDiscr非负。 -/
theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 由线性关系推出对数至少为一。 -/
private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith
/-- 由线性关系推出NumFieldLogCond。 -/
theorem valueNonnegUnfold_2 : NumFieldLogCond := by
  intro F _ _
  have h1 := oneLeLog_9 F
  have h0 := valueNonneg_11 F
  unfold sizeMvPoly
  refine ⟨h0, fun B B' h => by gcongr, fun B => ?_, fun B c hc => by gcongr, fun B c => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [one_le_pow₀ (n := B) h1])
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have := Nat.le_mul_of_pos_left B hc
      rw [Nat.cast_mul, mul_assoc]
      gcongr
end Arithmetic.AllDegreesForm
end

/- P.M51990 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.Superelliptic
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
def Hyperbolic (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m
/-- 要求ht的上界。 -/
def HyperbolicNumFieldCond (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * logDiscr_14 F + 200 * m ^ 2 * (l1Aux f + 1) + C
/-- 要求所需的C存在。 -/
def LeadInlCarrier : Prop := ∀ m d, ∃ C, HyperbolicNumFieldCond m d C
end Arithmetic.Superelliptic
end
end
end
