import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Defs

/-!
DL 子块 H-Glue：E1（换 j 的搬运）、E2（χ 构造）、E5（拼 μ, ν 得 DH）、F3（位上求和）。
定义全部来自 Defs 模块（namespace DLSpec，题面 let 的逐字搬运）。
-/

namespace DLGlue

noncomputable section

open DLSpec

open NumberField in
/-- 乘积公式的对数形式。 -/
theorem log_product_formula {E : Type} [Field E] [NumberField E] {l : E} (hl : l ≠ 0) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v l) +
      ∑ᶠ v : FinitePlace E, Real.log (v l) = 0 := by
  have hpos : ∀ v : FinitePlace E, 0 < v l := fun v => by
    have : v l ≠ 0 := by simpa using hl
    exact lt_of_le_of_ne (by positivity) this.symm
  have hipos : ∀ v : InfinitePlace E, 0 < v l := fun v => by
    have : v l ≠ 0 := by simpa using hl
    exact lt_of_le_of_ne (by positivity) this.symm
  have hN : (Algebra.norm ℚ l : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff).mpr hl
  have h1 : ∑ v : InfinitePlace E, v.mult * Real.log (v l) = Real.log |(Algebra.norm ℚ l : ℝ)| := by
    have := congrArg Real.log (InfinitePlace.prod_eq_abs_norm l)
    rw [Real.log_prod (fun v _ => (pow_pos (hipos v) _).ne')] at this
    simpa [Real.log_pow] using this
  have h2 : ∑ᶠ v : FinitePlace E, Real.log (v l) = -Real.log |(Algebra.norm ℚ l : ℝ)| := by
    rw [← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm hl]
    push_cast
    rw [Real.log_inv]
  rw [h1, h2]; ring


section Helpers

open HahnSeries

theorem order_eq_of_coeff_iff {R S : Type} [Zero R] [Zero S] {x : HahnSeries ℤ R} {y : HahnSeries ℤ S}
    (h : ∀ m, y.coeff m = 0 ↔ x.coeff m = 0) : y.order = x.order := by
  by_cases hx : x = 0
  · have hy : y = 0 := by
      ext m; simp [h m, hx]
    simp [hx, hy]
  · have hy : y ≠ 0 := by
      intro hy; apply hx; ext m; simpa [hy] using (h m).1 (by simp [hy])
    apply le_antisymm
    · apply order_le_of_coeff_ne_zero
      rw [Ne, h]; exact coeff_order_eq_zero.not.mpr hx
    · apply order_le_of_coeff_ne_zero
      rw [Ne, ← h]; exact coeff_order_eq_zero.not.mpr hy

theorem coeff_algebraMap_LS {F E : Type} [Field F] [Field E] [Algebra F E] (r : F) (m : ℤ) :
    ((algebraMap F (LaurentSeries E)) r).coeff m = if m = 0 then algebraMap F E r else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  simp

theorem coeff_algebraMap_LS' {F : Type} [Field F] (r : F) (m : ℤ) :
    ((algebraMap F (LaurentSeries F)) r).coeff m = if m = 0 then r else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  simp

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- 系数映到 E 后再做代换 t ↦ μ t。 -/
def rescF (μ : E) (hμ : μ ≠ 0) : LaurentSeries F →+* LaurentSeries E where
  toFun x :=
    { coeff := fun m => μ ^ m * algebraMap F E (x.coeff m)
      isPWO_support' := x.isPWO_support.mono (by
        intro m hm; simp only [Function.mem_support] at hm ⊢
        intro h0; apply hm; simp [h0]) }
  map_one' := by
    ext m
    simp only [HahnSeries.coeff_one]
    split_ifs with h <;> simp [h]
  map_mul' x y := by
    ext m
    simp only [coeff_mul, Finset.mul_sum, map_sum, map_mul]
    refine Eq.symm (Finset.sum_subset (fun gh hgh => ?_) (fun gh hgh hz => ?_)) |>.trans
      (Finset.sum_congr rfl fun gh hgh => ?_)
    · simp only [Finset.mem_antidiagonal, Function.mem_support, ne_eq] at hgh ⊢
      refine ⟨fun h => hgh.1 (by simp [h]), fun h => hgh.2.1 (by simp [h]), hgh.2.2⟩
    · by_cases h1 : x.coeff gh.1 = 0
      · simp [h1]
      · by_cases h2 : y.coeff gh.2 = 0
        · simp [h2]
        · exfalso; apply hz
          simp only [Finset.mem_antidiagonal] at hgh ⊢
          refine ⟨?_, ?_, hgh.2.2⟩ <;> simp [HahnSeries.mem_support, zpow_ne_zero _ hμ, h1, h2]
    · simp only [Finset.mem_antidiagonal] at hgh
      rw [← hgh.2.2, zpow_add₀ hμ]; ring
  map_zero' := by ext m; simp
  map_add' x y := by ext m; simp [mul_add]

@[simp] theorem rescF_coeff (μ : E) (hμ : μ ≠ 0) (x : LaurentSeries F) (m : ℤ) :
    (rescF μ hμ x).coeff m = μ ^ m * algebraMap F E (x.coeff m) := rfl

theorem rescF_order (μ : E) (hμ : μ ≠ 0) (x : LaurentSeries F) :
    (rescF μ hμ x).order = x.order :=
  order_eq_of_coeff_iff fun m => by simp [zpow_ne_zero m hμ]

theorem rescF_leadingCoeff (μ : E) (hμ : μ ≠ 0) (x : LaurentSeries F) :
    (rescF μ hμ x).leadingCoeff = μ ^ x.order * algebraMap F E x.leadingCoeff := by
  rw [leadingCoeff_eq, leadingCoeff_eq, rescF_order, rescF_coeff]

/-- U 上的 F-代数同态版本。 -/
def rescA (U : Subalgebra F (LaurentSeries F)) (μ : E) (hμ : μ ≠ 0) :
    U →ₐ[F] LaurentSeries E :=
  { (rescF μ hμ).comp U.val.toRingHom with
    commutes' := fun r => by
      ext m
      show (rescF μ hμ (algebraMap F (LaurentSeries F) r)).coeff m = _
      rw [rescF_coeff, coeff_algebraMap_LS (E := F), coeff_algebraMap_LS (E := E)]
      split_ifs with h
      · subst h; simp
      · simp }

@[simp] theorem rescA_apply (U : Subalgebra F (LaurentSeries F)) (μ : E) (hμ : μ ≠ 0) (a : U) :
    rescA U μ hμ a = rescF μ hμ a.1 := rfl

theorem idd_of {n : ℕ} {U : Subalgebra F (LaurentSeries F)} (g : ℕ) (χ : Fin n → U →ₐ[F] E)
    (v : AbsoluteValue E ℝ) (μ : E) (hμ : μ ≠ 0)
    (H : ∀ k ∈ Set.Icc (2 * g) (4 * g), k ≠ 0 → ∃ a : U, a.1.order = -(k : ℤ) ∧
      (∀ m : ℤ, v (μ ^ (k : ℤ) * (μ ^ m * algebraMap F E (a.1.coeff m))) ≤
        v (algebraMap F E a.1.leadingCoeff)) ∧
      ∀ i, v (μ ^ (k : ℤ) * χ i a) ≤ v (algebraMap F E a.1.leadingCoeff)) :
    IDD g χ v (rescA U μ hμ) μ := by
  refine ⟨hμ, fun f => ⟨rescF_order μ hμ f.1, rescF_leadingCoeff μ hμ f.1⟩, fun k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨Finsupp.single 1 1, 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finsupp.sum_single_index (by simp)]; simp
    · simp
    · simp
    · intro m
      rw [HahnSeries.coeff_one]; split_ifs <;> simp
    · intro i
      rw [Finsupp.sum_single_index (by simp)]; simp
  obtain ⟨a, hord, hco, hchi⟩ := H k hk hk0
  have ha : a.1 ≠ 0 := by
    intro h; rw [h, HahnSeries.order_zero] at hord; omega
  have hL : algebraMap F E a.1.leadingCoeff ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap F E).injective]; exact HahnSeries.leadingCoeff_ne_zero.mpr ha
  have hvL : 0 < v (algebraMap F E a.1.leadingCoeff) := v.pos hL
  set c0 : E := μ ^ (k : ℤ) / algebraMap F E a.1.leadingCoeff with hc0
  have hc0ne : c0 ≠ 0 := div_ne_zero (zpow_ne_zero _ hμ) hL
  have hcoef : ∀ m, (c0 • rescF μ hμ a.1).coeff m = c0 * (μ ^ m * algebraMap F E (a.1.coeff m)) := by
    intro m; rw [HahnSeries.coeff_smul, rescF_coeff, smul_eq_mul]
  have hordf : (c0 • rescF μ hμ a.1).order = a.1.order := by
    apply order_eq_of_coeff_iff; intro m
    rw [hcoef]; simp [hc0ne, zpow_ne_zero m hμ]
  refine ⟨Finsupp.single a c0, c0 • rescF μ hμ a.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finsupp.sum_single_index (by simp)]; rfl
  · rw [hordf, hord]
  · rw [HahnSeries.leadingCoeff_eq, hcoef, hordf, ← HahnSeries.leadingCoeff_eq, hord, hc0]
    field_simp
    rw [← zpow_add₀ hμ]; simp
  · intro m
    rw [hcoef, hc0, div_mul_eq_mul_div, map_div₀, div_le_one hvL]
    exact hco m
  · intro i
    rw [Finsupp.sum_single_index (by simp), hc0, div_mul_eq_mul_div, map_div₀, div_le_one hvL]
    exact hchi i

theorem coef_reduce {U : Subalgebra F (LaurentSeries F)} (v : AbsoluteValue E ℝ) (μ : E)
    (hμ : μ ≠ 0) (a : U) (k : ℕ) (hord : a.1.order = -(k : ℤ))
    (h : ∀ m : ℤ, -(k : ℤ) < m → v μ ^ (m + k).toNat * v (algebraMap F E (a.1.coeff m)) ≤
      v (algebraMap F E a.1.leadingCoeff)) (m : ℤ) :
    v (μ ^ (k : ℤ) * (μ ^ m * algebraMap F E (a.1.coeff m))) ≤
      v (algebraMap F E a.1.leadingCoeff) := by
  rcases lt_trichotomy m (-(k : ℤ)) with hlt | heq | hgt
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (hord ▸ hlt)]; simp
  · subst heq
    rw [← mul_assoc, ← zpow_add₀ hμ, add_neg_cancel, zpow_zero, one_mul, ← hord,
      ← HahnSeries.leadingCoeff_eq]
  · have h0 : 0 ≤ m + k := by omega
    have := h m hgt
    rw [← mul_assoc, ← zpow_add₀ hμ, add_comm (k : ℤ) m, ← Int.toNat_of_nonneg h0, zpow_natCast,
      map_mul, map_pow]
    exact this

theorem arch_delta {U : Subalgebra F (LaurentSeries F)} (w : NumberField.InfinitePlace E) (a : U)
    (k : ℕ) (hord : a.1.order = -(k : ℤ)) (ha : a.1 ≠ 0) (C R : ℝ)
    (hb : ∀ (σ : F →+* ℂ) (m : ℤ), ‖σ (a.1.coeff m)‖ ≤ C * R ^ (m - a.1.order).toNat) :
    ∃ δ > 0, ∀ μ : E, w μ ≤ δ → ∀ m : ℤ, -(k : ℤ) < m →
      w μ ^ (m + k).toNat * w (algebraMap F E (a.1.coeff m)) ≤
        w (algebraMap F E a.1.leadingCoeff) := by
  set L := w (algebraMap F E a.1.leadingCoeff) with hLdef
  have hL : 0 < L := by
    apply AbsoluteValue.pos
    rw [Ne, map_eq_zero_iff _ (algebraMap F E).injective]
    exact HahnSeries.leadingCoeff_ne_zero.mpr ha
  refine ⟨min (1 / (|R| + 1)) (L / ((|C| + 1) * (|R| + 1))), by positivity, ?_⟩
  intro μ hμ m hm
  have hn : (m + k).toNat ≠ 0 := by omega
  set n := (m + k).toNat
  have hcoef : w (algebraMap F E (a.1.coeff m)) ≤ |C| * |R| ^ n := by
    have := hb (w.embedding.comp (algebraMap F E)) m
    rw [RingHom.comp_apply, NumberField.InfinitePlace.norm_embedding_eq, hord, sub_neg_eq_add] at this
    calc _ ≤ C * R ^ n := this
      _ ≤ |C * R ^ n| := le_abs_self _
      _ = _ := by rw [abs_mul, abs_pow]
  set x := w μ
  have hx0 : 0 ≤ x := AbsoluteValue.nonneg _ _
  have hR1 : 0 < |R| + 1 := by positivity
  have hxR : x * (|R| + 1) ≤ 1 := by
    have := hμ.trans (min_le_left _ _)
    rw [le_div_iff₀ hR1] at this; linarith
  have hxL : x * (|R| + 1) ≤ L / (|C| + 1) := by
    have := hμ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hb0 : 0 ≤ x * (|R| + 1) := by positivity
  calc x ^ n * w (algebraMap F E (a.1.coeff m)) ≤ x ^ n * (|C| * |R| ^ n) :=
        mul_le_mul_of_nonneg_left hcoef (pow_nonneg hx0 n)
    _ = |C| * (x * |R|) ^ n := by ring
    _ ≤ |C| * (x * (|R| + 1)) ^ n := by gcongr; linarith
    _ ≤ |C| * (x * (|R| + 1)) := by gcongr; exact pow_le_of_le_one hb0 hxR hn
    _ ≤ |C| * (L / (|C| + 1)) := by gcongr
    _ ≤ L := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg C]

theorem finitePlace_le_one_of_isIntegral [NumberField E] (w : NumberField.FinitePlace E) {x : F}
    (hx : IsIntegral ℤ x) : w (algebraMap F E x) ≤ 1 := by
  have hy : IsIntegral ℤ (algebraMap F E x) := hx.map (IsScalarTower.toAlgHom ℤ F E)
  let z : NumberField.RingOfIntegers E := ⟨algebraMap F E x, hy⟩
  have : algebraMap F E x = algebraMap (NumberField.RingOfIntegers E) E z := rfl
  rw [this, ← NumberField.FinitePlace.norm_embedding_eq]
  exact NumberField.FinitePlace.norm_le_one E (v := w.maximalIdeal) z

theorem fin_delta [NumberField E] {U : Subalgebra F (LaurentSeries F)}
    (w : NumberField.FinitePlace E) (a : U)
    (k : ℕ) (hord : a.1.order = -(k : ℤ)) (ha : a.1 ≠ 0) (D : F) (hD : D ≠ 0)
    (hint : ∀ m : ℤ, IsIntegral ℤ (D ^ (m - a.1.order + 1).toNat * a.1.coeff m)) (μ : E)
    (hμ : w μ ≤ w (algebraMap F E D) * min 1 (w (algebraMap F E D) * w (algebraMap F E a.1.leadingCoeff)))
    (m : ℤ) (hm : -(k : ℤ) < m) :
    w μ ^ (m + k).toNat * w (algebraMap F E (a.1.coeff m)) ≤
      w (algebraMap F E a.1.leadingCoeff) := by
  set L := w (algebraMap F E a.1.leadingCoeff)
  set d := w (algebraMap F E D)
  set c := w (algebraMap F E (a.1.coeff m))
  set x := w μ
  have hn : (m + k).toNat ≠ 0 := by omega
  set n := (m + k).toNat
  have hd : 0 < d := AbsoluteValue.pos _ ((map_ne_zero _).mpr hD)
  have hL0 : 0 ≤ L := AbsoluteValue.nonneg _ _
  have hc0 : 0 ≤ c := AbsoluteValue.nonneg _ _
  have hx0 : 0 ≤ x := AbsoluteValue.nonneg _ _
  have hdc : d * (d ^ n * c) ≤ 1 := by
    have := finitePlace_le_one_of_isIntegral w (hint m)
    rw [hord, sub_neg_eq_add] at this
    have e : (m + k + 1).toNat = n + 1 := by omega
    rw [e, map_mul, map_pow, map_mul, map_pow] at this
    calc d * (d ^ n * c) = d ^ (n + 1) * c := by ring
      _ ≤ 1 := this
  set t := min 1 (d * L)
  have ht0 : 0 ≤ t := le_min zero_le_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htL : t ≤ d * L := min_le_right _ _
  have hdnc : 0 ≤ d ^ n * c := by positivity
  calc x ^ n * c ≤ (d * t) ^ n * c := by gcongr
    _ = t ^ n * (d ^ n * c) := by ring
    _ ≤ t * (d ^ n * c) := by gcongr; exact pow_le_of_le_one ht0 ht1 hn
    _ ≤ (d * L) * (d ^ n * c) := by gcongr
    _ = L * (d * (d ^ n * c)) := by ring
    _ ≤ L * 1 := by gcongr
    _ = L := mul_one L

theorem chi_small (v : AbsoluteValue E ℝ) {n : ℕ} (y : Fin n → E) (L : ℝ) (hL : 0 < L) (k : ℕ)
    (hk : k ≠ 0) (μ : E) (hμ : v μ ≤ min 1 (L / (∑ i, v (y i) + 1))) (i : Fin n) :
    v (μ ^ (k : ℤ) * y i) ≤ L := by
  have hS : 0 < ∑ i, v (y i) + 1 := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => AbsoluteValue.nonneg v (y i)); linarith
  have hyi : v (y i) ≤ ∑ i, v (y i) + 1 := by
    have := Finset.single_le_sum (f := fun i => v (y i)) (fun i _ => AbsoluteValue.nonneg v (y i))
      (Finset.mem_univ i)
    linarith
  have hx0 : 0 ≤ v μ := AbsoluteValue.nonneg _ _
  rw [zpow_natCast, map_mul, map_pow]
  calc v μ ^ k * v (y i) ≤ v μ * v (y i) := by
        gcongr; exact pow_le_of_le_one hx0 (hμ.trans (min_le_left _ _)) hk
    _ ≤ (L / (∑ i, v (y i) + 1)) * (∑ i, v (y i) + 1) := by
        apply mul_le_mul (hμ.trans (min_le_right _ _)) hyi (AbsoluteValue.nonneg _ _)
        positivity
    _ = L := div_mul_cancel₀ L hS.ne'

theorem exists_delta_finset (s : Finset ℕ) (P : ℕ → ℝ → Prop)
    (hmono : ∀ k δ δ', δ' ≤ δ → P k δ → P k δ') (h : ∀ k ∈ s, ∃ δ > 0, P k δ) :
    ∃ δ > 0, ∀ k ∈ s, P k δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert k s hks ih =>
    obtain ⟨δ1, h1, hP1⟩ := h k (Finset.mem_insert_self _ _)
    obtain ⟨δ2, h2, hP2⟩ := ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk')
    refine ⟨min δ1 δ2, lt_min h1 h2, fun k' hk' => ?_⟩
    rcases Finset.mem_insert.mp hk' with rfl | hk'
    · exact hmono _ _ _ (min_le_left _ _) hP1
    · exact hmono _ _ _ (min_le_right _ _) (hP2 k' hk')

theorem exists_small (v : AbsoluteValue E ℝ) (y : E) (hy0 : y ≠ 0) (hy : v y < 1) (δ : ℝ)
    (hδ : 0 < δ) : ∃ μ : E, μ ≠ 0 ∧ v μ ≤ δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hy
  exact ⟨y ^ n, pow_ne_zero _ hy0, by rw [map_pow]; exact hn.le⟩

theorem exists_small_inf [NumberField E] (w : NumberField.InfinitePlace E) (δ : ℝ) (hδ : 0 < δ) :
    ∃ μ : E, μ ≠ 0 ∧ w μ ≤ δ := by
  apply exists_small w.1 (2⁻¹ : E) (by norm_num) _ δ hδ
  show w (2⁻¹ : E) < 1
  rw [← NumberField.InfinitePlace.norm_embedding_eq, map_inv₀]
  have : w.embedding (2 : E) = 2 := map_ofNat _ 2
  rw [this, norm_inv]; norm_num

theorem exists_small_fin [NumberField E] (w : NumberField.FinitePlace E) (δ : ℝ) (hδ : 0 < δ) :
    ∃ μ : E, μ ≠ 0 ∧ w μ ≤ δ := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  apply exists_small w.1 (algebraMap (NumberField.RingOfIntegers E) E z)
    (by simpa using hz0) _ δ hδ
  show w _ < 1
  rw [← NumberField.FinitePlace.norm_embedding_eq]
  exact (NumberField.FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) z).mpr hz

theorem fin_gt_one_finite [NumberField E] (y : E) :
    {v : NumberField.FinitePlace E | 1 < v y}.Finite := by
  by_cases hy : y = 0
  · subst hy; simp only [map_zero]
    exact Set.finite_empty.subset (fun v hv => by norm_num at hv)
  · apply (NumberField.FinitePlace.hasFiniteMulSupport hy).subset
    intro v hv; simp only [Set.mem_ofPred_eq] at hv
    exact ne_of_gt hv

end Helpers

/-- 与 main 上 MarkedCurveSplitting.commonField 相同的论证（E = F 的特例）。 -/
theorem commonField' {F : Type} [Field F] {ι : Type} [Finite ι] (L : ι → Type)
    [∀ i, Field (L i)] [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)]
    [∀ i, Algebra.IsSeparable F (L i)] :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧
      ∀ i (σ : L i →ₐ[F] AlgebraicClosure F) (x : L i), σ x ∈ K := by
  classical
  choose a ha using fun i => Field.exists_primitive_element F (L i)
  let images : (Σ i, L i →ₐ[F] AlgebraicClosure F) → AlgebraicClosure F :=
    fun p => p.2 (a p.1)
  let K := IntermediateField.adjoin F (Set.range images)
  have : Finite (Σ i, L i →ₐ[F] AlgebraicClosure F) := inferInstance
  have hfin : Finite (Set.range images) := (Set.finite_range images).to_subtype
  have hint : ∀ x ∈ Set.range images, IsIntegral F x := by
    rintro _ ⟨p, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := F) (a p.1)).map p.2
  refine ⟨K, IntermediateField.finiteDimensional_adjoin hint, ?_⟩
  intro i σ x
  have hgen : a i ∈ K.comap σ := IntermediateField.subset_adjoin F _ ⟨⟨i, σ⟩, rfl⟩
  have htop : (⊤ : IntermediateField F (L i)) ≤ K.comap σ :=
    ha i ▸ IntermediateField.adjoin_simple_le_iff.mpr hgen
  exact htop (Set.mem_univ x)


section E1

variable {F : Type} [Field F]

theorem ord_lc_pow (x : LaurentSeries F) (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).order = n * x.order ∧ (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp [HahnSeries.order_one, HahnSeries.leadingCoeff_one]
  | succ k ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hx) hx, HahnSeries.leadingCoeff_mul, ih.1, ih.2,
      pow_succ]
    push_cast; constructor <;> ring

theorem ord_lc_inv (x : LaurentSeries F) (hx : x ≠ 0) :
    x⁻¹.order = - x.order ∧ x⁻¹.leadingCoeff = x.leadingCoeff⁻¹ := by
  have h1 : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have ho := congrArg HahnSeries.order h1
  rw [HahnSeries.order_mul hxi hx, HahnSeries.order_one] at ho
  have hl := congrArg HahnSeries.leadingCoeff h1
  rw [HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_one] at hl
  exact ⟨by omega, eq_inv_of_mul_eq_one_left hl⟩

theorem ord_lc_zpow (x : LaurentSeries F) (hx : x ≠ 0) (n : ℤ) :
    (x ^ n).order = n * x.order ∧ (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  rcases n with k | k
  · simpa using ord_lc_pow x hx k
  · rw [zpow_negSucc]
    have hp := ord_lc_pow x hx (k + 1)
    have hi := ord_lc_inv (x ^ (k + 1)) (pow_ne_zero _ hx)
    rw [hi.1, hi.2, hp.1, hp.2, zpow_negSucc]
    constructor
    · rw [Int.negSucc_eq]; push_cast; ring
    · rfl

variable {K : Type} [Field K] [Algebra F K]

theorem j_ne_zero (j : K →ₐ[F] LaurentSeries F) {f : K} (hf : f ≠ 0) : j f ≠ 0 :=
  (map_ne_zero_iff _ (RingHom.injective j.toRingHom)).mpr hf

theorem ord_mul (j : K →ₐ[F] LaurentSeries F) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (j (f * g)).order = (j f).order + (j g).order := by
  rw [map_mul, HahnSeries.order_mul (j_ne_zero j hf) (j_ne_zero j hg)]

theorem ord_zpow (j : K →ₐ[F] LaurentSeries F) {f : K} (hf : f ≠ 0) (n : ℤ) :
    (j (f ^ n)).order = n * (j f).order := by
  rw [map_zpow₀]; exact (ord_lc_zpow _ (j_ne_zero j hf) n).1

theorem lc_zpow (j : K →ₐ[F] LaurentSeries F) {f : K} (hf : f ≠ 0) (n : ℤ) :
    (j (f ^ n)).leadingCoeff = (j f).leadingCoeff ^ n := by
  rw [map_zpow₀]; exact (ord_lc_zpow _ (j_ne_zero j hf) n).2

/-- 两个展开的阶函数相同。 -/
theorem ord_eq (Ox : Set K) (j j' : K →ₐ[F] LaurentSeries F)
    (hj : (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ Ox)
    (hj' : (∃ t, (j' t).order = 1) ∧ ∀ f, 0 ≤ (j' f).order ↔ f ∈ Ox) (f : K) :
    (j' f).order = (j f).order := by
  -- 阶为 0 的非零元两边阶都为 0
  have hzero : ∀ (j j' : K →ₐ[F] LaurentSeries F),
      (∀ f, 0 ≤ (j f).order ↔ f ∈ Ox) → (∀ f, 0 ≤ (j' f).order ↔ f ∈ Ox) →
      ∀ u : K, u ≠ 0 → (j u).order = 0 → (j' u).order = 0 := by
    intro j j' h1 h2 u hu h0
    have a1 : 0 ≤ (j' u).order := (h2 u).2 ((h1 u).1 h0.ge)
    have hinv : (j u⁻¹).order = 0 := by
      have := ord_zpow j hu (-1); simp only [zpow_neg, zpow_one] at this; rw [this, h0]; ring
    have a2 : 0 ≤ (j' u⁻¹).order := (h2 _).2 ((h1 _).1 hinv.ge)
    have : (j' u⁻¹).order = - (j' u).order := by
      have := ord_zpow j' hu (-1); simp only [zpow_neg, zpow_one] at this; rw [this]; ring
    omega
  -- ord_{j'} f = ord_j f · ord_{j'} t
  have hscale : ∀ (j j' : K →ₐ[F] LaurentSeries F),
      (∀ f, 0 ≤ (j f).order ↔ f ∈ Ox) → (∀ f, 0 ≤ (j' f).order ↔ f ∈ Ox) →
      ∀ t : K, (j t).order = 1 → ∀ f : K, f ≠ 0 → (j' f).order = (j f).order * (j' t).order := by
    intro j j' h1 h2 t ht f hf
    have ht0 : t ≠ 0 := by intro h; rw [h, map_zero, HahnSeries.order_zero] at ht; exact one_ne_zero ht.symm
    set n := (j f).order
    have hu : f * t ^ (-n) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ ht0)
    have hj0 : (j (f * t ^ (-n))).order = 0 := by
      rw [ord_mul j hf (zpow_ne_zero _ ht0), ord_zpow j ht0, ht]; ring
    have := hzero j j' h1 h2 _ hu hj0
    rw [ord_mul j' hf (zpow_ne_zero _ ht0), ord_zpow j' ht0] at this
    linarith
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨t, ht⟩ := hj.1
  obtain ⟨t', ht'⟩ := hj'.1
  have ht'0 : t' ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at ht'; exact one_ne_zero ht'.symm
  have e1 := hscale j j' hj.2 hj'.2 t ht t' ht'0
  rw [ht'] at e1
  have hs : (j' t).order = 1 := by
    have hnn : 0 ≤ (j' t).order := (hj'.2 t).2 ((hj.2 t).1 (by rw [ht]; exact zero_le_one))
    have := Int.eq_one_of_mul_eq_one_left hnn e1.symm
    exact this
  rw [hscale j j' hj.2 hj'.2 t ht f hf, hs, mul_one]

/-- 首项系数之比是 λ 的阶次幂。 -/
theorem lc_eq (Ox : Set K) (j j' : K →ₐ[F] LaurentSeries F)
    (hj : (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ Ox)
    (hj' : (∃ t, (j' t).order = 1) ∧ ∀ f, 0 ≤ (j' f).order ↔ f ∈ Ox) :
    ∃ l : F, l ≠ 0 ∧ ∀ f, (j' f).leadingCoeff = l ^ (j f).order * (j f).leadingCoeff := by
  have hord := ord_eq Ox j j' hj hj'
  have hunit : ∀ u : K, u ≠ 0 → (j u).order = 0 → (j' u).leadingCoeff = (j u).leadingCoeff := by
    intro u hu h0
    set c := (j u).coeff 0
    have hc : (j u).leadingCoeff = c := by rw [HahnSeries.leadingCoeff_eq, h0]
    set w := u - algebraMap F K c
    have hjw : ∀ m : ℤ, m ≤ 0 → (j w).coeff m = 0 := by
      intro m hm
      simp only [w, map_sub, AlgHom.commutes, HahnSeries.coeff_sub, coeff_algebraMap_LS']
      rcases hm.lt_or_eq with hlt | heq
      · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [h0]; exact hlt), if_neg hlt.ne]; simp
      · subst heq; simp [c]
    have hj'w : (j' w).coeff 0 = 0 := by
      by_cases hw : j w = 0
      · have : w = 0 := by
          by_contra hne; exact j_ne_zero j hne hw
        rw [this, map_zero, HahnSeries.coeff_zero]
      · have hpos : 0 < (j w).order := by
          by_contra hle; push Not at hle
          exact (HahnSeries.coeff_order_eq_zero.not.mpr hw) (hjw _ hle)
        apply HahnSeries.coeff_eq_zero_of_lt_order
        rw [hord]; exact hpos
    have hu' : u = w + algebraMap F K c := by simp [w]
    rw [hc, HahnSeries.leadingCoeff_eq, hord, h0, hu', map_add, HahnSeries.coeff_add, hj'w,
      AlgHom.commutes, coeff_algebraMap_LS', if_pos rfl, zero_add]
  obtain ⟨t, ht⟩ := hj.1
  have ht0 : t ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at ht; exact one_ne_zero ht.symm
  have hlt : (j t).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr (j_ne_zero j ht0)
  have hlt' : (j' t).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr (j_ne_zero j' ht0)
  refine ⟨(j' t).leadingCoeff / (j t).leadingCoeff, div_ne_zero hlt' hlt, fun f => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  set n := (j f).order
  have hu : f * t ^ (-n) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ ht0)
  have hj0 : (j (f * t ^ (-n))).order = 0 := by
    rw [ord_mul j hf (zpow_ne_zero _ ht0), ord_zpow j ht0, ht]; ring
  have hfu : f = (f * t ^ (-n)) * t ^ n := by
    rw [mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
  have key := hunit _ hu hj0
  have e1 : (j' f).leadingCoeff = (j' (f * t ^ (-n))).leadingCoeff * (j' t).leadingCoeff ^ n := by
    conv_lhs => rw [hfu]
    rw [map_mul, HahnSeries.leadingCoeff_mul, ← lc_zpow j' ht0]
  have e2 : (j f).leadingCoeff = (j (f * t ^ (-n))).leadingCoeff * (j t).leadingCoeff ^ n := by
    conv_lhs => rw [hfu]
    rw [map_mul, HahnSeries.leadingCoeff_mul, ← lc_zpow j ht0]
  rw [e1, e2, key, div_zpow]
  field_simp

/-- 换 j 时 IDD 的搬运：ψ : A′ ≃ A 保持阶、首项系数差 λ^阶。 -/
theorem idd_transport {E : Type} [Field E] [Algebra F E] {n n' : ℕ} (hn : n' = n)
    {A A' : Subalgebra F (LaurentSeries F)} (ψ : A' ≃ₐ[F] A) (l : F) (hl : l ≠ 0)
    (hψo : ∀ b : A', (ψ b).1.order = b.1.order)
    (hψl : ∀ b : A', b.1.leadingCoeff = l ^ (ψ b).1.order * (ψ b).1.leadingCoeff)
    (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] LaurentSeries E) (μ : E)
    (h : IDD g χ v ι μ) :
    IDD g (fun i => (χ (Fin.cast hn i)).comp ψ.toAlgHom) v (ι.comp ψ.toAlgHom)
      (μ / algebraMap F E l) := by
  obtain ⟨hμ, hlc, hk⟩ := h
  have hl' : algebraMap F E l ≠ 0 := (map_ne_zero _).mpr hl
  refine ⟨div_ne_zero hμ hl', fun b => ?_, fun k hk' => ?_⟩
  · obtain ⟨h1, h2⟩ := hlc (ψ b)
    change (ι (ψ b)).order = b.1.order ∧ (ι (ψ b)).leadingCoeff = _
    refine ⟨by rw [h1, hψo], ?_⟩
    rw [h2, hψl b, map_mul, map_zpow₀, hψo, div_zpow]
    field_simp
  · obtain ⟨c, f, hf, ho, hlf, hv, hχ⟩ := hk k hk'
    refine ⟨c.mapDomain ψ.symm, f, ?_, ho, hlf, hv, fun i => ?_⟩
    · rw [hf, Finsupp.sum_mapDomain_index (h := fun a e => e • (ι.comp ψ.toAlgHom) a)
        (by simp) (by intros; simp [add_smul])]
      simp
    · rw [Finsupp.sum_mapDomain_index (h := fun a e => e * ((χ (Fin.cast hn i)).comp ψ.toAlgHom) a)
        (by simp) (by intros; simp [add_mul])]
      simpa using hχ (Fin.cast hn i)

/-- J j 的生成集只依赖于阶函数。 -/
def Sset (j : K →ₐ[F] LaurentSeries F) : Set K :=
  {f | ∀ P : ValuationSubring K, (∀ a, algebraMap F K a ∈ P) →
    (∃ y ∈ P, (j y).order < 0) → f ∈ P}

theorem J_eq (j : K →ₐ[F] LaurentSeries F) : J j = (Algebra.adjoin F (Sset j)).map j := by
  rw [AlgHom.map_adjoin]; rfl

/-- 从 J j 到 J j′ 的同构（同一个 f 的两个展开）。 -/
theorem exists_Jiso (j j' : K →ₐ[F] LaurentSeries F) (hS : Sset j = Sset j') :
    ∃ φ : J j ≃ₐ[F] J j', ∀ (a : J j) (f : K), j f = a.1 → (φ a).1 = j' f := by
  set T := Algebra.adjoin F (Sset j)
  have hinj : Function.Injective j := RingHom.injective j.toRingHom
  have hinj' : Function.Injective j' := RingHom.injective j'.toRingHom
  let e1 : J j ≃ₐ[F] T.map j := Subalgebra.equivOfEq _ _ (J_eq j)
  let e2 : T ≃ₐ[F] T.map j := Subalgebra.equivMapOfInjective T j hinj
  let e3 : J j' ≃ₐ[F] T.map j' := Subalgebra.equivOfEq _ _ (by rw [J_eq j', ← hS])
  let e4 : T ≃ₐ[F] T.map j' := Subalgebra.equivMapOfInjective T j' hinj'
  refine ⟨e1.trans (e2.symm.trans (e4.trans e3.symm)), fun a f hf => ?_⟩
  set b := e2.symm (e1 a)
  have hb : j b.1 = a.1 := by
    have : e2 b = e1 a := e2.apply_symm_apply _
    exact congrArg Subtype.val this
  have hbf : b.1 = f := hinj (hb.trans hf.symm)
  show (e3.symm (e4 b)).1 = j' f
  rw [← hbf]; rfl

end E1

/-! ## E1：换展开 j

两个展开 j、j′ 都满足题面的展开条件（同一个 Ox）。
那么 ord_j = ord_{j′}（同一个离散赋值，且都满射到 ℤ），首项系数之比 = λ^{ord}（λ = lc(j′ t)/lc(j t)，t 是一致化元）。
于是 J j ≅ J j′，I ↔ I′，ι′ := ι ∘ (该同构)，μ′ = μ / λ，ν′ = ν / λ。高度差 Σ log|λ|_v = 0（乘积公式，λ ∈ F^*）。 -/
theorem DH_transport {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (Ox : Set K)
    (j j' : K →ₐ[F] LaurentSeries F)
    (hj : (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ Ox)
    (hj' : (∃ t, (j' t).order = 1) ∧ ∀ f, 0 ≤ (j' f).order ↔ f ∈ Ox)
    (Pv : K → Prop) (I : Ideal (J j)) (I' : Ideal (J j'))
    (hI : ∀ f (a : J j), j f = a.1 → (a ∈ I ↔ Pv f))
    (hI' : ∀ f (a : J j'), j' f = a.1 → (a ∈ I' ↔ Pv f))
    (g : ℕ) (r : ℝ) : DH g I r → DH g I' r := by
  rintro ⟨E, iF, iN, iA, χ, μ, ν, hinj, hχI, hμ, hν, hfin, hht⟩
  have hord := ord_eq Ox j j' hj hj'
  obtain ⟨l, hl, hlc⟩ := lc_eq Ox j j' hj hj'
  have hS : Sset j = Sset j' := by
    ext f; simp only [Sset, Set.mem_setOf_eq, hord]
  obtain ⟨φ, hφ⟩ := exists_Jiso j j' hS
  have hpre : ∀ a : J j, ∃ f, j f = a.1 := by
    intro a
    have : a.1 ∈ (Algebra.adjoin F (Sset j)).map j := by rw [← J_eq]; exact a.2
    obtain ⟨f, -, hf⟩ := Subalgebra.mem_map.mp this
    exact ⟨f, hf⟩
  set ψ := φ.symm
  have hψ : ∀ (b : J j') (f : K), j' f = b.1 → (ψ b).1 = j f := by
    intro b f hf
    obtain ⟨f0, hf0⟩ := hpre (ψ b)
    have h1 := hφ (ψ b) f0 hf0
    rw [show φ (ψ b) = b from φ.apply_symm_apply b] at h1
    have : f0 = f := RingHom.injective j'.toRingHom (h1.symm.trans hf.symm)
    rw [← hf0, this]
  have hψpre : ∀ b : J j', ∃ f, j' f = b.1 ∧ (ψ b).1 = j f := by
    intro b
    obtain ⟨f0, hf0⟩ := hpre (ψ b)
    refine ⟨f0, ?_, hf0.symm⟩
    have h1 := hφ (ψ b) f0 hf0
    rw [show φ (ψ b) = b from φ.apply_symm_apply b] at h1
    exact h1.symm
  have hψo : ∀ b : J j', (ψ b).1.order = b.1.order := by
    intro b; obtain ⟨f, h1, h2⟩ := hψpre b; rw [h2, ← h1, hord]
  have hψl : ∀ b : J j', b.1.leadingCoeff = l ^ (ψ b).1.order * (ψ b).1.leadingCoeff := by
    intro b; obtain ⟨f, h1, h2⟩ := hψpre b; rw [h2, ← h1, hlc]
  -- 理想对应
  have hII : I' = I.map (φ : J j →+* J j') := by
    rw [show ((φ : J j →+* J j')) = ((φ.toRingEquiv : J j ≃+* J j') : J j →+* J j') from rfl,
      Ideal.map_comap_of_equiv]
    ext b
    obtain ⟨f, h1, h2⟩ := hψpre b
    rw [Ideal.mem_comap, hI' f b h1]
    exact (hI f (ψ b) h2.symm).symm
  let qe := Ideal.quotientEquivAlg I I' φ hII
  have hn : Module.finrank F (J j' ⧸ I') = Module.finrank F (J j ⧸ I) :=
    qe.toLinearEquiv.finrank_eq.symm
  have hl' : algebraMap F E l ≠ 0 := (map_ne_zero _).mpr hl
  refine ⟨E, iF, iN, iA, fun i => (χ (Fin.cast hn i)).comp ψ.toAlgHom,
    fun v => μ v / algebraMap F E l, fun v => ν v / algebraMap F E l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    have : χ (Fin.cast hn i) = χ (Fin.cast hn i') := by
      ext x
      have := DFunLike.congr_fun h (φ x)
      simpa [ψ] using this
    exact Fin.cast_injective hn (hinj this)
  · intro i f hf
    show χ (Fin.cast hn i) (ψ f) = 0
    apply hχI
    obtain ⟨f0, h1, h2⟩ := hψpre f
    exact (hI f0 (ψ f) h2.symm).2 ((hI' f0 f h1).1 hf)
  · intro v
    obtain ⟨ι, hι⟩ := hμ v
    exact ⟨_, idd_transport hn ψ l hl hψo hψl g χ v.1 ι (μ v) hι⟩
  · intro v
    obtain ⟨ι, hι⟩ := hν v
    exact ⟨_, idd_transport hn ψ l hl hψo hψl g χ v.1 ι (ν v) hι⟩
  · have hlfin := NumberField.FinitePlace.hasFiniteMulSupport hl'
    refine (hfin.union hlfin).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at hv ⊢
    by_contra hc
    push Not at hc
    apply hv
    rw [map_div₀, hc.1, hc.2, div_one]
  · -- 高度：λ 的部分由乘积公式抵消
    have hpf := log_product_formula hl'
    have hinf : ∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v / algebraMap F E l)) =
        ∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) -
          ∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.log (v (algebraMap F E l)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      obtain ⟨ι, hι⟩ := hμ v
      have hμ0 : μ v ≠ 0 := hι.1
      rw [map_div₀, Real.log_div (by simpa using hμ0) (by simpa using hl')]; ring
    have hsupp1 : (Function.support fun v : NumberField.FinitePlace E => Real.log (v (ν v))).Finite := by
      refine hfin.subset ?_
      intro v hv; simp only [Function.mem_support] at hv
      simp only [Set.mem_ofPred_eq]
      intro h1; apply hv; rw [h1, Real.log_one]
    have hsupp2 : (Function.support fun v : NumberField.FinitePlace E =>
        Real.log (v (algebraMap F E l))).Finite := by
      refine (NumberField.FinitePlace.hasFiniteMulSupport hl').subset ?_
      intro v hv; simp only [Function.mem_support] at hv
      simp only [Function.mem_mulSupport]
      intro h1; apply hv; rw [h1, Real.log_one]
    have hfinsum : ∑ᶠ v : NumberField.FinitePlace E, Real.log (v (ν v / algebraMap F E l)) =
        ∑ᶠ v : NumberField.FinitePlace E, Real.log (v (ν v)) -
          ∑ᶠ v : NumberField.FinitePlace E, Real.log (v (algebraMap F E l)) := by
      rw [← finsum_sub_distrib hsupp1 hsupp2]
      refine finsum_congr fun v => ?_
      obtain ⟨ι, hι⟩ := hν v
      have hν0 : ν v ≠ 0 := hι.1
      rw [map_div₀, Real.log_div (by simpa using hν0) (by simpa using hl')]
    show -(∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v / algebraMap F E l)) +
      ∑ᶠ v : NumberField.FinitePlace E, Real.log (v (ν v / algebraMap F E l))) ≤ _
    rw [hinf, hfinsum]
    linarith

section Geo

open AlgebraicGeometry CategoryTheory

/-- Copied from MarkedReduction (GoodReduction.lean on main, by jixinwang99). -/
theorem valuation_at_etale_chart {A B : Type} [CommRing A] [IsPrincipalIdealRing A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] (g : A →+* B) (hg : g.Etale)
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  letI : Algebra A B := g.toAlgebra
  haveI : Algebra.Etale A B := RingHom.etale_algebraMap.mp hg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let p := q.comap (algebraMap A B)
  haveI : q.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp inferInstance).2
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Localization.AtPrime q)).out 5 2).mp
  rw [← h]
  exact Submodule.IsPrincipal.map_ringHom (algebraMap A (Localization.AtPrime q))
    (inferInstance : Submodule.IsPrincipal p)

theorem valuation_at_smooth_curve_chart {K B : Type} [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.IsStandardSmoothOfRelativeDimension 1 K B]
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  haveI : IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K B
  exact valuation_at_etale_chart g.toRingHom hg q

theorem curve_stalk_valuation {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hx, hVU, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have htop : U = ⊤ := by
    apply top_unique
    intro y _
    have : y = f x := Subsingleton.elim _ _
    exact this ▸ hVU hx
  subst U
  let eK := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  letI : Field Γ(Spec (.of K), ⊤) := (eK.isField (Field.toIsField K)).toField
  letI : Nonempty V := ⟨⟨x, hx⟩⟩
  letI := (f.appLE ⊤ V hVU).hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(X, V) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mp hs
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have hval := valuation_at_smooth_curve_chart (K := Γ(Spec (.of K), ⊤)) q
  letI := ((X.presheaf.germ V x hx).hom).toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x,hx⟩
  let e := IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk x) (Localization.AtPrime q)
  apply ValuationRing.iff_dvd_total.mpr
  refine ⟨fun a b => ?_⟩
  exact ((ValuationRing.iff_dvd_total.mp hval).total (e a) (e b)).imp
    (map_dvd_iff e).mp (map_dvd_iff e).mp



/-- 与 main 上 AbelianBadPlaces.val_unique 相同。 -/
theorem val_unique {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f] {O : Type} [CommRing O]
    [IsDomain O] [ValuationRing O] {L : Type} [Field L] [Algebra O L] [IsFractionRing O L]
    (l₁ l₂ : Spec (.of O) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l₂) (h' : l₁ ≫ f = l₂ ≫ f) :
    l₁ = l₂ := by
  let S : ValuativeCommSq f :=
    { R := O, K := L, i₁ := Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l₁,
      i₂ := l₁ ≫ f, commSq := ⟨Category.assoc _ _ _⟩ }
  have := IsSeparated.valuativeCriterion f S
  have e := Subsingleton.elim (⟨l₁, rfl, rfl⟩ : S.commSq.LiftStruct) ⟨l₂, h.symm, h'.symm⟩
  exact congrArg CommSq.LiftStruct.l e

/-- 分离态射的截面的像是闭点。 -/
theorem isClosed_section_point {F : Type} [Field F] {X : Scheme.{0}}
    (hom : X ⟶ Spec (.of F)) [IsSeparated hom] (s : Spec (.of F) ⟶ X) (hs : s ≫ hom = 𝟙 _) :
    IsClosed {s (IsLocalRing.closedPoint F)} := by
  haveI : IsClosedImmersion (s ≫ hom) := by rw [hs]; infer_instance
  haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s hom
  have hr : Set.range s = {s (IsLocalRing.closedPoint F)} := by
    ext p; constructor
    · rintro ⟨q, rfl⟩
      rw [Set.mem_singleton_iff, Subsingleton.elim q (IsLocalRing.closedPoint F)]
    · intro hp; rw [Set.mem_singleton_iff] at hp; exact ⟨_, hp.symm⟩
  rw [← hr]
  exact s.isClosedEmbedding.isClosed_range

/-- 两个不同的点（x₀ 闭）：存在 y 处正则、x₀ 处不正则的有理函数。 -/
theorem exists_mem_LR_not_mem {F : Type} [Field F] {X : Scheme.{0}} [IsIntegral X]
    (hom : X ⟶ Spec (.of F)) [IsSeparated hom] [SmoothOfRelativeDimension 1 hom]
    (x0 y : X) (hx0 : IsClosed {x0}) (hne : y ≠ x0) : ∃ z ∈ LR y, z ∉ LR x0 := by
  by_contra hcon
  push Not at hcon
  haveI : ValuationRing (X.presheaf.stalk x0) := curve_stalk_valuation hom x0
  haveI hdom : IsDomain (X.presheaf.stalk x0) :=
    Function.Injective.isDomain _ (IsFractionRing.injective (X.presheaf.stalk x0) X.functionField)
  set iy := algebraMap (X.presheaf.stalk y) X.functionField
  set ix := algebraMap (X.presheaf.stalk x0) X.functionField
  have hinj : Function.Injective ix := IsFractionRing.injective _ _
  have hle : iy.range ≤ ix.range := fun z hz => hcon z hz
  let e : X.presheaf.stalk x0 ≃+* ix.range :=
    RingEquiv.ofBijective ix.rangeRestrict ⟨fun a b h => hinj (congrArg Subtype.val h),
      ix.rangeRestrict_surjective⟩
  let ρ : X.presheaf.stalk y →+* X.presheaf.stalk x0 :=
    e.symm.toRingHom.comp ((Subring.inclusion hle).comp iy.rangeRestrict)
  have hρ : ix.comp ρ = iy := by
    ext s
    simp only [RingHom.comp_apply, ρ]
    have := e.apply_symm_apply ((Subring.inclusion hle) (iy.rangeRestrict s))
    exact congrArg Subtype.val this
  let l1 : Spec (X.presheaf.stalk x0) ⟶ X := X.fromSpecStalk x0
  let l2 : Spec (X.presheaf.stalk x0) ⟶ X := Spec.map (CommRingCat.ofHom ρ) ≫ X.fromSpecStalk y
  have hgen : ∀ p : X, Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk p) X.functionField)) ≫
      X.fromSpecStalk p = X.fromSpecStalk (genericPoint X) := by
    intro p
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x0) X.functionField)) ≫ l1 =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x0) X.functionField)) ≫ l2 := by
    show _ ≫ X.fromSpecStalk x0 = _ ≫ (Spec.map (CommRingCat.ofHom ρ) ≫ X.fromSpecStalk y)
    rw [hgen x0, ← Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom ρ ≫ CommRingCat.ofHom ix = CommRingCat.ofHom iy := by
      rw [← CommRingCat.ofHom_comp, hρ]
    rw [this, hgen y]
  let g : Spec (.of F) ⟶ Spec (.of ℤ) := Spec.map (CommRingCat.ofHom (Int.castRingHom F))
  have : IsSeparated g := inferInstance
  have h2 : l1 ≫ (hom ≫ g) = l2 ≫ (hom ≫ g) := specZIsTerminal.hom_ext _ _
  have hl : l1 = l2 := @val_unique _ _ (hom ≫ g) _ (X.presheaf.stalk x0) _ hdom _ X.functionField _ _ _ l1 l2 h1 h2
  have hc : x0 ⤳ y := by
    have e1 : l1 (IsLocalRing.closedPoint (X.presheaf.stalk x0)) = x0 :=
      Scheme.fromSpecStalk_closedPoint
    have e2 : l2 (IsLocalRing.closedPoint (X.presheaf.stalk x0)) ∈ Set.range (X.fromSpecStalk y) :=
      ⟨_, rfl⟩
    rw [← hl, e1, Scheme.range_fromSpecStalk] at e2
    exact e2
  exact hne (hc.mem_closed hx0 rfl)

theorem fieldBaseMap' {F : Type} [Field F] (q : Spec (.of F)) :
    Spec.map (Scheme.Spec.residueFieldIsoOfField q).inv =
      (Spec (.of F)).fromSpecResidueField q := by
  have := q.isPrime
  rw [Scheme.Spec.residueFieldIsoOfField_eq, Iso.trans_inv, Spec.map_comp]
  apply Eq.trans _ (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of F) q)
  congr 2

/-- 与 main 上 MarkedCurveSplitting.residuePoint_baseMap 相同。 -/
theorem residuePoint_baseMap' {F : Type} [Field F] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of F)) (x : X) :
    letI := Algebra.compHom (X.residueField x)
      ((X.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop).hom)
    Spec.map (CommRingCat.ofHom (algebraMap F (X.residueField x))) = X.fromSpecResidueField x ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop ≫ X.Γevaluation x) = _
  rw [← f.residueFieldIsoOfField_inv_residueFieldMap x, Spec.map_comp, fieldBaseMap']
  exact f.SpecMap_residueFieldMap_fromSpecResidueField x

/-- 与 main 上 MarkedCurveSplitting.closedFinite 相同：闭点的剩余域对 F 有限。 -/
theorem closedFinite' {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    [LocallyOfFiniteType f] (y : X) (hc : IsClosed {y}) :
    letI := Algebra.compHom (X.residueField y)
      ((X.Γevaluation y).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop).hom)
    FiniteDimensional F (X.residueField y) := by
  letI := Algebra.compHom (X.residueField y)
      ((X.Γevaluation y).hom.comp ((Scheme.ΓSpecIso (.of F)).inv ≫ f.appTop).hom)
  haveI : IsClosedImmersion (X.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hc
  have h : IsFinite (X.fromSpecResidueField y ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← residuePoint_baseMap' f y] at h
  exact (IsFinite.SpecMap_iff _).mp h

end Geo

/-! ## E2：χ 的构造 -/

/-- E2a（纯代数）：有限维、约化的 F-代数 A，存在数域 E 和 finrank F A 个互不相同的 F-代数同态 A → E。
（特征 0 ⇒ A ≅ ∏ 有限可分扩张；E 取它们的公共正规闭包，可用 main 上 MarkedCurveSplitting.commonField 的思路。） -/
theorem exists_chi {F : Type} [Field F] [NumberField F] {U : Type} [CommRing U] [Algebra F U]
    (I : Ideal U) (hfin : FiniteDimensional F (U ⧸ I)) (hred : IsReduced (U ⧸ I)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
      (χ : Fin (Module.finrank F (U ⧸ I)) → U →ₐ[F] E),
      Function.Injective χ ∧ ∀ i, ∀ f ∈ I, χ i f = 0 := by
  classical
  set A := U ⧸ I
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  haveI : Finite (MaximalSpectrum A) := inferInstance
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  haveI hmax : ∀ m : MaximalSpectrum A, m.asIdeal.IsMaximal := fun m => m.isMaximal
  letI : ∀ m : MaximalSpectrum A, Field (A ⧸ m.asIdeal) := fun m => Ideal.Quotient.field _
  haveI : ∀ m : MaximalSpectrum A, FiniteDimensional F (A ⧸ m.asIdeal) := fun m => inferInstance
  haveI : ∀ m : MaximalSpectrum A, Algebra.IsSeparable F (A ⧸ m.asIdeal) := fun m => inferInstance
  obtain ⟨K, hKfin, hK⟩ := commonField' (F := F) (fun m : MaximalSpectrum A => A ⧸ m.asIdeal)
  haveI : NumberField K := NumberField.of_module_finite F K
  -- 嵌入到 K 与嵌入到代数闭包一一对应
  have hcard : ∀ m : MaximalSpectrum A,
      Nat.card (A ⧸ m.asIdeal →ₐ[F] K) = Module.finrank F (A ⧸ m.asIdeal) := by
    intro m
    have e : (A ⧸ m.asIdeal →ₐ[F] K) ≃ (A ⧸ m.asIdeal →ₐ[F] AlgebraicClosure F) :=
      { toFun := fun τ => (K.val).comp τ
        invFun := fun σ => σ.codRestrict K.toSubalgebra (hK m σ)
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
    rw [Nat.card_congr e]
    exact AlgHom.natCard_of_splits F _ _ (fun _ => IsAlgClosed.splits _)
  let ι := Σ m : MaximalSpectrum A, (A ⧸ m.asIdeal →ₐ[F] K)
  haveI : ∀ m : MaximalSpectrum A, Finite (A ⧸ m.asIdeal →ₐ[F] K) := fun m =>
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')
  -- A ≅ ∏ A/m 作为 F-代数
  let eA : A ≃ₐ[F] (∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) :=
    AlgEquiv.ofRingEquiv (f := (IsArtinianRing.equivPi A).toRingEquiv) (fun r => by
      funext m; rfl)
  have hdim : Nat.card ι = Module.finrank F A := by
    rw [Nat.card_sigma, eA.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun m _ => hcard m
  let Φ : ι → (U →ₐ[F] K) := fun p =>
    p.2.comp ((Ideal.Quotient.mkₐ F p.1.asIdeal).comp (Ideal.Quotient.mkₐ F I))
  have hΦ : Function.Injective Φ := by
    rintro ⟨m, σ⟩ ⟨m', σ'⟩ h
    have h' : ∀ x : A, σ (Ideal.Quotient.mk m.asIdeal x) = σ' (Ideal.Quotient.mk m'.asIdeal x) := by
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun h y
    have hm : m = m' := by
      ext x
      constructor
      · intro hx
        have : σ (Ideal.Quotient.mk m.asIdeal x) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        rw [h' x, map_eq_zero_iff σ' (RingHom.injective σ'.toRingHom), Ideal.Quotient.eq_zero_iff_mem] at this
        exact this
      · intro hx
        have : σ' (Ideal.Quotient.mk m'.asIdeal x) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        rw [← h' x, map_eq_zero_iff σ (RingHom.injective σ.toRingHom), Ideal.Quotient.eq_zero_iff_mem] at this
        exact this
    subst hm
    have : σ = σ' := by
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg Subtype.val (h' y)
    subst this; rfl
  have : Finite ι := inferInstance
  let e : ι ≃ Fin (Module.finrank F A) := (Finite.equivFin ι).trans (finCongr hdim)
  refine ⟨K, inferInstance, inferInstance, inferInstance, fun i => Φ (e.symm i),
    hΦ.comp e.symm.injective, ?_⟩
  intro i f hf
  have h0 : (Ideal.Quotient.mkₐ F I) f = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hf
  simp only [Φ, AlgHom.comp_apply, h0, map_zero]

/-- E2b（概形桥）：题面的 I（在 Δ 各点为零的正则函数）使得 J j ⧸ I 有限维且约化。
路线：J j ⧸ I ↪ ∏_{y∈Δ} κ(y)（在各 y 处取值；VA y 的核恰是该点的极大理想），
κ(y) 对 F 有限（闭点，有限型）。 -/
theorem quot_fin_red (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom)
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X)
    (hcl : ∀ y ∈ Δ, IsClosed {y}) (hoff : x.1 (IsLocalRing.closedPoint F) ∉ Δ) :
    letI _ : AlgebraicGeometry.IsIntegral X :=
      AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
    letI _ : Algebra F X.functionField := A F X hom
    ∀ (j : X.functionField →ₐ[F] LaurentSeries F) (I : Ideal (J j)),
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ LR (x.1 (IsLocalRing.closedPoint F))) →
      (∀ f (a : J j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ Δ, VA y f)) →
      FiniteDimensional F (J j ⧸ I) ∧ IsReduced (J j ⧸ I) := by
  letI hInt : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI hAlg : Algebra F X.functionField := A F X hom
  intro j I hj hI
  open AlgebraicGeometry CategoryTheory in
  haveI := hs
  haveI := hp
  set K := X.functionField
  set x0 := x.1 (IsLocalRing.closedPoint F) with hx0def
  have hx0c : IsClosed {x0} := isClosed_section_point hom x.1 x.2
  let γ : F →+* Γ(X, ⊤) := ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ hom.appTop).hom
  -- 常数的芽
  have hgerm : ∀ (p : X) (c : F), algebraMap (X.presheaf.stalk p) K
      ((X.presheaf.germ ⊤ p trivial).hom (γ c)) = algebraMap F K c := by
    intro p c
    have e := X.presheaf.germ_stalkSpecializes (U := ⊤) (show p ∈ (⊤ : X.Opens) from trivial)
      ((genericPoint_spec X).specializes (show p ∈ (⊤ : Set X) from trivial))
    exact (congrArg (fun φ => φ.hom (γ c)) e).trans rfl
  have hF : ∀ (p : X) (c : F), algebraMap F K c ∈ LR p := fun p c => ⟨_, hgerm p c⟩
  -- 茎是赋值环
  let Vs : X → ValuationSubring K := fun p =>
    { (LR p) with
      mem_or_inv_mem' := by
        intro z
        haveI : ValuationRing (X.presheaf.stalk p) := curve_stalk_valuation hom p
        rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk p) z with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨a, ha⟩
        · exact Or.inr ⟨a, ha⟩ }
  -- Sset ⊆ LR y
  have hS : ∀ y ∈ Δ, Sset j ⊆ LR y := by
    intro y hy f hf
    have hne : y ≠ x0 := fun h => hoff (h ▸ hy)
    obtain ⟨z, hz, hz0⟩ := exists_mem_LR_not_mem hom x0 y hx0c hne
    exact hf (Vs y) (fun a => hF y a) ⟨z, hz, by
      have := (hj.2 z).not.mpr hz0; push Not at this; exact this⟩
  let Ry : X → Subalgebra F K := fun p => { (LR p) with algebraMap_mem' := hF p }
  set T := Algebra.adjoin F (Sset j)
  have hTR : ∀ y ∈ Δ, T ≤ Ry y := fun y hy => Algebra.adjoin_le (hS y hy)
  have hjinj : Function.Injective j := RingHom.injective j.toRingHom
  let eT : J j ≃ₐ[F] T :=
    (Subalgebra.equivOfEq _ _ (J_eq j)).trans (Subalgebra.equivMapOfInjective T j hjinj).symm
  have heT : ∀ a : J j, j (eT a).1 = a.1 := by
    intro a
    have : (Subalgebra.equivMapOfInjective T j hjinj) (eT a) =
        Subalgebra.equivOfEq _ _ (J_eq j) a := AlgEquiv.apply_symm_apply _ _
    exact congrArg Subtype.val this
  -- 茎 ≅ LR y
  let ey : ∀ p : X, X.presheaf.stalk p ≃+* LR p := fun p =>
    RingEquiv.ofBijective (algebraMap (X.presheaf.stalk p) K).rangeRestrict
      ⟨fun a b h => IsFractionRing.injective (X.presheaf.stalk p) K (congrArg Subtype.val h),
        (algebraMap (X.presheaf.stalk p) K).rangeRestrict_surjective⟩
  have hey : ∀ (p : X) (s : X.presheaf.stalk p), (ey p s).1 = algebraMap (X.presheaf.stalk p) K s :=
    fun p s => rfl
  let ψ : ∀ y : Δ, J j →+* X.presheaf.stalk y.1 := fun y =>
    (ey y.1).symm.toRingHom.comp ((Subring.inclusion (show T.toSubring ≤ LR y.1 from
      hTR y.1 y.2)).comp eT.toAlgHom.toRingHom)
  have hψ : ∀ (y : Δ) (a : J j), algebraMap (X.presheaf.stalk y.1) K (ψ y a) = (eT a).1 := by
    intro y a
    rw [← hey]
    show ((ey y.1) ((ey y.1).symm _)).1 = _
    rw [RingEquiv.apply_symm_apply]; rfl
  letI hres : ∀ y : Δ, Algebra F (X.residueField y.1) := fun y =>
    Algebra.compHom (X.residueField y.1) ((X.Γevaluation y.1).hom.comp γ)
  let Ψy : ∀ y : Δ, J j →ₐ[F] X.residueField y.1 := fun y =>
    { (X.residue y.1).hom.comp (ψ y) with
      commutes' := by
        intro c
        have h1 : ψ y (algebraMap F (J j) c) = (X.presheaf.germ ⊤ y.1 trivial).hom (γ c) := by
          apply IsFractionRing.injective (X.presheaf.stalk y.1) K
          rw [hψ, hgerm, AlgEquiv.commutes]; rfl
        show (X.residue y.1).hom (ψ y (algebraMap F (J j) c)) = _
        rw [h1]; rfl }
  let Ψ : J j →ₐ[F] (∀ y : Δ, X.residueField y.1) := AlgHom.pi Ψy
  have hker : ∀ a : J j, a ∈ I ↔ Ψ a = 0 := by
    intro a
    rw [hI (eT a).1 a (heT a)]
    constructor
    · intro h; funext y
      obtain ⟨s, hs, hs'⟩ := h y.1 y.2
      have : ψ y a = s := IsFractionRing.injective (X.presheaf.stalk y.1) K (by rw [hψ, hs'])
      show (X.residue y.1).hom (ψ y a) = 0
      rw [this]
      exact (IsLocalRing.residue_eq_zero_iff s).mpr hs
    · intro h y hy
      have h0 : (X.residue y).hom (ψ ⟨y, hy⟩ a) = 0 := congrFun h ⟨y, hy⟩
      exact ⟨ψ ⟨y, hy⟩ a, (IsLocalRing.residue_eq_zero_iff _).mp h0, hψ ⟨y, hy⟩ a⟩
  let Ψq : (J j ⧸ I) →ₐ[F] (∀ y : Δ, X.residueField y.1) :=
    Ideal.Quotient.liftₐ I Ψ (fun a ha => (hker a).mp ha)
  have hinj : Function.Injective Ψq := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, hker]
    exact hq
  haveI : ∀ y : Δ, FiniteDimensional F (X.residueField y.1) := fun y =>
    closedFinite' hom y.1 (hcl y.1 y.2)
  refine ⟨Module.Finite.of_injective Ψq.toLinearMap hinj, ?_⟩
  exact isReduced_of_injective Ψq.toRingHom hinj

/-! ## E5：拼装 -/

/-- E5：有非空隙元素、系数满足 Eisenstein 界、U ⧸ I 有限维约化 ⇒ DH 对大 h 成立。
路线：E、χ 取自 exists_chi；ι := (系数映到 E) 后代换 t ↦ μ t，f_k := μ^k / lc(a_k) · ι(a_k)。
阿基米德位取 μ 为足够小的有理数；有限位上，在 D、lc(a_k)、χ_i(a_k) 都是单位的位（几乎所有位）取 ν = 1，
其余位取 ν = D 与这些量的适当幂之积。E 固定后，H 取高度式左边除以 [E:F]。 -/
theorem DH_eventually {F : Type} [Field F] [NumberField F] (U : Subalgebra F (LaurentSeries F))
    (I : Ideal U) (g : ℕ) (hfin : FiniteDimensional F (U ⧸ I)) (hred : IsReduced (U ⧸ I))
    (hng : ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ a : U, a.1.order = -(k : ℤ))
    (heis : ∀ a : U, ∃ (D : NumberField.RingOfIntegers F) (C R : ℝ), D ≠ 0 ∧
      (∀ m : ℤ, IsIntegral ℤ (((D : F)) ^ (m - a.1.order + 1).toNat * a.1.coeff m)) ∧
      ∀ (σ : F →+* ℂ) (m : ℤ), ‖σ (a.1.coeff m)‖ ≤ C * R ^ (m - a.1.order).toNat) :
    ∃ H : ℝ, ∀ h, H ≤ h → DH g I h := by
  classical
  obtain ⟨E, _, _, _, χ, hχinj, hχI⟩ := exists_chi (U := U) I hfin hred
  have hng' : ∀ k : ℕ, ∃ a : U, k ∈ Set.Icc (2 * g) (4 * g) → a.1.order = -(k : ℤ) := fun k => by
    by_cases h : k ∈ Set.Icc (2 * g) (4 * g)
    · obtain ⟨a, ha⟩ := hng k h; exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose a ha using hng'
  choose D C R hD hint hbd using heis
  set S := (Finset.Icc (2 * g) (4 * g)).filter (· ≠ 0) with hSdef
  have hmemS : ∀ k, k ∈ S ↔ k ∈ Set.Icc (2 * g) (4 * g) ∧ k ≠ 0 := by
    intro k; simp [hSdef, Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc]
  have hordS : ∀ k ∈ S, (a k).1.order = -(k : ℤ) := fun k hk => ha k ((hmemS k).1 hk).1
  have ha0 : ∀ k ∈ S, (a k).1 ≠ 0 := by
    intro k hk h0
    have := hordS k hk
    rw [h0, HahnSeries.order_zero] at this
    have := ((hmemS k).1 hk).2; omega
  set Lc : ℕ → E := fun k => algebraMap F E (a k).1.leadingCoeff with hLc
  have hLc0 : ∀ k ∈ S, Lc k ≠ 0 := by
    intro k hk
    simp only [hLc, Ne, map_eq_zero_iff _ (algebraMap F E).injective]
    exact HahnSeries.leadingCoeff_ne_zero.mpr (ha0 k hk)
  have hDE : ∀ k, algebraMap F E (D (a k) : F) ≠ 0 := fun k => by
    rw [Ne, map_eq_zero_iff _ (algebraMap F E).injective]
    exact_mod_cast hD (a k)
  let Cond : AbsoluteValue E ℝ → E → ℕ → Prop := fun v μ k =>
    (∀ m : ℤ, v (μ ^ (k : ℤ) * (μ ^ m * algebraMap F E ((a k).1.coeff m))) ≤ v (Lc k)) ∧
      ∀ i, v (μ ^ (k : ℤ) * χ i (a k)) ≤ v (Lc k)
  have hIDD : ∀ (v : AbsoluteValue E ℝ) (μ : E) (hμ : μ ≠ 0), (∀ k ∈ S, Cond v μ k) →
      IDD g χ v (rescA U μ hμ) μ := by
    intro v μ hμ hc
    apply idd_of g χ v μ hμ
    intro k hk hk0
    have hkS := (hmemS k).2 ⟨hk, hk0⟩
    exact ⟨a k, hordS k hkS, (hc k hkS).1, (hc k hkS).2⟩
  have hmono : ∀ (v : AbsoluteValue E ℝ) k δ δ', δ' ≤ δ →
      (∀ μ : E, μ ≠ 0 → v μ ≤ δ → Cond v μ k) → ∀ μ : E, μ ≠ 0 → v μ ≤ δ' → Cond v μ k :=
    fun v k δ δ' hle hP μ hμ0 hμ => hP μ hμ0 (hμ.trans hle)
  have hchi : ∀ (v : AbsoluteValue E ℝ) k, k ∈ S → ∀ μ : E,
      v μ ≤ min 1 (v (Lc k) / (∑ i, v (χ i (a k)) + 1)) → ∀ i, v (μ ^ (k : ℤ) * χ i (a k)) ≤ v (Lc k) :=
    fun v k hk μ hμ i => chi_small v (fun i => χ i (a k)) _ (v.pos (hLc0 k hk)) k
      ((hmemS k).1 hk).2 μ hμ i
  have hδχ : ∀ (v : AbsoluteValue E ℝ) k, k ∈ S → 0 < min 1 (v (Lc k) / (∑ i, v (χ i (a k)) + 1)) := by
    intro v k hk
    have : 0 ≤ ∑ i, v (χ i (a k)) := Finset.sum_nonneg fun i _ => AbsoluteValue.nonneg _ _
    exact lt_min one_pos (div_pos (v.pos (hLc0 k hk)) (by linarith))
  -- 无穷位
  have harch : ∀ w : NumberField.InfinitePlace E, ∃ μ : E, μ ≠ 0 ∧ ∀ k ∈ S, Cond w.1 μ k := by
    intro w
    obtain ⟨δ, hδ, hP⟩ := exists_delta_finset S (fun k δ => ∀ μ : E, μ ≠ 0 → w.1 μ ≤ δ → Cond w.1 μ k)
      (hmono w.1) (by
        intro k hk
        obtain ⟨δ1, h1, hP1⟩ := arch_delta w (a k) k (hordS k hk) (ha0 k hk) (C (a k)) (R (a k))
          (hbd (a k))
        refine ⟨min δ1 (min 1 (w.1 (Lc k) / (∑ i, w.1 (χ i (a k)) + 1))), lt_min h1 (hδχ w.1 k hk), ?_⟩
        intro μ hμ0 hμ
        exact ⟨coef_reduce w.1 μ hμ0 (a k) k (hordS k hk) (hP1 μ (hμ.trans (min_le_left _ _))),
          hchi w.1 k hk μ (hμ.trans (min_le_right _ _))⟩)
    obtain ⟨μ, hμ0, hμ⟩ := exists_small_inf w δ hδ
    exact ⟨μ, hμ0, fun k hk => hP k hk μ hμ0 hμ⟩
  -- 有限位
  let Good : NumberField.FinitePlace E → Prop := fun w => ∀ k ∈ S,
    w (algebraMap F E (D (a k) : F)) = 1 ∧ 1 ≤ w (Lc k) ∧ ∀ i, w (χ i (a k)) ≤ 1
  have hfin' : ∀ w : NumberField.FinitePlace E, ∃ μ : E, μ ≠ 0 ∧ (∀ k ∈ S, Cond w.1 μ k) ∧
      (Good w → μ = 1) := by
    intro w
    by_cases hG : Good w
    · refine ⟨1, one_ne_zero, fun k hk => ⟨?_, ?_⟩, fun _ => rfl⟩
      · obtain ⟨hd1, hL1, -⟩ := hG k hk
        refine coef_reduce w.1 1 one_ne_zero (a k) k (hordS k hk) ?_
        intro m hm
        refine fin_delta w (a k) k (hordS k hk) (ha0 k hk) _ (by exact_mod_cast hD (a k))
          (hint (a k)) 1 ?_ m hm
        have e1 : w (algebraMap F E (D (a k) : F)) = 1 := hd1
        rw [e1, map_one, one_mul, one_mul, min_eq_left hL1]
      · obtain ⟨-, hL1, hχ1⟩ := hG k hk
        intro i
        simp only [one_zpow, one_mul]
        exact (hχ1 i).trans hL1
    · obtain ⟨δ, hδ, hP⟩ := exists_delta_finset S (fun k δ => ∀ μ : E, μ ≠ 0 → w.1 μ ≤ δ → Cond w.1 μ k)
        (hmono w.1) (by
          intro k hk
          set d := w (algebraMap F E (D (a k) : F))
          have hd : 0 < d := w.1.pos (hDE k)
          have hL : 0 < w (Lc k) := w.1.pos (hLc0 k hk)
          refine ⟨min (d * min 1 (d * w (Lc k))) (min 1 (w.1 (Lc k) / (∑ i, w.1 (χ i (a k)) + 1))),
            lt_min (mul_pos hd (lt_min one_pos (mul_pos hd hL))) (hδχ w.1 k hk), ?_⟩
          intro μ hμ0 hμ
          exact ⟨coef_reduce w.1 μ hμ0 (a k) k (hordS k hk) (fun m hm =>
              fin_delta w (a k) k (hordS k hk) (ha0 k hk) _ (by exact_mod_cast hD (a k))
                (hint (a k)) μ (hμ.trans (min_le_left _ _)) m hm),
            hchi w.1 k hk μ (hμ.trans (min_le_right _ _))⟩)
      obtain ⟨μ, hμ0, hμ⟩ := exists_small_fin w δ hδ
      exact ⟨μ, hμ0, fun k hk => hP k hk μ hμ0 hμ, fun h => absurd h hG⟩
  choose μ hμ0 hμC using harch
  choose ν hν0 hνC hνG using hfin'
  have hfinite : {v : NumberField.FinitePlace E | v (ν v) ≠ 1}.Finite := by
    have hbig : ({v : NumberField.FinitePlace E | v (ν v) ≠ 1} : Set _) ⊆
        ⋃ k ∈ (S : Set ℕ), ({v : NumberField.FinitePlace E | v (algebraMap F E (D (a k) : F)) ≠ 1} ∪
          {v | v (Lc k) ≠ 1} ∪ ⋃ i, {v | 1 < v (χ i (a k))}) := by
      intro v hv
      have hG : ¬ Good v := fun hG => hv (by rw [hνG v hG]; exact map_one _)
      simp only [Good, not_forall] at hG
      obtain ⟨k, hk, hnot⟩ := hG
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
      refine ⟨k, hk, ?_⟩
      by_cases h1 : v (algebraMap F E (D (a k) : F)) = 1
      · by_cases h2 : 1 ≤ v (Lc k)
        · right
          by_contra hc
          push Not at hc
          exact hnot ⟨h1, h2, hc⟩
        · left; right; intro h; exact h2 h.ge
      · left; left; exact h1
    refine Set.Finite.subset (Set.Finite.biUnion S.finite_toSet fun k hk => ?_) hbig
    refine ((NumberField.FinitePlace.hasFiniteMulSupport (hDE k)).union ?_).union
      (Set.finite_iUnion fun i => fin_gt_one_finite _)
    exact NumberField.FinitePlace.hasFiniteMulSupport (hLc0 k hk)
  set LHS := -(∑ v : NumberField.InfinitePlace E, v.mult * Real.log (v (μ v)) +
      ∑ᶠ v : NumberField.FinitePlace E, Real.log (v (ν v)))
  have hr : (0 : ℝ) < Module.finrank F E := by exact_mod_cast Module.finrank_pos
  refine ⟨LHS / Module.finrank F E, fun h hh => ?_⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, hχinj, hχI,
    fun v => ⟨_, hIDD v.1 (μ v) (hμ0 v) (hμC v)⟩, fun v => ⟨_, hIDD v.1 (ν v) (hν0 v) (hνC v)⟩,
    hfinite, ?_⟩
  rw [div_le_iff₀ hr] at hh
  linarith

/-! ## F3：对 E 的位求和（下界块 F 用） -/

section F3aux

open NumberField NumberField.InfinitePlace

theorem liesOver_of_comap {F E : Type} [Field F] [Field E] [Algebra F E]
    (w : InfinitePlace E) (v : InfinitePlace F) (h : w.comap (algebraMap F E) = v) : w.LiesOver v :=
  ⟨by ext x; rw [← h]; rfl⟩

open scoped Classical in
theorem sum_mult_over {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : InfinitePlace F) :
    ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v), (w.mult : ℝ) =
      Module.finrank F E * v.mult := by
  classical
  set P := Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v)
  have hcount := unramifiedPlacesOver_ncard_add_eq_finrank E v
  have hU : (unramifiedPlacesOver E v).ncard = (P.filter fun w => w.IsUnramified F).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w
    simp only [unramifiedPlacesOver, P, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by have := h1; exact LiesOver.comap_eq w v, h2⟩,
      fun ⟨h1, h2⟩ => ⟨liesOver_of_comap w v h1, h2⟩⟩
  have hR : (ramifiedPlacesOver E v).ncard = (P.filter fun w => ¬ w.IsUnramified F).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w
    simp only [ramifiedPlacesOver, P, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by have := h1; exact LiesOver.comap_eq w v, h2⟩,
      fun ⟨h1, h2⟩ => ⟨liesOver_of_comap w v h1, h2⟩⟩
  have hunr : ∀ w ∈ P.filter (fun w => w.IsUnramified F), (w.mult : ℝ) = v.mult := by
    intro w hw
    simp only [Finset.mem_filter, P, Finset.mem_univ, true_and] at hw
    have := hw.2.eq; rw [hw.1] at this; exact_mod_cast this.symm
  have hram : ∀ w ∈ P.filter (fun w => ¬ w.IsUnramified F), (w.mult : ℝ) = 2 * v.mult := by
    intro w hw
    simp only [Finset.mem_filter, P, Finset.mem_univ, true_and] at hw
    have hr : w.IsRamified F := hw.2
    have h1 := hr.isComplex
    have h2 := hr.isReal
    rw [hw.1] at h2
    rw [mult_isComplex ⟨w, h1⟩, mult_isReal ⟨v, h2⟩]; norm_num
  rw [← Finset.sum_filter_add_sum_filter_not P (fun w => w.IsUnramified F),
    Finset.sum_congr rfl hunr, Finset.sum_congr rfl hram, Finset.sum_const, Finset.sum_const,
    ← hU, ← hR, ← hcount]
  simp only [nsmul_eq_mul]; push_cast; ring

end F3aux

/-- F3a：无穷位按 mult 加权，E 上的和 = [E:F] 倍的 F 上的和（c 只依赖于限制）。 -/
theorem sum_infinitePlace_comap {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (c : NumberField.InfinitePlace F → ℝ) :
    ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * c (w.comap (algebraMap F E)) =
      Module.finrank F E * ∑ v : NumberField.InfinitePlace F, (v.mult : ℝ) * c v := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun w : NumberField.InfinitePlace E => w.comap (algebraMap F E)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : ∀ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace E => w.comap (algebraMap F E) = v),
      (w.mult : ℝ) * c (w.comap (algebraMap F E)) = (w.mult : ℝ) * c v := by
    intro w hw; simp only [Finset.mem_filter] at hw; rw [hw.2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_mult_over, mul_assoc]

/-- F3b：a ∈ 𝓞F 非零时，E 的有限位上 log|a|_w 之和 = −[E:F] · log |N_{F/ℚ}(a)|。 -/
theorem finsum_log_finitePlace {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (a : NumberField.RingOfIntegers F) (ha : a ≠ 0) :
    ∑ᶠ w : NumberField.FinitePlace E, Real.log (w (algebraMap F E a)) =
      -(Module.finrank F E : ℝ) * Real.log |Algebra.norm ℚ (a : F)| := by
  have ha' : (a : F) ≠ 0 := by simpa using ha
  have hl : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha'
  have h := log_product_formula hl
  have h1 : ∑ v : NumberField.InfinitePlace E, (v.mult : ℝ) * Real.log (v (algebraMap F E a)) =
      Real.log |(Algebra.norm ℚ (algebraMap F E a) : ℝ)| := by
    have hipos : ∀ v : NumberField.InfinitePlace E, 0 < v (algebraMap F E a) := fun v => by
      have : v (algebraMap F E a) ≠ 0 := by simpa using hl
      exact lt_of_le_of_ne (by positivity) this.symm
    have := congrArg Real.log (NumberField.InfinitePlace.prod_eq_abs_norm (algebraMap F E a))
    rw [Real.log_prod (fun v _ => (pow_pos (hipos v) _).ne')] at this
    simpa [Real.log_pow] using this
  have hN : Algebra.norm ℚ (algebraMap F E a) = (Algebra.norm ℚ (a : F)) ^ Module.finrank F E := by
    rw [← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, map_pow]
  rw [h1, hN] at h
  push_cast at h
  rw [abs_pow, Real.log_pow] at h
  linarith

end

end DLGlue
