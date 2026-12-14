import Mathlib

-- TFC 分站预研证明（宽度任务 width-01/03/04）
namespace TfcWidth

/-- width-01: 倾斜后最小值仍被取到，且极小点集合非空紧。 -/
theorem width_01 {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ)
    (hK : IsCompact K) (hne : K.Nonempty) (hA : ContinuousOn A K) (hh : ContinuousOn h K)
    (t : ℝ) :
    ∃ a : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) a ∧
      IsCompact (K ∩ {x | A x + t * h x = a}) ∧
      (K ∩ {x | A x + t * h x = a}).Nonempty := by
  set g : X → ℝ := fun x => A x + t * h x with hg
  have hgcont : ContinuousOn g K := hA.add (hh.const_mul t)
  obtain ⟨z, hzK, hzmin⟩ := hK.exists_isMinOn hne hgcont
  refine ⟨g z, ?_, ?_, ?_⟩
  · refine ⟨⟨z, hzK, rfl⟩, ?_⟩
    rintro b ⟨x, hx, rfl⟩
    exact hzmin hx
  · have hEq : K ∩ {x | A x + t * h x = g z} = K ∩ g ⁻¹' {g z} := by
      ext x
      simp [hg]
    rw [hEq]
    exact hK.of_isClosed_subset
      (hgcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) Set.inter_subset_left
  · exact ⟨z, hzK, rfl⟩

/-- width-03: 最小值关于倾斜参数凹。 -/
theorem width_03 {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) :
    ConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨z, hzK, hz⟩ := (hf (a • x + b • y)).1
  have hxle : f x ≤ A z + x * h z := (hf x).2 ⟨z, hzK, rfl⟩
  have hyle : f y ≤ A z + y * h z := (hf y).2 ⟨z, hzK, rfl⟩
  have hz' : f (a • x + b • y) = A z + (a • x + b • y) * h z := hz.symm
  rw [hz']
  simp only [smul_eq_mul] at hxle hyle ⊢
  have hcomb : a * f x + b * f y ≤ a * (A z + x * h z) + b * (A z + y * h z) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hxle ha
    · exact mul_le_mul_of_nonneg_left hyle hb
  have hEq : a * (A z + x * h z) + b * (A z + y * h z) = A z + (a * x + b * y) * h z := by
    linear_combination (A z) * hab
  linarith [hcomb, hEq]

/-- width-04: 坐标有界给出 Lipschitz 控制。 -/
theorem width_04 {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) :
    ∀ C : NNReal, (∀ x ∈ K, |h x| ≤ C) → LipschitzWith C f := by
  intro C hC
  have key : ∀ x y : ℝ, |f x - f y| ≤ |x - y| * (C : ℝ) := by
    intro x y
    obtain ⟨z, hzK, hz⟩ := (hf x).1
    obtain ⟨w, hwK, hw⟩ := (hf y).1
    have h1 : f x ≤ A w + x * h w := (hf x).2 ⟨w, hwK, rfl⟩
    have h2 : f y ≤ A z + y * h z := (hf y).2 ⟨z, hzK, rfl⟩
    have hx_eq : f x = A z + x * h z := hz.symm
    have hy_eq : f y = A w + y * h w := hw.symm
    have hzC : |h z| ≤ (C : ℝ) := hC z hzK
    have hwC : |h w| ≤ (C : ℝ) := hC w hwK
    have hle1 : f x - f y ≤ |x - y| * (C : ℝ) := by
      have hh1 : f x - f y ≤ (x - y) * h w := by
        rw [hy_eq]
        linarith
      have hb1 : (x - y) * h w ≤ |x - y| * (C : ℝ) := by
        calc (x - y) * h w ≤ |(x - y) * h w| := le_abs_self _
          _ = |x - y| * |h w| := abs_mul _ _
          _ ≤ |x - y| * (C : ℝ) := mul_le_mul_of_nonneg_left hwC (abs_nonneg _)
      linarith
    have hle2 : f y - f x ≤ |x - y| * (C : ℝ) := by
      have hh2 : f y - f x ≤ (y - x) * h z := by
        rw [hx_eq]
        linarith
      have hb2 : (y - x) * h z ≤ |x - y| * (C : ℝ) := by
        calc (y - x) * h z ≤ |(y - x) * h z| := le_abs_self _
          _ = |y - x| * |h z| := abs_mul _ _
          _ = |x - y| * |h z| := by rw [abs_sub_comm y x]
          _ ≤ |x - y| * (C : ℝ) := mul_le_mul_of_nonneg_left hzC (abs_nonneg _)
      linarith
    exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩
  intro x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  simpa [Real.dist_eq, mul_comm] using key x y

/-- width-02: 最低能量层上坐标函数两端都取到。 -/
theorem width_02 {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ)
    (hK : IsCompact K) (hne : K.Nonempty) (hA : ContinuousOn A K) (hh : ContinuousOn h K)
    (m : ℝ) (hm : IsLeast (Set.image A K) m) :
    ∃ l u : ℝ, IsLeast (Set.image h (K ∩ {x | A x = m})) l ∧
      IsGreatest (Set.image h (K ∩ {x | A x = m})) u := by
  obtain ⟨z0, hz0K, hz0⟩ := hm.1
  have hLne : (K ∩ {x | A x = m}).Nonempty := ⟨z0, hz0K, hz0⟩
  have hEq : K ∩ {x | A x = m} = K ∩ A ⁻¹' {m} := by
    ext x
    simp
  have hLcomp : IsCompact (K ∩ {x | A x = m}) := by
    rw [hEq]
    exact hK.of_isClosed_subset
      (hA.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) Set.inter_subset_left
  have himg : IsCompact (Set.image h (K ∩ {x | A x = m})) :=
    hLcomp.image_of_continuousOn (hh.mono Set.inter_subset_left)
  have hne' : (Set.image h (K ∩ {x | A x = m})).Nonempty :=
    hLne.image h
  obtain ⟨l, hl⟩ := himg.exists_isLeast hne'
  obtain ⟨u, hu⟩ := himg.exists_isGreatest hne'
  exact ⟨l, u, hl, hu⟩

/-- width-05: 差商夹在倾斜极小点与原极小点的坐标之间。 -/
theorem width_05 {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) :
    ∀ (t : ℝ) (x z : X), 0 < t → x ∈ K → z ∈ K → A z = f 0 →
      A x + t * h x = f t → h x ≤ (f t - f 0) / t ∧ (f t - f 0) / t ≤ h z := by
  intro t x z ht hxK hzK hAz hAx
  have hzle : f t ≤ A z + t * h z := (hf t).2 ⟨z, hzK, rfl⟩
  have hxle : f 0 ≤ A x + 0 * h x := (hf 0).2 ⟨x, hxK, rfl⟩
  constructor
  · rw [le_div_iff₀ ht]
    nlinarith
  · rw [div_le_iff₀ ht]
    nlinarith

/-- width-06: 倾斜极小点的极限仍为原极小点。 -/
theorem width_06 {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ)
    (f : ℝ → ℝ) (hK : IsCompact K) (hA : ContinuousOn A K) (hh : ContinuousOn h K)
    (hf : ∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t))
    (C : NNReal) (hC : ∀ x ∈ K, |h x| ≤ C)
    (t : ℕ → ℝ) (x : ℕ → X) (z : X)
    (ht : Filter.Tendsto t Filter.atTop (nhds 0))
    (hx : Filter.Tendsto x Filter.atTop (nhds z))
    (hxn : ∀ n, x n ∈ K ∧ A (x n) + t n * h (x n) = f (t n)) :
    z ∈ K ∧ A z = f 0 := by
  have hfL : LipschitzWith C f := width_04 K A h f hf C hC
  have hfcont : Continuous f := hfL.continuous
  have hmem : ∀ n, x n ∈ K := fun n => (hxn n).1
  have hxK : Filter.Tendsto x Filter.atTop (nhdsWithin z K) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, Filter.Eventually.of_forall hmem⟩
  have hzK : z ∈ K := hK.isClosed.mem_of_tendsto hx (Filter.Eventually.of_forall hmem)
  have hAcont : Filter.Tendsto (fun n => A (x n)) Filter.atTop (nhds (A z)) :=
    (hA.continuousWithinAt hzK).tendsto.comp hxK
  have hhcont : Filter.Tendsto (fun n => h (x n)) Filter.atTop (nhds (h z)) :=
    (hh.continuousWithinAt hzK).tendsto.comp hxK
  have hft : Filter.Tendsto (fun n => f (t n)) Filter.atTop (nhds (f 0)) :=
    (hfcont.tendsto 0).comp ht
  have ht0 : Filter.Tendsto (fun n => t n * h (x n)) Filter.atTop (nhds 0) := by
    have := ht.mul hhcont
    simpa using this
  have hAeq : Filter.Tendsto (fun n => A (x n)) Filter.atTop (nhds (f 0)) := by
    have hsub : (fun n => A (x n)) = fun n => f (t n) - t n * h (x n) := by
      funext n
      rw [← (hxn n).2]
      ring
    rw [hsub]
    simpa using hft.sub ht0
  refine ⟨hzK, ?_⟩
  exact tendsto_nhds_unique hAcont hAeq

/-- width-09: 每个坐标都常值的非空集合是单点集。 -/
theorem width_09 (S : Set (Fin 5 → ℝ)) (hne : S.Nonempty)
    (hc : ∀ j : Fin 5, ∃ a : ℝ, ∀ x ∈ S, x j = a) : ∃ z : Fin 5 → ℝ, S = {z} := by
  obtain ⟨z0, hz0⟩ := hne
  choose a ha using hc
  refine ⟨z0, ?_⟩
  ext x
  constructor
  · intro hx
    have hxz : x = z0 := by
      funext j
      rw [ha j x hx, ha j z0 hz0]
    rw [hxz]
    exact Set.mem_singleton z0
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    rwa [hx]

/-- width-10: 最低能量层上坐标差的二次差分不等式。 -/
theorem width_10 {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) :
    ∀ (t : ℝ) (x z : X), 0 < t → x ∈ K → z ∈ K → A x = f 0 → A z = f 0 →
      h z - h x ≤ (2 * f 0 - f t - f (-t)) / t := by
  intro t x z ht hxK hzK hAx hAz
  have h1 : f t ≤ A x + t * h x := (hf t).2 ⟨x, hxK, rfl⟩
  have h2 : f (-t) ≤ A z + (-t) * h z := (hf (-t)).2 ⟨z, hzK, rfl⟩
  rw [le_div_iff₀ ht]
  nlinarith

/-- width-11: 若两侧差分抵消，则最低能量层上坐标常值。 -/
theorem width_11 {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) :
    ∀ t : ℝ, 0 < t → 2 * f 0 - f t - f (-t) = 0 →
      ∀ x ∈ (K ∩ {x | A x = f 0}), ∀ z ∈ (K ∩ {x | A x = f 0}), h x = h z := by
  intro t ht h0 x hx z hz
  obtain ⟨hxK, hAx⟩ := hx
  obtain ⟨hzK, hAz⟩ := hz
  have h10 := width_10 K A h f hf t x z ht hxK hzK hAx hAz
  have h10' := width_10 K A h f hf t z x ht hzK hxK hAz hAx
  rw [h0, zero_div] at h10 h10'
  linarith

end TfcWidth

namespace TfcMore

/-- mass-energy-equality: 能量下界取等强制最优矩与相互作用取等。 -/
theorem mass_energy_equality :
    ∀ (a b β c Y D ys : ℝ), 0 < b → 0 < Y → 0 < ys → D ≤ c * Y^β →
      (∀ z : ℝ, 0 < z → z ≠ ys → a*ys - b*c*ys^β < a*z - b*c*z^β) →
      a*Y - b*D = a*ys - b*c*ys^β → Y = ys ∧ D = c * ys^β := by
  intro a b β c Y D ys hb hY hys hD huniq hEq
  have hYb : (0 : ℝ) < Y ^ β := Real.rpow_pos_of_pos hY β
  have hbD : b * D ≤ b * (c * Y ^ β) := mul_le_mul_of_nonneg_left hD hb.le
  have hle : a * Y - b * (c * Y ^ β) ≤ a * Y - b * D := by linarith
  have hYle : a * Y - b * (c * Y ^ β) ≤ a * ys - b * c * ys ^ β := by
    rw [hEq] at hle
    linarith
  have hYys : Y = ys := by
    by_contra hne
    have hlt := huniq Y hY hne
    linarith
  refine ⟨hYys, ?_⟩
  rw [hYys] at hEq
  have hDb : b * D = b * (c * ys ^ β) := by linarith
  exact mul_left_cancel₀ hb.ne' hDb

/-- mass-scale-lock: 两个尺度锁定条件强制振幅与长度都为 1。 -/
theorem mass_scale_lock :
    ∀ (n : ℕ) (γ c b : ℝ), 0 < n → 1 < γ → 0 < c → 0 < b →
      c * (b ^ n)⁻¹ = 1 → c^γ * (b ^ n)⁻¹ = 1 → c = 1 ∧ b = 1 := by
  intro n γ c b hn hγ hc hb h1 h2
  have hn0 : n ≠ 0 := by omega
  have hbn : 0 < b ^ n := pow_pos hb n
  have hc_eq : c = b ^ n := by
    have h := congrArg (fun t => t * b ^ n) h1
    simpa [mul_assoc, inv_mul_cancel₀ hbn.ne'] using h
  have hcγ : c ^ γ = b ^ n := by
    have h := congrArg (fun t => t * b ^ n) h2
    simpa [mul_assoc, inv_mul_cancel₀ hbn.ne'] using h
  have hcγ' : c ^ γ = c := by rw [hcγ, ← hc_eq]
  have hc1 : c = 1 := by
    have hlog : Real.log (c ^ γ) = Real.log c := by rw [hcγ']
    rw [Real.log_rpow hc] at hlog
    have hmul : (γ - 1) * Real.log c = 0 := by linarith
    have hlogc : Real.log c = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · exact h
    rcases Real.log_eq_zero.mp hlogc with h | h | h
    · linarith
    · exact h
    · linarith
  have hb1 : b = 1 := by
    have hbn1 : b ^ n = 1 := by rw [← hc_eq, hc1]
    have hlog : Real.log (b ^ n) = Real.log 1 := by rw [hbn1]
    rw [Real.log_pow, Real.log_one] at hlog
    have hlogb : Real.log b = 0 := by
      rcases mul_eq_zero.mp hlog with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr hn0)
      · exact h
    rcases Real.log_eq_zero.mp hlogb with h | h | h
    · exact absurd h hb.ne'
    · exact h
    · linarith
  exact ⟨hc1, hb1⟩

end TfcMore

open MeasureTheory

namespace TfcMore

/-- shared-two-moment-crossing: 两矩为零 + 变号结构推出密度几乎处处为零。 -/
theorem shared_two_moment_crossing {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h m : X → ℝ) (c : ℝ)
    (hint : Integrable h μ) (hmhint : Integrable (fun x => m x * h x) μ)
    (hsign : ∀ᵐ x ∂μ,
      (m x < c → h x ≤ 0) ∧ (c < m x → 0 ≤ h x) ∧ (m x = c → h x = 0))
    (hint0 : ∫ x, h x ∂μ = 0) (hmhint0 : ∫ x, m x * h x ∂μ = 0) :
    h =ᵐ[μ] (fun _ => 0) := by
  have hchint : Integrable (fun x => c * h x) μ := hint.const_mul c
  have hFint : Integrable (fun x => (m x - c) * h x) μ := by
    have hsub : Integrable (fun x => m x * h x - c * h x) μ := hmhint.sub hchint
    refine hsub.congr ?_
    filter_upwards with x
    ring
  have hFnonneg : (0 : X → ℝ) ≤ᵐ[μ] fun x => (m x - c) * h x := by
    filter_upwards [hsign] with x hs
    rcases lt_trichotomy (m x) c with hlt | heq | hgt
    · have h1 : (m x - c) ≤ 0 := by linarith [hs.1 hlt]
      have h2 : h x ≤ 0 := hs.1 hlt
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have hzero := hs.2.2 heq
      show (0 : ℝ) ≤ (m x - c) * h x
      rw [hzero]
      simp
    · have h1 : (0 : ℝ) ≤ m x - c := by linarith [hs.2.1 hgt]
      exact mul_nonneg h1 (hs.2.1 hgt)
  have hFzero : ∫ x, (m x - c) * h x ∂μ = 0 := by
    have h1 : ∫ x, (m x - c) * h x ∂μ = ∫ x, (m x * h x - c * h x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [h1, integral_sub hmhint hchint, hmhint0, integral_const_mul, hint0]
    ring
  have hFae : (fun x => (m x - c) * h x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hFnonneg hFint).mp hFzero
  filter_upwards [hFae, hsign] with x hFx hs
  by_cases hmc : m x = c
  · exact hs.2.2 hmc
  · have hzero : (m x - c) * h x = 0 := by simpa using hFx
    rcases mul_eq_zero.mp hzero with h' | h'
    · exact absurd (sub_eq_zero.mp h') hmc
    · exact h'

end TfcMore

namespace PlanarArith

/-- rational-fiber-ramification: 由极点重数和与 Riemann–Hurwitz 条件推出 d 的显式公式。 -/
theorem rational_fiber_ramification :
    ∀ (d p q : ℕ) (pole : Fin p → ℤ) (finite : Fin q → ℤ),
      1 ≤ d → 1 ≤ p → (∀ i, 1 ≤ pole i) → (∀ i, 1 ≤ finite i) →
      Finset.univ.sum pole = (d : ℤ) →
      Finset.univ.sum (fun i => pole i - 1) + Finset.univ.sum (fun i => finite i - 1) =
        2 * (d : ℤ) - 2 →
      (d : ℤ) = 2 - ((p + q : ℕ) : ℤ) + Finset.univ.sum finite ∧
        (q = 0 → d = 1 ∧ p = 1) := by
  intro d p q pole finite hd hp hpole hfin hsum hRH
  have hpole_sub : Finset.univ.sum (fun i : Fin p => pole i - 1) =
      Finset.univ.sum pole - (p : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hfin_sub : Finset.univ.sum (fun i : Fin q => finite i - 1) =
      Finset.univ.sum finite - (q : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hkey : Finset.univ.sum (fun i : Fin q => finite i - 1) =
      (d : ℤ) + (p : ℤ) - 2 := by
    have h := hRH
    rw [hpole_sub, hfin_sub, hsum] at h
    rw [hfin_sub]
    linarith
  constructor
  · have h := hkey
    rw [hfin_sub] at h
    push_cast at h ⊢
    linarith
  · intro hq0
    subst hq0
    have hzero : Finset.univ.sum (fun i : Fin 0 => finite i - 1) = 0 := by simp
    rw [hzero] at hkey
    have hd_eq : (d : ℤ) = 2 - (p : ℤ) := by linarith
    have hp_le : (p : ℤ) ≤ (d : ℤ) := by
      have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpole i)
      calc (p : ℤ) = Finset.univ.sum (fun _ : Fin p => (1 : ℤ)) := by simp
        _ ≤ Finset.univ.sum pole := hle
        _ = (d : ℤ) := hsum
    have hpd : (p : ℤ) ≤ 1 := by linarith
    have hp1 : p = 1 := by omega
    have hd1 : d = 1 := by omega
    exact ⟨hd1, hp1⟩

/-- finite-value-ramification: d≥3 时有限值分歧总贡献与存在 eᵢ>1。 -/
theorem finite_value_ramification :
    ∀ (d p q g : ℕ) (pole : Fin p → ℤ) (finite : Fin q → ℤ),
      3 ≤ d → 1 ≤ p → (∀ i, 1 ≤ pole i) → (∀ i, 1 ≤ finite i) →
      Finset.univ.sum pole = (d : ℤ) →
      Finset.univ.sum (fun i => pole i - 1) + Finset.univ.sum (fun i => finite i - 1) =
        2 * (d : ℤ) + 2 * (g : ℤ) - 2 →
      Finset.univ.sum (fun i => finite i - 1) = (d : ℤ) + (p : ℤ) + 2 * (g : ℤ) - 2 ∧
        ∃ i, 1 < finite i := by
  intro d p q g pole finite hd hp hpole hfin hsum hRH
  have hpole_sub : Finset.univ.sum (fun i : Fin p => pole i - 1) =
      Finset.univ.sum pole - (p : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hkey : Finset.univ.sum (fun i : Fin q => finite i - 1) =
      (d : ℤ) + (p : ℤ) + 2 * (g : ℤ) - 2 := by
    have h := hRH
    rw [hpole_sub, hsum] at h
    linarith
  refine ⟨hkey, ?_⟩
  by_contra hno
  push_neg at hno
  have hallone : ∀ i : Fin q, finite i = 1 := by
    intro i
    have h1 := hfin i
    have h2 := hno i
    omega
  have hzero : Finset.univ.sum (fun i : Fin q => finite i - 1) = 0 := by
    have : ∀ i : Fin q, finite i - 1 = 0 := fun i => by rw [hallone i]; ring
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
  rw [hzero] at hkey
  have hd2 : (d : ℤ) ≤ 2 := by
    have hg0 : (0 : ℤ) ≤ (g : ℤ) := by exact_mod_cast Nat.zero_le g
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have : (d : ℤ) < 3 := by
    have : (3 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    linarith
  exact absurd hd2 (by omega)

end PlanarArith

namespace PlanarJacobian

/-- fiber-unramified-tangent: P-纤维的非零切向量被 dQ 送到非零值。 -/
theorem fiber_unramified_tangent (k : Type*) [Field k] [CharZero k]
    (P Q : MvPolynomial (Fin 2) k) (a v : Fin 2 → k)
    (hJ : IsUnit (MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
      MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q))
    (hv : v ≠ 0)
    (hDP : MvPolynomial.eval a (MvPolynomial.pderiv 0 P) * v 0 +
      MvPolynomial.eval a (MvPolynomial.pderiv 1 P) * v 1 = 0) :
    MvPolynomial.eval a (MvPolynomial.pderiv 0 Q) * v 0 +
      MvPolynomial.eval a (MvPolynomial.pderiv 1 Q) * v 1 ≠ 0 := by
  intro hDQ
  set dP0 := MvPolynomial.eval a (MvPolynomial.pderiv 0 P) with hdP0
  set dP1 := MvPolynomial.eval a (MvPolynomial.pderiv 1 P) with hdP1
  set dQ0 := MvPolynomial.eval a (MvPolynomial.pderiv 0 Q) with hdQ0
  set dQ1 := MvPolynomial.eval a (MvPolynomial.pderiv 1 Q) with hdQ1
  have hunit : IsUnit (dP0 * dQ1 - dP1 * dQ0) := by
    have h := hJ.map (MvPolynomial.eval a)
    simpa [hdP0, hdP1, hdQ0, hdQ1, map_sub, map_mul] using h
  have hdet : dP0 * dQ1 - dP1 * dQ0 ≠ 0 := hunit.ne_zero
  have hDP' : dP0 * v 0 + dP1 * v 1 = 0 := hDP
  have hDQ' : dQ0 * v 0 + dQ1 * v 1 = 0 := hDQ
  have hv0 : v 0 = 0 := by
    have hcomb : (dP0 * dQ1 - dP1 * dQ0) * v 0 = 0 := by
      linear_combination dQ1 * hDP' - dP1 * hDQ'
    exact (mul_eq_zero.mp hcomb).resolve_left hdet
  have hv1 : v 1 = 0 := by
    have hdet2 : dQ0 * dP1 - dP0 * dQ1 ≠ 0 := by
      have heq : dQ0 * dP1 - dP0 * dQ1 = -(dP0 * dQ1 - dP1 * dQ0) := by ring
      rw [heq]
      exact neg_ne_zero.mpr hdet
    have hcomb : (dQ0 * dP1 - dP0 * dQ1) * v 1 = 0 := by
      linear_combination dQ0 * hDP' - dP0 * hDQ'
    exact (mul_eq_zero.mp hcomb).resolve_left hdet2
  apply hv
  funext i
  fin_cases i
  · exact hv0
  · exact hv1

end PlanarJacobian


theorem Conjectures.Tfc.Width01 : (by
    classical
    exact ∀ {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ), IsCompact K → K.Nonempty → ContinuousOn A K → ContinuousOn h K → ∀ t : ℝ, ∃ a : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) a ∧ IsCompact (K ∩ {x | A x + t * h x = a}) ∧ (K ∩ {x | A x + t * h x = a}).Nonempty) := by
  classical
  exact TfcWidth.width_01
