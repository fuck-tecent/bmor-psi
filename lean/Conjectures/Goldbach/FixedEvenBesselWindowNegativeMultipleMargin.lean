import Mathlib
import Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin.BesselWindow
import Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin.BesselAsymptotic
import Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin.CharacterSum

open FixedEvenBesselMargin Filter Topology
open scoped BigOperators

theorem Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin : (by
  classical
  exact let g := fun (B y : ℝ) =>
      ((∫ t : ℝ, (Real.exp (-Real.exp (-B)*Real.cosh (2*t)) : ℂ) *
        Complex.exp (-((t*y : ℝ) : ℂ)*Complex.I)).re)/(2*Real.pi)
    let M := fun (B c : ℝ) => ∫ y : ℝ, Real.exp (c*y)*(g B y)^2
    let W := fun (B a x : ℝ) => if 0 < x then
      (x/a)^(-(1/2) : ℝ) * (g B (Real.log (x/a)))^2 / (a*M B (1/2)) else 0
    (∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ),
      χ.IsPrimitive → 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → Even N →
          let L := Real.log (N : ℝ)
          let l := Real.log L
          let a := M B (1/2)/(2*M B (3/2))
          let alpha := (301/100 : ℝ)*(Real.pi-3)/2
          let T := fun j : ℕ =>
            (2-(j : ℝ))*(∑ m ∈ (Finset.Ico 1 (j*N)).filter
              (fun m => (m*(j*N-m)).Coprime N),
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (j*N-m) *
                W B a ((m : ℝ)/N) * W B a (((j*N-m : ℕ) : ℝ)/N))
          Summable (fun j : ℕ => T (j+3)) ∧
            (N.totient : ℝ)/(N : ℝ)^2 * (∑' j : ℕ, T (j+3)) ≤
              -c * L^(-alpha)/(l*Real.log l)) := by
  intro g M W hGRH
  refine ⟨1, one_pos, ?_⟩
  intro B hB
  obtain ⟨u₁, u₂, η₁, hu₁, hu₁₂, hu₂, hη₁, hshort⟩ := exists_short_window B
  obtain ⟨c_len, c_val, K₀, hc_len, hc_val, hK₀100, hlong⟩ := exists_long_window hB
  obtain ⟨c₃, hc₃, N₁, hN₁16, hchar⟩ := character_sum_lower_bound hGRH hu₁ hu₁₂ hu₂ hc_len
  -- Choose N₀ large enough that N ≥ N₀ implies N ≥ N₁, L ≥ exp 10, K ≥ K₀, and ⌈u₁ N⌉₊ ≤ ⌊u₂ N⌋₊
  have hL_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hK_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (301 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 301 / 100)).comp hL_top
  have hev : ∀ᶠ N : ℕ in atTop,
      N₁ ≤ N ∧ Real.exp 10 ≤ Real.log (N : ℝ) ∧ K₀ ≤ (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop N₁,
      hL_top.eventually_ge_atTop (Real.exp 10),
      hK_top.eventually_ge_atTop K₀] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev
  let c : ℝ := (1 / 2) * η₁ * c_val * c₃ * (100 / 301)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, max 16 N₂, le_max_left _ _, ?_⟩
  intro N hN _hEven
  obtain ⟨hNN₁, hL_exp10, hK_ge_K₀⟩ := hN₂ N ((le_max_right 16 N₂).trans hN)
  have hN16 : 16 ≤ N := le_trans (le_max_left 16 N₂) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set L : ℝ := Real.log (N : ℝ)
  set l : ℝ := Real.log L
  set a : ℝ := aWin B
  set alpha : ℝ := (301 / 100 : ℝ) * (Real.pi - 3) / 2
  let T : ℕ → ℝ := fun j : ℕ =>
    (2 - (j : ℝ)) * (∑ m ∈ (Finset.Ico 1 (j * N)).filter
      (fun m => (m * (j * N - m)).Coprime N),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (j * N - m) *
        WWin B a ((m : ℝ) / N) * WWin B a (((j * N - m : ℕ) : ℝ) / N))
  have hsumT : Summable (fun j : ℕ => T (j + 3)) := summable_T_shift B N (by omega)
  refine ⟨hsumT, ?_⟩
  -- Positivity of L, l, log l, K
  have hL_ge : 10 ≤ L := by
    have : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    exact this.trans hL_exp10
  have hl_ge10 : 10 ≤ l := by
    have := Real.log_le_log (Real.exp_pos 10) hL_exp10
    rwa [Real.log_exp] at this
  have hll_pos : 0 < Real.log l := Real.log_pos (by linarith)
  set K : ℝ := L ^ (301 / 100 : ℝ)
  have hK100 : 100 ≤ K := hK₀100.trans hK_ge_K₀
  have hKpos : 0 < K := by linarith
  have hlogK_eq : Real.log K = (301 / 100 : ℝ) * l := by
    dsimp [K, l]; rw [Real.log_rpow (by linarith)]
  have hlogK_pos : 0 < Real.log K := by rw [hlogK_eq]; positivity
  -- Extract the long positive window [K₁, K₂] ⊆ [K, 3K]
  obtain ⟨K₁, K₂, hK₁, hK₁₂, hK₂, hlen, hWlong⟩ := hlong K hK_ge_K₀
  -- Apply character_sum_lower_bound
  have hchar_lb := hchar N hNN₁ K₁ K₂ hK₁ hK₁₂ hK₂ hlen
  -- Set index bounds
  set M₁ : ℕ := ⌈u₁ * (N : ℝ)⌉₊
  set M₂ : ℕ := ⌊u₂ * (N : ℝ)⌋₊
  set N₁' : ℕ := ⌈K₁ * (N : ℝ)⌉₊
  set N₂' : ℕ := ⌊K₂ * (N : ℝ)⌋₊
  set J : ℕ := ⌈3 * K + 2⌉₊
  have ha_pos : 0 < a := aWin_pos B
  -- Every term -T (j + 3) is nonnegative
  have hT_nonpos : ∀ j : ℕ, 0 ≤ -T (j + 3) := by
    intro j
    dsimp only [T]
    have hcoeff : 0 ≤ -((2 : ℝ) - ((j + 3 : ℕ) : ℝ)) := by push_cast; linarith
    have hinner : 0 ≤ ∑ m ∈ (Finset.Ico 1 ((j + 3) * N)).filter
        (fun m => (m * ((j + 3) * N - m)).Coprime N),
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt ((j + 3) * N - m) *
          WWin B a ((m : ℝ) / N) * WWin B a (((((j + 3) * N - m : ℕ)) : ℝ) / N) := by
      apply Finset.sum_nonneg; intro m _
      exact mul_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg) (WWin_nonneg B a _ ha_pos))
        (WWin_nonneg B a _ ha_pos)
    rw [← neg_mul]
    exact mul_nonneg hcoeff hinner
  -- Partial sum bound from summability: ∑_{j < J + 1} (-T (j + 3)) ≤ -(∑' j, T (j + 3))
  have hpart_le_tsum : (∑ j ∈ Finset.range (J + 1), -T (j + 3)) ≤ -(∑' j : ℕ, T (j + 3)) := by
    rw [← tsum_neg]
    exact hsumT.neg.sum_le_tsum (Finset.range (J + 1)) fun j _ => hT_nonpos j
  -- Define fiber sets F j of m ∈ [M₁, M₂] whose partner n = (j + 3) * N - m lies in [N₁', N₂']
  let F (j : ℕ) : Finset ℕ :=
    (Finset.Icc M₁ M₂).filter fun m =>
      m ∈ Finset.Ico 1 ((j + 3) * N) ∧ (m * ((j + 3) * N - m)).Coprime N ∧
        (j + 3) * N - m ∈ Finset.Icc N₁' N₂'
  let S_pair : Finset (ℕ × ℕ) :=
    (Finset.Icc M₁ M₂ ×ˢ Finset.Icc N₁' N₂').filter fun p =>
      (p.1 * p.2).Coprime N ∧ N ∣ p.1 + p.2
  -- Lower bound each -T (j + 3) by (K / 2) * ∑_{m ∈ F j} Λ m * Λ ((j+3)N - m) * W * W
  have hrow_lb : ∀ j ∈ Finset.range (J + 1),
      (K / 2) * (∑ m ∈ F j,
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt ((j + 3) * N - m) *
          WWin B a ((m : ℝ) / N) * WWin B a (((((j + 3) * N - m : ℕ)) : ℝ) / N)) ≤ -T (j + 3) := by
    intro j _
    by_cases hne : (F j).Nonempty
    · obtain ⟨m₀, hm₀⟩ := hne
      have hm₀' := Finset.mem_filter.mp hm₀
      have hn₀_ge : N₁' ≤ (j + 3) * N - m₀ := (Finset.mem_Icc.mp hm₀'.2.2.2).1
      have hK_le_j3 : K ≤ ((j + 3 : ℕ) : ℝ) := by
        have h1 : K₁ * (N : ℝ) ≤ (N₁' : ℝ) := Nat.le_ceil _
        have h2 : (N₁' : ℝ) ≤ (((j + 3) * N - m₀ : ℕ) : ℝ) := by exact_mod_cast hn₀_ge
        have h3 : (((j + 3) * N - m₀ : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) * (N : ℝ) := by
          have : (j + 3) * N - m₀ ≤ (j + 3) * N := Nat.sub_le _ _
          exact_mod_cast this
        have h4 : K * (N : ℝ) ≤ ((j + 3 : ℕ) : ℝ) * (N : ℝ) := by nlinarith
        exact le_of_mul_le_mul_right h4 hNpos
      have hcoeff : K / 2 ≤ -((2 : ℝ) - ((j + 3 : ℕ) : ℝ)) := by linarith
      have hF_sub : F j ⊆ (Finset.Ico 1 ((j + 3) * N)).filter
          (fun m => (m * ((j + 3) * N - m)).Coprime N) := by
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hm'.2.1, hm'.2.2.1⟩
      have hsum_sub : (∑ m ∈ F j,
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt ((j + 3) * N - m) *
            WWin B a ((m : ℝ) / N) * WWin B a (((((j + 3) * N - m : ℕ)) : ℝ) / N)) ≤
          ∑ m ∈ (Finset.Ico 1 ((j + 3) * N)).filter (fun m => (m * ((j + 3) * N - m)).Coprime N),
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt ((j + 3) * N - m) *
              WWin B a ((m : ℝ) / N) * WWin B a (((((j + 3) * N - m : ℕ)) : ℝ) / N) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hF_sub
        intro m _ _
        exact mul_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg) (WWin_nonneg B a _ ha_pos))
          (WWin_nonneg B a _ ha_pos)
      dsimp only [T]
      rw [← neg_mul]
      exact mul_le_mul hcoeff hsum_sub
        (Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (mul_nonneg
          ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
          (WWin_nonneg B a _ ha_pos)) (WWin_nonneg B a _ ha_pos))
        (by linarith)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
      exact hT_nonpos j
  have hu₂_pos : 0 < u₂ := hu₁.trans hu₁₂
  have hK₂_pos : 0 < K₂ := by linarith
  -- Reindex ∑_{j < J+1} ∑_{m ∈ F j} ... = ∑_{p ∈ S_pair} ...
  have hreindex : (∑ j ∈ Finset.range (J + 1), ∑ m ∈ F j,
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt ((j + 3) * N - m) *
          WWin B a ((m : ℝ) / N) * WWin B a (((((j + 3) * N - m : ℕ)) : ℝ) / N)) =
      ∑ p ∈ S_pair,
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
          WWin B a ((p.1 : ℝ) / N) * WWin B a ((p.2 : ℝ) / N) := by
    rw [← Finset.sum_sigma (Finset.range (J + 1)) F (fun x : (_ : ℕ) × ℕ =>
        ArithmeticFunction.vonMangoldt x.2 * ArithmeticFunction.vonMangoldt ((x.1 + 3) * N - x.2) *
          WWin B a ((x.2 : ℝ) / N) * WWin B a (((((x.1 + 3) * N - x.2 : ℕ)) : ℝ) / N))]
    refine Finset.sum_nbij (fun x => (x.2, (x.1 + 3) * N - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨j, m⟩
      have hx' := Finset.mem_sigma.mp hx
      have hm' := Finset.mem_filter.mp hx'.2
      have hm_lt : m < (j + 3) * N := (Finset.mem_Ico.mp hm'.2.1).2
      simp only [S_pair, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hm'.1, hm'.2.2.2⟩, hm'.2.2.1, ?_⟩
      rw [Nat.add_sub_of_le hm_lt.le]
      exact dvd_mul_left N (j + 3)
    · intro x hx y hy hxy
      rcases x with ⟨j₁, m₁⟩
      rcases y with ⟨j₂, m₂⟩
      have hm₁_lt : m₁ < (j₁ + 3) * N := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2.1).2
      have hm₂_lt : m₂ < (j₂ + 3) * N := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2.1).2
      have hm_eq : m₁ = m₂ := congrArg Prod.fst hxy
      have hn_eq : (j₁ + 3) * N - m₁ = (j₂ + 3) * N - m₂ := congrArg Prod.snd hxy
      have hmul : (j₁ + 3) * N = (j₂ + 3) * N := by omega
      have hj_eq : j₁ = j₂ := by
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) hmul
        omega
      subst hj_eq; subst hm_eq; rfl
    · intro p hp
      rcases p with ⟨m, n⟩
      simp only [Finset.mem_coe, S_pair, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hm_icc, hn_icc⟩, hcop, hdvd⟩ := hp
      obtain ⟨r, hr⟩ := hdvd
      have hm_ge1 : 1 ≤ m := by
        have h1 : (0 : ℝ) < u₁ * (N : ℝ) := by positivity
        have h2 : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
          have hle : u₁ * (N : ℝ) ≤ (M₁ : ℝ) := Nat.le_ceil _
          rw [h0] at hle; norm_num at hle; linarith
        exact le_trans h2 (Finset.mem_Icc.mp hm_icc).1
      have hm_ltN : m < N := by
        have h1 : M₂ < N := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
        exact lt_of_le_of_lt (Finset.mem_Icc.mp hm_icc).2 h1
      have hn_ge : K * (N : ℝ) ≤ (n : ℝ) := by
        have h1 : K₁ * (N : ℝ) ≤ (N₁' : ℝ) := Nat.le_ceil _
        have h2 : (N₁' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_icc).1
        nlinarith
      have hn_le : (n : ℝ) ≤ 3 * K * (N : ℝ) := by
        have h1 : (n : ℝ) ≤ (N₂' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_icc).2
        have h2 : (N₂' : ℝ) ≤ K₂ * (N : ℝ) := Nat.floor_le (by positivity)
        nlinarith
      have hr_ge3 : 3 ≤ r := by
        have h1 : K * (N : ℝ) ≤ (r : ℝ) * (N : ℝ) := by
          have hmn : (m : ℝ) + (n : ℝ) = (r : ℝ) * (N : ℝ) := by
            have : m + n = r * N := by linarith
            exact_mod_cast this
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : K ≤ (r : ℝ) := le_of_mul_le_mul_right h1 hNpos
        have h3 : (3 : ℝ) ≤ (r : ℝ) := by linarith
        exact_mod_cast h3
      have hr_le : r - 3 < J + 1 := by
        have hmn : (r : ℝ) * (N : ℝ) = (m : ℝ) + (n : ℝ) := by
          have : r * N = m + n := by linarith
          exact_mod_cast this
        have h1 : (r : ℝ) * (N : ℝ) < (3 * K + 1) * (N : ℝ) := by
          have hmR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hm_ltN
          linarith
        have h2 : (r : ℝ) < 3 * K + 1 := lt_of_mul_lt_mul_right h1 hNpos.le
        have h3 : 3 * K + 2 ≤ (J : ℝ) := Nat.le_ceil _
        have h4 : (r : ℝ) < (J : ℝ) := by linarith
        have h5 : r < J := by exact_mod_cast h4
        omega
      refine ⟨⟨r - 3, m⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        refine ⟨hr_le, ?_⟩
        simp only [F, Finset.mem_filter, Finset.mem_Ico]
        have hr_eq : (r - 3 + 3) * N = m + n := by
          rw [Nat.sub_add_cancel hr_ge3]; linarith
        have hsub_eq : (r - 3 + 3) * N - m = n := by omega
        have hn_pos : 0 < n := by
          have : (0 : ℝ) < (n : ℝ) := by nlinarith
          exact_mod_cast this
        refine ⟨hm_icc, ⟨hm_ge1, by omega⟩, ?_, ?_⟩
        · rwa [hsub_eq]
        · rwa [hsub_eq]
      · have hr_eq : (r - 3 + 3) * N = m + n := by
          rw [Nat.sub_add_cancel hr_ge3]; linarith
        ext
        · rfl
        · dsimp only; omega
    · intro x _
      rfl
  -- Pointwise lower bound on W(m/N) * W(n/N) over S_pair
  have hW_pair_lb : (η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
      (∑ p ∈ S_pair, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) ≤
      ∑ p ∈ S_pair,
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
          WWin B a ((p.1 : ℝ) / N) * WWin B a ((p.2 : ℝ) / N) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rcases p with ⟨m, n⟩
    simp only [S_pair, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hm_mem : (m : ℝ) / (N : ℝ) ∈ Set.Icc u₁ u₂ := by
      constructor
      · rw [le_div_iff₀ hNpos]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hp.1.1.1)
      · rw [div_le_iff₀ hNpos]
        exact (by exact_mod_cast hp.1.1.2 : (m : ℝ) ≤ M₂).trans (Nat.floor_le (by positivity))
    have hn_mem : (n : ℝ) / (N : ℝ) ∈ Set.Icc K₁ K₂ := by
      constructor
      · rw [le_div_iff₀ hNpos]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hp.1.2.1)
      · rw [div_le_iff₀ hNpos]
        exact (by exact_mod_cast hp.1.2.2 : (n : ℝ) ≤ N₂').trans (Nat.floor_le (by positivity))
    have hWm := hshort _ hm_mem
    have hWn := hWlong _ hn_mem
    have hprodW : η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K) ≤
        WWin B a ((m : ℝ) / N) * WWin B a ((n : ℝ) / N) :=
      mul_le_mul hWm hWn (by positivity) (WWin_nonneg B a _ ha_pos)
    have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
    have hmul := mul_le_mul_of_nonneg_left hprodW hΛ_nn
    linarith
  -- Relate ∑_{p ∈ S_pair} Λ p.1 * Λ p.2 to the nested sum in hchar_lb
  have hSpair_eq : (∑ p ∈ S_pair, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2) =
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁' N₂',
        if (m * n).Coprime N ∧ N ∣ m + n then
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
        else 0 := by
    rw [Finset.sum_filter, Finset.sum_product]
  -- Chain all inequalities together!
  have hneg_tsum_lb :
      (K / 2) * (η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
        (c₃ * K / Real.log l) ≤
      (N.totient : ℝ) / (N : ℝ) ^ 2 * -(∑' j : ℕ, T (j + 3)) := by
    have h1 : (K / 2) * (η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
        (∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁' N₂',
          if (m * n).Coprime N ∧ N ∣ m + n then
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
          else 0) ≤
        -(∑' j : ℕ, T (j + 3)) := by
      calc _ = (K / 2) * ((η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
              (∑ p ∈ S_pair, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2)) := by
            rw [hSpair_eq, mul_assoc]
        _ ≤ (K / 2) * (∑ p ∈ S_pair,
              ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
                WWin B a ((p.1 : ℝ) / N) * WWin B a ((p.2 : ℝ) / N)) :=
            mul_le_mul_of_nonneg_left hW_pair_lb (by positivity)
        _ = ∑ j ∈ Finset.range (J + 1), (K / 2) * (∑ m ∈ F j,
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt ((j + 3) * N - m) *
                WWin B a ((m : ℝ) / N) * WWin B a (((((j + 3) * N - m : ℕ)) : ℝ) / N)) := by
            rw [← hreindex, Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.range (J + 1), -T (j + 3) := Finset.sum_le_sum hrow_lb
        _ ≤ -(∑' j : ℕ, T (j + 3)) := hpart_le_tsum
    calc (K / 2) * (η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
          (c₃ * K / Real.log l)
        ≤ (K / 2) * (η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
          ((N.totient : ℝ) / (N : ℝ) ^ 2 *
            (∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁' N₂',
              if (m * n).Coprime N ∧ N ∣ m + n then
                ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
              else 0)) :=
          mul_le_mul_of_nonneg_left hchar_lb (by positivity)
      _ = (N.totient : ℝ) / (N : ℝ) ^ 2 *
          ((K / 2) * (η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
            (∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁' N₂',
              if (m * n).Coprime N ∧ N ∣ m + n then
                ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
              else 0)) := by ring
      _ ≤ (N.totient : ℝ) / (N : ℝ) ^ 2 * -(∑' j : ℕ, T (j + 3)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Simplify LHS algebraically to c * L^(-alpha) / (l * Real.log l)
  have hlhs_eq : (K / 2) * (η₁ * (c_val * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) / Real.log K)) *
      (c₃ * K / Real.log l) = c * L ^ (-alpha) / (l * Real.log l) := by
    have hKpow : K * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) * K = L ^ (-alpha) := by
      have h1 : K * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) * K = K ^ (-(Real.pi - 3) / 2) := by
        calc K * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) * K
            = K ^ (1 : ℝ) * K ^ (-(1 / 2 : ℝ) - Real.pi / 2) * K ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = K ^ ((1 : ℝ) + (-(1 / 2 : ℝ) - Real.pi / 2) + 1) := by
              rw [← Real.rpow_add hKpos, ← Real.rpow_add hKpos]
          _ = K ^ (-(Real.pi - 3) / 2) := by congr 1; ring
      rw [h1]
      dsimp [K, alpha]
      rw [← Real.rpow_mul (by linarith)]
      congr 1; ring
    rw [hlogK_eq]
    dsimp [c]
    rw [← hKpow]
    have hl_ne : l ≠ 0 := by linarith
    have hll_ne : Real.log l ≠ 0 := hll_pos.ne'
    field_simp [hl_ne, hll_ne]
  rw [hlhs_eq] at hneg_tsum_lb
  change (N.totient : ℝ) / (N : ℝ) ^ 2 * (∑' j : ℕ, T (j + 3)) ≤ -c * L ^ (-alpha) / (l * Real.log l)
  linarith [show (N.totient : ℝ) / (N : ℝ) ^ 2 * -(∑' j : ℕ, T (j + 3)) =
    -((N.totient : ℝ) / (N : ℝ) ^ 2 * (∑' j : ℕ, T (j + 3))) by ring,
    show -c * L ^ (-alpha) / (l * Real.log l) = -(c * L ^ (-alpha) / (l * Real.log l)) by ring]
