import Conjectures.Erdos.P1201

/- The self-contained mean-zero bridge below is the proof published in
   516e648c6ae550ddc228eac952039dfd06c2f266. Names are scoped here to
   remain compatible with the separately published module. -/
namespace WirsingHalasz

/- Reuses verified P1201 at c400ca14a3bc270f03d6f3aa41e97cc9559346e9. -/

section

open Set Filter

namespace HalaszCompact

/-- Pointwise monotone divergence of continuous functions is uniform on a compact set. -/
theorem uniform_on_compact {K : Set ℝ} (hK : IsCompact K)
    {D : ℕ → ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (D n) K)
    (hmono : ∀ t ∈ K, Monotone (fun n => D n t))
    (hdiv : ∀ t ∈ K, ∀ M : ℝ, ∃ n, M ≤ D n t)
    (M : ℝ) :
    ∃ n, ∀ t ∈ K, M ≤ D n t := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : ℕ → Set K := fun n => {t | M < D n t}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    exact isOpen_lt continuous_const (hcont n).domRestrict
  have hcover : (Set.univ : Set K) ⊆ ⋃ n, U n := by
    intro t _
    obtain ⟨n, hn⟩ := hdiv t t.property (M + 1)
    exact Set.mem_iUnion.mpr ⟨n, lt_of_lt_of_le (lt_add_one M) hn⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · intro t ht
      exact ht.trans_le (hmono t t.property (le_max_left i j))
    · intro t ht
      exact ht.trans_le (hmono t t.property (le_max_right i j))
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U hUo hcover hdir
  refine ⟨n, ?_⟩
  intro t ht
  exact (hn (Set.mem_univ (⟨t, ht⟩ : K))).le

/-- All sufficiently large indices satisfy the uniform bound. -/
theorem eventually_uniform_on_compact {K : Set ℝ} (hK : IsCompact K)
    {D : ℕ → ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (D n) K)
    (hmono : ∀ t ∈ K, Monotone (fun n => D n t))
    (hdiv : ∀ t ∈ K, ∀ M : ℝ, ∃ n, M ≤ D n t)
    (M : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ K, M ≤ D n t := by
  obtain ⟨n, hn⟩ := uniform_on_compact hK hcont hmono hdiv M
  exact Filter.eventually_atTop.mpr ⟨n, fun m hm t ht =>
    (hn t ht).trans (hmono t ht hm)⟩

/-- An explicit threshold version convenient when combining other eventual estimates. -/
theorem threshold_uniform_on_compact {K : Set ℝ} (hK : IsCompact K)
    {D : ℕ → ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (D n) K)
    (hmono : ∀ t ∈ K, Monotone (fun n => D n t))
    (hdiv : ∀ t ∈ K, ∀ M : ℝ, ∃ n, M ≤ D n t)
    (M : ℝ) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ t ∈ K, M ≤ D n t := by
  exact Filter.eventually_atTop.mp
    (eventually_uniform_on_compact hK hcont hmono hdiv M)

end HalaszCompact

open OAI.TwoPointCorrelations
open scoped BigOperators ComplexConjugate

namespace HalaszCompact

theorem prime_cpow_twist {p : ℕ} (hp : p.Prime) (t : ℝ) :
    (p : ℂ) ^ (-(t : ℂ) * Complex.I) = conj (mrtArchimedeanTwist t p) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
    mrtArchimedeanTwist, ← Complex.exp_conj]
  congr 1
  rw [← Complex.natCast_log]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
  ring

theorem primesUpTo_eq (N : ℕ) :
    primesUpTo N = (Finset.Icc 2 N).filter Nat.Prime := by
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.two_le, Nat.lt_succ_iff.mp hpN⟩, hp⟩
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_iff.mpr hpN, hp⟩

theorem distance_eq_prime_cpow_sum (f : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    squaredDistance f (mrtArchimedeanTwist t) N =
      Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
        (fun p : ℕ =>
          (1 - (f p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)) := by
  rw [squaredDistance, primesUpTo_eq]
  apply Finset.sum_congr rfl
  intro p hp
  rw [prime_cpow_twist (Finset.mem_filter.mp hp).2 t]

theorem distance_continuous (f : ℕ → ℂ) (N : ℕ) :
    Continuous (fun t : ℝ => squaredDistance f (mrtArchimedeanTwist t) N) := by
  unfold squaredDistance mrtArchimedeanTwist
  fun_prop

theorem distance_mono (f : ℕ → ℂ) (hf : OneBounded f) (t : ℝ) :
    Monotone (fun N : ℕ => squaredDistance f (mrtArchimedeanTwist t) N) := by
  intro M N hMN
  unfold squaredDistance
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpM, hprime⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hpM) (Nat.add_le_add_right hMN 1)), hprime⟩
  · intro p hp _
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hnorm : ‖f p * conj (mrtArchimedeanTwist t p)‖ ≤ 1 := by
      simpa only [norm_mul, Complex.norm_conj, mrtArchimedeanTwist_norm, mul_one] using hf p hprime.pos
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm))
      (Nat.cast_nonneg p)

theorem distance_uniform (f : ℕ → ℂ) (hf : OneBounded f)
    (hdiv : ∀ t : ℝ, ∀ M : ℝ, ∃ P : ℕ,
      M ≤ Finset.sum ((Finset.Icc 2 P).filter Nat.Prime)
        (fun p : ℕ =>
          (1 - (f p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ)))
    (T M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      M ≤ squaredDistance f (mrtArchimedeanTwist t) N := by
  have hdiv' : ∀ t ∈ Set.Icc (-T) T, ∀ B : ℝ, ∃ N : ℕ,
      B ≤ squaredDistance f (mrtArchimedeanTwist t) N := by
    intro t _ B
    obtain ⟨N, hN⟩ := hdiv t B
    refine ⟨N, ?_⟩
    rwa [distance_eq_prime_cpow_sum]
  have h := eventually_uniform_on_compact
    (isCompact_Icc : IsCompact (Set.Icc (-T) T))
    (fun N => (distance_continuous f N).continuousOn)
    (fun t _ => distance_mono f hf t) hdiv' M
  exact h.mono (fun N hN t ht => hN t (abs_le.mp ht))

end HalaszCompact

end

section

open Filter
open scoped Topology

namespace HalaszScalar

theorem coefficient_bound (M C : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ Z : ℝ, 0 ≤ Z →
      Z ^ 2 ≤ 2*M*(Real.log (Real.log (N : ℝ))+C) →
      Real.exp (Z+8) ≤ (Real.log (N : ℝ)) ^ (1/32 : ℝ) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLL := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hN)
  filter_upwards [hLL.eventually_ge_atTop (max 512 (max (16384*M) |C|)),
    hN.eventually_ge_atTop 2] with N hL hN2
  intro Z hZ hsq
  let L : ℝ := Real.log (Real.log (N : ℝ))
  have hL512 : 512 ≤ L := (le_max_left _ _).trans hL
  have hLlarge : 16384*M ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL
  have hLC : |C| ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hCL : C ≤ L := (le_abs_self C).trans hLC
  have hprod := mul_nonneg hL0 (sub_nonneg.mpr hLlarge)
  have hMC := mul_nonneg hM (sub_nonneg.mpr hCL)
  have hsq' : Z^2 ≤ (L/64)^2 := by
    change Z^2 ≤ 2*M*(L+C) at hsq
    nlinarith
  have hZL : Z ≤ L/64 := (sq_le_sq₀ hZ (by positivity)).mp hsq'
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  rw [Real.rpow_def_of_pos hlog]
  apply Real.exp_le_exp.mpr
  change Z+8 ≤ L*(1/32)
  linarith

end HalaszScalar

end

section

open Filter

namespace HalaszFloor

noncomputable def D (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / (Real.log (N : ℝ)) ^ 20⌋₊

theorem geometry_of_bound (N : ℕ)
    (hN : (4 : ℝ) ≤ N)
    (hlog : 1 ≤ Real.log (N : ℝ))
    (hsmall : 2 * (Real.log (N : ℝ)) ^ 20 ≤ Real.sqrt (N : ℝ)) :
    2 ≤ D N ∧ D N ≤ N ∧
    Real.log (N : ℝ) / 2 ≤ Real.log (D N : ℝ) ∧
    (N : ℝ) / (D N : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 20 ∧
    (D N : ℝ) / (N : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ 20 := by
  let x : ℝ := N
  let L : ℝ := (Real.log x) ^ 20
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hN
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : 2 ≤ Real.sqrt x := by
    nlinarith only [hN, Real.sqrt_nonneg x, Real.sq_sqrt hx.le]
  have hsp : 0 < Real.sqrt x := by linarith only [hs]
  have hsmall' : 2 * L ≤ Real.sqrt x := hsmall
  have hquot : 2 * Real.sqrt x ≤ x / L := by
    apply (le_div_iff₀ hLp).mpr
    have hh := mul_le_mul_of_nonneg_right hsmall' (Real.sqrt_nonneg x)
    nlinarith only [hh, Real.sq_sqrt hx.le]
  have hquot2 : 2 ≤ x / L := by linarith only [hs, hquot]
  have hfloor : (D N : ℝ) ≤ x / L :=
    Nat.floor_le (div_nonneg hx.le hLp.le)
  have hfloor' : x / L < (D N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : x / L ≤ 2 * (D N : ℝ) := by linarith only [hfloor', hquot2]
  have hdsqrt : Real.sqrt x ≤ (D N : ℝ) := by linarith only [hfloor', hquot, hs]
  have hdp : 0 < (D N : ℝ) := hsp.trans_le hdsqrt
  have hdx : (D N : ℝ) ≤ x := by
    apply hfloor.trans
    apply (div_le_iff₀ hLp).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hx.le
  have hdlog : Real.log x / 2 ≤ Real.log (D N : ℝ) := by
    have hh := Real.log_le_log hsp hdsqrt
    rwa [Real.log_sqrt hx.le] at hh
  have hratio : x / (D N : ℝ) ≤ 2 * L := by
    apply (div_le_iff₀ hdp).mpr
    have hh := (div_le_iff₀ hLp).mp hhalf
    nlinarith only [hh]
  have hratio' : (D N : ℝ) / x ≤ 1 / L := by
    apply (div_le_iff₀ hx).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hfloor
  refine ⟨?_, ?_, hdlog, hratio, hratio'⟩
  · exact_mod_cast hs.trans hdsqrt
  · change (D N : ℝ) ≤ (N : ℝ) at hdx
    exact_mod_cast hdx

theorem eventually_geometry :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ D N ∧ D N ≤ N ∧
      Real.log (N : ℝ) / 2 ≤ Real.log (D N : ℝ) ∧
      (N : ℝ) / (D N : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 20 ∧
      (D N : ℝ) / (N : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ 20 := by
  have hpow : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ (20 : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (20 : ℝ)
      (by norm_num : 0 < (1 / 2 : ℝ))).bound (by norm_num)
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlarge := hcast.eventually (eventually_ge_atTop (4 : ℝ))
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hcast.eventually hpow, hlarge, hlog] with N hsmall hN hL
  apply geometry_of_bound N hN hL
  have hL0 : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hL
  have hh : (Real.log (N : ℝ)) ^ 20 ≤ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
    simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0 20), abs_of_nonneg (Real.sqrt_nonneg _)] using hsmall
  linarith only [hh]

end HalaszFloor

end

section

open Filter
open scoped Topology
namespace HalaszScalar
noncomputable def envelope (K L : ℝ) : ℝ :=
  2*L^(-(1/32 : ℝ)) + 36*K/L +
    2*K*((1+Real.log 2)*L^(-(31/32 : ℝ)) + 20*(Real.log L/L^(31/32 : ℝ)))
noncomputable def rawBudget (K N D L : ℝ) : ℝ :=
  2*L^(1/32 : ℝ)/L^(1/16 : ℝ) +
    9*(1+L^8)*(K*L^(1/32 : ℝ)/Real.log D)*D/N +
    (K*L^(1/32 : ℝ)/Real.log D)*(1+Real.log (N/D))
theorem envelope_tendsto (K : ℝ) : Tendsto (envelope K) atTop (nhds 0) := by
  have h1 : Tendsto (fun L : ℝ => 2 * L ^ (-(1/32 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (y := (1/32 : ℝ)) (by norm_num)).const_mul (2 : ℝ)
  have h2 : Tendsto (fun L : ℝ => 36 * K / L) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (nhds 0)).const_mul (36*K)
  have h3 : Tendsto (fun L : ℝ => (1 + Real.log 2) * L ^ (-(31/32 : ℝ)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (y := (31/32 : ℝ)) (by norm_num)).const_mul (1+Real.log 2)
  have h4 : Tendsto (fun L : ℝ => 20 * (Real.log L / L ^ (31/32 : ℝ)))
      atTop (nhds 0) := by
    have hh : Tendsto (fun L : ℝ => Real.log L / L ^ (31/32 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (r := (31/32 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
    simpa only [mul_zero] using hh.const_mul (20 : ℝ)
  change Tendsto (fun L : ℝ => envelope K L) atTop (nhds 0)
  simpa only [envelope, add_zero, mul_zero] using
    (h1.add h2).add ((h3.add h4).const_mul (2*K))

theorem budget_le {K N D L : ℝ}
    (hK : 0 ≤ K) (hN : 0 < N) (hD : 0 < D) (hL : 1 ≤ L)
    (hlogD : L / 2 ≤ Real.log D)
    (hDN : D / N ≤ 1 / L ^ 20)
    (hND : N / D ≤ 2 * L ^ 20) :
    rawBudget K N D L ≤ envelope K L := by
  let E : ℝ := L ^ (1/32 : ℝ)
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hEp : 0 < E := Real.rpow_pos_of_pos hLp _
  have hlogDp : 0 < Real.log D := lt_of_lt_of_le (by positivity) hlogD
  have hEL : E ≤ L := by
    calc
      E ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one _
  have hH0 : 0 ≤ K * E / Real.log D := by positivity
  have hHsharp : K * E / Real.log D ≤ 2 * K * E / L := by
    calc
      _ ≤ K * E / (L / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hK hEp.le) (by positivity) hlogD
      _ = _ := by field_simp <;> ring
  have hHcoarse : K * E / Real.log D ≤ 2 * K := by
    apply hHsharp.trans
    apply (div_le_iff₀ hLp).mpr
    exact mul_le_mul_of_nonneg_left hEL (by positivity)
  have hpower8 : 1 ≤ L ^ (8 : ℕ) := one_le_pow₀ hL
  have hfactor : 1 + L ^ (8 : ℕ) ≤ 2 * L ^ 8 := by linarith
  have hpowRatio : L ^ (8 : ℕ) / L ^ 20 ≤ 1 / L := by
    apply (div_le_div_iff₀ (pow_pos hLp 20) hLp).mpr
    simpa only [one_mul, ← pow_succ] using
      (pow_le_pow_right₀ hL (by norm_num : (9 : ℕ) ≤ 20))
  have hsecond : 9 * (1 + L ^ 8) * (K * E / Real.log D) * D / N ≤ 36 * K / L := by
    calc
      _ = 9 * (1 + L ^ 8) * (K * E / Real.log D) * (D / N) := by ring
      _ ≤ 9 * (2 * L ^ 8) * (2 * K) * (1 / L ^ 20) := by
        gcongr
      _ = 36 * K * (L ^ 8 / L ^ 20) := by ring
      _ ≤ 36 * K * (1 / L) := mul_le_mul_of_nonneg_left hpowRatio (by positivity)
      _ = _ := by ring
  have hlogND : Real.log (N / D) ≤ Real.log 2 + 20 * Real.log L := by
    have hh := Real.log_le_log (div_pos hN hD) hND
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 20 hLp.ne'),
      Real.log_pow] at hh
    exact hh
  have hB : 0 ≤ 1 + Real.log 2 + 20 * Real.log L := by
    have hlogL := Real.log_nonneg hL
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hratio : E / L = L ^ (-(31/32 : ℝ)) := by
    calc
      E / L = L ^ (1/32 : ℝ) / L ^ (1 : ℝ) := by
        change L ^ (1/32 : ℝ) / L = L ^ (1/32 : ℝ) / L ^ (1 : ℝ)
        rw [Real.rpow_one]
      _ = L ^ ((1/32 : ℝ) - 1) := (Real.rpow_sub hLp _ _).symm
      _ = _ := by norm_num
  have hthird : (K * E / Real.log D) * (1 + Real.log (N / D)) ≤
      2 * K * ((1 + Real.log 2) * L ^ (-(31/32 : ℝ)) +
        20 * (Real.log L / L ^ (31/32 : ℝ))) := by
    calc
      _ ≤ (K * E / Real.log D) * (1 + Real.log 2 + 20 * Real.log L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlogND]) hH0
      _ ≤ (2 * K * E / L) * (1 + Real.log 2 + 20 * Real.log L) :=
        mul_le_mul_of_nonneg_right hHsharp hB
      _ = 2 * K * (E / L) * (1 + Real.log 2 + 20 * Real.log L) := by ring
      _ = 2 * K * L ^ (-(31/32 : ℝ)) *
          (1 + Real.log 2 + 20 * Real.log L) := by rw [hratio]
      _ = _ := by rw [Real.rpow_neg hLp.le]; ring
  have hfirst : 2 * E / L ^ (1/16 : ℝ) = 2 * L ^ (-(1/32 : ℝ)) := by
    calc
      _ = 2 * (L ^ (1/32 : ℝ) / L ^ (1/16 : ℝ)) := by dsimp [E]; ring
      _ = 2 * L ^ ((1/32 : ℝ) - 1/16) := by rw [Real.rpow_sub hLp]
      _ = _ := by norm_num
  change 2 * E / L ^ (1/16 : ℝ) +
      9 * (1 + L ^ 8) * (K * E / Real.log D) * D / N +
      (K * E / Real.log D) * (1 + Real.log (N / D)) ≤
    2 * L ^ (-(1/32 : ℝ)) + 36 * K / L +
      2 * K * ((1 + Real.log 2) * L ^ (-(31/32 : ℝ)) +
        20 * (Real.log L / L ^ (31/32 : ℝ)))
  rw [hfirst]
  exact add_le_add (add_le_add le_rfl hsecond) hthird

noncomputable def highBudget (K : ℝ) (N : ℕ) : ℝ :=
  rawBudget K (N : ℝ) (HalaszFloor.D N : ℝ) (Real.log (N : ℝ))

theorem budget_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (highBudget K) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hlog.eventually (eventually_ge_atTop (1 : ℝ))
  refine squeeze_zero' ?_ ?_ ((envelope_tendsto K).comp hlog)
  · filter_upwards [HalaszFloor.eventually_geometry, hlarge] with N hgeom hL
    have hDp : 0 < (HalaszFloor.D N : ℝ) := by exact_mod_cast (by omega : 0 < HalaszFloor.D N)
    have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hDN : (HalaszFloor.D N : ℝ) ≤ N := by exact_mod_cast hgeom.2.1
    have hlogD : 0 < Real.log (HalaszFloor.D N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < HalaszFloor.D N))
    have hlogND : 0 ≤ Real.log ((N : ℝ) / (HalaszFloor.D N : ℝ)) :=
      Real.log_nonneg ((one_le_div hDp).mpr hDN)
    have hlogN : 0 ≤ Real.log (N : ℝ) := le_trans zero_le_one hL
    dsimp [highBudget, rawBudget]
    positivity
  · filter_upwards [HalaszFloor.eventually_geometry, hlarge] with N hgeom hL
    have hDp : 0 < (HalaszFloor.D N : ℝ) := by exact_mod_cast (by omega : 0 < HalaszFloor.D N)
    have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact budget_le hK hNp hDp hL hgeom.2.2.1 hgeom.2.2.2.2 hgeom.2.2.2.1

end HalaszScalar

end

section

open Finset
namespace HalaszHighFrequency

theorem reciprocal_le_log_succ {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (n + 1 : ℕ) ≤ Real.log (n + 1 : ℕ) - Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos hn0 hs0)
  rw [Real.log_div hn0.ne' hs0.ne'] at hh
  have he : (n : ℝ) / (n + 1 : ℕ) - 1 = -((1 : ℝ) / (n + 1 : ℕ)) := by
    push_cast
    field_simp
    ring
  linarith

theorem abel_tail (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    {D N : ℕ} (hD : 1 ≤ D) (hDN : D ≤ N)
    {H : ℝ} (hH : 0 ≤ H)
    (hprefix : ∀ k, D ≤ k → k ≤ N → (∑ d ∈ Icc 1 k, g d) ≤ H * k) :
    (∑ d ∈ Ioc D N, g d / (d : ℝ)) ≤
      H * (1 + Real.log ((N : ℝ) / D)) := by
  have haux : ∀ n, D ≤ n → n ≤ N →
      (∑ d ∈ Ioc D n, g d / (d : ℝ)) ≤
      (∑ d ∈ Icc 1 n, g d) / (n : ℝ) +
        H * (Real.log n - Real.log D) := by
    intro n hDn
    induction n, hDn using Nat.le_induction with
    | base =>
        intro _
        simp only [Ioc_self, sum_empty, sub_self, mul_zero, add_zero]
        exact div_nonneg (sum_nonneg (fun n _ => hg n)) (Nat.cast_nonneg _)
    | succ n hDn ih =>
        intro hnN
        have hnN' : n ≤ N := by omega
        have hn1 : 1 ≤ n := hD.trans hDn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
        have hs0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hA := hprefix n hDn hnN'
        have hlog := reciprocal_le_log_succ hn1
        have hrec : (1 : ℝ) / n - 1 / (n + 1 : ℕ) ≥ 0 := by
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by norm_num))
        have hstep :
            (∑ d ∈ Icc 1 n, g d) / (n : ℝ) + g (n+1) / (n+1 : ℕ) ≤
            (∑ d ∈ Icc 1 (n+1), g d) / (n+1 : ℕ) +
              H * (Real.log (n+1 : ℕ) - Real.log n) := by
          rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
          have hprod := mul_le_mul_of_nonneg_right hA hrec
          have he : (H * (n : ℝ)) * (1 / (n : ℝ) - 1 / (n+1 : ℕ)) =
              H / (n+1 : ℕ) := by
            push_cast
            field_simp
            <;> ring
          rw [he] at hprod
          have hlog' := mul_le_mul_of_nonneg_left hlog hH
          simp only [div_eq_mul_inv] at hprod hlog' ⊢
          nlinarith
        rw [sum_Ioc_succ_top hDn]
        have hh := ih hnN'
        linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hD.trans hDN
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hh := haux N hDN le_rfl
  have hp : (∑ d ∈ Icc 1 N, g d) / (N : ℝ) ≤ H :=
    (div_le_iff₀ hNr).mpr (hprefix N hDN le_rfl)
  rw [Real.log_div hNr.ne' hDr.ne']
  nlinarith

theorem hyperbola_bound (a b : ℕ → ℂ) {D N : ℕ} (hD : 1 ≤ D) (hDN : D ≤ N)
    {E H R : ℝ} (hE : 0 ≤ E) (hH : 0 ≤ H) (hR : 0 < R)
    (hrec : (∑ d ∈ Icc 1 N, ‖a d‖ / (d : ℝ)) ≤ E)
    (hprefix : ∀ k, D ≤ k → k ≤ N → (∑ d ∈ Icc 1 k, ‖a d‖) ≤ H * k)
    (hphase : ∀ d ∈ Icc 1 N, ‖b d‖ ≤ 2 * ((N : ℝ) / d) / R + 9 * R)
    (htrivial : ∀ d ∈ Icc 1 N, ‖b d‖ ≤ (N : ℝ) / d) :
    ‖∑ d ∈ Icc 1 N, a d * b d‖ / (N : ℝ) ≤
      2 * E / R + 9 * R * H * D / N +
        H * (1 + Real.log ((N : ℝ) / D)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hD.trans hDN
  have hsets : Icc 1 N = Icc 1 D ∪ Ioc D N := by
    ext d
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hdisj : Disjoint (Icc 1 D) (Ioc D N) := by
    apply disjoint_left.mpr
    intro d hd hd'
    have := mem_Icc.mp hd
    have := mem_Ioc.mp hd'
    omega
  have hsub : Icc 1 D ⊆ Icc 1 N := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hDN⟩
  have hrect : (∑ d ∈ Icc 1 D, ‖a d‖ / (d : ℝ)) ≤ E := by
    refine le_trans ?_ hrec
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlo : (∑ d ∈ Icc 1 D, ‖a d‖ * ‖b d‖) ≤
      2 * (N : ℝ) * E / R + 9 * R * H * D := by
    calc
      _ ≤ ∑ d ∈ Icc 1 D, ‖a d‖ * (2 * ((N : ℝ) / d) / R + 9 * R) :=
        sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hphase d (hsub hd)) (norm_nonneg _))
      _ = (2 * (N : ℝ) / R) * (∑ d ∈ Icc 1 D, ‖a d‖ / (d : ℝ)) +
          9 * R * (∑ d ∈ Icc 1 D, ‖a d‖) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ (2 * (N : ℝ) / R) * E + 9 * R * (H * D) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hrect (by positivity))
          (mul_le_mul_of_nonneg_left (hprefix D le_rfl hDN) (by positivity))
      _ = _ := by ring
  have htail := abel_tail (fun d => ‖a d‖) (fun d => norm_nonneg _) hD hDN hH hprefix
  have hhi : (∑ d ∈ Ioc D N, ‖a d‖ * ‖b d‖) ≤
      (N : ℝ) * H * (1 + Real.log ((N : ℝ) / D)) := by
    calc
      _ ≤ ∑ d ∈ Ioc D N, ‖a d‖ * ((N : ℝ) / d) := by
        apply sum_le_sum
        intro d hd
        have hmem : d ∈ Icc 1 N := by
          obtain ⟨hdD, hdN⟩ := mem_Ioc.mp hd
          exact mem_Icc.mpr ⟨by omega, hdN⟩
        exact mul_le_mul_of_nonneg_left (htrivial d hmem) (norm_nonneg _)
      _ = (N : ℝ) * (∑ d ∈ Ioc D N, ‖a d‖ / (d : ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ (N : ℝ) * (H * (1 + Real.log ((N : ℝ) / D))) :=
        mul_le_mul_of_nonneg_left htail hN0.le
      _ = _ := by ring
  have htotal : ‖∑ d ∈ Icc 1 N, a d * b d‖ ≤
      2 * (N : ℝ) * E / R + 9 * R * H * D +
        (N : ℝ) * H * (1 + Real.log ((N : ℝ) / D)) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 N, ‖a d * b d‖ := norm_sum_le _ _
      _ = (∑ d ∈ Icc 1 D, ‖a d‖ * ‖b d‖) +
          ∑ d ∈ Ioc D N, ‖a d‖ * ‖b d‖ := by
        simp_rw [norm_mul]
        rw [hsets, sum_union hdisj]
      _ ≤ _ := add_le_add hlo hhi
  apply (div_le_div_of_nonneg_right htotal hN0.le).trans_eq
  field_simp
  <;> ring

open OAI.TwoPointCorrelations
open scoped ComplexConjugate

theorem discrepancy_mono (f : ℕ → ℂ) (t : ℝ) {n N : ℕ} (hnN : n ≤ N) :
    halaszPrimeDiscrepancy f t n ≤ halaszPrimeDiscrepancy f t N := by
  unfold halaszPrimeDiscrepancy
  exact sum_le_sum_of_subset_of_nonneg (halasz_prime_cutoff_subset hnN)
    (fun p hp _ => by positivity)

theorem untwist_phase_mean (f : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    halaszPhaseMean (halaszTwistedFunction f t) (-t) N = ∑ n ∈ Icc 1 N, f n := by
  unfold halaszPhaseMean halaszTwistedFunction
  apply sum_congr rfl
  intro n _
  have he : starRingEnd ℂ (mrtArchimedeanTwist t n) * halaszPowerPhase (-t) n = 1 := by
    unfold mrtArchimedeanTwist halaszPowerPhase
    simp only [neg_neg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    push_cast
    ring
  rw [mul_assoc, he, mul_one]


theorem twisted_exp_bound (f : ℕ → ℂ) (t E : ℝ) (k N : ℕ) (hkN : k ≤ N)
    (hdis : Real.exp (halaszPrimeDiscrepancy f t N + 8) ≤ E) :
    Real.exp (halaszPrimeDiscrepancy (halaszTwistedFunction f t) 0 k + 8) ≤ E := by
  rw [halasz_twisted_prime_discrepancy]
  have hmono : halaszPrimeDiscrepancy f t k ≤ halaszPrimeDiscrepancy f t N :=
    discrepancy_mono (n := k) (N := N) f t hkN
  have he : Real.exp (halaszPrimeDiscrepancy f t k + 8) ≤
      Real.exp (halaszPrimeDiscrepancy f t N + 8) :=
    Real.exp_le_exp.mpr (by linarith only [hmono])
  exact le_trans he hdis

set_option maxHeartbeats 1000000 in
theorem near_phase_hyperbola (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hfm : Multiplicative f) (hfb : OneBounded f)
    {N D : ℕ} (hD : 2 ≤ D) (hDN : D ≤ N) (t E : ℝ)
    (hE : 0 ≤ E)
    (hdis : Real.exp (halaszPrimeDiscrepancy f t N + 8) ≤ E) :
    let K := halaszPrimePowerLogConstant + 1
    let H := K * E / Real.log D
    ‖∑ n ∈ Icc 1 N, f n‖ / (N : ℝ) ≤
      2 * E / (1 + |t|) + 9 * (1 + |t|) * H * D / N +
        H * (1 + Real.log ((N : ℝ) / D)) := by
  let G := halaszTwistedFunction f t
  let K := halaszPrimePowerLogConstant + 1
  let H := K * E / Real.log D
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hK : 0 ≤ K := by dsimp [K, halaszPrimePowerLogConstant]; positivity
  have hH : 0 ≤ H := div_nonneg (mul_nonneg hK hE) hlogD.le
  have hG1 : G 1 = 1 := halasz_twisted_one f hf1 t
  have hGm : Multiplicative G := halasz_twisted_multiplicative f hfm t
  have hGb : OneBounded G := halasz_twisted_oneBounded f hfb t
  have hGdis (k : ℕ) (hkN : k ≤ N) :
      Real.exp (halaszPrimeDiscrepancy G 0 k + 8) ≤ E := by
    exact twisted_exp_bound f t E k N hkN hdis
  let a := fun d : ℕ => halaszUnitCorrection G d * halaszPowerPhase (-t) d
  let b := fun d : ℕ => ∑ m ∈ Icc 1 (N / d), halaszPowerPhase (-t) m
  have hanorm (d : ℕ) : ‖a d‖ = ‖halaszUnitCorrection G d‖ := by
    simp [a, norm_mul]
  have hrec : (∑ d ∈ Icc 1 N, ‖a d‖ / (d : ℝ)) ≤ E := by
    simp_rw [hanorm]
    exact (halasz_unit_correction_reciprocal G hGb hG1 N).trans (hGdis N le_rfl)
  have hpref : ∀ k, D ≤ k → k ≤ N → (∑ d ∈ Icc 1 k, ‖a d‖) ≤ H * k := by
    intro k hDk hkN
    have hk2 : 2 ≤ k := hD.trans hDk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hlogk : Real.log (D : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log hD0 (by exact_mod_cast hDk)
    simp_rw [hanorm]
    calc
      _ ≤ K * k / Real.log k * Real.exp (halaszPrimeDiscrepancy G 0 k + 8) :=
        halasz_unit_correction_mean G hGb hG1 k hk2
      _ ≤ K * k / Real.log k * E := mul_le_mul_of_nonneg_left (hGdis k hkN)
        (div_nonneg (mul_nonneg hK hk0.le) (hlogD.le.trans hlogk))
      _ ≤ K * k / Real.log D * E := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg hK hk0.le) hlogD hlogk) hE
      _ = H * k := by dsimp [H]; ring
  have hphase : ∀ d ∈ Icc 1 N, ‖b d‖ ≤ 2 * ((N : ℝ) / d) / (1 + |t|) + 9 * (1 + |t|) := by
    intro d _
    have hh := OAI.JointDickman.power_phase_sum_bound (-t) (N / d : ℕ) (by positivity)
    simp only [Nat.floor_natCast, abs_neg] at hh
    apply hh.trans
    gcongr
    exact Nat.cast_div_le
  have htriv : ∀ d ∈ Icc 1 N, ‖b d‖ ≤ (N : ℝ) / d := by
    intro d _
    have hh : ‖b d‖ ≤ (N / d : ℕ) := by
      calc
        _ ≤ ∑ m ∈ Icc 1 (N / d), ‖halaszPowerPhase (-t) m‖ := norm_sum_le _ _
        _ = _ := by simp
    exact hh.trans Nat.cast_div_le
  have hh := hyperbola_bound a b (by omega : 1 ≤ D) hDN hE hH
    (by positivity : 0 < 1 + |t|) hrec hpref hphase htriv
  have he : (∑ d ∈ Icc 1 N, a d * b d) = ∑ n ∈ Icc 1 N, f n :=
    (halasz_phase_mean_hyperbola G hGm hG1 (-t) N).symm.trans (untwist_phase_mean f t N)
  rw [he] at hh
  exact hh

end HalaszHighFrequency

end

section

open Filter Finset OAI.TwoPointCorrelations
open scoped Topology ComplexConjugate
namespace HalaszHighFrequency

theorem discrepancy_exp_eventually (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ (f : ℕ → ℂ), OneBounded f → ∀ t : ℝ,
      squaredDistance f (mrtArchimedeanTwist t) N ≤ M →
      Real.exp (halaszPrimeDiscrepancy f t N + 8) ≤ (Real.log (N : ℝ)) ^ (1/32 : ℝ) := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  filter_upwards [HalaszScalar.coefficient_bound M C hM, eventually_ge_atTop (2 : ℕ)]
    with N hscalar hN
  intro f hfb t hdist
  have hmass := hC (N : ℝ) (by exact_mod_cast hN)
  rw [mrt_sievePrimesUpTo_nat] at hmass
  have hmassup : (∑ p ∈ primesUpTo N, (1 : ℝ) / p) ≤ Real.log (Real.log N) + C := by
    linarith [(abs_le.mp hmass).2]
  have hmass0 : 0 ≤ ∑ p ∈ primesUpTo N, (1 : ℝ) / p := sum_nonneg (fun p _ => by positivity)
  have hz0 : 0 ≤ halaszPrimeDiscrepancy f t N := by
    unfold halaszPrimeDiscrepancy
    exact sum_nonneg (fun p _ => by positivity)
  have hsq : (halaszPrimeDiscrepancy f t N)^2 ≤
      2*(∑ p ∈ primesUpTo N, (1 : ℝ) / p)*
        squaredDistance f (mrtArchimedeanTwist t) N := by
    simpa [halaszPrimeDiscrepancy] using halasz_undeleted_discrepancy_sq f hfb ∅ t N
  have hs : (halaszPrimeDiscrepancy f t N)^2 ≤
      2*M*(Real.log (Real.log N)+C) := by
    have h1 := mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num : (0:ℝ)≤2) hmass0)
    have h2 := mul_le_mul_of_nonneg_left hmassup (mul_nonneg (by norm_num : (0:ℝ)≤2) hM)
    nlinarith
  exact hscalar _ hz0 hs


theorem mean_small (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℂ,
      f 1 = 1 → Multiplicative f → OneBounded f →
      ∀ t : ℝ, squaredDistance f (mrtArchimedeanTwist t) N ≤ M →
        (Real.log (N : ℝ)) ^ (1/16 : ℝ) ≤ |t| →
        |t| ≤ (Real.log (N : ℝ)) ^ 8 →
        ‖∑ n ∈ Icc 1 N, f n‖ / (N : ℝ) ≤ ε := by
  let K : ℝ := halaszPrimePowerLogConstant + 1
  have hK : 0 ≤ K := by dsimp [K, halaszPrimePowerLogConstant]; positivity
  have hbudget := (HalaszScalar.budget_tendsto K hK).eventually (eventually_le_nhds hε)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [discrepancy_exp_eventually M hM, HalaszFloor.eventually_geometry, hbudget, hlog]
    with N hcoef hgeom hbudgetN hlogN
  intro f hf1 hfm hfb t hdist htlo hthi
  let L : ℝ := Real.log (N : ℝ)
  let D : ℕ := HalaszFloor.D N
  let E : ℝ := L ^ (1/32 : ℝ)
  let H : ℝ := K * E / Real.log D
  have hD : 2 ≤ D := hgeom.1
  have hDN : D ≤ N := hgeom.2.1
  have hL : 0 < L := by dsimp [L]; linarith
  have hE : 0 ≤ E := Real.rpow_nonneg hL.le _
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hH : 0 ≤ H := div_nonneg (mul_nonneg hK hE) hlogD.le
  have hnear := near_phase_hyperbola f hf1 hfm hfb hD hDN t E hE (hcoef f hfb t hdist)
  change ‖∑ n ∈ Icc 1 N, f n‖ / (N : ℝ) ≤
    2 * E / (1 + |t|) + 9 * (1 + |t|) * H * D / N +
      H * (1 + Real.log ((N : ℝ) / D)) at hnear
  apply hnear.trans
  apply le_trans ?_ hbudgetN
  change 2 * E / (1 + |t|) + 9 * (1 + |t|) * H * D / N +
      H * (1 + Real.log ((N : ℝ) / D)) ≤
    2 * E / L ^ (1/16 : ℝ) + 9 * (1 + L ^ 8) * H * D / N +
      H * (1 + Real.log ((N : ℝ) / D))
  have hfirst : 2 * E / (1 + |t|) ≤ 2 * E / L ^ (1/16 : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hE)
      (Real.rpow_pos_of_pos hL _) (by dsimp [L]; linarith)
  have hsecond : 9 * (1 + |t|) * H * D / N ≤ 9 * (1 + L^8) * H * D / N := by
    have hR : 1 + |t| ≤ 1 + L^8 := by dsimp [L]; linarith only [hthi]
    convert mul_le_mul_of_nonneg_right hR
      (show 0 ≤ 9 * H * D / N from by positivity) using 1 <;> ring
  exact add_le_add (add_le_add hfirst hsecond) le_rfl


end HalaszHighFrequency

end

section

open Filter Finset
open scoped Topology ComplexConjugate
open OAI.TwoPointCorrelations

namespace HalaszAssembly

theorem twisted_phase_cancel (f : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    halaszTwistedFunction f t n * halaszPowerPhase (-t) (n : ℝ) = f n := by
  have hphase : conj (mrtArchimedeanTwist t n) *
      halaszPowerPhase (-t) (n : ℝ) = 1 := by
    simp only [mrtArchimedeanTwist, halaszPowerPhase, neg_neg,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  simpa only [halaszTwistedFunction, mul_assoc, hphase, mul_one]

theorem near_twist_bound : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ (f : ℕ → ℂ),
      f 1 = 1 → Multiplicative f → OneBounded f →
      ∀ t : ℝ, squaredDistance f (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      |t| ≤ (Real.log N) ^ (1 / (16 : ℝ)) →
      ‖∑ n ∈ Icc 1 N, f n‖ ≤
        (2 / (1 + |t|) + C * (Real.log N) ^ (-1 / (16 : ℝ))) * N := by
  obtain ⟨C, hC, hb⟩ := OAI.JointDickman.near_zero_masked_mean
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with N hN
  intro f hf1 hfm hfb t hdist ht
  let g := halaszTwistedFunction f t
  have hg1 : g 1 = 1 := halasz_twisted_one f hf1 t
  have hgm : Multiplicative g := halasz_twisted_multiplicative f hfm t
  have hgb : OneBounded g := halasz_twisted_oneBounded f hfb t
  have hgd : squaredDistance g (mrtArchimedeanTwist 0) N ≤
      Real.log (Real.log N) / 8 := by
    simpa only [g, halasz_twisted_distance, add_zero] using hdist
  have hh := hN g hg1 hgm hgb ∅ (by simp) (by simp) hgd (-t)
    (by simpa only [abs_neg] using ht)
  have heq : halaszPhaseMean (mrtMissingCoefficient g ∅) (-t) N =
      ∑ n ∈ Icc 1 N, f n := by
    unfold halaszPhaseMean
    apply sum_congr rfl
    intro n hn
    have hmask : mrtPrimeMask ∅ n = 1 := by simp [mrtPrimeMask, mrtPrimeAvoids]
    simpa only [mrtMissingCoefficient, hmask, Complex.ofReal_one, mul_one, g] using
      twisted_phase_cancel f t n
  simpa only [heq, abs_neg] using hh

end HalaszAssembly

end

section

open Filter
open scoped Topology

namespace HalaszAssembly

theorem mean_zero_of_distance_bounds
    (S : ℕ → ℂ) (D : ℕ → ℝ → ℝ)
    (hfarAll : ∃ C X₀ : ℝ, 0 < C ∧ ∀ N : ℕ, X₀ ≤ (N : ℝ) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Set.Icc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8), M ≤ D N t) →
      ‖S N‖ ≤ C * N * ((M + 1) * Real.exp (-M) +
        Real.log (Real.log N) / Real.log N))
    (hnearAll : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ t : ℝ, D N t ≤ Real.log (Real.log N) / 8 →
      |t| ≤ (Real.log N) ^ (1 / (16 : ℝ)) →
      ‖S N‖ ≤ (2 / (1 + |t|) + C * (Real.log N) ^ (-1 / (16 : ℝ))) * N)
    (hcompact : ∀ T M : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ T → M ≤ D N t)
    (hhighAll : ∀ M ε : ℝ, 0 ≤ M → 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t : ℝ, D N t ≤ M → (Real.log N) ^ (1 / (16 : ℝ)) ≤ |t| →
      |t| ≤ Real.log (N : ℝ) ^ 8 → ‖S N‖ / (N : ℝ) ≤ ε) :
    Tendsto (fun N : ℕ => S N / (N : ℂ)) atTop (nhds 0) := by
  classical
  obtain ⟨C, X₀, hC, hmean⟩ := hfarAll
  obtain ⟨Cnear, hCnear, hnear⟩ := hnearAll
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogError : Tendsto
      (fun N : ℕ => C * (Real.log (Real.log (N : ℝ)) / Real.log N))
      atTop (nhds 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlog
    simpa only [Function.comp_def, pow_one, one_mul, add_zero, mul_zero] using
      hh.const_mul C
  have hnearError : Tendsto
      (fun N : ℕ => Cnear * (Real.log (N : ℝ)) ^ (-1 / (16 : ℝ)))
      atTop (nhds 0) := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hlog
    simpa only [Function.comp_def, neg_div, mul_zero] using hh.const_mul Cnear
  have hdecay : Tendsto (fun M : ℝ => C * ((M + 1) * Real.exp (-M)))
      atTop (nhds 0) := by
    have hzero := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hone := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hh : Tendsto (fun M : ℝ => (M + 1) * Real.exp (-M)) atTop (nhds 0) := by
      simpa [add_mul] using hone.add hzero
    simpa only [mul_zero] using hh.const_mul C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hεhalf : 0 < ε / 2 := by positivity
  obtain ⟨M, hM, hMsmall⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      (hdecay.eventually (eventually_lt_nhds hεhalf))).exists
  let T : ℝ := 4 / ε
  have hT : 0 < T := by dsimp [T]; positivity
  have hTε : T * ε = 4 := by
    dsimp [T]
    exact div_mul_cancel₀ _ hε.ne'
  have huniform := hcompact T (M + 1)
  have hhigh := hhighAll M (ε / 2) hM hεhalf
  have hcut : ∀ᶠ N : ℕ in atTop, M ≤ Real.log (Real.log (N : ℝ)) / 8 := by
    filter_upwards [hloglog.eventually (eventually_ge_atTop (8 * M))] with N hN
    linarith
  have hXN : ∀ᶠ N : ℕ in atTop, X₀ ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)
  filter_upwards [hnear, hhigh, huniform, hcut, hXN,
    hlogError.eventually (eventually_lt_nhds hεhalf),
    hnearError.eventually (eventually_lt_nhds hεhalf),
    eventually_ge_atTop (1 : ℕ)] with N hnearN hhighN huniformN hcutN hXN herrN hnearErrN hN1
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  by_cases hfar : ∀ t ∈ Set.Icc (-(Real.log (N : ℝ) ^ 8)) (Real.log (N : ℝ) ^ 8),
      M ≤ D N t
  · have hb := hmean N hXN M hM hfar
    have hb' : ‖S N‖ / (N : ℝ) ≤
        C * ((M + 1) * Real.exp (-M) + Real.log (Real.log N) / Real.log N) := by
      apply (div_le_iff₀ hNp).mpr
      calc
        _ ≤ C * N * ((M + 1) * Real.exp (-M) +
            Real.log (Real.log N) / Real.log N) := hb
        _ = _ := by ring
    exact hb'.trans_lt (by nlinarith)
  · push_neg at hfar
    obtain ⟨t, ht, hDt⟩ := hfar
    have habs : |t| ≤ Real.log (N : ℝ) ^ 8 := abs_le.mpr ht
    have hTt : T < |t| := by
      apply lt_of_not_ge
      intro h
      have hh := huniformN t h
      linarith
    by_cases htlow : |t| ≤ (Real.log (N : ℝ)) ^ (1 / (16 : ℝ))
    · have hphase : 2 / (1 + |t|) < ε / 2 := by
        apply (div_lt_iff₀ (by positivity : 0 < 1 + |t|)).mpr
        have htε := mul_lt_mul_of_pos_right hTt hε
        nlinarith
      have hb := hnearN t (hDt.le.trans hcutN) htlow
      have hb' : ‖S N‖ / (N : ℝ) ≤
          2 / (1 + |t|) + Cnear * (Real.log N) ^ (-1 / (16 : ℝ)) :=
        (div_le_iff₀ hNp).mpr hb
      exact hb'.trans_lt (by linarith)
    · have hb := hhighN t hDt.le
        (lt_of_not_ge htlow).le habs
      exact hb.trans_lt (by linarith)

end HalaszAssembly

end

section

/- Assemble after halasz_compact_agent.lean, halasz_distance_agent.lean,
   halasz_low_frequency_agent.lean, halasz_high_frequency_agent.lean,
   and halasz_epsilon_agent.lean.
   No additional hypotheses are added to the frozen target. -/

open Filter Finset
open scoped Topology ComplexConjugate
open OAI.TwoPointCorrelations

theorem complex_mean_zero : (letI := Classical.propDecidable;
∀ f : ℕ → ℂ,
  f 1 = 1 →
  (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
  (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
  (∀ t : ℝ, ∀ M : ℝ, ∃ P : ℕ,
    M ≤ Finset.sum ((Finset.Icc 2 P).filter Nat.Prime)
      (fun p : ℕ =>
        (1 - (f p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re) / (p : ℝ))) →
  Filter.Tendsto
    (fun N : ℕ => (Finset.sum (Finset.Icc 1 N) f) / (N : ℂ))
    Filter.atTop (nhds 0)) := by
  classical
  intro f hf1 hfm hfb hdiv
  have hfmult : Multiplicative f := fun m n _ _ hcop => hfm m n hcop
  have hfbound : OneBounded f := fun n hn => hfb n hn
  refine HalaszAssembly.mean_zero_of_distance_bounds
    (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)
    (fun N t => squaredDistance f (mrtArchimedeanTwist t) N) ?_ ?_ ?_ ?_
  · obtain ⟨C, X₀, hC, hb⟩ := halasz_general_mean_value
    refine ⟨C, X₀, hC, ?_⟩
    intro N hN M hM hdist
    exact hb N hN f hf1 hfmult hfbound M hM hdist
  · obtain ⟨C, hC, hb⟩ := HalaszAssembly.near_twist_bound
    refine ⟨C, hC, ?_⟩
    filter_upwards [hb] with N hN
    exact hN f hf1 hfmult hfbound
  · refine HalaszCompact.distance_uniform f hfbound ?_
    intro t M
    obtain ⟨P, hP⟩ := hdiv t M
    refine ⟨P, ?_⟩
    have heq :
        @Finset.filter ℕ Nat.Prime Nat.decidablePrime (Finset.Icc 2 P) =
        @Finset.filter ℕ Nat.Prime
          (fun p => Classical.propDecidable (Nat.Prime p)) (Finset.Icc 2 P) := by
      ext p
      simp only [Finset.mem_filter]
    rw [heq]
    exact hP
  · intro M ε hM hε
    filter_upwards [HalaszHighFrequency.mean_small M ε hM hε] with N hN
    exact hN f hf1 hfmult hfbound

end

end WirsingHalasz

section

open Finset Filter OAI.TwoPointCorrelations
open scoped BigOperators Topology ComplexConjugate

namespace WirsingCorrection

private lemma sum_Icc_one_shift {E : Type*} [AddCommMonoid E]
    (a : ℕ → E) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, a n) =
      ∑ k ∈ Finset.range N, a (1 + k) := by
  simpa only [Finset.Ico_add_one_right_eq_Icc, Nat.add_sub_cancel] using
    (Finset.sum_Ico_eq_sum_range a 1 (N + 1))

theorem correction_partials_converge
    (h : ℕ → ℂ) {C : ℝ}
    (hbound : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, ‖h n‖ / (n : ℝ)) ≤ C) :
    ∃ S : ℂ,
      Tendsto
        (fun N : ℕ =>
          ∑ n ∈ Finset.Icc 1 N, h n / (n : ℂ))
        atTop (𝓝 S) := by
  let g : ℕ → ℂ :=
    fun k => h (1 + k) / ((1 + k : ℕ) : ℂ)
  have hs : Summable (fun k => ‖g k‖) := by
    apply summable_of_sum_range_le (c := C)
      (fun _ => norm_nonneg _)
    intro N
    have hh := hbound N
    rw [sum_Icc_one_shift] at hh
    simpa only [g, norm_div, Complex.norm_natCast] using hh
  have hg : Summable g := hs.of_norm
  refine ⟨∑' k, g k, ?_⟩
  simpa only [sum_Icc_one_shift, g] using
    hg.hasSum.tendsto_sum_nat

noncomputable def primeDeficiency (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - f p) / (p : ℝ)

theorem complexify_oneBounded (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) :
    OneBounded (fun n => (f n : ℂ)) := by
  intro n hn
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    hf n (Nat.succ_le_of_lt hn)

theorem primesUpTo_eq_Icc (N : ℕ) :
    primesUpTo N = (Finset.Icc 2 N).filter Nat.Prime := by
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.two_le, Nat.lt_succ_iff.mp hpN⟩, hp⟩
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_iff.mpr hpN, hp⟩

theorem discrepancy_zero_eq (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) (N : ℕ) :
    halaszPrimeDiscrepancy (fun n => (f n : ℂ)) 0 N =
      primeDeficiency f N := by
  unfold halaszPrimeDiscrepancy primeDeficiency
  rw [primesUpTo_eq_Icc]
  apply Finset.sum_congr rfl
  intro p hp
  have hpprime : p.Prime := (Finset.mem_filter.mp hp).2
  have hfp : f p ≤ 1 := (abs_le.mp (hf p hpprime.one_lt.le)).2
  have hnonneg : 0 ≤ 1 - f p := sub_nonneg.mpr hfp
  have hnorm : ‖(1 : ℂ) - (f p : ℂ)‖ = 1 - f p := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hnonneg]
  simp only [mrtArchimedeanTwist, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, map_one, mul_one]
  rw [hnorm]

theorem correction_reciprocal_bound (F : ℕ → ℂ)
    (hF : OneBounded F) (hF1 : F 1 = 1) {B : ℝ}
    (hB : ∀ N : ℕ, halaszPrimeDiscrepancy F 0 N ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ)) ≤
      Real.exp (B + 8) := by
  have he : Real.exp (halaszPrimeDiscrepancy F 0 N + 8) ≤ Real.exp (B + 8) :=
    Real.exp_le_exp.mpr (by linarith only [hB N])
  exact le_trans (halasz_unit_correction_reciprocal F hF hF1 N) he

theorem bounded_discrepancy_partials_converge (F : ℕ → ℂ)
    (hF : OneBounded F) (hF1 : F 1 = 1) {B : ℝ}
    (hB : ∀ N : ℕ, halaszPrimeDiscrepancy F 0 N ≤ B) :
    ∃ S : ℂ,
      Tendsto
        (fun N : ℕ =>
          ∑ n ∈ Finset.Icc 1 N, halaszUnitCorrection F n / (n : ℂ))
        atTop (𝓝 S) :=
  correction_partials_converge (halaszUnitCorrection F)
    (correction_reciprocal_bound F hF hF1 hB)

theorem real_correction_reciprocal_bound (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hf : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) {B : ℝ}
    (hB : ∀ N : ℕ, primeDeficiency f N ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N,
      ‖halaszUnitCorrection (fun m => (f m : ℂ)) n‖ / (n : ℝ)) ≤
        Real.exp (B + 8) := by
  have hF1 : (f 1 : ℂ) = 1 := by exact_mod_cast hf1
  have hdis : ∀ k : ℕ,
      halaszPrimeDiscrepancy (fun n => (f n : ℂ)) 0 k ≤ B := by
    intro k
    rw [discrepancy_zero_eq f hf k]
    exact hB k
  exact correction_reciprocal_bound (fun n => (f n : ℂ))
    (complexify_oneBounded f hf) hF1 hdis N

theorem real_correction_partials_converge (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hf : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) {B : ℝ}
    (hB : ∀ N : ℕ, primeDeficiency f N ≤ B) :
    ∃ S : ℂ,
      Tendsto
        (fun N : ℕ =>
          ∑ n ∈ Finset.Icc 1 N,
            halaszUnitCorrection (fun m => (f m : ℂ)) n / (n : ℂ))
        atTop (𝓝 S) :=
  correction_partials_converge (halaszUnitCorrection (fun n => (f n : ℂ)))
    (real_correction_reciprocal_bound f hf1 hf hB)

end WirsingCorrection

end

section

open Filter Finset
open scoped Topology
open OAI.TwoPointCorrelations

namespace WirsingBounded

theorem normalized_error (F : ℕ → ℂ) (hFm : Multiplicative F)
    (hF1 : F 1 = 1) (hFb : OneBounded F) {B : ℝ}
    (hB : ∀ N : ℕ, halaszPrimeDiscrepancy F 0 N ≤ B)
    (N : ℕ) (hN : 2 ≤ N) :
    ‖(∑ n ∈ Icc 1 N, F n) / (N : ℂ) -
      (∑ n ∈ Icc 1 N, halaszUnitCorrection F n / (n : ℂ))‖ ≤
      9 * (halaszPrimePowerLogConstant + 1) * Real.exp (B + 8) / Real.log N := by
  let S : ℂ := ∑ n ∈ Icc 1 N, F n
  let R : ℂ := ∑ n ∈ Icc 1 N, halaszUnitCorrection F n / (n : ℂ)
  let A : ℝ := ∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖
  let K : ℝ := halaszPrimePowerLogConstant + 1
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hK : 0 ≤ K := by dsimp [K, halaszPrimePowerLogConstant]; positivity
  have hmain : ‖S - (N : ℂ) * R‖ ≤ 9 * A := by
    simpa [S, R, A, halaszPhaseMean, halaszPowerPhase, halaszUnitMain] using
      halasz_phase_mean_main_error F hFm hF1 0 N
  have hExp : Real.exp (halaszPrimeDiscrepancy F 0 N + 8) ≤ Real.exp (B + 8) :=
    Real.exp_le_exp.mpr (by linarith only [hB N])
  have hA : A ≤ K * N / Real.log N * Real.exp (B + 8) :=
    (halasz_unit_correction_mean F hFb hF1 N hN).trans
      (mul_le_mul_of_nonneg_left hExp (by positivity))
  have heq : S / (N : ℂ) - R = (S - (N : ℂ) * R) / (N : ℂ) := by
    field_simp [hNc]
  change ‖S / (N : ℂ) - R‖ ≤ 9 * K * Real.exp (B + 8) / Real.log N
  calc
    _ = ‖S - (N : ℂ) * R‖ / (N : ℝ) := by rw [heq, norm_div, Complex.norm_natCast]
    _ ≤ (9 * A) / (N : ℝ) := div_le_div_of_nonneg_right hmain hNp.le
    _ ≤ (9 * (K * N / Real.log N * Real.exp (B + 8))) / (N : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 9)) hNp.le
    _ = _ := by field_simp <;> ring

theorem difference_tendsto (F : ℕ → ℂ) (hFm : Multiplicative F)
    (hF1 : F 1 = 1) (hFb : OneBounded F) {B : ℝ}
    (hB : ∀ N : ℕ, halaszPrimeDiscrepancy F 0 N ≤ B) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, F n) / (N : ℂ) -
        (∑ n ∈ Icc 1 N, halaszUnitCorrection F n / (n : ℂ)))
      atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscalar : Tendsto
      (fun N : ℕ => 9 * (halaszPrimePowerLogConstant + 1) * Real.exp (B + 8) / Real.log N)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero_norm' ?_ hscalar
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  exact normalized_error F hFm hF1 hFb hB N hN

theorem mean_exists (F : ℕ → ℂ) (hFm : Multiplicative F)
    (hF1 : F 1 = 1) (hFb : OneBounded F)
    (hbounded : ∃ B : ℝ, ∀ N : ℕ, halaszPrimeDiscrepancy F 0 N ≤ B) :
    ∃ S : ℂ, Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, F n) / (N : ℂ))
      atTop (nhds S) := by
  obtain ⟨B, hB⟩ := hbounded
  obtain ⟨S, hS⟩ := WirsingCorrection.correction_partials_converge
    (halaszUnitCorrection F) (C := Real.exp (B + 8))
    (WirsingCorrection.correction_reciprocal_bound F hFb hF1 hB)
  refine ⟨S, ?_⟩
  have herr := difference_tendsto F hFm hF1 hFb hB
  simpa only [sub_add_cancel, zero_add] using herr.add hS

theorem real_mean_exists (f : ℕ → ℝ)
    (hf1 : f 1 = 1)
    (hfm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    (hfb : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1)
    (hbounded : ∃ B : ℝ, ∀ N : ℕ,
      halaszPrimeDiscrepancy (fun n : ℕ => (f n : ℂ)) 0 N ≤ B) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N : ℝ))
      atTop (nhds L) := by
  let F : ℕ → ℂ := fun n => (f n : ℂ)
  have hF1 : F 1 = 1 := by simpa only [F, hf1, Complex.ofReal_one]
  have hFm : Multiplicative F := by
    intro m n _ _ hmn
    change (f (m * n) : ℂ) = (f m : ℂ) * (f n : ℂ)
    rw [hfm m n hmn, Complex.ofReal_mul]
  have hFb : OneBounded F := by
    intro n hn
    simpa only [F, Complex.norm_real, Real.norm_eq_abs] using hfb n hn
  obtain ⟨S, hS⟩ := mean_exists F hFm hF1 hFb hbounded
  refine ⟨S.re, ?_⟩
  have hreal := (Complex.continuous_re.tendsto S).comp hS
  simpa only [Function.comp_def, Complex.div_natCast_re, Complex.re_sum,
    F, Complex.ofReal_re] using hreal

end WirsingBounded

end

section

open Filter Finset
open scoped Topology ComplexConjugate

namespace WirsingNonzero

/-- A fixed nonzero vertical translate of zeta stays bounded as the real part
approaches one from the right. No boundary nonvanishing statement is needed. -/
theorem zeta_fixed_bounded (t : ℝ) (ht : t ≠ 0) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ N : ℕ in atTop,
        ‖riemannZeta (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) +
          (t : ℂ) * Complex.I)‖ ≤ B := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ)) atTop (nhds (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero :
        Tendsto (fun x : ℝ => x⁻¹) atTop (nhds (0 : ℝ))).comp hlog
  have hσ : Tendsto (fun N : ℕ => 1 + 1 / Real.log (N : ℝ)) atTop (nhds (1 : ℝ)) := by
    simpa only [add_zero] using hinv.const_add 1
  have hc : Tendsto (fun N : ℕ => ((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ))
      atTop (nhds (1 : ℂ)) := by
    simpa only [Complex.ofReal_one, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hσ
  have hs : Tendsto (fun N : ℕ =>
      ((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      atTop (nhds (1 + (t : ℂ) * Complex.I)) :=
    hc.add_const ((t : ℂ) * Complex.I)
  have hsne : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
    intro h
    apply ht
    have hh := congrArg Complex.im h
    simpa using hh
  have hz := ((differentiableAt_riemannZeta hsne).continuousAt.tendsto.comp hs).norm
  refine ⟨‖riemannZeta (1 + (t : ℂ) * Complex.I)‖ + 1, by positivity, ?_⟩
  exact hz.eventually (eventually_le_nhds (lt_add_one _))

/-- Every fixed nonzero frequency has divergent principal prime distance. -/
theorem prime_cosine_defect_fixed (t R : ℝ) (ht : t ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      R ≤ ∑ p ∈ (Icc 2 N).filter Nat.Prime,
        (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) := by
  obtain ⟨C, hC⟩ := OAI.JointDickman.characterDistance_ge_log_sub_L
  obtain ⟨B, hB, hbound⟩ := zeta_fixed_bounded t ht
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ N : ℕ in atTop, max 2 (Real.exp 1) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hbound, hlarge,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop
      (R + Real.log B + C)] with N hBN hN hLL
  have hN2 : (2 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by linarith only [hN2])
  have hs : 1 < (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) +
      (t : ℂ) * Complex.I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul, add_zero]
    linarith [one_div_pos.mpr hlogN]
  have hzpos : 0 < ‖riemannZeta
      (((1 + 1 / Real.log (N : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
  have hlogbound := Real.log_le_log hzpos hBN
  have hd := hC 1 (1 : DirichletCharacter ℂ 1) (N : ℝ) hN t
  rw [DirichletCharacter.LFunction_modOne_eq,
    OAI.JointDickman.principalDistance_eq_cosine] at hd
  simp only [Nat.floor_natCast] at hd
  dsimp only [Function.comp_def] at hLL
  linarith only [hd, hlogbound, hLL]

/-- A real coefficient in [-1,1] cannot imitate a nonzero phase without also
making the doubled principal phase close to one. -/
theorem cosine_defect_le (a u : ℝ) (ha : |a| ≤ 1) :
    1 - Real.cos (2 * u) ≤ 4 * (1 - a * Real.cos u) := by
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr (abs_le.mp ha).2
  have ha2 : 0 ≤ 1 + a := by linarith [(abs_le.mp ha).1]
  have hs := mul_nonneg ha1 ha2
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (a - Real.cos u)]

theorem prime_cpow_twist {p : ℕ} (hp : p.Prime) (t : ℝ) :
    (p : ℂ) ^ (-(t : ℂ) * Complex.I) =
      conj (OAI.TwoPointCorrelations.mrtArchimedeanTwist t p) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
    OAI.TwoPointCorrelations.mrtArchimedeanTwist, ← Complex.exp_conj]
  congr 1
  rw [← Complex.natCast_log]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
  ring

theorem real_cpow_re (a t : ℝ) {p : ℕ} (hp : p.Prime) :
    ((a : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re =
      a * Real.cos (t * Real.log (p : ℝ)) := by
  rw [prime_cpow_twist hp t]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.conj_re,
    OAI.TwoPointCorrelations.mrtArchimedeanTwist, Complex.exp_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_one, zero_mul, add_zero, Real.exp_zero, one_mul]

theorem real_distance_nonzero_eventually
    (f : ℕ → ℝ) (hf : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1)
    (t : ℝ) (ht : t ≠ 0) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      M ≤ ∑ p ∈ (Icc 2 N).filter Nat.Prime,
        (1 - ((f p : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) := by
  filter_upwards [prime_cosine_defect_fixed (2 * t) (4 * M)
    (mul_ne_zero (by norm_num) ht)] with N hN
  have hsum :
      (∑ p ∈ (Icc 2 N).filter Nat.Prime,
        (1 - Real.cos ((2 * t) * Real.log (p : ℝ))) / (p : ℝ)) ≤
      4 * ∑ p ∈ (Icc 2 N).filter Nat.Prime,
        (1 - ((f p : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpprime : p.Prime := (mem_filter.mp hp).2
    rw [real_cpow_re (f p) t hpprime]
    have hscalar := cosine_defect_le (f p) (t * Real.log (p : ℝ))
      (hf p (le_trans (by norm_num : 1 ≤ 2) hpprime.two_le))
    have hc : (2 * t) * Real.log (p : ℝ) = 2 * (t * Real.log (p : ℝ)) := by ring
    rw [hc]
    calc
      _ ≤ (4 * (1 - f p * Real.cos (t * Real.log (p : ℝ)))) / (p : ℝ) :=
        div_le_div_of_nonneg_right hscalar (Nat.cast_nonneg p)
      _ = _ := by ring
  linarith

/-- This exactly matches the nonzero-frequency hypothesis required by the
frozen complex Halasz mean-zero statement. -/
theorem real_distance_nonzero
    (f : ℕ → ℝ) (hf : ∀ n : ℕ, 1 ≤ n → |f n| ≤ 1)
    (t : ℝ) (ht : t ≠ 0) (M : ℝ) :
    ∃ N : ℕ,
      M ≤ ∑ p ∈ (Icc 2 N).filter Nat.Prime,
        (1 - ((f p : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ) :=
  (real_distance_nonzero_eventually f hf t ht M).exists

end WirsingNonzero

end

section

open Filter Finset
open scoped Topology

theorem Conjectures.Goldbach.Wirsing1967RealMultiplicativeMeanValue : (letI := Classical.propDecidable;
∀ f : ℕ → ℝ,
  f 1 = 1 →
  (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
  (∀ n : ℕ, 1 ≤ n → |f n| ≤ 1) →
  ∃ L : ℝ,
    Filter.Tendsto
      (fun N : ℕ => (Finset.sum (Finset.Icc 1 N) f) / (N : ℝ))
      Filter.atTop (nhds L)) := by
  classical
  intro f hf1 hfm hfb
  let F : ℕ → ℂ := fun n => (f n : ℂ)
  by_cases hbounded : ∃ B : ℝ, ∀ N : ℕ,
      OAI.TwoPointCorrelations.halaszPrimeDiscrepancy F 0 N ≤ B
  · exact WirsingBounded.real_mean_exists f hf1 hfm hfb hbounded
  · push_neg at hbounded
    have hdiv : ∀ t M : ℝ, ∃ N : ℕ,
        M ≤ Finset.sum
          (@Finset.filter ℕ Nat.Prime Nat.decidablePrime (Finset.Icc 2 N))
          (fun p => (1 - (F p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re) / (p : ℝ)) := by
      intro t M
      by_cases ht : t = 0
      · subst t
        obtain ⟨N, hN⟩ := hbounded M
        refine ⟨N, ?_⟩
        change M < OAI.TwoPointCorrelations.halaszPrimeDiscrepancy
          (fun n => (f n : ℂ)) 0 N at hN
        rw [WirsingCorrection.discrepancy_zero_eq f hfb N] at hN
        simpa [WirsingCorrection.primeDeficiency, F] using hN.le
      · simpa only [F] using
          WirsingNonzero.real_distance_nonzero f hfb t ht M
    have hF1 : F 1 = 1 := by simp only [F, hf1, Complex.ofReal_one]
    have hFm : ∀ m n : ℕ, Nat.Coprime m n → F (m * n) = F m * F n := by
      intro m n hmn
      change (f (m * n) : ℂ) = (f m : ℂ) * (f n : ℂ)
      rw [hfm m n hmn, Complex.ofReal_mul]
    have hFb : ∀ n : ℕ, 1 ≤ n → ‖F n‖ ≤ 1 := by
      intro n hn
      simpa only [F, Complex.norm_real, Real.norm_eq_abs] using hfb n hn
    have hz := WirsingHalasz.complex_mean_zero
      F hF1 hFm hFb (by
        intro t M
        obtain ⟨N, hN⟩ := hdiv t M
        refine ⟨N, ?_⟩
        have heq :
            @Finset.filter ℕ Nat.Prime
              (fun p => Classical.propDecidable (Nat.Prime p)) (Finset.Icc 2 N) =
            @Finset.filter ℕ Nat.Prime Nat.decidablePrime (Finset.Icc 2 N) := by
          ext p
          simp only [Finset.mem_filter]
        rw [heq]
        exact hN)
    refine ⟨0, ?_⟩
    have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp hz
    simpa only [Function.comp_def, Complex.div_natCast_re, Complex.re_sum,
      F, Complex.ofReal_re, Complex.zero_re] using hre

end
