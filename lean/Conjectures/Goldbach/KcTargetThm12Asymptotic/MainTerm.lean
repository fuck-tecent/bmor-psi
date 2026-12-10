import Mathlib
import Conjectures.Goldbach.KcTargetLem105MainTerm
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.AFacts

/-!
The main term: the sum of `1 / φ(a)` over the multipliers, and the constant `kappa N`
against the singular series.
-/

namespace KcThm12

open Finset

/-! ### The twin prime constant

The positivity and convergence argument of this section is adapted from the verified module
`Conjectures.Goldbach.KcOmegaTwoLinearSieve` (its lemmas on the twin prime constant). -/

/-- The local factor of the twin prime constant, as a function on all natural numbers. -/
noncomputable def mainTerm_twinF (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The twin prime constant, the infinite product in `SN`. -/
noncomputable def mainTerm_C2 : ℝ := ∏' p : ℕ, mainTerm_twinF p

theorem mainTerm_twinF_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    mainTerm_twinF p = tw p := by
  unfold mainTerm_twinF tw
  rw [ite_eq_left (And.intro hp hp2)]

theorem mainTerm_twinF_of_not {p : ℕ} (h : ¬ (p.Prime ∧ 2 < p)) : mainTerm_twinF p = 1 := by
  unfold mainTerm_twinF
  rw [ite_eq_right h]

theorem mainTerm_twinF_lower (p : ℕ) : 3 / 4 ≤ mainTerm_twinF p := by
  unfold mainTerm_twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · norm_num

theorem mainTerm_twinF_pos (p : ℕ) : 0 < mainTerm_twinF p :=
  lt_of_lt_of_le (by norm_num) (mainTerm_twinF_lower p)

theorem mainTerm_twinF_le_one (p : ℕ) : mainTerm_twinF p ≤ 1 := by
  unfold mainTerm_twinF
  split_ifs with h
  · have h0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

theorem mainTerm_abs_log_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    |Real.log (1 - u)| ≤ 2 * u := by
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
  rw [abs_of_nonpos hlog_neg]
  have hinv_le : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
  have hfrac_le : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mu_pos]
    nlinarith
  linarith

theorem mainTerm_summable_log_twinF :
    Summable (fun p : ℕ => Real.log (mainTerm_twinF p)) := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  refine Summable.of_norm_bounded hdom fun p => ?_
  show ‖Real.log (mainTerm_twinF p)‖ ≤ (8 : ℝ) * (1 / (p : ℝ) ^ 2)
  unfold mainTerm_twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hppos : 0 < (p : ℝ) := by linarith
    have hsq : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos hp1 2
    have hu0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    have hu_le : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hsq (by norm_num)]; nlinarith
    have h2u_le : 2 * (1 / ((p : ℝ) - 1) ^ 2) ≤ 8 * (1 / (p : ℝ) ^ 2) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ hsq (pow_pos hppos 2)]
      nlinarith
    rw [Real.norm_eq_abs]
    exact le_trans (mainTerm_abs_log_le hu0 hu_le) h2u_le
  · rw [Real.log_one, norm_zero]; positivity

theorem mainTerm_twin_multipliable : Multipliable mainTerm_twinF :=
  Real.multipliable_of_summable_log mainTerm_twinF_pos mainTerm_summable_log_twinF

theorem mainTerm_twin_hasProd : HasProd mainTerm_twinF mainTerm_C2 :=
  mainTerm_twin_multipliable.hasProd

theorem mainTerm_C2_pos : 0 < mainTerm_C2 :=
  lt_of_lt_of_eq (Real.exp_pos _)
    (Real.rexp_tsum_eq_tprod mainTerm_twinF_pos mainTerm_summable_log_twinF)

/-- The products of the local factors over `Finset.range m` converge to the constant. -/
theorem mainTerm_twin_tendsto :
    Filter.Tendsto (fun m : ℕ => ∏ p ∈ Finset.range m, mainTerm_twinF p) Filter.atTop
      (nhds mainTerm_C2) :=
  mainTerm_twin_hasProd.tendsto_prod_nat

theorem twin_const_pos :
    0 < ∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) :=
  mainTerm_C2_pos

/-- The constant `mainTerm_C2` is the infinite product of the statements. -/
theorem mainTerm_C2_eq :
    mainTerm_C2 =
      ∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := rfl

/-- Multipliability of the local factors, in the form of the statements. -/
theorem mainTerm_twin_multipliable_explicit :
    Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) :=
  mainTerm_twin_multipliable

/-- The infinite product of the statements has the expected value. -/
theorem mainTerm_twin_hasProd_explicit :
    HasProd (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)
      (∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) :=
  mainTerm_twin_hasProd

/-- The products over `Finset.range m` converge to the infinite product of the statements. -/
theorem mainTerm_twin_tendsto_explicit :
    Filter.Tendsto (fun m : ℕ => ∏ p ∈ Finset.range m,
        (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) Filter.atTop
      (nhds (∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1))) :=
  mainTerm_twin_tendsto

/-- Every finite product of local factors is at most `1`. -/
theorem mainTerm_twin_prod_le_one (s : Finset ℕ) : ∏ p ∈ s, mainTerm_twinF p ≤ 1 :=
  Finset.prod_le_one₀ (fun p _ => (mainTerm_twinF_pos p).le) (fun p _ => mainTerm_twinF_le_one p)

theorem mainTerm_C2_le_one : mainTerm_C2 ≤ 1 :=
  le_of_tendsto' mainTerm_twin_tendsto (fun m => mainTerm_twin_prod_le_one (Finset.range m))

/-- The singular series in terms of the twin prime constant. -/
theorem mainTerm_SN_eq (N : ℕ) :
    SN N = 2 * mainTerm_C2 *
      ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := rfl

theorem mainTerm_rho_ge_one (N : ℕ) :
    1 ≤ ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  refine Finset.one_le_prod₀ fun p _ => ?_
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    rw [le_div_iff₀ (by linarith)]
    linarith
  · exact le_rfl

theorem SN_lower : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c ≤ SN N := by
  refine ⟨2 * mainTerm_C2, mul_pos two_pos mainTerm_C2_pos, fun N => ?_⟩
  rw [mainTerm_SN_eq]
  exact le_mul_of_one_le_right (mul_pos two_pos mainTerm_C2_pos).le (mainTerm_rho_ge_one N)

/-! ### The constant `kappa N` against the singular series -/

theorem mainTerm_PN_prod (N : ℕ) (hN : N ≠ 0) (hev : Even N) :
    ∏ l ∈ PN N, tw l =
      ∏ l ∈ Finset.range (Nat.floor (zz N) + 1) \ N.primeFactors, mainTerm_twinF l := by
  unfold PN
  rw [Finset.sdiff_eq_filter, Finset.prod_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h : l.Prime ∧ ¬ l ∣ N
  · have hne : l ≠ 2 := by
      intro h2
      rw [h2] at h
      exact h.2 (even_iff_two_dvd.mp hev)
    have h2 : 2 < l := lt_of_le_of_ne h.1.two_le (Ne.symm hne)
    have hmem : l ∉ N.primeFactors := fun hm => h.2 (Nat.dvd_of_mem_primeFactors hm)
    rw [ite_eq_left h, ite_eq_left hmem, mainTerm_twinF_prime h.1 h2]
  · rw [ite_eq_right h]
    by_cases hmem : l ∈ N.primeFactors
    · rw [ite_eq_right (not_not.mpr hmem)]
    · rw [ite_eq_left hmem]
      have hnp : ¬ l.Prime := fun hp =>
        h (And.intro hp fun hd => hmem (Nat.mem_primeFactors.mpr (And.intro hp (And.intro hd hN))))
      exact (mainTerm_twinF_of_not (fun hh => hnp hh.1)).symm

theorem mainTerm_tw_identity {x : ℝ} (h1 : x - 1 ≠ 0) (h2 : x - 2 ≠ 0) :
    x / (x - 1) = (1 - 1 / (x - 1) ^ 2) * ((x - 1) / (x - 2)) := by
  field_simp
  ring

theorem mainTerm_local_factor {l : ℕ} (hl : l.Prime) :
    (l : ℝ) / ((l : ℝ) - 1) = (if l = 2 then (2 : ℝ) else 1) * mainTerm_twinF l *
      (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) := by
  by_cases h2 : l = 2
  · have h22 : mainTerm_twinF 2 = 1 := mainTerm_twinF_of_not (by norm_num)
    subst h2
    rw [h22]
    norm_num
  · have h2lt : 2 < l := lt_of_le_of_ne hl.two_le (Ne.symm h2)
    have hp3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 3 ≤ l by omega)
    rw [ite_eq_right h2, ite_eq_left h2lt, mainTerm_twinF_prime hl h2lt, one_mul]
    unfold tw
    exact mainTerm_tw_identity (by linarith) (by linarith)

theorem mainTerm_primeFactors_prod (N : ℕ) (hN : N ≠ 0) (hev : Even N) :
    ∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) =
      2 * (∏ l ∈ N.primeFactors, mainTerm_twinF l) *
        ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have h2mem : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr (And.intro Nat.prime_two (And.intro (even_iff_two_dvd.mp hev) hN))
  have h1 : ∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) =
      ∏ l ∈ N.primeFactors, ((if l = 2 then (2 : ℝ) else 1) * mainTerm_twinF l *
        (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1)) :=
    Finset.prod_congr rfl fun l hl => mainTerm_local_factor (Nat.prime_of_mem_primeFactors hl)
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    ite_eq_left h2mem]

/-- For even `N`, the constant `kappa N` as a product of local factors of the twin constant. -/
theorem mainTerm_kappa_eq (N : ℕ) (hN : N ≠ 0) (hev : Even N) :
    kappa N = 2 * ((∏ l ∈ Finset.range (Nat.floor (zz N) + 1), mainTerm_twinF l) *
      (∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1), mainTerm_twinF l)) *
      ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  have h3 : (∏ l ∈ Finset.range (Nat.floor (zz N) + 1) \ N.primeFactors, mainTerm_twinF l) *
      (∏ l ∈ N.primeFactors, mainTerm_twinF l) =
      (∏ l ∈ Finset.range (Nat.floor (zz N) + 1), mainTerm_twinF l) *
      (∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1), mainTerm_twinF l) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, ← Finset.prod_union Finset.disjoint_sdiff,
      Finset.sdiff_union_self_eq_union, Finset.union_sdiff_self_eq_union]
  unfold kappa
  rw [mainTerm_PN_prod N hN hev, mainTerm_primeFactors_prod N hN hev, ← h3]
  ring

/-- The prime factors of `N` above `zz N` contribute a factor close to `1`. -/
theorem mainTerm_tail_bounds (N : ℕ) (hz : 2 ≤ zz N) :
    1 - (N.primeFactors.card : ℝ) * (1 / (zz N - 1) ^ 2) ≤
        ∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1), mainTerm_twinF l ∧
      ∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1), mainTerm_twinF l ≤ 1 := by
  have hz0 : 0 < zz N - 1 := by linarith
  have hsq : 0 < (zz N - 1) ^ 2 := pow_pos hz0 2
  have ht0 : 0 ≤ 1 / (zz N - 1) ^ 2 := by positivity
  have ht1 : 1 / (zz N - 1) ^ 2 ≤ 1 := by
    rw [div_le_one hsq]; nlinarith
  refine ⟨?_, Finset.prod_le_one₀ (fun l _ => (mainTerm_twinF_pos l).le)
    (fun l _ => mainTerm_twinF_le_one l)⟩
  have hfac : ∀ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1),
      1 + -(1 / (zz N - 1) ^ 2) ≤ mainTerm_twinF l := by
    intro l hl
    rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hl
    have hlp : l.Prime := Nat.prime_of_mem_primeFactors hl.1
    have hzl : zz N < (l : ℝ) := by
      have h1 : zz N < (Nat.floor (zz N) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((Nat.floor (zz N) + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.2
      push_cast at h2
      linarith
    have h2l : 2 < l := by
      have h3 : (2 : ℝ) < (l : ℝ) := by linarith
      exact_mod_cast h3
    rw [mainTerm_twinF_prime hlp h2l]
    unfold tw
    have h4 : 1 / ((l : ℝ) - 1) ^ 2 ≤ 1 / (zz N - 1) ^ 2 :=
      one_div_le_one_div_of_le hsq (pow_le_pow_left₀ hz0.le (by linarith) 2)
    linarith
  calc 1 - (N.primeFactors.card : ℝ) * (1 / (zz N - 1) ^ 2)
      = 1 + (N.primeFactors.card : ℝ) * (-(1 / (zz N - 1) ^ 2)) := by ring
    _ ≤ (1 + -(1 / (zz N - 1) ^ 2)) ^ N.primeFactors.card :=
        one_add_mul_le_pow (by linarith) _
    _ ≤ (1 + -(1 / (zz N - 1) ^ 2)) ^
          (N.primeFactors \ Finset.range (Nat.floor (zz N) + 1)).card :=
        pow_le_pow_of_le_one (by linarith) (by linarith)
          (Finset.card_le_card Finset.sdiff_subset)
    _ = ∏ _l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1),
          (1 + -(1 / (zz N - 1) ^ 2)) := by rw [Finset.prod_const]
    _ ≤ ∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1), mainTerm_twinF l :=
        Finset.prod_le_prod₀ (fun _ _ => by linarith) hfac

/-- A positive integer `N` has at most `2 log N` prime factors. -/
theorem mainTerm_card_primeFactors_le (N : ℕ) (hN : N ≠ 0) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  have h2 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ (N.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]

theorem mainTerm_tendsto_exp_log_rpow (s : ℝ) (hs : 0 < s) :
    Filter.Tendsto (fun N : ℕ => Real.exp (Real.log (N : ℝ) ^ s)) Filter.atTop Filter.atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hs).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- `exp ((log N) ^ s)` exceeds any bound for large `N`, when `s > 0`. -/
theorem mainTerm_eventually_exp_ge (s : ℝ) (hs : 0 < s) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ Real.exp (Real.log (N : ℝ) ^ s) :=
  Filter.eventually_atTop.mp
    ((mainTerm_tendsto_exp_log_rpow s hs).eventually (Filter.eventually_ge_atTop K))

/-- For large `N`: `zz N ≥ 2`, `zz N ≥ K` and `2 log N / (zz N - 1) ^ 2 ≤ δ`. -/
theorem mainTerm_eventually_zz (K δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 ≤ zz N ∧ K ≤ zz N ∧ 2 * Real.log (N : ℝ) * (1 / (zz N - 1) ^ 2) ≤ δ := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ((3 : ℝ) / 8))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  have hz : Filter.Tendsto (fun N : ℕ => zz N) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp hy
  have hsmall : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ 3 *
      Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 8)))) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hy
  have e1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    hlog.eventually (Filter.eventually_ge_atTop 1)
  have e2 : ∀ᶠ N : ℕ in Filter.atTop, max 2 K ≤ zz N :=
    hz.eventually (Filter.eventually_ge_atTop _)
  have e3 : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ 3 *
      Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 8))) < δ / 8 :=
    hsmall.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (e1.and (e2.and e3))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hL, hzK, hsm⟩ := hN₀ N hN
  have hz2 : 2 ≤ zz N := le_trans (le_max_left _ _) hzK
  refine ⟨hz2, le_trans (le_max_right _ _) hzK, ?_⟩
  have hL0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have hy3 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
    exact le_trans (le_of_eq (Real.rpow_one _).symm)
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hzdef : zz N = Real.exp (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) := rfl
  have hexp : Real.exp (-(Real.log (N : ℝ) ^ ((3 : ℝ) / 8))) = 1 / zz N := by
    rw [hzdef, Real.exp_neg, one_div]
  rw [hexp] at hsm
  have hzpos : 0 < zz N := by linarith
  have hz1 : 0 < zz N - 1 := by linarith
  have h4 : 1 / (zz N - 1) ^ 2 ≤ 4 * (1 / zz N) := by
    rw [div_le_iff₀ (pow_pos hz1 2)]
    have e : 4 * (1 / zz N) * (zz N - 1) ^ 2 = 4 * (zz N - 1) ^ 2 / zz N := by ring
    rw [e, le_div_iff₀ hzpos]
    nlinarith
  have hinv : 0 ≤ 1 / zz N := by positivity
  calc 2 * Real.log (N : ℝ) * (1 / (zz N - 1) ^ 2)
      ≤ 2 * (Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ 3 * (4 * (1 / zz N)) :=
        mul_le_mul (by linarith) h4 (by positivity) (by linarith)
    _ = 8 * ((Real.log (N : ℝ) ^ ((3 : ℝ) / 8)) ^ 3 * (1 / zz N)) := by ring
    _ ≤ 8 * (δ / 8) := by linarith
    _ = δ := by ring

theorem mainTerm_abs_bound {A B C ρ τ : ℝ} (hC : 0 < C) (hA : |A - C| ≤ τ * C / 2)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hB : 1 - B ≤ τ / 2) (hρ : 0 ≤ ρ) (hτ : 0 < τ) :
    |2 * (A * B) * ρ - 2 * C * ρ| ≤ τ * (2 * C * ρ) := by
  have hτC : 0 < τ * C := mul_pos hτ hC
  have hAB : |A * B - C| ≤ τ * C := by
    have key : A * B - C = (A - C) * B + C * (B - 1) := by ring
    rw [key]
    calc |(A - C) * B + C * (B - 1)| ≤ |(A - C) * B| + |C * (B - 1)| := abs_add_le _ _
      _ = |A - C| * B + C * (1 - B) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_pos hC,
            abs_of_nonpos (by linarith : B - 1 ≤ 0)]
          ring
      _ ≤ τ * C / 2 * 1 + C * (τ / 2) := by
          have ha : |A - C| * B ≤ τ * C / 2 * 1 := mul_le_mul hA hB1 hB0 (by linarith)
          have hb : C * (1 - B) ≤ C * (τ / 2) := mul_le_mul_of_nonneg_left hB hC.le
          linarith
      _ = τ * C := by ring
  have hfin : 2 * (A * B) * ρ - 2 * C * ρ = 2 * ρ * (A * B - C) := by ring
  rw [hfin, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  calc 2 * ρ * |A * B - C| ≤ 2 * ρ * (τ * C) :=
        mul_le_mul_of_nonneg_left hAB (by linarith)
    _ = τ * (2 * C * ρ) := by ring

theorem kappa_close (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → |kappa N - SN N| ≤ τ * SN N := by
  have hC := mainTerm_C2_pos
  have hδ : 0 < τ * mainTerm_C2 / 2 := by
    have h := mul_pos hτ hC
    linarith
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp mainTerm_twin_tendsto (τ * mainTerm_C2 / 2) hδ
  obtain ⟨N₁, hN₁⟩ := mainTerm_eventually_zz (M₀ : ℝ) (τ / 2) (by linarith)
  refine ⟨max N₁ 1, fun N hN hev => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N ≠ 0 := by omega
  obtain ⟨hz2, hzM, hratio⟩ := hN₁ N hNN₁
  have hM : M₀ ≤ Nat.floor (zz N) + 1 := le_trans (Nat.le_floor hzM) (Nat.le_succ _)
  have hA := hM₀ (Nat.floor (zz N) + 1) hM
  rw [Real.dist_eq] at hA
  obtain ⟨hBlo, hBhi⟩ := mainTerm_tail_bounds N hz2
  have hcard := mainTerm_card_primeFactors_le N hN0
  have hB0 : 0 ≤ ∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1),
      mainTerm_twinF l :=
    Finset.prod_nonneg fun l _ => (mainTerm_twinF_pos l).le
  have hρ : 0 ≤ ∏ p ∈ N.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) :=
    le_trans zero_le_one (mainTerm_rho_ge_one N)
  have hB1 : 1 - ∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (zz N) + 1),
      mainTerm_twinF l ≤ τ / 2 := by
    have h1 : (N.primeFactors.card : ℝ) * (1 / (zz N - 1) ^ 2) ≤
        2 * Real.log (N : ℝ) * (1 / (zz N - 1) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    linarith
  rw [mainTerm_kappa_eq N hN0 hev, mainTerm_SN_eq]
  exact mainTerm_abs_bound hC hA.le hB0 hBhi hB1 hρ hτ

/-! ### The sum of `1 / φ(a)` over the multipliers -/

theorem mainTerm_totient_squarefree {a : ℕ} (ha : Squarefree a) :
    (Nat.totient a : ℝ) = ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have h1 := Nat.totient_mul_prod_primeFactors a
  rw [Nat.prod_primeFactors_of_squarefree ha] at h1
  have h3 : a * Nat.totient a = a * ∏ p ∈ a.primeFactors, (p - 1) :=
    (mul_comm _ _).trans h1
  have h2 : Nat.totient a = ∏ p ∈ a.primeFactors, (p - 1) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) h3
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos]

theorem mainTerm_inv_totient {a : ℕ} (ha : Squarefree a) :
    (1 : ℝ) / (Nat.totient a : ℝ) = ∏ p ∈ a.primeFactors, (1 / ((p : ℝ) - 1)) := by
  rw [mainTerm_totient_squarefree ha, one_div, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _ => (one_div _).symm

theorem mainTerm_sum_eq {ε : ℝ} {N k : ℕ} (hA : AGood ε N k) :
    ∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ) =
      ∏ i : Fin k, ∑ ℓ ∈ Pset ε N k i, (1 / ((ℓ : ℝ) - 1)) := by
  rw [← hA.prod_formula (fun p => 1 / ((p : ℝ) - 1))]
  exact Finset.sum_congr rfl fun a ha => mainTerm_inv_totient (Aset_squarefree ha)

theorem mainTerm_Pset_lower {ε : ℝ} {N k : ℕ} (hN : 1 ≤ N) (i : Fin k) {ℓ : ℕ}
    (hℓ : ℓ ∈ Pset ε N k i) : Real.exp (Real.log (N : ℝ) ^ (ε / 2)) < (ℓ : ℝ) := by
  unfold Pset at hℓ
  rw [Finset.mem_filter] at hℓ
  have h1 : Real.exp (lam ε N ((i : ℕ) + 1)) < (ℓ : ℝ) := hℓ.2.2.2.1
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h2 : Real.log (N : ℝ) ^ (ε / 2) ≤ lam ε N ((i : ℕ) + 1) := by
    unfold lam
    exact le_mul_of_one_le_left (Real.rpow_nonneg hL0 _)
      (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr h2) h1

theorem mainTerm_term_bound {y x : ℝ} (hy : 2 ≤ y) (hx : y < x) :
    0 ≤ 1 / (x - 1) - 1 / x ∧ 1 / (x - 1) - 1 / x ≤ 2 / y * (1 / x) := by
  have hx1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  constructor
  · have h := one_div_le_one_div_of_le hx1 (by linarith : x - 1 ≤ x)
    linarith
  · rw [div_sub_div _ _ hx1.ne' hx0.ne', div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hx1 hx0) (mul_pos hy0 hx0)]
    nlinarith [mul_pos hx0 (by linarith : (0 : ℝ) < 2 * x - 2 - y)]

theorem mainTerm_range_sum_close {ε : ℝ} {N k : ℕ} (hN : 1 ≤ N) (i : Fin k)
    (hy : 2 ≤ Real.exp (Real.log (N : ℝ) ^ (ε / 2))) :
    |∑ ℓ ∈ Pset ε N k i, (1 / ((ℓ : ℝ) - 1)) - ∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ)| ≤
      2 / Real.exp (Real.log (N : ℝ) ^ (ε / 2)) * ∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) := by
  have hterm : ∀ ℓ ∈ Pset ε N k i, 0 ≤ 1 / ((ℓ : ℝ) - 1) - 1 / (ℓ : ℝ) ∧
      1 / ((ℓ : ℝ) - 1) - 1 / (ℓ : ℝ) ≤
        2 / Real.exp (Real.log (N : ℝ) ^ (ε / 2)) * (1 / (ℓ : ℝ)) := fun ℓ hℓ =>
    mainTerm_term_bound hy (mainTerm_Pset_lower hN i hℓ)
  have e : ∑ ℓ ∈ Pset ε N k i, (1 / ((ℓ : ℝ) - 1)) - ∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ) =
      ∑ ℓ ∈ Pset ε N k i, (1 / ((ℓ : ℝ) - 1) - 1 / (ℓ : ℝ)) := by
    rw [Finset.sum_sub_distrib]
  rw [e, abs_of_nonneg (Finset.sum_nonneg fun ℓ hℓ => (hterm ℓ hℓ).1), Finset.mul_sum]
  exact Finset.sum_le_sum fun ℓ hℓ => (hterm ℓ hℓ).2

theorem mainTerm_factor_close {x s c θ q : ℝ} (hq0 : 0 ≤ q) (hqθ : q ≤ θ) (hθ : θ ≤ 1 / 4)
    (hc : c ≤ 3 / 4) (h1 : |x - s| ≤ q * s) (h2 : |s - c| ≤ θ) : |x - c| ≤ 2 * θ := by
  rw [abs_le] at h1 h2 ⊢
  have hs1 : s ≤ 1 := by linarith [h2.2]
  have h3 : q * s ≤ q := mul_le_of_le_one_right hq0 hs1
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sum_inv_totient (hZ : ZeroFree) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (k : ℕ) (hk : 1 ≤ k) (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      |∑ a ∈ Aset ε N k, (1 : ℝ) / (Nat.totient a : ℝ) - (Real.log 2) ^ k| ≤ τ := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hK : (0 : ℝ) < (k : ℝ) * 2 ^ k := mul_pos hk0 (by positivity)
  obtain ⟨θ, hθ0, hθ4, hθτ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ (k : ℝ) * 2 ^ k * (2 * θ) ≤ τ := by
    refine ⟨min (1 / 4) (τ / (2 * ((k : ℝ) * 2 ^ k))),
      lt_min (by norm_num) (div_pos hτ (mul_pos two_pos hK)), min_le_left _ _, ?_⟩
    have h := min_le_right (1 / 4 : ℝ) (τ / (2 * ((k : ℝ) * 2 ^ k)))
    rw [le_div_iff₀ (mul_pos two_pos hK)] at h
    calc (k : ℝ) * 2 ^ k * (2 * min (1 / 4) (τ / (2 * ((k : ℝ) * 2 ^ k))))
        = min (1 / 4) (τ / (2 * ((k : ℝ) * 2 ^ k))) * (2 * ((k : ℝ) * 2 ^ k)) := by ring
      _ ≤ τ := h
  obtain ⟨N₁, hN₁⟩ := aGood_eventually hZ ε hε hε2 k hk
  obtain ⟨N₂, hN₂⟩ := Pset_sum_tendsto hZ ε hε hε2 k θ hθ0
  obtain ⟨N₃, hN₃⟩ := mainTerm_eventually_exp_ge (ε / 2) (by linarith) (max 2 (2 / θ))
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN hev => ?_⟩
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hA := hN₁ N hNN₁ hev
  have hs := hN₂ N hNN₂ hev
  have hy := hN₃ N hNN₃
  have hy2 : 2 ≤ Real.exp (Real.log (N : ℝ) ^ (ε / 2)) := le_trans (le_max_left _ _) hy
  have hyθ : 2 / Real.exp (Real.log (N : ℝ) ^ (ε / 2)) ≤ θ := by
    have h := le_trans (le_max_right _ _) hy
    rw [div_le_iff₀ hθ0] at h
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  rw [mainTerm_sum_eq hA]
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogu : Real.log 2 ≤ 3 / 4 := by
    have h := Real.log_two_lt_d9
    linarith
  have hx : ∀ i : Fin k,
      |∑ ℓ ∈ Pset ε N k i, (1 / ((ℓ : ℝ) - 1)) - Real.log 2| ≤ 2 * θ := fun i =>
    mainTerm_factor_close (by positivity) hyθ hθ4 hlogu
      (mainTerm_range_sum_close hN1 i hy2) (hs i)
  have h := kc_prodpert (Real.log 2) (2 * θ) hlog0 (by linarith) (by linarith) (by linarith) k
    (fun i => ∑ ℓ ∈ Pset ε N k i, (1 / ((ℓ : ℝ) - 1))) hx
  exact le_trans h hθτ

end KcThm12
