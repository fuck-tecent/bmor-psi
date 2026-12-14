import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISieveCore

/-!
# Friedlander-Iwaniec Spin Type II: Geometric Decoupling & Sieve Assembly

Completes the reduction from `BoxRoughCountTypeI74Prop` (`D = floor(X^(74/100))`) and
`TypeIIBoxCancellationProp` (`M in [X^(1/4 + delta), X^(1/2 - delta)]`) to the target
lower bound `boxRoughCount_sift_lower_of_typeI_74_and_typeII` (constant `881 / 1000`).

Proof structure:
1. `U_exp_le_inv_trillion` and `U_plus_le_one_of_ge_10`: sharp numerical bounds on the Rosser
   error envelopes at large sifting parameter `s`.
2. `sum_rho_div_short_interval_rough_le`: harmonic weight of `z₁`-rough odd squarefree numbers
   in any short interval `[A, 2 * A]` is `O(1 / log z₁)` (by peeling `q = d.maxFac`).
3. `bottom_leaves_diff_bound` & `corner_leaves_bound`: shifted two-stage Rosser bounds for
   the bottom leaves (`buchstabActive`, `s >= 80`) and the depth-2 corner overflow (`s >= 40`).
4. `typeII_leaves_decouple_bound`: fixed-ratio (`11 / 10`) geometric decoupling of all Type II
   leaves `buchstabTypeII z₁ U z₃ r` (`r < 52`) into `O((log X)^2)` pure Case P and Case C
   boxes (`TypeIIAlphaSpec`), bounding collisions, `p^2 | n`, and `[U, 2U]` / `[z₃/2, z₃]`
   boundary strips by `O(1 / log X) * sieveProd(sqrt X + 1) * boxRoughMainTerm X z₀`.
5. `boxRoughCount_sift_lower_of_typeI_74_and_typeII`: final sieve assembly against
   `boxModel_sift_lower` (`885 / 1000`), `boxRoughCount_strip_upper_bound`, and
   `boxModel_strip_upper_bound`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section NumericalAndHarmonicHelpers

/-- Exponential decay of `U_exp s` for `s >= 70`: `U_exp s <= 1 / 10^12`. -/
lemma U_exp_le_inv_trillion {s : ℝ} (hs : 70 ≤ s) :
    U_exp s ≤ (1 : ℝ) / 1000000000000 := by
  have h1 := U_exp_le_poly8 (by linarith : 0 ≤ s)
  have ht : (12 : ℝ) ≤ 7 / 5 * s / 8 := by linarith
  have hbase : (100 : ℝ) ≤ 1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6 := by
    have hsq : (144 : ℝ) / 2 ≤ (7 / 5 * s / 8) ^ 2 / 2 := by nlinarith
    have hcb : (1728 : ℝ) / 6 ≤ (7 / 5 * s / 8) ^ 3 / 6 := by nlinarith
    linarith
  have hpow : (100 : ℝ) ^ 8 ≤ (1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6) ^ 8 := pow_le_pow_left₀ (by norm_num) hbase 8
  have hdiv : 26 / (1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6) ^ 8 ≤ 26 / (100 : ℝ) ^ 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hnum : (26 : ℝ) / (100 : ℝ) ^ 8 ≤ (1 : ℝ) / 1000000000000 := by norm_num
  linarith

/-- For `s >= 40`, `U_plus s = U_exp s <= 1 / 1000000`. -/
lemma U_plus_eq_U_exp_of_ge_four {s : ℝ} (hs : 4 ≤ s) : U_plus s = U_exp s := by
  unfold U_plus U_exp
  split_ifs with h
  · linarith
  · rfl

lemma U_exp_le_one_of_ge_ten {s : ℝ} (hs : 10 ≤ s) : U_exp s ≤ 1 := by
  have h1 := U_exp_le_poly8 (by linarith : 0 ≤ s)
  have ht : (7 : ℝ) / 4 ≤ 7 / 5 * s / 8 := by linarith
  have hbase : (4 : ℝ) ≤ 1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6 := by
    have hsq : ((7 : ℝ) / 4) ^ 2 / 2 ≤ (7 / 5 * s / 8) ^ 2 / 2 := by nlinarith
    have hcb : (0 : ℝ) ≤ (7 / 5 * s / 8) ^ 3 / 6 := by positivity
    linarith
  have hpow : (4 : ℝ) ^ 8 ≤ (1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6) ^ 8 := pow_le_pow_left₀ (by norm_num) hbase 8
  have hdiv : 26 / (1 + 7 / 5 * s / 8 + (7 / 5 * s / 8) ^ 2 / 2 +
      (7 / 5 * s / 8) ^ 3 / 6) ^ 8 ≤ 26 / (4 : ℝ) ^ 8 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hnum : (26 : ℝ) / (4 : ℝ) ^ 8 ≤ 1 := by norm_num
  linarith

/-- Harmonic weight of odd primes in `[a, b]` when `b <= 4 * a` and `a` is large:
bounded by `C / log a` via `sieveProd_ratio_bounds`. -/
lemma sum_rho_div_primes_ratio_le {C_mert : ℝ} (hC : 0 < C_mert)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      sieveProd y / sieveProd z ≤
        Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)))
    {a b : ℕ} (ha5 : 5 ≤ a) (hab : a ≤ b) (hb4 : b + 1 ≤ 4 * a)
    (hsmall : C_mert * (a : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / Real.log (a : ℝ))
    (hlog_ge4 : 4 ≤ Real.log (a : ℝ)) :
    (∑ p ∈ (Finset.Icc a b).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤ 8 / Real.log (a : ℝ) := by
  have h1 := sum_rho_div_primes_Icc_le ha5 hab
  have h2 := hmert a (b + 1) ha5 (by omega)
  have hlog_pos : 0 < Real.log (a : ℝ) := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlog_ratio : Real.log ((b + 1 : ℕ) : ℝ) / Real.log (a : ℝ) ≤ 1 + Real.log 4 / Real.log (a : ℝ) := by
    have hbR : ((b + 1 : ℕ) : ℝ) ≤ 4 * (a : ℝ) := by exact_mod_cast hb4
    have hlb : Real.log ((b + 1 : ℕ) : ℝ) ≤ Real.log (4 * (a : ℝ)) :=
      Real.log_le_log (by positivity) hbR
    rw [Real.log_mul (by norm_num) ha_pos.ne'] at hlb
    rw [div_le_iff₀ hlog_pos]
    have : (1 + Real.log 4 / Real.log (a : ℝ)) * Real.log (a : ℝ) = Real.log (a : ℝ) + Real.log 4 := by
      field_simp
    linarith
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.log_le_log (by norm_num) h4).trans_eq (Real.log_exp 2)
  have hexp_le : Real.exp (C_mert * (a : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 1 + 2 / Real.log (a : ℝ) := by
    set u := C_mert * (a : ℝ) ^ (-(7 : ℝ) / 32)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 4 := by
      have : 1 / Real.log (a : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog_ge4
      linarith
    have hbound := Real.exp_bound (x := u) (n := 2)
      (by rw [abs_of_nonneg hu_nn]; linarith) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hbound
    rw [abs_le] at hbound
    have hbd2 : Real.exp u - (1 + u) ≤ |u| ^ 2 * (3 / 4) := by
      have htmp := hbound.2
      norm_num at htmp
      linarith
    have hrem : |u| ^ 2 * (3 / 4) ≤ u := by
      rw [abs_of_nonneg hu_nn]; nlinarith
    have h2u : 2 * u ≤ 2 / Real.log (a : ℝ) := by
      rw [show (2 : ℝ) / Real.log (a : ℝ) = 2 * (1 / Real.log (a : ℝ)) by ring]
      linarith
    linarith
  have hr1 : Real.log ((b + 1 : ℕ) : ℝ) / Real.log (a : ℝ) ≤ 1 + 2 / Real.log (a : ℝ) := by
    have : Real.log 4 / Real.log (a : ℝ) ≤ 2 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_right hlog4 hlog_pos.le
    linarith
  have hinv_le : 1 / Real.log (a : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlog_ge4
  have hprod : Real.exp (C_mert * (a : ℝ) ^ (-(7 : ℝ) / 32)) *
      (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) ≤
      (1 + 2 / Real.log (a : ℝ)) * (1 + 2 / Real.log (a : ℝ)) := by
    refine mul_le_mul hexp_le hr1 ?_ (by positivity)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 1))) hlog_pos.le
  have hsq_le : (1 + 2 / Real.log (a : ℝ)) * (1 + 2 / Real.log (a : ℝ)) ≤ 1 + 8 / Real.log (a : ℝ) := by
    set t := 1 / Real.log (a : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have h2eq : 2 / Real.log (a : ℝ) = 2 * t := by dsimp only [t]; ring
    have h8eq : 8 / Real.log (a : ℝ) = 8 * t := by dsimp only [t]; ring
    rw [h2eq, h8eq]
    nlinarith
  linarith

/-- Harmonic weight of `z₁`-rough odd squarefree numbers in a short interval `[A, 2 * A]`
(where every element is `>= z₁` and all prime factors are in `[z₁, B)`):
peeling `q = d.maxFac` gives `<= (8 / log z₁) * (sieveProd z₁ / sieveProd B)`. -/
lemma sum_rho_div_short_interval_rough_le {C_mert : ℝ} (hC : 0 < C_mert)
    (hmert : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
      sieveProd y / sieveProd z ≤
        Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ)))
    {z₁ B A : ℕ} (hz₁ : 5 ≤ z₁) (hz₁B : z₁ ≤ B) (hAz₁ : z₁ ≤ A)
    (hsmall : ∀ a : ℕ, z₁ ≤ a → C_mert * (a : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / Real.log (a : ℝ))
    (hlog_ge4 : 4 ≤ Real.log (z₁ : ℝ))
    (S : Finset ℕ)
    (hS : ∀ d ∈ S, A ≤ d ∧ d ≤ 2 * A ∧ Odd d ∧ Squarefree d ∧
      ∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q ∧ q < B) :
    (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) ≤
      (8 / Real.log (z₁ : ℝ)) * (sieveProd z₁ / sieveProd B) := by
  classical
  -- Map each `d ∈ S` to `(v, q)` where `q` is the largest prime factor of `d` and `v = d / q`
  have hd_gt1 : ∀ d ∈ S, 1 < d := fun d hd => by have := (hS d hd).1; omega
  let maxPF : ℕ → ℕ := fun d => if h : d.primeFactors.Nonempty then d.primeFactors.max' h else 1
  have hmax_mem : ∀ d ∈ S, maxPF d ∈ d.primeFactors := by
    intro d hd
    have hgt := hd_gt1 d hd
    have hne : d.primeFactors.Nonempty := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hgt)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
    dsimp only [maxPF]; rw [dite_eq_left hne]; exact Finset.max'_mem _ hne
  let V : Finset ℕ := S.image (fun d => d / maxPF d)
  have hV_props : ∀ v ∈ V, 1 ≤ v ∧ Odd v ∧ Squarefree v ∧
      ∀ q, Nat.Prime q → q ∣ v → z₁ ≤ q ∧ q < B := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨d, hd, rfl⟩
    have hdp := hS d hd
    have hgt := hd_gt1 d hd
    have hqp := Nat.mem_primeFactors.mp (hmax_mem d hd)
    have hvdvd : d / maxPF d ∣ d := Nat.div_dvd_of_dvd hqp.2.1
    refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hqp.2.1) hqp.1.pos,
      hdp.2.2.1.of_dvd_nat hvdvd, hdp.2.2.2.1.squarefree_of_dvd hvdvd,
      fun r hr hrd => hdp.2.2.2.2 r hr (dvd_trans hrd hvdvd)⟩
  -- Group `S` by `v = d / maxPF d`
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => d / maxPF d)
      (fun d hd => Finset.mem_image.mpr ⟨d, hd, rfl⟩)]
  have hper_v : ∀ v ∈ V,
      (∑ d ∈ S.filter (fun d => d / maxPF d = v), (rho d : ℝ) / (d : ℝ)) ≤
        ((rho v : ℝ) / (v : ℝ)) * (8 / Real.log (z₁ : ℝ)) := by
    intro v hv
    have hvp := hV_props v hv
    have hv_pos : 0 < v := by have := hvp.1; omega
    set lo := max z₁ (A / v)
    set hi := 2 * A / v
    by_cases hne : (S.filter (fun d => d / maxPF d = v)).Nonempty
    · have hlo_le_hi : lo ≤ hi := by
        rcases hne with ⟨d₀, hd₀⟩
        rcases Finset.mem_filter.mp hd₀ with ⟨hd₀S, hv₀⟩
        have hd₀p := hS d₀ hd₀S
        have hqp := Nat.mem_primeFactors.mp (hmax_mem d₀ hd₀S)
        have hmul : v * maxPF d₀ = d₀ := by rw [← hv₀]; exact Nat.div_mul_cancel hqp.2.1
        have hq_ge_z1 : z₁ ≤ maxPF d₀ := (hd₀p.2.2.2.2 _ hqp.1 hqp.2.1).1
        have hq_le_hi : maxPF d₀ ≤ hi := (Nat.le_div_iff_mul_le hv_pos).mpr (by linarith [hd₀p.2.1])
        have hA_le : A / v ≤ hi := Nat.div_le_div_right (by omega)
        exact max_le (hq_ge_z1.trans hq_le_hi) hA_le
      have hhi4 : hi + 1 ≤ 4 * lo := by
        have h1 : A / v ≤ lo := le_max_right _ _
        have h2 : z₁ ≤ lo := le_max_left _ _
        have h3 : 2 * A / v ≤ 2 * (A / v) + 1 := by
          have hdm := Nat.div_add_mod A v
          have hrem : A % v < v := Nat.mod_lt A hv_pos
          have hlt : 2 * A < (2 * (A / v) + 2) * v := by nlinarith
          have := (Nat.div_lt_iff_lt_mul hv_pos).mpr hlt
          omega
        omega
      have hlog_lo_ge : Real.log (z₁ : ℝ) ≤ Real.log (lo : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast le_max_left z₁ (A / v))
      have hterm_eq : ∀ d ∈ S.filter (fun d => d / maxPF d = v),
          (rho d : ℝ) / (d : ℝ) = ((rho v : ℝ) / (v : ℝ)) * ((rho (maxPF d) : ℝ) / (maxPF d : ℝ)) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdS, hv_eq⟩
        have hdp := hS d hdS
        have hqp := Nat.mem_primeFactors.mp (hmax_mem d hdS)
        have hmul : v * maxPF d = d := by rw [← hv_eq]; exact Nat.div_mul_cancel hqp.2.1
        have hcop : Nat.Coprime v (maxPF d) := by
          refine (hqp.1.coprime_iff_not_dvd.mpr fun hdv => ?_).symm
          have hsq : maxPF d * maxPF d ∣ d := by
            conv_rhs => rw [← hmul]
            exact mul_dvd_mul_right hdv (maxPF d)
          exact Nat.squarefree_iff_prime_squarefree.mp hdp.2.2.2.1 (maxPF d) hqp.1 hsq
        have hq_odd : Odd (maxPF d) := hdp.2.2.1.of_dvd_nat hqp.2.1
        have hrho_m : rho d = rho v * rho (maxPF d) := by
          conv_lhs => rw [← hmul]
          exact rho_mul_of_coprime_odd_sqf hvp.2.1 hvp.2.2.1 hq_odd hqp.1.squarefree hcop
        rw [hrho_m]
        conv_lhs => arg 2; rw [← hmul]
        push_cast; ring
      have hinj : Set.InjOn maxPF (↑(S.filter (fun d => d / maxPF d = v)) : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        rcases Finset.mem_filter.mp hd₁ with ⟨hd₁S, hv₁⟩
        rcases Finset.mem_filter.mp hd₂ with ⟨hd₂S, hv₂⟩
        have hmul1 : v * maxPF d₁ = d₁ := by
          rw [← hv₁]; exact Nat.div_mul_cancel (Nat.mem_primeFactors.mp (hmax_mem d₁ hd₁S)).2.1
        have hmul2 : v * maxPF d₂ = d₂ := by
          rw [← hv₂]; exact Nat.div_mul_cancel (Nat.mem_primeFactors.mp (hmax_mem d₂ hd₂S)).2.1
        rw [← hmul1, ← hmul2, heq]
      have hsub_img : (S.filter (fun d => d / maxPF d = v)).image maxPF ⊆
          (Finset.Icc lo hi).filter Nat.Prime := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        rcases Finset.mem_filter.mp hd with ⟨hdS, hv_eq⟩
        have hdp := hS d hdS
        have hqp := Nat.mem_primeFactors.mp (hmax_mem d hdS)
        have hmul : v * maxPF d = d := by rw [← hv_eq]; exact Nat.div_mul_cancel hqp.2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hqp.1⟩
        · refine max_le (hdp.2.2.2.2 _ hqp.1 hqp.2.1).1 ?_
          exact Nat.div_le_of_le_mul (by linarith [hdp.1])
        · exact (Nat.le_div_iff_mul_le hv_pos).mpr (by linarith [hdp.2.1])
      have hsum_q : (∑ d ∈ S.filter (fun d => d / maxPF d = v), (rho (maxPF d) : ℝ) / (maxPF d : ℝ)) ≤
          8 / Real.log (z₁ : ℝ) := by
        rw [← Finset.sum_image (f := fun q => (rho q : ℝ) / (q : ℝ)) hinj]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity).trans ?_
        have hpr := sum_rho_div_primes_ratio_le hC hmert (by omega : 5 ≤ lo) hlo_le_hi hhi4
          (hsmall lo (le_max_left _ _)) (by linarith)
        exact hpr.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_lo_ge)
      calc (∑ d ∈ S.filter (fun d => d / maxPF d = v), (rho d : ℝ) / (d : ℝ))
          = ∑ d ∈ S.filter (fun d => d / maxPF d = v),
              ((rho v : ℝ) / (v : ℝ)) * ((rho (maxPF d) : ℝ) / (maxPF d : ℝ)) :=
            Finset.sum_congr rfl hterm_eq
        _ = ((rho v : ℝ) / (v : ℝ)) *
              ∑ d ∈ S.filter (fun d => d / maxPF d = v), (rho (maxPF d) : ℝ) / (maxPF d : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((rho v : ℝ) / (v : ℝ)) * (8 / Real.log (z₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_q (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have hlog_pos : 0 < Real.log (z₁ : ℝ) := by linarith
      positivity
  calc (∑ v ∈ V, ∑ d ∈ S.filter (fun d => d / maxPF d = v), (rho d : ℝ) / (d : ℝ))
      ≤ ∑ v ∈ V, ((rho v : ℝ) / (v : ℝ)) * (8 / Real.log (z₁ : ℝ)) := Finset.sum_le_sum hper_v
    _ = (∑ v ∈ V, (rho v : ℝ) / (v : ℝ)) * (8 / Real.log (z₁ : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (sieveProd z₁ / sieveProd B) * (8 / Real.log (z₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_rho_div_rough_le (by omega) hz₁B V hV_props)
          (div_nonneg (by norm_num) (by linarith))
    _ = (8 / Real.log (z₁ : ℝ)) * (sieveProd z₁ / sieveProd B) := mul_comm _ _

end NumericalAndHarmonicHelpers

section GeometricGrid

/-- Fixed-ratio (`11 / 10`) geometric grid starting at `a`. -/
noncomputable def geomPt11 (a k : ℕ) : ℕ :=
  Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ k)

lemma geomPt11_zero (a : ℕ) : geomPt11 a 0 = a := by
  unfold geomPt11; simp

lemma geomPt11_mono {a k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : geomPt11 a k₁ ≤ geomPt11 a k₂ := by
  unfold geomPt11
  refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg a))
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 11 / 10) hk

lemma geomPt11_step_le {a k : ℕ} (ha : 100 ≤ a) :
    geomPt11 a (k + 1) ≤ 12 * geomPt11 a k / 10 := by
  unfold geomPt11
  have hpow_ge1 : (1 : ℝ) ≤ ((11 : ℝ) / 10) ^ k := one_le_pow₀ (by norm_num)
  have ha100 : (100 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hge100 : (100 : ℝ) ≤ (a : ℝ) * ((11 : ℝ) / 10) ^ k := by nlinarith
  have hfl_ge : (a : ℝ) * ((11 : ℝ) / 10) ^ k - 1 ≤ (Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ k) : ℝ) :=
    (Nat.sub_one_lt_floor _).le
  have hfl_le : (Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ (k + 1)) : ℝ) ≤
      (a : ℝ) * ((11 : ℝ) / 10) ^ (k + 1) := Nat.floor_le (by positivity)
  have hfl_le' : (Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ (k + 1)) : ℝ) ≤
      (a : ℝ) * ((11 : ℝ) / 10) ^ k * ((11 : ℝ) / 10) := by
    calc _ ≤ (a : ℝ) * ((11 : ℝ) / 10) ^ (k + 1) := hfl_le
      _ = _ := by rw [pow_succ, ← mul_assoc]
  have h12 : (10 : ℝ) * (Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ (k + 1)) : ℝ) + 10 ≤
      12 * (Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ k) : ℝ) := by
    nlinarith
  have h12N : 10 * Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ (k + 1)) + 10 ≤
      12 * Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ k) := by exact_mod_cast h12
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr (by omega)

lemma geomPt11_lt_succ {a k : ℕ} (ha : 100 ≤ a) :
    geomPt11 a k < geomPt11 a (k + 1) := by
  unfold geomPt11
  have hpow_ge1 : (1 : ℝ) ≤ ((11 : ℝ) / 10) ^ k := one_le_pow₀ (by norm_num)
  have ha100 : (100 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hge100 : (100 : ℝ) ≤ (a : ℝ) * ((11 : ℝ) / 10) ^ k := by nlinarith
  have hfl_le : (Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ k) : ℝ) ≤
      (a : ℝ) * ((11 : ℝ) / 10) ^ k := Nat.floor_le (by positivity)
  have hlt : ((Nat.floor ((a : ℝ) * ((11 : ℝ) / 10) ^ k) + 1 : ℕ) : ℝ) ≤
      (a : ℝ) * ((11 : ℝ) / 10) ^ (k + 1) := by
    push_cast; rw [pow_succ, ← mul_assoc]; nlinarith
  exact Nat.lt_of_succ_le (Nat.le_floor hlt)

/-- Number of `11 / 10` steps needed to exceed `b` starting from `a >= 100` is at most
`8 * (Nat.log 2 (b + 1) + 1)` (since `(11 / 10)^8 > 2`). -/
lemma geomPt11_exceeds {a b : ℕ} (ha : 100 ≤ a) :
    b < geomPt11 a (8 * (Nat.log 2 (b + 1) + 1)) := by
  unfold geomPt11
  have h8 : (2 : ℝ) ≤ ((11 : ℝ) / 10) ^ 8 := by norm_num
  have hpow : (2 : ℝ) ^ (Nat.log 2 (b + 1) + 1) ≤ ((11 : ℝ) / 10) ^ (8 * (Nat.log 2 (b + 1) + 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) h8 _
  have hlog : b + 1 < 2 ^ (Nat.log 2 (b + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (b + 1)
  have hlogR : ((b + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (b + 1) + 1) := by exact_mod_cast hlog.le
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hge : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) * ((11 : ℝ) / 10) ^ (8 * (Nat.log 2 (b + 1) + 1)) := by
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (b + 1) + 1) by positivity]
  exact Nat.lt_of_succ_le (Nat.le_floor hge)

/-- Every `x ∈ [a, b]` lies in a unique geometric cell `j < K` (`geomPt11 a j ≤ x < geomPt11 a (j + 1)`). -/
lemma geomPt11_unique_cell {a b K x : ℕ} (_ha : 100 ≤ a) (hb : b < geomPt11 a K)
    (hx1 : a ≤ x) (hx2 : x ≤ b) :
    ∃! j : ℕ, j < K ∧ geomPt11 a j ≤ x ∧ x < geomPt11 a (j + 1) := by
  have hex : ∃ j, j < K ∧ geomPt11 a j ≤ x ∧ x < geomPt11 a (j + 1) := by
    have hK_pos : 0 < K := by
      by_contra h0; push Not at h0
      have hK0 : K = 0 := by omega
      subst hK0; rw [geomPt11_zero] at hb; omega
    have hex_gt : ∃ j, x < geomPt11 a j := ⟨K, lt_of_le_of_lt hx2 hb⟩
    set m := Nat.find hex_gt
    have hm_gt : x < geomPt11 a m := Nat.find_spec hex_gt
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0, geomPt11_zero] at hm_gt; omega
    have hm_le : m ≤ K := Nat.find_min' hex_gt (lt_of_le_of_lt hx2 hb)
    have hprev : geomPt11 a (m - 1) ≤ x := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_gt (by omega : m - 1 < m) hlt
    refine ⟨m - 1, by omega, hprev, ?_⟩
    rwa [Nat.sub_add_cancel (by omega)]
  rcases hex with ⟨j, hj⟩
  refine ⟨j, hj, fun j' hj' => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : geomPt11 a (j' + 1) ≤ geomPt11 a j := geomPt11_mono (by omega)
    omega
  · have h1 : geomPt11 a (j + 1) ≤ geomPt11 a j' := geomPt11_mono (by omega)
    omega

lemma geomPt11_prod_le_two_mul {a b j i : ℕ} (ha : 100 ≤ a) (hb : 100 ≤ b) :
    (geomPt11 a (j + 1) - 1) * (geomPt11 b (i + 1) - 1) ≤ 2 * (geomPt11 a j * geomPt11 b i) := by
  have h1 := geomPt11_step_le (a := a) (k := j) ha
  have h2 := geomPt11_step_le (a := b) (k := i) hb
  have h1' : geomPt11 a (j + 1) - 1 ≤ 12 * geomPt11 a j / 10 := le_trans (Nat.sub_le _ 1) h1
  have h2' : geomPt11 b (i + 1) - 1 ≤ 12 * geomPt11 b i / 10 := le_trans (Nat.sub_le _ 1) h2
  have hmul : (geomPt11 a (j + 1) - 1) * (geomPt11 b (i + 1) - 1) ≤
      (12 * geomPt11 a j / 10) * (12 * geomPt11 b i / 10) := Nat.mul_le_mul h1' h2'
  have h100 : (12 * geomPt11 a j / 10) * (12 * geomPt11 b i / 10) * 100 ≤
      (12 * geomPt11 a j) * (12 * geomPt11 b i) := by
    have ha1 := Nat.div_mul_le_self (12 * geomPt11 a j) 10
    have hb1 := Nat.div_mul_le_self (12 * geomPt11 b i) 10
    have hmul' := Nat.mul_le_mul ha1 hb1
    linarith
  nlinarith

end GeometricGrid

section SieveReduction

/-- Bundled analytic scale and sieve hypotheses at a fixed large `X`, avoiding repeated
`Filter.eventually_atTop` plumbing across the bottom-leaf, corner, and Type II decoupling proofs. -/
structure SieveEnv (X z₀ z₁ U z₃ D y₀ : ℕ) (C_mert δ c₁ : ℝ) : Prop where
  hX100 : 100000 ≤ X
  hδ_pos : 0 < δ
  hδ_le : δ ≤ (1 : ℝ) / 100000
  hCmert_pos : 0 < C_mert
  hc1_pos : 0 < c₁
  hz₀_ge3 : 3 ≤ z₀
  hz₀_le_P1 : z₀ ≤ boxP1 X
  hy₀_big : 1000000 ≤ y₀
  hy₀_le_z₁ : y₀ ≤ z₁
  hz₁_100 : 100 ≤ z₁
  hz₁_le_U : z₁ ≤ U
  hU_le_z₃ : U ≤ z₃
  hz₃_le_sqrt : z₃ ≤ Nat.sqrt X
  hU_lt_z1_52 : U ≤ z₁ ^ 52
  hX_lt_z1_201 : X < z₁ ^ 201
  hU3_le_z3_2 : U ^ 3 ≤ z₃ ^ 2
  hUz3_lt_P1_4 : U * z₃ < (boxP1 X) ^ 4
  hz3_sq_lt_P1_4 : 4 * z₃ ^ 2 < (boxP1 X) ^ 4
  hP0_le_DU : (oddPrimesList y₀).prod ≤ D / U
  hP0_le_DU2 : (oddPrimesList y₀).prod ≤ D / (U * U)
  hP0_le_Dz3 : (oddPrimesList y₀).prod ≤ D / (2 * z₃)
  hP0_le_DX23 : (oddPrimesList y₀).prod ≤ D / (2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2)
  hlog_z1_ge4 : 4 ≤ Real.log (z₁ : ℝ)
  hlog_z1_ge : Real.log (X : ℝ) / 250 ≤ Real.log (z₁ : ℝ)
  hs_bottom : (70 : ℝ) ≤ Real.log ((D / U / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hz1_sq_lt_DU : z₁ ^ 2 < D / U / (oddPrimesList y₀).prod
  hs_corner : (10 : ℝ) ≤ Real.log ((D / (U * U) / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hs_diag : (10 : ℝ) ≤ Real.log ((D / (2 * z₃) / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hs_diag1 : (10 : ℝ) ≤ Real.log ((D / (2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2) / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ)
  hX13_le_D : 2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2 ≤ D
  h2z3_le_D : 2 * z₃ ≤ D
  hU2_le_D : U * U ≤ D
  hX13_sq : ∀ p : ℕ, p ^ 3 ≤ X → p ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
  hX13_prod : 12 * Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) / 10 * Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) ≤
    2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2
  hsmall_mert : ∀ a : ℕ, z₁ ≤ a → C_mert * (a : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / Real.log (a : ℝ)
  hmert_ratio : ∀ y z : ℕ, 5 ≤ y → y ≤ z →
    sieveProd y / sieveProd z ≤
      Real.exp (C_mert * (y : ℝ) ^ (-(7 : ℝ) / 32)) * (Real.log (z : ℝ) / Real.log (y : ℝ))
  hrosser : ∀ z : ℕ, y₀ ≤ z → ∀ D' : ℕ, 1 ≤ D' →
    (z ≤ D' + 1 → rosserErrPlus D' (oddPrimesListBetween y₀ z) ≤
      U_plus (Real.log (D' : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z) ∧
    ((∀ p ∈ oddPrimesBetween y₀ z, p ^ 2 < D') → rosserErrMinus D' (oddPrimesListBetween y₀ z) ≤
      U_exp (Real.log (D' : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z)
  hsieve_z1_le : sieveProd z₁ ≤ 300 * sieveProd (Nat.sqrt X + 1)
  hcorner_harm : (∑ p ∈ (Finset.Icc (z₃ / U) U).filter Nat.Prime, (rho p : ℝ) / (p : ℝ)) ≤ 30 * δ
  hW_lo : c₁ / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1)
  hM_lo : (X : ℝ) ^ ((3 : ℝ) / 4) / (128 * Real.log (X : ℝ)) ≤ boxRoughMainTerm X z₀
  hErrA : (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
      boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3
  hErrB : (∑ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxModel X z₀ n) -
        ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) ≤
      100 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3
  hTypeII : ∀ (M : ℕ) (α β : ℕ → ℝ), U ≤ M → M ≤ z₃ → TypeIIAlphaSpec X M α → (∀ r, |β r| ≤ 1) →
    (∀ r, β r ≠ 0 → ∀ p, Nat.Prime p → p < z₁ → ¬ p ∣ r) →
    |∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
      if 2 ≤ d * m ∧ d * m ≤ X then
        α d * β m * ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m))
      else 0| ≤
    (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6
  hlog_tail : (10 ^ 12 : ℝ) / Real.log (X : ℝ) ≤ c₁ / 10000
  hsq_tail : ((2 : ℝ) * (boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ) + (boxK X : ℝ) * (boxP2 X : ℝ)) /
      ((z₁ : ℝ) - 1) + 2 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) * ((boxRoughs X z₀).card : ℝ) +
      6 * (2 : ℝ) ^ 201 * ((boxK X : ℝ) / ((z₁ : ℝ) - 1) + (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) *
        ((boxRoughs X z₀).card : ℝ) ≤
      ((1 : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀
  hTII_sum_tail : 52 * ((8 * (Nat.log 2 (X + 1) + 1) : ℕ) : ℝ) ^ 2 *
      ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) ≤
      ((1 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀

/-- Shifted Rosser upper bound for ANY `z₁`-rough odd squarefree finset `S` with `d ≤ D_max`
(`s = log(D / D_max / P₀) / log z₁ ≥ 10`), summing `f_A + f_B` on `siftSet (X / d) z₁`. -/
lemma shifted_rosser_upper_of_rough_set {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁)
    {D_max : ℕ} (_hDmax_pos : 1 ≤ D_max) (hDmax_D : D_max ≤ D)
    (hP0 : (oddPrimesList y₀).prod ≤ D / D_max)
    (hs10 : (10 : ℝ) ≤ Real.log ((D / D_max / (oddPrimesList y₀).prod : ℕ) : ℝ) / Real.log (z₁ : ℝ))
    (S : Finset ℕ)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ D_max ∧ Odd d ∧ Squarefree d ∧
      (∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q) ∧ (d = 1 ∨ d < (boxP1 X) ^ 4)) :
    (∑ d ∈ S, ∑ m ∈ siftSet (X / d) z₁, ((boxRoughCount X z₀ (d * m) : ℝ) + boxModel X z₀ (d * m))) ≤
      4 * sieveProd z₁ * (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
      101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
  let fA : ℕ → ℝ := fun n => (boxRoughCount X z₀ n : ℝ)
  let fB : ℕ → ℝ := boxModel X z₀
  set P₀ := (oddPrimesList y₀).prod
  have hP0_pos : 0 < P₀ := by
    have hpos : ∀ l : List ℕ, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih => intro h; rw [List.prod_cons]; exact Nat.mul_pos (h a List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem a hq))
    exact hpos _ fun q hq => (oddPrimesList_props hq).1.pos
  have hy₀_ge3 : 3 ≤ y₀ := by have := env.hy₀_big; omega
  have hper_d : ∀ d ∈ S,
      (∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m))) ≤
        4 * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
        shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀) +
        shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀) := by
    intro d hd
    have hdp := hS d hd
    have hDd_ge : D / D_max ≤ D / d := Nat.div_le_div_left hdp.2.1 (by omega)
    have hP0_d : P₀ ≤ D / d := hP0.trans hDd_ge
    set D' := D / d / P₀
    have hD'_ge : D / D_max / P₀ ≤ D' := Nat.div_le_div_right hDd_ge
    have hD'_pos : 1 ≤ D' := Nat.div_pos hP0_d hP0_pos
    have hlog_z1_pos : 0 < Real.log (z₁ : ℝ) := by linarith [env.hlog_z1_ge4]
    have hs_ge10 : (10 : ℝ) ≤ Real.log (D' : ℝ) / Real.log (z₁ : ℝ) := by
      have hlog_le : Real.log ((D / D_max / P₀ : ℕ) : ℝ) ≤ Real.log (D' : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.div_pos hP0 hP0_pos) (by exact_mod_cast hD'_ge)
      exact hs10.trans (div_le_div_of_nonneg_right hlog_le hlog_z1_pos.le)
    have hz1_le_D' : z₁ ≤ D' + 1 := by
      have h1 : Real.log (z₁ : ℝ) ≤ Real.log (D' : ℝ) := by
        have := (le_div_iff₀ hlog_z1_pos).mp hs_ge10; linarith
      have h2 : (z₁ : ℝ) ≤ (D' : ℝ) := by
        by_contra hlt; push Not at hlt
        have := Real.log_lt_log (by exact_mod_cast (by omega : 0 < D')) hlt; linarith
      have : z₁ ≤ D' := by exact_mod_cast h2
      omega
    have hros_p := (env.hrosser z₁ env.hy₀_le_z₁ D' hD'_pos).1 hz1_le_D'
    rw [U_plus_eq_U_exp_of_ge_four (by linarith)] at hros_p
    have hU1 : U_exp (Real.log (D' : ℝ) / Real.log (z₁ : ℝ)) ≤ 1 := U_exp_le_one_of_ge_ten hs_ge10
    have hros_sum_le : rosserSum true D' (oddPrimesListBetween y₀ z₁) ≤ 2 * sieveProdBetween y₀ z₁ := by
      have herr_def : rosserErrPlus D' (oddPrimesListBetween y₀ z₁) =
          rosserSum true D' (oddPrimesListBetween y₀ z₁) - sieveProdBetween y₀ z₁ := rfl
      have hsp_nn := (sieveProdBetween_pos y₀ z₁).le
      have hmul1 : U_exp (Real.log (D' : ℝ) / Real.log (z₁ : ℝ)) * sieveProdBetween y₀ z₁ ≤
          sieveProdBetween y₀ z₁ := by
        simpa using mul_le_mul_of_nonneg_right hU1 hsp_nn
      linarith
    have hfA_d : d = 1 ∨ fA d = 0 := hdp.2.2.2.2.2.imp id fun hlt => by
      dsimp only [fA]; rw [boxRoughCount_eq_zero_of_lt_boxP1_pow4 hlt]; simp
    have hfB_d : d = 1 ∨ fB d = 0 := hdp.2.2.2.2.2.imp id fun hlt => boxModel_eq_zero_of_lt_boxP1_pow4 hlt
    have hA_bd := (two_stage_rosser_shifted_sqf_bounds (X := X) hdp.1 hdp.2.2.1 hdp.2.2.2.1 hdp.2.2.2.2.1
      hy₀_ge3 env.hy₀_le_z₁ hP0_d fA (fun _ => Nat.cast_nonneg _)
      (fun n hn => by dsimp only [fA]; rw [boxRoughCount_eq_zero_of_even env.hz₀_ge3 hn]; simp)
      hfA_d (boxRoughMainTerm X z₀)).2
    have hB_bd := (two_stage_rosser_shifted_sqf_bounds (X := X) hdp.1 hdp.2.2.1 hdp.2.2.2.1 hdp.2.2.2.2.1
      hy₀_ge3 env.hy₀_le_z₁ hP0_d fB (fun n => boxModel_nonneg X z₀ n)
      (fun n hn => boxModel_eq_zero_of_even hn) hfB_d (boxRoughMainTerm X z₀)).2
    have hprod_eq : sieveProd y₀ * sieveProdBetween y₀ z₁ = sieveProd z₁ :=
      (sieveProd_eq_mul_sieveProdBetween hy₀_ge3 env.hy₀_le_z₁).symm
    have hmain_le : boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
          rosserSum true D' (oddPrimesListBetween y₀ z₁) ≤
        2 * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ := by
      have hnn : 0 ≤ boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ :=
        mul_nonneg (mul_nonneg (boxRoughMainTerm_nonneg X z₀) (by positivity)) (sieveProd_pos y₀).le
      calc _ ≤ boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ * (2 * sieveProdBetween y₀ z₁) :=
            mul_le_mul_of_nonneg_left hros_sum_le hnn
        _ = 2 * (sieveProd y₀ * sieveProdBetween y₀ z₁) * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ := by ring
        _ = 2 * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ := by rw [hprod_eq]
    rw [Finset.sum_add_distrib]
    change (∑ m ∈ siftSet (X / d) z₁, fA (d * m)) + (∑ m ∈ siftSet (X / d) z₁, fB (d * m)) ≤ _
    dsimp only [D', P₀] at hmain_le
    have hA' : (∑ m ∈ siftSet (X / d) z₁, fA (d * m)) ≤
        2 * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
        shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀) :=
      hA_bd.trans (add_le_add hmain_le le_rfl)
    have hB' : (∑ m ∈ siftSet (X / d) z₁, fB (d * m)) ≤
        2 * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
        shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀) :=
      hB_bd.trans (add_le_add hmain_le le_rfl)
    have hsum' := add_le_add hA' hB'
    linarith
  have hS_err : ∀ d ∈ S, 1 ≤ d ∧ d ≤ D ∧ Odd d ∧ Squarefree d ∧ ∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q :=
    fun d hd => let h := hS d hd; ⟨h.1, h.2.1.trans hDmax_D, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hEA : (∑ d ∈ S, shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀)) ≤
      boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
    refine (sum_shiftedSqfTypeIErr_le S hS_err fA (boxRoughMainTerm X z₀)).trans ?_
    have heq : (∑ d ∈ oddSqfModuli D,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), fA n) -
            ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) =
        ∑ d ∈ oddSqfModuli D,
          |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀| :=
      Finset.sum_congr rfl fun d _ => by dsimp only [fA]; rw [Nat.cast_sum]
    rw [heq]; exact env.hErrA
  have hEB := (sum_shiftedSqfTypeIErr_le S hS_err fB (boxRoughMainTerm X z₀)).trans env.hErrB
  calc (∑ d ∈ S, ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m)))
      ≤ ∑ d ∈ S, (4 * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
          shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀) +
          shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀)) := Finset.sum_le_sum hper_d
    _ = 4 * sieveProd z₁ * (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
        (∑ d ∈ S, shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀)) +
        (∑ d ∈ S, shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
        have h101 : boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 +
            100 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 =
            101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by ring
        linarith

/-- Bottom-leaf comparison bound across all depths `r < 52` of `buchstabActive`:
total discrepancy is `≤ (1 / 10000) * sieveProd(sqrt X + 1) * boxRoughMainTerm + 101 * M_R / (log X)^3`. -/
theorem bottom_leaves_diff_bound {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁) :
    |∑ r ∈ Finset.range 52, (-1 : ℝ) ^ r *
      ∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁,
        ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m))| ≤
      ((1 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ +
      101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
  let fA : ℕ → ℝ := fun n => (boxRoughCount X z₀ n : ℝ)
  let fB : ℕ → ℝ := boxModel X z₀
  have hz₁_ge3 : 3 ≤ z₁ := by have := env.hz₁_100; omega
  have hU_ge2 : 2 ≤ U := by have := env.hz₁_100; have := env.hz₁_le_U; omega
  have hz₁_le_z₃ : z₁ ≤ z₃ := env.hz₁_le_U.trans env.hU_le_z₃
  have hy₀_ge3 : 3 ≤ y₀ := by have := env.hy₀_big; omega
  have hz₃_pos : 0 < z₃ := by omega
  have hU_pos : 0 < U := by omega
  set S_all : Finset ℕ := (Finset.range 52).biUnion (buchstabActive z₁ U z₃)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range 52) : Set ℕ) (buchstabActive z₁ U z₃) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (buchstabActive_props hz₁_ge3 hU_ge2 r₁ d hd1).2.2.2.2.1
    have h2 := (buchstabActive_props hz₁_ge3 hU_ge2 r₂ d hd2).2.2.2.2.1
    omega
  have hS_props : ∀ d ∈ S_all, 1 ≤ d ∧ d < U ∧ Odd d ∧ Squarefree d ∧
      ∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q ∧ q < z₃ := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨r, _, hdr⟩
    have hp := buchstabActive_props hz₁_ge3 hU_ge2 r d hdr
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1⟩
  have htri : |∑ r ∈ Finset.range 52, (-1 : ℝ) ^ r *
        ∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))| ≤
      ∑ d ∈ S_all, |∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))| := by
    calc _ ≤ ∑ r ∈ Finset.range 52, |(-1 : ℝ) ^ r *
              ∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ Finset.range 52,
              |∑ d ∈ buchstabActive z₁ U z₃ r, ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))| := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ r ∈ Finset.range 52, ∑ d ∈ buchstabActive z₁ U z₃ r,
              |∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))| :=
            Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ S_all, |∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))| :=
            (Finset.sum_biUnion hdisj).symm
  set P₀ := (oddPrimesList y₀).prod
  have hP0_pos : 0 < P₀ := by
    have hpos : ∀ l : List ℕ, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a t ih => intro h; rw [List.prod_cons]; exact Nat.mul_pos (h a List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem a hq))
    exact hpos _ fun q hq => (oddPrimesList_props hq).1.pos
  have hper_d : ∀ d ∈ S_all,
      |∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))| ≤
        ((2 : ℝ) / 1000000000000) * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
        shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀) +
        shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀) := by
    intro d hd
    have hdp := hS_props d hd
    have hDd_ge : D / U ≤ D / d := Nat.div_le_div_left hdp.2.1.le (by omega)
    have hP0_d : P₀ ≤ D / d := env.hP0_le_DU.trans hDd_ge
    set D' := D / d / P₀
    have hD'_ge : D / U / P₀ ≤ D' := Nat.div_le_div_right hDd_ge
    have hD'_pos : 1 ≤ D' := Nat.div_pos hP0_d hP0_pos
    have hlog_z1_pos : 0 < Real.log (z₁ : ℝ) := by linarith [env.hlog_z1_ge4]
    have hs_ge70 : (70 : ℝ) ≤ Real.log (D' : ℝ) / Real.log (z₁ : ℝ) := by
      have hlog_le : Real.log ((D / U / P₀ : ℕ) : ℝ) ≤ Real.log (D' : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.div_pos env.hP0_le_DU hP0_pos) (by exact_mod_cast hD'_ge)
      exact env.hs_bottom.trans (div_le_div_of_nonneg_right hlog_le hlog_z1_pos.le)
    have hz1_sq : z₁ ^ 2 < D' := lt_of_lt_of_le env.hz1_sq_lt_DU hD'_ge
    have hz1_le_D'1 : z₁ ≤ D' + 1 := by
      have hz1_le_sq : z₁ ≤ z₁ ^ 2 := by rw [sq]; exact Nat.le_mul_self z₁
      omega
    have hp_sq : ∀ p ∈ oddPrimesBetween y₀ z₁, p ^ 2 < D' := fun p hp => by
      have hp' := (mem_oddPrimesBetween.mp hp).2.1
      have : p ^ 2 ≤ z₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hros := env.hrosser z₁ env.hy₀_le_z₁ D' hD'_pos
    have hU_small : U_exp (Real.log (D' : ℝ) / Real.log (z₁ : ℝ)) ≤ (1 : ℝ) / 1000000000000 :=
      U_exp_le_inv_trillion hs_ge70
    have hdiff_ros : rosserSum true D' (oddPrimesListBetween y₀ z₁) -
          rosserSum false D' (oddPrimesListBetween y₀ z₁) ≤
        ((2 : ℝ) / 1000000000000) * sieveProdBetween y₀ z₁ := by
      have h1 := hros.1 hz1_le_D'1
      rw [U_plus_eq_U_exp_of_ge_four (by linarith)] at h1
      have h2 := hros.2 hp_sq
      have heq : rosserSum true D' (oddPrimesListBetween y₀ z₁) -
            rosserSum false D' (oddPrimesListBetween y₀ z₁) =
          rosserErrPlus D' (oddPrimesListBetween y₀ z₁) +
          rosserErrMinus D' (oddPrimesListBetween y₀ z₁) := by unfold rosserErrPlus rosserErrMinus; ring
      have hU_mul : U_exp (Real.log (D' : ℝ) / Real.log (z₁ : ℝ)) * sieveProdBetween y₀ z₁ ≤
          ((1 : ℝ) / 1000000000000) * sieveProdBetween y₀ z₁ :=
        mul_le_mul_of_nonneg_right hU_small (sieveProdBetween_pos y₀ z₁).le
      rw [heq]; linarith
    have hd_lt_P1 : d < (boxP1 X) ^ 4 :=
      lt_of_lt_of_le hdp.2.1 (le_trans (Nat.le_mul_of_pos_right U hz₃_pos) env.hUz3_lt_P1_4.le)
    have hfA_d : d = 1 ∨ fA d = 0 := Or.inr (by dsimp only [fA]; rw [boxRoughCount_eq_zero_of_lt_boxP1_pow4 hd_lt_P1]; simp)
    have hfB_d : d = 1 ∨ fB d = 0 := Or.inr (boxModel_eq_zero_of_lt_boxP1_pow4 hd_lt_P1)
    have hA_bds := two_stage_rosser_shifted_sqf_bounds (X := X) hdp.1 hdp.2.2.1 hdp.2.2.2.1
      (fun q hq hqd => (hdp.2.2.2.2 q hq hqd).1) hy₀_ge3 env.hy₀_le_z₁ hP0_d
      fA (fun _ => Nat.cast_nonneg _)
      (fun n hn => by dsimp only [fA]; rw [boxRoughCount_eq_zero_of_even env.hz₀_ge3 hn]; simp)
      hfA_d (boxRoughMainTerm X z₀)
    have hB_bds := two_stage_rosser_shifted_sqf_bounds (X := X) hdp.1 hdp.2.2.1 hdp.2.2.2.1
      (fun q hq hqd => (hdp.2.2.2.2 q hq hqd).1) hy₀_ge3 env.hy₀_le_z₁ hP0_d
      fB (fun n => boxModel_nonneg X z₀ n) (fun n hn => boxModel_eq_zero_of_even hn)
      hfB_d (boxRoughMainTerm X z₀)
    have hprod_eq : sieveProd y₀ * sieveProdBetween y₀ z₁ = sieveProd z₁ :=
      (sieveProd_eq_mul_sieveProdBetween hy₀_ge3 env.hy₀_le_z₁).symm
    have hmain_diff : boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
          (rosserSum true D' (oddPrimesListBetween y₀ z₁) -
            rosserSum false D' (oddPrimesListBetween y₀ z₁)) ≤
        ((2 : ℝ) / 1000000000000) * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ := by
      have hnn : 0 ≤ boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ :=
        mul_nonneg (mul_nonneg (boxRoughMainTerm_nonneg X z₀) (by positivity)) (sieveProd_pos y₀).le
      calc _ ≤ boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
              (((2 : ℝ) / 1000000000000) * sieveProdBetween y₀ z₁) := mul_le_mul_of_nonneg_left hdiff_ros hnn
        _ = ((2 : ℝ) / 1000000000000) * (sieveProd y₀ * sieveProdBetween y₀ z₁) *
              ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ := by ring
        _ = _ := by rw [hprod_eq]
    rw [Finset.sum_sub_distrib, abs_le]
    dsimp only [D', P₀] at hmain_diff
    set SA := ∑ m ∈ siftSet (X / d) z₁, fA (d * m)
    set SB := ∑ m ∈ siftSet (X / d) z₁, fB (d * m)
    set MP := boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
      rosserSum true (D / d / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z₁)
    set MM := boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
      rosserSum false (D / d / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z₁)
    set EA := shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀)
    set EB := shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀)
    have hA1 : MM - EA ≤ SA := hA_bds.1
    have hA2 : SA ≤ MP + EA := hA_bds.2
    have hB1 : MM - EB ≤ SB := hB_bds.1
    have hB2 : SB ≤ MP + EB := hB_bds.2
    have hMD : MP - MM ≤ ((2 : ℝ) / 1000000000000) * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ := by
      have : MP - MM = boxRoughMainTerm X z₀ * ((rho d : ℝ) / (d : ℝ)) * sieveProd y₀ *
          (rosserSum true (D / d / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z₁) -
            rosserSum false (D / d / (oddPrimesList y₀).prod) (oddPrimesListBetween y₀ z₁)) := by dsimp only [MP, MM]; ring
      rw [this]; exact hmain_diff
    constructor <;> linarith
  have hS_err : ∀ d ∈ S_all, 1 ≤ d ∧ d ≤ D ∧ Odd d ∧ Squarefree d ∧ ∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q :=
    fun d hd => let h := hS_props d hd;
      ⟨h.1, h.2.1.le.trans (le_trans (Nat.le_mul_of_pos_right U hU_pos) env.hU2_le_D),
        h.2.2.1, h.2.2.2.1, fun q hq hqd => (h.2.2.2.2 q hq hqd).1⟩
  have hEA : (∑ d ∈ S_all, shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀)) ≤
      boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
    refine (sum_shiftedSqfTypeIErr_le S_all hS_err fA (boxRoughMainTerm X z₀)).trans ?_
    have heq : (∑ d ∈ oddSqfModuli D,
          |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), fA n) -
            ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀|) =
        ∑ d ∈ oddSqfModuli D,
          |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
            ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀| :=
      Finset.sum_congr rfl fun d _ => by dsimp only [fA]; rw [Nat.cast_sum]
    rw [heq]; exact env.hErrA
  have hEB := (sum_shiftedSqfTypeIErr_le S_all hS_err fB (boxRoughMainTerm X z₀)).trans env.hErrB
  have hharm : (∑ d ∈ S_all, (rho d : ℝ) / (d : ℝ)) ≤ 300 := by
    have h1 := sum_rho_div_rough_le hz₁_ge3 hz₁_le_z₃ S_all
      (fun d hd => let h := hS_props d hd; ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    have h2 : sieveProd z₁ / sieveProd z₃ ≤ sieveProd z₁ / sieveProd (Nat.sqrt X + 1) :=
      div_le_div_of_nonneg_left (sieveProd_pos z₁).le (sieveProd_pos _)
        (sieveProd_antitone (Nat.le_succ_of_le env.hz₃_le_sqrt))
    have h3 : sieveProd z₁ / sieveProd (Nat.sqrt X + 1) ≤ 300 :=
      (div_le_iff₀ (sieveProd_pos _)).mpr env.hsieve_z1_le
    linarith
  have hmain_comb : ((2 : ℝ) / 1000000000000) * sieveProd z₁ * (∑ d ∈ S_all, (rho d : ℝ) / (d : ℝ)) *
        boxRoughMainTerm X z₀ ≤
      ((1 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
    have h1 : ((2 : ℝ) / 1000000000000) * sieveProd z₁ * (∑ d ∈ S_all, (rho d : ℝ) / (d : ℝ)) ≤
        ((2 : ℝ) / 1000000000000) * (300 * sieveProd (Nat.sqrt X + 1)) * 300 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left env.hsieve_z1_le (by norm_num)) hharm
        (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sieveProd_pos _).le))
    have h2 : ((2 : ℝ) / 1000000000000) * (300 * sieveProd (Nat.sqrt X + 1)) * 300 ≤
        ((1 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) := by
      rw [show ((2 : ℝ) / 1000000000000) * (300 * sieveProd (Nat.sqrt X + 1)) * 300 =
          ((180000 : ℝ) / 1000000000000) * sieveProd (Nat.sqrt X + 1) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sieveProd_pos _).le
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (boxRoughMainTerm_nonneg X z₀)
  refine htri.trans ?_
  calc (∑ d ∈ S_all, |∑ m ∈ siftSet (X / d) z₁, (fA (d * m) - fB (d * m))|)
      ≤ ∑ d ∈ S_all, (((2 : ℝ) / 1000000000000) * sieveProd z₁ * ((rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
          shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀) +
          shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀)) := Finset.sum_le_sum hper_d
    _ = ((2 : ℝ) / 1000000000000) * sieveProd z₁ * (∑ d ∈ S_all, (rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ +
        (∑ d ∈ S_all, shiftedSqfTypeIErr X d z₁ (D / d) fA (boxRoughMainTerm X z₀)) +
        (∑ d ∈ S_all, shiftedSqfTypeIErr X d z₁ (D / d) fB (boxRoughMainTerm X z₀)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
        have h101 : boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 +
            100 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 =
            101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by ring
        linarith

/-- Depth-2 corner overflow bound (`buchstabCornerAt z₁ U z₃ 1`):
every element is `q * p` with `z₃ / U ≤ p < q < U`, giving total contribution
`≤ (1 / 10000) * sieveProd(sqrt X + 1) * boxRoughMainTerm + 101 * M_R / (log X)^3` for `δ ≤ 10^{-5}`. -/
theorem corner_leaves_bound {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁) :
    |∑ d ∈ buchstabCornerAt z₁ U z₃ 1, ∑ m ∈ siftSet (X / d) d.minFac,
      ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m))| ≤
      ((1 : ℝ) / 5000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ +
      101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
  have hz₁100 := env.hz₁_100
  have hz₁U := env.hz₁_le_U
  have hUz₃ := env.hU_le_z₃
  set C_set := buchstabCornerAt z₁ U z₃ 1
  have hC_props : ∀ d ∈ C_set, 1 ≤ d ∧ d ≤ U * U ∧ Odd d ∧ Squarefree d ∧
      (∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q) ∧ (d = 1 ∨ d < (boxP1 X) ^ 4) ∧
      ∃ q ∈ (Finset.Icc (z₃ / U) U).filter Nat.Prime,
        ∃ p ∈ (Finset.Icc (z₃ / U) U).filter Nat.Prime, p < q ∧ d = q * p := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨q, hq_act, hd_img⟩
    rcases Finset.mem_image.mp hd_img with ⟨p, hp_f, rfl⟩
    rcases Finset.mem_filter.mp hp_f with ⟨hpP, hgt_z3⟩
    rcases Finset.mem_filter.mp hpP with ⟨hpI, hp_pr⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hp_z1, hp_lt⟩
    have hqp := buchstabActive_props (by omega) (by omega) 1 q hq_act
    have hq_pr : Nat.Prime q := by
      rcases Finset.mem_biUnion.mp hq_act with ⟨d0, hd0, hqi⟩
      simp only [buchstabActive, Finset.mem_singleton] at hd0; subst hd0
      rcases Finset.mem_image.mp hqi with ⟨q', hq'f, hqeq⟩
      rw [one_mul] at hqeq; subst hqeq
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq'f).1).2
    have hq_ne1 : q ≠ 1 := hq_pr.ne_one
    unfold buchstabThr at hp_lt
    rw [ite_eq_right hq_ne1, hq_pr.minFac_eq] at hp_lt
    have hp_lt_q : p < q := by omega
    have hq_ge : z₃ / U ≤ q := by
      have h1 : z₃ / U ≤ U := by
        have := env.hU_le_z₃; have : z₃ ≤ U * U := by nlinarith [hqp.2.1, hp_lt_q, hgt_z3]
        exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
      have h2 : z₃ < q * U := lt_of_lt_of_le hgt_z3 (Nat.mul_le_mul_left q (by omega))
      exact Nat.div_le_of_le_mul (by linarith)
    have hp_ge : z₃ / U ≤ p := by
      have h2 : z₃ < U * p := lt_of_lt_of_le hgt_z3 (Nat.mul_le_mul_right p hqp.2.1.le)
      exact Nat.div_le_of_le_mul (by linarith)
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq_pr hp_pr).mpr (by omega)
    have hp_odd : Odd p := hp_pr.odd_of_ne_two (by omega)
    have hd_lt_P1 : q * p < (boxP1 X) ^ 4 := by
      have : q * p ≤ U * z₃ := Nat.mul_le_mul hqp.2.1.le (le_trans hp_lt_q.le (le_trans hqp.2.1.le env.hU_le_z₃))
      exact lt_of_le_of_lt this env.hUz3_lt_P1_4
    refine ⟨by nlinarith [hqp.1, hp_pr.two_le], Nat.mul_le_mul hqp.2.1.le (by omega),
      hqp.2.2.1.mul hp_odd, (Nat.squarefree_mul hcop).mpr ⟨hq_pr.squarefree, hp_pr.squarefree⟩,
      fun r hr hrd => ?_, Or.inr hd_lt_P1,
      q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_ge, hqp.2.1.le⟩, hq_pr⟩,
      p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge, by omega⟩, hp_pr⟩, hp_lt_q, rfl⟩
    rcases hr.dvd_mul.mp hrd with h1 | h2
    · exact (hqp.2.2.2.2.2.1 r hr h1).1
    · have : r = p := (hp_pr.eq_one_or_self_of_dvd r h2).resolve_left hr.ne_one; omega
  have hstep1 : |∑ d ∈ C_set, ∑ m ∈ siftSet (X / d) d.minFac,
        ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m))| ≤
      ∑ d ∈ C_set, ∑ m ∈ siftSet (X / d) z₁,
        ((boxRoughCount X z₀ (d * m) : ℝ) + boxModel X z₀ (d * m)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdp := hC_props d hd
    have hsub : siftSet (X / d) d.minFac ⊆ siftSet (X / d) z₁ := by
      intro m hm
      unfold siftSet at hm ⊢
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmr⟩
      have hmf_ge : z₁ ≤ d.minFac := by
        have hne1 : d ≠ 1 := by rcases hdp.2.2.2.2.2.2 with ⟨q, hq, p, hp, _, rfl⟩; have := (Finset.mem_filter.mp hq).2.two_le; have := (Finset.mem_filter.mp hp).2.two_le; nlinarith
        exact hdp.2.2.2.2.1 d.minFac (Nat.minFac_prime hne1) (Nat.minFac_dvd d)
      exact Finset.mem_filter.mpr ⟨hmI, fun q hq hqz => hmr q hq (lt_of_lt_of_le hqz hmf_ge)⟩
    refine (Finset.sum_le_sum fun m _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        (add_nonneg (Nat.cast_nonneg _) (boxModel_nonneg X z₀ _)))
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (boxModel_nonneg X z₀ _)])
  have hros := shifted_rosser_upper_of_rough_set env (D_max := U * U) (by nlinarith [env.hz₁_100, env.hz₁_le_U])
    env.hU2_le_D env.hP0_le_DU2 env.hs_corner C_set
    (fun d hd => let h := hC_props d hd; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
  have hharm : (∑ d ∈ C_set, (rho d : ℝ) / (d : ℝ)) ≤ (30 * δ) ^ 2 := by
    set Q := (Finset.Icc (z₃ / U) U).filter Nat.Prime
    have hsub : C_set ⊆ (((Q ×ˢ Q).filter (fun qp => qp.2 < qp.1)).image (fun qp => qp.1 * qp.2)) := by
      intro d hd
      rcases (hC_props d hd).2.2.2.2.2.2 with ⟨q, hq, p, hp, hlt, rfl⟩
      exact Finset.mem_image.mpr ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, hlt⟩, rfl⟩
    have hle_img : (∑ d ∈ C_set, (rho d : ℝ) / (d : ℝ)) ≤
        ∑ qp ∈ (Q ×ˢ Q).filter (fun qp => qp.2 < qp.1), (rho (qp.1 * qp.2) : ℝ) / ((qp.1 * qp.2 : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      exact Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    have h3U_le_z3 : 3 * U ≤ z₃ := by
      have h1 : 9 * U ^ 2 ≤ U ^ 3 := by
        calc 9 * U ^ 2 ≤ U * U ^ 2 := Nat.mul_le_mul_right (U ^ 2) (by omega)
          _ = U ^ 3 := by ring
      have h2 : (3 * U) ^ 2 ≤ z₃ ^ 2 := by
        calc (3 * U) ^ 2 = 9 * U ^ 2 := by ring
          _ ≤ U ^ 3 := h1
          _ ≤ z₃ ^ 2 := env.hU3_le_z3_2
      exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp h2
    have h3_le_div : 3 ≤ z₃ / U := (Nat.le_div_iff_mul_le (by omega)).mpr h3U_le_z3
    have hterm_eq : ∀ qp ∈ (Q ×ˢ Q).filter (fun qp => qp.2 < qp.1),
        (rho (qp.1 * qp.2) : ℝ) / ((qp.1 * qp.2 : ℕ) : ℝ) =
          ((rho qp.1 : ℝ) / (qp.1 : ℝ)) * ((rho qp.2 : ℝ) / (qp.2 : ℝ)) := by
      intro qp hqp
      rcases Finset.mem_filter.mp hqp with ⟨hpr, hlt⟩
      rcases Finset.mem_product.mp hpr with ⟨hq, hp⟩
      have hq_pr := (Finset.mem_filter.mp hq).2
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hq_odd : Odd qp.1 := hq_pr.odd_of_ne_two (by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega)
      have hp_odd : Odd qp.2 := hp_pr.odd_of_ne_two (by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega)
      have hcop : Nat.Coprime qp.1 qp.2 := (Nat.coprime_primes hq_pr hp_pr).mpr (by omega)
      rw [rho_mul_of_coprime_odd_sqf hq_odd hq_pr.squarefree hp_odd hp_pr.squarefree hcop]
      push_cast; ring
    calc (∑ d ∈ C_set, (rho d : ℝ) / (d : ℝ))
        ≤ ∑ qp ∈ (Q ×ˢ Q).filter (fun qp => qp.2 < qp.1),
            ((rho qp.1 : ℝ) / (qp.1 : ℝ)) * ((rho qp.2 : ℝ) / (qp.2 : ℝ)) :=
          hle_img.trans_eq (Finset.sum_congr rfl hterm_eq)
      _ ≤ ∑ qp ∈ Q ×ˢ Q, ((rho qp.1 : ℝ) / (qp.1 : ℝ)) * ((rho qp.2 : ℝ) / (qp.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (∑ p ∈ Q, (rho p : ℝ) / (p : ℝ)) ^ 2 := by rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      _ ≤ (30 * δ) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) env.hcorner_harm 2
  have hmain_le : 4 * sieveProd z₁ * (∑ d ∈ C_set, (rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ ≤
      ((1 : ℝ) / 5000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
    have h1 : 4 * sieveProd z₁ * (∑ d ∈ C_set, (rho d : ℝ) / (d : ℝ)) ≤
        4 * (300 * sieveProd (Nat.sqrt X + 1)) * (30 * δ) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left env.hsieve_z1_le (by norm_num)) hharm
        (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sieveProd_pos _).le))
    have hδ2 : (30 * δ) ^ 2 ≤ (9 : ℝ) / 100000000 := by
      have : 30 * δ ≤ 3 / 10000 := by linarith [env.hδ_le]
      nlinarith [env.hδ_pos]
    have h2 : 4 * (300 * sieveProd (Nat.sqrt X + 1)) * (30 * δ) ^ 2 ≤
        ((1 : ℝ) / 5000) * sieveProd (Nat.sqrt X + 1) := by
      nlinarith [sieveProd_pos (Nat.sqrt X + 1)]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (boxRoughMainTerm_nonneg X z₀)
  linarith [hstep1, hros, hmain_le]

private lemma typeII_depth0_decoupled_cell {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁) (j : ℕ) :
    let B_hi := min (z₃ - 1) (geomPt11 U (j + 1) - 1)
    let cell := (Finset.Icc (geomPt11 U j) B_hi).filter Nat.Prime
    |∑ p ∈ cell, ∑ m ∈ siftSet (X / p) (B_hi + 1),
      ((boxRoughCount X z₀ (p * m) : ℝ) - boxModel X z₀ (p * m))| ≤
      (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6 := by
  dsimp only
  set B_hi := min (z₃ - 1) (geomPt11 U (j + 1) - 1)
  set cell := (Finset.Icc (geomPt11 U j) B_hi).filter Nat.Prime
  let Δ : ℕ → ℝ := fun n => (boxRoughCount X z₀ n : ℝ) - boxModel X z₀ n
  have hU100 : 100 ≤ U := env.hz₁_100.trans env.hz₁_le_U
  have hU_le_gp : U ≤ geomPt11 U j := by
    simpa [geomPt11_zero] using geomPt11_mono (a := U) (Nat.zero_le j)
  by_cases hne : cell.Nonempty
  · set M := geomPt11 U j
    have hM_ge_U : U ≤ M := hU_le_gp
    have hM_le_z3 : M ≤ z₃ := by
      rcases hne with ⟨p₀, hp₀⟩
      have hp0I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀).1
      exact hp0I.1.trans (hp0I.2.trans ((min_le_left _ _).trans (Nat.sub_le z₃ 1)))
    have hB_ge_M : M ≤ B_hi := by
      rcases hne with ⟨p₀, hp₀⟩
      have hp0I := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀).1
      exact hp0I.1.trans hp0I.2
    have hB_le_2M : B_hi ≤ 2 * M := by
      have h1 : B_hi ≤ geomPt11 U (j + 1) - 1 := min_le_right _ _
      have h2 := geomPt11_step_le (a := U) (k := j) hU100
      omega
    let α : ℕ → ℝ := fun d => if d ∈ (Finset.Icc M B_hi).filter Nat.Prime then 1 else 0
    let β : ℕ → ℝ := fun m => if m ∈ siftSet X (B_hi + 1) then 1 else 0
    have hα_spec : TypeIIAlphaSpec X M α := Or.inl ⟨M, B_hi, le_rfl, hB_ge_M, hB_le_2M, fun _ => rfl⟩
    have hβ_bd : ∀ r, |β r| ≤ 1 := fun r => by dsimp only [β]; split_ifs <;> norm_num
    have hβ_rough : ∀ r, β r ≠ 0 → ∀ p, Nat.Prime p → p < z₁ → ¬ p ∣ r := by
      intro r hr p hp hpz
      have hrm : r ∈ siftSet X (B_hi + 1) := by
        by_contra hnot; exact hr (by dsimp only [β]; exact ite_eq_right hnot)
      have hz1_le_B : z₁ ≤ B_hi + 1 := by
        have := env.hz₁_le_U.trans hM_ge_U; omega
      exact (Finset.mem_filter.mp hrm).2 p hp (lt_of_lt_of_le hpz hz1_le_B)
    have hsum_eq : (∑ p ∈ cell, ∑ m ∈ siftSet (X / p) (B_hi + 1), Δ (p * m)) =
        ∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
          if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * Δ (d * m) else 0 := by
      have h1 : (∑ d ∈ Finset.Icc M (2 * M), ∑ m ∈ Finset.Icc 1 (X / M),
            if 2 ≤ d * m ∧ d * m ≤ X then α d * β m * Δ (d * m) else 0) =
          ∑ d ∈ cell, ∑ m ∈ Finset.Icc 1 (X / M),
            if 2 ≤ d * m ∧ d * m ≤ X then β m * Δ (d * m) else 0 := by
        have hsub_c : cell ⊆ Finset.Icc M (2 * M) := fun p hp => by
          have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨hpI.1, hpI.2.trans hB_le_2M⟩
        rw [← Finset.sum_subset hsub_c]
        · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun m _ => ?_
          have hα1 : α p = 1 := by dsimp only [α]; exact ite_eq_left hp
          rw [hα1, one_mul]
        · intro d _ hdnot
          refine Finset.sum_eq_zero fun m _ => ?_
          have hα0 : α d = 0 := by dsimp only [α]; exact ite_eq_right hdnot
          rw [hα0, zero_mul, zero_mul, ite_self]
      rw [h1]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      have hsub_m : siftSet (X / p) (B_hi + 1) ⊆ Finset.Icc 1 (X / M) := fun m hm => by
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        exact Finset.mem_Icc.mpr ⟨by omega, hmI.2.trans (Nat.div_le_div_left hpI.1 (by omega))⟩
      symm
      rw [← Finset.sum_subset hsub_m]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        have hpm_le : p * m ≤ X := by
          have := (Nat.le_div_iff_mul_le hp_pos).mp hmI.2; linarith
        have hpm_ge : 2 ≤ p * m := by nlinarith [hpI.1, hmI.1]
        have hβ1 : β m = 1 := by
          dsimp only [β]
          have hmX : m ∈ siftSet X (B_hi + 1) := by
            unfold siftSet at hm ⊢
            rcases Finset.mem_filter.mp hm with ⟨_, hmr⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmI.1, hmI.2.trans (Nat.div_le_self X p)⟩, hmr⟩
          exact ite_eq_left hmX
        rw [ite_eq_left ⟨hpm_ge, hpm_le⟩, hβ1, one_mul]
      · intro m _ hmnot
        by_cases hcond : 2 ≤ p * m ∧ p * m ≤ X
        · rw [ite_eq_left hcond]
          have hβ0 : β m = 0 := by
            dsimp only [β]; refine ite_eq_right fun hmX => hmnot ?_
            unfold siftSet at hmX ⊢
            rcases Finset.mem_filter.mp hmX with ⟨hmXI, hmr⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmXI).1, ?_⟩, hmr⟩
            exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith [hcond.2])
          rw [hβ0, zero_mul]
        · exact ite_eq_right hcond
    rw [hsum_eq]
    exact env.hTypeII M α β hM_ge_U hM_le_z3 hα_spec hβ_bd hβ_rough
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]; positivity

private lemma typeII_depth0_diag_per_cell {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁) (j : ℕ) :
    let cell := (Finset.Icc (geomPt11 U j) (min (z₃ - 1) (geomPt11 U (j + 1) - 1))).filter Nat.Prime
    let P3 := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
    let fA : ℕ → ℝ := fun n => (boxRoughCount X z₀ n : ℝ)
    let fB : ℕ → ℝ := boxModel X z₀
    |∑ p ∈ cell, ∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell, q ∣ m), (fA (p * m) - fB (p * m))| ≤
      (∑ p ∈ cell.filter (fun p => p ≤ P3),
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n) +
      (∑ p ∈ cell.filter (fun p => p ≤ P3),
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n) +
      ∑ d ∈ (((cell ×ˢ cell).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2)),
        ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m)) := by
  dsimp only
  set cell := (Finset.Icc (geomPt11 U j) (min (z₃ - 1) (geomPt11 U (j + 1) - 1))).filter Nat.Prime
  set P3 := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
  let fA : ℕ → ℝ := fun n => (boxRoughCount X z₀ n : ℝ)
  let fB : ℕ → ℝ := boxModel X z₀
  let Δ : ℕ → ℝ := fun n => fA n - fB n
  have hAB_nn : ∀ n, 0 ≤ fA n + fB n := fun n => add_nonneg (Nat.cast_nonneg _) (boxModel_nonneg X z₀ n)
  have hU_le_gp : U ≤ geomPt11 U j := by
    simpa [geomPt11_zero] using geomPt11_mono (a := U) (Nat.zero_le j)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_p : ∀ p ∈ cell,
      |∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell, q ∣ m), Δ (p * m)| ≤
      (if p ≤ P3 then
        (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n) +
        (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n) +
        ∑ q ∈ cell.filter (fun q => p < q), ∑ m ∈ siftSet (X / (p * q)) z₁, (fA (p * q * m) + fB (p * q * m))
      else 0) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hp_ge_U : U ≤ p := hU_le_gp.trans hpI.1
    have hp_le_z3 : p ≤ z₃ := hpI.2.trans ((min_le_left _ _).trans (Nat.sub_le z₃ 1))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hzero_if : ∀ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell, q ∣ m),
        Δ (p * m) ≠ 0 → p ≤ P3 ∧ (p ∣ m ∨ ∃ q ∈ cell.filter (fun q => p < q), q ∣ m ∧ 2 ≤ m / q) := by
      intro m hm hne
      rcases Finset.mem_filter.mp hm with ⟨hmS, q, hq_cell, hqm⟩
      have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1
      have hmr := (Finset.mem_filter.mp hmS).2
      have hq_pr := (Finset.mem_filter.mp hq_cell).2
      have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq_cell).1
      have hq_le_z3 : q ≤ z₃ := hqI.2.trans ((min_le_left _ _).trans (Nat.sub_le z₃ 1))
      have hq_ge_p : p ≤ q := by
        by_contra hlt; push Not at hlt; exact hmr q hq_pr hlt hqm
      have hpm_ge_P1 : (boxP1 X) ^ 4 ≤ p * m := by
        by_contra hlt; push Not at hlt
        apply hne; dsimp only [Δ, fA, fB]
        rw [boxRoughCount_eq_zero_of_lt_boxP1_pow4 hlt, boxModel_eq_zero_of_lt_boxP1_pow4 hlt]; simp
      have hmq_ge2 : 2 ≤ m / q := by
        by_contra hlt; push Not at hlt
        have hmq1 : m / q = 1 := by
          have hpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq_pr.pos
          omega
        have hmeq : m = q := by rw [← Nat.mul_div_cancel' hqm, hmq1, mul_one]
        rw [hmeq] at hpm_ge_P1
        have : p * q ≤ z₃ ^ 2 := by rw [sq]; exact Nat.mul_le_mul hp_le_z3 hq_le_z3
        nlinarith [env.hz3_sq_lt_P1_4]
      have hmq_ge_p : p ≤ m / q := by
        set r := (m / q).minFac
        have hr_pr : Nat.Prime r := Nat.minFac_prime (by omega)
        have hr_dvd : r ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hqm)
        have hr_ge : p ≤ r := by by_contra hlt; push Not at hlt; exact hmr r hr_pr hlt hr_dvd
        exact hr_ge.trans (Nat.minFac_le (by omega))
      have hp3 : p ^ 3 ≤ X := by
        have hpm_le : p * m ≤ X := by
          have := (Nat.le_div_iff_mul_le hpr.pos).mp hmI.2; linarith
        have hm_ge : p * p ≤ m := by
          rw [← Nat.mul_div_cancel' hqm]
          exact Nat.mul_le_mul hq_ge_p hmq_ge_p
        calc p ^ 3 = p * (p * p) := by ring
          _ ≤ p * m := Nat.mul_le_mul_left p hm_ge
          _ ≤ X := hpm_le
      refine ⟨env.hX13_sq p hp3, ?_⟩
      rcases eq_or_lt_of_le hq_ge_p with rfl | hlt
      · exact Or.inl hqm
      · exact Or.inr ⟨q, Finset.mem_filter.mpr ⟨hq_cell, hlt⟩, hqm, hmq_ge2⟩
    by_cases hp3 : p ≤ P3
    · rw [ite_eq_left hp3]
      set Mset := (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell, q ∣ m)
      have hsplit_m : (∑ m ∈ Mset, |Δ (p * m)|) ≤
          (∑ m ∈ Mset.filter (fun m => p ∣ m), (fA (p * m) + fB (p * m))) +
          ∑ q ∈ cell.filter (fun q => p < q),
            ∑ m ∈ Mset.filter (fun m => q ∣ m ∧ 2 ≤ m / q), (fA (p * m) + fB (p * m)) := by
        have h1 : ∀ m ∈ Mset, |Δ (p * m)| ≤
            (if p ∣ m then fA (p * m) + fB (p * m) else 0) +
            ∑ q ∈ cell.filter (fun q => p < q),
              if q ∣ m ∧ 2 ≤ m / q then fA (p * m) + fB (p * m) else 0 := by
          intro m hm
          by_cases h0 : Δ (p * m) = 0
          · rw [h0, abs_zero]
            exact add_nonneg (by split_ifs; exact hAB_nn _; exact le_rfl)
              (Finset.sum_nonneg fun _ _ => by split_ifs; exact hAB_nn _; exact le_rfl)
          · have habs : |Δ (p * m)| ≤ fA (p * m) + fB (p * m) :=
              (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (boxModel_nonneg X z₀ _)])
            rcases (hzero_if m hm h0).2 with hpm | ⟨q, hq, hqm, hmq2⟩
            · rw [ite_eq_left hpm]
              exact habs.trans (le_add_of_nonneg_right
                (Finset.sum_nonneg fun _ _ => by split_ifs; exact hAB_nn _; exact le_rfl))
            · have hge : fA (p * m) + fB (p * m) ≤ ∑ q' ∈ cell.filter (fun q => p < q),
                  if q' ∣ m ∧ 2 ≤ m / q' then fA (p * m) + fB (p * m) else 0 := by
                calc fA (p * m) + fB (p * m)
                    = if q ∣ m ∧ 2 ≤ m / q then fA (p * m) + fB (p * m) else 0 := (ite_eq_left ⟨hqm, hmq2⟩).symm
                  _ ≤ ∑ q' ∈ cell.filter (fun q => p < q),
                        if q' ∣ m ∧ 2 ≤ m / q' then fA (p * m) + fB (p * m) else 0 :=
                    Finset.single_le_sum (f := fun q' => if q' ∣ m ∧ 2 ≤ m / q' then fA (p * m) + fB (p * m) else 0)
                      (fun _ _ => by split_ifs; exact hAB_nn _; exact le_rfl) hq
              exact habs.trans (hge.trans (le_add_of_nonneg_left (by split_ifs; exact hAB_nn _; exact le_rfl)))
        calc _ ≤ ∑ m ∈ Mset, ((if p ∣ m then fA (p * m) + fB (p * m) else 0) +
                ∑ q ∈ cell.filter (fun q => p < q),
                  if q ∣ m ∧ 2 ≤ m / q then fA (p * m) + fB (p * m) else 0) := Finset.sum_le_sum h1
          _ = (∑ m ∈ Mset.filter (fun m => p ∣ m), (fA (p * m) + fB (p * m))) +
              ∑ q ∈ cell.filter (fun q => p < q),
                ∑ m ∈ Mset.filter (fun m => q ∣ m ∧ 2 ≤ m / q), (fA (p * m) + fB (p * m)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_filter]
      refine hsplit_m.trans ?_
      have hsq_le : (∑ m ∈ Mset.filter (fun m => p ∣ m), (fA (p * m) + fB (p * m))) ≤
          (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n) +
          (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n) := by
        rw [Finset.sum_add_distrib]
        have hinj : Set.InjOn (fun m => p * m) (↑(Mset.filter (fun m => p ∣ m)) : Set ℕ) :=
          fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpr.pos h
        have hsubA : (Mset.filter (fun m => p ∣ m)).image (fun m => p * m) ⊆
            (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n) := by
          intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          rcases Finset.mem_filter.mp hm with ⟨hmM, hpm⟩
          have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmM).1).1
          have hle : p * m ≤ X := (Nat.le_div_iff_mul_le hpr.pos).mp hmI.2 |> fun h => by linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hpr.two_le, hmI.1], hle⟩,
            by rw [sq]; exact mul_dvd_mul_left p hpm⟩
        have hsubB : (Mset.filter (fun m => p ∣ m)).image (fun m => p * m) ⊆
            (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n) := by
          intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          have hA := Finset.mem_filter.mp (hsubA (Finset.mem_image.mpr ⟨m, hm, rfl⟩))
          have hmr := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2
          refine Finset.mem_filter.mpr ⟨hA.1, hA.2, fun q hq hqz hqpm => ?_⟩
          rcases hq.dvd_mul.mp hqpm with hqp | hqm
          · have : q = p := (hpr.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
            have := env.hz₁_le_U.trans hp_ge_U; omega
          · exact hmr q hq (lt_of_lt_of_le hqz (env.hz₁_le_U.trans hp_ge_U)) hqm
        exact add_le_add
          ((Finset.sum_image hinj).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsubA fun _ _ _ => Nat.cast_nonneg _))
          ((Finset.sum_image hinj).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsubB fun _ _ _ => boxModel_nonneg X z₀ _))
      have hq_le : (∑ q ∈ cell.filter (fun q => p < q),
            ∑ m ∈ Mset.filter (fun m => q ∣ m ∧ 2 ≤ m / q), (fA (p * m) + fB (p * m))) ≤
          ∑ q ∈ cell.filter (fun q => p < q),
            ∑ m ∈ siftSet (X / (p * q)) z₁, (fA (p * q * m) + fB (p * q * m)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hinj : Set.InjOn (fun m => m / q) (↑(Mset.filter (fun m => q ∣ m ∧ 2 ≤ m / q)) : Set ℕ) := by
          intro m₁ h1 m₂ h2 heq
          dsimp only at heq
          have hd1 := (Finset.mem_filter.mp h1).2.1
          have hd2 := (Finset.mem_filter.mp h2).2.1
          calc m₁ = q * (m₁ / q) := (Nat.mul_div_cancel' hd1).symm
            _ = q * (m₂ / q) := by rw [heq]
            _ = m₂ := Nat.mul_div_cancel' hd2
        have hsub_s : (Mset.filter (fun m => q ∣ m ∧ 2 ≤ m / q)).image (fun m => m / q) ⊆
            siftSet (X / (p * q)) z₁ := by
          intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          rcases Finset.mem_filter.mp hm with ⟨hmM, hqm, hmq2⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hmM).1 with ⟨hmI, hmr⟩
          have hle : m / q ≤ X / (p * q) := by
            rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmq2, hle⟩, fun r hr hrz hrk =>
            hmr r hr (lt_of_lt_of_le hrz (env.hz₁_le_U.trans hp_ge_U)) (dvd_trans hrk (Nat.div_dvd_of_dvd hqm))⟩
        have heq_f : (∑ m ∈ Mset.filter (fun m => q ∣ m ∧ 2 ≤ m / q), (fA (p * m) + fB (p * m))) =
            ∑ k ∈ (Mset.filter (fun m => q ∣ m ∧ 2 ≤ m / q)).image (fun m => m / q),
              (fA (p * q * k) + fB (p * q * k)) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hqm := (Finset.mem_filter.mp hm).2.1
          rw [mul_assoc, Nat.mul_div_cancel' hqm]
        rw [heq_f]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ => hAB_nn _
      linarith
    · rw [ite_eq_right hp3]
      suffices h0 : (∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell, q ∣ m), |Δ (p * m)|) = 0 by linarith
      refine Finset.sum_eq_zero fun m hm => ?_
      by_contra hne
      have hΔne : Δ (p * m) ≠ 0 := fun h => hne (by rw [h, abs_zero])
      exact hp3 (hzero_if m hm hΔne).1
  refine (Finset.sum_le_sum hterm_p).trans ?_
  rw [← Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hcol_le : (∑ p ∈ cell.filter (fun p => p ≤ P3),
        ∑ q ∈ cell.filter (fun q => p < q),
          ∑ m ∈ siftSet (X / (p * q)) z₁, (fA (p * q * m) + fB (p * q * m))) ≤
      ∑ d ∈ (((cell ×ˢ cell).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2)),
        ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m)) := by
    have hsig : (∑ p ∈ cell.filter (fun p => p ≤ P3),
          ∑ q ∈ cell.filter (fun q => p < q),
            ∑ m ∈ siftSet (X / (p * q)) z₁, (fA (p * q * m) + fB (p * q * m))) =
        ∑ pq ∈ (cell ×ˢ cell).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3),
          ∑ m ∈ siftSet (X / (pq.1 * pq.2)) z₁, (fA (pq.1 * pq.2 * m) + fB (pq.1 * pq.2 * m)) := by
      symm
      rw [Finset.sum_filter, Finset.sum_product]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp3 : p ≤ P3
      · rw [ite_eq_left hp3, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => by simp [hp3]
      · rw [ite_eq_right hp3]; symm
        exact Finset.sum_eq_zero fun q _ => by simp [hp3]
    rw [hsig]
    have hinj : Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2)
        (↑((cell ×ˢ cell).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)) : Set (ℕ × ℕ)) := by
      intro pq₁ h1 pq₂ h2 heq
      dsimp only at heq
      rcases Finset.mem_filter.mp h1 with ⟨hp1, hlt1, _⟩
      rcases Finset.mem_filter.mp h2 with ⟨hp2, hlt2, _⟩
      have hp1p := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have hq1p := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).2).2
      have hp2p := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      have hq2p := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).2).2
      have hdvd : pq₁.1 ∣ pq₂.1 * pq₂.2 := ⟨pq₁.2, by linarith⟩
      rcases hp1p.dvd_mul.mp hdvd with h | h
      · have hf : pq₁.1 = pq₂.1 := (hp2p.eq_one_or_self_of_dvd _ h).resolve_left hp1p.ne_one
        have hs : pq₁.2 = pq₂.2 := Nat.eq_of_mul_eq_mul_left hp1p.pos (by rw [heq, hf])
        exact Prod.ext hf hs
      · have hf : pq₁.1 = pq₂.2 := (hq2p.eq_one_or_self_of_dvd _ h).resolve_left hp1p.ne_one
        have hs : pq₁.2 = pq₂.1 := Nat.eq_of_mul_eq_mul_left hp1p.pos (by rw [← hf] at heq; linarith)
        omega
    rw [Finset.sum_image hinj]
  linarith

/-- Decoupling a single depth `r = 0` (`buchstabTypeII z₁ U z₃ 0 = primes in [U, z₃]`) into
`O(log X)` Case P Type II boxes plus diagonal collisions (`p * q ≤ 2 X^(2/3)`) and `p^2 ∣ n`. -/
lemma typeII_depth0_decouple_bound {X z₀ z₁ U z₃ D y₀ : ℕ} {C_mert δ c₁ : ℝ}
    (env : SieveEnv X z₀ z₁ U z₃ D y₀ C_mert δ c₁) :
    let K := 8 * (Nat.log 2 (X + 1) + 1)
    |∑ d ∈ buchstabTypeII z₁ U z₃ 0, ∑ m ∈ siftSet (X / d) d.minFac,
      ((boxRoughCount X z₀ (d * m) : ℝ) - boxModel X z₀ (d * m))| ≤
      (K : ℝ) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) +
      ((1 : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ +
      ((800000000 : ℝ) / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ +
      101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 := by
  dsimp only
  have hX100 := env.hX100
  have hz₁100 := env.hz₁_100
  have hz₁U := env.hz₁_le_U
  have hUz₃ := env.hU_le_z₃
  set K := 8 * (Nat.log 2 (X + 1) + 1)
  let fA : ℕ → ℝ := fun n => (boxRoughCount X z₀ n : ℝ)
  let fB : ℕ → ℝ := boxModel X z₀
  let Δ : ℕ → ℝ := fun n => fA n - fB n
  have hAB_nn : ∀ n, 0 ≤ fA n + fB n := fun n => add_nonneg (Nat.cast_nonneg _) (boxModel_nonneg X z₀ n)
  have hT0_eq : buchstabTypeII z₁ U z₃ 0 = (Finset.Icc U (z₃ - 1)).filter Nat.Prime := by
    ext n; simp only [buchstabTypeII, buchstabActive, buchstabThr, Finset.mem_biUnion,
      Finset.mem_singleton, exists_eq_left, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      ↓reduceIte, one_mul]
    constructor
    · rintro ⟨p, ⟨⟨⟨_, hp2⟩, hpr⟩, hU, _⟩, rfl⟩; exact ⟨⟨hU, hp2⟩, hpr⟩
    · rintro ⟨⟨hU, hp2⟩, hpr⟩
      exact ⟨n, ⟨⟨⟨env.hz₁_le_U.trans hU, hp2⟩, hpr⟩, hU, hp2.trans (Nat.sub_le z₃ 1)⟩, rfl⟩
  have hU100 : 100 ≤ U := env.hz₁_100.trans env.hz₁_le_U
  have hU_le_gp : ∀ j, U ≤ geomPt11 U j := fun j => by
    simpa [geomPt11_zero] using geomPt11_mono (a := U) (Nat.zero_le j)
  have hz3_lt_K : z₃ - 1 < geomPt11 U K := by
    have hz3X : z₃ - 1 ≤ X := le_trans (Nat.sub_le z₃ 1) (env.hz₃_le_sqrt.trans (Nat.sqrt_le_self X))
    exact lt_of_le_of_lt hz3X (geomPt11_exceeds hU100)
  -- Partition `buchstabTypeII 0` into `K` geometric cells `[A_j, B_j]`
  let cell : ℕ → Finset ℕ := fun j =>
    (Finset.Icc (geomPt11 U j) (min (z₃ - 1) (geomPt11 U (j + 1) - 1))).filter Nat.Prime
  have hpart : buchstabTypeII z₁ U z₃ 0 = (Finset.range K).biUnion cell := by
    rw [hT0_eq]; ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc, cell]
    constructor
    · rintro ⟨⟨hpU, hpz⟩, hpr⟩
      obtain ⟨j, ⟨hjK, hlo, hhi⟩, _⟩ := geomPt11_unique_cell hU100 hz3_lt_K hpU hpz
      exact ⟨j, hjK, ⟨hlo, le_min hpz (by omega)⟩, hpr⟩
    · rintro ⟨j, _, ⟨hlo, hhi⟩, hpr⟩
      exact ⟨⟨(hU_le_gp j).trans hlo, hhi.trans (min_le_left _ _)⟩, hpr⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) cell := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
    have h1I := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
    have h2I := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : geomPt11 U (j₁ + 1) ≤ geomPt11 U j₂ := geomPt11_mono (by omega)
      have := h1I.2.trans (min_le_right _ _)
      have hpos := geomPt11_lt_succ (k := j₁) hU100
      omega
    · have hle : geomPt11 U (j₂ + 1) ≤ geomPt11 U j₁ := geomPt11_mono (by omega)
      have := h2I.2.trans (min_le_right _ _)
      have hpos := geomPt11_lt_succ (k := j₂) hU100
      omega
  -- For each cell `j`, split `siftSet (X/p) p` into `siftSet (X/p) (B_j + 1)` (decoupled) and diagonal `q ∈ [A_j, B_j]`
  let B_hi : ℕ → ℕ := fun j => min (z₃ - 1) (geomPt11 U (j + 1) - 1)
  have hcell_split : ∀ j ∈ Finset.range K,
      (∑ p ∈ cell j, ∑ m ∈ siftSet (X / p) p.minFac, Δ (p * m)) =
      (∑ p ∈ cell j, ∑ m ∈ siftSet (X / p) (B_hi j + 1), Δ (p * m)) +
      (∑ p ∈ cell j, ∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell j, q ∣ m), Δ (p * m)) := by
    intro j _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    rw [hpr.minFac_eq]
    have hsub : siftSet (X / p) (B_hi j + 1) = (siftSet (X / p) p).filter (fun m => ¬ ∃ q ∈ cell j, q ∣ m) := by
      have hp_lo : geomPt11 U j ≤ p := hpI.1
      have hp_hi : p ≤ B_hi j := hpI.2
      ext m; simp only [siftSet, Finset.mem_filter, cell, Finset.mem_Icc, B_hi] at hp_hi ⊢
      constructor
      · rintro ⟨hmI, hmr⟩
        refine ⟨⟨hmI, fun q hq hqp => hmr q hq (by omega)⟩, ?_⟩
        rintro ⟨q, ⟨⟨_, hqB⟩, hqpr⟩, hqm⟩
        exact hmr q hqpr (by omega) hqm
      · rintro ⟨⟨hmI, hmr⟩, hno⟩
        refine ⟨hmI, fun q hq hqB hqm => ?_⟩
        by_cases hqp : q < p
        · exact hmr q hq hqp hqm
        · exact hno ⟨q, ⟨⟨by omega, by omega⟩, hq⟩, hqm⟩
    rw [hsub, Finset.sum_filter_not_add_sum_filter]
  -- Bound the decoupled part per cell by `TypeIIBoxCancellationProp` (Case P)
  have hdec_cell : ∀ j ∈ Finset.range K,
      |∑ p ∈ cell j, ∑ m ∈ siftSet (X / p) (B_hi j + 1), Δ (p * m)| ≤
        (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6 :=
    fun j _ => typeII_depth0_decoupled_cell env j
  -- Bound the diagonal collisions across all cells `j < K`: split `q = p` (`p^2 ∣ n`) vs `q ≠ p` (`p * q ≤ 2 X^(2/3)`)
  set P3 := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
  set D_col : Finset ℕ := (Finset.range K).biUnion fun j =>
    (((cell j ×ˢ cell j).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2))
  have hdiag_le : (∑ j ∈ Finset.range K,
        |∑ p ∈ cell j, ∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell j, q ∣ m), Δ (p * m)|) ≤
      (∑ p ∈ (Finset.Icc z₁ P3).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n) +
      (∑ p ∈ (Finset.Icc z₁ P3).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n) +
      ∑ d ∈ D_col, ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m)) := by
    have hper_j : ∀ j ∈ Finset.range K,
        |∑ p ∈ cell j, ∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell j, q ∣ m), Δ (p * m)| ≤
        (∑ p ∈ (cell j).filter (fun p => p ≤ P3),
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n) +
        (∑ p ∈ (cell j).filter (fun p => p ≤ P3),
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n) +
        ∑ d ∈ (((cell j ×ˢ cell j).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2)),
          ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m)) :=
      fun j _ => typeII_depth0_diag_per_cell env j
    refine (Finset.sum_le_sum hper_j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdisj_f : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun j => (cell j).filter (fun p => p ≤ P3)) :=
      fun j₁ h1 j₂ h2 hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj h1 h2 hne)
    have hsub_P3 : (Finset.range K).biUnion (fun j => (cell j).filter (fun p => p ≤ P3)) ⊆
        (Finset.Icc z₁ P3).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
      rcases Finset.mem_filter.mp hpj with ⟨hpc, hpP3⟩
      rcases Finset.mem_filter.mp hpc with ⟨hpI, hpr⟩
      have hU_le : U ≤ p := (hU_le_gp j).trans (Finset.mem_Icc.mp hpI).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨env.hz₁_le_U.trans hU_le, hpP3⟩, hpr⟩
    have hA_le : (∑ j ∈ Finset.range K, ∑ p ∈ (cell j).filter (fun p => p ≤ P3),
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n) ≤
        ∑ p ∈ (Finset.Icc z₁ P3).filter Nat.Prime,
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n := by
      rw [← Finset.sum_biUnion hdisj_f]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_P3 fun _ _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hB_le : (∑ j ∈ Finset.range K, ∑ p ∈ (cell j).filter (fun p => p ≤ P3),
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n) ≤
        ∑ p ∈ (Finset.Icc z₁ P3).filter Nat.Prime,
          ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n := by
      rw [← Finset.sum_biUnion hdisj_f]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_P3 fun _ _ _ => Finset.sum_nonneg fun _ _ => boxModel_nonneg X z₀ _
    have hD_disj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
        (fun j => ((cell j ×ˢ cell j).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2)) := by
      intro j₁ h1 j₂ h2 hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro d hd1 hd2
      rcases Finset.mem_image.mp hd1 with ⟨pq1, hpq1, rfl⟩
      rcases Finset.mem_image.mp hd2 with ⟨pq2, hpq2, heq⟩
      have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).1).2
      have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).2).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).1).2
      have hq2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).2).2
      have hdvd : pq1.1 ∣ pq2.1 * pq2.2 := ⟨pq1.2, by linarith⟩
      rcases hp1.dvd_mul.mp hdvd with h | h
      · have he : pq1.1 = pq2.1 := (hp2.eq_one_or_self_of_dvd _ h).resolve_left hp1.ne_one
        exact Finset.disjoint_left.mp (hdisj h1 h2 hne) (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).1
          (he ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).1)
      · have he : pq1.1 = pq2.2 := (hq2.eq_one_or_self_of_dvd _ h).resolve_left hp1.ne_one
        exact Finset.disjoint_left.mp (hdisj h1 h2 hne) (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).1
          (he ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).2)
    have hD_eq : (∑ j ∈ Finset.range K,
          ∑ d ∈ (((cell j ×ˢ cell j).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2)),
            ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m))) =
        ∑ d ∈ D_col, ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m)) :=
      (Finset.sum_biUnion hD_disj).symm
    linarith
  -- Bound `D_col` via `shifted_rosser_upper_of_rough_set` at `D_max = 2 * floor(X^(2/3)) + 2`
  set D_max1 := 2 * Nat.floor ((X : ℝ) ^ ((2 : ℝ) / 3)) + 2
  have hDcol_props : ∀ d ∈ D_col, 1 ≤ d ∧ d ≤ D_max1 ∧ Odd d ∧ Squarefree d ∧
      (∀ q, Nat.Prime q → q ∣ d → z₁ ≤ q) ∧ (d = 1 ∨ d < (boxP1 X) ^ 4) := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨j, _, hd_img⟩
    rcases Finset.mem_image.mp hd_img with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_filter.mp hpq with ⟨hpqP, hlt, hp3⟩
    rcases Finset.mem_product.mp hpqP with ⟨hp, hq⟩
    have hp_pr := (Finset.mem_filter.mp hp).2
    have hq_pr := (Finset.mem_filter.mp hq).2
    have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq_le_step : q ≤ 12 * P3 / 10 := by
      have h1 : q ≤ geomPt11 U (j + 1) - 1 := hqI.2.trans (min_le_right _ _)
      have h2 := geomPt11_step_le (a := U) (k := j) hU100
      have h3 : geomPt11 U j ≤ P3 := hpI.1.trans hp3
      have h4 : 12 * geomPt11 U j / 10 ≤ 12 * P3 / 10 := Nat.div_le_div_right (Nat.mul_le_mul_left 12 h3)
      omega
    have hpq_le : p * q ≤ D_max1 := by
      calc p * q ≤ P3 * (12 * P3 / 10) := Nat.mul_le_mul hp3 hq_le_step
        _ = (12 * P3 / 10) * P3 := mul_comm _ _
        _ ≤ D_max1 := env.hX13_prod
    have hp_ge_z1 : z₁ ≤ p := env.hz₁_le_U.trans ((hU_le_gp j).trans hpI.1)
    have hq_ge_z1 : z₁ ≤ q := hp_ge_z1.trans hlt.le
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr (by omega)
    have hpq_lt_P1 : p * q < (boxP1 X) ^ 4 := by
      have hpz : p ≤ z₃ := hpI.2.trans ((min_le_left _ _).trans (Nat.sub_le z₃ 1))
      have hqz : q ≤ z₃ := hqI.2.trans ((min_le_left _ _).trans (Nat.sub_le z₃ 1))
      have : p * q ≤ z₃ ^ 2 := by rw [sq]; exact Nat.mul_le_mul hpz hqz
      nlinarith [env.hz3_sq_lt_P1_4]
    refine ⟨by nlinarith [hp_pr.two_le, hq_pr.two_le], hpq_le,
      (hp_pr.odd_of_ne_two (by omega)).mul (hq_pr.odd_of_ne_two (by omega)),
      (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, hq_pr.squarefree⟩, ?_, Or.inr hpq_lt_P1⟩
    intro r hr hrd
    rcases hr.dvd_mul.mp hrd with h1 | h2
    · have : r = p := (hp_pr.eq_one_or_self_of_dvd r h1).resolve_left hr.ne_one; omega
    · have : r = q := (hq_pr.eq_one_or_self_of_dvd r h2).resolve_left hr.ne_one; omega
  have hDcol_ros := shifted_rosser_upper_of_rough_set env (D_max := D_max1) (by omega)
    env.hX13_le_D env.hP0_le_DX23 env.hs_diag1 D_col hDcol_props
  have hD_disj_top : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun j => ((cell j ×ˢ cell j).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2)) := by
    intro j₁ h1 j₂ h2 hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro d hd1 hd2
    rcases Finset.mem_image.mp hd1 with ⟨pq1, hpq1, rfl⟩
    rcases Finset.mem_image.mp hd2 with ⟨pq2, hpq2, heq⟩
    have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).1).2
    have hq1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).2).2
    have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).1).2
    have hq2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).2).2
    have hdvd : pq1.1 ∣ pq2.1 * pq2.2 := ⟨pq1.2, by linarith⟩
    rcases hp1.dvd_mul.mp hdvd with h | h
    · have he : pq1.1 = pq2.1 := (hp2.eq_one_or_self_of_dvd _ h).resolve_left hp1.ne_one
      exact Finset.disjoint_left.mp (hdisj h1 h2 hne) (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).1
        (he ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).1)
    · have he : pq1.1 = pq2.2 := (hq2.eq_one_or_self_of_dvd _ h).resolve_left hp1.ne_one
      exact Finset.disjoint_left.mp (hdisj h1 h2 hne) (Finset.mem_product.mp (Finset.mem_filter.mp hpq1).1).1
        (he ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hpq2).1).2)
  -- Harmonic sum on `D_col`: `<= ∑_j (∑_{p ∈ cell j} rho p / p)^2 <= (8 / log z₁) * ∑_j (∑_{p ∈ cell j} rho p / p) <= 2400 / log z₁`!
  have hDcol_harm : (∑ d ∈ D_col, (rho d : ℝ) / (d : ℝ)) ≤ 600000 / Real.log (X : ℝ) := by
    have h1 : (∑ d ∈ D_col, (rho d : ℝ) / (d : ℝ)) ≤
        ∑ j ∈ Finset.range K, (∑ p ∈ cell j, (rho p : ℝ) / (p : ℝ)) ^ 2 := by
      calc (∑ d ∈ D_col, (rho d : ℝ) / (d : ℝ))
          = ∑ j ∈ Finset.range K,
              ∑ d ∈ ((cell j ×ˢ cell j).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3)).image (fun pq => pq.1 * pq.2),
                (rho d : ℝ) / (d : ℝ) := Finset.sum_biUnion hD_disj_top
        _ ≤ ∑ j ∈ Finset.range K, (∑ p ∈ cell j, (rho p : ℝ) / (p : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_
            have hterm : ∀ pq ∈ (cell j ×ˢ cell j).filter (fun pq => pq.1 < pq.2 ∧ pq.1 ≤ P3),
                (rho (pq.1 * pq.2) : ℝ) / ((pq.1 * pq.2 : ℕ) : ℝ) =
                  ((rho pq.1 : ℝ) / (pq.1 : ℝ)) * ((rho pq.2 : ℝ) / (pq.2 : ℝ)) := by
              intro pq hpq
              rcases Finset.mem_filter.mp hpq with ⟨hpqP, hlt, _⟩
              rcases Finset.mem_product.mp hpqP with ⟨hp, hq⟩
              have hp_pr := (Finset.mem_filter.mp hp).2
              have hq_pr := (Finset.mem_filter.mp hq).2
              have hp_ge : U ≤ pq.1 := (hU_le_gp j).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              have hcop : Nat.Coprime pq.1 pq.2 := (Nat.coprime_primes hp_pr hq_pr).mpr (by omega)
              rw [rho_mul_of_coprime_odd_sqf (hp_pr.odd_of_ne_two (by omega)) hp_pr.squarefree
                (hq_pr.odd_of_ne_two (by omega)) hq_pr.squarefree hcop]
              push_cast; ring
            rw [Finset.sum_congr rfl hterm]
            refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans ?_
            rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    have hcell_bd : ∀ j ∈ Finset.range K,
        (∑ p ∈ cell j, (rho p : ℝ) / (p : ℝ)) ≤ 8 / Real.log (z₁ : ℝ) := by
      intro j _
      set lo := geomPt11 U j
      set hi := B_hi j
      by_cases hle : lo ≤ hi
      · have hlo_ge_z1 : z₁ ≤ lo := env.hz₁_le_U.trans (hU_le_gp j)
        have hhi4 : hi + 1 ≤ 4 * lo := by
          have h1 : hi ≤ geomPt11 U (j + 1) - 1 := min_le_right _ _
          have h2 := geomPt11_step_le (a := U) (k := j) hU100
          have h3 : 100 ≤ lo := env.hz₁_100.trans hlo_ge_z1
          omega
        have hlog_ge : Real.log (z₁ : ℝ) ≤ Real.log (lo : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < z₁)) (by exact_mod_cast hlo_ge_z1)
        exact (sum_rho_div_primes_ratio_le env.hCmert_pos env.hmert_ratio (by omega) hle hhi4
          (env.hsmall_mert lo hlo_ge_z1) (by linarith [env.hlog_z1_ge4])).trans
          (div_le_div_of_nonneg_left (by norm_num) (by linarith [env.hlog_z1_ge4]) hlog_ge)
      · have hem : cell j = ∅ := by
          ext p; simp only [cell, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨h1, h2⟩, _⟩; exact hle (h1.trans h2)
        rw [hem, Finset.sum_empty]; exact div_nonneg (by norm_num) (by linarith [env.hlog_z1_ge4])
    have htot_harm : (∑ j ∈ Finset.range K, ∑ p ∈ cell j, (rho p : ℝ) / (p : ℝ)) ≤ 300 := by
      rw [← Finset.sum_biUnion hdisj, ← hpart, hT0_eq]
      have hU_lt_z3 : U < z₃ := by
        by_contra hle; push Not at hle
        have hsq : z₃ ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hle 2
        have h3 : U ^ 2 < U ^ 3 := by
          calc U ^ 2 = 1 * U ^ 2 := (one_mul _).symm
            _ < U * U ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
            _ = U ^ 3 := by ring
        have hU3 := env.hU3_le_z3_2
        omega
      have h1 := sum_rho_div_primes_Icc_le (a := U) (b := z₃ - 1) (by omega) (by omega)
      have h2 : sieveProd U / sieveProd (z₃ - 1 + 1) ≤ sieveProd z₁ / sieveProd (Nat.sqrt X + 1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ z₃)]
        exact div_le_div₀ (sieveProd_pos z₁).le (sieveProd_antitone env.hz₁_le_U)
          (sieveProd_pos _) (sieveProd_antitone (Nat.le_succ_of_le env.hz₃_le_sqrt))
      have h3 : sieveProd z₁ / sieveProd (Nat.sqrt X + 1) ≤ 300 :=
        (div_le_iff₀ (sieveProd_pos _)).mpr env.hsieve_z1_le
      linarith
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsq_step : (∑ j ∈ Finset.range K, (∑ p ∈ cell j, (rho p : ℝ) / (p : ℝ)) ^ 2) ≤
        (8 / Real.log (z₁ : ℝ)) * ∑ j ∈ Finset.range K, ∑ p ∈ cell j, (rho p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hcell_bd j hj) (Finset.sum_nonneg fun _ _ => by positivity)
    have hinv : 8 / Real.log (z₁ : ℝ) ≤ 2000 / Real.log (X : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8) (by positivity) env.hlog_z1_ge
      linarith [show (8 : ℝ) / (Real.log (X : ℝ) / 250) = 2000 / Real.log (X : ℝ) by ring]
    calc _ ≤ (8 / Real.log (z₁ : ℝ)) * 300 :=
          (h1.trans hsq_step).trans (mul_le_mul_of_nonneg_left htot_harm (by positivity))
      _ ≤ (2000 / Real.log (X : ℝ)) * 300 := mul_le_mul_of_nonneg_right hinv (by norm_num)
      _ = 600000 / Real.log (X : ℝ) := by ring
  -- Combine decoupled sum + `p^2 ∣ n` sum + `D_col` sum
  have hsq_comb : (∑ p ∈ (Finset.Icc z₁ P3).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n), fA n) +
      (∑ p ∈ (Finset.Icc z₁ P3).filter Nat.Prime,
        ∑ n ∈ (Finset.Icc 2 X).filter (fun n => p ^ 2 ∣ n ∧ ∀ q, Nat.Prime q → q < z₁ → ¬ q ∣ n), fB n) ≤
      ((1 : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
    have h1 := sum_sq_prime_dvd_boxRoughCount_le (z₀ := z₀) (z₁ := z₁) (P_max := P3) env.hX100 (by omega)
    have h2 := sum_sq_prime_dvd_boxModel_rough_le (z₀ := z₀) (z₁ := z₁) (P_max := P3) (R := 201) (by omega) env.hX_lt_z1_201
    exact (add_le_add h1 h2).trans env.hsq_tail
  have hcol_main : 4 * sieveProd z₁ * (∑ d ∈ D_col, (rho d : ℝ) / (d : ℝ)) * boxRoughMainTerm X z₀ ≤
      ((800000000 : ℝ) / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have h1 : 4 * sieveProd z₁ * (∑ d ∈ D_col, (rho d : ℝ) / (d : ℝ)) ≤
        4 * (300 * sieveProd (Nat.sqrt X + 1)) * (600000 / Real.log (X : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left env.hsieve_z1_le (by norm_num)) hDcol_harm
        (Finset.sum_nonneg fun _ _ => by positivity)
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sieveProd_pos _).le))
    have h2 : 4 * (300 * sieveProd (Nat.sqrt X + 1)) * (600000 / Real.log (X : ℝ)) ≤
        ((800000000 : ℝ) / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) := by
      have hW_pos := sieveProd_pos (Nat.sqrt X + 1)
      have hdiv_pos : (0 : ℝ) < 1 / Real.log (X : ℝ) := by positivity
      have heq : 4 * (300 * sieveProd (Nat.sqrt X + 1)) * (600000 / Real.log (X : ℝ)) =
          720000000 * (1 / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) := by ring
      have heq2 : ((800000000 : ℝ) / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) =
          800000000 * (1 / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) := by ring
      rw [heq, heq2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hdiv_pos.le) hW_pos.le
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (boxRoughMainTerm_nonneg X z₀)
  have hdec_sum : (∑ j ∈ Finset.range K,
        |∑ p ∈ cell j, ∑ m ∈ siftSet (X / p) (B_hi j + 1), Δ (p * m)|) ≤
      (K : ℝ) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
    calc _ ≤ ∑ _j ∈ Finset.range K, ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) :=
            Finset.sum_le_sum hdec_cell
      _ = (K : ℝ) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htri_all : |∑ d ∈ buchstabTypeII z₁ U z₃ 0, ∑ m ∈ siftSet (X / d) d.minFac, Δ (d * m)| ≤
      (∑ j ∈ Finset.range K, |∑ p ∈ cell j, ∑ m ∈ siftSet (X / p) (B_hi j + 1), Δ (p * m)|) +
      (∑ j ∈ Finset.range K, |∑ p ∈ cell j, ∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell j, q ∣ m), Δ (p * m)|) := by
    rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hcell_split, Finset.sum_add_distrib]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
  have hDcol_fin : (∑ d ∈ D_col, ∑ m ∈ siftSet (X / d) z₁, (fA (d * m) + fB (d * m))) ≤
      ((800000000 : ℝ) / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ +
      101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3 :=
    hDcol_ros.trans (add_le_add hcol_main le_rfl)
  have hdiag_fin : (∑ j ∈ Finset.range K,
        |∑ p ∈ cell j, ∑ m ∈ (siftSet (X / p) p).filter (fun m => ∃ q ∈ cell j, q ∣ m), Δ (p * m)|) ≤
      ((1 : ℝ) / 100000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ +
      (((800000000 : ℝ) / Real.log (X : ℝ)) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ +
        101 * boxRoughMainTerm X z₀ / (Real.log (X : ℝ)) ^ 3) :=
    hdiag_le.trans (add_le_add hsq_comb hDcol_fin)
  have hcomb := htri_all.trans (add_le_add hdec_sum hdiag_fin)
  exact hcomb.trans_eq (by ring)

end SieveReduction

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
