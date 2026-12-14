import Main
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseAna3

namespace Task4791Analytic
noncomputable section
open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux hiding thetaAP
private def muStep : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, n, acc => if 1 < n then -acc else acc
  | fuel + 1, p, n, acc =>
    if n < p * p then (if 1 < n then -acc else acc)
    else if n % p = 0 then
      let m := n / p
      if m % p = 0 then 0 else muStep fuel (p + 1) m (-acc)
    else muStep fuel (p + 1) n acc
private def muComp (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else muStep 12 2 n 1
private def phiPrimComp (f : ℕ) : ℤ :=
  ∑ k ∈ f.divisors, muComp (f / k) * (k.totient : ℤ)
private lemma phiPrimComp_divisor_sum :
    ∀ m ∈ Finset.Icc 1 105, ∑ f ∈ m.divisors, phiPrimComp f = (m.totient : ℤ) := by decide +kernel
private lemma phiPrimComp_eq : ∀ f : ℕ, 1 ≤ f → f ≤ 105 → phiPrimComp f = phiPrimInt f := by
  intro f
  induction f using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm105
    have : NeZero m := ⟨by omega⟩
    have h1 : ∑ g ∈ m.divisors, phiPrimComp g = (m.totient : ℤ) :=
      phiPrimComp_divisor_sum m (Finset.mem_Icc.mpr ⟨hm1, hm105⟩)
    have h2 : ∑ g ∈ m.divisors, phiPrimInt g = (m.totient : ℤ) := (sum_log_conductor_eq (d := m)).2
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit1 := (Finset.add_sum_erase m.divisors phiPrimComp hm_mem).symm
    have hsplit2 := (Finset.add_sum_erase m.divisors phiPrimInt hm_mem).symm
    have herase : ∑ g ∈ m.divisors.erase m, phiPrimComp g = ∑ g ∈ m.divisors.erase m, phiPrimInt g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg_ne : g ≠ m := (Finset.mem_erase.mp hg).1
      have hg_dvd : g ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_le : g ≤ m := Nat.le_of_dvd (by omega) hg_dvd
      exact ih g (by omega) (by omega) (by omega)
    linarith only [h1, h2, hsplit1, hsplit2, herase]
private def avgQHi1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let num : ℤ := ∑ f ∈ d.divisors,
    if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
  ceilDiv num.toNat ph
private def primeAvgHi1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let tot := ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      let c := (divOut p 7 d).totient - 2
      let s := ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1))
      c * logHi p * s
    else 0
  ceilDiv tot (ph * 10 ^ 6)
private def checkSlabTheta (xl xr r6 d : ℕ) : Bool :=
  let ph := d.totient
  let c := 4 * ph
  let sx_lo := Nat.sqrt xl
  let sx_hi := isqrtHi xr
  let target := (sx_lo * 10 ^ 12) / (3360 * logHi xl)
  let Q := avgQHi1e6 d
  let P := primeAvgHi1e6 d
  let L_hi := logHi (2 * sx_hi) - logLo c
  let t_quad := ceilDiv (159156 * L_hi * L_hi + 318311 * Q * L_hi) (10 ^ 12)
  let t_linQ := ceilDiv (628000 * Q) (10 ^ 6)
  let t_pole := ceilDiv 6688676 ph
  let t_linL := (486500 * L_hi) / (10 ^ 6)
  let Z_core := t_quad + t_linQ + t_pole + P - t_linL - 728600
  let Z_tot := Z_core + ceilDiv (55 * c * Z_core) (100 * sx_lo)
  let extra := ceilDiv (50170000 + 8 * logHi xr) sx_lo
  let smooth := 4000000 + ceilDiv (4800000 * c) sx_lo
  let theta_pen := 1386295 + ceilDiv (200 * logHi xl) r6
  decide (
    (d.divisors.filter Nat.Prime).card ≤ 3 ∧
    0 < r6 ∧
    r6 ^ 6 ≤ xl * 10 ^ 12 ∧
    0 ≤ (∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) ∧
    logLo c ≤ logHi (2 * sx_hi) ∧
    t_linL + 728600 ≤ t_quad + t_linQ + t_pole + P ∧
    Z_tot + extra + smooth + resPenNum d + theta_pen ≤ target)
private lemma checkAllSlabs_true :
    ∀ s ∈ slabsList, ∀ d ∈ oddComps105, highCut d ≤ s.1 → checkSlabTheta s.1 s.2.1 s.2.2 d = true := by
  decide +kernel
private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hu, hk0]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le
private lemma log_div_rpow_antitone {α a b : ℝ} (hα : 0 < α)
    (ha : 0 < a) (hloga : 1 / α ≤ Real.log a) (hab : a ≤ b) :
    Real.log b / b ^ α ≤ Real.log a / a ^ α := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      Real.log x / x ^ α = Real.log x * Real.exp (-α * Real.log x) := by
    intro x hx
    rw [Real.rpow_def_of_pos hx, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u * Real.exp (-α * u)
  have hderiv : ∀ u : ℝ, HasDerivAt f ((1 - α * u) * Real.exp (-α * u)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun t : ℝ => -α * t) (-α) u := by
      simpa using ((hasDerivAt_id u).const_mul (-α))
    have h3 := h1.mul h2.exp
    convert h3 using 1
    ring
  have hanti : AntitoneOn f (Set.Ici (1 / α)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hαu : 1 ≤ α * u := by
      have h1 : 1 ≤ u * α := (div_le_iff₀ hα).mp hu.le
      linarith only [h1]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hαu]) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le
private lemma ceilDiv_spec {a b : ℕ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
  have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
  exact_mod_cast hle
private lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % d = a % d),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hfilt : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) =
      (Finset.Icc 1 n).filter (fun k => k % d = a % d) := rfl
  rw [hfilt]
  have hsub : (Finset.Icc 1 n).filter (fun k => k % d = a % d) ⊆
      (Finset.range (n + 1)).filter (fun k => k % d = a % d) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp
private lemma floor_sqrt_natCast (x : ℕ) : ⌊Real.sqrt (x : ℝ)⌋₊ = Nat.sqrt x := by
  rw [Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  refine ⟨isqrt_le_sqrt x, ?_⟩
  rw [Real.sqrt_lt' (by positivity)]
  have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  have hlt' : x < (Nat.sqrt x + 1) ^ 2 := by simpa [sq] using hlt
  exact_mod_cast hlt'
private lemma sum_ge3_theta_le {x : ℕ} (hx : 10 ^ 12 ≤ x) :
    ∑ m ∈ Finset.Icc 3 ⌊Real.log (x : ℝ) / Real.log 2⌋₊,
      Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ≤
      (22200 : ℝ) / 1000000 * Real.sqrt (x : ℝ) := by
  set xr : ℝ := (x : ℝ)
  have hx12 : (10 ^ 12 : ℝ) ≤ xr := by dsimp [xr]; exact_mod_cast hx
  have hx0 : 0 < xr := by linarith only [hx12]
  have hx1 : 1 ≤ xr := by linarith only [hx12]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog4_hi : Real.log 4 ≤ 1386295 / 1000000 := by
    rw [hlog4_eq]; linarith [Real.log_two_lt_d9]
  set N : ℕ := ⌊Real.log xr / Real.log 2⌋₊
  have hN6 : 6 ≤ N := by
    apply Nat.le_floor
    rw [le_div_iff₀ hlog2_pos]
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ xr := by norm_num; linarith only [hx12]
    have hlog64 : (6 : ℝ) * Real.log 2 ≤ Real.log xr := by
      have h := Real.log_le_log (by positivity) h64
      rw [Real.log_pow] at h
      exact h
    exact hlog64
  let f : ℕ → ℝ := fun m => Chebyshev.theta (xr ^ ((1 : ℝ) / (m : ℝ)))
  have hsplit : ∑ m ∈ Finset.Icc 3 N, f m =
      f 3 + f 4 + f 5 + ∑ m ∈ Finset.Icc 6 N, f m := by
    have h34 : Finset.Icc 4 N = Finset.Ioc 3 N := Finset.Icc_succ_left_eq_Ioc 3 N
    have h45 : Finset.Icc 5 N = Finset.Ioc 4 N := Finset.Icc_succ_left_eq_Ioc 4 N
    have h56 : Finset.Icc 6 N = Finset.Ioc 5 N := Finset.Icc_succ_left_eq_Ioc 5 N
    have h3 : ∑ m ∈ Finset.Icc 3 N, f m = f 3 + ∑ m ∈ Finset.Icc 4 N, f m := by
      rw [h34]; exact (Finset.add_sum_Ioc_eq_sum_Icc (f := f) (by omega)).symm
    have h4 : ∑ m ∈ Finset.Icc 4 N, f m = f 4 + ∑ m ∈ Finset.Icc 5 N, f m := by
      rw [h45]; exact (Finset.add_sum_Ioc_eq_sum_Icc (f := f) (by omega)).symm
    have h5 : ∑ m ∈ Finset.Icc 5 N, f m = f 5 + ∑ m ∈ Finset.Icc 6 N, f m := by
      rw [h56]; exact (Finset.add_sum_Ioc_eq_sum_Icc (f := f) (by omega)).symm
    linarith only [h3, h4, h5]
  have hr6_ge : (100 : ℝ) ≤ xr ^ (1 / 6 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h6 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx0.le _) (by norm_num : 6 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le] at h6
    norm_num at h6
    linarith only [h6, hx12]
  have hr4_ge : (1000 : ℝ) ≤ xr ^ (1 / 4 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h4 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx0.le _) (by norm_num : 4 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le] at h4
    norm_num at h4
    linarith only [h4, hx12]
  have hf3 : f 3 ≤ (1386295 / 100000000 : ℝ) * Real.sqrt xr := by
    dsimp [f]
    have h1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le (1 / 3 : ℝ))
    have hpow : xr ^ (1 / 3 : ℝ) = Real.sqrt xr / xr ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
      congr 1; norm_num
    have hdiv : xr ^ (1 / 3 : ℝ) ≤ Real.sqrt xr / 100 :=
      hpow.le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hr6_ge)
    have hmul : Real.log 4 * xr ^ (1 / 3 : ℝ) ≤ (1386295 / 1000000 : ℝ) * (Real.sqrt xr / 100) :=
      mul_le_mul hlog4_hi hdiv (Real.rpow_nonneg hx0.le _) (by norm_num)
    linarith only [h1, hmul]
  have hf4 : f 4 ≤ (1386295 / 1000000000 : ℝ) * Real.sqrt xr := by
    dsimp [f]
    have h1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le (1 / 4 : ℝ))
    have hpow : xr ^ (1 / 4 : ℝ) = Real.sqrt xr / xr ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
      congr 1; norm_num
    have hdiv : xr ^ (1 / 4 : ℝ) ≤ Real.sqrt xr / 1000 :=
      hpow.le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hr4_ge)
    have hmul : Real.log 4 * xr ^ (1 / 4 : ℝ) ≤ (1386295 / 1000000 : ℝ) * (Real.sqrt xr / 1000) :=
      mul_le_mul hlog4_hi hdiv (Real.rpow_nonneg hx0.le _) (by norm_num)
    linarith only [h1, hmul]
  have hf5 : f 5 ≤ (1386295 / 1000000000 : ℝ) * Real.sqrt xr := by
    dsimp [f]
    have h1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (5 : ℕ)))
    have hpow_le : xr ^ ((1 : ℝ) / (5 : ℕ)) ≤ xr ^ ((1 : ℝ) / (4 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hpow : xr ^ ((1 : ℝ) / (4 : ℕ)) = Real.sqrt xr / xr ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
      congr 1; norm_num
    have hdiv : Real.sqrt xr / xr ^ (1 / 4 : ℝ) ≤ Real.sqrt xr / 1000 :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hr4_ge
    have h2 : xr ^ ((1 : ℝ) / (5 : ℕ)) ≤ Real.sqrt xr / 1000 := hpow_le.trans (hpow.le.trans hdiv)
    have hmul : Real.log 4 * xr ^ ((1 : ℝ) / (5 : ℕ)) ≤ (1386295 / 1000000 : ℝ) * (Real.sqrt xr / 1000) :=
      mul_le_mul hlog4_hi h2 (Real.rpow_nonneg hx0.le _) (by norm_num)
    linarith only [h1, hmul]
  have hf6 : ∑ m ∈ Finset.Icc 6 N, f m ≤ (5527 / 1000000 : ℝ) * Real.sqrt xr := by
    have hterm : ∀ m ∈ Finset.Icc 6 N, f m ≤ Real.log 4 * xr ^ (1 / 6 : ℝ) := by
      intro m hm
      have hm6 : 6 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm6r : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
      have hexp : (1 : ℝ) / (m : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hm6r
      calc f m ≤ Real.log 4 * xr ^ ((1 : ℝ) / (m : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le _)
        _ ≤ Real.log 4 * xr ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp) (Real.log_nonneg (by norm_num))
    have hcard : ((Finset.Icc 6 N).card : ℝ) ≤ Real.log xr / Real.log 2 := by
      rw [Nat.card_Icc]
      have h1 : ((N + 1 - 6 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 6 ≤ N)
      exact h1.trans (Nat.floor_le (div_nonneg (Real.log_nonneg hx1) hlog2_pos.le))
    have hsum1 : ∑ m ∈ Finset.Icc 6 N, f m ≤ 2 * (Real.log xr / xr ^ (1 / 3 : ℝ)) * Real.sqrt xr := by
      have hpow : xr ^ (1 / 6 : ℝ) = Real.sqrt xr / xr ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
        congr 1; norm_num
      calc ∑ m ∈ Finset.Icc 6 N, f m
          ≤ ∑ _m ∈ Finset.Icc 6 N, Real.log 4 * xr ^ (1 / 6 : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 6 N).card : ℝ) * (Real.log 4 * xr ^ (1 / 6 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log xr / Real.log 2) * (Real.log 4 * xr ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (Real.log xr / xr ^ (1 / 3 : ℝ)) * Real.sqrt xr := by
            rw [hlog4_eq, hpow]; field_simp [hlog2_pos.ne']
    set a0 : ℝ := 1000000000000
    have ha0_le : a0 ≤ xr := by dsimp [a0]; norm_num at hx12 ⊢; exact hx12
    have hlog12_ge3 : (3 : ℝ) ≤ Real.log a0 := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : Real.exp ((3 : ℕ) * (1 : ℝ)) ≤ (3 : ℝ) ^ 3 := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
      norm_num [a0] at h3 ⊢
      linarith only [h3]
    have hanti := log_div_rpow_antitone (α := 1 / 3) (by norm_num) (by positivity : 0 < a0)
      (by norm_num; exact hlog12_ge3) ha0_le
    have h12_cbrt : a0 ^ (1 / 3 : ℝ) = 10000 := by
      have h1 : a0 = (10000 : ℝ) ^ (3 : ℕ) := by dsimp [a0]; norm_num
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlog12_hi : Real.log a0 ≤ 27631100 / 1000000 := by
      have h1 := (logLo_le_log_le_logHi (n := 1000000000000) (by norm_num)).2
      have h2 : logHi 1000000000000 ≤ 27631100 := by decide +kernel
      have h2R : (logHi 1000000000000 : ℝ) ≤ 27631100 := by exact_mod_cast h2
      have h1' : Real.log a0 ≤ (logHi 1000000000000 : ℝ) / 1000000 := by simpa [a0] using h1
      linarith only [h1', h2R]
    have hfrac : Real.log xr / xr ^ (1 / 3 : ℝ) ≤ 27631100 / 1000000 / 10000 := by
      calc Real.log xr / xr ^ (1 / 3 : ℝ)
          ≤ Real.log a0 / a0 ^ (1 / 3 : ℝ) := hanti
        _ = Real.log a0 / 10000 := by rw [h12_cbrt]
        _ ≤ 27631100 / 1000000 / 10000 := by linarith only [hlog12_hi]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 2)) (Real.sqrt_nonneg xr)
    linarith only [hsum1, hmul, Real.sqrt_nonneg xr]
  rw [hsplit]
  have hsx_nn : 0 ≤ Real.sqrt xr := Real.sqrt_nonneg xr
  linarith only [hf3, hf4, hf5, hf6, hsx_nn]
private lemma rhsBound_le_gmRelHi {q : ℕ} (hq3 : 3 ≤ q) {y : ℝ} (hy : (1000000 : ℝ) ≤ y) :
    rhsBound y q ≤ (gmRelHi1e6 q : ℝ) / 1000000 * y := by
  set y0 : ℝ := 1000000
  have hy0_le : y0 ≤ y := hy
  have hy0 : 0 < y := by dsimp [y0] at hy0_le; linarith only [hy0_le]
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by dsimp [y0] at hy0_le; linarith only [hy0_le])
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsq6 : Real.sqrt y0 = 1000 := by
    dsimp [y0]; refine (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsqy_ge : (1000 : ℝ) ≤ Real.sqrt y := hsq6.symm.le.trans (Real.sqrt_le_sqrt hy0_le)
  have hlog6_ge4 : (4 : ℝ) ≤ Real.log y0 := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h4 : Real.exp ((4 : ℕ) * (1 : ℝ)) ≤ (3 : ℝ) ^ 4 := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
    norm_num [y0] at h4 ⊢
    linarith only [h4]
  have hlog6_hi : Real.log y0 ≤ 13815530 / 1000000 := by
    have h1 := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).2
    have h2 : logHi 1000000 ≤ 13815530 := by decide +kernel
    have h2R : (logHi 1000000 : ℝ) ≤ 13815530 := by exact_mod_cast h2
    have h1' : Real.log y0 ≤ (logHi 1000000 : ℝ) / 1000000 := by simpa [y0] using h1
    linarith only [h1', h2R]
  have hlog6_nn : 0 ≤ Real.log y0 := by linarith only [hlog6_ge4]
  have hanti1 : Real.log y / Real.sqrt y ≤ (13815530 / 1000000 : ℝ) / 1000 := by
    have h := log_pow_div_sqrt_antitone (k := 1) le_rfl (by positivity : 0 < y0)
      (by push_cast; linarith only [hlog6_ge4]) hy0_le
    simp only [pow_one, hsq6] at h
    exact h.trans (by linarith only [hlog6_hi])
  have hanti2 : (Real.log y) ^ 2 / Real.sqrt y ≤ (13815530 / 1000000 : ℝ) ^ 2 / 1000 := by
    have h := log_pow_div_sqrt_antitone (k := 2) (by norm_num) (by positivity : 0 < y0)
      (by push_cast; linarith only [hlog6_ge4]) hy0_le
    rw [hsq6] at h
    have hsq : (Real.log y0) ^ 2 ≤ (13815530 / 1000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlog6_nn hlog6_hi 2
    exact h.trans (div_le_div_of_nonneg_right hsq (by norm_num))
  have hinv_sq : 1 / Real.sqrt y ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hsqy_ge
  have hpi_lo : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  have ht1 : (Real.log y) ^ 2 / Real.sqrt y / (8 * Real.pi) ≤ (13815530 / 1000000 : ℝ) ^ 2 / 1000 / (8 * 3.141592) := by
    calc (Real.log y) ^ 2 / Real.sqrt y / (8 * Real.pi)
        ≤ (13815530 / 1000000 : ℝ) ^ 2 / 1000 / (8 * Real.pi) :=
          div_le_div_of_nonneg_right hanti2 (by positivity)
      _ ≤ (13815530 / 1000000 : ℝ) ^ 2 / 1000 / (8 * 3.141592) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : (Real.log y / Real.sqrt y) / (2 * Real.pi) ≤ (13815530 / 1000000 : ℝ) / 1000 / (2 * 3.141592) := by
    calc (Real.log y / Real.sqrt y) / (2 * Real.pi)
        ≤ (13815530 / 1000000 : ℝ) / 1000 / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hanti1 (by positivity)
      _ ≤ (13815530 / 1000000 : ℝ) / 1000 / (2 * 3.141592) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogq_hi : Real.log (q : ℝ) ≤ (logHi q : ℝ) / 1000000 := (logLo_le_log_le_logHi (by omega)).2
  have hqcoef : (Real.log y / Real.sqrt y) / (2 * Real.pi) + (1 / 2 : ℝ) * (1 / Real.sqrt y) ≤ 2699 / 1000000 := by
    linarith only [ht2, hinv_sq]
  have hqcoef_nn : 0 ≤ (Real.log y / Real.sqrt y) / (2 * Real.pi) + (1 / 2 : ℝ) * (1 / Real.sqrt y) := by positivity
  have hqterm : Real.log (q : ℝ) * ((Real.log y / Real.sqrt y) / (2 * Real.pi) + (1 / 2 : ℝ) * (1 / Real.sqrt y)) ≤
      (ceilDiv (2699 * logHi q) 1000000 : ℝ) / 1000000 := by
    have h1 : Real.log (q : ℝ) * ((Real.log y / Real.sqrt y) / (2 * Real.pi) + (1 / 2 : ℝ) * (1 / Real.sqrt y)) ≤
        ((logHi q : ℝ) / 1000000) * (2699 / 1000000) :=
      mul_le_mul hlogq_hi hqcoef hqcoef_nn (by positivity)
    have hcd := ceilDiv_spec (a := 2699 * logHi q) (b := 1000000) (by norm_num)
    push_cast at hcd
    have hcd' : ((2699 * (logHi q : ℝ)) / 1000000) / 1000000 ≤ (ceilDiv (2699 * logHi q) 1000000 : ℝ) / 1000000 :=
      div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show ((logHi q : ℝ) / 1000000) * (2699 / 1000000) = ((2699 * (logHi q : ℝ)) / 1000000) / 1000000 by ring]
  have hcomb : (Real.log y) ^ 2 / Real.sqrt y / (8 * Real.pi) +
      (3 / 4 : ℝ) * (Real.log y / Real.sqrt y) +
      Real.log (q : ℝ) * ((Real.log y / Real.sqrt y) / (2 * Real.pi) + (1 / 2 : ℝ) * (1 / Real.sqrt y)) ≤
      (gmRelHi1e6 q : ℝ) / 1000000 := by
    unfold gmRelHi1e6
    push_cast
    linarith only [ht1, hanti1, hqterm]
  have hrew : rhsBound y q =
      ((Real.log y) ^ 2 / Real.sqrt y / (8 * Real.pi) +
        (3 / 4 : ℝ) * (Real.log y / Real.sqrt y) +
        Real.log (q : ℝ) * ((Real.log y / Real.sqrt y) / (2 * Real.pi) + (1 / 2 : ℝ) * (1 / Real.sqrt y))) * y := by
    unfold rhsBound
    have hsq2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
    field_simp [hsqy_pos.ne', Real.pi_ne_zero]
    rw [hsq2]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hcomb hy0.le
private lemma sum_nonprime_nonsq_eq_ge3 (x : ℕ) (hx : 4 ≤ x) :
    ∑ k ∈ (Finset.Icc 1 x).filter (fun k => ¬ Nat.Prime k ∧ ¬ ((Nat.sqrt k).Prime ∧ (Nat.sqrt k) ^ 2 = k)),
      ArithmeticFunction.vonMangoldt k =
    ∑ m ∈ Finset.Icc 3 ⌊Real.log (x : ℝ) / Real.log 2⌋₊,
      Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (m : ℝ))) := by
  let isSqP (k : ℕ) : Prop := (Nat.sqrt k).Prime ∧ (Nat.sqrt k) ^ 2 = k
  have hpsi_full : ∑ k ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (x : ℝ) := by
    simpa [Nat.floor_natCast] using Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev (x : ℝ)
  have hth_full : ∑ k ∈ (Finset.Icc 1 x).filter Nat.Prime, ArithmeticFunction.vonMangoldt k =
      Chebyshev.theta (x : ℝ) := by
    have hcongr : ∑ k ∈ (Finset.Icc 1 x).filter Nat.Prime, ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log (k : ℝ) :=
      Finset.sum_congr rfl fun k hk => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hk).2
    rw [hcongr]
    simpa [Nat.floor_natCast] using Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev (x : ℝ)
  have hth_sq : ∑ k ∈ ((Finset.Icc 1 x).filter (fun k => ¬ Nat.Prime k)).filter isSqP,
      ArithmeticFunction.vonMangoldt k = Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hbij : ∑ p ∈ (Finset.Icc 1 (Nat.sqrt x)).filter Nat.Prime, Real.log (p : ℝ) =
        ∑ k ∈ ((Finset.Icc 1 x).filter (fun k => ¬ Nat.Prime k)).filter isSqP,
          ArithmeticFunction.vonMangoldt k := by
      refine Finset.sum_bij (fun p _ => p ^ 2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
        rcases Finset.mem_Icc.mp hI with ⟨hp1, hpsq⟩
        have hp2_le : p ^ 2 ≤ x := by
          have h1 : p ^ 2 ≤ Nat.sqrt x * Nat.sqrt x := by
            simpa [sq] using Nat.mul_le_mul hpsq hpsq
          exact h1.trans (Nat.sqrt_le x)
        have hnp2 : ¬ (p ^ 2).Prime := by
          intro hpr
          rcases hpr.eq_one_or_self_of_dvd p ⟨p, by ring⟩ with h1 | hself
          · exact hpp.ne_one h1
          · have hp2 : 2 ≤ p := hpp.two_le; nlinarith only [hself, hp2]
        have hsqrt_p2 : Nat.sqrt (p ^ 2) = p := by rw [sq]; exact Nat.sqrt_eq p
        have his : isSqP (p ^ 2) := by
          change (Nat.sqrt (p ^ 2)).Prime ∧ (Nat.sqrt (p ^ 2)) ^ 2 = p ^ 2
          rw [hsqrt_p2]; exact ⟨hpp, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith only [hp1], hp2_le⟩, hnp2⟩, his⟩
      · intro p1 _ p2 _ h
        exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hk1, hsp, hsqk⟩
        have hle : Nat.sqrt k ≤ Nat.sqrt x := Nat.sqrt_le_sqrt (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1).1).2
        exact ⟨Nat.sqrt k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsp.pos, hle⟩, hsp⟩, hsqk⟩
      · intro p hp
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [← hbij, ← Real.sqrt_eq_rpow]
    have hth := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev (Real.sqrt (x : ℝ))
    rwa [floor_sqrt_natCast] at hth
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 x).filter (fun k => ¬ Nat.Prime k)) isSqP
    (fun k => ArithmeticFunction.vonMangoldt k)).symm
  have hP3_eq : ((Finset.Icc 1 x).filter (fun k => ¬ Nat.Prime k)).filter (fun k => ¬ isSqP k) =
      (Finset.Icc 1 x).filter (fun k => ¬ Nat.Prime k ∧ ¬ isSqP k) := by
    rw [Finset.filter_filter]
  rw [hP3_eq] at hsplit2
  have hcheb := Chebyshev.psi_eq_theta_add_sum_theta (show (2 : ℝ) ≤ (x : ℝ) by exact_mod_cast (by omega : 2 ≤ x))
  set N : ℕ := ⌊Real.log (x : ℝ) / Real.log 2⌋₊
  have hN2 : 2 ≤ N := by
    apply Nat.le_floor
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have h4x : (2 : ℝ) ^ (2 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h := Real.log_le_log (by positivity) h4x
    rwa [Real.log_pow] at h
  have h23 : Finset.Icc 3 N = Finset.Ioc 2 N := Finset.Icc_succ_left_eq_Ioc 2 N
  have hcheb_split : ∑ m ∈ Finset.Icc 2 N,
      Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (m : ℝ))) =
      Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / 2)) +
      ∑ m ∈ Finset.Icc 3 N,
        Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (m : ℝ))) := by
    rw [h23]
    have h := (Finset.add_sum_Ioc_eq_sum_Icc
      (f := fun m : ℕ => Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (m : ℝ)))) hN2).symm
    simpa using h
  linarith only [hpsi_full, hth_full, hth_sq, hsplit1, hsplit2, hcheb, hcheb_split]
theorem psi_sub_theta_ap_bounds {q a x : ℕ}
    (hq : q ∈ oddComps105) (ha : a < q) (hcop : a.Coprime q) (hx : 10 ^ 12 ≤ x) :
    0 ≤ psiAP (x : ℝ) q a - thetaAP x q a ∧
    psiAP (x : ℝ) q a - thetaAP x q a ≤ (resPenNum q : ℝ) / 1000000 * Real.sqrt (x : ℝ) := by
  have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  obtain ⟨hq3, _, _, _, hq'3, _, hq'_dvd, _, _, _, hres_le⟩ := oddComps105_props q hq
  set q' : ℕ := effMod q
  have hq'pos : 0 < q' := by omega
  have hpsi_eq := (sum_range_modEq_eq_psiAP x q a).symm
  have hdiff_eq : psiAP (x : ℝ) q a - thetaAP x q a =
      ∑ k ∈ (Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k := by
    rw [hpsi_eq, thetaAP]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range (x + 1)).filter (fun k => k % q = a % q)) Nat.Prime
      (fun k => ArithmeticFunction.vonMangoldt k)).symm
    have hp_eq : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % q = a % q)).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ (Finset.range (x + 1)).filter (fun k => k % q = a % q ∧ Nat.Prime k), Real.log (k : ℝ) := by
      rw [Finset.filter_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hk).2.2
    have hnp_eq : ∑ k ∈ ((Finset.range (x + 1)).filter (fun k => k % q = a % q)).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ (Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt k := by
      rw [Finset.filter_filter]
      have hsub : (Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k) ⊆
          (Finset.range (x + 1)).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hm, hp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2), hp⟩
      symm
      refine Finset.sum_subset hsub ?_
      intro k hk hnot
      rcases Finset.mem_filter.mp hk with ⟨hm, hp⟩
      have hle : k ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hk0 : k = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, hle⟩, hp⟩)
      subst hk0; simp
    linarith only [hsplit, hp_eq, hnp_eq]
  refine ⟨by rw [hdiff_eq]; exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  let isSqP (k : ℕ) : Prop := (Nat.sqrt k).Prime ∧ (Nat.sqrt k) ^ 2 = k
  have hsplit_np := (Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k)) isSqP
    (fun k => ArithmeticFunction.vonMangoldt k)).symm
  set Psq : Finset ℕ := (Finset.Icc 1 (Nat.sqrt x)).filter (fun p => p.Prime ∧ (p ^ 2) % q = a % q)
  have hpart2_eq : ∑ k ∈ ((Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k)).filter isSqP,
      ArithmeticFunction.vonMangoldt k = ∑ p ∈ Psq, Real.log (p : ℝ) := by
    symm
    refine Finset.sum_bij (fun p _ => p ^ 2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpp, hmod⟩
      rcases Finset.mem_Icc.mp hI with ⟨hp1, hpsq⟩
      have hp2_le : p ^ 2 ≤ x := by
        have h1 : p ^ 2 ≤ Nat.sqrt x * Nat.sqrt x := by
          simpa [sq] using Nat.mul_le_mul hpsq hpsq
        exact h1.trans (Nat.sqrt_le x)
      have hnp2 : ¬ (p ^ 2).Prime := by
        intro hpr
        have hdvd : p ∣ p ^ 2 := ⟨p, by ring⟩
        rcases hpr.eq_one_or_self_of_dvd p hdvd with h1 | hself
        · exact hpp.ne_one h1
        · have hp2 : 2 ≤ p := hpp.two_le; nlinarith only [hself, hp2]
      have hsqrt_p2 : Nat.sqrt (p ^ 2) = p := by rw [sq]; exact Nat.sqrt_eq p
      have his : isSqP (p ^ 2) := by
        change (Nat.sqrt (p ^ 2)).Prime ∧ (Nat.sqrt (p ^ 2)) ^ 2 = p ^ 2
        rw [hsqrt_p2]; exact ⟨hpp, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith only [hp1], hp2_le⟩, hmod, hnp2⟩, his⟩
    · intro p1 _ p2 _ h
      exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk1, hsp, hsqk⟩
      rcases Finset.mem_filter.mp hk1 with ⟨hI, hmod, _⟩
      refine ⟨Nat.sqrt k, ?_, hsqk⟩
      have hle : Nat.sqrt k ≤ Nat.sqrt x := Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hI).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsp.pos, hle⟩, hsp, ?_⟩
      rwa [hsqk]
    · intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num), ArithmeticFunction.vonMangoldt_apply_prime hpp]
  set R : Finset ℕ := (Finset.range q').filter (fun r => r.Coprime q' ∧ (r * r) % q' = a % q')
  have hmaps : ∀ p ∈ Psq, p % q' ∈ R := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, _, hmod⟩
    have hme : Nat.ModEq q' (p ^ 2) a := (show Nat.ModEq q (p ^ 2) a from hmod).of_dvd hq'_dvd
    have hmod' : (p ^ 2) % q' = a % q' := hme
    have hmul_mod : ((p % q') * (p % q')) % q' = a % q' := by
      rw [← Nat.mul_mod, ← sq, hmod']
    have ha_cop' : a.Coprime q' := hcop.coprime_dvd_right hq'_dvd
    have hp2_cop' : (p ^ 2).Coprime q' := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod', ← Nat.gcd_rec, Nat.gcd_comm]
      exact ha_cop'.gcd_eq_one
    have hp_cop' : p.Coprime q' := (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) p q').mp hp2_cop'
    have hpm_cop' : (p % q').Coprime q' := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hp_cop'.gcd_eq_one
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq'pos), hpm_cop', hmul_mod⟩
  have hR_card : R.card ≤ sqRootCapEff q := effMod_sqRootCap_spec q hq a ha hcop
  set y : ℝ := Real.sqrt (x : ℝ)
  have hy6 : (1000000 : ℝ) ≤ y := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num; omega
  have hy0 : 0 < y := by linarith only [hy6]
  have hpart2_le : ∑ p ∈ Psq, Real.log (p : ℝ) ≤
      (sqRootCapEff q : ℝ) * (1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) * y := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hper_r : ∀ r ∈ R, ∑ p ∈ Psq.filter (fun p => p % q' = r), Real.log (p : ℝ) ≤
        (1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) * y := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_lt, hr_cop, _⟩
      have hr_lt' : r < q' := Finset.mem_range.mp hr_lt
      have hsub : Psq.filter (fun p => p % q' = r) ⊆
          (Finset.Icc 1 ⌊y⌋₊).filter (fun n => Nat.ModEq q' n r) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpr⟩
        rcases Finset.mem_filter.mp hpP with ⟨hI, _, _⟩
        rw [floor_sqrt_natCast]
        refine Finset.mem_filter.mpr ⟨hI, ?_⟩
        change p % q' = r % q'
        rw [hpr, Nat.mod_eq_of_lt hr_lt']
      have hle_psi : ∑ p ∈ Psq.filter (fun p => p % q' = r), Real.log (p : ℝ) ≤ psiAP y q' r := by
        have hcongr : ∑ p ∈ Psq.filter (fun p => p % q' = r), Real.log (p : ℝ) =
            ∑ p ∈ Psq.filter (fun p => p % q' = r), ArithmeticFunction.vonMangoldt p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1).symm
        rw [hcongr]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH y q' r (by linarith only [hy6]) hq'3 hr_cop
      have hgm_hi : psiAP y q' r ≤ y / (q'.totient : ℝ) + rhsBound y q' := by
        change |psiAP y q' r - y / (q'.totient : ℝ)| ≤ rhsBound y q' at hgm
        linarith only [(abs_le.mp hgm).2]
      have hrel := rhsBound_le_gmRelHi hq'3 hy6
      have hrew : y / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000 * y =
          (1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) * y := by ring
      linarith only [hle_psi, hgm_hi, hrel, hrew]
    have hsum_r : ∑ r ∈ R, ∑ p ∈ Psq.filter (fun p => p % q' = r), Real.log (p : ℝ) ≤
        (R.card : ℝ) * ((1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) * y) := by
      calc ∑ r ∈ R, ∑ p ∈ Psq.filter (fun p => p % q' = r), Real.log (p : ℝ)
          ≤ ∑ _r ∈ R, ((1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) * y) :=
            Finset.sum_le_sum hper_r
        _ = (R.card : ℝ) * ((1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) * y) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_R : (R.card : ℝ) ≤ (sqRootCapEff q : ℝ) := by exact_mod_cast hR_card
    have hmul := mul_le_mul_of_nonneg_right hcard_R
      (show 0 ≤ (1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) * y by positivity)
    linarith only [hsum_r, hmul]
  set P3 : Finset ℕ := (Finset.Icc 1 x).filter (fun k => ¬ Nat.Prime k ∧ ¬ isSqP k)
  have hpart3_le : ∑ k ∈ ((Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k)).filter (fun k => ¬ isSqP k),
      ArithmeticFunction.vonMangoldt k ≤ (22200 : ℝ) / 1000000 * y := by
    have hsub : ((Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k)).filter (fun k => ¬ isSqP k) ⊆ P3 := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hk1, hnsq⟩
      rcases Finset.mem_filter.mp hk1 with ⟨hI, _, hnp⟩
      exact Finset.mem_filter.mpr ⟨hI, hnp, hnsq⟩
    have hle_P3 : ∑ k ∈ ((Finset.Icc 1 x).filter (fun k => k % q = a % q ∧ ¬ Nat.Prime k)).filter (fun k => ¬ isSqP k),
        ArithmeticFunction.vonMangoldt k ≤ ∑ k ∈ P3, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hP3_sum : ∑ k ∈ P3, ArithmeticFunction.vonMangoldt k =
        ∑ m ∈ Finset.Icc 3 ⌊Real.log (x : ℝ) / Real.log 2⌋₊,
          Chebyshev.theta ((x : ℝ) ^ ((1 : ℝ) / (m : ℝ))) :=
      sum_nonprime_nonsq_eq_ge3 x (by omega)
    exact hle_P3.trans (hP3_sum.le.trans (sum_ge3_theta_le hx))
  have hph_pos : 0 < q'.totient := Nat.totient_pos.mpr hq'pos
  have hcd_sr := ceilDiv_spec (a := sqRootCapEff q * 10 ^ 6) (b := q'.totient) hph_pos
  have hsr_div : (sqRootCapEff q : ℝ) / (q'.totient : ℝ) ≤
      (ceilDiv (sqRootCapEff q * 10 ^ 6) q'.totient : ℝ) / 1000000 := by
    push_cast at hcd_sr
    have h1 := div_le_div_of_nonneg_right hcd_sr (by norm_num : (0 : ℝ) ≤ 1000000)
    linarith only [h1, show ((sqRootCapEff q : ℝ) * 10 ^ 6 / (q'.totient : ℝ)) / 1000000 =
        (sqRootCapEff q : ℝ) / (q'.totient : ℝ) by ring]
  have hres_R : (ceilDiv (sqRootCapEff q * 10 ^ 6) q'.totient : ℝ) / 1000000 +
      (sqRootCapEff q : ℝ) * ((gmRelHi1e6 q' : ℝ) / 1000000) + (22200 : ℝ) / 1000000 ≤
      (resPenNum q : ℝ) / 1000000 := by
    have hnat : ((ceilDiv (sqRootCapEff q * 10 ^ 6) q'.totient +
        sqRootCapEff q * gmRelHi1e6 q' + 22200 : ℕ) : ℝ) ≤ (resPenNum q : ℝ) := by
      exact_mod_cast hres_le
    push_cast at hnat
    linarith only [hnat]
  have hcoef : (sqRootCapEff q : ℝ) * (1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) +
      (22200 : ℝ) / 1000000 ≤ (resPenNum q : ℝ) / 1000000 := by
    have hrew : (sqRootCapEff q : ℝ) * (1 / (q'.totient : ℝ) + (gmRelHi1e6 q' : ℝ) / 1000000) =
        (sqRootCapEff q : ℝ) / (q'.totient : ℝ) + (sqRootCapEff q : ℝ) * ((gmRelHi1e6 q' : ℝ) / 1000000) := by ring
    linarith only [hsr_div, hres_R, hrew]
  have hmul := mul_le_mul_of_nonneg_right hcoef hy0.le
  rw [hdiff_eq, hsplit_np, hpart2_eq]
  linarith only [hpart2_le, hpart3_le, hmul]
private lemma avgQ_primeAvg_le {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hd105 : d ≤ 105)
    (hnum_nn : 0 ≤ ∑ f ∈ d.divisors,
      if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) :
    (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / (d.totient : ℝ) ≤ (avgQHi1e6 d : ℝ) / 10 ^ 6 ∧
    primePoleSum d / (d.totient : ℝ) ≤ (primeAvgHi1e6 d : ℝ) / 10 ^ 6 := by
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  constructor
  · have hsum_le : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) ≤
        ((∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ) : ℤ) : ℝ) / 1000000 := by
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun f hf => ?_
      have hf1 : 1 ≤ f := Nat.pos_of_mem_divisors hf
      have hf105 : f ≤ 105 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hf)).trans hd105
      rw [(phiPrimComp_eq f hf1 hf105).symm]
      obtain ⟨hlo, hhi⟩ := logLo_le_log_le_logHi hf1
      split_ifs with hnn
      · push_cast
        have hnnR : (0 : ℝ) ≤ (phiPrimComp f : ℝ) := by exact_mod_cast hnn
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhi hnnR
      · push_cast
        have hnpR : (phiPrimComp f : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hnn)
        rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hlo hnpR
    set numZ : ℤ := ∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
    have htoNat : (numZ.toNat : ℝ) = (numZ : ℝ) := by
      have : (numZ.toNat : ℤ) = numZ := Int.toNat_of_nonneg hnum_nn
      exact_mod_cast this
    have hcd := ceilDiv_spec (a := numZ.toNat) (b := ph) (by omega)
    dsimp [avgQHi1e6]
    calc (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
        ≤ ((numZ : ℝ) / 1000000) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((numZ.toNat : ℝ) / (ph : ℝ)) / 10 ^ 6 := by rw [htoNat]; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv numZ.toNat ph : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
  · have hsum_le : primePoleSum d ≤
        ((∑ p ∈ d.divisors.filter Nat.Prime,
          if 2 < (divOut p 7 d).totient then
            ((divOut p 7 d).totient - 2) * logHi p *
              (ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
          else 0 : ℕ) : ℝ) / 10 ^ 12 := by
      unfold primePoleSum
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hp3_ge : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 3; norm_num at h; exact h
      have hp8_ge : (256 : ℝ) ≤ (p : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (by norm_num) hp2R 8; norm_num at h; exact h
      have hden1_pos : 0 < (131 / 100 : ℝ) * (p : ℝ) - 1 := by linarith only [hp2R]
      have hden2_pos : 0 < (p : ℝ) ^ 3 - 1 := by linarith only [hp3_ge]
      have hden3_pos : 0 < (p : ℝ) ^ 8 - 1 := by linarith only [hp8_ge]
      split_ifs with hgt2
      · push_cast
        have hlogp := (logLo_le_log_le_logHi (n := p) (by omega)).2
        have hs1 := ceilDiv_spec (a := 1227 * 10 ^ 6) (b := 10 * (131 * p - 100)) (by omega)
        have hs2 := ceilDiv_spec (a := 573 * 10 ^ 6) (b := 1000 * (p ^ 3 - 1)) (by
          have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3; omega)
        have hs3 := ceilDiv_spec (a := (937 + 1747) * 10 ^ 6) (b := 1000 * (p ^ 8 - 1)) (by
          have : 2 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp2 8; omega)
        have he1 : (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) =
            ((1227 * 10 ^ 6 : ℕ) : ℝ) / ((10 * (131 * p - 100) : ℕ) : ℝ) / 10 ^ 6 := by
          have hsub : ((131 * p - 100 : ℕ) : ℝ) = 131 * (p : ℝ) - 100 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hne : (131 : ℝ) * (p : ℝ) - 100 ≠ 0 := by linarith only [hp2R]
          push_cast; rw [hsub]; field_simp [hne]; ring
        have he2 : (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) =
            ((573 * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 3 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
          have hsub : ((p ^ 3 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 3 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden2_pos.ne']; ring
        have he3 : ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) =
            (((937 + 1747) * 10 ^ 6 : ℕ) : ℝ) / ((1000 * (p ^ 8 - 1) : ℕ) : ℝ) / 10 ^ 6 := by
          have h1 : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p (by omega)
          have hsub : ((p ^ 8 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 8 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
          push_cast; rw [hsub]; field_simp [hden3_pos.ne']; ring
        have hs_comb :
            (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) ≤
            ((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
             (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
             (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6 := by
          rw [he1, he2, he3]; linarith only [hs1, hs2, hs3]
        have hs_nn : 0 ≤ (1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
            (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) + ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by positivity
        have hmul := mul_le_mul hlogp hs_comb hs_nn (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) ((divOut p 7 d).totient - 2))
        linarith only [hmul2, show (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (((logHi p : ℝ) / 1000000) *
            (((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
              (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
              (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 6)) =
            (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (logHi p : ℝ) *
              ((ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) : ℝ) +
               (ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) : ℝ) +
               (ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)) : ℝ)) / 10 ^ 12 by ring]
      · simp
    set totP : ℕ := ∑ p ∈ d.divisors.filter Nat.Prime,
      if 2 < (divOut p 7 d).totient then
        ((divOut p 7 d).totient - 2) * logHi p *
          (ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
           ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
           ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1)))
      else 0
    have hcd := ceilDiv_spec (a := totP) (b := ph * 10 ^ 6) (by positivity)
    dsimp [primeAvgHi1e6]
    calc primePoleSum d / φ ≤ ((totP : ℝ) / 10 ^ 12) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
      _ = ((totP : ℝ) / ((ph * 10 ^ 6 : ℕ) : ℝ)) / 10 ^ 6 := by push_cast; dsimp [φ, ph]; ring
      _ ≤ (ceilDiv totP (ph * 10 ^ 6) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
private lemma slabsContiguous_le {L : List (ℕ × ℕ × ℕ)} {cur top : ℕ}
    (h : slabsContiguous L cur top = true) : ∀ s ∈ L, cur ≤ s.1 := by
  induction L generalizing cur with
  | nil => intro s hs; simp at hs
  | cons hd tl ih =>
    rcases hd with ⟨xl, xr, r6⟩
    simp only [slabsContiguous, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, hlt⟩, htl⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact le_rfl
    · exact hlt.le.trans (ih htl s hmem)
private lemma exists_slab_of_contiguous {L : List (ℕ × ℕ × ℕ)} {cur top n : ℕ}
    (h : slabsContiguous L cur top = true) (hne : L ≠ []) (hlo : cur ≤ n) (hhi : n ≤ top) :
    ∃ s ∈ L, s.1 ≤ n ∧ n ≤ s.2.1 := by
  induction L generalizing cur with
  | nil => exact absurd rfl hne
  | cons hd tl ih =>
    rcases hd with ⟨xl, xr, r6⟩
    simp only [slabsContiguous, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, hlt⟩, htl⟩
    by_cases hle : n ≤ xr
    · exact ⟨(xl, xr, r6), List.mem_cons_self .., hlo, hle⟩
    · cases tl with
      | nil =>
        simp only [slabsContiguous, beq_iff_eq] at htl
        omega
      | cons hd2 tl2 =>
        obtain ⟨s, hs, h1, h2⟩ := ih htl (List.cons_ne_nil _ _) (by omega)
        exact ⟨s, List.mem_cons_of_mem _ hs, h1, h2⟩
private lemma exists_slab_ge {L : List (ℕ × ℕ × ℕ)} {cur top cut n : ℕ}
    (h : slabsContiguous L cur top = true) (hcut : cut ∈ L.map Prod.fst)
    (hlo : cut ≤ n) (hhi : n ≤ top) :
    ∃ s ∈ L, cut ≤ s.1 ∧ s.1 ≤ n ∧ n ≤ s.2.1 := by
  induction L generalizing cur with
  | nil => simp at hcut
  | cons hd tl ih =>
    rcases hd with ⟨xl, xr, r6⟩
    simp only [slabsContiguous, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, hlt⟩, htl⟩
    rcases List.mem_cons.mp hcut with heq | hmem
    · dsimp only at heq
      subst heq
      by_cases hle : n ≤ xr
      · exact ⟨(cut, xr, r6), List.mem_cons_self .., le_rfl, hlo, hle⟩
      · cases tl with
        | nil =>
          simp only [slabsContiguous, beq_iff_eq] at htl
          omega
        | cons hd2 tl2 =>
          obtain ⟨s, hs, h1, h2⟩ := exists_slab_of_contiguous htl (List.cons_ne_nil _ _) (by omega) hhi
          exact ⟨s, List.mem_cons_of_mem _ hs, hlt.le.trans (slabsContiguous_le htl s hs), h1, h2⟩
    · obtain ⟨s, hs, hc, h1, h2⟩ := ih htl hmem
      exact ⟨s, List.mem_cons_of_mem _ hs, hc, h1, h2⟩
private lemma slab_region_theta_bound (hGRH : GRHHyp) {d a n : ℕ}
    (hd_mem : d ∈ oddComps105) (ha_lt : a < d) (ha : Nat.Coprime a d)
    (hn_lo : highCut d ≤ n) (hn_hi : n ≤ 110000000000000) :
    |thetaAP n d a - (n : ℝ) / (d.totient : ℝ)| ≤ rhsTheta (n : ℝ) := by
  obtain ⟨hd3, hd105, hdmod, _, _, _, _, hcut13, hcut_mem, _, _⟩ := oddComps105_props d hd_mem
  have : NeZero d := ⟨by omega⟩
  have hodd : Odd d := Nat.odd_iff.mpr hdmod
  obtain ⟨⟨xl, xr, r6⟩, hslab_mem, hcut_xl, hxl_n, hn_xr⟩ :=
    exists_slab_ge slabsContiguous_ok hcut_mem hn_lo hn_hi
  dsimp only at hcut_xl hxl_n hn_xr
  have hxl13 : 10 ^ 13 ≤ xl := hcut13.trans hcut_xl
  have hchk := checkAllSlabs_true (xl, xr, r6) hslab_mem d hd_mem hcut_xl
  simp only [checkSlabTheta, decide_eq_true_eq] at hchk
  obtain ⟨hpf_card, hr6_pos, hr6_pow, hnum_nn, hL_ok, hZ_ok, herr_ok⟩ := hchk
  have hpf3 : d.primeFactors.card ≤ 3 := by
    have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]; tauto
    rwa [hpf_eq]
  set x : ℝ := (n : ℝ)
  have hx13 : (10 ^ 13 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (hxl13.trans hxl_n)
  have hx0 : 0 < x := by linarith only [hx13]
  have hmain := psiAP_abs_le_of_all_hadamard hGRH hd3 hodd hd105 hpf3 ha hx13
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x := (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) := (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  obtain ⟨hQ_le, hP_le⟩ := avgQ_primeAvg_le hd3 hd105 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ =>
      Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le
  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by
        have : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
        push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) :=
        (Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))).trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ105 : φ ≤ 105 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd105
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx13])
      have h1 : 4 * φ / Real.sqrt x ≤ 420 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 420 / Real.sqrt x := by gcongr; linarith only [hφ105]
          _ ≤ 420 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)
  set Q_hi : ℕ := avgQHi1e6 d
  set P_hi : ℕ := primeAvgHi1e6 d
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole + P_hi - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)) (by positivity)
      have hcd := ceilDiv_spec (a := 159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (b := 10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' := div_le_div_of_nonneg_right hcd1 (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := ceilDiv_spec (a := 628000 * Q_hi) (b := 10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' := div_le_div_of_nonneg_right hcd1 (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := ceilDiv_spec (a := 6688676) (b := ph) (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) + (P_hi : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole + P_hi := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole + P_hi - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]; dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]
  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right (by linarith only [hδ_hi]) (by positivity)
    have hcd := ceilDiv_spec (a := 55 * c * Z_core_N) (b := 100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' := div_le_div_of_nonneg_right hcd (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.17 + 8 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50170000 + 8 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log hx0 hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.17 + 8 * Real.log x) / Real.sqrt x ≤ (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.17 + 8 * Real.log x) / Real.sqrt x
          ≤ (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := ceilDiv_spec (a := 50170000 + 8 * logHi xr) (b := sx_lo) hsx_lo_pos
    push_cast at hcd
    have hcd' := div_le_div_of_nonneg_right hcd (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
    linarith only [h1, hcd', show (50.17 + 8 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50170000 + 8 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := ceilDiv_spec (a := 4800000 * c) (b := sx_lo) hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' := div_le_div_of_nonneg_right hcd (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
  have hlogxl_ge6 : (6 : ℝ) ≤ Real.log (xl : ℝ) := by
    have h1 : (729 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 729 ≤ xl)
    have h6 : (6 : ℝ) ≤ Real.log 729 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have he6 : Real.exp 6 ≤ (3 : ℝ) ^ 6 := by
        rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
      linarith only [he6]
    exact h6.trans (Real.log_le_log (by norm_num) h1)
  have htheta_pen_le : Real.log 4 + 2 * x ^ (1 / 3 : ℝ) * Real.log x / Real.sqrt x ≤
      ((1386295 + ceilDiv (200 * logHi xl) r6 : ℕ) : ℝ) / 10 ^ 6 := by
    have hlog4_hi : Real.log 4 ≤ 1386295 / 10 ^ 6 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    have hr6_le : (r6 : ℝ) / 100 ≤ (xl : ℝ) ^ (1 / 6 : ℝ) := by
      have hr6_powR : ((r6 : ℝ) / 100) ^ 6 ≤ (xl : ℝ) := by
        have h := (show ((r6 ^ 6 : ℕ) : ℝ) ≤ ((xl * 10 ^ 12 : ℕ) : ℝ) by exact_mod_cast hr6_pow)
        push_cast at h; linarith only [h]
      by_contra hlt
      push Not at hlt
      have h6 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by exact_mod_cast hxl0.le) _) (by norm_num : 6 ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hxl0.le)] at h6
      norm_num at h6
      linarith only [h6, hr6_powR]
    have hanti6 := log_div_rpow_antitone (α := 1 / 6) (by norm_num) (by exact_mod_cast hxl0)
      (by norm_num; exact hlogxl_ge6) hxl_x
    have hrew : 2 * x ^ (1 / 3 : ℝ) * Real.log x / Real.sqrt x = 2 * (Real.log x / x ^ (1 / 6 : ℝ)) := by
      have hpow : x ^ (1 / 3 : ℝ) / Real.sqrt x = 1 / x ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0, show (1 / 3 : ℝ) - 1 / 2 = -(1 / 6 : ℝ) by norm_num,
          Real.rpow_neg hx0.le, ← one_div]
      calc 2 * x ^ (1 / 3 : ℝ) * Real.log x / Real.sqrt x
          = 2 * ((x ^ (1 / 3 : ℝ) / Real.sqrt x) * Real.log x) := by ring
        _ = 2 * (Real.log x / x ^ (1 / 6 : ℝ)) := by rw [hpow]; ring
    have hr6R_pos : (0 : ℝ) < (r6 : ℝ) := by exact_mod_cast hr6_pos
    have hlogxl_hi' : Real.log (xl : ℝ) ≤ (logHi xl : ℝ) / 10 ^ 6 := by linarith only [hlogxl_hi]
    have hdiv6 : Real.log (xl : ℝ) / (xl : ℝ) ^ (1 / 6 : ℝ) ≤ ((logHi xl : ℝ) / 10 ^ 6) / ((r6 : ℝ) / 100) := by
      calc Real.log (xl : ℝ) / (xl : ℝ) ^ (1 / 6 : ℝ)
          ≤ ((logHi xl : ℝ) / 10 ^ 6) / (xl : ℝ) ^ (1 / 6 : ℝ) :=
            div_le_div_of_nonneg_right hlogxl_hi' (Real.rpow_nonneg (by exact_mod_cast hxl0.le) _)
        _ ≤ ((logHi xl : ℝ) / 10 ^ 6) / ((r6 : ℝ) / 100) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hr6_le
    have hcd := ceilDiv_spec (a := 200 * logHi xl) (b := r6) hr6_pos
    push_cast at hcd ⊢
    have hcd' := div_le_div_of_nonneg_right hcd (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
    have h2eq : 2 * (((logHi xl : ℝ) / 10 ^ 6) / ((r6 : ℝ) / 100)) =
        ((200 * (logHi xl : ℝ)) / (r6 : ℝ)) / 10 ^ 6 := by field_simp [hr6R_pos.ne']; ring
    rw [hrew]
    linarith only [hlog4_hi, hanti6, hdiv6, hcd', h2eq]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3360 * Real.log x) := by
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := by linarith only [hlogxl_ge6]
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; linarith only [hlogxl_ge6]) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) * ((3360 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3360 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3360 * Real.log x) := by
      rw [mul_comm 3360 (Real.log (xl : ℝ)), mul_comm 3360 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50170000 + 8 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 +
      (resPenNum d : ℝ) / 10 ^ 6 +
      ((1386295 + ceilDiv (200 * logHi xl) r6 : ℕ) : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50170000 + 8 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) +
        resPenNum d + (1386295 + ceilDiv (200 * logHi xl) r6) : ℕ) : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.17 + 8 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) +
      (resPenNum d : ℝ) / 1000000 + (Real.log 4 + 2 * x ^ (1 / 3 : ℝ) * Real.log x / Real.sqrt x) ≤
      Real.sqrt x / (3360 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, htheta_pen_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3360 * Real.log x)) = x / (3360 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt hx0.le]
  have hth_eq : Real.sqrt x * (Real.log 4 + 2 * x ^ (1 / 3 : ℝ) * Real.log x / Real.sqrt x) =
      Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    field_simp [hsx_pos.ne']
  have hpsi_rhs : |psiAP x d a - x / φ| + (resPenNum d : ℝ) / 1000000 * Real.sqrt x ≤ rhsTheta x := by
    unfold rhsTheta
    linarith only [hmain, hfinal, hsq_eq, hth_eq]
  obtain ⟨hdiff_nn, hdiff_le⟩ := psi_sub_theta_ap_bounds hd_mem ha_lt ha (by omega : 10 ^ 12 ≤ n)
  rcases abs_le.mp (show |psiAP x d a - x / φ| ≤ rhsTheta x - (resPenNum d : ℝ) / 1000000 * Real.sqrt x by
    linarith only [hpsi_rhs]) with ⟨hlo_p, hhi_p⟩
  rw [abs_le]
  have hpen_nn : 0 ≤ (resPenNum d : ℝ) / 1000000 * Real.sqrt x := by positivity
  exact ⟨by linarith only [hlo_p, hdiff_le], by linarith only [hhi_p, hdiff_nn, hpen_nn]⟩
private lemma tail_theta_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd_mem : d ∈ oddComps105) (ha_lt : a < d) (ha : Nat.Coprime a d) (hn : 110000000000000 ≤ n) :
    |thetaAP n d a - (n : ℝ) / (d.totient : ℝ)| ≤ rhsTheta (n : ℝ) := by
  obtain ⟨hd3, hd105, _, _, _, _, _, _, _, hres600, _⟩ := oddComps105_props d hd_mem
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (110000000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 110000000000000) (by norm_num)
  have hlogx0_lo : (32.331 : ℝ) ≤ Real.log x0 := by
    have h1 : 32331491 ≤ logLo 110000000000000 := by decide +kernel
    have h1R : (32331491 : ℝ) ≤ (logLo 110000000000000 : ℝ) := by exact_mod_cast h1
    have h2 : (logLo 110000000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1R, h2]
  have hlogx0_hi : Real.log x0 ≤ (32.332 : ℝ) := by
    have h1 : logHi 110000000000000 ≤ 32331542 := by decide +kernel
    have h1R : (logHi 110000000000000 : ℝ) ≤ 32331542 := by exact_mod_cast h1
    have h2 : Real.log x0 ≤ (logHi 110000000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1R, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.654 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (105 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd105)
    have h2 := (logLo_le_log_le_logHi (n := 105) (by norm_num)).2
    have h3 : logHi 105 ≤ 4653970 := by decide +kernel
    have h3R : (logHi 105 : ℝ) ≤ 4653970 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  have hsqx0 : (10488088 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 32.332 / 10488088 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 32.332 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / 10488088 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 32.332 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 2 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / 10488088 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 32.332 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 3 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (32.332 ^ 3 / 10488088) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.654 * (32.332 ^ 2 / 10488088) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.654 * (32.332 ^ 2 / 10488088) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.654 * (32.332 ^ 2 / 10488088)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.654 * (32.332 ^ 2 / 10488088)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (76 / 100 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (76 / 100 : ℝ) * (32.332 ^ 2 / 10488088) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2) * (Real.log x / Real.sqrt x) ≤
      ((1 / 2 : ℝ) * 4.654 + 2) * (32.332 / 10488088) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) + 2 ≤ (1 / 2 : ℝ) * 4.654 + 2 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  have hratio : 3360 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (76 / 100 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2) * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4]
  have hr6_218 : (218 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h6 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx_pos.le _) (by norm_num : 6 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le] at h6
    norm_num at h6
    linarith only [h6, hx0_le]
  have hcbrt_le : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ (1 / 100 : ℝ) * Real.sqrt x * Real.log x := by
    have hpow : x ^ (1 / 3 : ℝ) = Real.sqrt x / x ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos]
      congr 1; norm_num
    have hdiv : 2 / x ^ (1 / 6 : ℝ) ≤ 1 / 100 := by
      calc 2 / x ^ (1 / 6 : ℝ) ≤ 2 / 218 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr6_218
        _ ≤ 1 / 100 := by norm_num
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Real.sqrt_nonneg x) hlogx_pos.le)
    linarith only [hmul, show 2 * (Real.sqrt x / x ^ (1 / 6 : ℝ)) * Real.log x =
        (2 / x ^ (1 / 6 : ℝ)) * (Real.sqrt x * Real.log x) by ring]
  have hconst_le : (resPenNum d : ℝ) / 1000000 + Real.log 4 ≤ 2 := by
    have h1 : (resPenNum d : ℝ) / 1000000 ≤ 6 / 10 := by
      have : (resPenNum d : ℝ) ≤ 600000 := by exact_mod_cast hres600
      linarith only [this]
    have h2 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_lt_d9, h1, h2]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (3360 : ℝ) * Real.log x := by positivity
  have htot_le :
      Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (76 / 100 : ℝ) * Real.log x + ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2)) ≤
      x / ((3360 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hlhs : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (76 / 100 : ℝ) * Real.log x + ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2)) * ((3360 : ℝ) * Real.log x) =
        x * (3360 * ((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (76 / 100 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          ((1 / 2 : ℝ) * Real.log (d : ℝ) + 2) * (Real.log x / Real.sqrt x))) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  have hpsi_rhs : |psiAP x d a - x / (d.totient : ℝ)| + (resPenNum d : ℝ) / 1000000 * Real.sqrt x ≤ rhsTheta x := by
    unfold rhsTheta
    have hgm' : |psiAP x d a - x / (d.totient : ℝ)| ≤
        Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
          Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := hgm
    have hc_mul := mul_le_mul_of_nonneg_left hconst_le hsqx_pos.le
    linarith only [hgm', hcbrt_le, hc_mul, htot_le]
  obtain ⟨hdiff_nn, hdiff_le⟩ := psi_sub_theta_ap_bounds hd_mem ha_lt ha (by omega : 10 ^ 12 ≤ n)
  rcases abs_le.mp (show |psiAP x d a - x / (d.totient : ℝ)| ≤
      rhsTheta x - (resPenNum d : ℝ) / 1000000 * Real.sqrt x by linarith only [hpsi_rhs]) with ⟨hlo_p, hhi_p⟩
  rw [abs_le]
  have hpen_nn : 0 ≤ (resPenNum d : ℝ) / 1000000 * Real.sqrt x := by positivity
  exact ⟨by linarith only [hlo_p, hdiff_le], by linarith only [hhi_p, hdiff_nn, hpen_nn]⟩
theorem theta_high_band {q a x : ℕ}
    (hq : q ∈ oddComps105) (ha : a < q) (hcop : a.Coprime q) (hx : highCut q ≤ x) :
    |thetaAP x q a - (x : ℝ) / (q.totient : ℝ)| ≤ rhsTheta (x : ℝ) := by
  have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  by_cases htop : 110000000000000 ≤ x
  · exact tail_theta_bound_of_grh hGRH hq ha hcop htop
  · exact slab_region_theta_bound hGRH hq ha hcop hx (by omega)
theorem theta_of_psi_low {q a x : ℕ}
    (hq : q ∈ oddComps105) (ha : a < q) (hcop : a.Coprime q) (hx : 10 ^ 12 ≤ x)
    (hlo : (x : ℝ) / (q.totient : ℝ) - (rhsTheta (x : ℝ) - (resPenNum q : ℝ) / 1000000 * Real.sqrt (x : ℝ)) ≤ psiAP (x : ℝ) q a)
    (hhi : psiAP (x : ℝ) q a ≤ (x : ℝ) / (q.totient : ℝ) + rhsTheta (x : ℝ)) :
    |thetaAP x q a - (x : ℝ) / (q.totient : ℝ)| ≤ rhsTheta (x : ℝ) := by
  obtain ⟨hdiff_nn, hdiff_le⟩ := psi_sub_theta_ap_bounds hq ha hcop hx
  rw [abs_le]
  exact ⟨by linarith only [hlo, hdiff_le], by linarith only [hhi, hdiff_nn]⟩
end
end Task4791Analytic
