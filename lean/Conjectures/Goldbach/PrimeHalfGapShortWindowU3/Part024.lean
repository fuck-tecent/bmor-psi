import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan

/- HuaLinearVaughan. Adapted from Hua1938WaringGoldbachFivePrimeSquares, including a linear phase. -/
section
namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate
noncomputable section
private lemma vaughanCoeffB_one (U : ℕ) (hU : 1 ≤ U) : vaughanCoeffB U 1 = 1 := by
  unfold vaughanCoeffB
  have h : (1 : ℕ).divisors.filter (fun d => d ≤ U) = {1} := by
    ext d
    simp only [Nat.divisors_one, mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hd; subst hd; exact ⟨rfl, hU⟩
  rw [h, Finset.sum_singleton]
  simp

private lemma vaughanCoeffB_eq_zero_of_le (U m : ℕ) (hm2 : 2 ≤ m) (hmU : m ≤ U) :
    vaughanCoeffB U m = 0 := by
  unfold vaughanCoeffB
  have hfilt : m.divisors.filter (fun d => d ≤ U) = m.divisors := by
    ext d
    simp only [mem_filter, and_iff_left_iff_imp]
    intro hd
    exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hmU
  rw [hfilt]
  have hZ : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne (by omega : m ≠ 1)] at h
    have hrew : (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨x.2, hx'.1.symm⟩, hx'.2⟩
      · intro x hx y hy hxy
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hy' := Nat.mem_divisorsAntidiagonal.mp hy
        have hx1 : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => hx'.2 (by rw [← hx'.1, h0, zero_mul]))
        exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left hx1 (hx'.1.trans (hxy ▸ hy'.1.symm)))
      · intro d hd
        have hd' := Nat.mem_divisors.mp hd
        exact ⟨(d, m / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd'.1, hd'.2⟩, rfl⟩
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hx2 : x.2 ≠ 0 := fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero])
        simp [ArithmeticFunction.zeta_apply, hx2]
    rwa [hrew] at h
  have hR : (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
  rw [hR, hZ, Int.cast_zero]

private lemma vaughan_pointwise (U V n : ℕ) (hU : 1 ≤ U) (_hV : 1 ≤ V) (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n =
      (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) +
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m) -
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) := by
  have hn0 : n ≠ 0 := by omega
  
  let Pairs := (n.divisors.filter (fun d => d ≤ U)).sigma (fun d => (n / d).divisors)
  have hlog_expand : (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) =
      ∑ p ∈ Pairs, ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) *
        ArithmeticFunction.vonMangoldt p.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
  
  have hsplit := Finset.sum_filter_add_sum_filter_not Pairs (fun p => p.2 ≤ V)
    (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2)
  
  have hpartA : (∑ p ∈ Pairs.filter (fun p => p.2 ≤ V),
      ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) =
      ∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m := by
    have hrhsA : (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m) =
        ∑ x ∈ (n.divisors.filter (fun m => m ≤ U * V)).sigma
            (fun m => m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (x.1 / x.2) := by
      unfold vaughanCoeffA
      symm
      exact Finset.sum_sigma _ _ _
    rw [hrhsA]
    refine Finset.sum_bij (fun p _ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hrV⟩ := mem_filter.mp hp
      obtain ⟨hd, hr⟩ := mem_sigma.mp hP
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hdn
      have hr_dvd : p.2 ∣ n / p.1 := Nat.dvd_of_mem_divisors hr
      have hm_dvd : p.1 * p.2 ∣ n := by
        obtain ⟨t, ht⟩ := hr_dvd
        refine ⟨t, ?_⟩
        calc n = p.1 * (n / p.1) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = p.1 * (p.2 * t) := by rw [ht]
          _ = p.1 * p.2 * t := by ring
      have hd_pos : 0 < p.1 := Nat.pos_of_mem_divisors hdn
      have hr_pos : 0 < p.2 := Nat.pos_of_mem_divisors hr
      have hm0 : p.1 * p.2 ≠ 0 := (Nat.mul_pos hd_pos hr_pos).ne'
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩,
        Nat.mul_le_mul hdU hrV⟩, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, hm0⟩,
        hdU, by rw [Nat.mul_div_cancel_left p.2 hd_pos]; exact hrV⟩⟩
    · intro p hp q hq heq
      have h1 : p.1 = q.1 := congrArg Sigma.snd heq
      have hprod : p.1 * p.2 = q.1 * q.2 := congrArg Sigma.fst heq
      have hp1 : 0 < p.1 := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1
      have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1 (hprod.trans (by rw [h1]))
      cases p; cases q
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro x hx
      obtain ⟨hm, hd⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hmUV⟩ := mem_filter.mp hm
      obtain ⟨hdm, hdU, hmdV⟩ := mem_filter.mp hd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdm
      have hm_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hmn
      have hd_dvd_m : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdm
      have hd_dvd_n : x.2 ∣ n := hd_dvd_m.trans hm_dvd
      have hr_dvd : x.1 / x.2 ∣ n / x.2 := Nat.div_dvd_div hd_dvd_m hm_dvd
      have hnd0 : n / x.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos).ne'
      refine ⟨⟨x.2, x.1 / x.2⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hdU⟩,
        Nat.mem_divisors.mpr ⟨hr_dvd, hnd0⟩⟩, hmdV⟩, ?_⟩
      ext
      · change x.2 * (x.1 / x.2) = x.1
        exact Nat.mul_div_cancel' hd_dvd_m
      · rfl
    · intro p hp
      have hp1 : 0 < p.1 := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1
      change ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 =
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (p.1 * p.2 / p.1)
      rw [Nat.mul_div_cancel_left p.2 hp1]
  
  have hpartB : (∑ p ∈ Pairs.filter (fun p => ¬ p.2 ≤ V),
      ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) =
      ∑ m ∈ n.divisors.filter (fun m => V < n / m),
        vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m) := by
    have hrhs : (∑ m ∈ n.divisors.filter (fun m => V < n / m),
        vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) =
        ∑ x ∈ (n.divisors.filter (fun m => V < n / m)).sigma (fun m => m.divisors.filter (fun d => d ≤ U)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (n / x.1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      unfold vaughanCoeffB
      rw [Finset.sum_mul]
    rw [hrhs]
    refine Finset.sum_bij (fun p _ => (⟨n / p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hrgt⟩ := mem_filter.mp hp
      obtain ⟨hd, hr⟩ := mem_sigma.mp hP
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hdn
      have hr_dvd_nd : p.2 ∣ n / p.1 := Nat.dvd_of_mem_divisors hr
      have hr_dvd_n : p.2 ∣ n := hr_dvd_nd.trans (Nat.div_dvd_of_dvd hd_dvd)
      have hm_dvd : n / p.2 ∣ n := Nat.div_dvd_of_dvd hr_dvd_n
      have hr_pos : 0 < p.2 := Nat.pos_of_mem_divisors hr
      have hdiv_back : n / (n / p.2) = p.2 := Nat.div_div_self hr_dvd_n hn0
      have hd_dvd_m : p.1 ∣ n / p.2 := by
        obtain ⟨t, ht⟩ := hr_dvd_nd
        refine ⟨t, ?_⟩
        have h1 : n = p.2 * (p.1 * t) := by
          calc n = p.1 * (n / p.1) := (Nat.mul_div_cancel' hd_dvd).symm
            _ = p.1 * (p.2 * t) := by rw [ht]
            _ = p.2 * (p.1 * t) := by ring
        rw [h1, Nat.mul_div_cancel_left _ hr_pos]
      have hm0 : n / p.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hr_dvd_n) hr_pos).ne'
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩,
        by rw [hdiv_back]; omega⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_m, hm0⟩, hdU⟩⟩
    · intro p hp q hq heq
      have h1 : p.1 = q.1 := congrArg Sigma.snd heq
      have hm : n / p.2 = n / q.2 := congrArg Sigma.fst heq
      have hp_dvd : p.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hp).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1))
      have hq_dvd : q.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hq).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hq).1).1).1))
      have h2 : p.2 = q.2 := by
        have e1 := Nat.div_div_self hp_dvd hn0
        have e2 := Nat.div_div_self hq_dvd hn0
        rw [← e1, hm, e2]
      cases p; cases q
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro x hx
      obtain ⟨hm, hd⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hnmV⟩ := mem_filter.mp hm
      obtain ⟨hdm, hdU⟩ := mem_filter.mp hd
      have hm_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hmn
      have hd_dvd_m : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdm
      have hd_dvd_n : x.2 ∣ n := hd_dvd_m.trans hm_dvd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdm
      have hr_dvd_nd : n / x.1 ∣ n / x.2 := by
        obtain ⟨t, ht⟩ := hd_dvd_m
        refine ⟨t, ?_⟩
        have h1 : n = x.2 * (n / x.1 * t) := by
          calc n = x.1 * (n / x.1) := (Nat.mul_div_cancel' hm_dvd).symm
            _ = (x.2 * t) * (n / x.1) := by rw [ht]
            _ = x.2 * (n / x.1 * t) := by ring
        conv_lhs => rw [h1]
        rw [Nat.mul_div_cancel_left _ hd_pos]
      have hnd0 : n / x.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos).ne'
      refine ⟨⟨x.2, n / x.1⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hdU⟩,
        Nat.mem_divisors.mpr ⟨hr_dvd_nd, hnd0⟩⟩, by change ¬ (n / x.1 ≤ V); omega⟩, ?_⟩
      ext
      · change n / (n / x.1) = x.1
        exact Nat.div_div_self hm_dvd hn0
      · rfl
    · intro p hp
      have hp_dvd : p.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hp).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1))
      change ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 =
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (n / (n / p.2))
      rw [Nat.div_div_self hp_dvd hn0]
  
  have hpartB_split :
      (∑ m ∈ n.divisors.filter (fun m => V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) =
      (if V < n then ArithmeticFunction.vonMangoldt n else 0) +
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun m => V < n / m)) (fun m => m ≤ U)]
    congr 1
    · by_cases hVn : V < n
      · rw [ite_eq_left hVn]
        have h1mem : 1 ∈ (n.divisors.filter (fun m => V < n / m)).filter (fun m => m ≤ U) := by
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩, by simpa using hVn⟩, hU⟩
        rw [← Finset.add_sum_erase _ _ h1mem, vaughanCoeffB_one U hU, one_mul, Nat.div_one]
        have hrest0 : ∑ m ∈ ((n.divisors.filter (fun m => V < n / m)).filter (fun m => m ≤ U)).erase 1,
            vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m) = 0 := by
          refine Finset.sum_eq_zero (fun m hm => ?_)
          obtain ⟨hm1, hmf⟩ := mem_erase.mp hm
          obtain ⟨hmd, hmU⟩ := mem_filter.mp hmf
          have hmpos : 0 < m := Nat.pos_of_mem_divisors (mem_filter.mp hmd).1
          rw [vaughanCoeffB_eq_zero_of_le U m (by omega) hmU, zero_mul]
        rw [hrest0, add_zero]
      · rw [ite_eq_right hVn]
        refine Finset.sum_eq_zero (fun m hm => ?_)
        obtain ⟨hmd, hmU⟩ := mem_filter.mp hm
        obtain ⟨hdn, hnmV⟩ := mem_filter.mp hmd
        have hle : n / m ≤ n := Nat.div_le_self n m
        omega
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hd, hnm⟩, hnot⟩; exact ⟨hd, by omega, hnm⟩
      · rintro ⟨hd, hgt, hnm⟩; exact ⟨⟨hd, hnm⟩, by omega⟩
  have hL_split : ArithmeticFunction.vonMangoldt n =
      (if n ≤ V then ArithmeticFunction.vonMangoldt n else 0) +
      (if V < n then ArithmeticFunction.vonMangoldt n else 0) := by
    by_cases h : n ≤ V
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right h, ite_eq_left (by omega), zero_add]
  linarith

theorem vaughan_identity_weighted (P U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVP : U * V ≤ P) (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 P, (ArithmeticFunction.vonMangoldt n : ℂ) * f n) =
      (∑ n ∈ Icc 1 V, (ArithmeticFunction.vonMangoldt n : ℂ) * f n) +
      (∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * f (d * k)) -
      (∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
          ∑ k ∈ Icc 1 (P / m), f (m * k)) -
      (∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
            f (m * k)) := by
  have hVP : V ≤ P := (Nat.le_mul_of_pos_left V (by omega)).trans hUVP
  have hUP : U ≤ P := (Nat.le_mul_of_pos_right U (by omega)).trans hUVP
  have hre_point : ∀ n ∈ Icc 1 P,
      (ArithmeticFunction.vonMangoldt n : ℂ) * f n =
      (if n ≤ V then (ArithmeticFunction.vonMangoldt n : ℂ) * f n else 0) +
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) *
            f n) -
      (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
          (vaughanCoeffA U V m : ℂ) * f n) -
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ) *
            f n) := by
    intro n hn
    have hp := vaughan_pointwise U V n hU hV (mem_Icc.mp hn).1
    have hpC : (ArithmeticFunction.vonMangoldt n : ℂ) =
        ((if n ≤ V then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) +
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) -
        (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), (vaughanCoeffA U V m : ℂ)) -
        (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
            (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ)) := by
      have h1 := congrArg (fun r : ℝ => (r : ℂ)) hp
      simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast] using h1
    conv_lhs => rw [hpC]
    rw [sub_mul, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    by_cases h : n ≤ V
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl hre_point, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  
  have hS0 : (∑ n ∈ Icc 1 P,
      if n ≤ V then (ArithmeticFunction.vonMangoldt n : ℂ) * f n else 0) =
      ∑ n ∈ Icc 1 V, (ArithmeticFunction.vonMangoldt n : ℂ) * f n := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  have hS1 : (∑ n ∈ Icc 1 P, ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) *
        f n) =
      ∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * f (d * k) := by
    have hrhs : (∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * f (d * k)) =
        ∑ p ∈ (Icc 1 U).sigma (fun d => Icc 1 (P / d)),
          ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * (Real.log (p.2 : ℝ) : ℂ) *
            f (p.1 * p.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have hlhs : (∑ n ∈ Icc 1 P, ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) *
          f n) =
        ∑ x ∈ (Icc 1 P).sigma (fun n => n.divisors.filter (fun d => d ≤ U)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) * (Real.log ((x.1 / x.2 : ℕ) : ℝ) : ℂ) *
            f x.1 := by
      symm
      exact Finset.sum_sigma _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hn, hd⟩ := mem_sigma.mp hx
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdn
      have hd_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdn
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd_pos, hdU⟩,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hd_dvd) hd_pos,
          Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
    · intro x hx y hy heq
      have h2 : x.2 = y.2 := congrArg Sigma.fst heq
      have hq : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd heq
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      have hyd : y.2 ∣ y.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hy).2).1
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hq, h2]
      cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      obtain ⟨hd, hk⟩ := mem_sigma.mp hp
      have hd1 : 1 ≤ p.1 := (mem_Icc.mp hd).1
      have hdU : p.1 ≤ U := (mem_Icc.mp hd).2
      have hk1 : 1 ≤ p.2 := (mem_Icc.mp hk).1
      have hkPd : p.2 ≤ P / p.1 := (mem_Icc.mp hk).2
      have hmul_le : p.1 * p.2 ≤ P := by
        calc p.1 * p.2 ≤ p.1 * (P / p.1) := Nat.mul_le_mul_left p.1 hkPd
          _ ≤ P := Nat.mul_div_le P p.1
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hd1 hk1
      refine ⟨⟨p.1 * p.2, p.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, by dsimp only; omega⟩, hdU⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hd1))
    · intro x hx
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      change ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) * (Real.log ((x.1 / x.2 : ℕ) : ℝ) : ℂ) *
          f x.1 =
        ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) * (Real.log ((x.1 / x.2 : ℕ) : ℝ) : ℂ) *
          f (x.2 * (x.1 / x.2))
      rw [Nat.mul_div_cancel' hxd]
  have hS2 : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
      (vaughanCoeffA U V m : ℂ) * f n) =
      ∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
        ∑ k ∈ Icc 1 (P / m), f (m * k) := by
    have hrhs : (∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
        ∑ k ∈ Icc 1 (P / m), f (m * k)) =
        ∑ p ∈ (Icc 1 (U * V)).sigma (fun m => Icc 1 (P / m)),
          (vaughanCoeffA U V p.1 : ℂ) * f (p.1 * p.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun m _ => Finset.mul_sum _ _ _)
    have hlhs : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
        (vaughanCoeffA U V m : ℂ) * f n) =
        ∑ x ∈ (Icc 1 P).sigma (fun n => n.divisors.filter (fun m => m ≤ U * V)),
          (vaughanCoeffA U V x.2 : ℂ) * f x.1 := by
      symm
      exact Finset.sum_sigma _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hn, hm⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hmUV⟩ := mem_filter.mp hm
      have hm_pos : 0 < x.2 := Nat.pos_of_mem_divisors hmn
      have hm_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hmn
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm_pos, hmUV⟩,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 hm_dvd) hm_pos,
          Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
    · intro x hx y hy heq
      have h2 : x.2 = y.2 := congrArg Sigma.fst heq
      have hq : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd heq
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      have hyd : y.2 ∣ y.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hy).2).1
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hq, h2]
      cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      obtain ⟨hm, hk⟩ := mem_sigma.mp hp
      have hm1 : 1 ≤ p.1 := (mem_Icc.mp hm).1
      have hmUV : p.1 ≤ U * V := (mem_Icc.mp hm).2
      have hk1 : 1 ≤ p.2 := (mem_Icc.mp hk).1
      have hkPm : p.2 ≤ P / p.1 := (mem_Icc.mp hk).2
      have hmul_le : p.1 * p.2 ≤ P :=
        (Nat.mul_le_mul_left p.1 hkPm).trans (Nat.mul_div_le P p.1)
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hm1 hk1
      refine ⟨⟨p.1 * p.2, p.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, by dsimp only; omega⟩, hmUV⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hm1))
    · intro x hx
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      change (vaughanCoeffA U V x.2 : ℂ) * f x.1 =
        (vaughanCoeffA U V x.2 : ℂ) * f (x.2 * (x.1 / x.2))
      rw [Nat.mul_div_cancel' hxd]
  have hS3 : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
      (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ) *
        f n) =
      ∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          f (m * k) := by
    have hrhs : (∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
          f (m * k)) =
        ∑ p ∈ (Icc (U + 1) (P / V)).sigma (fun m => Icc (V + 1) (P / m)),
          (vaughanCoeffB U p.1 : ℂ) * (ArithmeticFunction.vonMangoldt p.2 : ℂ) *
            f (p.1 * p.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have hlhs : (∑ n ∈ Icc 1 P, ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
        (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ) *
          f n) =
        ∑ x ∈ (Icc 1 P).sigma (fun n => n.divisors.filter (fun m => U < m ∧ V < n / m)),
          (vaughanCoeffB U x.2 : ℂ) * (ArithmeticFunction.vonMangoldt (x.1 / x.2) : ℂ) *
            f x.1 := by
      symm
      exact Finset.sum_sigma _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hn, hm⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hmU, hnmV⟩ := mem_filter.mp hm
      have hm_dvd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hmn
      have hm_le_PV : x.2 ≤ P / V := by
        refine (Nat.le_div_iff_mul_le hV).mpr ?_
        calc x.2 * V ≤ x.2 * (x.1 / x.2) := Nat.mul_le_mul_left x.2 (by omega)
          _ = x.1 := Nat.mul_div_cancel' hm_dvd
          _ ≤ P := (mem_Icc.mp hn).2
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, hm_le_PV⟩,
        mem_Icc.mpr ⟨by dsimp only; omega, Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
    · intro x hx y hy heq
      have h2 : x.2 = y.2 := congrArg Sigma.fst heq
      have hq : x.1 / x.2 = y.1 / y.2 := congrArg Sigma.snd heq
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      have hyd : y.2 ∣ y.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hy).2).1
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hq, h2]
      cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      obtain ⟨hm, hk⟩ := mem_sigma.mp hp
      have hmU : U + 1 ≤ p.1 := (mem_Icc.mp hm).1
      have hkV : V + 1 ≤ p.2 := (mem_Icc.mp hk).1
      have hkPm : p.2 ≤ P / p.1 := (mem_Icc.mp hk).2
      have hmul_le : p.1 * p.2 ≤ P :=
        (Nat.mul_le_mul_left p.1 hkPm).trans (Nat.mul_div_le P p.1)
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      refine ⟨⟨p.1 * p.2, p.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, by dsimp only; omega⟩,
          by dsimp only; omega, by dsimp only; rw [Nat.mul_div_cancel_left p.2 (by omega)]; omega⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 (by omega)))
    · intro x hx
      have hxd : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
      change (vaughanCoeffB U x.2 : ℂ) * (ArithmeticFunction.vonMangoldt (x.1 / x.2) : ℂ) *
          f x.1 =
        (vaughanCoeffB U x.2 : ℂ) * (ArithmeticFunction.vonMangoldt (x.1 / x.2) : ℂ) *
          f (x.2 * (x.1 / x.2))
      rw [Nat.mul_div_cancel' hxd]
  rw [hS0, hS1, hS2, hS3]

def T_sum_linear (P : ℕ) (α γ : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 P, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α*(n:ℝ)^2 + γ*(n:ℝ))

theorem vaughan_identity_T_sum_linear (P U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) (hUVP : U * V ≤ P) (α γ : ℝ) :
    T_sum_linear P α γ =
      (∑ n ∈ Icc 1 V, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2 + γ * (n : ℝ))) +
      (∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k ∈ Icc 1 (P / d), (Real.log (k : ℝ) : ℂ) * ePhase (α * ((d * k : ℕ) : ℝ) ^ 2 + γ * ((d * k : ℕ) : ℝ))) -
      (∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
          ∑ k ∈ Icc 1 (P / m), ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))) -
      (∑ m ∈ Icc (U + 1) (P / V), (vaughanCoeffB U m : ℂ) *
          ∑ k ∈ Icc (V + 1) (P / m), (ArithmeticFunction.vonMangoldt k : ℂ) *
            ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + γ * ((m * k : ℕ) : ℝ))) := vaughan_identity_weighted P U V hU hV hUVP _

end
end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
end
