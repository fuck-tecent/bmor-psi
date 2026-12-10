import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Lemma84B

namespace KcThm16.TypeI

open Finset Filter Topology ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

/-! ### Step C: Dirichlet series identities and `sigma -> 0+` limit -/

/-- Summability of the Dirichlet convolution of two absolutely summable sequences vanishing at `0`. -/
lemma dirichlet_conv_summable (a b : ℕ → ℝ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    Summable (fun n : ℕ => if 1 ≤ n then ∑ d ∈ n.divisors, a d * b (n / d) else 0) := by
  refine Summable.of_norm ?_
  refine summable_of_sum_range_le (c := (∑' d : ℕ, ‖a d‖) * (∑' m : ℕ, ‖b m‖))
    (fun _ => norm_nonneg _) fun M => ?_
  have h1 : ∑ n ∈ Finset.range M, ‖if 1 ≤ n then ∑ d ∈ n.divisors, a d * b (n / d) else 0‖ ≤
      ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, ‖a d‖ * ‖b (n / d)‖ := by
    calc ∑ n ∈ Finset.range M, ‖if 1 ≤ n then ∑ d ∈ n.divisors, a d * b (n / d) else 0‖
        = ∑ n ∈ (Finset.range M).filter (fun n => 1 ≤ n), ‖∑ d ∈ n.divisors, a d * b (n / d)‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ n ∈ Finset.Icc 1 M, ‖∑ d ∈ n.divisors, a d * b (n / d)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => by
              rw [Finset.mem_filter, Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega)
            (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, ‖a d‖ * ‖b (n / d)‖ :=
          Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun d _ => norm_mul _ _)
  have h2 : ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors, ‖a d‖ * ‖b (n / d)‖ ≤
      (∑ d ∈ Finset.Icc 1 M, ‖a d‖) * (∑ m ∈ Finset.Icc 1 M, ‖b m‖) := by
    rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
    let g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hmaps : ∀ x ∈ (Finset.Icc 1 M).sigma Nat.divisors, g x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      intro ⟨n, d⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      have hn1 : 1 ≤ n := hx.1.1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
      have hdn : d ≤ n := Nat.le_of_dvd (by omega) hx.2.1
      have hq1 : 1 ≤ n / d := Nat.div_pos hdn hd1
      have hqn : n / d ≤ n := Nat.div_le_self n d
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdn.trans hx.1.2⟩,
        Finset.mem_Icc.mpr ⟨hq1, hqn.trans hx.1.2⟩⟩
    have hinj : Set.InjOn g ((Finset.Icc 1 M).sigma Nat.divisors) := by
      intro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at h1 h2
      have hfst : d1 = d2 := congrArg Prod.fst heq
      have hsnd : n1 / d1 = n2 / d2 := congrArg Prod.snd heq
      have hn : n1 = n2 := by
        rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, hsnd, hfst]
      exact Sigma.ext hn (heq_of_eq hfst)
    calc ∑ x ∈ (Finset.Icc 1 M).sigma Nat.divisors, ‖a x.2‖ * ‖b (x.1 / x.2)‖
        = ∑ y ∈ ((Finset.Icc 1 M).sigma Nat.divisors).image g, ‖a y.1‖ * ‖b y.2‖ :=
          (Finset.sum_image (f := fun y : ℕ × ℕ => ‖a y.1‖ * ‖b y.2‖) (g := g) hinj).symm
      _ ≤ ∑ y ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, ‖a y.1‖ * ‖b y.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hmaps x hx)
            (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h3 : (∑ d ∈ Finset.Icc 1 M, ‖a d‖) * (∑ m ∈ Finset.Icc 1 M, ‖b m‖) ≤
      (∑' d : ℕ, ‖a d‖) * (∑' m : ℕ, ‖b m‖) :=
    mul_le_mul (ha.sum_le_tsum (Finset.Icc 1 M) (fun _ _ => norm_nonneg _))
      (hb.sum_le_tsum (Finset.Icc 1 M) (fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  exact (h1.trans h2).trans h3

/-- General Dirichlet product identity for absolutely summable sequences vanishing at `0`. -/
lemma dirichlet_tsum_mul (a b : ℕ → ℝ) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    (∑' d : ℕ, a d) * (∑' m : ℕ, b m) =
      ∑' n : ℕ, if 1 ≤ n then ∑ d ∈ n.divisors, a d * b (n / d) else 0 := by
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖a p.1 * b p.2‖) := by
    simpa only [norm_mul] using ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) := hprod_norm.of_norm
  rw [ha.of_norm.tsum_mul_tsum hb.of_norm hprod]
  let e := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)
  have hprod_sig : Summable (fun x : Σ n : ℕ, {p : ℕ × ℕ // p.1 * p.2 = n} => a (e x).1 * b (e x).2) :=
    hprod.comp_injective e.injective
  rw [← e.tsum_eq (fun p : ℕ × ℕ => a p.1 * b p.2),
    hprod_sig.tsum_sigma' (fun n => hprod_sig.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2))]
  refine tsum_congr fun n => ?_
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_right (by omega)]
    trans (∑' _ : {p : ℕ × ℕ // p.1 * p.2 = 0}, (0 : ℝ))
    · refine tsum_congr fun ⟨p, hp⟩ => ?_
      dsimp only [e, Equiv.sigmaFiberEquiv]
      rcases mul_eq_zero.mp hp with h1 | h2
      · simp [h1, ha0]
      · simp [h2, hb0]
    · exact tsum_zero
  · rw [ite_eq_left (by omega)]
    have hfin : Set.Finite {p : ℕ × ℕ | p.1 * p.2 = n} := by
      refine (Set.Finite.prod (Set.finite_Icc 0 n) (Set.finite_Icc 0 n)).subset ?_
      intro ⟨d, m⟩ hdm
      simp only [Set.mem_setOf_eq] at hdm
      have hd_pos : 0 < d := by
        by_contra h
        have hd0 : d = 0 := by omega
        simp [hd0] at hdm
        exact hn0 hdm.symm
      have hm_pos : 0 < m := by
        by_contra h
        have hm0 : m = 0 := by omega
        simp [hm0] at hdm
        exact hn0 hdm.symm
      exact ⟨⟨Nat.zero_le d, by rw [← hdm]; exact Nat.le_mul_of_pos_right d hm_pos⟩,
        ⟨Nat.zero_le m, by rw [← hdm]; exact Nat.le_mul_of_pos_left m hd_pos⟩⟩
    rw [tsum_eq_sum (s := hfin.toFinset.attach.image (fun x => (⟨x.1, hfin.mem_toFinset.mp x.2⟩ : {p : ℕ × ℕ // p.1 * p.2 = n}))) (by
      intro x hx
      exfalso
      apply hx
      exact Finset.mem_image.mpr ⟨⟨x.1, hfin.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, rfl⟩)]
    refine Finset.sum_bij (fun x _ => x.1.1) ?_ ?_ ?_ ?_
    · intro x _
      have hx : x.1.1 * x.1.2 = n := x.2
      exact Nat.mem_divisors.mpr ⟨⟨x.1.2, hx.symm⟩, hn0⟩
    · intro x _ y _ hxy
      apply Subtype.ext
      apply Prod.ext hxy
      have hx : x.1.1 * x.1.2 = n := x.2
      have hy : y.1.1 * y.1.2 = n := y.2
      have hdpos : 0 < x.1.1 := by
        by_contra h0; have : x.1.1 = 0 := by omega
        rw [this, zero_mul] at hx; exact hn0 hx.symm
      have hmul_eq : x.1.1 * x.1.2 = x.1.1 * y.1.2 := by
        calc x.1.1 * x.1.2 = n := hx
          _ = y.1.1 * y.1.2 := hy.symm
          _ = x.1.1 * y.1.2 := by rw [hxy]
      exact Nat.eq_of_mul_eq_mul_left hdpos hmul_eq
    · intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      refine ⟨⟨(d, n / d), hmul⟩, ?_, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨(d, n / d), hfin.mem_toFinset.mpr hmul⟩, Finset.mem_attach _ _, rfl⟩
    · intro x _
      have hx : x.1.1 * x.1.2 = n := x.2
      have hdpos : 0 < x.1.1 := by
        by_contra h0; have : x.1.1 = 0 := by omega
        rw [this, zero_mul] at hx; exact hn0 hx.symm
      have hdiv : n / x.1.1 = x.1.2 :=
        (congrArg (· / x.1.1) hx.symm).trans (Nat.mul_div_cancel_left _ hdpos)
      change a x.1.1 * b x.1.2 = a x.1.1 * b (n / x.1.1)
      rw [hdiv]

/-- Finite Euler product upper bound for `sum |fH(d)| d^(-sigma)` (squarefree terms only). -/
lemma sum_abs_fH_rpow_le (H Z M : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    {σ : ℝ} (hσ : 0 < σ) :
    (∑ d ∈ (Finset.Icc 1 M).filter (fun d => d.primeFactors ⊆ P),
        |fH H Z d| * (d : ℝ) ^ (-σ)) ≤
      ∏ p ∈ P, (1 + (p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun d => d.primeFactors ⊆ ∅) ⊆ {1} := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      rw [Finset.mem_singleton]
      have hempty : d.primeFactors = ∅ := Finset.subset_empty.mp hd.2
      by_contra hd1
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hd1
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      rw [hempty] at hmem; exact Finset.notMem_empty p hmem
    calc _ ≤ ∑ d ∈ ({1} : Finset ℕ), |fH H Z d| * (d : ℝ) ^ (-σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp [fH_one]
  | insert p S hpS ih =>
    have ⟨hp, hp3⟩ := hP p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hih := ih hS
    rw [Finset.prod_insert hpS]
    let A := (Finset.Icc 1 M).filter (fun d => d.primeFactors ⊆ insert p S)
    let B := (Finset.Icc 1 M).filter (fun b => b.primeFactors ⊆ S)
    have hA_split : ∑ d ∈ A, |fH H Z d| * (d : ℝ) ^ (-σ) =
        ∑ d ∈ A.filter (fun d => ¬ p ∣ d), |fH H Z d| * (d : ℝ) ^ (-σ) +
        ∑ d ∈ A.filter (fun d => p ∣ d), |fH H Z d| * (d : ℝ) ^ (-σ) :=
      (Finset.sum_filter_add_sum_filter_not A (fun d => ¬ p ∣ d) _).symm.trans
        (by congr 1; refine Finset.sum_congr (by ext d; simp) fun _ _ => rfl)
    have h1 : ∑ d ∈ A.filter (fun d => ¬ p ∣ d), |fH H Z d| * (d : ℝ) ^ (-σ) ≤
        ∑ b ∈ B, |fH H Z b| * (b : ℝ) ^ (-σ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
      rw [Finset.mem_filter] at hd
      have hA := Finset.mem_filter.mp hd.1
      refine Finset.mem_filter.mpr ⟨hA.1, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp (hA.2 hq) with rfl | hqS
      · exact absurd (Nat.dvd_of_mem_primeFactors hq) hd.2
      · exact hqS
    have h2 : ∑ d ∈ A.filter (fun d => p ∣ d), |fH H Z d| * (d : ℝ) ^ (-σ) ≤
        ((p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) * ∑ b ∈ B, |fH H Z b| * (b : ℝ) ^ (-σ) := by
      -- Only terms with p^2 not dividing d have fH != 0
      have hsq : ∑ d ∈ A.filter (fun d => p ∣ d), |fH H Z d| * (d : ℝ) ^ (-σ) =
          ∑ d ∈ (A.filter (fun d => p ∣ d)).filter (fun d => ¬ p * p ∣ d),
            |fH H Z d| * (d : ℝ) ^ (-σ) := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hp2 : p * p ∣ d
        · rw [if_neg (not_not.mpr hp2)]
          have hnsq : ¬ Squarefree d := fun hs => hp.not_isUnit (hs p hp2)
          simp [fH, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        · rw [if_pos hp2]
      rw [hsq, Finset.mul_sum]
      let A1 := (A.filter (fun d => p ∣ d)).filter (fun d => ¬ p * p ∣ d)
      have hmaps : ∀ d ∈ A1, d / p ∈ B := by
        intro d hd
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hd
        have hd1 : 1 ≤ d := hd.1.1.1.1
        have hdM : d ≤ M := hd.1.1.1.2
        have hpd : p ∣ d := hd.1.2
        have hnp2 : ¬ p * p ∣ d := hd.2
        have hq1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        have hqM : d / p ≤ M := (Nat.div_le_self d p).trans hdM
        have hnpq : ¬ p ∣ d / p := fun h => hnp2 (by
          obtain ⟨k, hk⟩ := h
          exact ⟨k, by rw [← Nat.mul_div_cancel' hpd, hk, mul_assoc]⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqM⟩, fun q hq => ?_⟩
        have hqd : q ∣ d := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hpd)
        have hqm : q ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, by omega⟩
        rcases Finset.mem_insert.mp (hd.1.1.2 hqm) with rfl | hqS
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnpq
        · exact hqS
      have hinj : Set.InjOn (fun d => d / p) A1 := by
        intro d1 hd1 d2 hd2 heq
        dsimp only at heq
        have h1 : p ∣ d1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1).2
        have h2 : p ∣ d2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd2).1).2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hle_pt : ∀ d ∈ A1, |fH H Z d| * (d : ℝ) ^ (-σ) ≤
          ((p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) * (|fH H Z (d / p)| * ((d / p : ℕ) : ℝ) ^ (-σ)) := by
        intro d hd
        have hpd : p ∣ d := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
        have hnp2 : ¬ p * p ∣ d := (Finset.mem_filter.mp hd).2
        have hnpq : ¬ p ∣ d / p := fun h => hnp2 (by
          obtain ⟨k, hk⟩ := h
          exact ⟨k, by rw [← Nat.mul_div_cancel' hpd, hk, mul_assoc]⟩)
        have hcop : Nat.Coprime p (d / p) := hp.coprime_iff_not_dvd.mpr hnpq
        have hd_eq : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
        have hfp : |fH H Z p| ≤ 1 / ((p : ℝ) - 1) := by
          have hp3r : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          unfold fH
          split_ifs
          · rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
              Nat.cast_sub hp.one_le, Nat.cast_one]
            simp only [Int.cast_neg, Int.cast_one, abs_div, abs_neg, abs_one]
            rw [abs_of_pos hp1_pos]
          · rw [abs_zero]
            positivity
        conv_lhs => rw [hd_eq, fH_mul_of_coprime hcop, abs_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        calc |fH H Z p| * |fH H Z (d / p)| * ((p : ℝ) ^ (-σ) * ((d / p : ℕ) : ℝ) ^ (-σ))
            = (|fH H Z p| * (p : ℝ) ^ (-σ)) * (|fH H Z (d / p)| * ((d / p : ℕ) : ℝ) ^ (-σ)) := by ring
          _ ≤ ((1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-σ)) *
                (|fH H Z (d / p)| * ((d / p : ℕ) : ℝ) ^ (-σ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfp (by positivity)) (by positivity)
          _ = ((p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) *
                (|fH H Z (d / p)| * ((d / p : ℕ) : ℝ) ^ (-σ)) := by ring
      calc ∑ d ∈ A1, |fH H Z d| * (d : ℝ) ^ (-σ)
          ≤ ∑ d ∈ A1, ((p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) *
              (|fH H Z (d / p)| * ((d / p : ℕ) : ℝ) ^ (-σ)) := Finset.sum_le_sum hle_pt
        _ = ∑ b ∈ A1.image (fun d => d / p),
              ((p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) * (|fH H Z b| * (b : ℝ) ^ (-σ)) :=
            (Finset.sum_image (f := fun b => ((p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) *
              (|fH H Z b| * (b : ℝ) ^ (-σ))) (g := fun d => d / p) hinj).symm
        _ ≤ ∑ b ∈ B, ((p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) * (|fH H Z b| * (b : ℝ) ^ (-σ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun b hb => by obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hb; exact hmaps d hd)
              (fun _ _ _ => by
                have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
                have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                positivity)
    have hfac_nn : 0 ≤ 1 + (p : ℝ) ^ (-σ) / ((p : ℝ) - 1) := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    calc ∑ d ∈ A, |fH H Z d| * (d : ℝ) ^ (-σ)
        ≤ (1 + (p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) * ∑ b ∈ B, |fH H Z b| * (b : ℝ) ^ (-σ) := by
          linarith
      _ ≤ (1 + (p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) *
            ∏ q ∈ S, (1 + (q : ℝ) ^ (-σ) / ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hih hfac_nn

/-- Absolute summability of `fH H Z d * d^(-sigma)` for `sigma > 0` and `Z >= 2`. -/
theorem summable_norm_fH_rpow {H Z : ℕ} (hZ : 2 ≤ Z) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun d : ℕ => ‖fH H Z d * (d : ℝ) ^ (-σ)‖) := by
  refine summable_of_sum_range_le (c := Real.exp (2 * zetaR σ))
    (fun d => norm_nonneg _) fun M => ?_
  have h0 : ‖fH H Z 0 * ((0 : ℕ) : ℝ) ^ (-σ)‖ = 0 := by simp [fH_zero]
  have hrange : ∑ d ∈ Finset.range M, ‖fH H Z d * (d : ℝ) ^ (-σ)‖ ≤
      ∑ d ∈ Finset.Icc 1 M, |fH H Z d| * (d : ℝ) ^ (-σ) := by
    have hsub : (Finset.range M).filter (fun d => 1 ≤ d) ⊆ Finset.Icc 1 M := by
      intro d hd; rw [Finset.mem_filter, Finset.mem_range] at hd; rw [Finset.mem_Icc]; omega
    calc ∑ d ∈ Finset.range M, ‖fH H Z d * (d : ℝ) ^ (-σ)‖
        = ∑ d ∈ (Finset.range M).filter (fun d => 1 ≤ d), ‖fH H Z d * (d : ℝ) ^ (-σ)‖ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd1 : 1 ≤ d
          · rw [if_pos hd1]
          · have : d = 0 := by omega
            subst this; rw [if_neg hd1, h0]
      _ ≤ ∑ d ∈ Finset.Icc 1 M, ‖fH H Z d * (d : ℝ) ^ (-σ)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ = ∑ d ∈ Finset.Icc 1 M, |fH H Z d| * (d : ℝ) ^ (-σ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)]
  let P := (Finset.Icc 3 M).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  have hsubP : ∑ d ∈ Finset.Icc 1 M, |fH H Z d| * (d : ℝ) ^ (-σ) ≤
      ∑ d ∈ (Finset.Icc 1 M).filter (fun d => d.primeFactors ⊆ P), |fH H Z d| * (d : ℝ) ^ (-σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hpf : d.primeFactors ⊆ P
    · rw [if_pos hpf]
    · rw [if_neg hpf]
      have hnot : ¬ isRoughCop H Z d := by
        intro hrc; apply hpf; intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hgt := hrc.2.1 p hp
        have hle := Nat.le_of_dvd (by have := hrc.1; omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle.trans (Finset.mem_Icc.mp hd).2⟩, hpr⟩
      simp [fH, hnot]
  have hfac : ∀ p ∈ P, 1 + (p : ℝ) ^ (-σ) / ((p : ℝ) - 1) ≤
      Real.exp (2 * (p : ℝ) ^ (-(1 + σ))) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have h1 : (p : ℝ) ^ (-σ) / ((p : ℝ) - 1) ≤ 2 * (p : ℝ) ^ (-(1 + σ)) := by
      have hinv : 1 / ((p : ℝ) - 1) ≤ 2 * (p : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div, inv_le_iff_one_le_mul₀' (by linarith)]
        have : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp_pos.ne'
        nlinarith
      calc (p : ℝ) ^ (-σ) / ((p : ℝ) - 1)
          = (1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-σ) := by ring
        _ ≤ (2 * (p : ℝ) ^ (-1 : ℝ)) * (p : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = 2 * ((p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ (-σ)) := by ring
        _ = 2 * (p : ℝ) ^ (-(1 + σ)) := by
            rw [← Real.rpow_add hp_pos]; congr 2; ring
    calc 1 + (p : ℝ) ^ (-σ) / ((p : ℝ) - 1) ≤ 1 + 2 * (p : ℝ) ^ (-(1 + σ)) := by linarith
      _ ≤ Real.exp (2 * (p : ℝ) ^ (-(1 + σ))) := by
          linarith [Real.add_one_le_exp (2 * (p : ℝ) ^ (-(1 + σ)))]
  have hsumP : ∑ p ∈ P, (p : ℝ) ^ (-(1 + σ)) ≤ zetaR σ := by
    have hsumm := summable_zetaR hσ
    have hle := hsumm.sum_le_tsum P (fun n _ => by split_ifs <;> positivity)
    refine le_trans ?_ hle
    refine Finset.sum_le_sum fun p hp => ?_
    rw [if_pos (by have := (hP p hp).2; omega)]
  calc ∑ d ∈ Finset.range M, ‖fH H Z d * (d : ℝ) ^ (-σ)‖
      ≤ ∑ d ∈ (Finset.Icc 1 M).filter (fun d => d.primeFactors ⊆ P), |fH H Z d| * (d : ℝ) ^ (-σ) :=
        hrange.trans hsubP
    _ ≤ ∏ p ∈ P, (1 + (p : ℝ) ^ (-σ) / ((p : ℝ) - 1)) := sum_abs_fH_rpow_le H Z M P hP hσ
    _ ≤ ∏ p ∈ P, Real.exp (2 * (p : ℝ) ^ (-(1 + σ))) :=
        Finset.prod_le_prod₀ (fun p hp => by
          have hp3r : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (hP p hp).2
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity) hfac
    _ = Real.exp (∑ p ∈ P, 2 * (p : ℝ) ^ (-(1 + σ))) := (Real.exp_sum P _).symm
    _ ≤ Real.exp (2 * zetaR σ) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]; linarith

/-- Absolute summability of `fH H Z d * log d * d^(-sigma)` for `sigma > 0` and `Z >= 2`. -/
theorem summable_norm_fH_log_rpow {H Z : ℕ} (hZ : 2 ≤ Z) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun d : ℕ => ‖fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)‖) := by
  have hbase := (summable_norm_fH_rpow (H := H) hZ (show 0 < σ / 2 by linarith)).mul_left (2 / σ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hbase
  by_cases hd0 : d = 0
  · subst hd0; simp [fH_zero]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hlog : Real.log (d : ℝ) ≤ (2 / σ) * (d : ℝ) ^ (σ / 2) := by
      have h := Real.log_le_rpow_div hd_pos.le (show 0 < σ / 2 by linarith)
      have hrew : (d : ℝ) ^ (σ / 2) / (σ / 2) = (2 / σ) * (d : ℝ) ^ (σ / 2) := by
        field_simp [hσ.ne']
      linarith
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hlog_nn, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
    have hpow : (d : ℝ) ^ (σ / 2) * (d : ℝ) ^ (-σ) = (d : ℝ) ^ (-(σ / 2)) := by
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    calc |fH H Z d| * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)
        ≤ |fH H Z d| * ((2 / σ) * (d : ℝ) ^ (σ / 2)) * (d : ℝ) ^ (-σ) := by gcongr
      _ = (2 / σ) * (|fH H Z d| * ((d : ℝ) ^ (σ / 2) * (d : ℝ) ^ (-σ))) := by ring
      _ = (2 / σ) * (|fH H Z d| * (d : ℝ) ^ (-(σ / 2))) := by rw [hpow]

/-- Real Dirichlet series `G_H(sigma) = sum_{d >= 1} fH H Z d * d^(-sigma)`. -/
def GH (H Z : ℕ) (σ : ℝ) : ℝ :=
  ∑' d : ℕ, fH H Z d * (d : ℝ) ^ (-σ)

/-- Real Dirichlet series `GLog_H(sigma) = sum_{d >= 1} fH H Z d * log d * d^(-sigma)`. -/
def GLogH (H Z : ℕ) (σ : ℝ) : ℝ :=
  ∑' d : ℕ, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)

/-- Convolved Euler series `E_H(sigma) = sum_{n >= 1} cH H Z n * n^(-(1 + sigma))`. -/
def EH (H Z : ℕ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then cH H Z n * (n : ℝ) ^ (-(1 + σ)) else 0

/-- Log-weighted Euler series `ELog_H(sigma) = sum_{n >= 1} cH H Z n * log n * n^(-(1 + sigma))`. -/
def ELogH (H Z : ℕ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then cH H Z n * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) else 0

/-- Exact Dirichlet identity `GH(sigma) * zetaR(sigma) = EH(sigma)` for `sigma > 0`. -/
theorem GH_mul_zetaR_eq_EH {H Z : ℕ} (hZ : 2 ≤ Z) {σ : ℝ} (hσ : 0 < σ) :
    GH H Z σ * zetaR σ = EH H Z σ := by
  unfold GH zetaR EH
  have h1 := dirichlet_tsum_mul
    (fun d => fH H Z d * (d : ℝ) ^ (-σ))
    (fun m => if 1 ≤ m then (m : ℝ) ^ (-(1 + σ)) else 0)
    (by simp [fH_zero]) (by simp)
    (summable_norm_fH_rpow hZ hσ)
    ((summable_zetaR hσ).congr fun m => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)])
  rw [h1]
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, if_pos hn]
    unfold cH
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
    rw [if_pos hq1]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hq_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by exact_mod_cast hq1
    have hmul_cast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [hmul_cast, Real.mul_rpow hd_pos.le hq_pos.le]
    have hd_pow : (d : ℝ) * (d : ℝ) ^ (-(1 + σ)) = (d : ℝ) ^ (-σ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    calc fH H Z d * (d : ℝ) ^ (-σ) * ((n / d : ℕ) : ℝ) ^ (-(1 + σ))
        = fH H Z d * ((d : ℝ) * (d : ℝ) ^ (-(1 + σ))) * ((n / d : ℕ) : ℝ) ^ (-(1 + σ)) := by
          rw [hd_pow]
      _ = (d : ℝ) * fH H Z d * ((d : ℝ) ^ (-(1 + σ)) * ((n / d : ℕ) : ℝ) ^ (-(1 + σ))) := by ring
  · rw [if_neg hn, if_neg hn]

/-- Exact log-weighted Dirichlet identity `GLogH(sigma) * zetaR(sigma) + GH(sigma) * zetaLogR(sigma) = ELogH(sigma)`. -/
theorem GLogH_mul_zetaR_add_eq_ELogH {H Z : ℕ} (hZ : 2 ≤ Z) {σ : ℝ} (hσ : 0 < σ) :
    GLogH H Z σ * zetaR σ + GH H Z σ * zetaLogR σ = ELogH H Z σ := by
  unfold GLogH GH zetaR zetaLogR ELogH
  have hzeta_norm : Summable (fun m : ℕ => ‖if 1 ≤ m then (m : ℝ) ^ (-(1 + σ)) else 0‖) :=
    (summable_zetaR hσ).congr fun m => by
      have hnn : 0 ≤ (if 1 ≤ m then (m : ℝ) ^ (-(1 + σ)) else 0) := by split_ifs <;> positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hzetaLog_norm : Summable (fun m : ℕ => ‖if 1 ≤ m then Real.log (m : ℝ) * (m : ℝ) ^ (-(1 + σ)) else 0‖) :=
    (summable_zetaLogR hσ).congr fun m => by
      have hnn : 0 ≤ (if 1 ≤ m then Real.log (m : ℝ) * (m : ℝ) ^ (-(1 + σ)) else 0) := by
        split_ifs with hm
        · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (by positivity)
        · exact le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have h1 := dirichlet_tsum_mul
    (fun d => fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ))
    (fun m => if 1 ≤ m then (m : ℝ) ^ (-(1 + σ)) else 0)
    (by simp [fH_zero]) (by simp) (summable_norm_fH_log_rpow hZ hσ) hzeta_norm
  have h2 := dirichlet_tsum_mul
    (fun d => fH H Z d * (d : ℝ) ^ (-σ))
    (fun m => if 1 ≤ m then Real.log (m : ℝ) * (m : ℝ) ^ (-(1 + σ)) else 0)
    (by simp [fH_zero]) (by simp) (summable_norm_fH_rpow hZ hσ) hzetaLog_norm
  have hs1 := dirichlet_conv_summable
    (fun d => fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ))
    (fun m => if 1 ≤ m then (m : ℝ) ^ (-(1 + σ)) else 0)
    (summable_norm_fH_log_rpow hZ hσ) hzeta_norm
  have hs2 := dirichlet_conv_summable
    (fun d => fH H Z d * (d : ℝ) ^ (-σ))
    (fun m => if 1 ≤ m then Real.log (m : ℝ) * (m : ℝ) ^ (-(1 + σ)) else 0)
    (summable_norm_fH_rpow hZ hσ) hzetaLog_norm
  rw [h1, h2, ← hs1.tsum_add hs2]
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, if_pos hn, if_pos hn, ← Finset.sum_add_distrib]
    unfold cH
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
    rw [if_pos hq1, if_pos hq1]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hq_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by exact_mod_cast hq1
    have hmul_cast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hlog_add : Real.log (n : ℝ) = Real.log (d : ℝ) + Real.log ((n / d : ℕ) : ℝ) := by
      rw [hmul_cast, Real.log_mul hd_pos.ne' hq_pos.ne']
    rw [hmul_cast, Real.mul_rpow hd_pos.le hq_pos.le, ← hmul_cast, hlog_add]
    have hd_pow : (d : ℝ) * (d : ℝ) ^ (-(1 + σ)) = (d : ℝ) ^ (-σ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos]; congr 1; ring
    calc fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ) * ((n / d : ℕ) : ℝ) ^ (-(1 + σ)) +
          fH H Z d * (d : ℝ) ^ (-σ) * (Real.log ((n / d : ℕ) : ℝ) * ((n / d : ℕ) : ℝ) ^ (-(1 + σ)))
        = fH H Z d * (Real.log (d : ℝ) + Real.log ((n / d : ℕ) : ℝ)) *
            ((d : ℝ) * (d : ℝ) ^ (-(1 + σ))) * ((n / d : ℕ) : ℝ) ^ (-(1 + σ)) := by
          rw [hd_pow]; ring
      _ = (d : ℝ) * fH H Z d * (Real.log (d : ℝ) + Real.log ((n / d : ℕ) : ℝ)) *
            ((d : ℝ) ^ (-(1 + σ)) * ((n / d : ℕ) : ℝ) ^ (-(1 + σ))) := by ring
  · rw [if_neg hn, if_neg hn, if_neg hn, add_zero]

/-! ### Absolute summability at `sigma = 0` and `sigma -> 0+` limits -/

/-- Prime factorization split relative to a finite prime set `S`. -/
def smoothPart (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (n.factorization p)

lemma smoothPart_dvd (S : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) : smoothPart S n ∣ n := by
  unfold smoothPart
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    have hcop : Nat.Coprime (p ^ n.factorization p) (∏ q ∈ T, q ^ n.factorization q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hpq : p ≠ q := fun h => hpT (h ▸ hq)
      by_cases hp : p.Prime
      · by_cases hqp : q.Prime
        · exact ((Nat.coprime_primes hp hqp).mpr hpq).pow _ _
        · rw [Nat.factorization_eq_zero_of_not_prime n hqp, pow_zero]; exact Nat.coprime_one_right _
      · rw [Nat.factorization_eq_zero_of_not_prime n hp, pow_zero]; exact Nat.coprime_one_left _
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p) ih

lemma smoothPart_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) : 1 ≤ smoothPart S n := by
  unfold smoothPart
  exact Finset.one_le_prod' fun p hp => Nat.one_le_pow _ _ (hS p hp).pos

lemma smoothPart_primeFactors_subset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (smoothPart S n).primeFactors ⊆ S := by
  intro q hq
  have hqpr := Nat.prime_of_mem_primeFactors hq
  have hqdvd := Nat.dvd_of_mem_primeFactors hq
  unfold smoothPart at hqdvd
  obtain ⟨p, hpS, hqp⟩ := hqpr.prime.exists_mem_finset_dvd hqdvd
  have hqp' : q ∣ p := hqpr.prime.dvd_of_dvd_pow hqp
  have hpeq : q = p := ((Nat.prime_dvd_prime_iff_eq hqpr (hS p hpS)).mp hqp')
  rwa [hpeq]

lemma div_smoothPart_not_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    ∀ p ∈ S, ¬ p ∣ (n / smoothPart S n) := by
  intro p hpS hpdvd
  have hpr := hS p hpS
  have hdvd_sp : smoothPart S n ∣ n := smoothPart_dvd S hn
  have hp_pow_dvd : p ^ (n.factorization p) ∣ smoothPart S n :=
    Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q)) hpS
  have hmul : p ^ (n.factorization p + 1) ∣ n := by
    rw [pow_succ]
    conv_rhs => rw [← Nat.mul_div_cancel' hdvd_sp]
    exact mul_dvd_mul hp_pow_dvd hpdvd
  have hle := Nat.Prime.pow_dvd_iff_le_factorization hpr (by omega) |>.mp hmul
  omega

/-- For `s in [3/4, 1]`, `sum_{n >= 1} |cH H Z n| * n^(-s)` is summable. -/
theorem summable_abs_cH_rpow {H Z : ℕ} (hZ : 2 ≤ Z) (hH : 1 ≤ H) {s : ℝ} (hs : 3 / 4 ≤ s) :
    Summable (fun n : ℕ => if 1 ≤ n then |cH H Z n| * (n : ℝ) ^ (-s) else 0) := by
  let S : Finset ℕ := (Finset.Icc 1 Z).filter Nat.Prime ∪ H.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · exact Nat.prime_of_mem_primeFactors h2
  have hs_pos : 0 < s := by linarith
  let C_S : ℝ := ∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹
  refine summable_of_sum_range_le (c := C_S * Real.exp 20)
    (fun n => by split_ifs <;> positivity) fun M => ?_
  have hrange : ∑ n ∈ Finset.range M, (if 1 ≤ n then |cH H Z n| * (n : ℝ) ^ (-s) else 0) ≤
      ∑ n ∈ Finset.Icc 1 M, |cH H Z n| * (n : ℝ) ^ (-s) := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.range M).filter (fun n => 1 ≤ n) ⊆ Finset.Icc 1 M := by
      intro n hn; rw [Finset.mem_filter, Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  let A := (Finset.Icc 1 M).filter (fun a => a.primeFactors ⊆ S)
  let B := Finset.Icc 1 M
  let g : ℕ → ℕ × ℕ := fun n => (smoothPart S n, n / smoothPart S n)
  have hmaps : ∀ n ∈ Finset.Icc 1 M, g n ∈ A ×ˢ B := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    have hdvd : smoothPart S n ∣ n := smoothPart_dvd S hn1
    have ha1 : 1 ≤ smoothPart S n := smoothPart_pos S hS_prime n
    have haM : smoothPart S n ≤ M := (Nat.le_of_dvd (by omega) hdvd).trans hnM
    have hb1 : 1 ≤ n / smoothPart S n := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) ha1
    have hbM : n / smoothPart S n ≤ M := (Nat.div_le_self n _).trans hnM
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haM⟩,
      smoothPart_primeFactors_subset S hS_prime n⟩, Finset.mem_Icc.mpr ⟨hb1, hbM⟩⟩
  have hinj : Set.InjOn g (Finset.Icc 1 M) := by
    intro n1 hn1 n2 hn2 heq
    have h1 : smoothPart S n1 = smoothPart S n2 := congrArg Prod.fst heq
    have h2 : n1 / smoothPart S n1 = n2 / smoothPart S n2 := congrArg Prod.snd heq
    rw [← Nat.mul_div_cancel' (smoothPart_dvd S (Finset.mem_Icc.mp hn1).1),
      ← Nat.mul_div_cancel' (smoothPart_dvd S (Finset.mem_Icc.mp hn2).1), h2, h1]
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      |cH H Z n| * (n : ℝ) ^ (-s) =
        ((g n).1 : ℝ) ^ (-s) * (|alphaH H Z (g n).2| * ((g n).2 : ℝ) ^ (-s)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hdvd : smoothPart S n ∣ n := smoothPart_dvd S hn1
    have ha1 : 1 ≤ (g n).1 := smoothPart_pos S hS_prime n
    have hb1 : 1 ≤ (g n).2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) ha1
    have hn_eq : n = (g n).1 * (g n).2 := (Nat.mul_div_cancel' hdvd).symm
    have hnp : ∀ p ∈ S, ¬ p ∣ (g n).2 := div_smoothPart_not_dvd S hS_prime hn1
    have hcop : Nat.Coprime (g n).1 (g n).2 := by
      refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
      have hpS : p ∈ S := smoothPart_primeFactors_subset S hS_prime n
        (Nat.mem_primeFactors.mpr ⟨hp, hpa, Nat.ne_of_gt ha1⟩)
      exact hnp p hpS hpb
    have hrc_b : isRoughCop H Z (g n).2 := by
      refine ⟨hb1, fun p hp => ?_, ?_⟩
      · have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        by_contra hle; push Not at hle
        exact hnp p (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr⟩)) hpd
      · refine Nat.coprime_of_dvd fun p hp hpb hpH => ?_
        exact hnp p (Finset.mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨hp, hpH, by omega⟩)) hpb
    have hpf_eq : n.primeFactors.filter (fun p => Z < p ∧ ¬ p ∣ H) = (g n).2.primeFactors := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpn, hZp, hndH⟩
        rw [hn_eq, Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hpn
        rcases hpn with hpa | hpb
        · exfalso
          have hpS := smoothPart_primeFactors_subset S hS_prime n hpa
          rcases Finset.mem_union.mp hpS with h1 | h2
          · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2; omega
          · exact hndH (Nat.dvd_of_mem_primeFactors h2)
        · exact hpb
      · intro hpb
        have hpr := Nat.prime_of_mem_primeFactors hpb
        have hpd := Nat.dvd_of_mem_primeFactors hpb
        have hZp : Z < p := hrc_b.2.1 p hpb
        have hndH : ¬ p ∣ H := fun hH => by
          have := Nat.dvd_gcd hpd hH
          rw [hrc_b.2.2.gcd_eq_one] at this
          exact hpr.not_dvd_one this
        have hpn : p ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans (Nat.div_dvd_of_dvd hdvd), by omega⟩
        exact ⟨hpn, hZp, hndH⟩
    have hcH_eq : cH H Z n = alphaH H Z (g n).2 := by
      rw [cH_eq_prod hZ n hn1, hpf_eq]
      unfold alphaH
      rw [if_pos hrc_b]
    rw [hcH_eq]
    conv_lhs => arg 2; rw [hn_eq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have hA_le : ∑ a ∈ A, (a : ℝ) ^ (-s) ≤ C_S :=
    KcThm16RM.cm_qo1 S hS_prime M hs_pos
  have hB_le : ∑ b ∈ B, |alphaH H Z b| * (b : ℝ) ^ (-s) ≤ Real.exp 20 :=
    sum_abs_alphaH_rpow_const hZ (by linarith)
  have hCS_nn : 0 ≤ C_S := Finset.prod_nonneg fun p hp => by
    have hpr := hS_prime p hp
    have hlt : (p : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (neg_lt_zero.mpr hs_pos)
    exact inv_nonneg.mpr (by linarith)
  let F : ℕ × ℕ → ℝ := fun x => (x.1 : ℝ) ^ (-s) * (|alphaH H Z x.2| * (x.2 : ℝ) ^ (-s))
  calc ∑ n ∈ Finset.range M, (if 1 ≤ n then |cH H Z n| * (n : ℝ) ^ (-s) else 0)
      ≤ ∑ n ∈ Finset.Icc 1 M, |cH H Z n| * (n : ℝ) ^ (-s) := hrange
    _ = ∑ n ∈ Finset.Icc 1 M, F (g n) := Finset.sum_congr rfl hpt
    _ = ∑ x ∈ (Finset.Icc 1 M).image g, F x :=
        (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ x ∈ A ×ˢ B, F x :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx; exact hmaps n hn)
          (fun _ _ _ => by dsimp only [F]; positivity)
    _ = (∑ a ∈ A, (a : ℝ) ^ (-s)) * (∑ b ∈ B, |alphaH H Z b| * (b : ℝ) ^ (-s)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simpa only [F] using (Finset.mul_sum B _ ((a : ℝ) ^ (-s))).symm
    _ ≤ C_S * Real.exp 20 :=
        mul_le_mul hA_le hB_le (Finset.sum_nonneg fun _ _ => by positivity) hCS_nn

lemma summable_abs_cH_log_div {H Z : ℕ} (hZ : 2 ≤ Z) (hH : 1 ≤ H) :
    Summable (fun n : ℕ => if 1 ≤ n then |cH H Z n| * Real.log (n : ℝ) / (n : ℝ) else 0) := by
  have h34 := (summable_abs_cH_rpow (H := H) hZ hH (s := 3 / 4) le_rfl).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => by
    split_ifs with hn
    · exact div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))
        (Nat.cast_nonneg n)
    · exact le_rfl) (fun n => ?_) h34
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div hn_pos.le (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
    calc |cH H Z n| * Real.log (n : ℝ) / (n : ℝ)
        ≤ |cH H Z n| * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) / (n : ℝ) := by gcongr
      _ = 4 * (|cH H Z n| * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ))) := by ring
      _ = 4 * (|cH H Z n| * (n : ℝ) ^ (-(3 / 4 : ℝ))) := by rw [hpow]
  · simp

/-- `EH H Z sigma -> EH H Z 0` as `sigma -> 0+`. -/
theorem tendsto_EH_zero {H Z : ℕ} (hZ : 2 ≤ Z) (hH : 1 ≤ H) :
    Tendsto (EH H Z) (𝓝[>] 0) (nhds (EH H Z 0)) := by
  have hdom : Summable (fun n : ℕ => if 1 ≤ n then |cH H Z n| * (n : ℝ) ^ (-1 : ℝ) else 0) :=
    summable_abs_cH_rpow hZ hH (by norm_num)
  refine tendsto_tsum_of_dominated_convergence hdom (fun n => ?_) ?_
  · by_cases hn : 1 ≤ n
    · simp only [if_pos hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hc : Continuous (fun σ : ℝ => cH H Z n * (n : ℝ) ^ (-(1 + σ))) := by
        exact continuous_const.mul (continuous_const.rpow (continuous_const.add continuous_id).neg
          (fun _ => Or.inl hn_pos.ne'))
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · simp only [if_neg hn]; exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ n
    have hσ0 : 0 < σ := hσ
    by_cases hn : 1 ≤ n
    · rw [if_pos hn, if_pos hn, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)) (abs_nonneg _)
    · rw [if_neg hn, if_neg hn, norm_zero]

/-- `ELogH H Z sigma` is bounded uniformly for `sigma > 0`. -/
theorem ELogH_abs_le {H Z : ℕ} (hZ : 2 ≤ Z) (hH : 1 ≤ H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : ℝ, 0 < σ → |ELogH H Z σ| ≤ M := by
  have hdom := summable_abs_cH_log_div (H := H) hZ hH
  refine ⟨∑' n : ℕ, (if 1 ≤ n then |cH H Z n| * Real.log (n : ℝ) / (n : ℝ) else 0),
    tsum_nonneg (fun n => by
      split_ifs with hn
      · exact div_nonneg (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast hn)))
          (Nat.cast_nonneg n)
      · exact le_rfl), fun σ hσ => ?_⟩
  have hle_pt : ∀ n : ℕ, ‖if 1 ≤ n then cH H Z n * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) else 0‖ ≤
      if 1 ≤ n then |cH H Z n| * Real.log (n : ℝ) / (n : ℝ) else 0 := by
    intro n
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hlog_nn,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        (mul_nonneg (abs_nonneg _) hlog_nn)
    · rw [norm_zero]
  have hs_norm : Summable (fun n : ℕ =>
      ‖if 1 ≤ n then cH H Z n * Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + σ)) else 0‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_pt hdom
  unfold ELogH
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hle_pt hdom)

/-- `GH H Z sigma -> 0` as `sigma -> 0+`. -/
theorem tendsto_GH_zero {H Z : ℕ} (hZ : 2 ≤ Z) (hH : 1 ≤ H) :
    Tendsto (GH H Z) (𝓝[>] 0) (nhds 0) := by
  have h1 := (tendsto_EH_zero (H := H) hZ hH).mul tendsto_zetaR_inv_zero
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  have hzpos : 0 < zetaR σ := lt_of_lt_of_le (by positivity) (zetaR_bounds hσ0).1
  rw [← GH_mul_zetaR_eq_EH hZ hσ0, mul_inv_cancel_right₀ hzpos.ne']

/-- `GLogH H Z sigma -> -EH H Z 0` as `sigma -> 0+`. -/
theorem tendsto_GLogH_neg_EH0 {H Z : ℕ} (hZ : 2 ≤ Z) (hH : 1 ≤ H) :
    Tendsto (GLogH H Z) (𝓝[>] 0) (nhds (-(EH H Z 0))) := by
  obtain ⟨M, hM, hELog⟩ := ELogH_abs_le (H := H) hZ hH
  have hterm1 : Tendsto (fun σ : ℝ => ELogH H Z σ * (zetaR σ)⁻¹) (𝓝[>] 0) (nhds 0) := by
    have hM0 : Tendsto (fun σ : ℝ => M * (zetaR σ)⁻¹) (𝓝[>] 0) (nhds 0) := by
      simpa using tendsto_zetaR_inv_zero.const_mul M
    refine squeeze_zero_norm' ?_ hM0
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : 0 < σ := hσ
    have hzpos : 0 < zetaR σ := lt_of_lt_of_le (by positivity) (zetaR_bounds hσ0).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hzpos)]
    exact mul_le_mul_of_nonneg_right (hELog σ hσ0) (inv_nonneg.mpr hzpos.le)
  have hterm2 : Tendsto (fun σ : ℝ => EH H Z σ * (zetaLogR σ / (zetaR σ) ^ 2))
      (𝓝[>] 0) (nhds (EH H Z 0)) := by
    simpa using (tendsto_EH_zero (H := H) hZ hH).mul tendsto_zetaLogR_div_zetaR_sq
  have hcomb : Tendsto (fun σ : ℝ =>
      ELogH H Z σ * (zetaR σ)⁻¹ - EH H Z σ * (zetaLogR σ / (zetaR σ) ^ 2))
      (𝓝[>] 0) (nhds (0 - EH H Z 0)) := hterm1.sub hterm2
  rw [zero_sub] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  have hzpos : 0 < zetaR σ := lt_of_lt_of_le (by positivity) (zetaR_bounds hσ0).1
  have h1 := GH_mul_zetaR_eq_EH (H := H) hZ hσ0
  have h2 := GLogH_mul_zetaR_add_eq_ELogH (H := H) hZ hσ0
  have hGH : GH H Z σ = EH H Z σ / zetaR σ := (eq_div_iff hzpos.ne').mpr h1
  have hGLog : GLogH H Z σ = (ELogH H Z σ - GH H Z σ * zetaLogR σ) / zetaR σ := by
    rw [eq_div_iff hzpos.ne']; linarith
  rw [hGLog, hGH]
  field_simp [hzpos.ne']

/-! ### Identification `EH N floor(z) 0 = Econst N z` -/

/-- Euler product for `sum_{a : pf(a) subset S} 1 / a = prod_{p in S} (1 - 1/p)^(-1)`. -/
lemma smooth_tsum_eq_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑' a : ℕ, if 1 ≤ a ∧ a.primeFactors ⊆ S then (a : ℝ)⁻¹ else 0) =
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have h1 : (fun a : ℕ => if 1 ≤ a ∧ a.primeFactors ⊆ ∅ then (a : ℝ)⁻¹ else 0) =
        fun a => if a = 1 then (1 : ℝ) else 0 := by
      ext a
      by_cases ha1 : a = 1
      · subst ha1; simp
      · rw [if_neg ha1, if_neg]
        rintro ⟨hge, hsub⟩
        have hempty : a.primeFactors = ∅ := Finset.subset_empty.mp hsub
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd ha1
        have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
        rw [hempty] at hmem; exact Finset.notMem_empty p hmem
    rw [h1, tsum_ite_eq]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, ← ih hS']
    have hp_inv_lt : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast hp.one_lt
    have hgeom : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = ∑' k : ℕ, ((1 : ℝ) / (p : ℝ)) ^ k :=
      (tsum_geometric_of_lt_one (by positivity) hp_inv_lt).symm
    have hs1 : Summable (fun k : ℕ => ((1 : ℝ) / (p : ℝ)) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hp_inv_lt
    let g₂ : ℕ → ℝ := fun b => if 1 ≤ b ∧ b.primeFactors ⊆ S then (b : ℝ)⁻¹ else 0
    have hs2 : Summable g₂ := by
      let C_S : ℝ := ∏ q ∈ S, (1 - (q : ℝ) ^ (-1 : ℝ))⁻¹
      refine summable_of_sum_range_le (c := C_S) (fun _ => by dsimp only [g₂]; split_ifs <;> positivity) fun M => ?_
      have h1 : ∑ b ∈ Finset.range M, g₂ b ≤
          ∑ b ∈ (Finset.Icc 1 M).filter (fun b => b.primeFactors ⊆ S), (b : ℝ) ^ (-1 : ℝ) := by
        dsimp only [g₂]
        rw [← Finset.sum_filter]
        have hsub : (Finset.range M).filter (fun b => 1 ≤ b ∧ b.primeFactors ⊆ S) ⊆
            (Finset.Icc 1 M).filter (fun b => b.primeFactors ⊆ S) := by
          intro b hb
          rw [Finset.mem_filter, Finset.mem_range] at hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.2.1, by omega⟩, hb.2.2⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
        exact Finset.sum_congr rfl fun b _ => (Real.rpow_neg_one (b : ℝ)).symm
      exact h1.trans (KcThm16RM.cm_qo1 S hS' M one_pos)
    have hs2_nn : ∀ b : ℕ, 0 ≤ g₂ b := fun b => by dsimp only [g₂]; split_ifs <;> positivity
    have hprod : Summable (fun x : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ x.1 * g₂ x.2) :=
      hs1.mul_of_nonneg hs2 (fun _ => by positivity) hs2_nn
    change (∑' a : ℕ, if 1 ≤ a ∧ a.primeFactors ⊆ insert p S then (a : ℝ)⁻¹ else 0) =
      (1 - (1 : ℝ) / (p : ℝ))⁻¹ * ∑' b : ℕ, g₂ b
    rw [hgeom, hs1.tsum_mul_tsum hs2 hprod]
    refine tsum_eq_tsum_of_ne_zero_bij (fun x => p ^ x.1.1 * x.1.2) ?_ ?_ ?_
    · intro ⟨⟨k1, b1⟩, hx1⟩ ⟨⟨k2, b2⟩, hx2⟩ heq
      dsimp only at heq
      simp only [Function.mem_support, ne_eq, g₂] at hx1 hx2
      have hb1 : 1 ≤ b1 ∧ b1.primeFactors ⊆ S := by
        by_contra h; rw [if_neg h, mul_zero] at hx1; exact hx1 rfl
      have hb2 : 1 ≤ b2 ∧ b2.primeFactors ⊆ S := by
        by_contra h; rw [if_neg h, mul_zero] at hx2; exact hx2 rfl
      have hnp1 : ¬ p ∣ b1 := fun h => hpS (hb1.2 (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
      have hnp2 : ¬ p ∣ b2 := fun h => hpS (hb2.2 (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
      have hk : k1 = k2 := by
        have h1 : (p ^ k1 * b1).factorization p = k1 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnp1, add_zero]
        have h2 : (p ^ k2 * b2).factorization p = k2 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero]
        rw [← h1, heq, h2]
      subst hk
      exact Subtype.ext (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k1) heq))
    · intro a ha
      simp only [Function.mem_support, ne_eq] at ha
      have ha_cond : 1 ≤ a ∧ a.primeFactors ⊆ insert p S := by
        by_contra h; rw [if_neg h] at ha; exact ha rfl
      set k := a.factorization p
      set b := a / p ^ k
      have hdvd : p ^ k ∣ a := Nat.ordProj_dvd a p
      have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp.pos k)
      have hnp : ¬ p ∣ b := Nat.not_dvd_ordCompl hp (by omega)
      have hbS : b.primeFactors ⊆ S := by
        intro q hq
        have hqd : q ∣ a := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd)
        have hqa : q ∈ a.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, by omega⟩
        rcases Finset.mem_insert.mp (ha_cond.2 hqa) with rfl | hqS
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnp
        · exact hqS
      refine ⟨⟨(k, b), ?_⟩, Nat.mul_div_cancel' hdvd⟩
      simp only [Function.mem_support, ne_eq, g₂]
      rw [ite_eq_left ⟨hb1, hbS⟩]
      have : (0 : ℝ) < ((1 : ℝ) / (p : ℝ)) ^ k * (b : ℝ)⁻¹ := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
        positivity
      exact this.ne'
    · intro ⟨⟨k, b⟩, hx⟩
      dsimp only
      simp only [Function.mem_support, ne_eq, g₂] at hx
      have hb : 1 ≤ b ∧ b.primeFactors ⊆ S := by
        by_contra h; rw [if_neg h, mul_zero] at hx; exact hx rfl
      have hab1 : 1 ≤ p ^ k * b := Nat.mul_pos (Nat.one_le_pow k p hp.pos) hb.1
      have habS : (p ^ k * b).primeFactors ⊆ insert p S := by
        intro q hq
        rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega), Finset.mem_union] at hq
        rcases hq with h1 | h2
        · have hqp : q ∣ p := (Nat.prime_of_mem_primeFactors h1).prime.dvd_of_dvd_pow
            (Nat.dvd_of_mem_primeFactors h1)
          have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h1) hp).mp hqp
          rw [hqeq]; exact Finset.mem_insert_self p S
        · exact Finset.mem_insert_of_mem (hb.2 h2)
      dsimp only [g₂]
      rw [ite_eq_left ⟨hab1, habS⟩, ite_eq_left hb]
      push_cast
      rw [mul_inv, one_div, inv_pow]

/-- Finite-prime Euler product for `cH`: for any finite set `P` of primes `> Z` not dividing `H`,
    `sum_{pf(b) subset P} cH(b) / b = prod_{p in P} (1 - 1 / (p - 1)^2)`. -/
lemma rough_finite_tsum_eq_prod {H Z : ℕ} (hZ : 2 ≤ Z) (hH : 1 ≤ H) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Z < p ∧ ¬ p ∣ H) :
    (∑' b : ℕ, if 1 ≤ b ∧ b.primeFactors ⊆ P then cH H Z b * (b : ℝ) ^ (-1 : ℝ) else 0) =
      ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have h1 : (fun b : ℕ => if 1 ≤ b ∧ b.primeFactors ⊆ ∅ then cH H Z b * (b : ℝ) ^ (-1 : ℝ) else 0) =
        fun b => if b = 1 then (1 : ℝ) else 0 := by
      ext b
      by_cases hb1 : b = 1
      · subst hb1; simp [cH, fH_one]
      · rw [if_neg hb1, if_neg]
        rintro ⟨hge, hsub⟩
        have hempty : b.primeFactors = ∅ := Finset.subset_empty.mp hsub
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hb1
        have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
        rw [hempty] at hmem; exact Finset.notMem_empty p hmem
    rw [h1, tsum_ite_eq]
  | insert p S hpS ih =>
    have ⟨hp, hZp, hndH⟩ := hP p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ Z < q ∧ ¬ q ∣ H := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, ← ih hS']
    let w : ℕ → ℝ := fun k => (if k = 0 then (1 : ℝ) else -(1 : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ)⁻¹) ^ k
    have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hw_abs : Summable (fun k : ℕ => ‖w k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_geometric_of_lt_one (by positivity) hp_inv_lt)
      dsimp only [w]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)) k)]
      have h1 : |if k = 0 then (1 : ℝ) else -(1 : ℝ) / ((p : ℝ) - 1)| ≤ 1 := by
        split_ifs
        · simp
        · rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith), one_div]
          exact inv_le_one_of_one_le₀ (by linarith)
      calc _ ≤ 1 * ((p : ℝ)⁻¹) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((p : ℝ)⁻¹) ^ k := one_mul _
    have hw_sum : (∑' k : ℕ, w k) = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      rw [hw_abs.of_norm.tsum_eq_zero_add]
      have hw0 : w 0 = 1 := by simp [w]
      rw [hw0]
      have hshift : (∑' k : ℕ, w (k + 1)) = -(1 : ℝ) / ((p : ℝ) - 1) * (p : ℝ)⁻¹ *
          ∑' k : ℕ, ((p : ℝ)⁻¹) ^ k := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        simp only [w, Nat.succ_ne_zero, ite_false, pow_succ]
        ring
      rw [hshift, tsum_geometric_of_lt_one (by positivity) hp_inv_lt]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]
      ring
    have hs2_abs : Summable (fun b : ℕ =>
        ‖if 1 ≤ b ∧ b.primeFactors ⊆ S then cH H Z b * (b : ℝ) ^ (-1 : ℝ) else 0‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
        (summable_abs_cH_rpow (H := H) hZ hH (s := 1) (by norm_num))
      split_ifs with h1 h2
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _)]
      · exfalso; exact h2 h1.1
      · rw [norm_zero]; positivity
      · rw [norm_zero]
    have hprod_abs : Summable (fun x : ℕ × ℕ =>
        ‖w x.1 * (if 1 ≤ x.2 ∧ x.2.primeFactors ⊆ S then cH H Z x.2 * (x.2 : ℝ) ^ (-1 : ℝ) else 0)‖) := by
      simpa only [norm_mul] using hw_abs.mul_of_nonneg hs2_abs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [← hw_sum, hw_abs.of_norm.tsum_mul_tsum hs2_abs.of_norm hprod_abs.of_norm]
    refine tsum_eq_tsum_of_ne_zero_bij (fun x => p ^ x.1.1 * x.1.2) ?_ ?_ ?_
    · intro ⟨⟨k1, b1⟩, hx1⟩ ⟨⟨k2, b2⟩, hx2⟩ heq
      dsimp only at heq
      simp only [Function.mem_support, ne_eq] at hx1 hx2
      have hb1 : 1 ≤ b1 ∧ b1.primeFactors ⊆ S := by
        by_contra h; rw [if_neg h, mul_zero] at hx1; exact hx1 rfl
      have hb2 : 1 ≤ b2 ∧ b2.primeFactors ⊆ S := by
        by_contra h; rw [if_neg h, mul_zero] at hx2; exact hx2 rfl
      have hnp1 : ¬ p ∣ b1 := fun h => hpS (hb1.2 (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
      have hnp2 : ¬ p ∣ b2 := fun h => hpS (hb2.2 (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
      have hk : k1 = k2 := by
        have h1 : (p ^ k1 * b1).factorization p = k1 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnp1, add_zero]
        have h2 : (p ^ k2 * b2).factorization p = k2 := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero]
        rw [← h1, heq, h2]
      subst hk
      exact Subtype.ext (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k1) heq))
    · intro b hb
      simp only [Function.mem_support, ne_eq] at hb
      have hb_cond : 1 ≤ b ∧ b.primeFactors ⊆ insert p S := by
        by_contra h; rw [if_neg h] at hb; exact hb rfl
      set k := b.factorization p
      set b' := b / p ^ k
      have hdvd : p ^ k ∣ b := Nat.ordProj_dvd b p
      have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp.pos k)
      have hnp : ¬ p ∣ b' := Nat.not_dvd_ordCompl hp (by omega)
      have hb'S : b'.primeFactors ⊆ S := by
        intro q hq
        have hqd : q ∣ b := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd)
        have hqb : q ∈ b.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, by omega⟩
        rcases Finset.mem_insert.mp (hb_cond.2 hqb) with rfl | hqS
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnp
        · exact hqS
      refine ⟨⟨(k, b'), ?_⟩, Nat.mul_div_cancel' hdvd⟩
      simp only [Function.mem_support, ne_eq]
      rw [ite_eq_left ⟨hb'1, hb'S⟩]
      have hw_ne : w k ≠ 0 := by
        dsimp only [w]
        have hp_inv_ne : ((p : ℝ)⁻¹) ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero (by linarith))
        refine mul_ne_zero ?_ hp_inv_ne
        split_ifs
        · exact one_ne_zero
        · exact div_ne_zero (by norm_num) (by linarith)
      have hc_ne : cH H Z b' ≠ 0 := by
        rw [cH_eq_prod hZ b' hb'1]
        refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
        have hq' := (Finset.mem_filter.mp hq).2
        have : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
        exact div_ne_zero (by norm_num) (by linarith)
      have hb'_ne : (b' : ℝ) ^ (-1 : ℝ) ≠ 0 := by
        rw [Real.rpow_neg_one]; exact inv_ne_zero (by exact_mod_cast (by omega : b' ≠ 0))
      exact mul_ne_zero hw_ne (mul_ne_zero hc_ne hb'_ne)
    · intro ⟨⟨k, b⟩, hx⟩
      dsimp only
      simp only [Function.mem_support, ne_eq] at hx
      have hb : 1 ≤ b ∧ b.primeFactors ⊆ S := by
        by_contra h; rw [if_neg h, mul_zero] at hx; exact hx rfl
      have hnp : ¬ p ∣ b := fun h => hpS (hb.2 (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))
      have hab1 : 1 ≤ p ^ k * b := Nat.mul_pos (Nat.one_le_pow k p hp.pos) hb.1
      have habS : (p ^ k * b).primeFactors ⊆ insert p S := by
        intro q hq
        rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega), Finset.mem_union] at hq
        rcases hq with h1 | h2
        · have hqp : q ∣ p := (Nat.prime_of_mem_primeFactors h1).prime.dvd_of_dvd_pow
            (Nat.dvd_of_mem_primeFactors h1)
          have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h1) hp).mp hqp
          rw [hqeq]; exact Finset.mem_insert_self p S
        · exact Finset.mem_insert_of_mem (hb.2 h2)
      rw [if_pos ⟨hab1, habS⟩, if_pos hb]
      have hcop : Nat.Coprime (p ^ k) b := (hp.coprime_iff_not_dvd.mpr hnp).pow_left k
      have hc_mul : cH H Z (p ^ k * b) =
          (if k = 0 then (1 : ℝ) else -(1 : ℝ) / ((p : ℝ) - 1)) * cH H Z b := by
        rw [cH_eq_prod hZ (p ^ k * b) hab1, cH_eq_prod hZ b hb.1,
          Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega), Finset.filter_union,
          Finset.prod_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors)]
        congr 1
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [ite_eq_right hk0, Nat.primeFactors_pow p hk0, hp.primeFactors, Finset.filter_singleton,
            ite_eq_left ⟨hZp, hndH⟩, Finset.prod_singleton]
      rw [hc_mul]
      dsimp only [w]
      rw [Nat.cast_mul, Real.rpow_neg_one, Real.rpow_neg_one, mul_inv, Nat.cast_pow, inv_pow]
      ring

/-- Exact Euler product identity `EH N floor(z) 0 = Econst N z` for `1 <= N`, `2 <= z`. -/
theorem EH_zero_eq_Econst {N : ℕ} {z : ℝ} (hN : 1 ≤ N) (hz : 2 ≤ z) :
    EH N ⌊z⌋₊ 0 = Econst N z := by
  set Z := ⌊z⌋₊
  have hZ2 : 2 ≤ Z := Nat.le_floor (by exact_mod_cast hz)
  have hN0 : N ≠ 0 := by omega
  let Pz : Finset ℕ := (Finset.Icc 1 Z).filter Nat.Prime
  let PN : Finset ℕ := N.primeFactors.filter (fun p : ℕ => z < (p : ℝ))
  let S : Finset ℕ := Pz ∪ PN
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
  have hS_disj : Disjoint Pz PN := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have hle : p ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have hgt : z < (p : ℝ) := (Finset.mem_filter.mp hp2).2
    have : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hle) (Nat.floor_le (by linarith))
    linarith
  have hS_eq : S = Pz ∪ N.primeFactors := by
    ext p; simp only [S, Pz, PN, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hgt : z < (p : ℝ)
        · exact Or.inr ⟨h, hgt⟩
        · push Not at hgt
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Or.inl ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hgt⟩, hpr⟩
  -- Infinite product on rough primes
  let fR : ℕ → ℝ := fun p =>
    if Nat.Prime p ∧ z < (p : ℝ) ∧ ¬ p ∣ N then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hfR_mp : Multipliable fR :=
    multipliable_one_sub_sq (fun p => Nat.Prime p ∧ z < (p : ℝ) ∧ ¬ p ∣ N) (fun p h => by
      have : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz h.2.1
      have : 2 < p := by exact_mod_cast this
      omega)
  have hrough_eq : (∑' b : ℕ, if isRoughCop N Z b then cH N Z b * (b : ℝ) ^ (-1 : ℝ) else 0) =
      ∏' p : ℕ, fR p := by
    let P_M : ℕ → Finset ℕ := fun M => (Finset.Icc 1 M).filter (fun p => p.Prime ∧ Z < p ∧ ¬ p ∣ N)
    have hM_eq : ∀ M : ℕ,
        (∑' b : ℕ, if 1 ≤ b ∧ b.primeFactors ⊆ P_M M then cH N Z b * (b : ℝ) ^ (-1 : ℝ) else 0) =
          ∏ p ∈ P_M M, (1 - 1 / ((p : ℝ) - 1) ^ 2) := fun M =>
      rough_finite_tsum_eq_prod hZ2 hN (P_M M) (fun p hp => (Finset.mem_filter.mp hp).2)
    have ht_lhs : Tendsto (fun M : ℕ =>
        ∑' b : ℕ, if 1 ≤ b ∧ b.primeFactors ⊆ P_M M then cH N Z b * (b : ℝ) ^ (-1 : ℝ) else 0)
        atTop (nhds (∑' b : ℕ, if isRoughCop N Z b then cH N Z b * (b : ℝ) ^ (-1 : ℝ) else 0)) := by
      have hdom := summable_abs_cH_rpow (H := N) hZ2 hN (s := 1) (by norm_num)
      refine tendsto_tsum_of_dominated_convergence hdom (fun b => ?_) ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop b] with M hM
        have hiff : (1 ≤ b ∧ b.primeFactors ⊆ P_M M) ↔ isRoughCop N Z b := by
          constructor
          · rintro ⟨hb1, hsub⟩
            refine ⟨hb1, fun p hp => (Finset.mem_filter.mp (hsub hp)).2.2.1, ?_⟩
            refine Nat.coprime_of_dvd fun p hp hpb hpN => ?_
            exact (Finset.mem_filter.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpb, by omega⟩))).2.2.2 hpN
          · rintro ⟨hb1, hrough, hcop⟩
            refine ⟨hb1, fun p hp => ?_⟩
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            have hle : p ≤ M := (Nat.le_of_dvd (by omega) hpd).trans hM
            have hnd : ¬ p ∣ N := fun hd => by
              have := Nat.dvd_gcd hpd hd
              rw [hcop.gcd_eq_one] at this; exact hpr.not_dvd_one this
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr, hrough p hp, hnd⟩
        simp only [hiff]
      · filter_upwards with M b
        split_ifs with h1 h2
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _)]
        · exfalso; exact h2 h1.1
        · rw [norm_zero]; positivity
        · rw [norm_zero]
    have ht_rhs : Tendsto (fun M : ℕ => ∏ p ∈ P_M M, (1 - 1 / ((p : ℝ) - 1) ^ 2))
        atTop (nhds (∏' p : ℕ, fR p)) := by
      have hp_fin : ∀ M : ℕ, ∏ p ∈ P_M M, (1 - 1 / ((p : ℝ) - 1) ^ 2) = ∏ p ∈ Finset.range (M + 1), fR p := by
        intro M
        have hfilt : P_M M = (Finset.range (M + 1)).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ) ∧ ¬ p ∣ N) := by
          ext p
          simp only [P_M, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          have hZiff : Z < p ↔ z < (p : ℝ) := Nat.floor_lt (by linarith)
          constructor
          · rintro ⟨⟨h1, h2⟩, hpr, hgt, hnd⟩; exact ⟨by omega, hpr, hZiff.mp hgt, hnd⟩
          · rintro ⟨h2, hpr, hgt, hnd⟩; exact ⟨⟨hpr.one_le, by omega⟩, hpr, hZiff.mpr hgt, hnd⟩
        rw [hfilt, Finset.prod_filter]
      simp_rw [hp_fin]
      exact hfR_mp.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    simp_rw [hM_eq] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_rhs
  -- Combine smooth_tsum_eq_prod and hrough_eq via dirichlet_tsum_mul
  have hs_a : Summable (fun a : ℕ => ‖if 1 ≤ a ∧ a.primeFactors ⊆ S then (a : ℝ)⁻¹ else 0‖) := by
    let C_S : ℝ := ∏ q ∈ S, (1 - (q : ℝ) ^ (-1 : ℝ))⁻¹
    refine summable_of_sum_range_le (c := C_S) (fun _ => norm_nonneg _) fun M => ?_
    have h1 : ∑ a ∈ Finset.range M, ‖if 1 ≤ a ∧ a.primeFactors ⊆ S then (a : ℝ)⁻¹ else 0‖ ≤
        ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.primeFactors ⊆ S), (a : ℝ) ^ (-1 : ℝ) := by
      have hrew : ∀ a : ℕ, ‖if 1 ≤ a ∧ a.primeFactors ⊆ S then (a : ℝ)⁻¹ else 0‖ =
          if 1 ≤ a ∧ a.primeFactors ⊆ S then (a : ℝ)⁻¹ else 0 := fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
      simp_rw [hrew, ← Finset.sum_filter]
      have hsub : (Finset.range M).filter (fun a => 1 ≤ a ∧ a.primeFactors ⊆ S) ⊆
          (Finset.Icc 1 M).filter (fun a => a.primeFactors ⊆ S) := by
        intro a ha; rw [Finset.mem_filter, Finset.mem_range] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha.2.1, by omega⟩, ha.2.2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
      exact Finset.sum_congr rfl fun a _ => (Real.rpow_neg_one (a : ℝ)).symm
    exact h1.trans (KcThm16RM.cm_qo1 S hS_prime M one_pos)
  have hs_b : Summable (fun b : ℕ => ‖if isRoughCop N Z b then cH N Z b * (b : ℝ) ^ (-1 : ℝ) else 0‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
      (summable_abs_cH_rpow (H := N) hZ2 hN (s := 1) (by norm_num))
    split_ifs with h1 h2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _)]
    · exfalso; exact h2 h1.1
    · rw [norm_zero]; positivity
    · rw [norm_zero]
  have hmul := dirichlet_tsum_mul
    (fun a => if 1 ≤ a ∧ a.primeFactors ⊆ S then (a : ℝ)⁻¹ else 0)
    (fun b => if isRoughCop N Z b then cH N Z b * (b : ℝ) ^ (-1 : ℝ) else 0)
    (by simp) (by simp [isRoughCop]) hs_a hs_b
  have hEconst_eq : Econst N z =
      (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏' p : ℕ, fR p) := by
    unfold Econst
    rw [Finset.prod_union hS_disj]
  rw [hEconst_eq, ← smooth_tsum_eq_prod S hS_prime, ← hrough_eq, hmul]
  unfold EH
  refine tsum_congr fun n => ?_
  by_cases hn : 1 ≤ n
  · rw [if_pos hn, if_pos hn, add_zero]
    set a0 := smoothPart S n
    set b0 := n / a0
    have hdvd0 : a0 ∣ n := smoothPart_dvd S hn
    have ha0_pos : 1 ≤ a0 := smoothPart_pos S hS_prime n
    have hb0_pos : 1 ≤ b0 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd0) ha0_pos
    have ha0_sub : a0.primeFactors ⊆ S := smoothPart_primeFactors_subset S hS_prime n
    have hnp0 : ∀ p ∈ S, ¬ p ∣ b0 := div_smoothPart_not_dvd S hS_prime hn
    have hb0_rc : isRoughCop N Z b0 := by
      refine ⟨hb0_pos, fun p hp => ?_, ?_⟩
      · have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        by_contra hle; push Not at hle
        exact hnp0 p (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr⟩)) hpd
      · refine Nat.coprime_of_dvd fun p hp hpb hpN => ?_
        have hpS : p ∈ S := by
          rw [hS_eq]; exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩)
        exact hnp0 p hpS hpb
    have hsingle : (∑ d ∈ n.divisors,
        (if 1 ≤ d ∧ d.primeFactors ⊆ S then (d : ℝ)⁻¹ else 0) *
        (if isRoughCop N Z (n / d) then cH N Z (n / d) * ((n / d : ℕ) : ℝ) ^ (-1 : ℝ) else 0)) =
        (a0 : ℝ)⁻¹ * (cH N Z b0 * (b0 : ℝ) ^ (-1 : ℝ)) := by
      rw [Finset.sum_eq_single a0]
      · rw [if_pos ⟨ha0_pos, ha0_sub⟩, if_pos hb0_rc]
      · intro d hd hda0
        by_cases hcond : (1 ≤ d ∧ d.primeFactors ⊆ S) ∧ isRoughCop N Z (n / d)
        · exfalso; apply hda0
          have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hq_rc := hcond.2
          have hcop_dq : Nat.Coprime d (n / d) := by
            refine Nat.coprime_of_dvd fun p hp hpd hpq => ?_
            have hpS : p ∈ S := hcond.1.2 (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
            rw [hS_eq] at hpS
            rcases Finset.mem_union.mp hpS with h1 | h2
            · have hle : p ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
              have hgt : Z < p := hq_rc.2.1 p (Nat.mem_primeFactors.mpr ⟨hp, hpq, by have := hq_rc.1; omega⟩)
              omega
            · have hpN := Nat.dvd_of_mem_primeFactors h2
              have := Nat.dvd_gcd hpq hpN
              rw [hq_rc.2.2.gcd_eq_one] at this; exact hp.not_dvd_one this
          have hnp_q : ∀ p ∈ S, ¬ p ∣ (n / d) := by
            intro p hpS hpq
            have hpr := hS_prime p hpS
            rw [hS_eq] at hpS
            rcases Finset.mem_union.mp hpS with h1 | h2
            · have hle : p ≤ Z := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
              have hgt : Z < p := hq_rc.2.1 p (Nat.mem_primeFactors.mpr ⟨hpr, hpq, by have := hq_rc.1; omega⟩)
              omega
            · have := Nat.dvd_gcd hpq (Nat.dvd_of_mem_primeFactors h2)
              rw [hq_rc.2.2.gcd_eq_one] at this; exact hpr.not_dvd_one this
          -- Show d = a0 by comparing prime factorizations
          have hmul_eq : d * (n / d) = a0 * b0 := by
            rw [Nat.mul_div_cancel' hd_dvd, Nat.mul_div_cancel' hdvd0]
          have hda : d ∣ a0 := by
            have hcop_db0 : Nat.Coprime d b0 := by
              refine Nat.coprime_of_dvd fun p hp hpd hpb => ?_
              exact hnp0 p (hcond.1.2 (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)) hpb
            exact hcop_db0.dvd_of_dvd_mul_right ⟨n / d, hmul_eq.symm⟩
          have had : a0 ∣ d := by
            have hcop_a0q : Nat.Coprime a0 (n / d) := by
              refine Nat.coprime_of_dvd fun p hp hpa hpq => ?_
              exact hnp_q p (ha0_sub (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)) hpq
            exact hcop_a0q.dvd_of_dvd_mul_right ⟨b0, hmul_eq⟩
          exact Nat.dvd_antisymm hda had
        · by_cases h1 : 1 ≤ d ∧ d.primeFactors ⊆ S
          · have h2 : ¬ isRoughCop N Z (n / d) := fun h => hcond ⟨h1, h⟩
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      · intro hnot
        exfalso; exact hnot (Nat.mem_divisors.mpr ⟨hdvd0, by omega⟩)
    rw [hsingle]
    have hcH_n_eq : cH N Z n = cH N Z b0 := by
      rw [cH_eq_prod hZ2 n hn, cH_eq_prod hZ2 b0 hb0_pos]
      congr 1
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpn, hZp, hndN⟩
        have hpr := Nat.prime_of_mem_primeFactors hpn
        have hne : n = a0 * b0 := (Nat.mul_div_cancel' hdvd0).symm
        rw [hne, Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hpn
        rcases hpn with hpa | hpb
        · exfalso
          have hpS := ha0_sub hpa
          rw [hS_eq] at hpS
          rcases Finset.mem_union.mp hpS with h1 | h2
          · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2; omega
          · exact hndN (Nat.dvd_of_mem_primeFactors h2)
        · exact ⟨hpb, hZp, hndN⟩
      · rintro ⟨hpb, hZp, hndN⟩
        have hpr := Nat.prime_of_mem_primeFactors hpb
        have hpd := Nat.dvd_of_mem_primeFactors hpb
        exact ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpd.trans (Nat.div_dvd_of_dvd hdvd0), by omega⟩, hZp, hndN⟩
    rw [hcH_n_eq, Real.rpow_neg_one, Real.rpow_neg_one]
    have hne : (n : ℝ) = (a0 : ℝ) * (b0 : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd0).symm
    rw [hne, mul_inv]; ring
  · rw [if_neg hn, if_neg hn]

/-! ### Final Lemma 8.4 bounds -/

/-- Passing `M -> infinity` and then `sigma -> 0+` in `tail_fH_uniform` gives exact tail bounds
    on `sum_{d <= y} fH(d)` and `sum_{d <= y} fH(d) log d + EH H Z 0`. -/
theorem lem84_raw_bounds (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧
      ∀ (N H Z y : ℕ), 2 ≤ N → 1 ≤ H → H ≤ N ^ 2 → 8 ≤ Z →
        (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (y : ℝ) → (100 : ℝ) ≤ (y : ℝ) →
        let δ := (1 : ℝ) / (32 * Real.log (Z : ℝ))
        let err := B₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
          B₂ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)
        |∑ d ∈ Finset.Icc 1 y, fH H Z d| ≤ err ∧
        |∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) + EH H Z 0| ≤ err := by
  obtain ⟨B₁, B₂, hB₁, hB₂, htail⟩ := tail_fH_uniform hQ7f
  obtain ⟨C₁, K₁, hC₁, hK₁, hMf⟩ := Mf_bound_of_q7f hQ7f
  refine ⟨B₁, B₂, hB₁, hB₂, fun N H Z y hN hH1 hHN2 hZ8 hyN hy100 => ?_⟩
  dsimp only
  set δ : ℝ := 1 / (32 * Real.log (Z : ℝ))
  set err : ℝ := B₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
    B₂ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)
  have hZ2 : 2 ≤ Z := by omega
  -- For any fixed sigma in (0, 1], let M -> infty
  have hσ_bounds : ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      |GH H Z σ - ∑ d ∈ Finset.Icc 1 y, fH H Z d * (d : ℝ) ^ (-σ)| ≤ err ∧
      |GLogH H Z σ - ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)| ≤ err := by
    intro σ hσ0 hσ1
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
    -- Boundary term |Mf H Z M| * (log M) * M^(-(1+sigma)) -> 0 as M -> infty
    have hMf_growth : ∀ M : ℕ, y < M →
        |Mf H Z M| ≤ (C₁ + K₁ * (Real.log (Z : ℝ)) ^ 6) * (M : ℝ) := by
      intro M hM
      have hMy : (y : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM.le
      have hM100 : (100 : ℝ) ≤ (M : ℝ) := hy100.trans hMy
      have hb := hMf N H Z M hN hH1 hHN2 hZ8 (hyN.trans hMy) hM100
      have hM85 : (M : ℝ) ^ ((85 : ℝ) / 100) ≤ (M : ℝ) := by
        calc (M : ℝ) ^ ((85 : ℝ) / 100) ≤ (M : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (M : ℝ) := Real.rpow_one _
      have hMrank : ((M : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) ≤ 1 := by
        have hbase : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 32) :=
          Real.one_le_rpow (by linarith) (by norm_num)
        exact Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr (by positivity))
      have h1 : C₁ * (M : ℝ) ^ ((85 : ℝ) / 100) ≤ C₁ * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM85 hC₁.le
      have h2 : K₁ * (M : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
            ((M : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) ≤
          K₁ * (Real.log (Z : ℝ)) ^ 6 * (M : ℝ) := by
        have hnn : 0 ≤ K₁ * (M : ℝ) * (Real.log (Z : ℝ)) ^ 6 := by positivity
        calc _ ≤ K₁ * (M : ℝ) * (Real.log (Z : ℝ)) ^ 6 * 1 :=
              mul_le_mul_of_nonneg_left hMrank hnn
          _ = _ := by ring
      linarith
    set A_M : ℝ := C₁ + K₁ * (Real.log (Z : ℝ)) ^ 6
    have hbdry1 : Tendsto (fun M : ℕ => |Mf H Z M| * (M : ℝ) ^ (-(1 + σ))) atTop (nhds 0) := by
      have htop : Tendsto (fun M : ℕ => A_M * (M : ℝ) ^ (-σ)) atTop (nhds 0) := by
        simpa using ((tendsto_rpow_neg_atTop hσ0).comp tendsto_natCast_atTop_atTop).const_mul A_M
      refine squeeze_zero_norm' ?_ htop
      filter_upwards [eventually_gt_atTop y] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have : (100 : ℝ) ≤ (M : ℝ) := hy100.trans (by exact_mod_cast hM.le); linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc |Mf H Z M| * (M : ℝ) ^ (-(1 + σ))
          ≤ (A_M * (M : ℝ)) * (M : ℝ) ^ (-(1 + σ)) :=
            mul_le_mul_of_nonneg_right (hMf_growth M hM) (by positivity)
        _ = A_M * ((M : ℝ) * (M : ℝ) ^ (-(1 + σ))) := by ring
        _ = A_M * (M : ℝ) ^ (-σ) := by
            congr 1
            conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hbdry2 : Tendsto (fun M : ℕ =>
        |Mf H Z M| * (Real.log (M : ℝ) * (M : ℝ) ^ (-(1 + σ)))) atTop (nhds 0) := by
      have hlog : Tendsto (fun x : ℝ => Real.log x * x ^ (-σ)) atTop (nhds 0) := by
        have h1 := (isLittleO_log_rpow_atTop (show 0 < σ / 2 by linarith)).tendsto_div_nhds_zero
        have h2 := h1.mul (tendsto_rpow_neg_atTop (show 0 < σ / 2 by linarith))
        rw [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
        congr 2; ring
      have htop : Tendsto (fun M : ℕ => A_M * (Real.log (M : ℝ) * (M : ℝ) ^ (-σ))) atTop (nhds 0) := by
        simpa using (hlog.comp tendsto_natCast_atTop_atTop).const_mul A_M
      refine squeeze_zero_norm' ?_ htop
      filter_upwards [eventually_gt_atTop y] with M hM
      have hM100 : (100 : ℝ) ≤ (M : ℝ) := hy100.trans (by exact_mod_cast hM.le)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc |Mf H Z M| * (Real.log (M : ℝ) * (M : ℝ) ^ (-(1 + σ)))
          ≤ (A_M * (M : ℝ)) * (Real.log (M : ℝ) * (M : ℝ) ^ (-(1 + σ))) :=
            mul_le_mul_of_nonneg_right (hMf_growth M hM) (by positivity)
        _ = A_M * (Real.log (M : ℝ) * ((M : ℝ) * (M : ℝ) ^ (-(1 + σ)))) := by ring
        _ = A_M * (Real.log (M : ℝ) * (M : ℝ) ^ (-σ)) := by
            congr 2
            conv_lhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add hM_pos]; congr 1; ring
    constructor
    · have hs := (summable_norm_fH_rpow (H := H) hZ2 hσ0).of_norm
      have ht_sum : Tendsto (fun M : ℕ => |∑ d ∈ Finset.Ioc y M, fH H Z d * (d : ℝ) ^ (-σ)|)
          atTop (nhds |GH H Z σ - ∑ d ∈ Finset.Icc 1 y, fH H Z d * (d : ℝ) ^ (-σ)|) := by
        have ht0 := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have ht1 := (ht0.sub (tendsto_const_nhds (x := ∑ d ∈ Finset.Icc 1 y, fH H Z d * (d : ℝ) ^ (-σ)))).abs
        refine ht1.congr' ?_
        filter_upwards [eventually_gt_atTop y] with M hM
        congr 1
        have hpart : ∑ d ∈ Finset.range (M + 1), fH H Z d * (d : ℝ) ^ (-σ) =
            ∑ d ∈ Finset.Icc 1 M, fH H Z d * (d : ℝ) ^ (-σ) := by
          have hsp : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
            ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp), fH_zero, zero_mul, zero_add]
        have hsp2 : Finset.Icc 1 M = Finset.Icc 1 y ∪ Finset.Ioc y M := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 y) (Finset.Ioc y M) := by
          rw [Finset.disjoint_left]; intro d h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        change (∑ d ∈ Finset.range (M + 1), fH H Z d * (d : ℝ) ^ (-σ)) -
            ∑ d ∈ Finset.Icc 1 y, fH H Z d * (d : ℝ) ^ (-σ) = _
        rw [hpart, hsp2, Finset.sum_union hdisj, add_sub_cancel_left]
      have ht_rhs : Tendsto (fun M : ℕ => |Mf H Z M| * (M : ℝ) ^ (-(1 + σ)) + err)
          atTop (nhds (0 + err)) := hbdry1.add tendsto_const_nhds
      rw [zero_add] at ht_rhs
      exact le_of_tendsto_of_tendsto ht_sum ht_rhs (by
        filter_upwards [eventually_gt_atTop y] with M hM
        exact (htail N H Z y M σ hN hH1 hHN2 hZ8 hyN hy100 hM hσ0 hσ1).1)
    · have hs := (summable_norm_fH_log_rpow (H := H) hZ2 hσ0).of_norm
      have ht_sum : Tendsto (fun M : ℕ =>
            |∑ d ∈ Finset.Ioc y M, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)|)
          atTop (nhds |GLogH H Z σ - ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)|) := by
        have ht0 := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have ht1 := (ht0.sub (tendsto_const_nhds (x := ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)))).abs
        refine ht1.congr' ?_
        filter_upwards [eventually_gt_atTop y] with M hM
        congr 1
        have hpart : ∑ d ∈ Finset.range (M + 1), fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ) =
            ∑ d ∈ Finset.Icc 1 M, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ) := by
          have hsp : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
            ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp), fH_zero, zero_mul, zero_mul, zero_add]
        have hsp2 : Finset.Icc 1 M = Finset.Icc 1 y ∪ Finset.Ioc y M := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 y) (Finset.Ioc y M) := by
          rw [Finset.disjoint_left]; intro d h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        change (∑ d ∈ Finset.range (M + 1), fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)) -
            ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ) = _
        rw [hpart, hsp2, Finset.sum_union hdisj, add_sub_cancel_left]
      have ht_rhs : Tendsto (fun M : ℕ =>
          |Mf H Z M| * (Real.log (M : ℝ) * (M : ℝ) ^ (-(1 + σ))) + err)
          atTop (nhds (0 + err)) := hbdry2.add tendsto_const_nhds
      rw [zero_add] at ht_rhs
      exact le_of_tendsto_of_tendsto ht_sum ht_rhs (by
        filter_upwards [eventually_gt_atTop y] with M hM
        exact (htail N H Z y M σ hN hH1 hHN2 hZ8 hyN hy100 hM hσ0 hσ1).2)
  -- Now let sigma -> 0+
  have hmem_Ioc : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  constructor
  · have hfin : Tendsto (fun σ : ℝ => ∑ d ∈ Finset.Icc 1 y, fH H Z d * (d : ℝ) ^ (-σ))
        (𝓝[>] 0) (nhds (∑ d ∈ Finset.Icc 1 y, fH H Z d)) := by
      have hcont : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
          Continuous (fun σ : ℝ => ∑ d ∈ s, fH H Z d * (d : ℝ) ^ (-σ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp [continuous_const]
        | insert d t hdt ih =>
          intro h1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1 d (Finset.mem_insert_self d t)
          have hterm : Continuous (fun σ : ℝ => fH H Z d * (d : ℝ) ^ (-σ)) :=
            continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl hd_pos.ne'))
          have hrest := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
          simp_rw [Finset.sum_insert hdt]
          exact hterm.add hrest
      have hc := hcont (Finset.Icc 1 y) (fun d hd => (Finset.mem_Icc.mp hd).1)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun σ : ℝ => |GH H Z σ - ∑ d ∈ Finset.Icc 1 y, fH H Z d * (d : ℝ) ^ (-σ)|)
        (𝓝[>] 0) (nhds |0 - ∑ d ∈ Finset.Icc 1 y, fH H Z d|) :=
      ((tendsto_GH_zero hZ2 hH1).sub hfin).abs
    rw [zero_sub, abs_neg] at hlim
    exact le_of_tendsto hlim (by
      filter_upwards [hmem_Ioc] with σ hσ
      exact (hσ_bounds σ hσ.1 hσ.2).1)
  · have hfin : Tendsto (fun σ : ℝ => ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ))
        (𝓝[>] 0) (nhds (∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ))) := by
      have hcont : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
          Continuous (fun σ : ℝ => ∑ d ∈ s, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp [continuous_const]
        | insert d t hdt ih =>
          intro h1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1 d (Finset.mem_insert_self d t)
          have hterm : Continuous (fun σ : ℝ => fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)) :=
            continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl hd_pos.ne'))
          have hrest := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
          simp_rw [Finset.sum_insert hdt]
          exact hterm.add hrest
      have hc := hcont (Finset.Icc 1 y) (fun d hd => (Finset.mem_Icc.mp hd).1)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun σ : ℝ =>
          |GLogH H Z σ - ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) * (d : ℝ) ^ (-σ)|)
        (𝓝[>] 0) (nhds |-(EH H Z 0) - ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ)|) :=
      ((tendsto_GLogH_neg_EH0 hZ2 hH1).sub hfin).abs
    have habs_eq : |-(EH H Z 0) - ∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ)| =
        |∑ d ∈ Finset.Icc 1 y, fH H Z d * Real.log (d : ℝ) + EH H Z 0| := by
      rw [← abs_neg]; congr 1; ring
    rw [habs_eq] at hlim
    exact le_of_tendsto hlim (by
      filter_upwards [hmem_Ioc] with σ hσ
      exact (hσ_bounds σ hσ.1 hσ.2).2)

/-- Lemma 8.4 (Karalis-Cleveland, Section 8.3): for fixed `zeta in (0, 1)` and `A > 0`,
    for all sufficiently large `N`, `z = exp((log N)^zeta)`, `Z = floor(z)`,
    `N^(1/20) <= y <= N`, and any `1 <= H <= N^2`:
    `|sum_{d <= y} fH H Z d| <= L^(-A)` and when `H = N`,
    `|sum_{d <= y} fH N Z d * log d + Econst N z| <= L^(-A)`. -/
theorem lem84_asymptotic (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ζ A : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      let Z := ⌊z⌋₊
      ∀ (H y : ℕ), 1 ≤ H → H ≤ N ^ 2 →
        (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (y : ℝ) → y ≤ N →
        |∑ d ∈ Finset.Icc 1 y, fH H Z d| ≤ L ^ (-A) ∧
        (H = N → |∑ d ∈ Finset.Icc 1 y, fH N Z d * Real.log (d : ℝ) + Econst N z| ≤ L ^ (-A)) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hraw⟩ := lem84_raw_bounds hQ7f
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 100 ≤ (N : ℝ) ^ ((1 : ℝ) / 20) ∧
      8 ≤ Real.exp (Real.log (N : ℝ) ^ ζ) ∧ 1 ≤ Real.log (N : ℝ) := by
    have ha := eventually_ge_atTop (2 : ℕ)
    have hb := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (100 : ℝ))
    have hc := ((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hζ0)).comp hL_tend).eventually
      (eventually_ge_atTop (8 : ℝ))
    have hd := hL_tend.eventually (eventually_ge_atTop (1 : ℝ))
    exact ha.and (hb.and (hc.and hd))
  have h2 : ∀ᶠ N : ℕ in atTop,
      B₁ * (N : ℝ) ^ (-(1 / 200 : ℝ)) ≤ (1 / 2) * Real.log (N : ℝ) ^ (-A) := by
    have ho := (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 200 by norm_num)).bound
      (show (0 : ℝ) < 1 / (2 * B₁) by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (ho.and (eventually_ge_atTop (3 : ℝ)))]
      with N ⟨hN, hN3⟩
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos A),
      abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at hN
    rw [Real.rpow_neg hNpos.le, Real.rpow_neg hLpos.le]
    have hmul : B₁ * Real.log (N : ℝ) ^ A ≤ (1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 200) := by
      have := mul_le_mul_of_nonneg_left hN hB₁.le
      calc B₁ * Real.log (N : ℝ) ^ A ≤ B₁ * (1 / (2 * B₁) * (N : ℝ) ^ ((1 : ℝ) / 200)) := this
        _ = (1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 200) := by field_simp [hB₁.ne']
    have hpos1 : 0 < (N : ℝ) ^ ((1 : ℝ) / 200) := Real.rpow_pos_of_pos hNpos _
    have hpos2 : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hLpos _
    calc B₁ * ((N : ℝ) ^ ((1 : ℝ) / 200))⁻¹
        = (B₁ * Real.log (N : ℝ) ^ A) * ((N : ℝ) ^ ((1 : ℝ) / 200))⁻¹ * (Real.log (N : ℝ) ^ A)⁻¹ := by
          field_simp [hpos1.ne', hpos2.ne']
      _ ≤ ((1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 200)) * ((N : ℝ) ^ ((1 : ℝ) / 200))⁻¹ *
            (Real.log (N : ℝ) ^ A)⁻¹ := by gcongr
      _ = (1 / 2) * (Real.log (N : ℝ) ^ A)⁻¹ := by field_simp [hpos1.ne']
  have h3 : ∀ᶠ N : ℕ in atTop,
      2 * B₂ * Real.log (N : ℝ) ^ (8 * ζ + 1) *
        Real.exp (-(1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)) ≤
      (1 / 2) * Real.log (N : ℝ) ^ (-A) := by
    have h1ζ : 0 < 1 - ζ := by linarith
    have ho := ((isLittleO_rpow_exp_pos_mul_atTop ((8 * ζ + 1 + A) / (1 - ζ))
      (show (0 : ℝ) < 1 / 640 by norm_num)).comp_tendsto (tendsto_rpow_atTop h1ζ)).bound
      (show (0 : ℝ) < 1 / (4 * B₂) by positivity)
    filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))] with N ⟨hN, hL1⟩
    simp only [Function.comp] at hN
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hpos : 0 ≤ Real.log (N : ℝ) ^ (1 - ζ) := Real.rpow_nonneg hLpos.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos _),
      abs_of_pos (Real.exp_pos _), ← Real.rpow_mul hLpos.le,
      show (1 - ζ) * ((8 * ζ + 1 + A) / (1 - ζ)) = 8 * ζ + 1 + A by field_simp [h1ζ.ne']] at hN
    have hmul : 2 * B₂ * Real.log (N : ℝ) ^ (8 * ζ + 1 + A) ≤
        (1 / 2) * Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)) := by
      have := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * B₂ by positivity)
      calc 2 * B₂ * Real.log (N : ℝ) ^ (8 * ζ + 1 + A)
          ≤ 2 * B₂ * (1 / (4 * B₂) * Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ))) := this
        _ = (1 / 2) * Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)) := by
            field_simp [hB₂.ne']; ring
    have hexp_inv : Real.exp (-(1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)) =
        (Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hLA_pos : 0 < Real.log (N : ℝ) ^ A := Real.rpow_pos_of_pos hLpos A
    have hLA_add : Real.log (N : ℝ) ^ (8 * ζ + 1) * Real.log (N : ℝ) ^ A =
        Real.log (N : ℝ) ^ (8 * ζ + 1 + A) := (Real.rpow_add hLpos _ _).symm
    rw [hexp_inv, Real.rpow_neg hLpos.le]
    calc 2 * B₂ * Real.log (N : ℝ) ^ (8 * ζ + 1) *
            (Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)))⁻¹
        = (2 * B₂ * (Real.log (N : ℝ) ^ (8 * ζ + 1) * Real.log (N : ℝ) ^ A)) *
            (Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)))⁻¹ *
            (Real.log (N : ℝ) ^ A)⁻¹ := by field_simp [hLA_pos.ne']
      _ = (2 * B₂ * Real.log (N : ℝ) ^ (8 * ζ + 1 + A)) *
            (Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)))⁻¹ *
            (Real.log (N : ℝ) ^ A)⁻¹ := by rw [hLA_add]
      _ ≤ ((1 / 2) * Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ))) *
            (Real.exp ((1 / 640 : ℝ) * Real.log (N : ℝ) ^ (1 - ζ)))⁻¹ *
            (Real.log (N : ℝ) ^ A)⁻¹ := by gcongr
      _ = (1 / 2) * (Real.log (N : ℝ) ^ A)⁻¹ := by
            field_simp [(Real.exp_pos _).ne']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1.and (h2.and h3))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨⟨hN2, hN100, hz8, hL1⟩, hbd1, hbd2⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set z := Real.exp (L ^ ζ)
  set Z := ⌊z⌋₊
  intro H y hH1 hHN2 hyN hy_le_N
  have hZ8 : 8 ≤ Z := Nat.le_floor hz8
  have hy100 : (100 : ℝ) ≤ (y : ℝ) := hN100.trans hyN
  have hrb := hraw N H Z y hN2 hH1 hHN2 hZ8 hyN hy100
  dsimp only at hrb
  set δ : ℝ := 1 / (32 * Real.log (Z : ℝ))
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
  have hZle : (Z : ℝ) ≤ z := Nat.floor_le (Real.exp_pos _).le
  have hlogZ_le : Real.log (Z : ℝ) ≤ L ^ ζ := by
    calc Real.log (Z : ℝ) ≤ Real.log z := Real.log_le_log hZpos hZle
      _ = L ^ ζ := Real.log_exp _
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hlogy_ge : L / 20 ≤ Real.log (y : ℝ) := by
    calc L / 20 = Real.log ((N : ℝ) ^ ((1 : ℝ) / 20)) := by rw [Real.log_rpow hNpos]; ring
      _ ≤ Real.log (y : ℝ) := Real.log_le_log (by positivity) hyN
  have hlogy_le : Real.log (y : ℝ) ≤ L := Real.log_le_log hy_pos (by exact_mod_cast hy_le_N)
  have herr_le : B₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) +
        B₂ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) ≤ L ^ (-A) := by
    have ht1 : B₁ * (y : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (1 / 2) * L ^ (-A) := by
      have hy_pow : (y : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 200 : ℝ)) := by
        calc (y : ℝ) ^ (-(1 / 10 : ℝ))
            ≤ ((N : ℝ) ^ ((1 : ℝ) / 20)) ^ (-(1 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hyN (by norm_num)
          _ = (N : ℝ) ^ (-(1 / 200 : ℝ)) := by
              rw [← Real.rpow_mul hNpos.le]; norm_num
      exact (mul_le_mul_of_nonneg_left hy_pow hB₁.le).trans hbd1
    have ht2 : B₂ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ) ≤
        (1 / 2) * L ^ (-A) := by
      have hZ8pow : (Real.log (Z : ℝ)) ^ 8 ≤ L ^ (8 * ζ) := by
        calc (Real.log (Z : ℝ)) ^ 8 ≤ (L ^ ζ) ^ 8 :=
              pow_le_pow_left₀ hlogZ_pos.le hlogZ_le 8
          _ = (L ^ ζ) ^ ((8 : ℕ) : ℝ) := (Real.rpow_natCast _ 8).symm
          _ = L ^ (8 * ζ) := by rw [← Real.rpow_mul hLpos.le]; congr 1; ring
      have hly2 : Real.log (y : ℝ) + 1 ≤ 2 * L := by linarith
      have hy_exp : (y : ℝ) ^ (-δ) ≤ Real.exp (-(1 / 640 : ℝ) * L ^ (1 - ζ)) := by
        rw [Real.rpow_def_of_pos hy_pos]
        apply Real.exp_le_exp.mpr
        have h1 : (1 / 640 : ℝ) * L ^ (1 - ζ) ≤ Real.log (y : ℝ) * δ := by
          have hL_split : L = L ^ ζ * L ^ (1 - ζ) := by
            rw [← Real.rpow_add hLpos]; simp
          have hLζ_pos : 0 < L ^ ζ := Real.rpow_pos_of_pos hLpos ζ
          have hδ_ge : 1 / (32 * L ^ ζ) ≤ δ :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          calc (1 / 640 : ℝ) * L ^ (1 - ζ)
              = (L / 20) * (1 / (32 * L ^ ζ)) := by
                conv_rhs => arg 1; arg 1; rw [hL_split]
                field_simp [hLζ_pos.ne']; ring
            _ ≤ Real.log (y : ℝ) * δ :=
                mul_le_mul hlogy_ge hδ_ge (by positivity) (by linarith)
        linarith
      have hL_comb : L ^ (8 * ζ) * L = L ^ (8 * ζ + 1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]
      calc B₂ * (Real.log (Z : ℝ)) ^ 8 * (Real.log (y : ℝ) + 1) * (y : ℝ) ^ (-δ)
          ≤ B₂ * (L ^ (8 * ζ)) * (2 * L) * Real.exp (-(1 / 640 : ℝ) * L ^ (1 - ζ)) := by gcongr
        _ = 2 * B₂ * (L ^ (8 * ζ) * L) * Real.exp (-(1 / 640 : ℝ) * L ^ (1 - ζ)) := by ring
        _ = 2 * B₂ * L ^ (8 * ζ + 1) * Real.exp (-(1 / 640 : ℝ) * L ^ (1 - ζ)) := by rw [hL_comb]
        _ ≤ (1 / 2) * L ^ (-A) := hbd2
    linarith
  refine ⟨hrb.1.trans herr_le, fun hHN => ?_⟩
  subst hHN
  have hz2 : 2 ≤ z := by linarith
  have hEeq : EH H Z 0 = Econst H z := EH_zero_eq_Econst hH1 hz2
  rw [← hEeq]
  exact hrb.2.trans herr_le

end

end KcThm16.TypeI
