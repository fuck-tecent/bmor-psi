import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Log

theorem Conjectures.TriangleLogSaving.M01a1 :
∀ (K : ℕ) (ψ : ℕ → ℝ) (τ : ℝ),
  4 ≤ K →
  let Ptail : Finset ℕ := (Finset.Icc 1 K).filter (fun p : ℕ => Nat.Prime p ∧ Real.sqrt (K : ℝ) < (p : ℝ))
  let Hset : Finset ℕ := (Finset.Icc 1 K).filter
    (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.sqrt (K : ℝ))
  let a : ℕ → ℂ := fun n =>
    ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * ((n.factorization p : ℝ) * ψ p : ℝ))
  let term : ℕ → ℂ := fun n =>
    a n * Complex.exp (((-1 / 2 : ℂ) - Complex.I * (τ : ℂ)) * (Real.log (n : ℝ) : ℂ))
  let FH : ℂ := ∑ n ∈ Hset, term n
  let φp : ℕ → ℂ := fun p =>
    Complex.exp (((-1 / 2 : ℂ) - Complex.I * (τ : ℂ)) * (Real.log (p : ℝ) : ℂ)) *
      ∑ m ∈ Finset.Icc 1 (K / p), term m
  (∀ n ∈ Finset.Icc 1 K, n ∉ Hset →
    ∃! pair : ℕ × ℕ, pair.1 ∈ Ptail ∧ pair.2 ∈ Finset.Icc 1 (K / pair.1) ∧
      pair.2 ∈ Hset ∧ n = pair.2 * pair.1) ∧
  (∀ p ∈ Ptail, (K : ℝ) / 2 < (p : ℝ) → K / p = 1) ∧
  (∑ n ∈ Finset.Icc 1 K, term n) =
    FH + ∑ p ∈ Ptail, Complex.exp (Complex.I * (ψ p : ℂ)) * φp p := by
  intro K ψ τ _ P H a term FH φ
  have small (p m : ℕ) (hp : p ∈ P) (hm : m ∈ Finset.Icc 1 (K / p)) :
      m ∈ H ∧ p ∉ m.primeFactors := by
    obtain ⟨_, hpr, hbig⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hmk := (Nat.le_div_iff_mul_le hpr.pos).mp hm2
    have hmr : (m : ℝ) ≤ Real.sqrt K := by
      by_contra! h
      have hh := (mul_le_mul_of_nonneg_left hbig.le (Real.sqrt_nonneg _)).trans_lt (mul_lt_mul_of_pos_right h (Real.sqrt_nonneg _ |>.trans_lt hbig))
      rw [← sq, Real.sq_sqrt (by positivity)] at hh
      exact (not_lt_of_ge hmk) (by exact_mod_cast hh)
    have hq : ∀ q ∈ m.primeFactors, (q : ℝ) ≤ Real.sqrt K := by
      intro q h
      have hle := Nat.le_of_dvd (show 0 < m from hm1) (Nat.mem_primeFactors.mp h).2.1
      exact le_trans (by exact_mod_cast hle : (q : ℝ) ≤ m) hmr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hm1, hm2.trans (Nat.div_le_self _ _)⟩, hq⟩, fun h => hbig.not_ge (hq p h)⟩
  have unique (p m q n : ℕ) (hp : p ∈ P) (_hm : m ∈ H)
      (hq : q ∈ P) (hn : n ∈ H) (e : m * p = n * q) : p = q ∧ m = n := by
    obtain ⟨_, pp, bp⟩ := Finset.mem_filter.mp hp
    have pq := (Finset.mem_filter.mp hq).2.1
    have nm : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hf : p ∈ (n * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pp, e ▸ dvd_mul_left p m, mul_ne_zero nm pq.ne_zero⟩
    rw [Nat.primeFactors_mul nm pq.ne_zero, pq.primeFactors, Finset.mem_union,
      Finset.mem_singleton] at hf
    have he := hf.resolve_left (fun h => bp.not_ge ((Finset.mem_filter.mp hn).2 p h))
    subst q
    exact ⟨rfl, Nat.mul_right_cancel pp.pos e⟩
  have dec (n : ℕ) (hn : n ∈ Finset.Icc 1 K) (h : n ∉ H) :
      ∃! pair : ℕ × ℕ, pair.1 ∈ P ∧ pair.2 ∈ Finset.Icc 1 (K / pair.1) ∧
        pair.2 ∈ H ∧ n = pair.2 * pair.1 := by
    have bad : ¬ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Real.sqrt K :=
      fun hh => h (Finset.mem_filter.mpr ⟨hn, hh⟩)
    push Not at bad
    obtain ⟨p, hp, hb⟩ := bad
    obtain ⟨pp, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hpk := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (Finset.mem_Icc.mp hn).2
    have ht : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pp.pos, hpk⟩, pp, hb⟩
    have hi : n / p ∈ Finset.Icc 1 (K / p) := Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd) pp.pos,
       Nat.div_le_div_right (Finset.mem_Icc.mp hn).2⟩
    have hh := (small p _ ht hi).1
    refine ⟨(p, n / p), ⟨ht, hi, hh, (Nat.div_mul_cancel hd).symm⟩, ?_⟩
    rintro ⟨q, m⟩ ⟨hq, _, hm, he⟩
    obtain ⟨e, f⟩ := unique q m p _ hq hm ht hh (he.symm.trans (Nat.div_mul_cancel hd).symm)
    exact Prod.ext e f
  refine ⟨dec, ?_, ?_⟩
  · intro p hp h
    obtain ⟨hi, pp, _⟩ := Finset.mem_filter.mp hp
    have h1 := Nat.div_pos (Finset.mem_Icc.mp hi).2 pp.pos
    have h2 : K / p < 2 := (Nat.div_lt_iff_lt_mul pp.pos).mpr (by
      exact_mod_cast (show (K : ℝ) < 2 * p by linarith))
    omega
  · have sub : H ⊆ Finset.Icc 1 K := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff sub, add_comm]
    apply congrArg (FH + ·)
    symm
    simp only [φ, Finset.mul_sum]
    rw [Finset.sum_sigma']
    apply Finset.sum_bij (fun x _ => x.2 * x.1)
    · rintro ⟨p,m⟩ hx
      obtain ⟨hp, hm⟩ := Finset.mem_sigma.mp hx
      obtain ⟨_, pp, hb⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have hpos := Nat.mul_pos (show 0 < m from hm1) pp.pos
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpos, (Nat.le_div_iff_mul_le pp.pos).mp hm2⟩, fun h => ?_⟩
      exact hb.not_ge ((Finset.mem_filter.mp h).2 p
        (Nat.mem_primeFactors.mpr ⟨pp, dvd_mul_left p m, hpos.ne'⟩))
    · rintro ⟨p,m⟩ hx ⟨q,n⟩ hy e
      obtain ⟨hp, hm⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hq, hn⟩ := Finset.mem_sigma.mp hy
      obtain ⟨rfl, rfl⟩ := unique p m q n hp (small p m hp hm).1 hq (small q n hq hn).1 e
      rfl
    · intro n hn
      obtain ⟨hi, hh⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨⟨p,m⟩, ⟨hp, hm, _, he⟩, _⟩ := dec n hi hh
      exact ⟨⟨p,m⟩, Finset.mem_sigma.mpr ⟨hp, hm⟩, he.symm⟩
    · rintro ⟨p,m⟩ hx
      obtain ⟨hp, hm⟩ := Finset.mem_sigma.mp hx
      have pp : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
      have h0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hm).1
      have hnp := (small p m hp hm).2
      have hz := Nat.factorization_eq_zero_of_not_dvd
        (show ¬ p ∣ m from fun h => hnp (Nat.mem_primeFactors.mpr ⟨pp,h,h0⟩))
      have ha : a (m*p) = Complex.exp (Complex.I * (ψ p : ℂ)) * a m := by
        unfold a
        rw [Nat.primeFactors_mul h0 pp.ne_zero, pp.primeFactors, Finset.union_comm,
          Finset.singleton_union, Finset.prod_insert hnp, Nat.factorization_mul h0 pp.ne_zero,
          pp.factorization]
        congr 1
        · simp [hz]
        · apply Finset.prod_congr rfl
          intro q hq
          have hne : p ≠ q := by rintro rfl; contradiction
          simp [Ne.symm hne]
      dsimp only [term]
      rw [ha, Nat.cast_mul, Real.log_mul (by exact_mod_cast h0) (by exact_mod_cast pp.ne_zero),
        Complex.ofReal_add, mul_add, Complex.exp_add]
      ring

