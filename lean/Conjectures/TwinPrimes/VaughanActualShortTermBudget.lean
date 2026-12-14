import Mathlib

/-!
Proof of L-twin-primes-vaughan-actual-short-term-budget (constant C = 10).

For each modulus `q`, Vaughan's identity (proved here in the ring of arithmetic functions as
`Λ = Λ≤V + μ≤U * log - μ≤U * Λ≤V * 1 + μ>U * (Λ>V * 1)`) writes the difference between the
centered Mangoldt block and the hyperbolic Moebius term as three short sums.
The kernel `K q a` is periodic in multiples of `m` with zero mean over each period, so all its
running sums along `m d` are bounded by 2. Summation by parts then bounds the logarithmic sum by
`4 log N` for each `m ≤ U`, the `Λ e` sum by `4 U V log N`, and the `n ≤ V` sum by `2 V log N`.
Summing over the `Q` moduli in `(Q, 2Q]` gives `10 Q U V log N`.
-/

namespace Conjectures.TwinPrimes.ShortBudgetAux

theorem rearr (f g h : ℕ → ℝ) (N M : ℕ) (hNM : N ≤ M) :
    ∑ n ∈ Finset.Icc 1 N, (∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2) * h n =
    ∑ m ∈ Finset.Icc 1 M, f m * ∑ d ∈ Finset.Icc 1 (N / m), g d * h (m * d) := by
  set P := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 N)).filter (fun x : ℕ × ℕ => x.1 * x.2 ≤ N)
    with hP
  have hR : ∑ m ∈ Finset.Icc 1 M, f m * ∑ d ∈ Finset.Icc 1 (N / m), g d * h (m * d) =
      ∑ x ∈ P, f x.1 * (g x.2 * h (x.1 * x.2)) := by
    rw [Finset.sum_finset_product P (Finset.Icc 1 M) (fun m => Finset.Icc 1 (N / m))]
    · apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
    · intro p
      simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, _⟩, h5⟩
        refine ⟨⟨h1, h2⟩, h3, ?_⟩
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
        exact h5
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        rw [Nat.le_div_iff_mul_le (by omega)] at h4
        have h5 : p.1 * p.2 ≤ N := by rw [mul_comm]; exact h4
        have h6 : p.2 ≤ p.1 * p.2 := Nat.le_mul_of_pos_left _ (by omega)
        exact ⟨⟨⟨h1, h2⟩, h3, by omega⟩, h5⟩
  rw [hR]
  have hmaps : ∀ x ∈ P, x.1 * x.2 ∈ Finset.Icc 1 N := by
    intro x hx
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, _⟩, h3, _⟩, h5⟩ := hx
    refine Finset.mem_Icc.mpr ⟨?_, h5⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hfib : P.filter (fun x => x.1 * x.2 = n) = n.divisorsAntidiagonal := by
    ext x
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, hn0⟩
      have hx1 : x.1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h
        omega
      have hx2 : x.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h
        omega
      have h1 : x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩, h⟩
  rw [hfib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [hx']
  ring

noncomputable def muT (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ U then (ArithmeticFunction.moebius m : ℝ) else 0, by simp⟩

noncomputable def lamT (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then ArithmeticFunction.vonMangoldt n else 0, by simp⟩

theorem muT_apply (U m : ℕ) :
    muT U m = if m ≤ U then (ArithmeticFunction.moebius m : ℝ) else 0 := rfl

theorem lamT_apply (V n : ℕ) :
    lamT V n = if n ≤ V then ArithmeticFunction.vonMangoldt n else 0 := rfl

theorem sum_restrict (s t : Finset ℕ) (hst : s ⊆ t) (F G : ℕ → ℝ)
    (h0 : ∀ x ∈ t, x ∉ s → F x = 0) (hFG : ∀ x ∈ s, F x = G x) :
    ∑ x ∈ t, F x = ∑ x ∈ s, G x := by
  rw [← Finset.sum_subset hst h0]
  exact Finset.sum_congr rfl hFG

theorem vaughan_ring (U V : ℕ) :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      lamT V + muT U * ArithmeticFunction.log -
        muT U * lamT V * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) +
      ((((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)) - muT U) *
        ((ArithmeticFunction.vonMangoldt - lamT V) *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) := by
  have hμζ : (((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hΛζ : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) =
      ArithmeticFunction.log := ArithmeticFunction.vonMangoldt_mul_zeta
  linear_combination (lamT V - ArithmeticFunction.vonMangoldt) * hμζ + muT U * hΛζ

theorem vaughan_split (N U V : ℕ) (h : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * h n -
      ∑ m ∈ Finset.Ioc U N, (ArithmeticFunction.moebius m : ℝ) *
        ∑ r ∈ Finset.Ioc V (N / m),
          (∑ d ∈ r.divisors.filter (fun d => V < d), ArithmeticFunction.vonMangoldt d) * h (m * r) =
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ V), ArithmeticFunction.vonMangoldt n * h n +
      ∑ m ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius m : ℝ) *
        ∑ d ∈ Finset.Icc 1 (N / m), Real.log d * h (m * d) -
      ∑ m ∈ Finset.Icc 1 U, ∑ e ∈ Finset.Icc 1 V,
        (ArithmeticFunction.moebius m : ℝ) * ArithmeticFunction.vonMangoldt e *
          ∑ k ∈ Finset.Icc 1 (N / (m * e)), h (m * e * k) := by
  set ζR : ArithmeticFunction ℝ := ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) :
    ArithmeticFunction ℝ) with hζR
  set μR : ArithmeticFunction ℝ := ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) :
    ArithmeticFunction ℝ) with hμR
  have hadd : ∀ (f g : ArithmeticFunction ℝ) (n : ℕ), (f + g) n = f n + g n := fun _ _ _ => rfl
  have hsub : ∀ (f g : ArithmeticFunction ℝ) (n : ℕ), (f - g) n = f n - g n := fun _ _ _ => rfl
  have hζ1 : ∀ k, 1 ≤ k → ζR k = 1 := by
    intro k hk
    rw [hζR, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (by omega)]
    simp
  have hμ : ∀ m, μR m = (ArithmeticFunction.moebius m : ℝ) := by
    intro m
    rw [hμR, ArithmeticFunction.intCoe_apply]
  have hpt : ∀ n, ArithmeticFunction.vonMangoldt n * h n =
      lamT V n * h n + (muT U * ArithmeticFunction.log) n * h n -
        (muT U * lamT V * ζR) n * h n +
        ((μR - muT U) * ((ArithmeticFunction.vonMangoldt - lamT V) * ζR)) n * h n := by
    intro n
    have := congrArg (fun F : ArithmeticFunction ℝ => F n) (vaughan_ring U V)
    simp only [hadd, hsub] at this
    rw [this]
    ring
  rw [Finset.sum_congr rfl (fun n _ => hpt n)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA : ∑ n ∈ Finset.Icc 1 N, lamT V n * h n =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ V), ArithmeticFunction.vonMangoldt n * h n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [lamT_apply]
    split_ifs <;> simp
  have hB : ∑ n ∈ Finset.Icc 1 N, (muT U * ArithmeticFunction.log) n * h n =
      ∑ m ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius m : ℝ) *
        ∑ d ∈ Finset.Icc 1 (N / m), Real.log d * h (m * d) := by
    simp only [ArithmeticFunction.mul_apply]
    rw [rearr (fun m => muT U m) (fun d => ArithmeticFunction.log d) h N (max N U)
      (le_max_left _ _)]
    apply sum_restrict
    · intro m hm
      have := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨this.1, this.2.trans (le_max_right _ _)⟩
    · intro m hm hm'
      have h1 := Finset.mem_Icc.mp hm
      have h2 : ¬ m ≤ U := fun h => hm' (Finset.mem_Icc.mpr ⟨h1.1, h⟩)
      rw [muT_apply, if_neg h2, zero_mul]
    · intro m hm
      rw [muT_apply, if_pos (Finset.mem_Icc.mp hm).2]
      congr 1
  have hC : ∑ n ∈ Finset.Icc 1 N, (muT U * lamT V * ζR) n * h n =
      ∑ m ∈ Finset.Icc 1 U, ∑ e ∈ Finset.Icc 1 V,
        (ArithmeticFunction.moebius m : ℝ) * ArithmeticFunction.vonMangoldt e *
          ∑ k ∈ Finset.Icc 1 (N / (m * e)), h (m * e * k) := by
    set M1 := max N (max U (U * V)) with hM1
    have hNM1 : N ≤ M1 := le_max_left _ _
    have hUM1 : U ≤ M1 := (le_max_left _ _).trans (le_max_right _ _)
    have hUVM1 : U * V ≤ M1 := (le_max_right _ _).trans (le_max_right _ _)
    simp only [ArithmeticFunction.mul_apply]
    rw [rearr (fun j => ∑ y ∈ j.divisorsAntidiagonal, muT U y.1 * lamT V y.2) (fun d => ζR d) h
      N M1 hNM1]
    rw [rearr (fun m => muT U m) (fun e => lamT V e)
      (fun j => ∑ d ∈ Finset.Icc 1 (N / j), ζR d * h (j * d)) M1 M1 le_rfl]
    apply sum_restrict
    · intro m hm
      have := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨this.1, this.2.trans hUM1⟩
    · intro m hm hm'
      have h1 := Finset.mem_Icc.mp hm
      have h2 : ¬ m ≤ U := fun h => hm' (Finset.mem_Icc.mpr ⟨h1.1, h⟩)
      rw [muT_apply, if_neg h2, zero_mul]
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      rw [muT_apply, if_pos hm'.2, Finset.mul_sum]
      apply sum_restrict
      · intro e he
        have := Finset.mem_Icc.mp he
        refine Finset.mem_Icc.mpr ⟨this.1, ?_⟩
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc e * m ≤ V * U := Nat.mul_le_mul this.2 hm'.2
          _ = U * V := Nat.mul_comm _ _
          _ ≤ M1 := hUVM1
      · intro e he he'
        have h1 := Finset.mem_Icc.mp he
        have h2 : ¬ e ≤ V := fun h => he' (Finset.mem_Icc.mpr ⟨h1.1, h⟩)
        rw [lamT_apply, if_neg h2, zero_mul, mul_zero]
      · intro e he
        rw [lamT_apply, if_pos (Finset.mem_Icc.mp he).2, ← mul_assoc]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [hζ1 k (Finset.mem_Icc.mp hk).1, one_mul]
  have hD : ∑ n ∈ Finset.Icc 1 N,
      ((μR - muT U) * ((ArithmeticFunction.vonMangoldt - lamT V) * ζR)) n * h n =
      ∑ m ∈ Finset.Ioc U N, (ArithmeticFunction.moebius m : ℝ) *
        ∑ r ∈ Finset.Ioc V (N / m),
          (∑ d ∈ r.divisors.filter (fun d => V < d), ArithmeticFunction.vonMangoldt d) *
            h (m * r) := by
    simp only [ArithmeticFunction.mul_apply (f := μR - muT U)]
    rw [rearr (fun m => (μR - muT U) m)
      (fun r => ((ArithmeticFunction.vonMangoldt - lamT V) * ζR) r) h N N le_rfl]
    apply sum_restrict
    · intro m hm
      have := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · intro m hm hm'
      have h1 := Finset.mem_Icc.mp hm
      have h2 : m ≤ U := by
        by_contra hc
        exact hm' (Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩)
      rw [hsub, hμ, muT_apply, if_pos h2, sub_self, zero_mul]
    · intro m hm
      have hm' := Finset.mem_Ioc.mp hm
      have h2 : ¬ m ≤ U := by omega
      rw [hsub, hμ, muT_apply, if_neg h2, sub_zero]
      congr 1
      apply sum_restrict
      · intro r hr
        have := Finset.mem_Ioc.mp hr
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      · intro r hr hr'
        have h1 := Finset.mem_Icc.mp hr
        have hrV : r ≤ V := by
          by_contra hc
          exact hr' (Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩)
        rw [ArithmeticFunction.coe_mul_zeta_apply]
        have : ∑ i ∈ r.divisors, (ArithmeticFunction.vonMangoldt - lamT V) i = 0 := by
          apply Finset.sum_eq_zero
          intro d hd
          have hdr : d ≤ r := Nat.divisor_le hd
          rw [hsub, lamT_apply, if_pos (by omega), sub_self]
        rw [this, zero_mul]
      · intro r _
        rw [ArithmeticFunction.coe_mul_zeta_apply, Finset.sum_filter]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        rw [hsub, lamT_apply]
        split_ifs with h1 h2 <;> first | omega | simp
  rw [hA, hB, hC, hD]
  ring

noncomputable def fS (q a m d : ℕ) : ℝ :=
  (if m * d % q = a % q then (1 : ℝ) else 0) -
    (if (m * d).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)

theorem cop_mod (n q : ℕ) : n.Coprime q ↔ (n % q).Coprime q := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm n q, Nat.gcd_rec]

theorem fS_per (q a m j x : ℕ) : fS q a m (q * j + x) = fS q a m x := by
  have h1 : m * (q * j + x) % q = m * x % q := by
    rw [show m * (q * j + x) = m * x + q * (m * j) by ring, Nat.add_mul_mod_self_left]
  have h2 : (m * (q * j + x)).Coprime q ↔ (m * x).Coprime q := by
    rw [cop_mod, h1, ← cop_mod]
  unfold fS
  rw [h1]
  by_cases hc : (m * x).Coprime q
  · rw [if_pos (h2.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (h2.mp h)), if_neg hc]

theorem sum_ite_c (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (c : ℝ) :
    ∑ x ∈ s, (if p x then c else 0) = ((s.filter p).card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem fS_sum (q a m s : ℕ) : ∑ x ∈ Finset.range s, fS q a m x =
    (((Finset.range s).filter (fun x => m * x % q = a % q)).card : ℝ) -
    (((Finset.range s).filter (fun x => (m * x).Coprime q)).card : ℝ) *
      (1 / (q.totient : ℝ)) := by
  unfold fS
  rw [Finset.sum_sub_distrib, sum_ite_c, sum_ite_c, mul_one]

theorem cop_of_sol {q a m x : ℕ} (ha : a.Coprime q) (h : m * x % q = a % q) :
    m.Coprime q := by
  have h1 : (m * x).Coprime q := by
    rw [cop_mod, h, ← cop_mod]
    exact ha
  exact (Nat.coprime_mul_iff_left.mp h1).1

theorem sol_unique {q a m x y : ℕ} (ha : a.Coprime q) (hx : x < q) (hy : y < q)
    (h1 : m * x % q = a % q) (h2 : m * y % q = a % q) : x = y := by
  have hm : m.Coprime q := cop_of_sol ha h1
  have h : m * x ≡ m * y [MOD q] := h1.trans h2.symm
  have h' : x ≡ y [MOD q] := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.mp hm) h
  have e : x % q = y % q := h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e

theorem cardA (q a m : ℕ) (hq : 0 < q) (ha : a.Coprime q) (hm : m.Coprime q) :
    ((Finset.range q).filter (fun x => m * x % q = a % q)).card = 1 := by
  obtain ⟨x0, hx0, hx0e⟩ := Nat.exists_mul_mod_eq_of_coprime a hm hq.ne'
  rw [Finset.card_eq_one]
  refine ⟨x0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx0, hx0e⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    exact sol_unique ha (Finset.mem_range.mp hy1) hx0 hy2 hx0e

theorem cardA_le (q a m s : ℕ) (hs : s ≤ q) (ha : a.Coprime q) :
    ((Finset.range s).filter (fun x => m * x % q = a % q)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
  exact sol_unique ha (lt_of_lt_of_le (Finset.mem_range.mp hx1) hs)
    (lt_of_lt_of_le (Finset.mem_range.mp hy1) hs) hx2 hy2

theorem cardB_le (q m s : ℕ) (hs : s ≤ q) :
    ((Finset.range s).filter (fun x => (m * x).Coprime q)).card ≤ q.totient := by
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx1) hs),
    Nat.coprime_comm.mp (Nat.coprime_mul_iff_left.mp hx2).2⟩

theorem cardB (q m : ℕ) (hm : m.Coprime q) :
    ((Finset.range q).filter (fun x => (m * x).Coprime q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h
    exact Nat.coprime_comm.mp (Nat.coprime_mul_iff_left.mp h).2
  · intro h
    exact Nat.coprime_mul_iff_left.mpr ⟨hm, Nat.coprime_comm.mp h⟩

theorem fS_period (q a m : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    ∑ x ∈ Finset.range q, fS q a m x = 0 := by
  by_cases hm : m.Coprime q
  · rw [fS_sum, cardA q a m hq ha hm, cardB q m hm]
    have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    rw [Nat.cast_one, mul_one_div_cancel hφ, sub_self]
  · apply Finset.sum_eq_zero
    intro x _
    unfold fS
    have h1 : ¬ (m * x % q = a % q) := fun h => hm (cop_of_sol ha h)
    have h2 : ¬ (m * x).Coprime q := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    rw [if_neg h1, if_neg h2, sub_zero]

theorem fS_mult (q a m : ℕ) (hq : 0 < q) (ha : a.Coprime q) (j : ℕ) :
    ∑ x ∈ Finset.range (q * j), fS q a m x = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, ← fS_period q a m hq ha]
    exact Finset.sum_congr rfl fun x _ => fS_per q a m j x

theorem fS_rem (q a m s : ℕ) (hq : 0 < q) (ha : a.Coprime q) (hs : s ≤ q) :
    |∑ x ∈ Finset.range s, fS q a m x| ≤ 2 := by
  rw [fS_sum]
  have hA := cardA_le q a m s hs ha
  have hB := cardB_le q m s hs
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hA' : (((Finset.range s).filter (fun x => m * x % q = a % q)).card : ℝ) ≤ 1 := by
    exact_mod_cast hA
  have hB' : (((Finset.range s).filter (fun x => (m * x).Coprime q)).card : ℝ) *
      (1 / (q.totient : ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hφ]
    exact_mod_cast hB
  have hA0 : (0 : ℝ) ≤ ((Finset.range s).filter (fun x => m * x % q = a % q)).card :=
    Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (((Finset.range s).filter (fun x => (m * x).Coprime q)).card : ℝ) *
      (1 / (q.totient : ℝ)) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem psum_range (q a m X : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    |∑ d ∈ Finset.range X, ((if m * d % q = a % q then (1 : ℝ) else 0) -
      (if (m * d).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0))| ≤ 2 := by
  show |∑ d ∈ Finset.range X, fS q a m d| ≤ 2
  rw [← Nat.div_add_mod X q, Finset.sum_range_add, fS_mult q a m hq ha, zero_add]
  have e : ∑ x ∈ Finset.range (X % q), fS q a m (q * (X / q) + x) =
      ∑ x ∈ Finset.range (X % q), fS q a m x :=
    Finset.sum_congr rfl fun x _ => fS_per q a m (X / q) x
  rw [e]
  exact fS_rem q a m (X % q) hq ha (Nat.mod_lt X hq).le

theorem log_mono_nat {x y : ℕ} (h : x ≤ y) : Real.log (x : ℝ) ≤ Real.log (y : ℝ) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg y
  · exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem abel_log (g : ℕ → ℝ) (X : ℕ) (hG : ∀ n, |∑ d ∈ Finset.range n, g d| ≤ 2) :
    |∑ d ∈ Finset.range X, Real.log (d : ℝ) * g d| ≤ 4 * Real.log ((X - 1 : ℕ) : ℝ) := by
  have h := Finset.sum_range_by_parts (fun i : ℕ => Real.log (i : ℝ)) g X
  simp only [smul_eq_mul] at h
  rw [h]
  have hA : |Real.log ((X - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range X, g i| ≤
      2 * Real.log ((X - 1 : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hG X) (Real.log_natCast_nonneg _)
  have hB : |∑ i ∈ Finset.range (X - 1), (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) *
      ∑ j ∈ Finset.range (i + 1), g j| ≤ 2 * Real.log ((X - 1 : ℕ) : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ i ∈ Finset.range (X - 1),
        |(Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) * ∑ j ∈ Finset.range (i + 1), g j| ≤
          2 * (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) := by
      intro i _
      have hd : 0 ≤ Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) :=
        sub_nonneg.mpr (log_mono_nat (Nat.le_succ i))
      rw [abs_mul, abs_of_nonneg hd, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG (i + 1)) hd
    refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    have ht := Finset.sum_range_sub (fun i : ℕ => Real.log (i : ℝ)) (X - 1)
    simp only [Nat.cast_zero, Real.log_zero, sub_zero] at ht
    push_cast at ht ⊢
    rw [ht]
  push_cast at hA hB ⊢
  calc _ ≤ _ + _ := abs_sub _ _
    _ ≤ 2 * Real.log ((X - 1 : ℕ) : ℝ) + 2 * Real.log ((X - 1 : ℕ) : ℝ) := add_le_add hA hB
    _ = 4 * Real.log ((X - 1 : ℕ) : ℝ) := by ring

theorem icc_eq_range (f : ℕ → ℝ) (X : ℕ) :
    ∑ d ∈ Finset.Icc 1 X, f d = ∑ d ∈ Finset.range (X + 1), f d - f 0 := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (X + 1)]
    ring

end Conjectures.TwinPrimes.ShortBudgetAux

open Conjectures.TwinPrimes.ShortBudgetAux in
theorem Conjectures.TwinPrimes.VaughanActualShortTermBudget : (by
  classical
  exact
    let K := fun (q a n : ℕ) => (if n % q = a % q then (1 : ℝ) else 0) -
      (if n.Coprime q then (1 : ℝ)/(q.totient : ℝ) else 0)
    let β := fun V r : ℕ => ∑ d ∈ r.divisors.filter (fun d => V<d), ArithmeticFunction.vonMangoldt d
    ∃ C : ℝ, 0<C ∧ ∀ N Q U V : ℕ, 4≤N → 1≤Q → 2≤U → 2≤V → U*V≤N →
      ∀ (a : ℕ → ℕ) (c : ℕ → ℝ), (∀ q ∈ Finset.Ioc Q (2*Q), (a q).Coprime q ∧ |c q| ≤ 1) →
      let T := ∑ q ∈ Finset.Ioc Q (2*Q), c q * ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n*K q (a q) n
      let B := ∑ q ∈ Finset.Ioc Q (2*Q), c q *
        ∑ m ∈ Finset.Ioc U N, (ArithmeticFunction.moebius m : ℝ) *
          ∑ r ∈ Finset.Ioc V (N/m), β V r * K q (a q) (m*r)
      |T-B| ≤ C*(Q : ℝ)*(U : ℝ)*(V : ℝ)*Real.log (N : ℝ)) := by
  classical
  intro K β
  refine ⟨10, by norm_num, ?_⟩
  intro N Q U V hN hQ hU hV hUV a c hac T B
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hU2 : (2 : ℝ) ≤ U := by exact_mod_cast hU
  have hV2 : (2 : ℝ) ≤ V := by exact_mod_cast hV
  have hUN : U ≤ N := by
    have : U * 1 ≤ U * V := Nat.mul_le_mul_left U (by omega)
    omega
  have hVN : V ≤ N := by
    have : 1 * V ≤ U * V := Nat.mul_le_mul_right V (by omega)
    omega
  -- pointwise bound on the kernel
  have hKb : ∀ q, 0 < q → ∀ b n, |K q b n| ≤ 2 := by
    intro q hq b n
    have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have h1 : |(if n % q = b % q then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |(if n.Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)| ≤ 1 := by
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact (div_le_one (by linarith)).mpr hφ
      · norm_num
    calc |K q b n| ≤ _ + _ := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hD : ∀ q ∈ Finset.Ioc Q (2 * Q),
      |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * K q (a q) n -
        ∑ m ∈ Finset.Ioc U N, (ArithmeticFunction.moebius m : ℝ) *
          ∑ r ∈ Finset.Ioc V (N / m), β V r * K q (a q) (m * r)| ≤
        10 * ((U : ℝ) * (V : ℝ) * Real.log (N : ℝ)) := by
    intro q hq
    have hqpos : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have ha := (hac q hq).1
    have hsplit := vaughan_split N U V (K q (a q))
    rw [hsplit]
    -- running sums of the kernel along multiples of m
    have hP : ∀ m n, |∑ d ∈ Finset.range n, K q (a q) (m * d)| ≤ 2 :=
      fun m n => psum_range q (a q) m n hqpos ha
    have hPicc : ∀ m X, |∑ d ∈ Finset.Icc 1 X, K q (a q) (m * d)| ≤ 4 := by
      intro m X
      rw [icc_eq_range]
      calc _ ≤ _ + _ := abs_sub _ _
        _ ≤ 2 + 2 := add_le_add (hP m (X + 1)) (hKb q hqpos _ _)
        _ = 4 := by norm_num
    -- first piece
    have h1 : |∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ V),
        ArithmeticFunction.vonMangoldt n * K q (a q) n| ≤ 2 * (V : ℝ) * Real.log (N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ V),
          |ArithmeticFunction.vonMangoldt n * K q (a q) n| ≤ 2 * Real.log (N : ℝ) := by
        intro n hn
        have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
        exact mul_le_mul (hKb q hqpos _ _)
          (ArithmeticFunction.vonMangoldt_le_log.trans (log_mono_nat hnN))
          ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 1 N).filter (fun n => n ≤ V)).card ≤ V := by
        calc ((Finset.Icc 1 N).filter (fun n => n ≤ V)).card ≤ (Finset.Icc 1 V).card := by
              apply Finset.card_le_card
              intro n hn
              obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn1).1, hn2⟩
          _ = V := by simp
      have hcard' : (((Finset.Icc 1 N).filter (fun n => n ≤ V)).card : ℝ) ≤ V := by
        exact_mod_cast hcard
      nlinarith
    -- second piece
    have h2 : |∑ m ∈ Finset.Icc 1 U, (ArithmeticFunction.moebius m : ℝ) *
        ∑ d ∈ Finset.Icc 1 (N / m), Real.log d * K q (a q) (m * d)| ≤
        4 * (U : ℝ) * Real.log (N : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ Finset.Icc 1 U, |(ArithmeticFunction.moebius m : ℝ) *
          ∑ d ∈ Finset.Icc 1 (N / m), Real.log d * K q (a q) (m * d)| ≤ 4 * Real.log (N : ℝ) := by
        intro m _
        rw [abs_mul]
        have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        have hin : |∑ d ∈ Finset.Icc 1 (N / m), Real.log d * K q (a q) (m * d)| ≤
            4 * Real.log (N : ℝ) := by
          rw [icc_eq_range (fun d => Real.log d * K q (a q) (m * d))]
          simp only [Nat.cast_zero, Real.log_zero, zero_mul, sub_zero]
          refine (abel_log (fun d => K q (a q) (m * d)) (N / m + 1) (hP m)).trans ?_
          rw [Nat.add_sub_cancel]
          exact mul_le_mul_of_nonneg_left (log_mono_nat (Nat.div_le_self N m)) (by norm_num)
        calc |(ArithmeticFunction.moebius m : ℝ)| *
              |∑ d ∈ Finset.Icc 1 (N / m), Real.log d * K q (a q) (m * d)|
            ≤ 1 * (4 * Real.log (N : ℝ)) := mul_le_mul hmu hin (abs_nonneg _) zero_le_one
          _ = 4 * Real.log (N : ℝ) := one_mul _
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring
    -- third piece
    have h3 : |∑ m ∈ Finset.Icc 1 U, ∑ e ∈ Finset.Icc 1 V,
        (ArithmeticFunction.moebius m : ℝ) * ArithmeticFunction.vonMangoldt e *
          ∑ k ∈ Finset.Icc 1 (N / (m * e)), K q (a q) (m * e * k)| ≤
        4 * ((U : ℝ) * (V : ℝ) * Real.log (N : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ m ∈ Finset.Icc 1 U, |∑ e ∈ Finset.Icc 1 V,
          (ArithmeticFunction.moebius m : ℝ) * ArithmeticFunction.vonMangoldt e *
            ∑ k ∈ Finset.Icc 1 (N / (m * e)), K q (a q) (m * e * k)| ≤
          (V : ℝ) * (4 * Real.log (N : ℝ)) := by
        intro m _
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm2 : ∀ e ∈ Finset.Icc 1 V, |(ArithmeticFunction.moebius m : ℝ) *
            ArithmeticFunction.vonMangoldt e *
              ∑ k ∈ Finset.Icc 1 (N / (m * e)), K q (a q) (m * e * k)| ≤
            4 * Real.log (N : ℝ) := by
          intro e he
          have heN : e ≤ N := ((Finset.mem_Icc.mp he).2).trans hVN
          have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
          have hΛ : |ArithmeticFunction.vonMangoldt e| ≤ Real.log (N : ℝ) := by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans (log_mono_nat heN)
          rw [abs_mul, abs_mul]
          calc |(ArithmeticFunction.moebius m : ℝ)| * |ArithmeticFunction.vonMangoldt e| *
                |∑ k ∈ Finset.Icc 1 (N / (m * e)), K q (a q) (m * e * k)|
              ≤ 1 * Real.log (N : ℝ) * 4 :=
                mul_le_mul (mul_le_mul hmu hΛ (abs_nonneg _) zero_le_one) (hPicc (m * e) _)
                  (abs_nonneg _) (by positivity)
            _ = 4 * Real.log (N : ℝ) := by ring
        refine (Finset.sum_le_sum hterm2).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring
    have hUV1 : 2 * (V : ℝ) * Real.log (N : ℝ) ≤ (U : ℝ) * (V : ℝ) * Real.log (N : ℝ) := by
      have : 2 * (V : ℝ) ≤ (U : ℝ) * (V : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hL0
    have hUV2 : 4 * (U : ℝ) * Real.log (N : ℝ) ≤ 2 * ((U : ℝ) * (V : ℝ) * Real.log (N : ℝ)) := by
      have : 4 * (U : ℝ) ≤ 2 * ((U : ℝ) * (V : ℝ)) := by nlinarith
      nlinarith
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hX : 0 ≤ (U : ℝ) * (V : ℝ) * Real.log (N : ℝ) := by positivity
    linarith [h1, h2, h3, hUV1, hUV2, hX]
  have hTB : T - B = ∑ q ∈ Finset.Ioc Q (2 * Q), c q *
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * K q (a q) n -
        ∑ m ∈ Finset.Ioc U N, (ArithmeticFunction.moebius m : ℝ) *
          ∑ r ∈ Finset.Ioc V (N / m), β V r * K q (a q) (m * r)) := by
    simp only [T, B, mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [hTB]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ q ∈ Finset.Ioc Q (2 * Q), |c q *
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * K q (a q) n -
        ∑ m ∈ Finset.Ioc U N, (ArithmeticFunction.moebius m : ℝ) *
          ∑ r ∈ Finset.Ioc V (N / m), β V r * K q (a q) (m * r))| ≤
      10 * ((U : ℝ) * (V : ℝ) * Real.log (N : ℝ)) := by
    intro q hq
    rw [abs_mul]
    calc |c q| * _ ≤ 1 * (10 * ((U : ℝ) * (V : ℝ) * Real.log (N : ℝ))) :=
          mul_le_mul (hac q hq).2 (hD q hq) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2 * Q - Q = Q by omega]
  ring
