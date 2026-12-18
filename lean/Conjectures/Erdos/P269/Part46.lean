import Conjectures.Erdos.P269.Part45
noncomputable section
/- Inlined local module TwoPrimeBridge. -/
section



/-! Identification of the public two-prime reduction with the exact target. -/

namespace Erdos269Proof

open ErdosProblems.Erdos269.PaperCompleteR21

theorem smooth_pair_iff {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Erdos269.HasPrimeFactorsIn ({p, q} : Set ℕ) n ↔ n ∈ SmoothSet p q := by
  constructor
  · intro hn
    refine ⟨hn.1, n.factorization p, n.factorization q, ?_⟩
    have hsub : n.primeFactors ⊆ ({p, q} : Finset ℕ) := by
      intro k hk
      have hk' := Nat.mem_primeFactors.mp hk
      simpa using hn.2 k hk'.1 hk'.2.1
    have heq : (∏ k ∈ n.primeFactors, k ^ n.factorization k) =
        ∏ k ∈ ({p, q} : Finset ℕ), k ^ n.factorization k := by
      apply Finset.prod_subset hsub
      intro k hk hkn
      have hf : n.factorization k = 0 := by
        by_contra hne
        exact hkn (by simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr hne))
      simp [hf]
    calc
      n = ∏ k ∈ n.primeFactors, k ^ n.factorization k :=
        Nat.prod_primeFactors_pow_factorization hn.1.ne'
      _ = ∏ k ∈ ({p, q} : Finset ℕ), k ^ n.factorization k := heq
      _ = p ^ n.factorization p * q ^ n.factorization q := by simp [hpq]
  · rintro ⟨hn, i, j, rfl⟩
    refine ⟨hn, ?_⟩
    intro k hk hdiv
    rcases hk.dvd_mul.mp hdiv with h | h
    · have heq : k = p := (Nat.prime_dvd_prime_iff_eq hk hp).mp (hk.dvd_of_dvd_pow h)
      simp [heq]
    · have heq : k = q := (Nat.prime_dvd_prime_iff_eq hk hq).mp (hk.dvd_of_dvd_pow h)
      simp [heq]

theorem series_pair_eq_repeatedSum {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Erdos269.series ({p, q} : Set ℕ) = 1 + repeatedSum p q := by
  classical
  have hP : ∀ k ∈ ({p, q} : Finset ℕ), k.Prime := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hcard : 2 ≤ ({p, q} : Finset ℕ).card := by simp [hpq]
  have hS := series_eq_smooth_tsum hP hcard
  have hset : (↑({p, q} : Finset ℕ) : Set ℕ) = {p, q} := by simp
  rw [hset] at hS
  rw [hS]
  congr 1
  let e : {n : ℕ // Erdos269.HasPrimeFactorsIn ({p, q} : Set ℕ) n} ≃ SmoothSet p q :=
    { toFun := fun n => ⟨n.val, (smooth_pair_iff hp hq hpq).mp n.property⟩
      invFun := fun n => ⟨n.val, (smooth_pair_iff hp hq hpq).mpr n.property⟩
      left_inv := fun n => rfl
      right_inv := fun n => rfl }
  unfold repeatedSum
  rw [← e.tsum_eq]
  apply tsum_congr
  intro n
  have hheight := runningLcm_eq_twoPrimeHeight hp hq hpq n.property.1.ne'
  dsimp [e]
  rw [hheight]
  simp [clockProduct, twoPrimeHeight, hpq]

theorem irrational_series_pair_of_hecke_mahler
    (hBL : BugeaudLaurentTranscendence) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Erdos269.series ({p, q} : Set ℕ)) := by
  rw [series_pair_eq_repeatedSum hp hq hpq]
  have htr := (two_prime_transcendence hBL hp hq hpq).1
  have hi : Irrational (repeatedSum p q) := by
    rintro ⟨t, ht⟩
    exact htr (ht ▸ isAlgebraic_algebraMap t)
  simpa only [Nat.cast_one] using hi.natCast_add 1

end Erdos269Proof

end

/- Inlined local module TwoPrimeElementary. -/
section



/-! An elementary irrationality proof for the two-prime case. -/

namespace Erdos269Proof

open ErdosProblems.Erdos269
open ErdosProblems.Erdos269.PaperCompleteR21

theorem floorSeries_logb_eq_heckeValue (p q : ℕ) :
    floorSeriesValue p q (Real.logb q p) 0 = PaperR7.twoPrimeHeckeValue p q := by
  simp only [floorSeriesValue, floorSeriesTerm, add_zero, PaperR7.twoPrimeHeckeValue]

theorem twoPrimeHeckeValue_no_quadratic {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b c : ℤ} (ha : a ≠ 0) :
    (a : ℝ) * (PaperR7.twoPrimeHeckeValue p q) ^ 2 +
      b * PaperR7.twoPrimeHeckeValue p q + c ≠ 0 := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hθ : 0 ≤ Real.logb q p := by
    rw [Real.logb]
    exact (div_pos (Real.log_pos hpR) (Real.log_pos hqR)).le
  rw [← floorSeries_logb_eq_heckeValue]
  exact floorSeries_no_quadratic hp.one_lt hq.one_lt hθ
    (irrational_logb_of_primes hp hq hpq) ha

theorem irrational_repeatedSum_ordered {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Irrational (repeatedSum p q) := by
  rintro ⟨r, hr⟩
  have hr' : repeatedSum p q = (r : ℝ) := hr.symm
  let A : ℝ := PaperR7.twoPrimeHeckeValue p q
  have hR := (two_prime_affine_and_quadratic hp hq hpq).2
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hrden : (r.den : ℝ) * repeatedSum p q = r.num := by
    rw [hr', Rat.cast_def]
    field_simp
  have hidentity : ((q : ℝ) - 1) * repeatedSum p q =
      ((p : ℝ) + q - 1) * A - ((p : ℝ) - 1) * A ^ 2 := by
    have hproduct := (eq_div_iff (by linarith : (q : ℝ) - 1 ≠ 0)).mp hR
    dsimp [A]
    nlinarith [hproduct]
  have hscaled := congrArg (fun x : ℝ => (r.den : ℝ) * x) hidentity
  have hrscaled := congrArg (fun x : ℝ => ((q : ℝ) - 1) * x) hrden
  let a : ℤ := (r.den : ℤ) * ((p : ℤ) - 1)
  let b : ℤ := -((r.den : ℤ) * ((p : ℤ) + q - 1))
  let c : ℤ := ((q : ℤ) - 1) * r.num
  have ha : a ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast r.den_nz
    · have hpZ : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
      omega
  have hquadratic : (a : ℝ) * A ^ 2 + b * A + c = 0 := by
    dsimp [a, b, c]
    push_cast
    nlinarith [hscaled, hrscaled]
  exact twoPrimeHeckeValue_no_quadratic hp hq (Nat.ne_of_lt hpq) ha hquadratic

theorem irrational_repeatedSum {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (repeatedSum p q) := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact irrational_repeatedSum_ordered hp hq hlt
  · rw [repeatedSum_comm hp hq hpq]
    exact irrational_repeatedSum_ordered hq hp hgt

theorem irrational_series_pair {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Erdos269.series ({p, q} : Set ℕ)) := by
  rw [series_pair_eq_repeatedSum hp hq hpq]
  simpa only [Nat.cast_one] using (irrational_repeatedSum hp hq hpq).natCast_add 1

theorem irrational_series_of_card_two {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hcard : P.card = 2) :
    Irrational (Erdos269.series (P : Set ℕ)) := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  have hp : p.Prime := hP p (by simp)
  have hq : q.Prime := hP q (by simp)
  simpa using irrational_series_pair hp hq hpq

end Erdos269Proof

end

/- Inlined local module PrimeReciprocalCases. -/
section



/-! Dispatch to the exact two-prime series and the two reciprocal-rank cases. -/

namespace Erdos269Proof

theorem erdos269_irrational_of_reciprocal_cases
    (dependent : ∀ p : Fin 3 → ℕ, (∀ i, (p i).Prime) → StrictMono p →
      (∃ a b c : ℤ, Int.gcd (Int.gcd a b : ℤ) c = 1 ∧ a * b * c ≠ 0 ∧
        (a : ℝ) / Real.log (p 0) + (b : ℝ) / Real.log (p 1) + (c : ℝ) / Real.log (p 2) = 0) →
      Irrational (Erdos269.series (Set.range p)))
    (higher : ∀ {r : ℕ}, 3 ≤ r → ∀ p : Fin r → ℕ, (∀ i, (p i).Prime) → StrictMono p →
      (r = 3 → LinearIndependent ℚ (spectralReciprocals p)) →
      Irrational (Erdos269.series (Set.range p)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ P.card) :
    Irrational (Erdos269.series (P : Set ℕ)) := by
  classical
  by_cases htwo : P.card = 2
  · exact irrational_series_of_card_two hP htwo
  have hthree : 3 ≤ P.card := by omega
  let order := P.orderIsoOfFin rfl
  let p : Fin P.card → ℕ := fun i => (order i : ℕ)
  have hp (i : Fin P.card) : (p i).Prime := hP _ (order i).property
  have hmono : StrictMono p := fun _ _ h => order.strictMono h
  have hrange : Set.range p = (P : Set ℕ) := by
    ext n
    constructor
    · rintro ⟨i, rfl⟩
      exact (order i).property
    · intro hn
      obtain ⟨i, hi⟩ := order.surjective (⟨n, hn⟩ : P)
      exact ⟨i, congrArg Subtype.val hi⟩
  by_cases h : P.card = 3 → LinearIndependent ℚ (spectralReciprocals p)
  · rw [← hrange]
    exact higher hthree p hp hmono h
  have hc : P.card = 3 := by
    by_contra hn
    exact h (fun he => (hn he).elim)
  let e : Fin P.card ≃ Fin 3 := finCongr hc
  let q : Fin 3 → ℕ := p ∘ e.symm
  have hqprime (i : Fin 3) : (q i).Prime := hp (e.symm i)
  have hqmono : StrictMono q := by
    intro i j hij
    apply hmono
    exact hij
  have hqdep : ¬LinearIndependent ℚ (spectralReciprocals q) := by
    intro hq
    apply h
    intro _
    convert hq.comp e e.injective using 1
    ext i
    simp [spectralReciprocals, q]
  have hqrange : Set.range q = (P : Set ℕ) := by
    rw [← hrange]
    exact e.symm.surjective.range_comp p
  rw [← hqrange]
  exact dependent q hqprime hqmono
    (exists_primitive_reciprocal_triple_relation q hqprime hqmono.injective hqdep)

end Erdos269Proof

end

/- Inlined local module DependentTripleCorrection. -/
section



/-! Exact central order correction and cubic remainder estimate. -/

namespace Erdos269Proof.DependentTriple

def delta {A : Type*} [Sub A] (d : ℝ) (f : ℝ → A) (t : ℝ) : A :=
  f (t + d) - f t

theorem delta_comm {A : Type*} [AddCommGroup A] (d e : ℝ) (f : ℝ → A) (t : ℝ) :
    delta d (delta e f) t = delta e (delta d f) t := by
  unfold delta
  rw [add_right_comm t d e]
  abel

theorem pair_reverse_correction (p q u v w : ℝ) :
    clockWord [(q, w), (p, v)] u - clockWord [(p, v), (q, w)] u =
      (p - 1) * (q - 1) * (v - w) := by
  simp only [clockWord, List.foldl_cons, List.foldl_nil]
  ring

theorem triple_reverse_correction (p q r u v w z : ℝ) :
    clockWord [(q, w), (r, z), (p, v)] u - clockWord [(p, v), (r, z), (q, w)] u =
      (p - 1) * (q * r - 1) * (v - z) - (q - 1) * (p * r - 1) * (w - z) := by
  simp only [clockWord, List.foldl_cons, List.foldl_nil]
  ring

theorem triple_reverse_effective_slope {p q r θ : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hθ : 0 < θ) (hθ' : θ < 1) :
    0 < (p - 1) * (q * r - 1) * (1 - θ) + (q - 1) * (p * r - 1) * θ := by
  have hqr : 1 < q * r := one_lt_mul_of_le_of_lt hq.le hr
  have hpr : 1 < p * r := one_lt_mul_of_le_of_lt hp.le hr
  positivity

theorem delta_cubic (c₃ c₂ d e x : ℝ) :
    delta d (delta e (fun t => c₃ * t^3 + c₂ * t^2)) x =
      d * e * (6 * c₃ * x + 3 * c₃ * (d + e) + 2 * c₂) := by
  unfold delta
  ring

theorem delta_delta_error_le {f P : ℝ → ℝ} {x d e L : ℝ}
    (h₀ : |f x - P x| ≤ L) (h₁ : |f (x + d) - P (x + d)| ≤ L)
    (h₂ : |f (x + e) - P (x + e)| ≤ L)
    (h₃ : |f (x + d + e) - P (x + d + e)| ≤ L) :
    |delta d (delta e f) x - delta d (delta e P) x| ≤ 4 * L := by
  have heq : delta d (delta e f) x - delta d (delta e P) x =
      ((f (x + d + e) - P (x + d + e)) - (f (x + d) - P (x + d))) -
      ((f (x + e) - P (x + e)) - (f x - P x)) := by
    unfold delta
    abel
  rw [heq]
  have hleft := abs_sub_le (f (x + d + e) - P (x + d + e)) (0 : ℝ)
    (f (x + d) - P (x + d))
  have hright := abs_sub_le (f (x + e) - P (x + e)) (0 : ℝ) (f x - P x)
  have htotal := abs_sub_le
    ((f (x + d + e) - P (x + d + e)) - (f (x + d) - P (x + d))) 0
    ((f (x + e) - P (x + e)) - (f x - P x))
  simp only [sub_zero, zero_sub, abs_neg] at hleft hright htotal
  linarith

theorem weighted_correction_ne_zero {I : Type*} (s : Finset I)
    {digit model weight error : I → ℝ}
    (herror : ∀ i ∈ s, |digit i - model i| ≤ error i)
    (hmain : (∑ i ∈ s, |weight i| * error i) < |∑ i ∈ s, weight i * model i|) :
    (∑ i ∈ s, weight i * digit i) ≠ 0 := by
  have hb : |∑ i ∈ s, weight i * (digit i - model i)| ≤ ∑ i ∈ s, |weight i| * error i :=
    calc
      _ ≤ ∑ i ∈ s, |weight i * (digit i - model i)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (herror i hi) (abs_nonneg _)
  simp only [mul_sub, Finset.sum_sub_distrib] at hb
  intro hzero
  rw [hzero, zero_sub, abs_neg] at hb
  exact (not_lt_of_ge hb) hmain

/-- A perturbation of a rotation has at most one bad lift in any separated block. -/
theorem bad_value_unique_of_block_separation {α α' ξ A B η : ℝ} {n n' m m' : ℤ}
    (hsep : n ≠ n' → A ≤ |((n - n' : ℤ) : ℝ) * α - ((m - m' : ℤ) : ℝ)|)
    (hperturb : |((n - n' : ℤ) : ℝ) * (α - α')| ≤ B)
    (hbad : |(n : ℝ) * α' - m - ξ| ≤ η) (hbad' : |(n' : ℝ) * α' - m' - ξ| ≤ η)
    (hgap : 2 * η + B < A) : n = n' := by
  by_contra hne
  apply (not_lt_of_ge (hsep hne))
  have heq : ((n - n' : ℤ) : ℝ) * α - ((m - m' : ℤ) : ℝ) =
      (((n : ℝ) * α' - m - ξ) - ((n' : ℝ) * α' - m' - ξ)) +
        ((n - n' : ℤ) : ℝ) * (α - α') := by push_cast; ring
  have hsmall := abs_sub_le ((n : ℝ) * α' - m - ξ) (0 : ℝ) ((n' : ℝ) * α' - m' - ξ)
  simp only [sub_zero, zero_sub, abs_neg] at hsmall
  rw [heq]
  exact ((abs_add_le _ _).trans (add_le_add (hsmall.trans (add_le_add hbad hbad'))
    hperturb)).trans_lt (by linarith)

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleDigits. -/
section



/-! Exact digit cancellation outside the short pair slabs. -/

namespace Erdos269Proof.DependentTriple

noncomputable def count (P : Finset ℕ) (t : ℝ) : ℤ := smoothLogCount P t

theorem count_eq_of_no_crossing {P : Finset ℕ} {t u : ℝ}
    (h : ∀ n : ℕ, Erdos269.HasPrimeFactorsIn (P : Set ℕ) n →
      ¬ (min t u ≤ Real.log n ∧ Real.log n < max t u)) : count P t = count P u := by
  suffices smoothLogPoints P t = smoothLogPoints P u by simp [count, smoothLogCount, this]
  ext n
  rw [mem_smoothLogPoints, mem_smoothLogPoints]
  constructor <;> rintro ⟨hn, hn'⟩ <;> refine ⟨hn, ?_⟩ <;> by_contra! hbad
  · exact h n hn ⟨(min_le_right _ _).trans hbad, hn'.trans_le (le_max_left _ _)⟩
  · exact h n hn ⟨(min_le_left _ _).trans hbad, hn'.trans_le (le_max_right _ _)⟩

theorem count_singleton_eq_natCeil {p : ℕ} (hp : p.Prime) (t : ℝ) :
    smoothLogCount {p} t = ⌈t / Real.log p⌉₊ := by
  classical
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  let p₀ : ({p} : Finset ℕ) := ⟨p, Finset.mem_singleton_self p⟩
  have hprime : ∀ q ∈ ({p} : Finset ℕ), q.Prime := by simpa using hp
  have hrow (exponent : ({p} : Finset ℕ) → ℕ) :
      primeLogRow {p} (fun q => (exponent q : ℝ)) = (exponent p₀ : ℝ) * Real.log p := by
    rw [primeLogRow_apply]
    apply Finset.sum_eq_single p₀
    · intro q _ hq
      exfalso
      exact hq (Subtype.ext (Finset.mem_singleton.mp q.property))
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ p₀))
  rw [smoothLogCount_eq_exponent_card hprime, ← Finset.card_range ⌈t / Real.log p⌉₊]
  refine Finset.card_bij (fun e _ => e p₀) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ hlog, ← hrow]
    exact (mem_logarithmicExponentPoints hprime).mp he
  · intro e he f hf hef
    funext q
    have hq : q = p₀ := Subtype.ext (Finset.mem_singleton.mp q.property)
    simpa only [hq] using hef
  · intro n hn
    refine ⟨(fun _ => n), (mem_logarithmicExponentPoints hprime).mpr ?_, rfl⟩
    rw [hrow, ← lt_div_iff₀ hlog, ← Nat.lt_ceil, ← Finset.mem_range]
    exact hn

theorem count_singleton_eq_ceil {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 ≤ t) :
    count {p} t = ⌈t / Real.log p⌉ := by
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold count
  rw [count_singleton_eq_natCeil hp, ← Int.ceil_toNat]
  exact Int.natCast_toNat_eq_self.mpr (Int.ceil_nonneg (div_nonneg ht hlog.le))

theorem ceil_eq_of_no_crossing {t u : ℝ}
    (h : ∀ k : ℤ, ¬ (min t u ≤ (k : ℝ) ∧ (k : ℝ) < max t u)) : ⌈t⌉ = ⌈u⌉ := by
  apply le_antisymm
  · by_contra! hlt
    exact h ⌈u⌉ ⟨(min_le_right _ _).trans (Int.le_ceil _),
      (Int.lt_ceil.mp hlt).trans_le (le_max_left _ _)⟩
  · by_contra! hlt
    exact h ⌈t⌉ ⟨(min_le_left _ _).trans (Int.le_ceil _),
      (Int.lt_ceil.mp hlt).trans_le (le_max_right _ _)⟩

theorem singleton_clock_shift_eq {p : ℕ} (hp : p.Prime) {t d : ℝ} {K : ℤ}
    (ht : 0 ≤ t) (htd : 0 ≤ t + d)
    (h : ∀ k : ℤ, ¬ (min t (t + d - K * Real.log p) ≤ (k : ℝ) * Real.log p ∧
      (k : ℝ) * Real.log p < max t (t + d - K * Real.log p))) :
    delta d (count {p}) t = K := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have heq : (t + d) / Real.log p = (t + d - K * Real.log p) / Real.log p + K := by
    field_simp
    ring
  unfold delta
  rw [count_singleton_eq_ceil hp htd, count_singleton_eq_ceil hp ht, heq, Int.ceil_add_intCast]
  have hceil : ⌈t / Real.log p⌉ = ⌈(t + d - K * Real.log p) / Real.log p⌉ := by
    apply ceil_eq_of_no_crossing
    intro k hk
    exact h k ⟨by
      rcases le_total t (t + d - K * Real.log p) with hle | hle
      · simpa only [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle hl.le),
          div_le_iff₀ hl] using hk.1
      · simpa only [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right hle hl.le),
          div_le_iff₀ hl] using hk.1,
      by
      rcases le_total t (t + d - K * Real.log p) with hle | hle
      · simpa only [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hl.le),
          lt_div_iff₀ hl] using hk.2
      · simpa only [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle hl.le),
          lt_div_iff₀ hl] using hk.2⟩
  rw [hceil]
  omega

/-- Unweighted telescoping along a signed integer axis. -/
theorem signed_axis_of_constant_step {f : ℝ → ℤ} {l t : ℝ} {B K : ℤ}
    (h : ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      f (t + s * l) - f (t + (s - 1 : ℤ) * l) = K) :
    delta (B * l) f t = B * K := by
  have hsum (a : ℤ) (n : ℕ)
      (hn₀ : min 0 B ≤ a) (hn₁ : a + n ≤ max 0 B) :
      f (t + (a + n : ℤ) * l) - f (t + a * l) = n * K := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev : a + (n : ℤ) ≤ max 0 B := by omega
      have hstep := h (a + (n + 1 : ℕ)) (by omega) (by simpa using hn₁)
      have hcast : a + ((n + 1 : ℕ) : ℤ) - 1 = a + (n : ℤ) := by omega
      rw [hcast] at hstep
      simp only [Nat.cast_succ] at hstep ⊢
      linear_combination hstep + ih hprev
  unfold delta
  by_cases hB : 0 ≤ B
  · simpa only [Int.toNat_of_nonneg hB, Int.cast_zero, zero_add, zero_mul, add_zero] using
      hsum 0 B.toNat (by omega) (by omega)
  · have hB' : 0 ≤ -B := by omega
    have hsum' := hsum B (-B).toNat (by omega) (by omega)
    simp only [Int.toNat_of_nonneg hB', add_neg_cancel, Int.cast_zero, zero_mul, add_zero,
      neg_mul] at hsum'
    linarith

theorem count_axial_step {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p : P) (t : ℝ) :
    delta (Real.log (p : ℕ)) (count P) (t - Real.log (p : ℕ)) = count (P.erase p) t := by
  unfold delta count
  rw [sub_add_cancel]
  exact strict_smooth_count_complement_difference hP p t

theorem signed_axis_erase_of_constant_layer {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) {t e : ℝ} {B K : ℤ}
    (h : ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      delta e (count (P.erase p)) (t + s * Real.log (p : ℕ)) = K) :
    delta (B * Real.log (p : ℕ)) (delta e (count P)) t = B * K := by
  apply signed_axis_of_constant_step
  intro s hs hB
  have heq : t + ((s - 1 : ℤ) : ℝ) * Real.log (p : ℕ) =
      t + s * Real.log (p : ℕ) - Real.log (p : ℕ) := by push_cast; ring
  rw [heq]
  have hstep := h s hs hB
  simp only [delta] at hstep ⊢
  have hc₀ := strict_smooth_count_complement_difference hP p (t + s * Real.log (p : ℕ))
  have hc₁ := strict_smooth_count_complement_difference hP p (t + s * Real.log (p : ℕ) + e)
  have htime : t + s * Real.log (p : ℕ) - Real.log (p : ℕ) + e =
      t + s * Real.log (p : ℕ) + e - Real.log (p : ℕ) := by ring
  rw [htime]
  unfold count at *
  linarith

theorem third_diff_zero_of_axial_cancellation {A : Type*} [AddCommGroup A]
    {f : ℝ → A} {t d e g a b : ℝ}
    (h₀ : f (t + d) = f (t + a + b))
    (h₁ : f (t + e + d) = f (t + e + a + b))
    (h₂ : f (t + g + d) = f (t + g + a + b))
    (h₃ : f (t + g + e + d) = f (t + g + e + a + b))
    (ha : delta g (delta e (delta a f)) t = 0)
    (hb : delta g (delta e (delta b f)) t = 0)
    (hab : delta g (delta e (delta a (delta b f))) t = 0) :
    delta g (delta e (delta d f)) t = 0 := by
  calc
    _ = delta g (delta e (delta a f)) t + delta g (delta e (delta b f)) t +
        delta g (delta e (delta a (delta b f))) t := by
      unfold delta
      rw [h₀, h₁, h₂, h₃]
      abel
    _ = 0 := by rw [ha, hb, hab]; simp

theorem pair_point_log {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {m : ℕ} (hm : Erdos269.HasPrimeFactorsIn (({p, q} : Finset ℕ) : Set ℕ) m) :
    ∃ u v : ℕ, Real.log m = (u : ℝ) * Real.log p + (v : ℝ) * Real.log q := by
  have hprime : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  refine ⟨m.factorization p, m.factorization q, ?_⟩
  calc
    _ = Real.log (smoothExponentValue {p, q} (fun r => m.factorization r)) := by
      rw [smoothExponentValue_reconstruct hm]
    _ = ∑ r : ({p, q} : Finset ℕ), (m.factorization r : ℝ) * Real.log (r : ℕ) :=
      smoothExponentValue_log hprime _
    _ = ∑ r ∈ ({p, q} : Finset ℕ), (m.factorization r : ℝ) * Real.log r :=
      Finset.sum_coe_sort _ (fun r : ℕ => (m.factorization r : ℝ) * Real.log r)
    _ = _ := Finset.sum_pair hpq

theorem pair_count_eq_of_no_log_crossing {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t u : ℝ} (h : ∀ a b : ℕ,
      ¬ (min t u ≤ (a : ℝ) * Real.log p + (b : ℝ) * Real.log q ∧
        (a : ℝ) * Real.log p + (b : ℝ) * Real.log q < max t u)) :
    count {p, q} t = count {p, q} u := by
  apply count_eq_of_no_crossing
  intro m hm
  obtain ⟨a, b, hlog⟩ := pair_point_log hp hq hpq hm
  rw [hlog]
  exact h a b

theorem signed_axis_at_two_translates {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p : P)
    {t e g : ℝ} {B K : ℤ}
    (h : ∀ u ∈ ({0, g} : Finset ℝ), ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      delta e (count (P.erase p)) (t + u + s * Real.log (p : ℕ)) = K) :
    delta g (delta e (delta (B * Real.log (p : ℕ)) (count P))) t = 0 := by
  classical
  have h' (u : ℝ) (hu : u ∈ ({0, g} : Finset ℝ)) :
      delta e (delta (B * Real.log (p : ℕ)) (count P)) (t + u) = B * K := by
    rw [delta_comm]
    exact signed_axis_erase_of_constant_layer hP p (h u hu)
  unfold delta
  change delta e (delta (B * Real.log (p : ℕ)) (count P)) (t + g) -
    delta e (delta (B * Real.log (p : ℕ)) (count P)) t = 0
  rw [h' g (by simp), ← add_zero t, h' 0 (by simp), sub_self]

theorem pair_mixed_axis_constant {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} {B C : ℤ}
    (hpos : ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      0 ≤ t + s * Real.log p ∧ 0 ≤ t + s * Real.log p + C * Real.log q) :
    delta (B * Real.log p) (delta (C * Real.log q) (count {p, q})) t = B * C := by
  let p₀ : ({p, q} : Finset ℕ) := ⟨p, by simp⟩
  have hprime : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have he : ({p, q} : Finset ℕ).erase p = {q} := by simp [hpq]
  change delta (B * Real.log (p₀ : ℕ)) (delta (C * Real.log q) (count {p, q})) t = B * C
  apply signed_axis_erase_of_constant_layer hprime p₀
  intro s hs hB
  change delta (C * Real.log q) (count (({p, q} : Finset ℕ).erase p)) _ = C
  rw [he]
  obtain ⟨ht, htd⟩ := hpos s hs hB
  apply singleton_clock_shift_eq hq ht htd
  have hcancel : t + ↑s * Real.log ↑p + ↑C * Real.log ↑q - ↑C * Real.log ↑q =
      t + ↑s * Real.log ↑p := add_sub_cancel_right ..
  rw [hcancel, min_self, max_self]
  intro k hk
  exact (not_lt_of_ge hk.1) hk.2

theorem own_step_three_differences {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p : P)
    (t d e g : ℝ) :
    delta g (delta e (delta d (count P))) t -
      delta g (delta e (delta d (count P))) (t - Real.log (p : ℕ)) =
      delta g (delta e (delta d (count (P.erase p)))) t := by
  let l := Real.log (p : ℕ)
  let G := delta g (delta e (delta d (count P)))
  have hl : delta l G (t - l) = G t - G (t - l) := by simp [delta]
  change G t - G (t - l) = _
  rw [← hl]
  dsimp [G]
  rw [delta_comm l g]
  have hcomm (a b : ℝ) (f : ℝ → ℤ) : delta a (delta b f) = delta b (delta a f) :=
    funext (delta_comm a b f)
  rw [hcomm l e, hcomm l d]
  have htranslate : delta l (count P) = fun u => count (P.erase p) (u + l) := by
    funext u
    simpa only [l, add_sub_cancel_right] using count_axial_step hP p (u + l)
  rw [htranslate]
  have ht (f : ℝ → ℤ) (a : ℝ) :
      delta a (fun u => f (u + l)) = fun u => delta a f (u + l) := by
    funext u
    simp only [delta, add_right_comm u a l]
  rw [ht _ d, ht _ e, ht _ g]
  simp only [sub_add_cancel]

def noPairCrossing (p q : ℕ) (t u : ℝ) : Prop :=
  ∀ a b : ℕ, ¬ (min t u ≤ (a : ℝ) * Real.log p + (b : ℝ) * Real.log q ∧
    (a : ℝ) * Real.log p + (b : ℝ) * Real.log q < max t u)

def noMultipleCrossing (p : ℕ) (t u : ℝ) : Prop :=
  ∀ k : ℤ, ¬ (min t u ≤ (k : ℝ) * Real.log p ∧ (k : ℝ) * Real.log p < max t u)

theorem pair_third_difference_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t d e g : ℝ} {B C Eₚ E_q : ℤ}
    (hR : ∀ u ∈ ({0, e, g, g + e} : Finset ℝ),
      noPairCrossing p q (t + u + d) (t + u + B * Real.log p + C * Real.log q))
    (hTₚ : ∀ u ∈ ({0, g} : Finset ℝ), ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      noMultipleCrossing q (t + u + s * Real.log p)
        (t + u + s * Real.log p + e - E_q * Real.log q))
    (hT_q : ∀ u ∈ ({0, g} : Finset ℝ), ∀ s : ℤ, min 0 C < s → s ≤ max 0 C →
      noMultipleCrossing p (t + u + s * Real.log q)
        (t + u + s * Real.log q + e - Eₚ * Real.log p))
    (hposₚ : ∀ u ∈ ({0, e, g, g + e} : Finset ℝ), ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      0 ≤ t + u + s * Real.log p ∧ 0 ≤ t + u + s * Real.log p + C * Real.log q)
    (hpos_q : ∀ u ∈ ({0, e, g, g + e} : Finset ℝ), ∀ s : ℤ, min 0 C < s → s ≤ max 0 C →
      0 ≤ t + u + s * Real.log q) :
    delta g (delta e (delta d (count {p, q}))) t = 0 := by
  let p₀ : ({p, q} : Finset ℕ) := ⟨p, by simp⟩
  let q₀ : ({p, q} : Finset ℕ) := ⟨q, by simp⟩
  have hprime : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hmem (u : ℝ) (hu : u ∈ ({0, g} : Finset ℝ)) :
      u ∈ ({0, e, g, g + e} : Finset ℝ) ∧ u + e ∈ ({0, e, g, g + e} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp
  have hR' (u : ℝ) (hu : u ∈ ({0, e, g, g + e} : Finset ℝ)) :=
    pair_count_eq_of_no_log_crossing hp hq hpq (hR u hu)
  apply third_diff_zero_of_axial_cancellation (a := B * Real.log p) (b := C * Real.log q)
  · simpa only [add_zero] using hR' 0 (by simp)
  · exact hR' e (by simp)
  · exact hR' g (by simp)
  · simpa only [← add_assoc] using hR' (g + e) (by simp)
  · change delta g (delta e (delta (B * Real.log (p₀ : ℕ)) (count {p, q}))) t = 0
    apply signed_axis_at_two_translates hprime p₀ (K := E_q)
    intro u hu s hs hB
    change delta e (count (({p, q} : Finset ℕ).erase p)) _ = E_q
    rw [show ({p, q} : Finset ℕ).erase p = {q} by simp [hpq]]
    exact singleton_clock_shift_eq hq ((hposₚ u (hmem u hu).1 s hs hB).1)
      (by
        change 0 ≤ t + u + (s : ℝ) * Real.log p + e
        rw [add_right_comm (t + u) ((s : ℝ) * Real.log p) e, add_assoc t u e]
        exact (hposₚ (u + e) (hmem u hu).2 s hs hB).1) (hTₚ u hu s hs hB)
  · change delta g (delta e (delta (C * Real.log (q₀ : ℕ)) (count {p, q}))) t = 0
    apply signed_axis_at_two_translates hprime q₀ (K := Eₚ)
    intro u hu s hs hC
    change delta e (count (({p, q} : Finset ℕ).erase q)) _ = Eₚ
    rw [show ({p, q} : Finset ℕ).erase q = {p} by
      rw [Finset.erase_insert_of_ne hpq]; simp]
    exact singleton_clock_shift_eq hp (hpos_q u (hmem u hu).1 s hs hC)
      (by
        change 0 ≤ t + u + (s : ℝ) * Real.log q + e
        rw [add_right_comm (t + u) ((s : ℝ) * Real.log q) e, add_assoc t u e]
        exact hpos_q (u + e) (hmem u hu).2 s hs hC) (hT_q u hu s hs hC)
  · have hm (u : ℝ) (hu : u ∈ ({0, e, g, g + e} : Finset ℝ)) :=
      pair_mixed_axis_constant hp hq hpq (hposₚ u hu)
    have hm0 := hm 0 (by simp)
    simp only [add_zero] at hm0
    have hmge := hm (g + e) (by simp)
    rw [← add_assoc] at hmge
    change (delta (B * Real.log p) (delta (C * Real.log q) (count {p, q})) (t + g + e) -
      delta (B * Real.log p) (delta (C * Real.log q) (count {p, q})) (t + g)) -
      (delta (B * Real.log p) (delta (C * Real.log q) (count {p, q})) (t + e) -
      delta (B * Real.log p) (delta (C * Real.log q) (count {p, q})) t) = 0
    rw [hmge, hm g (by simp), hm e (by simp), hm0]
    simp only [sub_self]

theorem fourth_difference_zero_of_own_steps {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) {t d e g : ℝ} {E : ℤ}
    (h : ∀ s : ℤ, min 0 E < s → s ≤ max 0 E →
      delta g (delta e (delta d (count (P.erase p)))) (t + s * Real.log (p : ℕ)) = 0) :
    delta (E * Real.log (p : ℕ)) (delta g (delta e (delta d (count P)))) t = 0 := by
  suffices h' : delta (E * Real.log (p : ℕ)) (delta g (delta e (delta d (count P)))) t = E * 0 by
    simpa only [mul_zero] using h'
  apply signed_axis_of_constant_step
  intro s hs hE
  have htime : t + ((s - 1 : ℤ) : ℝ) * Real.log (p : ℕ) =
      t + s * Real.log (p : ℕ) - Real.log (p : ℕ) := by push_cast; ring
  rw [htime, own_step_three_differences hP p]
  exact h s hs hE

theorem crossing_residual_bound {x t u : ℝ}
    (hx : min t u ≤ x ∧ x < max t u) : |x - t| ≤ |u - t| := by
  rcases le_total t u with htu | hut
  · rw [min_eq_left htu, max_eq_right htu] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr htu)]
    exact sub_le_sub_right hx.2.le _
  · rw [min_eq_right hut, max_eq_left hut] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2.le), abs_of_nonpos (sub_nonpos.mpr hut)]
    linarith [hx.1]

theorem pair_count_change_in_slab {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t u T ε : ℝ} (hT : max t u ≤ T) (hwidth : |u - t| ≤ ε)
    (hne : count {p, q} t ≠ count {p, q} u) :
    ∃ a b : ℕ, (a : ℝ) * Real.log p ≤ T ∧ (b : ℝ) * Real.log q ≤ T ∧
      |(a : ℝ) * Real.log p + (b : ℝ) * Real.log q - t| ≤ ε := by
  have hbad : ¬ noPairCrossing p q t u := by
    intro h
    exact hne (pair_count_eq_of_no_log_crossing hp hq hpq h)
  unfold noPairCrossing at hbad
  push Not at hbad
  obtain ⟨a, b, hcross⟩ := hbad
  have ha : 0 ≤ (a : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
    exact_mod_cast hp.one_lt.le))
  have hb : 0 ≤ (b : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
    exact_mod_cast hq.one_lt.le))
  have hsum := hcross.2.le.trans hT
  exact ⟨a, b, by linarith, by linarith, (crossing_residual_bound hcross).trans hwidth⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTriplePacket. -/
section



/-! The alternating sixteen-copy packet and its four order-reversed copies. -/

namespace Erdos269Proof.DependentTriple

abbrev FourCopies := Bool × Bool × Bool × Bool

def copySign (b : Bool) : ℤ := if b then 1 else -1

def copyWeight (i : FourCopies) : ℤ :=
  copySign i.1 * copySign i.2.1 * copySign i.2.2.1 * copySign i.2.2.2

def maskedShift (b : Bool) (d : ℝ) : ℝ := if b then d else 0

def packetTime (x u g e d : ℝ) (i : FourCopies) : ℝ :=
  x + maskedShift i.1 u + maskedShift i.2.1 g + maskedShift i.2.2.1 e + maskedShift i.2.2.2 d

theorem packet_weighted_digit (f : ℝ → ℝ) (x u g e d : ℝ) :
    (∑ i : FourCopies, (copyWeight i : ℝ) * f (packetTime x u g e d i)) =
      delta u (delta g (delta e (delta d f))) x := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, copyWeight, copySign, packetTime, maskedShift, delta]
  ring

theorem packet_weighted_central_subset (f : ℝ → ℝ) (x u g e d : ℝ) :
    (∑ i : FourCopies, (copyWeight i : ℝ) *
      (if i.1 = false ∧ i.2.1 = false then f (packetTime x u g e d i) else 0)) =
      delta e (delta d f) x := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, copyWeight, copySign, packetTime, maskedShift, delta]
  ring

theorem correction_from_reversed_subset {p q : ℝ} {x₁ x₂ u₁ u₂ g₁ g₂ e₁ e₂ d₁ d₂ : ℝ}
    (f : ℝ → ℝ) :
    (∑ i : FourCopies, (copyWeight i : ℝ) *
      (if i.1 = false ∧ i.2.1 = false then
        (p - 1) * (q - 1) * (f (packetTime x₁ u₁ g₁ e₁ d₁ i) - f (packetTime x₂ u₂ g₂ e₂ d₂ i))
      else 0)) =
      (p - 1) * (q - 1) * (delta e₁ (delta d₁ f) x₁ - delta e₂ (delta d₂ f) x₂) := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, copyWeight, copySign, packetTime, maskedShift, delta]
  ring

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleForcing. -/
section




/-! Exact contraction and central correction for a four-shift packet. -/

namespace Erdos269Proof.DependentTriple

theorem zero_buffer_states {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    {I : Type*} [Fintype I] {a b : ℤ} (hb : b ≠ 0)
    (hseries : (b : ℝ) * Erdos269.series P = a)
    (weight : I → ℤ) (word : List (ℝ × (I → ℝ))) (start finish : I → ℕ)
    (hsteps : ∀ i, PrefixClockSteps P (start i) (word.map (fun e => (e.1, e.2 i))) (finish i))
    (hzero : ∀ e ∈ word, (∑ i, (weight i : ℝ) * e.2 i) = 0)
    (hcontract : |(b : ℝ) * (∑ i, (weight i : ℝ) * prefixState P (finish i))| <
      |(word.map Prod.fst).prod|) :
    (∑ i, (weight i : ℝ) * prefixState P (start i)) = 0 ∧
      (∑ i, (weight i : ℝ) * prefixState P (finish i)) = 0 := by
  have h := combined_prefixState_eq_clockWord hp hpP weight word start finish hsteps
  have hword : combinedClockWord weight word = (word.map Prod.fst).map (fun q => (q, 0)) := by
    rw [combinedClockWord, List.map_map]
    apply List.map_congr_left
    intro e he
    rw [hzero e he]
    rfl
  rw [hword] at h
  obtain ⟨z, hz⟩ := integer_weighted_discrete weight (fun i => prefixState P (start i))
    (fun i => rational_state_discrete hp hpP hseries (start i))
  have hleft := zero_digit_word_discrete_zero _ _ hb hz (h ▸ hcontract)
  exact ⟨hleft, by rw [h, clockWord_zero_digits, hleft, mul_zero]⟩

theorem zero_buffers_force_correction_zero {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    {a b : ℤ} (hb : b ≠ 0) (hseries : (b : ℝ) * Erdos269.series P = a)
    (start pre post finish : FourCopies → ℕ)
    (left right : List (ℝ × (FourCopies → ℝ)))
    (center : FourCopies → List (ℝ × ℝ)) (reference : FourCopies → ℝ)
    (hleft : ∀ i, PrefixClockSteps P (start i) (left.map (fun e => (e.1, e.2 i))) (pre i))
    (hcenter : ∀ i, PrefixClockSteps P (pre i) (center i) (post i))
    (hright : ∀ i, PrefixClockSteps P (post i) (right.map (fun e => (e.1, e.2 i))) (finish i))
    (hleftzero : ∀ e ∈ left, (∑ i, (copyWeight i : ℝ) * e.2 i) = 0)
    (hrightzero : ∀ e ∈ right, (∑ i, (copyWeight i : ℝ) * e.2 i) = 0)
    (hleftContract : |(b : ℝ) * (∑ i, (copyWeight i : ℝ) * prefixState P (pre i))| <
      |(left.map Prod.fst).prod|)
    (hrightContract : |(b : ℝ) * (∑ i, (copyWeight i : ℝ) * prefixState P (finish i))| <
      |(right.map Prod.fst).prod|)
    (hreference : (∑ i, (copyWeight i : ℝ) * reference i) = 0)
    {prod : ℝ} (hprod : ∀ i, ((center i).map Prod.fst).prod = prod) :
    (∑ i, (copyWeight i : ℝ) * (clockDigitSum (center i) - reference i)) = 0 := by
  have hpre := (zero_buffer_states hp hpP hb hseries copyWeight left start pre hleft hleftzero hleftContract).2
  have hpost := (zero_buffer_states hp hpP hb hseries copyWeight right post finish hright hrightzero hrightContract).1
  have hpost' : |∑ i, (copyWeight i : ℝ) * clockWord (center i) (prefixState P (pre i))| ≤ 0 := by
    simp_rw [← fun i => (hcenter i).state_eq hp hpP]
    rw [hpost, abs_zero]
  have href' : |∑ i, (copyWeight i : ℝ) * reference i| ≤ 0 := by rw [hreference, abs_zero]
  have hzero := central_order_correction_bound center (fun i => (copyWeight i : ℝ))
    (fun i => prefixState P (pre i)) reference hprod hpre hpost' href'
  simpa only [add_zero, abs_nonpos_iff] using hzero

theorem clock_count_packet_digit_zero (P : Finset ℕ) {x u g e d : ℝ}
    (hzero : delta u (delta g (delta e (delta d (count P)))) x = 0) :
    (∑ i : FourCopies, (copyWeight i : ℝ) * (smoothLogCount P (packetTime x u g e d i) : ℝ)) = 0 := by
  rw [packet_weighted_digit (fun t => (smoothLogCount P t : ℝ)) x u g e d]
  have hcast := congrArg (fun n : ℤ => (n : ℝ)) hzero
  simpa only [delta, Int.cast_sub, count, Int.cast_natCast, Int.cast_zero] using hcast

theorem pair_clockDigitSum_sub_reference (p q x y : ℝ) :
    clockDigitSum [(q, y), (p, x)] - clockDigitSum [(p, x), (q, y)] =
      -((p - 1) * (q - 1) * (x - y)) := by
  simp [clockDigitSum]
  ring

theorem triple_clockDigitSum_sub_reference (p q r x y z : ℝ) :
    clockDigitSum [(q, y), (r, z), (p, x)] - clockDigitSum [(p, x), (r, z), (q, y)] =
      -((p - 1) * (q * r - 1) * (x - z) - (q - 1) * (p * r - 1) * (y - z)) := by
  simp [clockDigitSum]
  ring

theorem fixed_pair_reference_zero {p q : ℝ} {x y : FourCopies → ℝ}
    (hx : (∑ i, (copyWeight i : ℝ) * x i) = 0) (hy : (∑ i, (copyWeight i : ℝ) * y i) = 0) :
    (∑ i, (copyWeight i : ℝ) * clockDigitSum [(p, x i), (q, y i)]) = 0 := by
  simp only [clockDigitSum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, add_zero]
  have heq (i : FourCopies) : (copyWeight i : ℝ) *
      ((p - 1) * x i * q + (q - 1) * y i) =
      ((p - 1) * q) * ((copyWeight i : ℝ) * x i) + (q - 1) * ((copyWeight i : ℝ) * y i) := by ring
  simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]

theorem fixed_triple_reference_zero {p q r : ℝ} {x y z : FourCopies → ℝ}
    (hx : (∑ i, (copyWeight i : ℝ) * x i) = 0) (hy : (∑ i, (copyWeight i : ℝ) * y i) = 0)
    (hz : (∑ i, (copyWeight i : ℝ) * z i) = 0) :
    (∑ i, (copyWeight i : ℝ) * clockDigitSum [(p, x i), (r, z i), (q, y i)]) = 0 := by
  simp only [clockDigitSum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, add_zero]
  have heq (i : FourCopies) : (copyWeight i : ℝ) *
      ((p - 1) * x i * (r * q) + ((r - 1) * z i * q + (q - 1) * y i)) =
      ((p - 1) * (r * q)) * ((copyWeight i : ℝ) * x i) +
        (((r - 1) * q) * ((copyWeight i : ℝ) * z i) + (q - 1) * ((copyWeight i : ℝ) * y i)) := by ring
  simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, hz, mul_zero, add_zero]

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleClockDigits. -/
section



/-! Actual matched words use the exact alternating strict-count digits. -/

namespace Erdos269Proof.DependentTriple

def copyClock (base u g e d : ℤ) (i : FourCopies) : ℤ :=
  base + (if i.1 then u else 0) + (if i.2.1 then g else 0) +
    (if i.2.2.1 then e else 0) + (if i.2.2.2 then d else 0)

theorem copyClock_time (base u g e d : ℤ) (l : ℝ) (i : FourCopies) :
    (copyClock base u g e d i : ℝ) * l =
      packetTime ((base : ℝ) * l) ((u : ℝ) * l) ((g : ℝ) * l) ((e : ℝ) * l) ((d : ℝ) * l) i := by
  rcases i with ⟨u', g', e', d'⟩
  cases u' <;> cases g' <;> cases e' <;> cases d' <;>
    simp [copyClock, packetTime, maskedShift, Int.cast_add, add_mul]

theorem copyClock_add_offset (base u g e d h : ℤ) (i : FourCopies) :
    copyClock base u g e d i + h = copyClock (base + h) u g e d i := by
  unfold copyClock
  ring

theorem clockCopyDigit_packet_time {P : Finset ℕ}
    (base u g e d : P → ℤ) (i : FourCopies) (a : P × ℤ)
    (hpos : 0 ≤ copyClock (base a.1) (u a.1) (g a.1) (e a.1) (d a.1) i + a.2) :
    (primeClockDigit P (clockCopyEvent (fun p => copyClock (base p) (u p) (g p) (e p) (d p) i) a)).2 =
      (smoothLogCount P (packetTime (((base a.1 + a.2 : ℤ) : ℝ) * Real.log (a.1 : ℕ))
        ((u a.1 : ℝ) * Real.log (a.1 : ℕ)) ((g a.1 : ℝ) * Real.log (a.1 : ℕ))
        ((e a.1 : ℝ) * Real.log (a.1 : ℕ)) ((d a.1 : ℝ) * Real.log (a.1 : ℕ)) i) : ℝ) := by
  simp only [primeClockDigit, primeClockTime, clockCopyEvent]
  congr 2
  have hc : (((copyClock (base a.1) (u a.1) (g a.1) (e a.1) (d a.1) i + a.2).toNat : ℕ) : ℝ) =
      ((copyClock (base a.1) (u a.1) (g a.1) (e a.1) (d a.1) i + a.2 : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_toNat_eq_self.mpr hpos
  rw [hc, copyClock_add_offset, copyClock_time]

theorem matched_clock_packet_word_zero {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    (base u g e d : P → ℤ) (reference : FourCopies → ℝ) {left right : ℝ} (horder : left ≤ right)
    (labels : List (P × ℤ))
    (hpos : ∀ a ∈ labels, ∀ i, 0 ≤ copyClock (base a.1) (u a.1) (g a.1) (e a.1) (d a.1) i + a.2)
    (hword : ∀ i, clockWordAtCutoffs P (reference i) left right =
      labels.map (fun a => primeClockDigit P
        (clockCopyEvent (fun q => copyClock (base q) (u q) (g q) (e q) (d q) i) a)))
    (hdigit : ∀ a ∈ labels,
      let l := Real.log (a.1 : ℕ)
      delta ((u a.1 : ℝ) * l) (delta ((g a.1 : ℝ) * l)
        (delta ((e a.1 : ℝ) * l) (delta ((d a.1 : ℝ) * l) (count P))))
        (((base a.1 + a.2 : ℤ) : ℝ) * l) = 0) :
    ∃ word : List (ℝ × (FourCopies → ℝ)),
      word.map Prod.fst = labels.map (fun a => ((a.1 : ℕ) : ℝ)) ∧
      (∀ e' ∈ word, (∑ i, (copyWeight i : ℝ) * e'.2 i) = 0) ∧
      ∀ i, PrefixClockSteps (P : Set ℕ) (smoothLogCount P (reference i + left))
        (word.map (fun e' => (e'.1, e'.2 i))) (smoothLogCount P (reference i + right)) := by
  let digit (a : P × ℤ) (i : FourCopies) := (primeClockDigit P
    (clockCopyEvent (fun q => copyClock (base q) (u q) (g q) (e q) (d q) i) a)).2
  let word := labels.map (fun a => (((a.1 : ℕ) : ℝ), digit a))
  refine ⟨word, by simp [word, List.map_map, Function.comp_def], ?_, ?_⟩
  · intro e' he'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he'
    dsimp only [digit]
    simp_rw [fun i => clockCopyDigit_packet_time base u g e d i a (hpos a ha i)]
    exact clock_count_packet_digit_zero P (hdigit a ha)
  · intro i
    have hmap : word.map (fun e' => (e'.1, e'.2 i)) = clockWordAtCutoffs P (reference i) left right := by
      rw [hword i]
      unfold word
      rw [List.map_map]
      rfl
    rw [hmap]
    exact actualClockWord_between_steps hP hpP
      (smoothLogCount_mono P (show reference i + left ≤ reference i + right by linarith))

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleCandidates. -/
section




/-! Residue-restricted rotation samples and the order of the sixteen copies. -/

namespace Erdos269Proof.DependentTriple

theorem residue_phase_arc (α base : ℝ) (D n₀ m₀ k : ℤ) (hD : D ≠ 0) :
    let shift := ((n₀ : ℝ) * α - m₀ - base) / (D : ℝ)
    ((n₀ + D * k : ℤ) : ℝ) * α - ((m₀ + D * ⌊shift + (k : ℝ) * α⌋ : ℤ) : ℝ) =
      base + (D : ℝ) * Int.fract (shift + (k : ℝ) * α) := by
  dsimp only
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  simp only [Int.fract]
  push_cast
  have heq : (D : ℝ) * (((n₀ : ℝ) * α - m₀ - base) / (D : ℝ)) =
      (n₀ : ℝ) * α - m₀ - base := by rw [mul_comm, div_mul_cancel₀ _ hDR]
  linear_combination -heq

theorem residue_candidates {α c len base : ℝ} {κ : ℕ}
    (htype : RotationFiniteType α κ c) (hκ : 0 < κ) (hlen : 0 ≤ len) (hlen' : len ≤ 1)
    (D n₀ m₀ : ℤ) (hD : 0 < D) (N : ℕ) :
    ∃ F : Finset ℕ, F ⊆ Finset.range N ∧
      (N : ℝ) * len -
          (3 / c ^ (1 / (κ : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - rotationPowerSaving κ) ≤ F.card ∧
      ∀ k ∈ F, ∃ h : ℤ,
        base ≤ ((n₀ + D * (k : ℤ) : ℤ) : ℝ) * α - ((m₀ + D * h : ℤ) : ℝ) ∧
        ((n₀ + D * (k : ℤ) : ℤ) : ℝ) * α - ((m₀ + D * h : ℤ) : ℝ) < base + (D : ℝ) * len := by
  classical
  let shift := ((n₀ : ℝ) * α - m₀ - base) / (D : ℝ)
  let F := (Finset.range N).filter fun (k : ℕ) => Int.fract (shift + (k : ℝ) * α) < len
  have hdR : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨F, Finset.filter_subset _ _, ?_, ?_⟩
  · have h := rotationArcCount_abs_power htype hκ hlen hlen' N shift
    change |(F.card : ℝ) - (N : ℝ) * len| ≤ _ at h
    linarith [(abs_le.mp h).1]
  · intro k hk
    refine ⟨⌊shift + (k : ℝ) * α⌋, ?_⟩
    have heq := residue_phase_arc α base D n₀ m₀ (k : ℤ) hD.ne'
    simp only [Int.cast_natCast] at heq
    rw [heq]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hdR.le (Int.fract_nonneg _)),
      (add_lt_add_of_le_of_lt) le_rfl (mul_lt_mul_of_pos_left (Finset.mem_filter.mp hk).2 hdR)⟩

theorem same_order_of_separated_times {x y dx dy E : ℝ}
    (hsep : 2 * E < |x - y|) (hx : |dx| ≤ E) (hy : |dy| ≤ E) :
    x + dx < y + dy ↔ x < y := by
  by_cases h : x < y
  · have hxy : 2 * E < y - x := by simpa [abs_of_neg (sub_neg.mpr h), neg_sub] using hsep
    exact iff_of_true (by linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]) h
  · have hxy : 2 * E < x - y := by simpa [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] using hsep
    exact iff_of_false (by linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]) h

theorem signs_of_auxiliary_copies {base ε R T S S₀ : ℝ}
    (hε : 0 ≤ ε) (hbase : ε < base) (hRT : |R| + |T| ≤ ε)
    (hS : S < -(base + ε)) (hS₀ : S₀ < -(base + ε)) (i : FourCopies) :
    0 < packetTime base S₀ S T R i ↔ i.1 = false ∧ i.2.1 = false := by
  rcases i with ⟨b₀, b₁, b₂, b₃⟩
  have hb (flag : Bool) (v : ℝ) : |maskedShift flag v| ≤ |v| := by
    cases flag <;> simp [maskedShift]
  have hsmall : |maskedShift b₂ T + maskedShift b₃ R| ≤ ε :=
    (abs_add_le _ _).trans ((add_le_add (hb b₂ T) (hb b₃ R)).trans (by rwa [add_comm]))
  have hs := abs_le.mp hsmall
  cases b₀ <;> cases b₁ <;> simp [packetTime, maskedShift] at * <;> linarith

theorem survives_finite_deletions {ι X : Type*} [DecidableEq X]
    (labels : Finset ι) (bad : ι → Finset X) (F : Finset X)
    (hsize : (∑ i ∈ labels, (bad i).card) < F.card) : ∃ x ∈ F, ∀ i ∈ labels, x ∉ bad i := by
  classical
  by_contra! h
  have hs : F ⊆ labels.biUnion bad := by
    intro x hx
    exact Finset.mem_biUnion.mpr (h x hx)
  exact (not_lt_of_ge ((Finset.card_le_card hs).trans Finset.card_biUnion_le)) hsize

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleShiftedBuffers. -/
section



/-! Matched words when the third clock has a fixed nonzero rational phase. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

def scaledOffsetLabel {P : Finset ℕ} (D : ℕ) (offset : P → ℤ) (a : P × ℤ) : P × ℤ :=
  (a.1, (D : ℤ) * a.2 + offset a.1)

noncomputable def rationalClockOffset {P : Finset ℕ} (D : ℕ) (offset : P → ℤ) (a : P × ℤ) : ℝ :=
  bareClockOffset (scaledOffsetLabel D offset a) / (D : ℝ)

theorem rationalClockOffset_eq {P : Finset ℕ} {D : ℕ} (hD : 0 < D) (offset : P → ℤ) (a : P × ℤ) :
    rationalClockOffset D offset a = bareClockOffset a +
      ((offset a.1 : ℝ) / (D : ℝ)) * Real.log (a.1 : ℕ) := by
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  simp only [rationalClockOffset, scaledOffsetLabel, bareClockOffset, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  field_simp

theorem rationalClockOffset_abs_sub_ge {P : Finset ℕ} {c κ : ℝ} {H D : ℕ}
    (hsep : PrimeLogSeparation (fun q : P => (q : ℕ)) c κ) (hD : 0 < D)
    (offset : P → ℤ) (hcap : ∀ p, |(offset p : ℝ)| ≤ 1)
    {a b : P × ℤ} (ha : a ∈ clockOffsetRoster P H) (hb : b ∈ clockOffsetRoster P H) (hne : a ≠ b)
    (hnz : (scaledOffsetLabel D offset a).2 ≠ 0 ∨ (scaledOffsetLabel D offset b).2 ≠ 0) :
    bareClockGap c κ (D * H + 1) / (D : ℝ) ≤ |rationalClockOffset D offset a - rationalClockOffset D offset b| := by
  have hmem (x : P × ℤ) (hx : x ∈ clockOffsetRoster P H) :
      scaledOffsetLabel D offset x ∈ clockOffsetRoster P (D * H + 1) := by
    rw [mem_clockOffsetRoster] at hx ⊢
    simp only [scaledOffsetLabel, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one]
    calc
      _ ≤ |(D : ℝ) * (x.2 : ℝ)| + |(offset x.1 : ℝ)| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
        exact add_le_add (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) (hcap x.1)
  have hne' : scaledOffsetLabel D offset a ≠ scaledOffsetLabel D offset b := by
    intro he
    apply hne
    have hfst₀ : (scaledOffsetLabel D offset a).1 = (scaledOffsetLabel D offset b).1 :=
      congrArg Prod.fst he
    have hfst : a.1 = b.1 := hfst₀
    have hsnd := congrArg Prod.snd he
    change (D : ℤ) * a.2 + offset a.1 = (D : ℤ) * b.2 + offset b.1 at hsnd
    rw [hfst] at hsnd
    exact Prod.ext hfst (mul_left_cancel₀ (by exact_mod_cast hD.ne') (add_right_cancel hsnd))
  have h := bareClockOffset_abs_sub_ge hsep (Nat.succ_pos _) (hmem a ha) (hmem b hb) hne' hnz
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  unfold rationalClockOffset
  rw [← sub_div, abs_div, abs_of_pos hDR]
  exact div_le_div_of_nonneg_right h hDR.le

noncomputable def shiftedBareClockWord (P : Finset ℕ) (H : ℕ) (shift : P × ℤ → ℝ) (left right : ℝ) :
    List (P × ℤ) :=
  clockSort shift ((clockOffsetRoster P H).filter (fun a => shift a ∈ Set.Ico left right))

theorem clockWordAtCutoffs_eq_shifted_bare {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P)
    {ε left right reference : ℝ} {H : ℕ} (shift : P × ℤ → ℝ)
    (horder : left ≤ right)
    (hleft : ∀ a ∈ clockOffsetRoster P H, ε < |shift a - left|)
    (hright : ∀ a ∈ clockOffsetRoster P H, ε < |shift a - right|)
    (hsep : ∀ a ∈ clockOffsetRoster P H, ∀ b ∈ clockOffsetRoster P H,
      shift a ∈ Set.Ico left right → shift b ∈ Set.Ico left right → a ≠ b → 2 * ε < |shift a - shift b|)
    (center : P → ℤ) (hc : ∀ p : P, (H : ℤ) < center p)
    (hphase : ∀ a, |clockCopyOffset center reference a - shift a| ≤ ε)
    (hcover : ∀ a, clockCopyOffset center reference a ∈ Set.Ico left right →
      a ∈ clockOffsetRoster P H) :
    clockWordAtCutoffs P reference left right =
      (shiftedBareClockWord P H shift left right).map (fun a => primeClockDigit P (clockCopyEvent center a)) := by
  let word := shiftedBareClockWord P H shift left right
  have hm (a : P × ℤ) : a ∈ word ↔ a ∈ clockOffsetRoster P H ∧ shift a ∈ Set.Ico left right := by
    change a ∈ shiftedBareClockWord P H shift left right ↔ _
    rw [shiftedBareClockWord, mem_clockSort, Finset.mem_filter]
  have hmem (a : P × ℤ) : a ∈ word ↔ clockCopyOffset center reference a ∈ Set.Ico left right := by
    rw [hm]
    constructor
    · rintro ⟨ha, hab⟩
      exact (perturbed_clock_in_interval_iff (hphase a) (hleft a ha) (hright a ha)).mpr hab
    · intro ha
      have hv := hcover a ha
      exact ⟨hv, (perturbed_clock_in_interval_iff (hphase a) (hleft a hv) (hright a hv)).mp ha⟩
  have hsorted : word.Pairwise (fun a b => shift a < shift b) := by
    unfold word shiftedBareClockWord
    apply clockSort_pairwise_lt
    intro a ha b hb he
    obtain ⟨ha₀, ha₁⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb₀, hb₁⟩ := Finset.mem_filter.mp hb
    by_contra hne
    have hh := hsep a ha₀ b hb₀ ha₁ hb₁ hne
    rw [he, sub_self, abs_zero] at hh
    linarith [(abs_nonneg (clockCopyOffset center reference a - shift a)).trans (hphase a)]
  apply actualClockWord_eq_of_offset_roster hP hpP center reference horder hmem
  · exact fun a ha => clockCopyExponent_pos_of_mem hc ((hm a).mp ha).1
  · apply hsorted.imp_of_mem
    intro a b ha hb hab
    obtain ⟨ha₀, ha₁⟩ := (hm a).mp ha
    obtain ⟨hb₀, hb₁⟩ := (hm b).mp hb
    have hrestore (x : P × ℤ) : shift x + (clockCopyOffset center reference x - shift x) =
        clockCopyOffset center reference x := by ring
    rw [← hrestore a, ← hrestore b]
    exact (same_order_of_separated_times (hsep a ha₀ b hb₀ ha₁ hb₁
      (fun h => (ne_of_lt hab) (congrArg shift h)))
      (hphase a) (hphase b)).mpr hab

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleCentralWords. -/
section



/-! The isolated swap and all-unit reversal as exact actual clock words. -/

namespace Erdos269Proof.DependentTriple

theorem clockWordAtCutoffs_eq_pair {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p q : P) (center : P → ℤ) (reference left right : ℝ) (horder : left ≤ right)
    (hmem : ∀ a : P × ℤ, clockCopyOffset center reference a ∈ Set.Ico left right ↔
      a = (p, 0) ∨ a = (q, 0))
    (hp : 0 < center p) (hq : 0 < center q)
    (hpq : clockCopyOffset center reference (p, 0) < clockCopyOffset center reference (q, 0)) :
    clockWordAtCutoffs P reference left right =
      [primeClockDigit P (clockCopyEvent center (p, 0)), primeClockDigit P (clockCopyEvent center (q, 0))] := by
  have hword := actualClockWord_eq_of_offset_roster hP p.property center reference horder
    (word := [(p, 0), (q, 0)]) (by intro a; simpa using (hmem a).symm)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
        rcases ha with rfl | rfl <;> simpa only [add_zero] using ‹0 < center _›)
    (by simp [hpq])
  exact hword

theorem clockWordAtCutoffs_eq_ordered_triple {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p q r : P) (center : P → ℤ) (reference left right : ℝ) (horder : left ≤ right)
    (hmem : ∀ a : P × ℤ, clockCopyOffset center reference a ∈ Set.Ico left right ↔
      a = (p, 0) ∨ a = (r, 0) ∨ a = (q, 0))
    (hp : 0 < center p) (hq : 0 < center q) (hr : 0 < center r)
    (hpr : clockCopyOffset center reference (p, 0) < clockCopyOffset center reference (r, 0))
    (hrq : clockCopyOffset center reference (r, 0) < clockCopyOffset center reference (q, 0)) :
    clockWordAtCutoffs P reference left right =
      [primeClockDigit P (clockCopyEvent center (p, 0)), primeClockDigit P (clockCopyEvent center (r, 0)),
        primeClockDigit P (clockCopyEvent center (q, 0))] := by
  have hword := actualClockWord_eq_of_offset_roster hP p.property center reference horder
    (word := [(p, 0), (r, 0), (q, 0)]) (by intro a; simpa using (hmem a).symm)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
        rcases ha with rfl | rfl | rfl <;> simpa only [add_zero] using ‹0 < center _›)
    (by simp [hpr, hrq, hpr.trans hrq])
  exact hword

def pairCentralWord (p q x y : ℝ) (i : FourCopies) : List (ℝ × ℝ) :=
  if i.1 = false ∧ i.2.1 = false then [(q, y), (p, x)] else [(p, x), (q, y)]

def tripleCentralWord (p q r x y z : ℝ) (i : FourCopies) : List (ℝ × ℝ) :=
  if i.1 = false ∧ i.2.1 = false then [(q, y), (r, z), (p, x)] else [(p, x), (r, z), (q, y)]

theorem pair_central_packet_correction (p q : ℝ) {x₁ x₂ u₁ u₂ g₁ g₂ e₁ e₂ d₁ d₂ : ℝ}
    (f : ℝ → ℝ) :
    let x := fun i => f (packetTime x₁ u₁ g₁ e₁ d₁ i)
    let y := fun i => f (packetTime x₂ u₂ g₂ e₂ d₂ i)
    (∑ i : FourCopies, (copyWeight i : ℝ) *
        (clockDigitSum (pairCentralWord p q (x i) (y i) i) - clockDigitSum [(p, x i), (q, y i)])) =
      -((p - 1) * (q - 1) * (delta e₁ (delta d₁ f) x₁ - delta e₂ (delta d₂ f) x₂)) := by
  intro x y
  have heq (i : FourCopies) :
      clockDigitSum (pairCentralWord p q (x i) (y i) i) - clockDigitSum [(p, x i), (q, y i)] =
      -(if i.1 = false ∧ i.2.1 = false then (p - 1) * (q - 1) * (x i - y i) else 0) := by
    by_cases h : i.1 = false ∧ i.2.1 = false
    · simpa only [pairCentralWord, ite_eq_left h] using pair_clockDigitSum_sub_reference p q (x i) (y i)
    · simp [pairCentralWord, h]
  simp_rw [heq, mul_neg, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (correction_from_reversed_subset (p := p) (q := q) f)

theorem triple_central_packet_correction (p q r : ℝ)
    {x₁ x₂ x₃ u₁ u₂ u₃ g₁ g₂ g₃ e₁ e₂ e₃ d₁ d₂ d₃ : ℝ} (f : ℝ → ℝ) :
    let x := fun i => f (packetTime x₁ u₁ g₁ e₁ d₁ i)
    let y := fun i => f (packetTime x₂ u₂ g₂ e₂ d₂ i)
    let z := fun i => f (packetTime x₃ u₃ g₃ e₃ d₃ i)
    (∑ i : FourCopies, (copyWeight i : ℝ) *
        (clockDigitSum (tripleCentralWord p q r (x i) (y i) (z i) i) -
          clockDigitSum [(p, x i), (r, z i), (q, y i)])) =
      -((p - 1) * (q * r - 1) * (delta e₁ (delta d₁ f) x₁ - delta e₃ (delta d₃ f) x₃) -
        (q - 1) * (p * r - 1) * (delta e₂ (delta d₂ f) x₂ - delta e₃ (delta d₃ f) x₃)) := by
  intro x y z
  have heq (i : FourCopies) :
      clockDigitSum (tripleCentralWord p q r (x i) (y i) (z i) i) -
          clockDigitSum [(p, x i), (r, z i), (q, y i)] =
      -((p - 1) * (q * r - 1) *
          ((if i.1 = false ∧ i.2.1 = false then x i else 0) - (if i.1 = false ∧ i.2.1 = false then z i else 0)) -
        (q - 1) * (p * r - 1) *
          ((if i.1 = false ∧ i.2.1 = false then y i else 0) - (if i.1 = false ∧ i.2.1 = false then z i else 0))) := by
    by_cases h : i.1 = false ∧ i.2.1 = false
    · simpa only [tripleCentralWord, ite_eq_left h] using triple_clockDigitSum_sub_reference p q r (x i) (y i) (z i)
    · simp [tripleCentralWord, h]
  simp_rw [heq, mul_neg, Finset.sum_neg_distrib]
  have transform (A B : ℝ) :
      (∑ i : FourCopies, (copyWeight i : ℝ) *
        (A * ((if i.1 = false ∧ i.2.1 = false then x i else 0) - (if i.1 = false ∧ i.2.1 = false then z i else 0)) -
         B * ((if i.1 = false ∧ i.2.1 = false then y i else 0) - (if i.1 = false ∧ i.2.1 = false then z i else 0)))) =
      A * ((∑ i : FourCopies, (copyWeight i : ℝ) * (if i.1 = false ∧ i.2.1 = false then x i else 0)) -
        (∑ i : FourCopies, (copyWeight i : ℝ) * (if i.1 = false ∧ i.2.1 = false then z i else 0))) -
      B * ((∑ i : FourCopies, (copyWeight i : ℝ) * (if i.1 = false ∧ i.2.1 = false then y i else 0)) -
        (∑ i : FourCopies, (copyWeight i : ℝ) * (if i.1 = false ∧ i.2.1 = false then z i else 0))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [transform, packet_weighted_central_subset f x₁ u₁ g₁ e₁ d₁,
    packet_weighted_central_subset f x₂ u₂ g₂ e₂ d₂, packet_weighted_central_subset f x₃ u₃ g₃ e₃ d₃]

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleIsolatedClock. -/
section



/-! Uniform buffer and center rosters for the isolated-pair branch. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

theorem scaled_offset_zero_iff {D : ℕ} (hD : 0 < D) {j v : ℤ} (hv : |v| < (D : ℤ)) :
    (D : ℤ) * j + v = 0 ↔ j = 0 ∧ v = 0 := by
  constructor
  · intro h
    by_cases hj : j = 0
    · exact ⟨hj, by simpa [hj] using h⟩
    have hD' : (0 : ℤ) < D := by exact_mod_cast hD
    have hj' : (1 : ℤ) ≤ |j| := by
      rcases lt_or_gt_of_ne hj with hneg | hpos
      · rw [abs_of_neg hneg]; omega
      · exact (show (1 : ℤ) ≤ j by omega).trans (le_abs_self _)
    have h' : (D : ℤ) * j = -v := eq_neg_of_add_eq_zero_left h
    have he := congrArg abs h'
    rw [abs_mul, abs_of_pos hD', abs_neg] at he
    have H := mul_le_mul_of_nonneg_left hj' hD'.le
    rw [mul_one, he] at H
    exact ((not_lt_of_ge H) hv).elim
  · rintro ⟨rfl, rfl⟩
    simp

theorem isolated_center_membership {P : Finset ℕ} {p q : P}
    {c κ ε middle reference : ℝ} {H D : ℕ}
    (hsep : PrimeLogSeparation (fun k : P => (k : ℕ)) c κ) (hD : 2 ≤ D)
    (hmiddle : ε < middle)
    (hmargin : middle + ε < bareClockGap c κ (D * H + 1) / (D : ℝ))
    (offset : P → ℤ) (hcap : ∀ p, |offset p| ≤ (1 : ℤ))
    (hoff : ∀ k, offset k = 0 ↔ k = p ∨ k = q)
    (center : P → ℤ)
    (hphase : ∀ a, |clockCopyOffset center reference a - rationalClockOffset D offset a| ≤ ε)
    (hcover : ∀ a, clockCopyOffset center reference a ∈ Set.Ico (-middle) middle →
      a ∈ clockOffsetRoster P H) :
    ∀ a : P × ℤ, clockCopyOffset center reference a ∈ Set.Ico (-middle) middle ↔
      a = (p, 0) ∨ a = (q, 0) := by
  have hD' : 0 < D := by omega
  have hD₂ : (1 : ℤ) < D := by exact_mod_cast hD
  have hp := (hoff p).mpr (Or.inl rfl)
  have hzero : rationalClockOffset D offset (p, 0) = 0 := by
    simp [rationalClockOffset, scaledOffsetLabel, bareClockOffset, hp]
  have hq := (hoff q).mpr (Or.inr rfl)
  have hzero' : rationalClockOffset D offset (q, 0) = 0 := by
    simp [rationalClockOffset, scaledOffsetLabel, bareClockOffset, hq]
  have hcap' (k : P) : |(offset k : ℝ)| ≤ 1 := by exact_mod_cast hcap k
  intro a
  constructor
  · intro ha
    by_contra! hn
    have ha' := hcover a ha
    have hb : (p, (0 : ℤ)) ∈ clockOffsetRoster P H := by simp [mem_clockOffsetRoster]
    have hnz : (scaledOffsetLabel D offset a).2 ≠ 0 := by
      intro h
      have hs := (scaled_offset_zero_iff hD' ((hcap a.1).trans_lt hD₂)).mp h
      rcases (hoff a.1).mp hs.2 with hp' | hq'
      · exact hn.1 (Prod.ext hp' hs.1)
      · exact hn.2 (Prod.ext hq' hs.1)
    have hh := rationalClockOffset_abs_sub_ge hsep hD' offset hcap' ha' hb hn.1 (Or.inl hnz)
    rw [hzero, sub_zero] at hh
    have hsum := abs_sub_le (rationalClockOffset D offset a) (clockCopyOffset center reference a) 0
    simp only [sub_zero, abs_sub_comm (rationalClockOffset D offset a)] at hsum
    have hc : |clockCopyOffset center reference a| ≤ middle := abs_le.mpr ⟨ha.1, ha.2.le⟩
    linarith [hphase a]
  · intro h
    have hz : rationalClockOffset D offset a = 0 := by
      rcases h with rfl | rfl <;> assumption
    have hb := hphase a
    rw [hz, sub_zero] at hb
    obtain ⟨h₀, h₁⟩ := abs_le.mp hb
    exact ⟨by linarith, h₁.trans_lt hmiddle⟩

theorem isolated_bare_pair_separation {P : Finset ℕ} {c κ ε middle : ℝ} {H D : ℕ}
    (hsep : PrimeLogSeparation (fun k : P => (k : ℕ)) c κ) (hD : 0 < D)
    (hmiddle : 0 < middle)
    (hgap : 2 * ε < bareClockGap c κ (D * H + 1) / (D : ℝ))
    (offset : P → ℤ) (hcap : ∀ p, |(offset p : ℝ)| ≤ 1)
    {a b : P × ℤ} (ha : a ∈ clockOffsetRoster P H) (hb : b ∈ clockOffsetRoster P H)
    (hne : a ≠ b) (hout : |rationalClockOffset D offset a| ≥ middle) :
    2 * ε < |rationalClockOffset D offset a - rationalClockOffset D offset b| := by
  have hnonzero : (scaledOffsetLabel D offset a).2 ≠ 0 := by
    intro h
    unfold rationalClockOffset bareClockOffset at hout
    rw [h, Int.cast_zero, zero_mul, zero_div, abs_zero] at hout
    exact (not_le_of_gt hmiddle) hout
  exact hgap.trans_le (rationalClockOffset_abs_sub_ge hsep hD offset hcap ha hb hne (Or.inl hnonzero))

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleGeometry. -/
section



/-! The translated central times keep the isolated phase or the strict middle clock. -/

namespace Erdos269Proof.DependentTriple

theorem copyClock_add (base₁ base₂ u₁ u₂ g₁ g₂ e₁ e₂ d₁ d₂ : ℤ) (i : FourCopies) :
    copyClock (base₁ + base₂) (u₁ + u₂) (g₁ + g₂) (e₁ + e₂) (d₁ + d₂) i =
      copyClock base₁ u₁ g₁ e₁ d₁ i + copyClock base₂ u₂ g₂ e₂ d₂ i := by
  rcases i with ⟨u, g, e, d⟩
  cases u <;> cases g <;> cases e <;> cases d <;> simp [copyClock] <;> ring

theorem packetTime_sub (x₁ x₂ u₁ u₂ g₁ g₂ e₁ e₂ d₁ d₂ : ℝ) (i : FourCopies) :
    packetTime x₁ u₁ g₁ e₁ d₁ i - packetTime x₂ u₂ g₂ e₂ d₂ i =
      packetTime (x₁ - x₂) (u₁ - u₂) (g₁ - g₂) (e₁ - e₂) (d₁ - d₂) i := by
  rcases i with ⟨u, g, e, d⟩
  cases u <;> cases g <;> cases e <;> cases d <;> simp [packetTime, maskedShift] <;> ring

theorem weighted_middle_between {θ x y : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hxy : x < y) :
    x < θ * x + (1 - θ) * y ∧ θ * x + (1 - θ) * y < y := by
  constructor
  · linarith [mul_pos (sub_pos.mpr hθ') (sub_pos.mpr hxy)]
  · linarith [mul_pos hθ (sub_pos.mpr hxy)]

theorem all_unit_copies_middle_time {l₁ l₂ l₃ : ℝ}
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃)
    (h : 1 / l₁ + 1 / l₂ = 1 / l₃) (n m u₁ u₂ g₁ g₂ e₁ e₂ d₁ d₂ : ℤ) (i : FourCopies) :
    let x := (copyClock n u₁ g₁ e₁ d₁ i : ℝ) * l₁
    let y := (copyClock m u₂ g₂ e₂ d₂ i : ℝ) * l₂
    let z := (copyClock (n + m) (u₁ + u₂) (g₁ + g₂) (e₁ + e₂) (d₁ + d₂) i : ℝ) * l₃
    (x < y → x < z ∧ z < y) ∧ (y < x → y < z ∧ z < x) := by
  dsimp only
  rw [copyClock_add]
  obtain ⟨θ, hθ, hθ', hm⟩ := unit_relation_middle_time h₁ h₂ h₃ h
    (copyClock n u₁ g₁ e₁ d₁ i) (copyClock m u₂ g₂ e₂ d₂ i)
  rw [hm]
  refine ⟨weighted_middle_between hθ hθ', ?_⟩
  intro hyx
  have he : θ * ((copyClock n u₁ g₁ e₁ d₁ i : ℝ) * l₁) + (1 - θ) * ((copyClock m u₂ g₂ e₂ d₂ i : ℝ) * l₂) =
      (1 - θ) * ((copyClock m u₂ g₂ e₂ d₂ i : ℝ) * l₂) + (1 - (1 - θ)) * ((copyClock n u₁ g₁ e₁ d₁ i : ℝ) * l₁) := by ring
  rw [he]
  exact weighted_middle_between (by linarith) (by linarith) hyx

theorem isolated_center_phase_error {a b c n m k : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (hc : c ≠ 0)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0)
    (hphase : -(a * n + b * m) = c * k + 1) :
    |(k : ℝ) * l₃ - (n : ℝ) * l₁ - (-(l₃ / (c : ℝ)))| =
      |((b : ℝ) / (c : ℝ)) * l₃| * |(n : ℝ) * (l₁ / l₂) - m| := by
  have hp := isolated_third_phase h₁ h₂ h₃ hc h hphase
  have he : (k : ℝ) * l₃ - (n : ℝ) * l₁ - (-(l₃ / (c : ℝ))) =
      (((b : ℝ) / (c : ℝ)) * l₃) * ((n : ℝ) * (l₁ / l₂) - m) := by
    have hR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hp' := congrArg (fun x : ℝ => x * l₃) hp
    simp only [mul_assoc, div_mul_cancel₀ _ h₃] at hp'
    field_simp at hp' ⊢
    linear_combination -hp'
  rw [he, abs_mul]

theorem copied_reciprocal_relation {a b c v n m k : ℤ}
    {u₁ u₂ u₃ g₁ g₂ g₃ e₁ e₂ e₃ d₁ d₂ d₃ : ℤ}
    (hbase : a * n + b * m + c * k = v)
    (hu : a * u₁ + b * u₂ + c * u₃ = 0) (hg : a * g₁ + b * g₂ + c * g₃ = 0)
    (he : a * e₁ + b * e₂ + c * e₃ = 0) (hd : a * d₁ + b * d₂ + c * d₃ = 0)
    (i : FourCopies) :
    a * copyClock n u₁ g₁ e₁ d₁ i + b * copyClock m u₂ g₂ e₂ d₂ i +
      c * copyClock k u₃ g₃ e₃ d₃ i = v := by
  let mask (flag : Bool) (value : ℤ) := if flag then value else 0
  have hmask (flag : Bool) (x y z : ℤ) (h : a * x + b * y + c * z = 0) :
      a * mask flag x + b * mask flag y + c * mask flag z = 0 := by
    cases flag <;> simp [mask, h]
  have h₁ := hmask i.1 u₁ u₂ u₃ hu
  have h₂ := hmask i.2.1 g₁ g₂ g₃ hg
  have h₃ := hmask i.2.2.1 e₁ e₂ e₃ he
  have h₄ := hmask i.2.2.2 d₁ d₂ d₃ hd
  dsimp [mask] at h₁ h₂ h₃ h₄
  dsimp [copyClock]
  linear_combination hbase + h₁ + h₂ + h₃ + h₄

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleAffineCorrection. -/
section


/-! The grouped cubic correction is an affine perturbation of the base rotation. -/

namespace Erdos269Proof.DependentTriple

theorem weighted_affine_rotation {l₁ l₂ A₁ A₂ b : ℝ} (h₂ : l₂ ≠ 0) (hA₂ : A₂ ≠ 0) :
    ∃ scale α' ξ : ℝ, scale = -A₂ * l₂ ∧ scale ≠ 0 ∧
      |α' - l₁ / l₂| = |l₁ / l₂| * |A₁ + A₂| / |A₂| ∧
      ∀ n m : ℝ, A₁ * (n * l₁) + A₂ * (m * l₂) + b = scale * (α' * n - m - ξ) := by
  let scale := -A₂ * l₂
  let α' := A₁ * l₁ / scale
  let ξ := -b / scale
  have hscale : scale ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hA₂) h₂
  refine ⟨scale, α', ξ, rfl, hscale, ?_, ?_⟩
  · have hid : α' - l₁ / l₂ = (l₁ / l₂) * (-(A₁ + A₂) / A₂) := by
      dsimp [α', scale]
      field_simp
      ring
    simp only [hid, abs_mul, abs_div, abs_neg, mul_div_assoc]
  · intro n m
    dsimp [scale, α', ξ]
    field_simp
    ring

theorem weighted_grouped_cubic_affine
    (c₃ c₂ r₁ r₂ r₃ s₁ s₂ s₃ w₁ w₂ w₃ θ η x y : ℝ) :
    w₁ * delta r₁ (delta s₁ (fun t => c₃ * t^3 + c₂ * t^2)) x +
      w₂ * delta r₂ (delta s₂ (fun t => c₃ * t^3 + c₂ * t^2)) y +
      w₃ * delta r₃ (delta s₃ (fun t => c₃ * t^3 + c₂ * t^2)) (θ * x + (1 - θ) * y + η) =
    6 * c₃ * ((w₁ * (r₁ * s₁) + θ * w₃ * (r₃ * s₃)) * x +
      (w₂ * (r₂ * s₂) + (1 - θ) * w₃ * (r₃ * s₃)) * y) +
      (w₁ * (r₁ * s₁) * (3 * c₃ * (r₁ + s₁) + 2 * c₂) +
       w₂ * (r₂ * s₂) * (3 * c₃ * (r₂ + s₂) + 2 * c₂) +
       w₃ * (r₃ * s₃) * (3 * c₃ * (r₃ + s₃) + 2 * c₂ + 6 * c₃ * η)) := by
  simp only [delta_cubic]
  ring

theorem effective_weights_stable
    {w₁ w₂ w₃ P₁ P₂ P₃ P θ ε : ℝ}
    (hweights : w₁ + w₂ + w₃ = 0)
    (h₁ : |P₁ - P| ≤ ε) (h₂ : |P₂ - P| ≤ ε) (h₃ : |P₃ - P| ≤ ε) :
    |(w₁ * P₁ + θ * w₃ * P₃) + (w₂ * P₂ + (1 - θ) * w₃ * P₃)| ≤
        (|w₁| + |w₂| + |w₃|) * ε ∧
      |(w₂ * P₂ + (1 - θ) * w₃ * P₃) - (w₂ + (1 - θ) * w₃) * P| ≤
        (|w₂| + |(1 - θ) * w₃|) * ε := by
  have hsum : (w₁ * P₁ + θ * w₃ * P₃) + (w₂ * P₂ + (1 - θ) * w₃ * P₃) =
      (w₁ * (P₁ - P) + w₂ * (P₂ - P)) + w₃ * (P₃ - P) := by linear_combination P * hweights
  have hsub : (w₂ * P₂ + (1 - θ) * w₃ * P₃) - (w₂ + (1 - θ) * w₃) * P =
      w₂ * (P₂ - P) + ((1 - θ) * w₃) * (P₃ - P) := by ring
  have bound (x w : ℝ) (h : |x - P| ≤ ε) : |w * (x - P)| ≤ |w| * ε := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  constructor
  · rw [hsum]
    have hb := (abs_add_le (w₁ * (P₁ - P) + w₂ * (P₂ - P)) (w₃ * (P₃ - P))).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (bound P₁ w₁ h₁) (bound P₂ w₂ h₂)))
        (bound P₃ w₃ h₃))
    simpa only [add_mul] using hb
  · rw [hsub, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (bound P₂ w₂ h₂) (bound P₃ ((1 - θ) * w₃) h₃))

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleCubicCount. -/
section



/-! Applying the strict smooth-count expansion to the actual grouped differences. -/

namespace Erdos269Proof.DependentTriple

theorem grouped_strict_count_error {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p q : P)
    (hpq : p ≠ q) (hcard : P.card = 3) {c κ : ℝ} (hc : 0 < c)
    (hsep : PrimeLogSeparation (fun n : P => (n : ℕ)) c κ) :
    let σ := rotationPowerSaving (max 1 ⌈κ⌉₊)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x d e T : ℝ,
      x ∈ Set.Icc (0 : ℝ) T → x + d ∈ Set.Icc (0 : ℝ) T → x + e ∈ Set.Icc (0 : ℝ) T →
      x + d + e ∈ Set.Icc (0 : ℝ) T →
      |delta d (delta e (fun v => (smoothLogCount P v : ℝ))) x -
        d * e * (6 * strictSmoothLeading P * x + 3 * strictSmoothLeading P * (d + e) +
          2 * strictSmoothSecond P)| ≤ K * (1 + T)^(2 - σ) := by
  intro σ
  have hσ₀ : 0 < (max 1 ⌈κ⌉₊ : ℕ) := zero_lt_one.trans_le (le_max_left _ _)
  have hσ : σ ≤ 1 / 2 := (rotationPowerSaving_bounds hσ₀).2
  obtain ⟨C, hC, hbound⟩ := strict_smooth_count_two_term_of_logSeparation hP p q hpq hc hsep
  have herror (v T : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) T) :
      |(smoothLogCount P v : ℝ) - (strictSmoothLeading P * v^3 + strictSmoothSecond P * v^2)| ≤
        C * (1 + T)^(2 - σ) := by
    have hb := hbound v hv.1
    rw [hcard] at hb
    norm_num at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hv.1])
      (by linarith [hv.2]) (by linarith [hσ])) hC)
  refine ⟨4 * C, by positivity, ?_⟩
  intro x d e T h₀ h₁ h₂ h₃
  rw [← delta_cubic (strictSmoothLeading P) (strictSmoothSecond P)]
  have h := delta_delta_error_le (x := x) (d := d) (e := e)
    (f := fun v => (smoothLogCount P v : ℝ))
    (P := fun v => strictSmoothLeading P * v^3 + strictSmoothSecond P * v^2)
    (herror x T h₀) (herror (x + d) T h₁)
    (herror (x + e) T h₂) (herror (x + d + e) T h₃)
  simpa only [mul_assoc] using h

theorem bad_value_indices_le_blocks (F : Finset ℕ) {N L : ℕ}
    (hF : F ⊆ Finset.range N) (h : ∀ n ∈ F, ∀ m ∈ F, n / L = m / L → n = m) :
    F.card ≤ N/L + 1 := by
  let block (n : ℕ) := n / L
  have hinj : Set.InjOn block (F : Set ℕ) := by
    intro n hn m hm hnm
    exact h n hn m hm hnm
  have hsub : F.image block ⊆ Finset.range (N / L + 1) := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_range.mpr
    have hn' := Finset.mem_range.mp (hF hn)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn'.le)
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleClusters. -/
section



/-! Rectangular clustering for the long and short grouped returns. -/

namespace Erdos269Proof.DependentTriple

theorem rectangle_cluster {X J : Type*} [Fintype X] [Fintype J]
    (phase : X → J → ℝ) (Q : J → ℕ) (hQ : ∀ j, 0 < Q j)
    {K : ℕ} (hK : 0 < K) (hsize : (∏ j, Q j) * K ≤ Fintype.card X) :
    ∃ F : Finset X, K ≤ F.card ∧ ∃ a ∈ F, ∀ x ∈ F, ∀ j,
      |phase x j - phase a j - (⌊phase x j⌋ - ⌊phase a j⌋ : ℤ)| < 1 / (Q j : ℝ) := by
  classical
  let color : X → (j : J) → Fin (Q j) := fun x j =>
    ⟨⌊Int.fract (phase x j) * Q j⌋₊, by
      have hR : (0 : ℝ) < Q j := by exact_mod_cast hQ j
      apply (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hR.le)).mpr
      exact_mod_cast mul_lt_of_lt_one_left hR (Int.fract_lt_one _)⟩
  let : Nonempty ((j : J) → Fin (Q j)) := ⟨fun j => ⟨0, hQ j⟩⟩
  have hcard : Fintype.card ((j : J) → Fin (Q j)) * K ≤ Fintype.card X := by
    simpa using hsize
  obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card color hcard
  let F := Finset.univ.filter (fun x => color x = c)
  change K ≤ F.card at hc
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (hK.trans_le hc)
  refine ⟨F, hc, a, ha, ?_⟩
  intro x hx j
  have heq : color x j = color a j := congrFun
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp ha).2.symm) j
  have hbucket := congrArg Fin.val heq
  change ⌊Int.fract (phase x j) * Q j⌋₊ = ⌊Int.fract (phase a j) * Q j⌋₊ at hbucket
  have hR : (0 : ℝ) < Q j := by exact_mod_cast hQ j
  have hsmall : |Int.fract (phase x j) * Q j - Int.fract (phase a j) * Q j| < 1 := by
    apply Int.abs_sub_lt_one_of_floor_eq_floor
    have hx0 := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg (phase x j)) hR.le)
    have ha0 := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg (phase a j)) hR.le)
    rw [← Int.floor_toNat, ← Int.floor_toNat] at hbucket
    omega
  have hphase : phase x j - phase a j - (⌊phase x j⌋ - ⌊phase a j⌋ : ℤ) =
      Int.fract (phase x j) - Int.fract (phase a j) := by simp only [Int.fract, Int.cast_sub]; ring
  rw [hphase]
  apply (lt_div_iff₀ hR).mpr
  simpa only [← sub_mul, abs_mul, abs_of_pos hR] using hsmall

theorem two_phase_cluster (α β : ℝ) {M Q₁ Q₂ K : ℕ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂)
    (hK : 0 < K) (hsize : Q₁ * Q₂ * K ≤ M + 1) :
    ∃ F : Finset (Fin (M + 1)), K ≤ F.card ∧ ∃ a ∈ F, ∀ x ∈ F,
      |((x : ℕ) - (a : ℕ) : ℝ) * α - (⌊(x : ℕ) * α⌋ - ⌊(a : ℕ) * α⌋ : ℤ)| < 1 / (Q₁ : ℝ) ∧
      |((x : ℕ) - (a : ℕ) : ℝ) * β - (⌊(x : ℕ) * β⌋ - ⌊(a : ℕ) * β⌋ : ℤ)| < 1 / (Q₂ : ℝ) := by
  let Q : Bool → ℕ := fun j => if j then Q₁ else Q₂
  let phase : Fin (M + 1) → Bool → ℝ := fun x j => if j then (x : ℕ) * α else (x : ℕ) * β
  have hQ : ∀ j, 0 < Q j := by intro j; cases j <;> simp [Q, h₁, h₂]
  have hc : (∏ j, Q j) * K ≤ Fintype.card (Fin (M + 1)) := by
    simpa [Fintype.prod_bool, Q, mul_comm Q₁ Q₂] using hsize
  obtain ⟨F, hF, a, ha, h⟩ := rectangle_cluster phase Q hQ hK hc
  refine ⟨F, hF, a, ha, fun x hx => ⟨?_, ?_⟩⟩
  · simpa [phase, Q, sub_mul] using h x hx true
  · simpa [phase, Q, sub_mul] using h x hx false

theorem three_representation_cluster (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {M Q W K : ℕ} (hQ : 0 < Q) (hW : 0 < W) (hK : 0 < K)
    (hsize : Q^2 * W^3 * K ≤ (M + 1)^4) :
    ∃ F : Finset (Fin (M + 1) × (Fin 3 → Fin (M + 1))), K ≤ F.card ∧ ∃ a ∈ F,
      ∀ x ∈ F, ∃ E B C : Fin 3 → ℤ,
        E 0 = (x.1 : ℕ) - (a.1 : ℕ) ∧
        (∀ i : Fin 2,
          |(E 0 : ℝ) * l 0 - (E i.succ : ℝ) * l i.succ| < l i.succ / Q) ∧
        (∀ i, B i = (x.2 i : ℕ) - (a.2 i : ℕ)) ∧
        ∀ i, |(E i : ℝ) * l i - (B i : ℝ) * l (i + 1) - (C i : ℝ) * l (i + 2)| < l (i + 2) / W := by
  let X := Fin (M + 1) × (Fin 3 → Fin (M + 1))
  let J := Sum (Fin 2) (Fin 3)
  let buckets : J → ℕ := Sum.elim (fun _ => Q) (fun _ => W)
  let clock (x : X) (i : Fin 3) : ℤ :=
    if i = 0 then (x.1 : ℕ) else ⌊(x.1 : ℕ) * l 0 / l i⌋
  let phase (x : X) : J → ℝ := Sum.elim
    (fun i => (x.1 : ℕ) * l 0 / l i.succ)
    (fun i => ((clock x i : ℝ) * l i - (x.2 i : ℕ) * l (i + 1)) / l (i + 2))
  have hbuck (j : J) : 0 < buckets j := by cases j <;> assumption
  have hc : (∏ j, buckets j) * K ≤ Fintype.card X := by
    simpa [J, X, Fintype.prod_sum_type, buckets, pow_succ', Nat.mul_assoc] using hsize
  obtain ⟨F, hF, a, ha, hphase⟩ := rectangle_cluster phase buckets hbuck hK hc
  refine ⟨F, hF, a, ha, ?_⟩
  intro x hx
  let E : Fin 3 → ℤ := fun i => clock x i - clock a i
  let B : Fin 3 → ℤ := fun i => (x.2 i : ℕ) - (a.2 i : ℕ)
  let C : Fin 3 → ℤ := fun i => ⌊phase x (Sum.inr i)⌋ - ⌊phase a (Sum.inr i)⌋
  have hE : E 0 = (x.1 : ℕ) - (a.1 : ℕ) := by simp [E, clock]
  refine ⟨E, B, C, hE, ?_, fun _ => rfl, ?_⟩
  · intro i
    have hb := hphase x hx (Sum.inl i)
    change |(x.1 : ℕ) * l 0 / l i.succ - (a.1 : ℕ) * l 0 / l i.succ -
      (⌊(x.1 : ℕ) * l 0 / l i.succ⌋ - ⌊(a.1 : ℕ) * l 0 / l i.succ⌋ : ℤ)| < 1 / (Q : ℝ) at hb
    have hh : (E 0 : ℝ) * l 0 - (E i.succ : ℝ) * l i.succ =
        ((x.1 : ℕ) * l 0 / l i.succ - (a.1 : ℕ) * l 0 / l i.succ -
          (⌊(x.1 : ℕ) * l 0 / l i.succ⌋ - ⌊(a.1 : ℕ) * l 0 / l i.succ⌋ : ℤ)) * l i.succ := by
      rw [hE]
      simp only [E, clock, Fin.succ_ne_zero, ite_false]
      push_cast
      simp only [sub_mul, div_mul_cancel₀ _ (hl i.succ).ne']
    rw [hh, abs_mul, abs_of_pos (hl i.succ)]
    convert mul_lt_mul_of_pos_right hb (hl i.succ) using 1
    ring
  · intro i
    have hb := hphase x hx (Sum.inr i)
    change |phase x (Sum.inr i) - phase a (Sum.inr i) - (C i : ℝ)| < 1 / (W : ℝ) at hb
    have hh : (E i : ℝ) * l i - (B i : ℝ) * l (i + 1) - (C i : ℝ) * l (i + 2) =
        (phase x (Sum.inr i) - phase a (Sum.inr i) - (C i : ℝ)) * l (i + 2) := by
      simp only [phase, Sum.elim_inr, E, B]
      push_cast
      simp only [sub_mul, div_mul_cancel₀ _ (hl (i + 2)).ne']
      ring
    rw [hh, abs_mul, abs_of_pos (hl (i + 2))]
    convert mul_lt_mul_of_pos_right hb (hl (i + 2)) using 1
    ring

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleAuxiliaryReturn. -/
section



/-! The broad auxiliary return keeps a separated target gap. -/

namespace Erdos269Proof.DependentTriple

theorem separated_interval_card {X : Type*} [DecidableEq X] (F : Finset X) (f : X → ℝ)
    {δ η : ℝ} (hη : 0 < η) (hb : ∀ x ∈ F, |f x| ≤ δ)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → η ≤ |f x - f y|) :
    F.card ≤ ⌈2 * δ / η⌉₊ + 1 := by
  let coordinate := fun x => (f x + δ) / η
  let color := fun x => ⌊coordinate x⌋₊
  have hpos (x : X) (hx : x ∈ F) : 0 ≤ coordinate x :=
    div_nonneg (by linarith [(abs_le.mp (hb x hx)).1]) hη.le
  have hd (x : X) (hx : x ∈ F) : coordinate x ≤ 2 * δ / η :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hb x hx)).2]) hη.le
  have hinj : Set.InjOn color (F : Set X) := by
    intro x hx y hy heq
    by_contra hne
    have hx' := Int.floor_nonneg.mpr (hpos x hx)
    have hy' := Int.floor_nonneg.mpr (hpos y hy)
    dsimp [color] at heq
    rw [← Int.floor_toNat, ← Int.floor_toNat] at heq
    have hfloors : ⌊coordinate x⌋ = ⌊coordinate y⌋ := by omega
    have hsmall := Int.abs_sub_lt_one_of_floor_eq_floor hfloors
    have he : coordinate x - coordinate y = (f x - f y) / η := by dsimp [coordinate]; ring
    rw [he, abs_div, abs_of_pos hη] at hsmall
    have hv := (div_lt_iff₀ hη).mp hsmall
    exact (not_lt_of_ge (hsep x hx y hy hne)) (by simpa only [one_mul] using hv)
  have hsub : F.image color ⊆ Finset.range (⌈2 * δ / η⌉₊ + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_range.mpr
    have hle : color x ≤ ⌈2 * δ / η⌉₊ := by
      have hh : (color x : ℝ) ≤ (⌈2 * δ / η⌉₊ : ℕ) :=
        (Nat.floor_le (hpos x hx)).trans ((hd x hx).trans (Nat.le_ceil _))
      exact_mod_cast hh
    omega
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard

theorem auxiliary_return_with_target_gap {α β δ η : ℝ} {M Q₁ Q₂ K : ℕ}
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hη : 0 < η)
    (hsize : Q₁ * Q₂ * K ≤ M + 1) (hcount : ⌈2 * δ / η⌉₊ + 1 < K)
    (hsep : ∀ n m : ℤ, n ≠ 0 → |(n : ℝ)| ≤ M → |(m : ℝ)| ≤ (M : ℝ) * |α| + 1 →
      η ≤ |(n : ℝ) * α - m|) :
    ∃ n m k : ℤ, |n| ≤ (M : ℤ) ∧ δ < |(n : ℝ) * α - m| ∧
      |(n : ℝ) * α - m| < 1 / (Q₁ : ℝ) ∧ |(n : ℝ) * β - k| < 1 / (Q₂ : ℝ) := by
  classical
  obtain ⟨F, hF, a, _, hphase⟩ := two_phase_cluster α β hQ₁ hQ₂ (by omega : 0 < K) hsize
  let n (x : Fin (M + 1)) : ℤ := (x : ℕ) - (a : ℕ)
  let m (x : Fin (M + 1)) : ℤ := ⌊(x : ℕ) * α⌋ - ⌊(a : ℕ) * α⌋
  let k (x : Fin (M + 1)) : ℤ := ⌊(x : ℕ) * β⌋ - ⌊(a : ℕ) * β⌋
  let gap (x : Fin (M + 1)) := (n x : ℝ) * α - m x
  have hbound (x y : Fin (M + 1)) : |(((x : ℕ) - (y : ℕ) : ℤ) : ℝ)| ≤ M := by
    have hxN : (x : ℕ) ≤ M := by have := x.isLt; omega
    have hyN : (y : ℕ) ≤ M := by have := y.isLt; omega
    have hx := (show ((x : ℕ) : ℝ) ≤ M by exact_mod_cast hxN)
    have hy := (show ((y : ℕ) : ℝ) ≤ M by exact_mod_cast hyN)
    push_cast
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (x : ℕ)],
      by linarith [Nat.cast_nonneg (α := ℝ) (y : ℕ)]⟩
  have hlift (x y : Fin (M + 1)) : |((⌊(x : ℕ) * α⌋ - ⌊(y : ℕ) * α⌋ : ℤ) : ℝ)| ≤ (M : ℝ) * |α| + 1 := by
    have he : ((⌊(x : ℕ) * α⌋ - ⌊(y : ℕ) * α⌋ : ℤ) : ℝ) =
        (((x : ℕ) - (y : ℕ) : ℤ) : ℝ) * α -
          (Int.fract ((x : ℕ) * α) - Int.fract ((y : ℕ) * α)) := by
      simp only [Int.fract]
      push_cast
      ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right (hbound x y) (abs_nonneg _))
    apply abs_le.mpr
    constructor <;> linarith [Int.fract_lt_one ((x : ℕ) * α), Int.fract_nonneg ((x : ℕ) * α),
      Int.fract_lt_one ((y : ℕ) * α), Int.fract_nonneg ((y : ℕ) * α)]
  have hfsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → η ≤ |gap x - gap y| := by
    intro x _ y _ hxy
    have hxy' : ((x : ℕ) : ℤ) - (y : ℕ) ≠ 0 := by
      intro h
      apply hxy
      have hZ : ((x : ℕ) : ℤ) = (y : ℕ) := sub_eq_zero.mp h
      exact Fin.ext (by exact_mod_cast hZ)
    have he : gap x - gap y = (((x : ℕ) - (y : ℕ) : ℤ) : ℝ) * α -
        ((⌊(x : ℕ) * α⌋ - ⌊(y : ℕ) * α⌋ : ℤ) : ℝ) := by
      dsimp [gap, n, m]
      push_cast
      ring
    rw [he]
    exact hsep _ _ hxy' (hbound x y) (hlift x y)
  have hex : ∃ x ∈ F, δ < |gap x| := by
    by_contra! hbad
    exact (not_lt_of_ge (hF.trans (separated_interval_card F gap hη hbad hfsep))) hcount
  obtain ⟨x, hx, hgap⟩ := hex
  obtain ⟨h₁, h₂⟩ := hphase x hx
  have hcap : |(n x : ℝ)| ≤ M := hbound x a
  exact ⟨n x, m x, k x, by exact_mod_cast hcap, hgap,
    by simpa only [n, m, Int.cast_sub, Int.cast_natCast] using h₁,
    by simpa only [n, k, Int.cast_sub, Int.cast_natCast] using h₂⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleSupport. -/
section



/-! Exact exceptional slab witnesses and their pullback to candidate indices. -/

namespace Erdos269Proof.DependentTriple

theorem singleton_clock_failure_in_slab {p : ℕ} (hp : p.Prime) {t d : ℝ} {K : ℤ}
    (ht : 0 ≤ t) (htd : 0 ≤ t + d) (hne : delta d (count {p}) t ≠ K) :
    ∃ k : ℤ, |(k : ℝ) * Real.log p - t| ≤ |d - (K : ℝ) * Real.log p| := by
  have hbad : ¬ noMultipleCrossing p t (t + d - (K : ℝ) * Real.log p) := by
    intro h
    exact hne (singleton_clock_shift_eq hp ht htd h)
  unfold noMultipleCrossing at hbad
  push Not at hbad
  obtain ⟨k, hk⟩ := hbad
  refine ⟨k, ?_⟩
  have hb := crossing_residual_bound hk
  rwa [show t + d - (K : ℝ) * Real.log p - t = d - (K : ℝ) * Real.log p by ring] at hb

theorem third_difference_support {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t d e g : ℝ} {B C Eₚ E_q : ℤ}
    (hposₚ : ∀ u ∈ ({0, e, g, g + e} : Finset ℝ), ∀ s : ℤ, min 0 B < s → s ≤ max 0 B →
      0 ≤ t + u + s * Real.log p ∧ 0 ≤ t + u + s * Real.log p + C * Real.log q)
    (hpos_q : ∀ u ∈ ({0, e, g, g + e} : Finset ℝ), ∀ s : ℤ, min 0 C < s → s ≤ max 0 C →
      0 ≤ t + u + s * Real.log q)
    (hne : delta g (delta e (delta d (count {p, q}))) t ≠ 0) :
    (∃ u ∈ ({0, e, g, g + e} : Finset ℝ), ∃ a b : ℕ,
      min (t + u + d) (t + u + B * Real.log p + C * Real.log q) ≤
          (a : ℝ) * Real.log p + (b : ℝ) * Real.log q ∧
      (a : ℝ) * Real.log p + (b : ℝ) * Real.log q < max (t + u + d) (t + u + B * Real.log p + C * Real.log q)) ∨
    (∃ u ∈ ({0, g} : Finset ℝ), ∃ s : ℤ, min 0 B < s ∧ s ≤ max 0 B ∧
      ∃ k : ℤ, |(k : ℝ) * Real.log q - (t + u + s * Real.log p)| ≤ |e - E_q * Real.log q|) ∨
    (∃ u ∈ ({0, g} : Finset ℝ), ∃ s : ℤ, min 0 C < s ∧ s ≤ max 0 C ∧
      ∃ k : ℤ, |(k : ℝ) * Real.log p - (t + u + s * Real.log q)| ≤ |e - Eₚ * Real.log p|) := by
  by_contra hbad
  apply hne
  refine pair_third_difference_zero hp hq hpq (Eₚ := Eₚ) (E_q := E_q) ?_ ?_ ?_ hposₚ hpos_q
  · intro u hu a b hcross
    exact hbad (Or.inl ⟨u, hu, a, b, hcross⟩)
  · intro u hu s hs hB k hcross
    apply hbad (Or.inr (Or.inl ⟨u, hu, s, hs, hB, k, ?_⟩))
    have hb := crossing_residual_bound hcross
    rwa [show t + u + (s : ℝ) * Real.log p + e - (E_q : ℝ) * Real.log q -
      (t + u + (s : ℝ) * Real.log p) = e - (E_q : ℝ) * Real.log q by ring] at hb
  · intro u hu s hs hC k hcross
    apply hbad (Or.inr (Or.inr ⟨u, hu, s, hs, hC, k, ?_⟩))
    have hb := crossing_residual_bound hcross
    rwa [show t + u + (s : ℝ) * Real.log q + e - (Eₚ : ℝ) * Real.log p -
      (t + u + (s : ℝ) * Real.log q) = e - (Eₚ : ℝ) * Real.log p by ring] at hb

theorem projection_support_card_le {X Z : Type*} [DecidableEq X]
    (F : Finset X) (points : Finset Z) (index : Z → X)
    (hwitness : ∀ n ∈ F, ∃ z ∈ points, index z = n) : F.card ≤ points.card := by
  have hsub : F ⊆ points.image index := by
    intro n hn
    exact Finset.mem_image.mpr (hwitness n hn)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem reference_fiber_card {F : Finset ℤ} {n : ℤ → ℤ} {l₀ l : ℝ} (hl₀ : 0 < l₀)
    {δ : ℝ} (hphase : ∀ i ∈ F, |(i : ℝ) * l₀ - (n i : ℝ) * l| ≤ δ) (a : ℤ) :
    (F.filter (fun i => n i = a)).card ≤ ⌈2 * δ / l₀⌉₊ + 1 := by
  let G := F.filter (fun i => n i = a)
  let gap (i : ℤ) := (i : ℝ) * l₀ - (a : ℝ) * l
  apply separated_interval_card G gap hl₀
  · intro i hi
    obtain ⟨hm, hna⟩ := Finset.mem_filter.mp hi
    simpa only [gap, hna] using hphase i hm
  · intro i _ j _ hne
    have hZ : (1 : ℤ) ≤ |i - j| := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
      · rw [abs_of_neg hneg]; omega
      · exact (show (1 : ℤ) ≤ i-j by omega).trans (le_abs_self _)
    have hR : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by exact_mod_cast hZ
    have he : gap i - gap j = ((i : ℝ) - (j : ℝ)) * l₀ := by dsimp [gap]; ring
    rw [he, abs_mul, abs_of_pos hl₀]
    exact le_mul_of_one_le_left hl₀.le hR

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleDeletion. -/
section



/-! Uniform deletion bounds for projected slab exceptions and the perturbed cubic rotation. -/

namespace Erdos269Proof.DependentTriple

theorem pullback_bad_indices_card {F bad : Finset ℤ} {n : ℤ → ℤ} {l₀ l δ : ℝ}
    (hl₀ : 0 < l₀) (hphase : ∀ i ∈ F, |(i : ℝ) * l₀ - (n i : ℝ) * l| ≤ δ) :
    (F.filter (fun i => n i ∈ bad)).card ≤ bad.card * (⌈2 * δ / l₀⌉₊ + 1) := by
  let G := F.filter (fun i => n i ∈ bad)
  have hG : G.card = ∑ a ∈ bad, (G.filter (fun i => n i = a)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [hG]
  calc
    _ ≤ ∑ _ ∈ bad, (⌈2 * δ / l₀⌉₊ + 1) := by
      apply Finset.sum_le_sum
      intro a _
      have hsub : G.filter (fun i => n i = a) ⊆ F.filter (fun i => n i = a) := by
        intro i hi
        obtain ⟨hG', he⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hG').1, he⟩
      exact (Finset.card_le_card hsub).trans (reference_fiber_card hl₀ hphase a)
    _ = _ := by simp

theorem displacement_within_division_block {L n n' : ℕ} (hL : 0 < L) (hblock : n / L = n' / L) :
    |(((n : ℤ) - (n' : ℤ) : ℤ) : ℝ)| ≤ L := by
  have hn := Nat.mod_add_div n L
  have hn' := Nat.mod_add_div n' L
  rw [hblock] at hn
  have hr := Nat.mod_lt n hL
  have hr' := Nat.mod_lt n' hL
  have hZ : |(n : ℤ) - (n' : ℤ)| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  exact_mod_cast hZ

theorem perturbed_cubic_deletion_card (F : Finset ℕ) {N L : ℕ} (hL : 0 < L)
    (hF : F ⊆ Finset.range N) (m : ℕ → ℤ) {α α' ξ A B τ scale : ℝ} (hscale : scale ≠ 0)
    (hsep : ∀ n n' : ℕ, n ∈ F → n' ∈ F → n / L = n' / L → n ≠ n' →
      A ≤ |(((n : ℤ) - (n' : ℤ) : ℤ) : ℝ) * α - ((m n - m n' : ℤ) : ℝ)|)
    (hperturb : (L : ℝ) * |α - α'| ≤ B) (hgap : 2 * (τ / |scale|) + B < A) :
    (F.filter (fun (n : ℕ) => |scale * ((n : ℝ) * α' - m n - ξ)| ≤ τ)).card ≤ N / L + 1 := by
  classical
  let G := F.filter (fun (n : ℕ) => |scale * ((n : ℝ) * α' - m n - ξ)| ≤ τ)
  apply bad_value_indices_le_blocks G (fun _ hn => hF (Finset.mem_filter.mp hn).1)
  intro n hn n' hn' hblock
  obtain ⟨hnF, hbn⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnF', hbn'⟩ := Finset.mem_filter.mp hn'
  have hnormalize (v : ℝ) (h : |scale * v| ≤ τ) : |v| ≤ τ / |scale| := by
    rw [abs_mul, mul_comm |scale|] at h
    exact (le_div_iff₀ (abs_pos.mpr hscale)).mpr h
  have hp : |(((n : ℤ) - (n' : ℤ) : ℤ) : ℝ) * (α - α')| ≤ B := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (displacement_within_division_block hL hblock) (abs_nonneg _)).trans hperturb
  have hne (h : (n : ℤ) ≠ n') : n ≠ n' := fun h' => h (by exact_mod_cast h')
  have hv := bad_value_unique_of_block_separation (fun hh => hsep n n' hnF hnF' hblock (hne hh)) hp
    (by push_cast; exact hnormalize _ hbn) (by push_cast; exact hnormalize _ hbn') hgap
  exact_mod_cast hv

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleDigitSelection. -/
section



/-! One surviving base has zero fourth differences at all its actual clock labels. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

def shortTelescopePositions (u : ℤ) : Finset ℤ := Finset.Icc (min 0 u + 1) (max 0 u)

theorem shortTelescopePositions_card (u : ℤ) : (shortTelescopePositions u).card = u.natAbs := by
  rw [shortTelescopePositions, Int.card_Icc]
  by_cases hu : 0 ≤ u
  · rw [min_eq_left hu, max_eq_right hu]
    omega
  · have hu' := le_of_lt (lt_of_not_ge hu)
    rw [min_eq_right hu', max_eq_left hu']
    omega

theorem shifted_bad_fibers_card {F bad : Finset ℤ} {center : ℤ → ℤ} {l₀ l δ : ℝ}
    (hl₀ : 0 < l₀) (hphase : ∀ i ∈ F, |(i : ℝ) * l₀ - (center i : ℝ) * l| ≤ δ) (k : ℤ) :
    (F.filter (fun i => center i + k ∈ bad)).card ≤ bad.card * (⌈2 * δ / l₀⌉₊ + 1) := by
  let translated := bad.image (fun x => x - k)
  have hcard : translated.card = bad.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have heq : F.filter (fun i => center i + k ∈ bad) = F.filter (fun i => center i ∈ translated) := by
    ext n
    simp only [Finset.mem_filter, translated, Finset.mem_image]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      exact ⟨center n + k, h, by omega⟩
    · rintro ⟨z, hz, hz'⟩
      rwa [show center n + k = z by omega]
  rw [heq, ← hcard]
  exact pullback_bad_indices_card hl₀ hphase

theorem exists_zero_digit_base {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (F polynomialBad : Finset ℤ) (labels : Finset (P × ℤ))
    (center : ℤ → P → ℤ) (u g e d : P → ℤ) (bad : P → Finset ℤ)
    {l₀ δ : ℝ} (hl₀ : 0 < l₀)
    (hphase : ∀ n ∈ F, ∀ p : P, |(n : ℝ) * l₀ - (center n p : ℝ) * Real.log (p : ℕ)| ≤ δ)
    (hbad : ∀ n ∈ F, ∀ a ∈ labels, ∀ s ∈ shortTelescopePositions (u a.1),
      let l := Real.log (a.1 : ℕ)
      let index := center n a.1 + a.2 + s
      delta ((g a.1 : ℝ) * l) (delta ((e a.1 : ℝ) * l)
        (delta ((d a.1 : ℝ) * l) (count (P.erase (a.1 : ℕ))))) ((index : ℝ) * l) ≠ 0 →
        index ∈ bad a.1)
    (hsize : polynomialBad.card + (∑ a ∈ labels,
      (u a.1).natAbs * ((bad a.1).card * (⌈2 * δ / l₀⌉₊ + 1))) < F.card) :
    ∃ n ∈ F, n ∉ polynomialBad ∧ ∀ a ∈ labels,
      let l := Real.log (a.1 : ℕ)
      delta ((u a.1 : ℝ) * l) (delta ((g a.1 : ℝ) * l)
        (delta ((e a.1 : ℝ) * l) (delta ((d a.1 : ℝ) * l) (count P))))
        (((center n a.1 + a.2 : ℤ) : ℝ) * l) = 0 := by
  let forPosition (a : P × ℤ) (s : ℤ) := F.filter (fun n => center n a.1 + a.2 + s ∈ bad a.1)
  let forLabel (a : P × ℤ) := (shortTelescopePositions (u a.1)).biUnion (forPosition a)
  let excluded := polynomialBad ∪ labels.biUnion forLabel
  have hF (a : P × ℤ) (s : ℤ) : (forPosition a s).card ≤ (bad a.1).card * (⌈2 * δ / l₀⌉₊ + 1) := by
    have h := shifted_bad_fibers_card (F := F) (bad := bad a.1) (center := fun n => center n a.1)
      hl₀ (fun n hn => hphase n hn a.1) (a.2 + s)
    simpa only [forPosition, add_assoc] using h
  have hL (a : P × ℤ) : (forLabel a).card ≤
      (u a.1).natAbs * ((bad a.1).card * (⌈2 * δ / l₀⌉₊ + 1)) := by
    calc
      _ ≤ ∑ s ∈ shortTelescopePositions (u a.1), (forPosition a s).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ shortTelescopePositions (u a.1), (bad a.1).card * (⌈2 * δ / l₀⌉₊ + 1) :=
        Finset.sum_le_sum (fun s _ => hF a s)
      _ = _ := by simp [shortTelescopePositions_card]
  have htotal : excluded.card < F.card := calc
    _ ≤ polynomialBad.card + ∑ a ∈ labels, (forLabel a).card :=
      (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum (fun a _ => hL a)) _
    _ < _ := hsize
  obtain ⟨n, hnF, hnX⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨n, hnF, fun h => hnX (Finset.mem_union_left _ h), ?_⟩
  intro a ha
  apply fourth_difference_zero_of_own_steps hP a.1
  intro s hs₀ hs₁
  have hs : s ∈ shortTelescopePositions (u a.1) := Finset.mem_Icc.mpr ⟨by omega, hs₁⟩
  have letz : center n a.1 + a.2 + s ∉ bad a.1 := by
    intro h
    apply hnX
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hnF, h⟩⟩⟩)
  have htime : (((center n a.1 + a.2 : ℤ) : ℝ) * Real.log (a.1 : ℕ)) + s * Real.log (a.1 : ℕ) =
      ((center n a.1 + a.2 + s : ℤ) : ℝ) * Real.log (a.1 : ℕ) := by push_cast; ring
  rw [htime]
  exact not_ne_iff.mp (fun h => letz (hbad n hnF a ha s hs h))

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTriplePopulation. -/
section



/-! The logarithmic phase arc dominates the total finite deletion budget. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_residue_arc_population {α c ℓ M₀ M₁ K : ℝ} {κ : ℕ}
    (htype : RotationFiniteType α κ c) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    ∀ᶠ N : ℝ in atTop, ∀ M : ℕ, M₀ * N ≤ M → (M : ℝ) ≤ M₁ * N →
      ∀ len base : ℝ, 0 ≤ len → len ≤ 1 → ℓ / (Real.log N)^K ≤ len →
      ∀ D n₀ m₀ : ℤ, 0 < D →
      ∃ F : Finset ℕ, F ⊆ Finset.range M ∧ (M₀ * ℓ / 2) * N / (Real.log N)^K ≤ F.card ∧
        ∀ k ∈ F, ∃ h : ℤ,
          base ≤ ((n₀ + D * (k : ℤ) : ℤ) : ℝ) * α - ((m₀ + D * h : ℤ) : ℝ) ∧
          ((n₀ + D * (k : ℤ) : ℤ) : ℝ) * α - ((m₀ + D * h : ℤ) : ℝ) < base + (D : ℝ) * len := by
  let σ := rotationPowerSaving κ
  let C := (3 / c ^ (1 / (κ : ℝ)) + 1)
  have hC : 0 ≤ C := by have := htype.1; positivity
  have hσ : 0 < σ := (rotationPowerSaving_bounds hκ).1
  have hσ' : 0 ≤ 1 - σ := by linarith only [(rotationPowerSaving_bounds hκ).2]
  let A := C * (1 + M₁)^(1 - σ)
  have hA : 0 ≤ A := by positivity
  have hcmp := eventually_polylog_deletion_lt_population (A := A) (C := M₀ * ℓ / 2)
    (ν := σ) (p := 0) (q := K) hA (by positivity) hσ
  filter_upwards [eventually_gt_atTop (1 : ℝ), hcmp] with N hN hcmp
  intro M hM hM' len base hlen hlen' hwidth D n₀ m₀ hD
  obtain ⟨F, hF, hc, hphase⟩ := residue_candidates htype hκ hlen hlen' D n₀ m₀ hD M
  refine ⟨F, hF, ?_, hphase⟩
  have hnr : 0 < N := zero_lt_one.trans hN
  have hlog : 0 < Real.log N := Real.log_pos hN
  have hprod : (M₀ * ℓ) * N / (Real.log N)^K ≤ (M : ℝ) * len := calc
    _ = (M₀ * N) * (ℓ / (Real.log N)^K) := by ring
    _ ≤ _ := mul_le_mul hM hwidth (by positivity) (by positivity)
  have herr : C * (1 + (M : ℝ))^(1 - σ) ≤ A * N^(1 - σ) := calc
    _ ≤ C * ((1 + M₁) * N)^(1 - σ) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hσ') hC
      nlinarith only [hN, hM']
    _ = _ := by dsimp [A]; rw [Real.mul_rpow (by positivity : 0 ≤ 1 + M₁) hnr.le]; ring
  have hcmp' : A * N^(1 - σ) < (M₀ * ℓ / 2) * N / (Real.log N)^K := by
    simpa only [Real.rpow_zero, mul_one] using hcmp
  have hhalf : (M₀ * ℓ) * N / (Real.log N)^K = 2 * ((M₀ * ℓ / 2) * N / (Real.log N)^K) := by ring
  rw [hhalf] at hprod
  change (M : ℝ) * len - C * (1 + (M : ℝ))^(1 - σ) ≤ F.card at hc
  linarith only [hprod, herr, hcmp', hc]

theorem eventually_deletion_budget_smaller {A B c ν η K L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hν : 0 < ν) (hη : 0 < η) :
    ∀ᶠ N : ℝ in atTop, A * N^(1 - ν) * (Real.log N)^L + B * N^(1 - η) < c * N / (Real.log N)^K := by
  have h₁ := eventually_polylog_deletion_lt_population (A := A) (C := c/2) (ν := ν) (p := L) (q := K)
    hA (by positivity) hν
  have h₂ := eventually_polylog_deletion_lt_population (A := B) (C := c/2) (ν := η) (p := 0) (q := K)
    hB (by positivity) hη
  filter_upwards [h₁, h₂] with N h₁ h₂
  simp only [Real.rpow_zero, mul_one] at h₂
  calc
    _ < c / 2 * N / (Real.log N)^K + c / 2 * N / (Real.log N)^K := add_lt_add h₁ h₂
    _ = _ := by ring

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleCubicSchedule. -/
section




/-! A power-saving bound for the exceptional base indices of the grouped cubic. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem rotationFiniteType_signed_bound {α c : ℝ} {κ : ℕ} (htype : RotationFiniteType α κ c)
    {u v : ℤ} (hu : u ≠ 0) : c ≤ |(u : ℝ) * α - v| * |(u : ℝ)|^κ := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · let n := (-u).toNat
    have hn : 0 < n := by dsimp [n]; omega
    have he : (n : ℤ) = -u := Int.natCast_toNat_eq_self.mpr (by omega)
    have heR : (n : ℝ) = -(u : ℝ) := by exact_mod_cast he
    have h := htype.2 n hn (-v)
    have hA : |(u : ℝ)| = -(u : ℝ) := abs_of_neg (by exact_mod_cast hneg)
    have hform : |(n : ℝ) * α - ((-v : ℤ) : ℝ)| = |(u : ℝ) * α - v| := by
      rw [heR, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
    rwa [hform, heR, ← hA] at h
  · let n := u.toNat
    have hn : 0 < n := by dsimp [n]; omega
    have he : (n : ℤ) = u := Int.natCast_toNat_eq_self.mpr hpos.le
    have heR : (n : ℝ) = (u : ℝ) := by exact_mod_cast he
    simpa only [heR, abs_of_pos (show 0 < (u : ℝ) by exact_mod_cast hpos)] using htype.2 n hn v

theorem eventually_perturbed_cubic_deletion {α c σ b Cr Cp : ℝ} {κ : ℕ}
    (htype : RotationFiniteType α κ c) (hκ : 0 < κ) (hσ : 0 < σ)
    (hCr : 0 < Cr)
    (hsmall₁ : -σ/2 + 10*b < -σ/4)
    (hsmall₂ : -1 + 9*b + σ/(4*(κ : ℝ)) < -σ/4) :
    ∀ᶠ N : ℝ in atTop, ∀ M : ℕ, ∀ F : Finset ℕ, F ⊆ Finset.range M →
      ∀ m : ℕ → ℤ, ∀ α' ξ scale : ℝ, Cr * N^(2 - 10*b) ≤ |scale| →
      |α - α'| ≤ Cp * N^(-1 + 9*b) →
      ((F.filter (fun (n : ℕ) => |scale * ((n : ℝ) * α' - m n - ξ)| ≤ N^(2 - σ/2))).card : ℝ) ≤
        2 * (M : ℝ) / N^(σ/(4*(κ : ℝ))) + 1 := by
  have hc : 0 < c := htype.1
  have hκR : 0 < (κ : ℝ) := by exact_mod_cast hκ
  let δ := σ / (4 * (κ : ℝ))
  have hδ : 0 < δ := by positivity
  have hτ := eventually_const_mul_rpow_lt (A := 2 / Cr) (B := c/2) hsmall₁ (by positivity)
  have hα := eventually_const_mul_rpow_lt (A := Cp) (B := c/2) hsmall₂ (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hτ, hα] with N hN hτ hα
  intro M F hF m α' ξ scale hscale hperturb
  have hN₀ := zero_lt_one.trans hN
  let L := ⌊N^δ⌋₊
  let A := c * N^(-σ/4)
  let B := Cp * N^(-1 + 9*b + δ)
  let τ := N^(2 - σ/2)
  have hL : 0 < L := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hN.le hδ.le)
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast hL
  have hLR : (L : ℝ) ≤ N^δ := Nat.floor_le (by positivity)
  have hLR' : N^δ ≤ 2 * (L : ℝ) := by
    have h := Nat.lt_floor_add_one (N^δ)
    have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith only [h, hL₁]
  have hg : 0 < |scale| := (mul_pos hCr (Real.rpow_pos_of_pos hN₀ _)).trans_le hscale
  have hs : scale ≠ 0 := abs_pos.mp hg
  have hN4 : (N^δ)^κ = N^(σ/4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
    congr 1
    dsimp [δ]
    field_simp
  have hsep (n n' : ℕ) (hblock : n/L = n'/L) (hne : n ≠ n') :
      A ≤ |(((n : ℤ) - (n' : ℤ) : ℤ) : ℝ) * α - ((m n - m n' : ℤ) : ℝ)| := by
    have hne' : (n : ℤ) - (n' : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have h := rotationFiniteType_signed_bound htype (v := m n - m n') hne'
    have hU := (displacement_within_division_block hL hblock).trans hLR
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hU κ
    rw [hN4] at hpow
    have h' := h.trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hN₀ (σ/4))).mpr h'
    change c * N^(-σ/4) ≤ _
    rw [show -σ/4 = -(σ/4) by ring, Real.rpow_neg hN₀.le]
    simpa only [div_eq_mul_inv] using hh
  have hδperturb : (L : ℝ) * |α - α'| ≤ B := calc
    _ ≤ N^δ * (Cp * N^(-1 + 9*b)) := mul_le_mul hLR hperturb (abs_nonneg _) (by positivity)
    _ = _ := by
      dsimp [B]
      rw [Real.rpow_add hN₀ (-1 + 9*b) δ]
      ring
  have hτone : 2 * (τ / |scale|) < (c/2) * N^(-σ/4) := calc
    _ ≤ 2 * (τ / (Cr * N^(2 - 10*b))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hscale) (by norm_num)
    _ = (2 / Cr) * N^(-σ/2 + 10*b) := by
      have he : -σ/2 + 10*b = (2 - σ/2) - (2 - 10*b) := by ring
      dsimp [τ]
      rw [he, Real.rpow_sub hN₀ (2 - σ/2) (2 - 10*b)]
      ring
    _ < _ := hτ
  have hτgap : 2 * (τ / |scale|) + B < A := by
    have h := add_lt_add hτone hα
    change 2 * (τ / |scale|) + B < _ at h
    dsimp [A]
    linarith only [h]
  have hcard := perturbed_cubic_deletion_card F hL hF m (ξ := ξ) hs
    (fun n n' _ _ hblock hne => hsep n n' hblock hne) hδperturb hτgap
  have hcardR : ((F.filter (fun (n : ℕ) => |scale * ((n : ℝ) * α' - m n - ξ)| ≤ τ)).card : ℝ) ≤
      ((M / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  refine hcardR.trans (add_le_add ?_ le_rfl)
  have hdiv : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / L := by
    apply (le_div_iff₀ hL₀).mpr
    exact_mod_cast Nat.div_mul_le_self M L
  refine hdiv.trans ?_
  have hNδ : 0 < N^δ := Real.rpow_pos_of_pos hN₀ _
  apply (le_div_iff₀ hNδ).mpr
  calc
    _ ≤ ((M : ℝ) / L) * (2 * L) := mul_le_mul_of_nonneg_left hLR' (by positivity)
    _ = _ := by field_simp

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalPhase. -/
section




/-! The actual integer candidate clocks and their reversal arc. -/

namespace Erdos269Proof.DependentTriple

open Filter

noncomputable def residueRowIndex (α lower : ℝ) (D n₀ m₀ : ℤ) (j : ℕ) : ℤ :=
  m₀ + D * ⌊((n₀ : ℝ) * α - m₀ - lower) / (D : ℝ) + (j : ℝ) * α⌋

noncomputable def residueThirdIndex (α lower : ℝ) (a b D n₀ m₀ k₀ : ℤ) (j : ℕ) : ℤ :=
  k₀ - a * j - b * ⌊((n₀ : ℝ) * α - m₀ - lower) / (D : ℝ) + (j : ℝ) * α⌋

theorem residueThirdIndex_relation {a b D n₀ m₀ k₀ : ℤ}
    (h : -(a * n₀ + b * m₀) = D * k₀ + 1) (α lower : ℝ) (j : ℕ) :
    -(a * (n₀ + D * j) + b * residueRowIndex α lower D n₀ m₀ j) =
      D * residueThirdIndex α lower a b D n₀ m₀ k₀ j + 1 := by
  exact phase_residue_translation h (j : ℤ) _

theorem residue_candidate_lower {α lower : ℝ} {D : ℤ} (hD : 0 < D) (n₀ m₀ : ℤ) (j : ℕ) :
    lower ≤ ((n₀ + D * (j : ℤ) : ℤ) : ℝ) * α - residueRowIndex α lower D n₀ m₀ j := by
  have h := residue_phase_arc α lower D n₀ m₀ (j : ℤ) hD.ne'
  simp only [Int.cast_natCast] at h
  unfold residueRowIndex
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hD.le) (Int.fract_nonneg _))

theorem residue_candidate_arc_iff {α lower len : ℝ} {D : ℤ} (hD : 0 < D) (n₀ m₀ : ℤ) (j : ℕ) :
    ((n₀ + D * (j : ℤ) : ℤ) : ℝ) * α - residueRowIndex α lower D n₀ m₀ j < lower + (D : ℝ) * len ↔
    Int.fract (((n₀ : ℝ) * α - m₀ - lower) / (D : ℝ) + (j : ℝ) * α) < len := by
  have h := residue_phase_arc α lower D n₀ m₀ (j : ℤ) hD.ne'
  simp only [Int.cast_natCast] at h
  unfold residueRowIndex
  rw [h, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (by exact_mod_cast hD)]

theorem eventually_actual_residue_arc_population {α c ℓ M₀ M₁ K : ℝ} {κ : ℕ}
    (htype : RotationFiniteType α κ c) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    ∀ᶠ N : ℝ in atTop, ∀ M : ℕ, M₀ * N ≤ M → (M : ℝ) ≤ M₁ * N →
      ∀ len lower : ℝ, 0 ≤ len → len < 1 → ℓ / (Real.log N)^K ≤ len →
      ∀ D n₀ m₀ : ℤ, 0 < D →
      ∃ F : Finset ℕ, F ⊆ Finset.range M ∧ (M₀ * ℓ / 2) * N / (Real.log N)^K ≤ F.card ∧
        ∀ j ∈ F, lower ≤ ((n₀ + D * (j : ℤ) : ℤ) : ℝ) * α - residueRowIndex α lower D n₀ m₀ j ∧
          ((n₀ + D * (j : ℤ) : ℤ) : ℝ) * α - residueRowIndex α lower D n₀ m₀ j < lower + (D : ℝ) * len := by
  filter_upwards [eventually_residue_arc_population htype hκ hℓ hM₀ hM₁ (K := K)] with N hN
  intro M hM₀ hM₁ len lower hlen hlen' hwidth D n₀ m₀ hD
  obtain ⟨F, hF, hcard, hphase⟩ := hN M hM₀ hM₁ len lower hlen hlen'.le hwidth D n₀ m₀ hD
  refine ⟨F, hF, hcard, fun j hj => ⟨residue_candidate_lower hD n₀ m₀ j, ?_⟩⟩
  obtain ⟨z, hz₀, hz₁⟩ := hphase j hj
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let t := ((n₀ : ℝ) * α - m₀ - lower) / (D : ℝ) + (j : ℝ) * α
  have ht : (D : ℝ) * (t - z) = ((n₀ + D * (j : ℤ) : ℤ) : ℝ) * α -
      ((m₀ + D * z : ℤ) : ℝ) - lower := by
    dsimp [t]
    push_cast
    field_simp <;> ring
  have htz : (z : ℝ) ≤ t := sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [ht]; linarith only [hz₀]) hDR)
  have htz' : t < z + 1 := by
    have h := (mul_lt_mul_iff_of_pos_left hDR).mp (show (D : ℝ) * (t - z) < D * len by rw [ht]; linarith only [hz₁])
    linarith only [h, hlen']
  have hfloor : ⌊t⌋ = z := Int.floor_eq_iff.mpr ⟨htz, htz'⟩
  change ((n₀ + D * (j : ℤ) : ℤ) : ℝ) * α - ((m₀ + D * ⌊t⌋ : ℤ) : ℝ) < _
  rwa [hfloor]

theorem copied_target_gap_order {x u g e d w : ℝ}
    (hw : 0 < w) (hx : w/4 ≤ x) (hx' : x ≤ w/2)
    (hu : u ≤ -w) (hg : g ≤ -w) (hsmall : |e| + |d| < w/4) (i : FourCopies) :
    if i.1 = false ∧ i.2.1 = false then 0 < packetTime x u g e d i else packetTime x u g e d i < 0 := by
  have hmask (b : Bool) (t : ℝ) : |maskedShift b t| ≤ |t| := by cases b <;> simp [maskedShift]
  have hcap := ((abs_add_le (maskedShift i.2.2.1 e) (maskedShift i.2.2.2 d)).trans
    (add_le_add (hmask i.2.2.1 e) (hmask i.2.2.2 d))).trans_lt hsmall
  have hcap' := abs_lt.mp hcap
  rcases i with ⟨b₀, b₁, b₂, b₃⟩
  cases b₀ <;> cases b₁ <;> simp [packetTime, maskedShift] at * <;> linarith only [hw, hx, hx', hu, hg, hcap'.1, hcap'.2]

theorem exists_reversal_arc {l D w : ℝ} (hl : 0 < l) (hD : 0 < D) (hw : 0 < w)
    (hsmall : w < 4*l*D) (forward : Bool) :
    ∃ lower len : ℝ, len = w / (4*l*D) ∧ 0 < len ∧ len < 1 ∧
      ∀ phase ∈ Set.Ico lower (lower + D*len),
        w/4 ≤ (if forward then l*phase else -(l*phase)) ∧
        (if forward then l*phase else -(l*phase)) ≤ w/2 := by
  let len := w / (4*l*D)
  have hprod : 0 < 4*l*D := by positivity
  have hlen : 0 < len := div_pos hw hprod
  have hlen₁ : len < 1 := (div_lt_iff₀ hprod).mpr (by simpa only [one_mul] using hsmall)
  have hwidth : D*len = w / (4*l) := by
    dsimp [len]
    field_simp
  cases forward
  · refine ⟨-w/(2*l), len, rfl, hlen, hlen₁, ?_⟩
    intro phase hphase
    have hu : phase < -w/(2*l) + w/(4*l) := by simpa only [hwidth] using hphase.2
    have hlo := (div_le_iff₀ (by positivity : 0 < 2*l)).mp hphase.1
    have heq : -w / (2*l) + w/(4*l) = -w / (4*l) := by field_simp <;> ring
    rw [heq] at hu
    have hhi := (lt_div_iff₀ (by positivity : 0 < 4*l)).mp hu
    simp only [Bool.false_eq_true, ite_false]
    constructor <;> linarith only [hlo, hhi]
  · refine ⟨w/(4*l), len, rfl, hlen, hlen₁, ?_⟩
    intro phase hphase
    have hu : phase < w/(4*l) + w/(4*l) := by simpa only [hwidth] using hphase.2
    have hlo := (div_le_iff₀ (by positivity : 0 < 4*l)).mp hphase.1
    have heq : w/(4*l) + w/(4*l) = w / (2*l) := by field_simp <;> ring
    rw [heq] at hu
    have hhi := (lt_div_iff₀ (by positivity : 0 < 2*l)).mp hu
    simp only [ite_true]
    constructor <;> linarith only [hlo, hhi]

theorem packetTime_phase_bound (base u g e d phase : ℝ) (i : FourCopies) :
    |packetTime base u g e d i - phase| ≤ |base - phase| + |u| + |g| + |e| + |d| := by
  have hmask (b : Bool) (t : ℝ) : |maskedShift b t| ≤ |t| := by cases b <;> simp [maskedShift]
  have hsplit : packetTime base u g e d i - phase =
      base - phase + maskedShift i.1 u + maskedShift i.2.1 g +
        maskedShift i.2.2.1 e + maskedShift i.2.2.2 d := by unfold packetTime; ring
  rw [hsplit]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add
        ((abs_add_le ..).trans (add_le_add le_rfl (hmask i.1 u))) (hmask i.2.1 g)))
      (hmask i.2.2.1 e))) (hmask i.2.2.2 d))

theorem eventually_windowed_residue_progression {low high : ℝ} (hwindow : low < high) (D : ℤ) (hD : 0 < D) :
    ∃ M₀ M₁ : ℝ, 0 < M₀ ∧ 0 < M₁ ∧
      ∀ᶠ N : ℝ in atTop, ∀ n₀ : ℤ, ∃ j₀ : ℤ, ∃ M : ℕ,
        M₀*N ≤ (M : ℝ) ∧ (M : ℝ) ≤ M₁*N ∧
        ∀ j ∈ Finset.range M, low*N ≤ ((n₀ + D*j₀ + D*(j : ℤ) : ℤ) : ℝ) ∧
          ((n₀ + D*j₀ + D*(j : ℤ) : ℤ) : ℝ) ≤ high*N := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let M₁ := (high - low) / (2 * (D : ℝ))
  let M₀ := M₁ / 2
  have hM₁ : 0 < M₁ := div_pos (sub_pos.mpr hwindow) (by positivity)
  have hM₀ : 0 < M₀ := div_pos hM₁ (by norm_num)
  refine ⟨M₀, M₁, hM₀, hM₁, ?_⟩
  filter_upwards [eventually_ge_atTop (2/M₁ : ℝ)] with N hN
  intro n₀
  have hN₀ : 0 < N := (by positivity : 0 < 2/M₁).trans_le hN
  have hsize : 2 ≤ M₁*N := by simpa only [mul_comm] using (div_le_iff₀ hM₁).mp hN
  let x := (low*N - (n₀ : ℝ)) / (D : ℝ)
  let j₀ := ⌈x⌉
  let M := ⌊M₁*N⌋₊
  have hlow : low*N ≤ (n₀ : ℝ) + (D : ℝ)*(j₀ : ℝ) := by
    have hh := (div_le_iff₀ hDR).mp (Int.le_ceil x)
    linarith only [hh]
  have hhigh : (n₀ : ℝ) + (D : ℝ)*(j₀ : ℝ) < low*N + (D : ℝ) := by
    have hx : (j₀ : ℝ) - 1 < x := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one x)
    have hh := (lt_div_iff₀ hDR).mp hx
    linarith only [hh]
  have hM : (M : ℝ) ≤ M₁*N := Nat.floor_le (by positivity)
  have hM' : M₀*N ≤ (M : ℝ) := by
    have h := Nat.lt_floor_add_one (M₁*N)
    dsimp [M₀]
    linarith only [h, hsize]
  refine ⟨j₀, M, hM', hM, ?_⟩
  intro j hj
  have hjM : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hj).le
  have hjD := mul_le_mul_of_nonneg_left (hjM.trans hM) hDR.le
  have hDN := mul_le_mul_of_nonneg_left hsize hDR.le
  have hl : (D : ℝ) * (M₁*N) = (high-low)/2*N := by
    dsimp [M₁]
    field_simp
  rw [hl] at hjD
  have hDN' : (D : ℝ) ≤ (high-low)/2*N := by
    rw [← hl]
    linarith only [hDN, hDR]
  push_cast
  exact ⟨by linarith only [hlow, show 0 ≤ (D : ℝ)*(j : ℝ) by positivity],
    by linarith only [hhigh, hjD, hDN']⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalClocks. -/
section



/-! A single affine clock identity governs the third row in both reciprocal cases. -/

namespace Erdos269Proof.DependentTriple

theorem reciprocal_clock_affine_time {a b D v n m k : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (hD : D ≠ 0)
    (hrel : (a : ℝ)/l₁ + (b : ℝ)/l₂ + (D : ℝ)/l₃ = 0)
    (hindex : a*n + b*m + D*k = -v) :
    let θ := -(a : ℝ)*l₃/((D : ℝ)*l₁)
    (k : ℝ)*l₃ = θ * ((n : ℝ)*l₁) + (1-θ) * ((m : ℝ)*l₂) - (v : ℝ)*l₃/(D : ℝ) := by
  intro θ
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hθ : 1-θ = -(b : ℝ)*l₃/((D : ℝ)*l₂) := by
    dsimp [θ]
    field_simp at hrel ⊢
    linear_combination hrel
  have hz : (a : ℝ)*n + (b : ℝ)*m + (D : ℝ)*k = -(v : ℝ) := by exact_mod_cast hindex
  have hA : θ * ((n : ℝ)*l₁) = -(a : ℝ)*(n : ℝ)*l₃/(D : ℝ) := by
    dsimp [θ]
    field_simp <;> ring
  have hB : (1-θ) * ((m : ℝ)*l₂) = -(b : ℝ)*(m : ℝ)*l₃/(D : ℝ) := by
    rw [hθ]
    field_simp <;> ring
  rw [hA, hB]
  field_simp
  linear_combination hz

theorem reciprocal_clock_center_phase {a b D v n m k : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h₃ : l₃ ≠ 0) (hD : D ≠ 0)
    (hrel : (a : ℝ)/l₁ + (b : ℝ)/l₂ + (D : ℝ)/l₃ = 0)
    (hindex : a*n + b*m + D*k = -v) :
    let θ := -(a : ℝ)*l₃/((D : ℝ)*l₁)
    |(k : ℝ)*l₃ - (n : ℝ)*l₁ - ((-(v : ℝ))/(D : ℝ))*l₃| =
      |1-θ| * |(m : ℝ)*l₂ - (n : ℝ)*l₁| := by
  intro θ
  have h := reciprocal_clock_affine_time h₁ h₂ h₃ hD hrel hindex
  change (k : ℝ)*l₃ = θ*((n : ℝ)*l₁) + (1-θ)*((m : ℝ)*l₂) - (v : ℝ)*l₃/(D : ℝ) at h
  rw [h, ← abs_mul]
  congr 1
  ring

theorem reciprocal_clock_middle {l₁ l₂ l₃ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃)
    (hrel : 1/l₁ + 1/l₂ = 1/l₃) :
    let θ := l₃/l₁
    0 < θ ∧ θ < 1 := by
  intro θ
  have hθ : 0 < θ := div_pos h₃ h₁
  have hsum : θ + l₃/l₂ = 1 := by
    dsimp [θ]
    field_simp at hrel ⊢
    linear_combination hrel
  exact ⟨hθ, by linarith only [hsum, div_pos h₃ h₂]⟩

theorem copied_focal_target_order {n m u₁ u₂ g₁ g₂ e₁ e₂ d₁ d₂ : ℤ} {l₁ l₂ w : ℝ} (hw : 0 < w)
    (hx : w/4 ≤ (n : ℝ)*l₁ - (m : ℝ)*l₂) (hx' : (n : ℝ)*l₁ - (m : ℝ)*l₂ ≤ w/2)
    (hu : (u₁ : ℝ)*l₁ - (u₂ : ℝ)*l₂ ≤ -w) (hg : (g₁ : ℝ)*l₁ - (g₂ : ℝ)*l₂ ≤ -w)
    (hsmall : |(e₁ : ℝ)*l₁ - (e₂ : ℝ)*l₂| + |(d₁ : ℝ)*l₁ - (d₂ : ℝ)*l₂| < w/4) (i : FourCopies) :
    let x := (copyClock n u₁ g₁ e₁ d₁ i : ℝ)*l₁
    let y := (copyClock m u₂ g₂ e₂ d₂ i : ℝ)*l₂
    if i.1 = false ∧ i.2.1 = false then y < x else x < y := by
  intro x y
  have h := copied_target_gap_order hw hx hx' hu hg hsmall i
  have hg : x - y = packetTime ((n : ℝ)*l₁ - (m : ℝ)*l₂) ((u₁ : ℝ)*l₁ - (u₂ : ℝ)*l₂)
      ((g₁ : ℝ)*l₁ - (g₂ : ℝ)*l₂) ((e₁ : ℝ)*l₁ - (e₂ : ℝ)*l₂) ((d₁ : ℝ)*l₁ - (d₂ : ℝ)*l₂) i := by
    dsimp [x, y]
    rw [copyClock_time, copyClock_time, packetTime_sub]
  rw [← hg] at h
  simpa only [sub_pos, sub_neg] using h

theorem copied_focal_target_spread {n m u₁ u₂ g₁ g₂ e₁ e₂ d₁ d₂ : ℤ} {l₁ l₂ : ℝ} (i : FourCopies) :
    |(copyClock n u₁ g₁ e₁ d₁ i : ℝ)*l₁ - (copyClock m u₂ g₂ e₂ d₂ i : ℝ)*l₂| ≤
      |(n : ℝ)*l₁ - (m : ℝ)*l₂| + |(u₁ : ℝ)*l₁ - (u₂ : ℝ)*l₂| + |(g₁ : ℝ)*l₁ - (g₂ : ℝ)*l₂| +
      |(e₁ : ℝ)*l₁ - (e₂ : ℝ)*l₂| + |(d₁ : ℝ)*l₁ - (d₂ : ℝ)*l₂| := by
  rw [copyClock_time, copyClock_time, packetTime_sub]
  simpa only [sub_zero] using packetTime_phase_bound ((n : ℝ)*l₁ - (m : ℝ)*l₂)
    ((u₁ : ℝ)*l₁ - (u₂ : ℝ)*l₂) ((g₁ : ℝ)*l₁ - (g₂ : ℝ)*l₂)
    ((e₁ : ℝ)*l₁ - (e₂ : ℝ)*l₂) ((d₁ : ℝ)*l₁ - (d₂ : ℝ)*l₂) 0 i

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalCandidates. -/
section


/-! The candidate progression has the required size, absolute time window and exact third coordinate. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem exists_oriented_focal_arc {l D w L A K : ℝ} {ε : ℤ}
    (hl : 0 < l) (hD : 0 < D) (hL : 0 < L) (hε : |ε| = 1) (hw : 0 < w) (hw' : w < 4*l*D)
    (hgap : A*L^(-K) ≤ w) :
    ∃ forward : Bool, ∃ lower len : ℝ,
      0 < len ∧ len < 1 ∧ (A/(4*l*D))/L^K ≤ len ∧
      (∀ x y : ℝ, (if forward then x-y else y-x) = (ε : ℝ)*(x-y)) ∧
      (∀ phase ∈ Set.Ico lower (lower+D*len), w/4 ≤ (ε : ℝ)*(l*phase) ∧ (ε : ℝ)*(l*phase) ≤ w/2) := by
  have hsplit : ε = 1 ∨ ε = -1 := by
    rcases le_or_gt 0 ε with h | h
    · exact Or.inl (by simpa only [abs_of_nonneg h] using hε)
    · exact Or.inr (by rw [abs_of_neg h] at hε; omega)
  let forward := decide (ε = 1)
  have horient (x y : ℝ) : (if forward then x-y else y-x) = (ε : ℝ)*(x-y) := by
    rcases hsplit with rfl | rfl <;> norm_num [forward] <;> ring
  obtain ⟨lower,len,hlen,hpos,hunit,harc⟩ := exists_reversal_arc hl hD hw hw' forward
  have hwidth : (A/(4*l*D))/L^K ≤ len := calc
    _ = (A*L^(-K))/(4*l*D) := by rw [Real.rpow_neg hL.le]; ring
    _ ≤ w/(4*l*D) := div_le_div_of_nonneg_right hgap (by positivity)
    _ = _ := hlen.symm
  refine ⟨forward,lower,len,hpos,hunit,hwidth,horient,?_⟩
  intro phase hp
  have h := horient (l*phase) 0
  simp only [sub_zero,zero_sub] at h
  rw [← h]
  exact harc phase hp

def residueReferenceIndex (D n₀ : ℤ) (hD : D ≠ 0) : ℕ ↪ ℤ where
  toFun j := n₀ + D*(j : ℤ)
  inj' := by
    intro i j h
    exact_mod_cast (mul_left_cancel₀ hD (add_left_cancel h) : (i : ℤ) = (j : ℤ))

theorem residueThirdIndex_exact {a b D v n₀ m₀ k₀ : ℤ}
    (h : -(a*n₀ + b*m₀) = D*k₀ + v) (α lower : ℝ) (j : ℕ) :
    a*(n₀ + D*(j : ℤ)) + b*residueRowIndex α lower D n₀ m₀ j +
      D*residueThirdIndex α lower a b D n₀ m₀ k₀ j = -v := by
  unfold residueRowIndex residueThirdIndex
  linear_combination -h

theorem eventually_joint_residue_candidates {α c ℓ K low high : ℝ} {κ : ℕ}
    (htype : RotationFiniteType α κ c) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hwindow : low < high)
    {a b D v n₀ m₀ k₀ : ℤ} (hD : 0 < D) (hresidue : -(a*n₀+b*m₀) = D*k₀ + v) :
    ∃ C M₁ : ℝ, 0 < C ∧ 0 < M₁ ∧
      ∀ᶠ N : ℝ in atTop, ∀ lower len : ℝ, 0 ≤ len → len < 1 → ℓ/(Real.log N)^K ≤ len →
      ∃ M : ℕ, ∃ n₁ k₁ : ℤ, ∃ F : Finset ℕ,
        (M : ℝ) ≤ M₁*N ∧ F ⊆ Finset.range M ∧ C*N/(Real.log N)^K ≤ F.card ∧
        ∀ j ∈ F,
          let n := residueReferenceIndex D n₁ hD.ne' j
          let m := residueRowIndex α lower D n₁ m₀ j
          let k := residueThirdIndex α lower a b D n₁ m₀ k₁ j
          low*N ≤ (n : ℝ) ∧ (n : ℝ) ≤ high*N ∧
          (n : ℝ)*α - (m : ℝ) ∈ Set.Ico lower (lower + (D : ℝ)*len) ∧
          a*n+b*m+D*k = -v := by
  obtain ⟨M₀, M₁, hM₀, hM₁, hwindow⟩ := eventually_windowed_residue_progression hwindow D hD
  refine ⟨M₀*ℓ/2, M₁, by positivity, hM₁, ?_⟩
  have hpopulation := eventually_actual_residue_arc_population htype hκ hℓ hM₀ hM₁ (K := K)
  filter_upwards [hwindow, hpopulation] with N hwindow hpopulation
  intro lower len hlen hlen₁ hlen₀
  obtain ⟨j₀, M, hM₀, hM₁, hwindow⟩ := hwindow n₀
  let n₁ := n₀+D*j₀
  let k₁ := k₀-a*j₀
  have hresidue' : -(a*n₁+b*m₀) = D*k₁+v := by
    dsimp [n₁,k₁]
    linear_combination hresidue
  obtain ⟨F, hF, hpop, hphase⟩ := hpopulation M hM₀ hM₁ len lower hlen hlen₁ hlen₀ D n₁ m₀ hD
  refine ⟨M, n₁, k₁, F, hM₁, hF, hpop, ?_⟩
  intro j hj
  have htime := hwindow j (hF hj)
  exact ⟨htime.1, htime.2, hphase j hj, residueThirdIndex_exact hresidue' α lower j⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalBudget. -/
section



/-! The fixed logarithmic roster and the short own-axis telescope fit the common deletion budget. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_focal_roster_budget (P : Finset ℕ) {J U₀ L₀ ν η A C E : ℝ}
    (hJ : 0 < J) (hU₀ : 0 ≤ U₀) (hν : 0 < ν) (hη : 0 < η) (hA : 0 ≤ A) (hC : 0 < C) (U : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ F polynomialBad : Finset ℤ, ∀ u : P → ℤ, ∀ bad : P → Finset ℤ,
      C * N / (Real.log N)^E ≤ F.card →
      (polynomialBad.card : ℝ) ≤ A * N^(1-η) →
      (∀ p, ((u p).natAbs : ℝ) ≤ U₀ * (Real.log N)^L₀) →
      (∀ p, ((bad p).card : ℝ) ≤ 8 * N^(1-ν)) →
      ∀ {H : ℕ}, H ≤ ⌈J * Real.log N⌉₊ →
      polynomialBad.card + ∑ x ∈ clockOffsetRoster P H, (u x.1).natAbs * ((bad x.1).card * U) < F.card := by
  let M := (P.card : ℝ) * (2*J + 3)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let B := M * U₀ * 8 * (U : ℝ)
  have hB : 0 ≤ B := by positivity
  have hlarge := eventually_deletion_budget_smaller (A := B) (B := A) (K := E) (L := L₀+1) hB hA hC hν hη
  have hNlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hlarge, hNlog, eventually_ge_atTop (1 : ℝ)] with N hlarge hL hN
  intro F polynomialBad u bad hpop hpoly hu hb H hH
  let L := Real.log N
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hH_R : (H : ℝ) ≤ J * L + 1 := (by exact_mod_cast hH : (H : ℝ) ≤ (⌈J * Real.log N⌉₊ : ℝ)).trans
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ J * L)).le
  have hroster : ((clockOffsetRoster P H).card : ℝ) ≤ M * L := by
    rw [clockOffsetRoster_card]
    push_cast
    have hh : 2*(H : ℝ)+1 ≤ (2*J+3)*L := by nlinarith only [hH_R, hL]
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg P.card)).trans_eq (by dsimp [M]; ring)
  let v := U₀ * L^L₀ * ((8 * N^(1-ν)) * (U : ℝ))
  have hv : 0 ≤ v := by positivity
  have hsum : (∑ x ∈ clockOffsetRoster P H, ((u x.1).natAbs : ℝ) * (((bad x.1).card : ℝ) * (U : ℝ))) ≤
      B * N^(1-ν) * L^(L₀+1) := calc
    _ ≤ ∑ _ ∈ clockOffsetRoster P H, v := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul (hu x.1) (mul_le_mul_of_nonneg_right (hb x.1) (Nat.cast_nonneg _))
        (by positivity) (by positivity)
    _ = ((clockOffsetRoster P H).card : ℝ) * v := by simp
    _ ≤ (M * L) * v := mul_le_mul_of_nonneg_right hroster hv
    _ = _ := by
      rw [Real.rpow_add hL₀, Real.rpow_one]
      dsimp [B, v]
      ring
  have hcast : (polynomialBad.card : ℝ) + (∑ x ∈ clockOffsetRoster P H,
      ((u x.1).natAbs : ℝ) * (((bad x.1).card : ℝ) * (U : ℝ))) < F.card :=
    ((add_le_add hpoly hsum).trans_lt (by linarith only [hlarge])).trans_le hpop
  exact_mod_cast hcast

end Erdos269Proof.DependentTriple

end
