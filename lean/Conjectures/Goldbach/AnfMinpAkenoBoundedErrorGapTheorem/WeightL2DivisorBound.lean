import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.ChernoffSimplex

open Finset BigOperators TZPS MaynardExpCluster

namespace AkenoGap

/-!
Elementary polylogarithmic divisor-moment bound `∑_{n ≤ N} τ(n)^r ≤ N (log N + 2)^(2^r)`
and the resulting `L^2` bound on the signed Maynard weight `wSigned`.
-/

/-- Prime-only Chebyshev weight `θ(n) = log n` if `n` is prime, else `0`. -/
noncomputable def thetaPrime (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

lemma thetaPrime_nonneg (n : ℕ) : 0 ≤ thetaPrime n := by
  unfold thetaPrime; split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

lemma thetaPrime_le_log {n : ℕ} : thetaPrime n ≤ Real.log (n : ℝ) := by
  unfold thetaPrime; split_ifs with h
  · exact le_rfl
  · exact Real.log_natCast_nonneg n

/-- Raw Maynard sieve weight parameterized by tuple size `K` and shift tuple `h`. -/
noncomputable def wRawOf (K : ℕ) (h : Fin K → ℕ) (D R m : ℕ) : ℝ :=
  if m % TZPS.primorial D ∈ VSet D then
    (∑ d ∈ SqfTupleBox K R (TZPS.primorial D),
      if ∀ i : Fin K, d i ∣ m + h i then lambdaOfY K R (TZPS.primorial D) (yMaynard (TZPS.primorial D) akenoB akenoTau R) d else 0) ^ 2
  else 0

/-- Signed Maynard weight parameterized by `(K, h)`. -/
noncomputable def wSignedOf (K : ℕ) (h : Fin K → ℕ) (D R M m : ℕ) : ℝ :=
  wRawOf K h D R m * ((∑ j : Fin K, thetaPrime (m + h j)) - Real.log (3 * (M : ℝ)))

/-- Raw Maynard sieve weight supported on `m % W ∈ VSet D`. -/
noncomputable def wRaw (D R m : ℕ) : ℝ :=
  wRawOf akenoK akenoH D R m

/-- Signed Maynard weight: `wRaw(m) * (∑_j θ(m + h_j) - log(3M))`. -/
noncomputable def wSigned (D R M m : ℕ) : ℝ :=
  wSignedOf akenoK akenoH D R M m

lemma wRawOf_nonneg (K : ℕ) (h : Fin K → ℕ) (D R m : ℕ) : 0 ≤ wRawOf K h D R m := by
  unfold wRawOf; split_ifs; exact sq_nonneg _; exact le_rfl

lemma wRaw_nonneg (D R m : ℕ) : 0 ≤ wRaw D R m :=
  wRawOf_nonneg akenoK akenoH D R m

private lemma two_primes_of_wSignedOf_pos {K : ℕ} (h : Fin K → ℕ)
    (h_strict : StrictMono h) (h_le : ∀ i : Fin K, h i ≤ akenoHConst)
    {D R M m : ℕ} (hM : akenoHConst ≤ M) (hm : m ∈ Finset.Icc M (2 * M))
    (hnotle : ¬ wSignedOf K h D R M m ≤ 0) :
    ∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p < p' ∧ m ≤ p ∧ p' ≤ m + akenoHConst := by
  have hpos : 0 < wSignedOf K h D R M m := not_le.mp hnotle
  have hmI := mem_Icc.mp hm
  have hMpos : 0 < M := by unfold akenoHConst at hM; omega
  have hw_pos : 0 < wRawOf K h D R m := by
    by_contra hle; push Not at hle
    have hw0 : wRawOf K h D R m = 0 := le_antisymm hle (wRawOf_nonneg K h D R m)
    unfold wSignedOf at hpos; rw [hw0, zero_mul] at hpos; linarith
  have hsum_gt : Real.log (3 * (M : ℝ)) < ∑ j : Fin K, thetaPrime (m + h j) := by
    unfold wSignedOf at hpos
    have h1 := pos_of_mul_pos_right hpos hw_pos.le
    linarith
  set P := (Finset.univ : Finset (Fin K)).filter (fun j => (m + h j).Prime)
  have hP_card : 2 ≤ P.card := by
    by_contra hlt; push Not at hlt
    have hsum_le : (∑ j : Fin K, thetaPrime (m + h j)) ≤ (P.card : ℝ) * Real.log (3 * (M : ℝ)) := by
      have hfilt : (∑ j : Fin K, thetaPrime (m + h j)) = ∑ j ∈ P, thetaPrime (m + h j) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnj => ?_
        have hnp : ¬ (m + h j).Prime := fun hp => hnj (mem_filter.mpr ⟨mem_univ j, hp⟩)
        simp [thetaPrime, hnp]
      rw [hfilt]
      calc ∑ j ∈ P, thetaPrime (m + h j)
          ≤ ∑ _j ∈ P, Real.log (3 * (M : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => thetaPrime_le_log.trans ?_
            have hle : m + h j ≤ 3 * M := by have := h_le j; omega
            exact Real.log_le_log (by exact_mod_cast (show 0 < m + h j by omega)) (by exact_mod_cast hle)
        _ = (P.card : ℝ) * Real.log (3 * (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hP1 : (P.card : ℝ) ≤ 1 := by exact_mod_cast (show P.card ≤ 1 by omega)
    have hlog_nn : 0 ≤ Real.log (3 * (M : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * M by omega))
    nlinarith
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨m + h i, m + h j, (mem_filter.mp hi).2, (mem_filter.mp hj).2,
      Nat.add_lt_add_left (h_strict hlt) m, Nat.le_add_right m _, Nat.add_le_add_left (h_le j) m⟩
  · exact ⟨m + h j, m + h i, (mem_filter.mp hj).2, (mem_filter.mp hi).2,
      Nat.add_lt_add_left (h_strict hgt) m, Nat.le_add_right m _, Nat.add_le_add_left (h_le i) m⟩

/-- If `wSigned D R M m > 0` for `m ∈ [M, 2M]` with `akenoHConst ≤ M`, then there exist
two primes `m ≤ p < p' ≤ m + akenoHConst`. -/
lemma two_primes_of_wSigned_pos {D R M m : ℕ} (hM : akenoHConst ≤ M) (hm : m ∈ Finset.Icc M (2 * M)) :
    wSigned D R M m ≤ 0 ∨
      ∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p < p' ∧ m ≤ p ∧ p' ≤ m + akenoHConst := by
  by_cases h : wSigned D R M m ≤ 0
  · exact Or.inl h
  · exact Or.inr (two_primes_of_wSignedOf_pos akenoH akenoH_strictMono akenoH_le hM hm h)

/-- Submultiplicativity of the divisor-counting function: `τ(a * b) ≤ τ(a) * τ(b)`. -/
lemma divisors_card_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    have hdab : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by omega)
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    set u := d / g
    have hgu : g * u = d := Nat.mul_div_cancel' hgd
    have hcop : Nat.Coprime u (a / g) := by
      have h := Nat.coprime_div_gcd_div_gcd hg_pos
      simpa [g, u] using h
    have hudvd : u ∣ (a / g) * b := by
      have h1 : g * u ∣ g * ((a / g) * b) := by
        rw [hgu, ← mul_assoc, Nat.mul_div_cancel' hga]; exact hdab
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    have hub : u ∣ b := hcop.dvd_of_dvd_mul_left hudvd
    refine mem_image.mpr ⟨(g, u), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, by omega⟩,
      Nat.mem_divisors.mpr ⟨hub, by omega⟩⟩, hgu⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))

/-- Elementary harmonic bound `∑_{n=1}^N 1/n ≤ log N + 2` for `N ≥ 1`. -/
lemma sum_inv_Icc_le_log_add_two {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ Real.log (N : ℝ) + 2 := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [mem_Icc, mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnm]
      have hih := ih hk1
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        rw [hdiff] at h1
        linarith
      linarith

/-- Divisor-moment harmonic bound: `∑_{n=1}^N τ(n)^r / n ≤ (log N + 2)^(2^r)` for all `r : ℕ`, `1 ≤ N`. -/
lemma sum_divisors_pow_div_le (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r) / (n : ℝ)) ≤ (Real.log (N : ℝ) + 2) ^ (2 ^ r) := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one]
    exact sum_inv_Icc_le_log_add_two hN
  | succ r ih =>
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        ((n.divisors.card : ℝ) ^ (r + 1)) / (n : ℝ) ≤
          ∑ d ∈ n.divisors, (((d.divisors.card : ℝ) ^ r) / (d : ℝ)) * ((((n / d).divisors.card : ℝ) ^ r) / ((n / d : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hcard_eq : (n.divisors.card : ℝ) ^ (r + 1) = ∑ _d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ, mul_comm]
      rw [hcard_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hsub : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        conv_lhs => rw [← hmul]
        exact divisors_card_mul_le hd1 hq1
      have hsubR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by
        exact_mod_cast hsub
      have hpow : (n.divisors.card : ℝ) ^ r ≤ ((d.divisors.card : ℝ) ^ r) * (((n / d).divisors.card : ℝ) ^ r) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsubR r
      have hcast_n : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
      rw [hcast_n]
      have hdiv := div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ (d : ℝ) * ((n / d : ℕ) : ℝ))
      exact hdiv.trans_eq (by ring)
    have hstep1 : (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ (r + 1)) / (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (((d.divisors.card : ℝ) ^ r) / (d : ℝ)) * ((((n / d).divisors.card : ℝ) ^ r) / ((n / d : ℕ) : ℝ)) :=
      Finset.sum_le_sum hpt
    let g : ℕ → ℝ := fun k => ((k.divisors.card : ℝ) ^ r) / (k : ℝ)
    have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; positivity
    have hstep2 : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d * g (n / d)) ≤
        ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), g p.1 * g p.2 := by
      set S := (Finset.Icc 1 N).sigma (fun n => n.divisors)
      have hsig : (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, g d * g (n / d)) =
          ∑ x ∈ S, g x.2 * g (x.1 / x.2) :=
        (Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisors) (fun x : (n : ℕ) × ℕ => g x.2 * g (x.1 / x.2))).symm
      rw [hsig]
      have hinj : Set.InjOn (fun x : (n : ℕ) × ℕ => (x.2, x.1 / x.2)) (S : Set ((n : ℕ) × ℕ)) := by
        intro x1 hx1 x2 hx2 heq
        dsimp only at heq
        have h1d : x1.2 ∣ x1.1 := Nat.dvd_of_mem_divisors (mem_sigma.mp (Finset.mem_coe.mp hx1)).2
        have h2d : x2.2 ∣ x2.1 := Nat.dvd_of_mem_divisors (mem_sigma.mp (Finset.mem_coe.mp hx2)).2
        have h2eq : x1.2 = x2.2 := congrArg Prod.fst heq
        have hqeq : x1.1 / x1.2 = x2.1 / x2.2 := congrArg Prod.snd heq
        have h1eq : x1.1 = x2.1 := by
          rw [← Nat.mul_div_cancel' h1d, ← Nat.mul_div_cancel' h2d, hqeq, h2eq]
        cases x1; cases x2; dsimp only at h1eq h2eq; subst h1eq; subst h2eq; rfl
      have hsub : S.image (fun x : (n : ℕ) × ℕ => (x.2, x.1 / x.2)) ⊆ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        obtain ⟨hx1, hx2⟩ := mem_sigma.mp hx
        have hn1 := (mem_Icc.mp hx1).1
        have hnN := (mem_Icc.mp hx1).2
        have hdn : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hx2
        have hd1 : 1 ≤ x.2 := Nat.pos_of_mem_divisors hx2
        have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hn1 hdn).trans hnN⟩,
          mem_Icc.mpr ⟨hq1, (Nat.div_le_self _ _).trans hnN⟩⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun p : ℕ × ℕ => g p.1 * g p.2) (fun _ _ _ => mul_nonneg (hg_nn _) (hg_nn _))
      rwa [Finset.sum_image hinj] at hle
    have hprod : (∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), g p.1 * g p.2) =
        (∑ k ∈ Finset.Icc 1 N, g k) ^ 2 := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum, sq]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, g k := Finset.sum_nonneg fun _ _ => hg_nn _
    have hsq := pow_le_pow_left₀ hsum_nn ih 2
    rw [← pow_mul, ← pow_succ] at hsq
    exact hstep1.trans (hstep2.trans (hprod ▸ hsq))

/-- Divisor-moment bound: `∑_{n=1}^N τ(n)^r ≤ N * (log N + 2)^(2^r)` for all `r : ℕ`, `1 ≤ N`. -/
lemma sum_divisors_pow_le (r : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r)) ≤ (N : ℝ) * (Real.log (N : ℝ) + 2) ^ (2 ^ r) := by
  have h1 : (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r)) ≤
      (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ r) / (n : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnN_R : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    rw [mul_div_assoc', le_div_iff₀ hn_pos]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n.divisors.card) r]
  exact h1.trans (mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le r hN) (Nat.cast_nonneg N))

/-- Product of `K ≥ 1` nonnegative reals is at most the sum of their `K`-th powers. -/
private lemma prod_le_sum_pow {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i : Fin K, f i) ≤ ∑ i : Fin K, (f i) ^ K := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ f hne
  have h1 : (∏ i : Fin K, f i) ≤ ∏ _i : Fin K, f i0 :=
    TZPS.prod_le_prod_nonneg (fun i _ => hf i) (fun i _ => hi0 i (mem_univ i))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  exact h1.trans (Finset.single_le_sum (fun i _ => pow_nonneg (hf i) K) (mem_univ i0))

/-- Polylogarithmic `L^2` bound for `wSignedOf K h` parameterized by a general `K : ℕ`. -/
private lemma sum_wSignedOf_sq_le_aux (K : ℕ) (hK : 1 ≤ K) (h : Fin K → ℕ)
    (h_le : ∀ i : Fin K, h i ≤ akenoHConst) :
    ∃ E : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {D R M : ℕ} {C0 : ℝ},
        2 ≤ R → R ≤ M → akenoHConst ≤ M → 1 ≤ C0 →
        (∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0) →
        (∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0) →
        (∑ m ∈ Finset.Icc M (2 * M), (wSignedOf K h D R M m) ^ 2) ≤
          C * (M : ℝ) * (Real.log (3 * (M : ℝ)) + C0 + 2) ^ E := by
  refine ⟨2 ^ (4 * K) + 8 * K + 2, 3 * ((K + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ), ?_, ?_⟩
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  · intro D R M C0 hR2 hRM hMH hC0 hsqf1 hdiv_tot
    set W := TZPS.primorial D
    set B_lam : ℝ := (Real.log (R : ℝ) + C0) ^ (2 * K)
    have hMpos : 1 ≤ M := by unfold akenoHConst at hMH; omega
    have hlog3M_nn : 0 ≤ Real.log (3 * (M : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * M by omega))
    have hlogR_le : Real.log (R : ℝ) ≤ Real.log (3 * (M : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by exact_mod_cast (show R ≤ 3 * M by omega))
    have hBlam_nn : 0 ≤ B_lam := by
      dsimp only [B_lam]
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
      exact pow_nonneg (by linarith) _
    have hlam_bd : ∀ d : Fin K → ℕ,
        |lambdaOfY K R W (yMaynard W akenoB akenoTau R) d| ≤ B_lam := fun d =>
      abs_lambdaOfY_le (by omega) (yMaynard W akenoB akenoTau R) hC0 hsqf1 hdiv_tot
        (fun r => yMaynard_abs_le_one akenoB_pos.le hR2 r) d
    have hpt : ∀ m ∈ Finset.Icc M (2 * M),
        (wSignedOf K h D R M m) ^ 2 ≤
          ((K + 1 : ℕ) : ℝ) ^ 2 * (Real.log (3 * (M : ℝ))) ^ 2 * B_lam ^ 4 *
            ∑ i : Fin K, (((m + h i).divisors.card : ℝ) ^ (4 * K)) := by
      intro m hm
      have hmI := mem_Icc.mp hm
      have hw_le : wRawOf K h D R m ≤ B_lam ^ 2 * (∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2 := by
        unfold wRawOf
        split_ifs
        · have hsum_le : |∑ d ∈ SqfTupleBox K R W,
              if ∀ i : Fin K, d i ∣ m + h i then lambdaOfY K R W (yMaynard W akenoB akenoTau R) d else 0| ≤
              B_lam * ∏ i : Fin K, ((m + h i).divisors.card : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have h1 : (∑ d ∈ SqfTupleBox K R W,
                  |if ∀ i : Fin K, d i ∣ m + h i then lambdaOfY K R W (yMaynard W akenoB akenoTau R) d else 0|) ≤
                ∑ d ∈ (SqfTupleBox K R W).filter (fun d => ∀ i : Fin K, d i ∣ m + h i), B_lam := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun d _ => ?_
              split_ifs
              · exact hlam_bd d
              · simp
            refine h1.trans ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ hBlam_nn
            have hsub : (SqfTupleBox K R W).filter (fun d => ∀ i : Fin K, d i ∣ m + h i) ⊆
                Fintype.piFinset (fun i : Fin K => (m + h i).divisors) := by
              intro d hd
              rw [Fintype.mem_piFinset]
              intro i
              exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2 i, by omega⟩
            have hcard := (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset _)
            exact_mod_cast hcard
          have hprod_nn : 0 ≤ B_lam * ∏ i : Fin K, ((m + h i).divisors.card : ℝ) :=
            mul_nonneg hBlam_nn (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          have hsq : (∑ d ∈ SqfTupleBox K R W,
                if ∀ i : Fin K, d i ∣ m + h i then lambdaOfY K R W (yMaynard W akenoB akenoTau R) d else 0) ^ 2 ≤
              (B_lam * ∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hprod_nn]; exact hsum_le)
          rwa [mul_pow] at hsq
        · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hdiff_le : |(∑ j : Fin K, thetaPrime (m + h j)) - Real.log (3 * (M : ℝ))| ≤
          ((K + 1 : ℕ) : ℝ) * Real.log (3 * (M : ℝ)) := by
        have hsum_nn : 0 ≤ ∑ j : Fin K, thetaPrime (m + h j) :=
          Finset.sum_nonneg fun _ _ => thetaPrime_nonneg _
        have hsum_hi : (∑ j : Fin K, thetaPrime (m + h j)) ≤ (K : ℝ) * Real.log (3 * (M : ℝ)) := by
          calc ∑ j : Fin K, thetaPrime (m + h j)
              ≤ ∑ _j : Fin K, Real.log (3 * (M : ℝ)) := by
                refine Finset.sum_le_sum fun j _ => thetaPrime_le_log.trans ?_
                have hle : m + h j ≤ 3 * M := by have := h_le j; omega
                exact Real.log_le_log (by exact_mod_cast (show 0 < m + h j by omega)) (by exact_mod_cast hle)
            _ = (K : ℝ) * Real.log (3 * (M : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [abs_le]; push_cast; constructor <;> linarith
      have hwS_abs : |wSignedOf K h D R M m| ≤
          ((K + 1 : ℕ) : ℝ) * Real.log (3 * (M : ℝ)) *
            (B_lam ^ 2 * (∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2) := by
        unfold wSignedOf
        rw [abs_mul, abs_of_nonneg (wRawOf_nonneg K h D R m), mul_comm]
        exact mul_le_mul hdiff_le hw_le (wRawOf_nonneg K h D R m)
          (mul_nonneg (Nat.cast_nonneg _) hlog3M_nn)
      have hrhs_nn : 0 ≤ ((K + 1 : ℕ) : ℝ) * Real.log (3 * (M : ℝ)) *
          (B_lam ^ 2 * (∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog3M_nn) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hsq : (wSignedOf K h D R M m) ^ 2 ≤
          (((K + 1 : ℕ) : ℝ) * Real.log (3 * (M : ℝ)) *
            (B_lam ^ 2 * (∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hrhs_nn]; exact hwS_abs)
      have hprod4 : ((∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2) ^ 2 ≤
          ∑ i : Fin K, (((m + h i).divisors.card : ℝ) ^ (4 * K)) := by
        have h1 : ((∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2) ^ 2 =
            ∏ i : Fin K, ((m + h i).divisors.card : ℝ) ^ 4 := by
          rw [← pow_mul, ← Finset.prod_pow]
        rw [h1]
        have h2 := prod_le_sum_pow (K := K) hK
          (fun i => ((m + h i).divisors.card : ℝ) ^ 4) (fun _ => pow_nonneg (Nat.cast_nonneg _) 4)
        refine h2.trans_eq (Finset.sum_congr rfl fun i _ => by rw [← pow_mul])
      have hre : (((K + 1 : ℕ) : ℝ) * Real.log (3 * (M : ℝ)) *
            (B_lam ^ 2 * (∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2)) ^ 2 =
          ((K + 1 : ℕ) : ℝ) ^ 2 * (Real.log (3 * (M : ℝ))) ^ 2 * B_lam ^ 4 *
            ((∏ i : Fin K, ((m + h i).divisors.card : ℝ)) ^ 2) ^ 2 := by ring
      rw [hre] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left hprod4
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hBlam_nn 4)))
    have hsum1 : (∑ m ∈ Finset.Icc M (2 * M), (wSignedOf K h D R M m) ^ 2) ≤
        ((K + 1 : ℕ) : ℝ) ^ 2 * (Real.log (3 * (M : ℝ))) ^ 2 * B_lam ^ 4 *
          ∑ i : Fin K, ∑ m ∈ Finset.Icc M (2 * M), ((m + h i).divisors.card : ℝ) ^ (4 * K) := by
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hcoord : ∀ i : Fin K,
        (∑ m ∈ Finset.Icc M (2 * M), ((m + h i).divisors.card : ℝ) ^ (4 * K)) ≤
          (3 * (M : ℝ)) * (Real.log (3 * (M : ℝ)) + 2) ^ (2 ^ (4 * K)) := by
      intro i
      have hinj : Set.InjOn (fun m : ℕ => m + h i) ((Finset.Icc M (2 * M)) : Set ℕ) :=
        fun _ _ _ _ heq => Nat.add_right_cancel heq
      have hsub : (Finset.Icc M (2 * M)).image (fun m => m + h i) ⊆ Finset.Icc 1 (3 * M) := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
        have hmI := mem_Icc.mp hm
        have hh := h_le i
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n : ℕ => (n.divisors.card : ℝ) ^ (4 * K)) (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) _)
      rw [Finset.sum_image hinj] at hle
      have hbd := sum_divisors_pow_le (4 * K) (N := 3 * M) (by omega)
      push_cast at hbd
      exact hle.trans hbd
    have hsum2 : (∑ i : Fin K, ∑ m ∈ Finset.Icc M (2 * M), ((m + h i).divisors.card : ℝ) ^ (4 * K)) ≤
        (K : ℝ) * ((3 * (M : ℝ)) * (Real.log (3 * (M : ℝ)) + 2) ^ (2 ^ (4 * K))) := by
      refine (Finset.sum_le_sum fun i _ => hcoord i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpre_nn : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * (Real.log (3 * (M : ℝ))) ^ 2 * B_lam ^ 4 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hBlam_nn 4)
    refine hsum1.trans ((mul_le_mul_of_nonneg_left hsum2 hpre_nn).trans ?_)
    set Lbig : ℝ := Real.log (3 * (M : ℝ)) + C0 + 2
    have hLbig_nn : 0 ≤ Lbig := by dsimp only [Lbig]; linarith
    have h1 : (Real.log (3 * (M : ℝ))) ^ 2 ≤ Lbig ^ 2 :=
      pow_le_pow_left₀ hlog3M_nn (by dsimp only [Lbig]; linarith) 2
    have h2 : B_lam ^ 4 ≤ Lbig ^ (8 * K) := by
      dsimp only [B_lam]
      rw [← pow_mul, show 2 * K * 4 = 8 * K by ring]
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega) : (1 : ℝ) ≤ (R : ℝ))])
        (by dsimp only [Lbig]; linarith) (8 * K)
    have h3 : (Real.log (3 * (M : ℝ)) + 2) ^ (2 ^ (4 * K)) ≤ Lbig ^ (2 ^ (4 * K)) :=
      pow_le_pow_left₀ (by linarith) (by dsimp only [Lbig]; linarith) _
    have hprod_pows : (Real.log (3 * (M : ℝ))) ^ 2 * B_lam ^ 4 * (Real.log (3 * (M : ℝ)) + 2) ^ (2 ^ (4 * K)) ≤
        Lbig ^ (2 ^ (4 * K) + 8 * K + 2) := by
      have hm := mul_le_mul (mul_le_mul h1 h2 (pow_nonneg hBlam_nn 4) (sq_nonneg _)) h3
        (pow_nonneg (by linarith) _) (mul_nonneg (sq_nonneg _) (pow_nonneg hLbig_nn _))
      refine hm.trans_eq ?_
      rw [← pow_add, ← pow_add]
      congr 1; ring
    have hre : ((K + 1 : ℕ) : ℝ) ^ 2 * (Real.log (3 * (M : ℝ))) ^ 2 * B_lam ^ 4 *
          ((K : ℝ) * (3 * (M : ℝ) * (Real.log (3 * (M : ℝ)) + 2) ^ (2 ^ (4 * K)))) =
        (3 * ((K + 1 : ℕ) : ℝ) ^ 2 * (K : ℝ)) * (M : ℝ) *
          ((Real.log (3 * (M : ℝ))) ^ 2 * B_lam ^ 4 * (Real.log (3 * (M : ℝ)) + 2) ^ (2 ^ (4 * K))) := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left hprod_pows
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

/-- Polylogarithmic `L^2` bound for `wSigned D R M` on `Icc M (2 * M)`. -/
lemma exists_wSigned_L2_bound :
    ∃ E : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {D R M : ℕ} {C0 : ℝ},
        2 ≤ R → R ≤ M → akenoHConst ≤ M → 1 ≤ C0 →
        (∀ u : ℕ, 1 ≤ u → sqfHarmonic 1 u ≤ Real.log (u : ℝ) + C0) →
        (∀ d : ℕ, 1 ≤ d → Squarefree d → (d : ℝ) / (d.totient : ℝ) ≤ Real.log (d : ℝ) + C0) →
        (∑ m ∈ Finset.Icc M (2 * M), (wSigned D R M m) ^ 2) ≤
          C * (M : ℝ) * (Real.log (3 * (M : ℝ)) + C0 + 2) ^ E :=
  sum_wSignedOf_sq_le_aux akenoK (by unfold akenoK; omega) akenoH akenoH_le

end AkenoGap
