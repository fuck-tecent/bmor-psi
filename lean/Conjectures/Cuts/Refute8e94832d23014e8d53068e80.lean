import Mathlib

/-!
# Refutation of `L-goldbach-kc-shift-thm112-bilinear-large-shift-v2-v3`

The frozen statement bounds the bilinear sum by a multiple of
`Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)` for every `Q ≥ x ^ (1/2)`.
In the paper this factor is a supremum over such `Q`; with a single `Q` the right-hand side is
`0` for any `c` vanishing on `[1, Q]`. We take `x = n ^ 2`, `Q = n`, `c = 1` on `(n, ∞)`, point
masses `α = 1_{m₀}`, `β = 1_{n₀}` with a prime `m₀ ∈ (n, 2n]` and `a₀ = ℓ₀ ℓ₁ ∣ m₀ n₀ - 1` for
primes `ℓ₀, ℓ₁` in the two dyadic ranges, so the left-hand side is at least `1 / V > 0`.
-/

open Finset Filter

noncomputable section

namespace KcRefuteThm112

/-! ### Asymptotic choices -/

theorem ev_two_mul_rpow_le_exp (s : ℝ) :
    ∀ᶠ y : ℝ in atTop, (2 * y) ^ s ≤ Real.exp y := by
  have h := (tendsto_exp_div_rpow_atTop s).eventually_ge_atTop (2 ^ s)
  filter_upwards [h, eventually_gt_atTop 0] with y hy hy0
  rw [Real.mul_rpow (by norm_num) hy0.le]
  have hys : 0 < y ^ s := Real.rpow_pos_of_pos hy0 s
  rw [le_div_iff₀ hys] at hy
  linarith

theorem tendsto_log_sq : Tendsto (fun n : ℕ => Real.log ((n : ℝ) ^ 2)) atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)

theorem log_sq_eq (n : ℕ) : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := by
  rw [Real.log_pow]
  push_cast
  ring

/-- `(log n²)^s ≤ n` for all large `n`. -/
theorem ev_logsq_rpow_le (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) ^ 2) ^ s ≤ n := by
  have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (ev_two_mul_rpow_le_exp s)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp] at hn
  rw [log_sq_eq]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rwa [Real.exp_log hn0] at hn

/-- `7 B log L ≤ L ^ (1/100)` for all large `L`. -/
theorem ev_log_le_rpow (B : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, 7 * (B * Real.log L) ≤ L ^ (1 / 100 : ℝ) := by
  have h7 : 0 < 7 * B := by positivity
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound
    (by positivity : (0 : ℝ) < 1 / (7 * B))
  filter_upwards [h, eventually_ge_atTop 1] with L hL hL1
  rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hL
  calc 7 * (B * Real.log L) = (7 * B) * Real.log L := by ring
    _ ≤ (7 * B) * (1 / (7 * B) * L ^ (1 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hL h7.le
    _ = L ^ (1 / 100 : ℝ) := by field_simp

theorem exists_good_n (B A x₀ : ℝ) (hB : 1 ≤ B) :
    ∃ n : ℕ, 250 ≤ n ∧ x₀ ≤ (n : ℝ) ^ 2 ∧ 4 ≤ Real.log ((n : ℝ) ^ 2) ∧
      7 * (B * Real.log (Real.log ((n : ℝ) ^ 2))) ≤ Real.log ((n : ℝ) ^ 2) ^ (1 / 100 : ℝ) ∧
      Real.log ((n : ℝ) ^ 2) ^ (16 * B) ≤ n ∧ Real.log ((n : ℝ) ^ 2) ^ A ≤ n := by
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have e1 := hsq.eventually_ge_atTop x₀
  have e2 := tendsto_log_sq.eventually_ge_atTop 4
  have e3 := tendsto_log_sq.eventually (ev_log_le_rpow B (by linarith))
  have e4 := ev_logsq_rpow_le (16 * B)
  have e5 := ev_logsq_rpow_le A
  obtain ⟨n, hn⟩ := (e1.and (e2.and (e3.and (e4.and (e5.and (eventually_ge_atTop 250)))))).exists
  exact ⟨n, hn.2.2.2.2.2, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩

/-! ### Primes in a range `(y, y ^ 2]` -/

theorem exists_prime_between (y : ℝ) (hy : 2 ≤ y) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ (p : ℝ) ≤ y ^ 2 := by
  have h1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊y⌋₊ (by omega)
  refine ⟨p, hp, ?_, ?_⟩
  · have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    have h3 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hlt
    push_cast at h3
    linarith
  · have h2 : (p : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) := by exact_mod_cast hle
    have h3 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    nlinarith

/-! ### Sums against point masses -/

theorem sum_point_masses {s t : Finset ℕ} {m₀ n₀ : ℕ} (hm : m₀ ∈ s) (hn : n₀ ∈ t)
    {α β : ℕ → ℂ} (hα : ∀ m, α m = if m = m₀ then 1 else 0)
    (hβ : ∀ n, β n = if n = n₀ then 1 else 0) (f : ℕ → ℕ → ℂ) :
    ∑ m ∈ s, ∑ n ∈ t, α m * β n * f m n = f m₀ n₀ := by
  rw [Finset.sum_eq_single_of_mem m₀ hm, Finset.sum_eq_single_of_mem n₀ hn]
  · rw [hα, hβ, if_pos rfl, if_pos rfl, one_mul, one_mul]
  · intro n _ hne
    rw [hβ, if_neg hne, mul_zero, zero_mul]
  · intro m _ hne
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [hα, if_neg hne, zero_mul, zero_mul]

theorem norm_sum_point_le {s : Finset ℕ} {m₀ : ℕ} {α : ℕ → ℂ}
    (hα : ∀ m, α m = if m = m₀ then 1 else 0) (g h : ℕ → ℂ) (hg : ‖g m₀‖ ≤ 1)
    (hh : ‖h m₀‖ ≤ 1) : ‖∑ m ∈ s, α m * g m * h m‖ ≤ 1 := by
  have e : ∑ m ∈ s, α m * g m * h m = ∑ m ∈ s, if m = m₀ then g m * h m else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hα]
    split_ifs <;> simp
  rw [e, Finset.sum_ite_eq']
  split_ifs
  · rw [norm_mul]
    calc ‖g m₀‖ * ‖h m₀‖ ≤ 1 * 1 := mul_le_mul hg hh (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp

theorem G_pos {V : ℝ} (hV : 0 < V) {S : Finset ℕ} {c : ℕ → ℂ} {u : ℤ} (hu : 0 < u)
    (hc : ∀ w, 0 ≤ (c w).re) {a₀ : ℕ} (ha : a₀ ∈ S) (hca : (c (u.toNat / a₀)).re = 1) :
    0 < ‖(if 0 < u then (1 / (V : ℂ)) * ∑ a ∈ S, c (u.toNat / a) else 0)‖ := by
  rw [if_pos hu]
  have hpos : 0 < 1 / V := by positivity
  have hre : 1 / V ≤ ((1 / (V : ℂ)) * ∑ a ∈ S, c (u.toNat / a)).re := by
    have e : (1 / (V : ℂ)) = (((1 / V : ℝ)) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one]
    rw [e, Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (c (u.toNat / a₀)).re ≤ ∑ a ∈ S, (c (u.toNat / a)).re :=
      Finset.single_le_sum (f := fun a => (c (u.toNat / a)).re) (fun a _ => hc _) ha
    rw [hca] at h1
    nlinarith
  exact lt_of_lt_of_le hpos (hre.trans (Complex.re_le_norm _))

theorem toNat_sub_one (M : ℕ) (hM : 1 ≤ M) : ((M : ℤ) - 1).toNat = M - 1 := by
  omega

theorem card_filter_pair_left {p : ℕ → Prop} [DecidablePred p] {a b : ℕ} (ha : p a)
    (hb : ¬ p b) : (({a, b} : Finset ℕ).filter p).card = 1 := by
  simp [Finset.filter_insert, Finset.filter_singleton, ha, hb]

theorem card_filter_pair_right {p : ℕ → Prop} [DecidablePred p] {a b : ℕ} (ha : ¬ p a)
    (hb : p b) : (({a, b} : Finset ℕ).filter p).card = 1 := by
  simp [Finset.filter_insert, Finset.filter_singleton, ha, hb]

/-! ### The key lemma: the frozen body is false for the chosen parameters -/

set_option maxHeartbeats 4000000 in
theorem key (θ₂ ζ δ C E ε₁ ζβ : ℝ) (k : ℕ) (A₀ A₁ B₀ : ℝ)
    (hθ : θ₂ = 1 / 100) (hζ : ζ = 1 / 2) (hδ : δ = 1 / 4) (hC : 0 < C) (hε : ε₁ = 1 / 4)
    (hζβ : ζβ = 0) (hk : k = 2) :
    ¬ (∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let z := Real.exp (L ^ ζ);
          ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
              let G := fun (c : ℕ → ℂ) (u : ℤ) => if 0 < u then (1 / (V : ℂ)) * ∑ a ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun a => inA a ∧ a ∣ u.toNat), c (u.toNat / a) else 0;
              ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → max (x ^ δ) ((N.natAbs : ℝ) * x ^ ε₁) ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ → ∀ c₂ d₂ : ℕ, M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
                  ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
                    (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) → α m = 0) →
                    (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                    (∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs * κ) → ∀ t : ℝ, |t| ≤ x ^ 3 →
                      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
                        ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) →
                    ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
                      ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
                        ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, α m * β n * G c (((m * n : ℕ) : ℤ) - N)‖ ≤
                          C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)) := by
  subst hθ hζ hδ hε hζβ hk
  rintro ⟨C₀, hC₀, x₀, hx₀, H⟩
  set B : ℝ := |B₀| + 1 with hBdef
  have hB1 : 1 ≤ B := by rw [hBdef]; linarith [abs_nonneg B₀]
  obtain ⟨n, hn2, hnx, hL4, hlam, hn16, hnA⟩ := exists_good_n B |A₁| x₀ hB1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLx : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := log_sq_eq n
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (n : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hxdef] at hnx hL4 hlam hn16 hnA hLx
  -- the scales
  have hL1 : 1 ≤ Real.log x := by linarith
  have hlogL : 1 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  set l₁ : ℝ := B * Real.log (Real.log x) with hl₁
  have hl₁1 : 1 ≤ l₁ := by rw [hl₁]; nlinarith
  obtain ⟨lam, hlam1, hlam2⟩ : ∃ lam : ℕ → ℝ, lam 1 = l₁ ∧ lam 2 = 7 * l₁ :=
    ⟨fun i => if i = 1 then l₁ else 7 * l₁, by simp, by simp⟩
  have hexp2 : (2 : ℝ) ≤ Real.exp l₁ := by
    have := Real.add_one_le_exp l₁
    linarith
  have hexp2' : (2 : ℝ) ≤ Real.exp (7 * l₁) := by
    have := Real.add_one_le_exp (7 * l₁)
    linarith
  obtain ⟨ℓ₀, hℓ₀p, hℓ₀lo, hℓ₀hi⟩ := exists_prime_between (Real.exp l₁) hexp2
  obtain ⟨ℓ₁, hℓ₁p, hℓ₁lo, hℓ₁hi⟩ := exists_prime_between (Real.exp (7 * l₁)) hexp2'
  have hsq1 : Real.exp l₁ ^ 2 = Real.exp (2 * l₁) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hsq7 : Real.exp (7 * l₁) ^ 2 = Real.exp (2 * (7 * l₁)) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hsq1] at hℓ₀hi
  rw [hsq7] at hℓ₁hi
  have hsep : Real.exp (2 * l₁) < Real.exp (7 * l₁) := Real.exp_lt_exp.mpr (by linarith)
  have hℓlt : ℓ₀ < ℓ₁ := by
    have : (ℓ₀ : ℝ) < ℓ₁ := by linarith
    exact_mod_cast this
  -- the modulus `a₀ = ℓ₀ ℓ₁` is at most `n`
  set a₀ : ℕ := ℓ₀ * ℓ₁ with ha₀
  have ha₀R : (a₀ : ℝ) ≤ Real.exp (16 * l₁) := by
    rw [ha₀]
    push_cast
    calc (ℓ₀ : ℝ) * ℓ₁ ≤ Real.exp (2 * l₁) * Real.exp (2 * (7 * l₁)) :=
          mul_le_mul hℓ₀hi hℓ₁hi (by positivity) (by positivity)
      _ = Real.exp (16 * l₁) := by rw [← Real.exp_add]; congr 1; ring
  have hexp16 : Real.exp (16 * l₁) = Real.log x ^ (16 * B) := by
    rw [Real.rpow_def_of_pos (by linarith), hl₁]
    congr 1
    ring
  have ha₀n : (a₀ : ℝ) ≤ n := by linarith
  have ha₀n' : a₀ ≤ n := by exact_mod_cast ha₀n
  have ha₀pos : 0 < a₀ := Nat.mul_pos hℓ₀p.pos hℓ₁p.pos
  have hℓ₀n : ℓ₀ ≤ a₀ := Nat.le_of_dvd ha₀pos (dvd_mul_right ℓ₀ ℓ₁)
  have hℓ₁n : ℓ₁ ≤ a₀ := Nat.le_of_dvd ha₀pos (dvd_mul_left ℓ₁ ℓ₀)
  -- the prime `m₀ ∈ (n, 2n]`
  obtain ⟨m₀, hm₀p, hm₀lo, hm₀hi⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hcop : Nat.Coprime m₀ a₀ := by
    rw [Nat.Prime.coprime_iff_not_dvd hm₀p]
    intro hd
    have := Nat.le_of_dvd ha₀pos hd
    omega
  -- `n₀ ∈ (n, 2n]` with `m₀ n₀ ≡ 1 (mod a₀)`
  haveI : NeZero a₀ := ⟨by omega⟩
  set y : ZMod a₀ := (((ZMod.unitOfCoprime m₀ hcop)⁻¹ : (ZMod a₀)ˣ) : ZMod a₀) with hy
  set n₀ : ℕ := n + 1 + (y - ((n + 1 : ℕ) : ZMod a₀)).val with hn₀
  have hn₀lo : n < n₀ := by rw [hn₀]; omega
  have hn₀hi : n₀ ≤ 2 * n := by
    have := ZMod.val_lt (y - ((n + 1 : ℕ) : ZMod a₀))
    rw [hn₀]
    omega
  have hn₀mod : ((n₀ : ℕ) : ZMod a₀) = y := by
    rw [hn₀, Nat.cast_add (n + 1), ZMod.natCast_zmod_val]
    ring
  have hm₀n₀ : (n + 1) * (n + 1) ≤ m₀ * n₀ :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hm₀lo) (Nat.succ_le_of_lt hn₀lo)
  have h2mn : 2 ≤ m₀ * n₀ := le_trans (by nlinarith) hm₀n₀
  have hdvd : a₀ ∣ m₀ * n₀ - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ m₀ * n₀), Nat.cast_mul,
      hn₀mod, Nat.cast_one, hy, ← ZMod.coe_unitOfCoprime m₀ hcop, Units.mul_inv, sub_self]
  -- the test functions
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℂ, ∀ m, α m = if m = m₀ then 1 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℂ, ∀ m, β m = if m = n₀ then 1 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ w, c w = if (n : ℝ) < (w : ℝ) then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hnorm_ite : ∀ (p : Prop) [Decidable p], ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
    intro p _
    split_ifs <;> simp
  -- facts about `x`
  have hxrpow : ∀ r : ℝ, x ^ r = (n : ℝ) ^ (2 * r) := by
    intro r
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hxle : ∀ r : ℝ, r ≤ 1 / 2 → x ^ r ≤ n := by
    intro r hr
    rw [hxrpow]
    calc (n : ℝ) ^ (2 * r) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = n := Real.rpow_one _
  have hsqrtx : x ^ (1 / 2 : ℝ) = n := by rw [hxrpow]; norm_num
  have hs0 : 0 ≤ Real.log x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hsq : (Real.log x ^ (1 / 2 : ℝ)) ^ 2 = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs2 : 2 ≤ Real.log x ^ (1 / 2 : ℝ) := by nlinarith
  have hs : Real.log x ^ (1 / 2 : ℝ) ≤ Real.log n := by nlinarith
  have hz : Real.exp (Real.log x ^ (1 / 2 : ℝ)) < m₀ := by
    calc Real.exp (Real.log x ^ (1 / 2 : ℝ)) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hs
      _ = n := Real.exp_log hn0
      _ < m₀ := by exact_mod_cast hm₀lo
  have hfloor : n ≤ ⌊5 * x⌋₊ := by
    have : (n : ℝ) ≤ 5 * x := by rw [hxdef]; nlinarith
    exact Nat.le_floor this
  have hx1 : (1 : ℝ) ≤ x := by rw [hxdef]; nlinarith
  have hn250 : (250 : ℝ) ≤ n := by exact_mod_cast hn2
  have hN35 : (((1 : ℤ).natAbs : ℕ) : ℝ) ≤ x ^ (3 / 5 : ℝ) := by
    show ((1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx1 (by norm_num)
  have hNε : (((1 : ℤ).natAbs : ℕ) : ℝ) * x ^ (1 / 4 : ℝ) ≤ n := by
    show ((1 : ℕ) : ℝ) * _ ≤ _
    rw [Nat.cast_one, one_mul]
    exact hxle _ (by norm_num)
  have hN250 : (((1 : ℤ).natAbs : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) / 250 := by
    show ((1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_one, le_div_iff₀ (by norm_num)]
    nlinarith
  -- apply the frozen statement
  have key_pos := H x hnx 1 (by norm_num) hN35 lam
    (by
      rw [hlam1, hl₁]
      exact mul_le_mul_of_nonneg_right (by rw [hBdef]; linarith [le_abs_self B₀]) (by linarith))
    (by rw [hlam2]; exact hlam)
    (by
      intro i hi1 hi2
      interval_cases i
      show 7 * lam 1 ≤ lam 2
      rw [hlam1, hlam2])
    n n (hxle _ (by norm_num)) (max_le (hxle _ (by norm_num)) hNε)
    (by
      rw [hxrpow]
      calc (n : ℝ) ^ (2 * (3 / 4 : ℝ)) ≤ (n : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n * n := by rw [Real.rpow_two]; ring)
    (le_of_eq (by rw [hxdef]; ring))
    n (2 * n) le_rfl le_rfl n (2 * n) le_rfl le_rfl α β
    (fun m => by
      rw [hα]
      exact (hnorm_ite _).trans (Real.one_le_rpow hL1 hC.le))
    (fun m => by
      rw [hβ]
      exact (hnorm_ite _).trans (Real.one_le_rpow hL1 hC.le))
    (by
      intro m hm
      rw [hα, if_neg]
      intro h
      rw [h] at hm
      exact hm ⟨hm₀lo, hm₀hi, Or.inr (by rw [hm₀p.minFac_eq]; exact hz), Nat.coprime_one_right _⟩)
    (by
      intro m hm
      rw [hβ, if_neg]
      intro h
      rw [h] at hm
      exact hm ⟨hn₀lo, hn₀hi, Nat.coprime_one_right _, Or.inl rfl⟩)
    (by
      intro q _ ξ _ t _ u v _ _
      refine (norm_sum_point_le hα (fun m => ξ (m : ZMod q))
        (fun m => (m : ℂ) ^ (Complex.I * (t : ℂ))) (DirichletCharacter.norm_le_one ξ _)
        (le_of_eq ?_)).trans ?_
      · rw [Complex.norm_natCast_cpow_of_pos hm₀p.pos]
        simp
      · rw [Real.rpow_neg (by linarith), le_mul_inv_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
          one_mul]
        calc Real.log x ^ A₁ ≤ Real.log x ^ |A₁| :=
              Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self A₁)
          _ ≤ n := hnA)
    c
    (fun w => by rw [hc]; exact hnorm_ite _)
    (n : ℝ) (le_of_eq hsqrtx)
  -- the right-hand side vanishes
  have hzero : ∑ q ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, ‖c q‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Nat.floor_natCast, Finset.mem_Icc] at hq
    have hq' : ¬ (n : ℝ) < (q : ℝ) := by
      have : (q : ℝ) ≤ n := by exact_mod_cast hq.2
      linarith
    rw [hc, if_neg hq']
    simp
  rw [hzero, mul_zero, Real.sqrt_zero, mul_zero] at key_pos
  rw [sum_point_masses (Finset.mem_Ioc.mpr ⟨hm₀lo, hm₀hi⟩) (Finset.mem_Ioc.mpr ⟨hn₀lo, hn₀hi⟩)
    hα hβ] at key_pos
  -- the left-hand side is positive
  have htoNat : (((m₀ * n₀ : ℕ) : ℤ) - 1).toNat = m₀ * n₀ - 1 :=
    toNat_sub_one (m₀ * n₀) (by omega)
  have hu : (0 : ℤ) < ((m₀ * n₀ : ℕ) : ℤ) - 1 := by
    have : (2 : ℤ) ≤ ((m₀ * n₀ : ℕ) : ℤ) := by exact_mod_cast h2mn
    linarith
  have hquot : n + 1 ≤ (m₀ * n₀ - 1) / a₀ := by
    rw [Nat.le_div_iff_mul_le ha₀pos]
    have h1 : (n + 1) * a₀ ≤ (n + 1) * n := Nat.mul_le_mul_left _ ha₀n'
    have h2 : (n + 1) * n + 1 ≤ (n + 1) * (n + 1) := by nlinarith
    omega
  have hlt : (n : ℝ) < (((m₀ * n₀ - 1) / a₀ : ℕ) : ℝ) := by
    have : ((n + 1 : ℕ) : ℝ) ≤ (((m₀ * n₀ - 1) / a₀ : ℕ) : ℝ) := by exact_mod_cast hquot
    push_cast at this
    linarith
  have hbound : ∀ ℓ, ℓ ≤ a₀ → ℓ ≤ ⌊5 * x⌋₊ + (1 : ℤ).natAbs := fun ℓ hℓ =>
    le_trans (le_trans hℓ (le_trans ha₀n' hfloor)) (Nat.le_add_right _ _)
  -- membership of `ℓ₀, ℓ₁` in the two prime ranges
  have mem0 : ℓ₀ ∈ (Finset.Icc 1 (Nat.floor (5 * x) + (1 : ℤ).natAbs)).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam 1) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam 1) ∧ ¬ (ℓ ∣ (1 : ℤ).natAbs)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ₀p.one_le, hbound _ hℓ₀n⟩, hℓ₀p,
      by rw [hlam1]; exact hℓ₀lo, by rw [hlam1]; exact hℓ₀hi, hℓ₀p.not_dvd_one⟩
  have mem1 : ℓ₁ ∈ (Finset.Icc 1 (Nat.floor (5 * x) + (1 : ℤ).natAbs)).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam 2) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam 2) ∧ ¬ (ℓ ∣ (1 : ℤ).natAbs)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ₁p.one_le, hbound _ hℓ₁n⟩, hℓ₁p,
      by rw [hlam2]; exact hℓ₁lo, by rw [hlam2]; exact hℓ₁hi, hℓ₁p.not_dvd_one⟩
  have nmem10 : ℓ₁ ∉ (Finset.Icc 1 (Nat.floor (5 * x) + (1 : ℤ).natAbs)).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam 1) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam 1) ∧ ¬ (ℓ ∣ (1 : ℤ).natAbs)) := by
    intro h
    have h1 := (Finset.mem_filter.mp h).2.2.2.1
    rw [hlam1] at h1
    linarith
  have nmem01 : ℓ₀ ∉ (Finset.Icc 1 (Nat.floor (5 * x) + (1 : ℤ).natAbs)).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam 2) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam 2) ∧ ¬ (ℓ ∣ (1 : ℤ).natAbs)) := by
    intro h
    have h1 := (Finset.mem_filter.mp h).2.2.1
    rw [hlam2] at h1
    linarith
  refine absurd key_pos (not_le.mpr ?_)
  refine G_pos (a₀ := a₀) ?_ hu (fun w => by rw [hc]; split_ifs <;> simp) ?_ ?_
  · -- `V > 0`
    refine Finset.prod_pos fun i _ => ?_
    have hP : ∀ j : Fin 2, ∃ ℓ : ℕ, ℓ ∈ (Finset.Icc 1 (Nat.floor (5 * x) + (1 : ℤ).natAbs)).filter
        (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((j : ℕ) + 1)) < (ℓ : ℝ) ∧
          (ℓ : ℝ) ≤ Real.exp (2 * lam ((j : ℕ) + 1)) ∧ ¬ (ℓ ∣ (1 : ℤ).natAbs)) := by
      rw [Fin.forall_fin_two]
      exact ⟨⟨ℓ₀, mem0⟩, ⟨ℓ₁, mem1⟩⟩
    obtain ⟨ℓ, hℓ⟩ := hP i
    refine Finset.sum_pos (fun ℓ' hℓ' => ?_) ⟨ℓ, hℓ⟩
    have : (0 : ℝ) < ℓ' := by exact_mod_cast (Finset.mem_filter.mp hℓ').2.1.pos
    exact div_pos one_pos this
  · -- `a₀` is admissible and divides `m₀ n₀ - 1`
    rw [Finset.mem_filter, Finset.mem_Icc, htoNat]
    have hpf : a₀.primeFactors = {ℓ₀, ℓ₁} := by
      rw [ha₀, Nat.primeFactors_mul hℓ₀p.ne_zero hℓ₁p.ne_zero, hℓ₀p.primeFactors,
        hℓ₁p.primeFactors]
      exact (Finset.insert_eq ℓ₀ {ℓ₁}).symm
    refine ⟨⟨ha₀pos, hbound _ le_rfl⟩, ⟨?_, ?_, ?_⟩, hdvd⟩
    · rw [ha₀, Nat.squarefree_mul_iff]
      exact ⟨(Nat.coprime_primes hℓ₀p hℓ₁p).mpr hℓlt.ne, hℓ₀p.prime.squarefree,
        hℓ₁p.prime.squarefree⟩
    · rw [hpf]
      exact Finset.card_pair_eq_two_iff.mpr hℓlt.ne
    · rw [hpf, Fin.forall_fin_two]
      exact ⟨card_filter_pair_left mem0 nmem10, card_filter_pair_right nmem01 mem1⟩
  · -- the term of `a₀` equals one
    rw [htoNat, hc, if_pos hlt, Complex.one_re]

end KcRefuteThm112

/-! ### The refutation -/

theorem Conjectures.Cuts.Refute8e94832d23014e8d53068e80 : ¬ (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ δ →
    ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
      let F := E + 4 * C - ζ - ζβ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
        let Es := E + 9 * A₀ + 1;
        let A₁ := (Es + 2 * C + 2) / 2;
        let D₁ := (Es + 2 * A₀ + 4 * C + 3) / 2;
        let cs := ε₁ ^ 3 / 4800;

        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (c₀ + t + 2))) ((6 * D₁ + 3 * (k : ℝ) + 4) / cs);
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let z := Real.exp (L ^ ζ);
          ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
              let G := fun (c : ℕ → ℂ) (u : ℤ) => if 0 < u then (1 / (V : ℂ)) * ∑ a ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun a => inA a ∧ a ∣ u.toNat), c (u.toNat / a) else 0;
              ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → max (x ^ δ) ((N.natAbs : ℝ) * x ^ ε₁) ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ → ∀ c₂ d₂ : ℕ, M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
                  ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
                    (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) → α m = 0) →
                    (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                    (∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs * κ) → ∀ t : ℝ, |t| ≤ x ^ 3 →
                      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
                        ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) →
                    ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
                      ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
                        ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, α m * β n * G c (((m * n : ℕ) : ℤ) - N)‖ ≤
                          C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)) := by
  intro h
  have h1 := h (1 / 100) (1 / 2) (2 / 5) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 4) (1 / 10) (1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 4) (by norm_num) (by norm_num)
    0 (Or.inl rfl) (by norm_num)
    2 (by norm_num) (by norm_num)
  exact KcRefuteThm112.key (1 / 100) (1 / 2) (1 / 4) (1 / 10) (1 / 5) (1 / 4) 0 2 _ _ _ rfl rfl rfl
    (by norm_num) rfl rfl rfl h1

