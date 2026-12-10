import Mathlib
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-! Block (a2), auxiliary: the upper-bound sieve for rough integers used in (10.5) of the
proof of Proposition 10.1: for `M ≥ N^δ`, the integers of an interval of length at most `M`
whose least prime factor exceeds `z = exp(L^ζ)` number `O(M / L^ζ)`.
Proof: the fundamental lemma `Conjectures.Goldbach.KcOmegaFundamentalSieve` (one class `0`
modulo every prime `l ≤ z`, level `y = M^(1/2)`) and Mertens' product theorem
(`Mertens.prod_one_minus_div_prime_eq`, `Mertens.E₃.abs_le` of KcOmegaMertensSmooth.MertensB).
Owner KTa2. -/

namespace KcSec10.RoughSieve

open Finset

/-- Copied from `KcThm26.MT.ev_rpow` (Minor/Transfer.lean). -/
theorem ev_rpow (a p q : ℝ) (hpq : p < q) :
    ∀ᶠ u : ℝ in Filter.atTop, a * u ^ p ≤ u ^ q := by
  filter_upwards [Filter.eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < q - p)).eventually_ge_atTop a] with u hu ha
  have h : u ^ q = u ^ (q - p) * u ^ p := by rw [← Real.rpow_add hu]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hu.le _)

/-- Multiples of `d` in `(x₁, x₂]`. -/
theorem card_multiples (d x₁ x₂ : ℕ) (hd : 0 < d) (h : x₁ ≤ x₂) :
    |(((Finset.Ioc x₁ x₂).filter (fun n => d ∣ n)).card : ℝ) - ((x₂ : ℝ) - x₁) / d| ≤ 1 := by
  have hsplit : (Finset.Ioc x₁ x₂).filter (fun n => d ∣ n) =
      (Finset.Ioc 0 x₂).filter (fun n => d ∣ n) \ (Finset.Ioc 0 x₁).filter (fun n => d ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    omega
  have hsub : (Finset.Ioc 0 x₁).filter (fun n => d ∣ n) ⊆ (Finset.Ioc 0 x₂).filter (fun n => d ∣ n) := by
    intro n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hsplit, Finset.card_sdiff_of_subset hsub, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]
  have hmono : x₁ / d ≤ x₂ / d := Nat.div_le_div_right h
  rw [Nat.cast_sub hmono]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have f1 : ((x₁ / d : ℕ) : ℝ) = (⌊(x₁ : ℝ) / d⌋₊ : ℕ) := by rw [Nat.floor_div_eq_div]
  have f2 : ((x₂ / d : ℕ) : ℝ) = (⌊(x₂ : ℝ) / d⌋₊ : ℕ) := by rw [Nat.floor_div_eq_div]
  have a1 := Nat.floor_le (div_nonneg (Nat.cast_nonneg x₁) hdR.le)
  have b1 := Nat.lt_floor_add_one ((x₁ : ℝ) / d)
  have a2 := Nat.floor_le (div_nonneg (Nat.cast_nonneg x₂) hdR.le)
  have b2 := Nat.lt_floor_add_one ((x₂ : ℝ) / d)
  have hX : ((x₂ : ℝ) - x₁) / d = (x₂ : ℝ) / d - (x₁ : ℝ) / d := by ring
  rw [f1, f2, hX, abs_le]
  constructor <;> linarith

/-- For squarefree `d`: all prime factors divide `n` iff `d` divides `n`. -/
theorem forall_pf_dvd_iff {d n : ℕ} (hd : Squarefree d) :
    (∀ p ∈ d.primeFactors, p ∣ n) ↔ d ∣ n := by
  constructor
  · intro h
    have := Finset.prod_primes_dvd (s := d.primeFactors) n
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h
    rwa [Nat.prod_primeFactors_of_squarefree hd] at this
  · intro h p hp
    exact (Nat.dvd_of_mem_primeFactors hp).trans h

theorem toNat_mod_eq (n p : ℕ) : Int.toNat ((n : ℤ) % (p : ℤ)) = n % p := by
  rw [← Int.natCast_mod, Int.toNat_natCast]

/-- Mertens: `∏_{p ≤ x} (1 - 1/p) ≤ K / log x` for `x ≥ 2`. -/
theorem mertens_prod_le : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
    ∏ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) ≤
      K / Real.log x := by
  obtain ⟨C₃, hC₃⟩ := Mertens.E₃.abs_le
  refine ⟨Real.exp (|C₃| / Real.log 2), Real.exp_pos _, fun x hx => ?_⟩
  have hset : (Finset.range (Nat.floor x + 1)).filter Nat.Prime =
      (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
  rw [hset, Mertens.prod_one_minus_div_prime_eq (by linarith)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx : 0 < Real.log x := by linarith
  have hE : Mertens.E₃ x ≤ |C₃| / Real.log 2 := by
    have h1 := hC₃ x hx
    have h2 : Mertens.E₃ x ≤ |Mertens.E₃ x| := le_abs_self _
    have h3 : C₃ / Real.log x ≤ |C₃| / Real.log x :=
      div_le_div_of_nonneg_right (le_abs_self _) hlx.le
    have h4 : |C₃| / Real.log x ≤ |C₃| / Real.log 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) hlog2 hlogx
    linarith
  have hγ : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hE' : Real.exp (Mertens.E₃ x) ≤ Real.exp (|C₃| / Real.log 2) := Real.exp_le_exp.mpr hE
  rw [div_le_div_iff_of_pos_right hlx]
  calc Real.exp (-Real.eulerMascheroniConstant) * Real.exp (Mertens.E₃ x)
      ≤ 1 * Real.exp (|C₃| / Real.log 2) :=
        mul_le_mul hγ hE' (Real.exp_pos _).le zero_le_one
    _ = Real.exp (|C₃| / Real.log 2) := one_mul _


open Classical in
/-- The sieve step: the rough integers of `(x₁, x₂]` (least prime factor above `z ≥ 2`)
number at most `C₀ (X V (1 + 1) + y log y)` with `V = ∏_{p ≤ z} (1 - 1/p)`, for `z < y`. -/
theorem rough_card_le_sieve :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (z y : ℝ) (x₁ x₂ : ℕ), 2 ≤ z → z < y → x₁ < x₂ →
      (((Finset.Ioc x₁ x₂).filter (fun m => z < (m.minFac : ℝ))).card : ℝ) ≤
        ((x₂ : ℝ) - x₁) * (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime,
            (1 - (1 : ℝ) / p)) * (1 + C₀) + C₀ * (y * Real.log y) := by
  obtain ⟨C₀, hC₀, hS⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  refine ⟨C₀, hC₀, fun z y x₁ x₂ hz hzy hx => ?_⟩
  set K : Finset ℤ := (Finset.Ioc x₁ x₂).map Nat.castEmbedding with hK
  set X : ℝ := (x₂ : ℝ) - x₁ with hXdef
  have hX : 0 < X := by
    have : (x₁ : ℝ) < x₂ := by exact_mod_cast hx
    rw [hXdef]; linarith
  have key := hS z y (fun _ => 1) (fun _ => {0}) K X hz hzy hX
    (fun l hl _ => ⟨by simp, by
      have := hl.two_le
      simp only [le_min_iff]; omega, by
      intro c hc; rw [Finset.mem_singleton] at hc; rw [hc]; exact hl.pos⟩)
    (by
      intro d hd _ _
      refine ⟨((K.filter (fun m => ∀ p ∈ d.primeFactors,
          Int.toNat (m % (p : ℤ)) ∈ ({0} : Finset ℕ))).card : ℝ) - X * 1 / d, ?_, by
        simp only [Nat.cast_one, Finset.prod_const_one]; ring⟩
      have hd0 : 0 < d := Nat.pos_of_ne_zero (Squarefree.ne_zero hd)
      have hcard : (K.filter (fun m => ∀ p ∈ d.primeFactors,
          Int.toNat (m % (p : ℤ)) ∈ ({0} : Finset ℕ))).card =
          ((Finset.Ioc x₁ x₂).filter (fun n => d ∣ n)).card := by
        rw [hK, Finset.filter_map, Finset.card_map]
        congr 1
        apply Finset.filter_congr
        intro n _
        simp only [Function.comp, Nat.castEmbedding_apply, toNat_mod_eq, Finset.mem_singleton]
        rw [← forall_pf_dvd_iff hd]
        exact forall_congr' fun p => imp_congr_right fun _ => Nat.dvd_iff_mod_eq_zero.symm
      rw [hcard]
      simp only [Nat.cast_one, Finset.prod_const_one]
      rw [mul_one, hXdef]
      exact card_multiples d x₁ x₂ hd0 hx.le)
  dsimp only at key
  simp only [Nat.cast_one] at key
  set V := ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) with hV
  have hV0 : 0 ≤ V := Finset.prod_nonneg fun p hp => by
    have := (Finset.mem_filter.1 hp).2.two_le
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast this
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hsub : (((Finset.Ioc x₁ x₂).filter (fun m => z < (m.minFac : ℝ))).card : ℝ) ≤
      ((K.filter (fun m => ∀ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime,
        Int.toNat (m % (l : ℤ)) ∉ ({0} : Finset ℕ))).card : ℝ) := by
    rw [hK, Finset.filter_map, Finset.card_map]
    norm_cast
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    simp only [Function.comp, Nat.castEmbedding_apply, toNat_mod_eq, Finset.mem_singleton]
    intro l hl hmod
    rw [Finset.mem_filter, Finset.mem_range] at hl
    have hdvd : l ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.1 hn.1).1; omega
    have h1 : n.minFac ≤ l := Nat.minFac_le_of_dvd hl.2.two_le hdvd
    have h2 : (l : ℝ) ≤ z := by
      have : l ≤ Nat.floor z := by omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
    have : (n.minFac : ℝ) ≤ z := (Nat.cast_le.2 h1).trans h2
    linarith [hn.2]
  have hs : Real.exp (-(Real.log y / Real.log z)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    apply div_nonneg
    · exact Real.log_nonneg (by linarith)
    · exact Real.log_nonneg (by linarith)
  have hab := (abs_le.1 key).2
  have hXV : 0 ≤ X * V := mul_nonneg hX.le hV0
  have : X * V * Real.exp (-(Real.log y / Real.log z)) ≤ X * V := by
    simpa using mul_le_mul_of_nonneg_left hs hXV
  nlinarith

/-- `2 x ≤ exp (c x)` for `x ≥ 8 / c ^ 2`. -/
theorem two_mul_le_exp {c x : ℝ} (hc : 0 < c) (hx : 8 / c ^ 2 ≤ x) (hx0 : 0 ≤ x) :
    2 * x ≤ Real.exp (c * x) := by
  have h1 : (c * x) ^ 2 / 2 ≤ Real.exp (c * x) := by
    have := Real.pow_div_factorial_le_exp (x := c * x) (by positivity) 2
    simpa using this
  have h2 : 8 ≤ c ^ 2 * x := by
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ c ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  nlinarith [sq_nonneg (c * x)]

/-- **Rough integers in an interval.**  For `M ≥ N^δ`, an interval `(x₁, x₂]` of length at
most `M` contains `O(M / L^ζ)` integers whose least prime factor exceeds `exp(L^ζ)`. -/
theorem rough_count (ζ δ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ M x₁ x₂ : ℕ,
      (N : ℝ) ^ δ ≤ (M : ℝ) → x₂ ≤ x₁ + M →
      (((Finset.Ioc x₁ x₂).filter
          (fun m => Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ))).card : ℝ) ≤
        C * (M : ℝ) * Real.log (N : ℝ) ^ (-ζ) := by
  obtain ⟨C₀, hC₀, hsieve⟩ := rough_card_le_sieve
  obtain ⟨K, hK, hmert⟩ := mertens_prod_le
  have hev := (ev_rpow (4 / δ) ζ 1 hζ1).and ((Filter.eventually_ge_atTop (1 : ℝ)).and
    (Filter.eventually_ge_atTop (8 / (δ / 4) ^ 2)))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K * (1 + C₀) + C₀, by positivity, ⌈Real.exp L₀⌉₊ + 1, ?_⟩
  intro N hN M x₁ x₂ hM hx
  set L := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hLL₀ : L₀ ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    have h1 : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp L₀⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ N)
    linarith
  obtain ⟨hrp, hL1, hL8⟩ := hL₀ L hLL₀
  rw [Real.rpow_one] at hrp
  have hL0 : 0 < L := by linarith
  have hLz1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL1 hζ0.le
  have hLzL : L ^ ζ ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
    rwa [Real.rpow_one] at this
  have hLzpos : 0 < L ^ ζ := by linarith
  have hLzδ : L ^ ζ ≤ δ * L / 4 := by
    have : 4 / δ * L ^ ζ = 4 * L ^ ζ / δ := by ring
    rw [this, div_le_iff₀ hδ] at hrp
    linarith
  have hneg : L ^ (-ζ) = 1 / L ^ ζ := by rw [Real.rpow_neg hL0.le, one_div]
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos δ) hM
  -- the auxiliary `v = M^(1/4)`
  set v : ℝ := (M : ℝ) ^ ((1 : ℝ) / 4) with hvdef
  have hvpos : 0 < v := Real.rpow_pos_of_pos hM0 _
  have hv4 : v ^ 4 = (M : ℝ) := by
    rw [hvdef, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  have hvlo : Real.exp (δ / 4 * L) ≤ v := by
    have h1 : ((N : ℝ) ^ δ) ^ ((1 : ℝ) / 4) ≤ v :=
      Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hM (by norm_num)
    have h2 : ((N : ℝ) ^ δ) ^ ((1 : ℝ) / 4) = Real.exp (δ / 4 * L) := by
      rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos, hLdef]
      congr 1; ring
    linarith
  have h2L : 2 * L ≤ v :=
    (two_mul_le_exp (by positivity) hL8 hL0.le).trans hvlo
  set z : ℝ := Real.exp (L ^ ζ) with hzdef
  set y : ℝ := v ^ 2 with hydef
  have hz2 : 2 ≤ z := by
    have := Real.add_one_le_exp (L ^ ζ)
    rw [hzdef]; linarith
  have hzy : z < y := by
    have h1 : z < Real.exp (δ / 4 * L) ^ 2 := by
      rw [hzdef, ← Real.exp_nat_mul]
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith
    have h2 : Real.exp (δ / 4 * L) ^ 2 ≤ v ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hvlo 2
    linarith
  have hylog : y * Real.log y ≤ (M : ℝ) * (1 / L ^ ζ) := by
    have hlogv : Real.log v ≤ v := by
      have := Real.log_le_sub_one_of_pos hvpos; linarith
    have hly : Real.log y = 2 * Real.log v := by rw [hydef, Real.log_pow]; push_cast; ring
    rw [hly, ← hv4]
    have hkey : 2 * L ^ ζ ≤ v := by linarith
    rw [mul_one_div, le_div_iff₀ hLzpos]
    have hv0 : 0 ≤ v ^ 2 := by positivity
    calc v ^ 2 * (2 * Real.log v) * L ^ ζ ≤ v ^ 2 * (2 * v) * L ^ ζ := by
          gcongr
      _ = v ^ 3 * (2 * L ^ ζ) := by ring
      _ ≤ v ^ 3 * v := by gcongr
      _ = v ^ 4 := by ring
  rcases le_or_gt x₂ x₁ with hle | hlt
  · have : (Finset.Ioc x₁ x₂) = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, hneg]
    positivity
  have hmain := hsieve z y x₁ x₂ hz2 hzy hlt
  have hV := hmert z hz2
  have hlogz : Real.log z = L ^ ζ := by rw [hzdef, Real.log_exp]
  rw [hlogz] at hV
  set V := ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) with hVdef
  have hV0 : 0 ≤ V := Finset.prod_nonneg fun p hp => by
    have := (Finset.mem_filter.1 hp).2.two_le
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast this
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hX0 : 0 ≤ (x₂ : ℝ) - x₁ := by
    have : (x₁ : ℝ) ≤ x₂ := by exact_mod_cast hlt.le
    linarith
  have hXM : (x₂ : ℝ) - x₁ ≤ M := by
    have : (x₂ : ℝ) ≤ x₁ + M := by exact_mod_cast hx
    linarith
  have hXV : ((x₂ : ℝ) - x₁) * V ≤ M * (K / L ^ ζ) :=
    mul_le_mul hXM hV hV0 hM0.le
  rw [hneg]
  calc _ ≤ ((x₂ : ℝ) - x₁) * V * (1 + C₀) + C₀ * (y * Real.log y) := hmain
    _ ≤ M * (K / L ^ ζ) * (1 + C₀) + C₀ * ((M : ℝ) * (1 / L ^ ζ)) := by
        gcongr
    _ = (K * (1 + C₀) + C₀) * (M : ℝ) * (1 / L ^ ζ) := by ring

end KcSec10.RoughSieve
