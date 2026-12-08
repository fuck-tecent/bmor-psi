import Mathlib
import Conjectures.Erdos.P731.Part06
import Conjectures.Erdos.P731.Part07
import Conjectures.Erdos.P731.Part12
import Conjectures.Erdos.P731.Part17
import Conjectures.Erdos.P731.Part23

/-
Adapted from ericlisg/erdos731 (arXiv:2606.29062),
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications notice (Apache-2.0 Section 4(b)):
Bundled into <= 64 helper modules under Conjectures.Erdos.P731,
sanitized comments/options for Goldbach static checks, and adapted to compiler 4.36.0.
-/

-- === Erdos731.StripVariance ===
section
/-!
# The exact carry-free strip event (toward front (A), `thm:strip-variance`)

This file develops the *exact strip event* identity that underlies the
moving-base strip variance theorem (`sec:strip`, `eq:exact-strip-event`,
`eq:carryfree`).

The paper's Kummer/Legendre digit description (`eq:carryfree`) states that a
prime `p` fails to divide the central binomial coefficient `B_n` exactly when
every base-`p` digit of `n` lies below `p/2`; equivalently
`2·(n mod p^j) < p^j` for every `j ≥ 1`.  On the dyadic block `X ≤ n < 2X`,
once `p^{d+1} > 4X` (which holds for the strip primes by
`prop:parameter-ledger`), all conditions above level `d` are automatic, so the
missing-prime event becomes the *carry-free strip identity*

  `p ∤ B_n  ↔  ∀ 1 ≤ j ≤ d,  2·(n mod p^j) < p^j     (X ≤ n < 2X).`

These are the exact support facts feeding the strip minorant `w_p` and the
counter `S_d` of `thm:strip-variance`.
-/

namespace Erdos731

open scoped BigOperators
open Classical

/-
**Carry-free description via residues (all levels).**
A prime `p` fails to divide `B n` exactly when `2·(n mod p^j) < p^j` for every
`j ≥ 1`.  This is the `mod p^j` form of the paper's `eq:carryfree`, equivalent to
'every base-`p` digit of `n` is `< p/2`'.
-/
lemma prime_not_dvd_B_iff_mod {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ (p ∣ B n) ↔ ∀ j, 1 ≤ j → 2 * (n % p ^ j) < p ^ j := by
  constructor <;> intro h <;> simp_all +decide [ Nat.dvd_iff_mod_eq_zero ];
  · -- By definition of $B$, we know that if $p \nmid B n$, then every base-$p$ digit of $n$ is less than $p/2$.
    have h_digits : ∀ d ∈ Nat.digits p n, 2 * d < p := by
      exact Erdos731.prime_not_dvd_centralBinom_iff_digits hp n |>.1 ( by simpa [ Nat.dvd_iff_mod_eq_zero ] using h );
    intro j hj
    have h_mod : n % p ^ j = Nat.ofDigits p ((Nat.digits p n).take j) := by
      conv_lhs => rw [ ← Nat.ofDigits_digits p n ];
      have h_digits_mod : ∀ (L : List ℕ), Nat.ofDigits p L % p ^ j = Nat.ofDigits p (List.take j L) % p ^ j := by
        intro L; rw [ ← List.take_append_drop j L, Nat.ofDigits_append ] ; norm_num [ Nat.add_mod, Nat.mul_mod, Nat.pow_add ] ;
        cases le_total j L.length <;> simp_all +decide;
        simp +decide [ List.drop_eq_nil_of_le ‹_› ];
      rw [ h_digits_mod, Nat.mod_eq_of_lt ];
      refine' Nat.ofDigits_lt_base_pow_length _ _ |> lt_of_lt_of_le <| Nat.pow_le_pow_right hp.pos <| List.length_take_le _ _;
      · exact hp.one_lt;
      · exact fun x hx => Nat.digits_lt_base hp.one_lt <| List.mem_of_mem_take hx;
    -- By induction on $j$, we can show that $2 * \text{ofDigits } p (L) < p^j$ for any list $L$ of length $j$ where each element is less than $p/2$.
    have h_ind : ∀ j : ℕ, ∀ L : List ℕ, L.length = j → (∀ d ∈ L, 2 * d < p) → 2 * Nat.ofDigits p L < p ^ j := by
      intros j L hj hL; induction' L with d L ih generalizing j <;> simp_all +decide [ Nat.ofDigits ] ;
      · aesop;
      · rw [ ← hj, pow_succ' ] ; nlinarith [ hp.two_le ];
    specialize h_ind ( List.length ( List.take j ( Nat.digits p n ) ) ) ( List.take j ( Nat.digits p n ) ) ; simp_all +decide [ List.length_take ];
    exact lt_of_lt_of_le ( h_ind fun d hd => h_digits d <| List.mem_of_mem_take hd ) ( Nat.pow_le_pow_right hp.pos <| min_le_left _ _ );
  · convert prime_not_dvd_centralBinom_iff_digits hp n |>.2 _ using 1;
    · rw [ Nat.dvd_iff_mod_eq_zero ];
    · intro d hd
      obtain ⟨k, hk⟩ : ∃ k, d = (n / p ^ k) % p := by
        have := @Nat.strong_induction_on ( fun n => ∀ d ∈ Nat.digits p n, ∃ k, d = ( n / p ^ k ) % p ) n ( fun n ih => ?_ ) d hd;
        · exact this;
        · rcases p with ( _ | _ | p ) <;> rcases n with ( _ | _ | n ) <;> simp_all +decide [ Nat.div_eq_of_lt ];
          · exact ⟨ 0, by norm_num ⟩;
          · refine' ⟨ ⟨ 0, _ ⟩, _ ⟩ <;> norm_num;
            exact fun a ha => ih _ ( Nat.div_le_of_le_mul <| by nlinarith ) _ ha |> fun ⟨ k, hk ⟩ => ⟨ k + 1, by simp +decide [ Nat.pow_succ', ← Nat.div_div_eq_div_mul, hk ] ⟩;
      specialize h ( k + 1 ) ; simp_all +decide [ pow_succ ];
      rw [ ← Nat.mod_add_div n ( p ^ k * p ) ] at *; simp_all +decide ;
      norm_num [ Nat.add_mul_div_left, Nat.mul_assoc, Nat.mul_div_assoc, hp.pos ] at *;
      rw [ Nat.mod_eq_of_lt ( show n % ( p ^ k * p ) / p ^ k < p from Nat.div_lt_of_lt_mul <| by nlinarith [ pow_pos hp.pos k ] ) ] ; nlinarith [ pow_pos hp.pos k, Nat.div_mul_le_self ( n % ( p ^ k * p ) ) ( p ^ k ) ] ;

/-
**The exact carry-free strip identity on the block.**
For `X ≤ n < 2X` and a prime `p` with `p^{d+1} > 4X` (the strip regime of
`prop:parameter-ledger`), the missing-prime event `p ∤ B_n` is determined by the
first `d` residue conditions only — all higher levels are automatic since
`2n < 4X ≤ p^{d+1}`.  This is `eq:exact-strip-event`.
-/
lemma strip_carryfree_iff {p : ℕ} (hp : p.Prime) {d X n : ℕ}
    (hn₁ : X ≤ n) (hn₂ : n < 2 * X) (hd : 4 * X ≤ p ^ (d + 1)) :
    ¬ (p ∣ B n) ↔ ∀ j, 1 ≤ j → j ≤ d → 2 * (n % p ^ j) < p ^ j := by
  rw [ prime_not_dvd_B_iff_mod hp n ];
  refine' ⟨ fun h j hj₁ hj₂ => h j hj₁, fun h j hj₁ => _ ⟩;
  by_cases hj₂ : j ≤ d;
  · exact h j hj₁ hj₂;
  · rw [ Nat.mod_eq_of_lt ];
    · exact lt_of_lt_of_le ( by linarith ) ( Nat.pow_le_pow_right hp.pos ( not_le.mp hj₂ ) |> le_trans hd );
    · exact lt_of_lt_of_le ( show n < p ^ ( d + 1 ) by linarith ) ( Nat.pow_le_pow_right hp.pos ( by linarith ) )

/-- **Support of a strip nondivisor.**  If a prime `p` fails to divide `B n`,
then the least nondivisor `A n` is at most `p`.  This is the containment
`{p ∤ B_n} ⊆ {A ≤ p}` used for the lower-edge minorant support. -/
lemma A_le_of_not_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (h : ¬ p ∣ B n) :
    A n ≤ p :=
  A_min n ⟨hp.pos, h⟩

/-- **Upper-edge divisibility.**  If `A n > y` and a prime `p` satisfies
`p ≤ y`, then `p ∣ B n`.  Contrapositive of `A_le_of_not_dvd`: on the upper
event every strip prime divides `B n`, so the strip counter vanishes there. -/
lemma dvd_of_A_gt {p : ℕ} (hp : p.Prime) {n : ℕ} {y : ℝ}
    (hpy : (p : ℝ) ≤ y) (h : y < (A n : ℝ)) : p ∣ B n := by
  by_contra hnd
  have : (A n : ℝ) ≤ (p : ℝ) := by exact_mod_cast A_le_of_not_dvd hp hnd
  linarith

/-
**Prime count in a fixed-ratio interval (from the Prime Number Theorem).**
For any fixed ratio `ρ > 1`, `(π(⌊ρY⌋) - π(⌊Y⌋))·log Y / Y → ρ - 1` as `Y → ∞`.
With `Y = P_-` and `ρ = P_+/P_-`, this is the paper's `lem:strip-prime-count`
(`eq:strip-prime-count`): the strip `𝒫_d = (P_-, P_+]` has
`(1 - 2^{-(β-α)} + o(1))·P_+/log P_+` primes.  It is the PNT input the strip
variance theorem consumes for the strip size.
-/
lemma strip_prime_count_tendsto (ρ : ℝ) (hρ : 1 < ρ) :
    Filter.Tendsto
      (fun Y : ℝ => ((Nat.primeCounting ⌊ρ * Y⌋₊ : ℝ) - (Nat.primeCounting ⌊Y⌋₊ : ℝ))
        * Real.log Y / Y) Filter.atTop (nhds (ρ - 1)) := by
  -- By the Prime Number Theorem, we know that $\frac{\pi(x) \log x}{x} \to 1$ as $x \to \infty$.
  have h_pnt : Filter.Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) Filter.atTop (nhds 1) := by
    convert RequestProject.PNT.tendsto_primeCounting_mul_log_div_id using 1;
  -- We can use the fact that the difference of limits holds under certain conditions.
  have h_diff : Filter.Tendsto (fun Y => ((Nat.primeCounting ⌊ρ * Y⌋₊ : ℝ) * Real.log (ρ * Y) / (ρ * Y)) * (ρ * (Real.log Y / Real.log (ρ * Y))) - (Nat.primeCounting ⌊Y⌋₊ : ℝ) * Real.log Y / Y) Filter.atTop (nhds (1 * ρ - 1)) := by
    refine' Filter.Tendsto.sub _ ( h_pnt );
    refine' Filter.Tendsto.mul _ _;
    · exact h_pnt.comp <| Filter.tendsto_id.const_mul_atTop <| by positivity;
    · -- We can use the fact that $\frac{\log Y}{\log (\rho Y)} = \frac{\log Y}{\log \rho + \log Y} = \frac{1}{1 + \frac{\log \rho}{\log Y}}$.
      suffices h_log_ratio : Filter.Tendsto (fun Y => 1 / (1 + Real.log ρ / Real.log Y)) Filter.atTop (nhds 1) by
        simpa using Filter.Tendsto.const_mul ρ ( h_log_ratio.congr' ( by filter_upwards [ Filter.eventually_gt_atTop 1 ] with x hx using by rw [ one_add_div ( ne_of_gt <| Real.log_pos hx ) ] ; rw [ div_div_eq_mul_div ] ; rw [ Real.log_mul ( by positivity ) ( by positivity ) ] ; ring ) );
      have hratio : Filter.Tendsto (fun Y : ℝ => Real.log ρ / Real.log Y) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      have hden := (tendsto_const_nhds (x := (1 : ℝ))).add hratio
      rw [add_zero] at hden
      have hInv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
      change Filter.Tendsto (fun Y : ℝ => 1 / (1 + Real.log ρ / Real.log Y))
        Filter.atTop (nhds ((1 : ℝ) / 1)) at hInv
      simpa only [div_one] using hInv
  refine' h_diff.congr' _ |> fun h => h.trans _;
  · filter_upwards [ Filter.eventually_gt_atTop 0, Filter.eventually_gt_atTop 1 ] with Y hy₁ hy₂;
    field_simp;
    rw [ mul_div_cancel_right₀ _ ( ne_of_gt ( Real.log_pos ( by nlinarith ) ) ) ];
  · norm_num

/-- **The analytic conclusions of the strip variance theorem** (two-edge form).
See the module docstring; this packages `eq:strip-mean`, `eq:strip-var`,
`eq:M-asymp` in the two applications made in the proof of `thm:main`. -/
def StripVarianceAnalytic : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (∃ (S : ℕ → ℝ) (Md : ℝ), (∀ n, 0 ≤ S n) ∧
          {n | 0 < S n} ⊆ eventAle (calF X * Real.exp (-z)) ∧
          0 < Md ∧ Md ≤ 1 ∧
          (1/2) * Md ≤ avg X S ∧
          avg X (fun n => (S n) ^ 2) ≤ C * Md ∧
          (1/4) * Real.exp (-2 * z) ≤ Md) ∧
      (∃ (T : ℕ → ℝ) (Md' : ℝ), (∀ n, 0 ≤ T n) ∧
          eventAgt (calF X * Real.exp z) ⊆ {n | T n = 0} ∧
          1 ≤ Md' ∧
          avg X (fun n => (T n - Md') ^ 2) ≤ C * Md' ∧
          (1/4) * Real.exp (2 * z) ≤ Md')

/-
If a nonnegative function has positive block average, its square also has
positive block average.
-/
lemma avg_sq_pos_of_avg_pos {X : ℕ} (hX : 1 ≤ X) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (h : 0 < avg X f) :
    0 < avg X (fun n => (f n) ^ 2) := by
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hsum : 0 < ∑ n ∈ Finset.Ico X (2 * X), f n := by
    have := h; rw [avg, lt_div_iff₀ hXR] at this; simpa using this
  obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
  have hpos : 0 < ∑ n ∈ Finset.Ico X (2 * X), (f n) ^ 2 :=
    lt_of_lt_of_le (pow_pos (lt_of_le_of_ne (hf i) (Ne.symm hi')) 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg (f j)) hi)
  rw [avg, lt_div_iff₀ hXR]; simpa using hpos

/-
**The strip variance moments follow from the analytic strip estimates.**
-/
theorem stripVarianceMoments_of_analytic (h : StripVarianceAnalytic) :
    StripVarianceMoments := by
  obtain ⟨ C, hC, h ⟩ := h;
  refine' ⟨ 1 / ( 16 * C ), 4 * C, _, _, _ ⟩ <;> norm_num [ hC ];
  intro z hz
  obtain ⟨ X₀, hX₀ ⟩ := h z hz
  use X₀
  intro X hX₁ hX₂
  obtain ⟨ ⟨ S, Md, hS₀, hS₁, hMd₀, hMd₁, hmean, hsecond, hsaddle ⟩, ⟨ T, Md', hT₀, hT₁, hMd'₀, hvar, hsaddle' ⟩ ⟩ := hX₀ X hX₁ hX₂;
  refine' ⟨ ⟨ S, hS₀, hS₁, _, _ ⟩, T, Md', by linarith, hT₁, _ ⟩;
  · exact avg_sq_pos_of_avg_pos hX₂ hS₀ ( by linarith );
  · rw [ le_div_iff₀ ] <;> try nlinarith [ avg_sq_pos_of_avg_pos hX₂ hS₀ ( by linarith ) ];
    refine' le_trans ( mul_le_mul_of_nonneg_left hsecond <| by positivity ) _;
    refine' le_trans _ ( pow_le_pow_left₀ ( by positivity ) hmean 2 ) ; ring_nf ; norm_num [ hC.ne' ];
    rw [ show - ( z * 2 ) = -2 * z by ring ] ; nlinarith [ Real.exp_pos ( -2 * z ) ] ;
  · rw [ div_le_iff₀ ] <;> try positivity;
    refine' le_trans hvar _;
    rw [ Real.exp_neg ];
    field_simp;
    linarith

/-- **The two-sided mesoscopic tail probabilities** (the clean form of
`thm:main`'s conclusion at the strip scale).  There is an absolute constant
`K > 0` such that, for every fixed `z ≥ 1` and all sufficiently large `X`:

* **lower-edge lower bound** (Paley–Zygmund output of `thm:strip-variance`):
  the lower event `{A ≤ 𝓕_X e^{-z}}` has block-probability at least
  `(1/4) e^{-2z}`;
* **upper-edge upper bound** (Chebyshev output of `thm:strip-variance`):
  the upper event `{A > 𝓕_X e^{z}}` has block-probability at most `K e^{-2z}`.

This is exactly the probabilistic content that the strip variance produces, with
the second-moment packaging stripped away. -/
def StripTailBounds : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ z : ℝ, 1 ≤ z → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → 1 ≤ X →
      (1/4) * Real.exp (-2 * z) ≤ PP X (eventAle (calF X * Real.exp (-z))) ∧
      PP X (eventAgt (calF X * Real.exp z)) ≤ K * Real.exp (-2 * z)

/-- **`PP` is at most `1`.**  Complementary events partition the block. -/
lemma PP_le_one {X : ℕ} (hX : 1 ≤ X) (E : Set ℕ) : PP X E ≤ 1 := by
  have := PP_add_compl X hX E
  have := PP_nonneg X Eᶜ
  linarith

/-- **Constant multiple of the block average.** -/
lemma avg_const_mul (X : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg X (fun n => c * f n) = c * avg X f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

/-
**Reduction of the analytic strip estimates to the two-sided tail
probabilities.**  Using the *indicator* minorants
`S = 𝟙_{A ≤ 𝓕 e^{-z}}` and `T = ((1/4)e^{2z}) · 𝟙_{A ≤ 𝓕 e^{z}}`, the
second-moment conclusions of `StripVarianceAnalytic` reduce to the two-sided
tail bounds `StripTailBounds`.  (For the indicator `S`, `avg S = avg S² = Md`
with `Md` the lower-event probability, so the Paley–Zygmund ratio is exactly
`Md`; for `T`, the variance around its mean is `Md'² · PP(upper event)`.)
-/
theorem stripVarianceAnalytic_of_stripTailBounds (h : StripTailBounds) :
    StripVarianceAnalytic := by
  obtain ⟨ K, hK₀, hK ⟩ := h;
  refine' ⟨ 1 + K / 4, by linarith, fun z hz => _ ⟩;
  obtain ⟨ X₀, hX₀ ⟩ := hK z hz;
  refine' ⟨ X₀, fun X hX₁ hX₂ => ⟨ _, _ ⟩ ⟩;
  · refine' ⟨ fun n => if n ∈ eventAle ( calF X * Real.exp ( -z ) ) then 1 else 0, PP X ( eventAle ( calF X * Real.exp ( -z ) ) ), _, _, _, _, _ ⟩ <;> norm_num;
    · exact fun n => by split_ifs <;> norm_num;
    · grind;
    · exact lt_of_lt_of_le ( by positivity ) ( hX₀ X hX₁ hX₂ |>.1 );
    · exact PP_le_one hX₂ _;
    · rw [ ← PP_eq_avg_indicator ];
      exact ⟨ mul_le_of_le_one_left ( by exact le_trans ( by positivity ) ( hX₀ X hX₁ hX₂ |>.1 ) ) ( by norm_num ), le_mul_of_one_le_left ( by exact le_trans ( by positivity ) ( hX₀ X hX₁ hX₂ |>.1 ) ) ( by linarith ), by simpa using hX₀ X hX₁ hX₂ |>.1 ⟩;
  · refine' ⟨ fun n => if n ∈ eventAle ( calF X * Real.exp z ) then ( 1 / 4 ) * Real.exp ( 2 * z ) else 0, ( 1 / 4 ) * Real.exp ( 2 * z ), _, _, _, _, _ ⟩ <;> norm_num;
    · intro n; split_ifs <;> positivity;
    · exact fun n hn => fun hn' => hn.out.not_ge hn'.out;
    · have := Real.exp_one_gt_d9.le ; norm_num1 at * ; rw [ show 2 * z = 1 + ( 2 * z - 1 ) by ring, Real.exp_add ] ; nlinarith [ Real.add_one_le_exp ( 2 * z - 1 ), Real.exp_pos ( 2 * z - 1 ) ];
    · -- Simplify the expression inside the average.
      have h_simp : avg X (fun n => ((if n ∈ eventAle (calF X * Real.exp z) then 1 / 4 * Real.exp (2 * z) else 0) - 1 / 4 * Real.exp (2 * z)) ^ 2) = (1 / 4 * Real.exp (2 * z)) ^ 2 * PP X (eventAgt (calF X * Real.exp z)) := by
        have h_var : avg X (fun n => ((if n ∈ eventAle (calF X * Real.exp z) then 1 / 4 * Real.exp (2 * z) else 0) - 1 / 4 * Real.exp (2 * z)) ^ 2) = avg X (fun n => (1 / 4 * Real.exp (2 * z)) ^ 2 * (if n ∈ eventAgt (calF X * Real.exp z) then 1 else 0)) := by
          congr with n ; split_ifs <;> simp_all +decide [ eventAle, eventAgt ];
          grind;
        rw [ h_var, avg_const_mul ];
        rw [ PP_eq_avg_indicator ];
      refine' h_simp ▸ le_trans ( mul_le_mul_of_nonneg_left ( hX₀ X hX₁ hX₂ |>.2 ) ( by positivity ) ) _;
      ring_nf;
      norm_num [ sq, mul_assoc, mul_comm, mul_left_comm, ← Real.exp_add ];
      positivity

/-- **The full reduction chain.**  The two-sided mesoscopic tail probabilities
`StripTailBounds` imply `MesoscopicTailBounds` (`thm:main`), via
`StripVarianceAnalytic → StripVarianceMoments → MesoscopicTailBounds`.  This makes
precise that the *entire* remaining analytic obligation of the paper is exactly
the two-sided strip tail bounds. -/
theorem mesoscopic_of_stripTailBounds (h : StripTailBounds) :
    MesoscopicTailBounds :=
  mesoscopic_of_stripVariance
    (stripVarianceMoments_of_analytic (stripVarianceAnalytic_of_stripTailBounds h))

end Erdos731
end
