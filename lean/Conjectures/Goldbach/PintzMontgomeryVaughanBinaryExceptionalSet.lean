import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Main
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet
import Conjectures.Goldbach.RhShortIntervalLarge

open Finset Filter

private lemma pintz_log_bound (k : ℕ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^k ≤ d*x^b := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (k:ℝ) hb).bound hd,
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hx) k),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) b)] using h

theorem Conjectures.Goldbach.PintzMontgomeryVaughanBinaryExceptionalSet : (letI := Classical.propDecidable;
(∃ C_ex : ℝ, 0 < C_ex ∧
  ∀ (X : ℝ), 6 ≤ X →
    (((Finset.Icc 6 ⌊X⌋₊).filter (fun m : ℕ =>
        m % 2 = 0 ∧
        ¬∃ p₁ ∈ Finset.Icc 3 m, ∃ p₂ ∈ Finset.Icc 3 m,
          p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = m)).card : ℝ) ≤
      C_ex * (X ^ ((18 : ℝ) / 25))) ∧
(∀ (ε : ℝ), 0 < ε →
  ∃ X₀ : ℝ, 4 ≤ X₀ ∧
    ∀ (X : ℝ), X₀ ≤ X →
      ∃ p₁ ∈ Finset.Icc 2 ⌊X + (X ^ (((7 : ℝ) / 72) + ε))⌋₊,
        ∃ p₂ ∈ Finset.Icc 2 ⌊X + (X ^ (((7 : ℝ) / 72) + ε))⌋₊,
          p₁.Prime ∧ p₂.Prime ∧
          X < ((p₁ + p₂ : ℕ) : ℝ) ∧
          ((p₁ + p₂ : ℕ) : ℝ) ≤ X + (X ^ (((7 : ℝ) / 72) + ε)))) := by
  classical
  constructor
  · obtain ⟨C,hC,N,hN⟩ := GoldbachSquareRootLog.goldbach_exception_count LFunction_eq_zero_re
    obtain ⟨T,hT⟩ := eventually_atTop.mp (pintz_log_bound 4
      (show (0:ℝ) < 11/50 by norm_num) zero_lt_one)
    obtain ⟨B,hB⟩ := exists_nat_ge (max T (N:ℝ))
    refine ⟨max C (B+1:ℝ), lt_of_lt_of_le hC (le_max_left ..), ?_⟩
    intro X hX
    let n := ⌊X⌋₊
    let F := (Icc 6 n).filter (fun m : ℕ => m % 2 = 0 ∧
      ¬∃ p ∈ Icc 3 m, ∃ q ∈ Icc 3 m, p.Prime ∧ q.Prime ∧ p+q=m)
    convert_to (F.card : ℝ) ≤ max C (B+1:ℝ) * X^(18/25:ℝ) using 1
    · congr 2
      ext m
      simp [F, n]
    have hx0 : 0 < X := by linarith
    have hnX : (n:ℝ) ≤ X := Nat.floor_le hx0.le
    by_cases hlarge : B ≤ n
    · have hnb : max T (N:ℝ) ≤ n := hB.trans (by exact_mod_cast hlarge)
      have hnN : N ≤ n := by exact_mod_cast (le_max_right T (N:ℝ)).trans hnb
      have hlog := hT n ((le_max_left ..).trans hnb)
      rw [one_mul] at hlog
      have hsub : F ⊆ (Icc 4 n).filter (fun m : ℕ => Even m ∧
          ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) := by
        intro m hm
        simp only [F, mem_filter] at hm
        obtain ⟨hm,hpar,hno⟩ := hm
        obtain ⟨hm6,hmn⟩ := mem_Icc.mp hm
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hmn⟩, Nat.even_iff.mpr hpar, ?_⟩
        rintro ⟨p,q,hp,hq,hs⟩
        have hp2 := hp.two_le
        have hq2 := hq.two_le
        have hp' := hp.eq_two_or_odd
        have hq' := hq.eq_two_or_odd
        exact hno ⟨p,mem_Icc.mpr ⟨by omega,by omega⟩,q,mem_Icc.mpr ⟨by omega,by omega⟩,hp,hq,hs⟩
      have hpow : Real.sqrt n * (n:ℝ)^(11/50:ℝ) = (n:ℝ)^(18/25:ℝ) := by
        have hnpos : 0 < n := by
          change 0 < ⌊X⌋₊
          exact Nat.floor_pos.mpr (by linarith)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by exact_mod_cast hnpos)]
        norm_num
      calc
        _ ≤ _ := (show (F.card : ℝ) ≤ _ by exact_mod_cast card_le_card hsub)
        _ ≤ _ := hN n hnN
        _ ≤ C * Real.sqrt n * (n:ℝ)^(11/50:ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = C * (n:ℝ)^(18/25:ℝ) := by rw [mul_assoc,hpow]
        _ ≤ _ := mul_le_mul (le_max_left ..) (Real.rpow_le_rpow (by positivity) hnX (by norm_num))
          (by positivity) (le_trans hC.le (le_max_left ..))
    · have hn : F.card ≤ B+1 := by
        have h := card_le_card (show F ⊆ Icc 6 n by
          intro m hm; simp only [F, mem_filter] at hm; exact hm.1)
        rw [Nat.card_Icc] at h
        omega
      have h1 : (1:ℝ) ≤ X^(18/25:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      exact (show (F.card : ℝ) ≤ (B:ℝ)+1 by exact_mod_cast hn).trans
        ((le_max_right ..).trans (le_mul_of_one_le_right ((hC.le).trans (le_max_left ..)) h1))
  · intro ε hε
    let a := (7:ℝ)/72 + ε
    obtain ⟨T,hT⟩ := eventually_atTop.mp (pintz_log_bound 2
      (show 0 < a by dsimp [a]; linarith) (show (0:ℝ) < 1/123 by norm_num))
    let L : ℝ := 1100000000000000000
    refine ⟨max L T, (show 4 ≤ L by norm_num [L]).trans (le_max_left ..), ?_⟩
    intro X hX
    have hx := (le_max_left L T).trans hX
    obtain ⟨p,q,hp,hq,_,_,hlo,hhi⟩ :=
      Conjectures.Goldbach.RhShortIntervalLarge riemannHypothesis X hx
    have hlog := hT X ((le_max_right L T).trans hX)
    have hs : ((p+q:ℕ):ℝ) ≤ X + X^a := by linarith
    have hfloor : p+q ≤ ⌊X+X^a⌋₊ := Nat.le_floor hs
    exact ⟨p,mem_Icc.mpr ⟨hp.two_le,(Nat.le_add_right p q).trans hfloor⟩,
      q,mem_Icc.mpr ⟨hq.two_le,(Nat.le_add_left q p).trans hfloor⟩,
      hp,hq,hlo,hs⟩
