import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart021
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart022
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart023
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart024
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart025

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeIIActualTensorMomentExplicit

namespace AnalyticNumberTheory.LargeSieve

open Finset

open scoped BigOperators

open MathlibNt.SieveTheory.LiuWeight

noncomputable section

private def wu113_divisorTripleSupport (X t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 X).product ((Finset.Icc 1 X).product (Finset.Icc 1 X))).filter
    fun guv => guv.1 * guv.2.1 * guv.2.2 ∣ t

private def wu113_divisorPairToTriple (ab : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let g := Nat.gcd ab.1 ab.2
  (g, ab.1 / g, ab.2 / g)

private lemma wu113_divisorPairToTriple_injective :
    Function.Injective wu113_divisorPairToTriple := by
  intro ab₁ ab₂ h
  rcases ab₁ with ⟨a₁, b₁⟩
  rcases ab₂ with ⟨a₂, b₂⟩
  dsimp [wu113_divisorPairToTriple] at h ⊢
  have hg : Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂ := by
    simpa using congrArg Prod.fst h
  have hu : a₁ / Nat.gcd a₁ b₁ = a₂ / Nat.gcd a₂ b₂ := by
    simpa [hg] using congrArg (fun x => x.2.1) h
  have hv : b₁ / Nat.gcd a₁ b₁ = b₂ / Nat.gcd a₂ b₂ := by
    simpa [hg] using congrArg (fun x => x.2.2) h
  have ha : a₁ = a₂ := by
    have hmul :
        Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) =
          Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) := by
      simpa [hg] using congrArg (fun n => Nat.gcd a₁ b₁ * n) hu
    calc
      a₁ = Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) := by
        symm
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)
      _ = Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) := hmul
      _ = a₂ := by
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
  have hb : b₁ = b₂ := by
    have hmul :
        Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) =
          Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) := by
      simpa [hg] using congrArg (fun n => Nat.gcd a₁ b₁ * n) hv
    calc
      b₁ = Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) := by
        symm
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)
      _ = Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) := hmul
      _ = b₂ := by
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
  simp [ha, hb]

private lemma wu113_divisorPairToTriple_mem
    {X t a b : ℕ} (ht : 0 < t) (htX : t ≤ X)
    (ha : a ∈ t.divisors) (hb : b ∈ t.divisors) :
    wu113_divisorPairToTriple (a, b) ∈ wu113_divisorTripleSupport X t := by
  have hadvd : a ∣ t := (Nat.mem_divisors.mp ha).1
  have hbdvd : b ∣ t := (Nat.mem_divisors.mp hb).1
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos hadvd ht
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbdvd ht
  let g := Nat.gcd a b
  let u := a / g
  let v := b / g
  have hgpos : 0 < g := by
    dsimp [g]
    exact Nat.gcd_pos_of_pos_left b hapos
  have hugt : 0 < u := by
    dsimp [u]
    exact Nat.div_pos (Nat.gcd_le_left b hapos) hgpos
  have hvgt : 0 < v := by
    dsimp [v]
    exact Nat.div_pos (Nat.gcd_le_right a hbpos) hgpos
  have hgle : g ≤ t := Nat.le_of_dvd ht (Nat.dvd_trans (Nat.gcd_dvd_left a b) hadvd)
  have hule : u ≤ t := by
    dsimp [u]
    exact (Nat.div_le_self a g).trans (Nat.le_of_dvd ht hadvd)
  have hvle : v ≤ t := by
    dsimp [v]
    exact (Nat.div_le_self b g).trans (Nat.le_of_dvd ht hbdvd)
  have hlcm : Nat.lcm a b = g * u * v := by
    have hmul : g * Nat.lcm a b = g * (g * u * v) := by
      calc
        g * Nat.lcm a b = a * b := by
          dsimp [g]
          exact Nat.gcd_mul_lcm a b
        _ = (g * u) * (g * v) := by
          dsimp [g, u, v]
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
            Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
        _ = g * (g * u * v) := by ring
    exact Nat.eq_of_mul_eq_mul_left hgpos hmul
  change (g, u, v) ∈ wu113_divisorTripleSupport X t
  refine Finset.mem_filter.mpr ?_
  constructor
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hgpos, hgle.trans htX⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hugt, hule.trans htX⟩,
            Finset.mem_Icc.mpr ⟨hvgt, hvle.trans htX⟩⟩⟩
  · change g * u * v ∣ t
    rw [← hlcm]
    exact Nat.lcm_dvd hadvd hbdvd

private lemma wu113_divisorSquarePrefix_term_le_tripleCount
    {X t : ℕ} (ht : 0 < t) (htX : t ≤ X) :
    ((t.divisors.card : ℝ) ^ 2) ≤
      ∑ g ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, ∑ v ∈ Finset.Icc 1 X,
        if g * u * v ∣ t then (1 : ℝ) else 0 := by
  let S : Finset (ℕ × ℕ) := t.divisors.product t.divisors
  let T : Finset (ℕ × ℕ × ℕ) := wu113_divisorTripleSupport X t
  have himage : S.image wu113_divisorPairToTriple ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨ab, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact wu113_divisorPairToTriple_mem ht htX ha hb
  have hcard : S.card ≤ T.card := by
    calc
      S.card = (S.image wu113_divisorPairToTriple).card := by
        symm
        exact Finset.card_image_of_injective S wu113_divisorPairToTriple_injective
      _ ≤ T.card := Finset.card_le_card himage
  have hsum :
      ((T.card : ℕ) : ℝ) =
        ∑ g ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, ∑ v ∈ Finset.Icc 1 X,
          if g * u * v ∣ t then (1 : ℝ) else 0 := by
    dsimp [T, wu113_divisorTripleSupport]
    simp only [Finset.card_filter, Finset.sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  calc
    ((t.divisors.card : ℝ) ^ 2) = (S.card : ℝ) := by
      simp [S, Finset.card_product, pow_two]
    _ ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ = ∑ g ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, ∑ v ∈ Finset.Icc 1 X,
          if g * u * v ∣ t then (1 : ℝ) else 0 := hsum

theorem liuHarmonic_le_three_log_add_one (X : ℕ) :
    liuHarmonic X ≤ 3 * Real.log (X + 1 : ℕ) := by
  cases X with
  | zero => simp [liuHarmonic_zero]
  | succ n =>
      have h1 : liuHarmonic (n + 1) ≤ 1 + Real.log (n + 1 : ℕ) :=
        liuHarmonic_le_one_add_log (n + 1)
      have hlog : Real.log (n + 1 : ℕ) ≤ Real.log (n + 2 : ℕ) := by
        apply Real.log_le_log
        · positivity
        · exact_mod_cast Nat.succ_le_succ (Nat.le_succ n)
      have htwoThird : (2 / 3 : ℝ) ≤ Real.log (n + 2 : ℕ) := by
        have hbase : (2 / 3 : ℝ) ≤ Real.log (2 : ℝ) := by
          have : (2 * (1 : ℝ) / (1 + 2)) ≤ Real.log (1 + (1 : ℝ)) :=
            Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
          norm_num at this
          simpa using this
        have hmono : Real.log (2 : ℝ) ≤ Real.log (n + 2 : ℕ) := by
          apply Real.log_le_log
          · norm_num
          · exact_mod_cast (show (2 : ℕ) ≤ n + 2 by omega)
        exact hbase.trans hmono
      have hone : (1 : ℝ) ≤ (3 / 2 : ℝ) * Real.log (n + 2 : ℕ) := by
        nlinarith
      have hmain : 1 + Real.log (n + 1 : ℕ) ≤ 3 * Real.log (n + 2 : ℕ) := by
        have : 1 + Real.log (n + 1 : ℕ) ≤
            (3 / 2 : ℝ) * Real.log (n + 2 : ℕ) + Real.log (n + 2 : ℕ) := by
          linarith
        linarith
      exact h1.trans hmain

private theorem sum_dvd_indicator_Icc'
    (R e : ℕ) (he : 0 < e) :
    (∑ r ∈ Finset.Icc 1 R, if e ∣ r then (1 : ℝ) else 0) = (R / e : ℕ) := by
  rw [← Finset.sum_filter]
  rw [sum_multiples_Icc_reindex (R := ℝ) (F := fun _ => (1 : ℝ))
    (k := e) (y := R) he]
  simp

theorem sum_Icc_int_toNat_eq_sum_Icc
    {F : ℕ → ℝ} (X : ℕ) :
    (∑ t ∈ Finset.Icc (1 : ℤ) X, F t.toNat) =
      ∑ n ∈ Finset.Icc 1 X, F n := by
  refine Finset.sum_bij (fun t _ => t.toNat) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc]
    constructor
    · have htpos : 0 < t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_Icc.mp ht).1
      have htcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg htpos.le
      have : (1 : ℤ) ≤ (t.toNat : ℤ) := by
        simpa [htcast] using (Finset.mem_Icc.mp ht).1
      exact_mod_cast this
    · have htpos : 0 < t := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_Icc.mp ht).1
      have htcast : (t.toNat : ℤ) = t := Int.toNat_of_nonneg htpos.le
      exact_mod_cast htcast.trans_le (Finset.mem_Icc.mp ht).2
  · intro t₁ ht₁ t₂ ht₂ h
    have ht₁pos : 0 < t₁ := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_Icc.mp ht₁).1
    have ht₂pos : 0 < t₂ := lt_of_lt_of_le Int.zero_lt_one (Finset.mem_Icc.mp ht₂).1
    exact Int.toNat_of_nonneg ht₁pos.le ▸ Int.toNat_of_nonneg ht₂pos.le ▸ by
      exact_mod_cast h
  · intro n hn
    refine ⟨(n : ℤ), ?_, by simp⟩
    simpa [Finset.mem_Icc] using hn
  · intro t ht
    simp

private theorem wu113_divisorSquarePrefix_eq_nat (X : ℕ) :
    divisorSquarePrefix X =
      ∑ t ∈ Finset.Icc 1 X, ((t.divisors.card : ℝ) ^ 2) := by
  unfold divisorSquarePrefix
  simpa using sum_Icc_int_toNat_eq_sum_Icc
    (F := fun t => ((t.divisors.card : ℝ) ^ 2)) X

private theorem wu113_divisorSquarePrefix_le_cube_harmonic (X : ℕ) :
    divisorSquarePrefix X ≤ (X : ℝ) * liuHarmonic X ^ 3 := by
  rw [wu113_divisorSquarePrefix_eq_nat]
  calc
    (∑ t ∈ Finset.Icc 1 X, ((t.divisors.card : ℝ) ^ 2)) ≤
        ∑ t ∈ Finset.Icc 1 X,
          ∑ g ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, ∑ v ∈ Finset.Icc 1 X,
            if g * u * v ∣ t then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro t ht
      exact wu113_divisorSquarePrefix_term_le_tripleCount
        (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
    _ = ∑ g ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, ∑ v ∈ Finset.Icc 1 X,
          ∑ t ∈ Finset.Icc 1 X, if g * u * v ∣ t then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
    _ = ∑ g ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, ∑ v ∈ Finset.Icc 1 X,
          ((X / (g * u * v) : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro g hg
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      have hgpos : 0 < g := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hg).1
      have hupos : 0 < u := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hu).1
      have hvpos : 0 < v := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hv).1
      exact sum_dvd_indicator_Icc' X (g * u * v)
        (Nat.mul_pos (Nat.mul_pos hgpos hupos) hvpos)
    _ ≤ ∑ g ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, ∑ v ∈ Finset.Icc 1 X,
          (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹ * (v : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro g hg
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      have hgR : (0 : ℝ) < g := by exact_mod_cast (Finset.mem_Icc.mp hg).1
      have huR : (0 : ℝ) < u := by exact_mod_cast (Finset.mem_Icc.mp hu).1
      have hvR : (0 : ℝ) < v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
      have hdiv : ((X / (g * u * v) : ℕ) : ℝ) ≤ (X : ℝ) / (g * u * v) := by
        simpa [Nat.cast_mul, mul_assoc] using
          (Nat.cast_div_le (α := ℝ) (m := X) (n := g * u * v))
      have hfac :
          (X : ℝ) / (g * u * v) =
            (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹ * (v : ℝ)⁻¹ := by
        field_simp [hgR.ne', huR.ne', hvR.ne']
      calc
        ((X / (g * u * v) : ℕ) : ℝ) ≤ (X : ℝ) / (g * u * v) := hdiv
        _ = (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹ * (v : ℝ)⁻¹ := hfac
    _ = (X : ℝ) * liuHarmonic X ^ 3 := by
      let S : Finset ℕ := Finset.Icc 1 X
      let H : ℝ := ∑ n ∈ S, (n : ℝ)⁻¹
      have hinner :
          ∀ g ∈ S,
            (∑ u ∈ S, ∑ v ∈ S,
              (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹ * (v : ℝ)⁻¹) =
              (X : ℝ) * (g : ℝ)⁻¹ * H * H := by
        intro g hg
        calc
          (∑ u ∈ S, ∑ v ∈ S,
              (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹ * (v : ℝ)⁻¹) =
              ∑ u ∈ S, ((X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹) * H := by
                apply Finset.sum_congr rfl
                intro u hu
                simpa [H, mul_assoc] using
                  (show
                    (∑ v ∈ S,
                      (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹ * (v : ℝ)⁻¹) =
                      ((X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹) *
                        ∑ v ∈ S, (v : ℝ)⁻¹ by
                    rw [← Finset.mul_sum])
          _ = (∑ u ∈ S, (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹) * H := by
                rw [← Finset.sum_mul]
          _ = (((X : ℝ) * (g : ℝ)⁻¹) * ∑ u ∈ S, (u : ℝ)⁻¹) * H := by
                simpa [mul_assoc] using congrArg (fun z : ℝ => z * H) <|
                  (show
                    (∑ u ∈ S, (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹) =
                      ((X : ℝ) * (g : ℝ)⁻¹) * ∑ u ∈ S, (u : ℝ)⁻¹ by
                    rw [← Finset.mul_sum])
          _ = (X : ℝ) * (g : ℝ)⁻¹ * H * H := by
                simp [H, mul_assoc]
      calc
        (∑ g ∈ S, ∑ u ∈ S, ∑ v ∈ S,
            (X : ℝ) * (g : ℝ)⁻¹ * (u : ℝ)⁻¹ * (v : ℝ)⁻¹) =
            ∑ g ∈ S, (X : ℝ) * (g : ℝ)⁻¹ * H * H := by
              apply Finset.sum_congr rfl
              intro g hg
              exact hinner g hg
        _ = ∑ g ∈ S, ((X : ℝ) * (g : ℝ)⁻¹) * (H * H) := by
              apply Finset.sum_congr rfl
              intro g hg
              ring
        _ = (∑ g ∈ S, (X : ℝ) * (g : ℝ)⁻¹) * (H * H) := by
              rw [← Finset.sum_mul]
        _ = ((X : ℝ) * ∑ g ∈ S, (g : ℝ)⁻¹) * (H * H) := by
              rw [← Finset.mul_sum]
        _ = (X : ℝ) * H ^ 3 := by
              rw [pow_succ, pow_two]
              ring
        _ = (X : ℝ) * liuHarmonic X ^ 3 := by
              simp [S, H, liuHarmonic]

theorem divisorSquareMomentBound_27 :
    DivisorSquareMomentBound 27 := by
  intro X
  have hH : liuHarmonic X ≤ 3 * Real.log (X + 1 : ℕ) :=
    liuHarmonic_le_three_log_add_one X
  have hH0 : 0 ≤ liuHarmonic X := by
    unfold liuHarmonic
    positivity
  have hpow : liuHarmonic X ^ 3 ≤ (3 * Real.log (X + 1 : ℕ)) ^ 3 :=
    pow_le_pow_left₀ hH0 hH 3
  have hX0 : 0 ≤ (X : ℝ) := by positivity
  calc
    divisorSquarePrefix X ≤ (X : ℝ) * liuHarmonic X ^ 3 :=
      wu113_divisorSquarePrefix_le_cube_harmonic X
    _ ≤ (X : ℝ) * (3 * Real.log (X + 1 : ℕ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hpow hX0
    _ = 27 * (X : ℝ) * Real.log (X + 1 : ℕ) ^ 3 := by ring

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Vaughan.VaughanAllCharacterAnalyticLedger

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def vaughanUnitIntegerCoeff (_ : ℤ) : ℂ := 1

lemma vaughanLambdaCoeff_unit_eq (n : ℤ) :
    vaughanLambdaCoeff vaughanUnitIntegerCoeff n = vonMangoldtIntegerCoeff n := by
  simp [vaughanLambdaCoeff, vaughanUnitIntegerCoeff, vonMangoldtIntegerCoeff]

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVSquareMeanToL1Dyadic

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators

noncomputable section

def nonprincipalPrefixAmplitude
    (b : ℤ → ℂ) (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  Real.sqrt (characterPrefixMaxSquare χ b 0 N)

lemma nonprincipalPrefixAmplitude_nonneg
    (b : ℤ → ℂ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    0 ≤ nonprincipalPrefixAmplitude b N q χ := Real.sqrt_nonneg _

lemma nonprincipalPrefixAmplitude_sq
    (b : ℤ → ℂ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    nonprincipalPrefixAmplitude b N q χ ^ 2 =
      characterPrefixMaxSquare χ b 0 N := by
  apply Real.sq_sqrt
  unfold characterPrefixMaxSquare
  let V := (Finset.range (N + 1)).image
    (fun y => characterPrefixSquare χ b 0 y)
  have hm : V.max' (Finset.image_nonempty.mpr ⟨0, by simp⟩) ∈ V :=
    Finset.max'_mem V _
  rcases Finset.mem_image.mp hm with ⟨y, hy, heq⟩
  rw [← heq]
  unfold characterPrefixSquare
  positivity

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVCharacterOrthogonality

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def lambdaNatCoeff (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ)

def lambdaAPPrefix (y q a : ℕ) : ℂ :=
  ∑ n ∈ (Finset.range (y + 1)).filter
      (fun n : ℕ => (n : ZMod q) = (a : ZMod q)),
    lambdaNatCoeff n

def coprimeLambdaPrefix (y q : ℕ) : ℂ :=
  ∑ n ∈ (Finset.range (y + 1)).filter (fun n => n.Coprime q), lambdaNatCoeff n

def lambdaCharacterPrefix (y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.range (y + 1), lambdaNatCoeff n * χ (n : ZMod q)

theorem lambdaAPPrefix_eq_character_average
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (y : ℕ) :
    lambdaAPPrefix y q a =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          star (χ (a : ZMod q)) * lambdaCharacterPrefix y q χ := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hq))
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  unfold lambdaAPPrefix lambdaCharacterPrefix
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hfactor :
      (∑ χ : DirichletCharacter ℂ q,
        (q.totient : ℂ)⁻¹ *
          (star (χ (a : ZMod q)) * (lambdaNatCoeff n * χ (n : ZMod q)))) =
        (q.totient : ℂ)⁻¹ * lambdaNatCoeff n *
          ∑ χ : DirichletCharacter ℂ q,
            χ (n : ZMod q) * star (χ (a : ZMod q)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    ring
  rw [hfactor, charOrthSum hq]
  by_cases heq : (n : ZMod q) = (a : ZMod q)
  · have hnu : IsUnit (n : ZMod q) := heq ▸ hau
    simp [heq, hau]
    field_simp
  · simp [heq]

theorem lambdaCharacterPrefix_one (y q : ℕ) :
    lambdaCharacterPrefix y q (1 : DirichletCharacter ℂ q) =
      coprimeLambdaPrefix y q := by
  rw [lambdaCharacterPrefix, coprimeLambdaPrefix, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  change lambdaNatCoeff n * (if IsUnit (n : ZMod q) then 1 else 0) =
    if n.Coprime q then lambdaNatCoeff n else 0
  simp only [ZMod.isUnit_iff_coprime, mul_ite, mul_one, mul_zero]

def principalLambdaMainError (y q : ℕ) : ℂ :=
  coprimeLambdaPrefix y q - (y : ℂ)

def lambdaAPMainError (y q a : ℕ) : ℂ :=
  lambdaAPPrefix y q a - (q.totient : ℂ)⁻¹ * (y : ℂ)

theorem lambdaAPMainError_eq_principal_add_nonprincipal
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (y : ℕ) :
    lambdaAPMainError y q a =
      (q.totient : ℂ)⁻¹ * principalLambdaMainError y q +
      (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ nonprincipalCharacters q,
          star (χ (a : ZMod q)) * lambdaCharacterPrefix y q χ := by
  rw [lambdaAPMainError, lambdaAPPrefix_eq_character_average hq ha,
    sum_allCharacters_eq_principal_add_nonprincipal,
    lambdaCharacterPrefix_one]
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hone : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := by
    change (if IsUnit (a : ZMod q) then 1 else 0) = 1
    simp [hau]
  rw [hone, star_one, one_mul]
  unfold principalLambdaMainError
  ring

theorem norm_lambdaAPMainError_le_principal_add_nonprincipal
    {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (y : ℕ) :
    ‖lambdaAPMainError y q a‖ ≤
      (q.totient : ℝ)⁻¹ *
        (‖principalLambdaMainError y q‖ +
          ∑ χ ∈ nonprincipalCharacters q, ‖lambdaCharacterPrefix y q χ‖) := by
  rw [lambdaAPMainError_eq_principal_add_nonprincipal hq ha]
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  calc
    _ ≤ ‖(q.totient : ℂ)⁻¹ * principalLambdaMainError y q‖ +
        ‖(q.totient : ℂ)⁻¹ *
          ∑ χ ∈ nonprincipalCharacters q,
            star (χ (a : ZMod q)) * lambdaCharacterPrefix y q χ‖ :=
      norm_add_le _ _
    _ = (q.totient : ℝ)⁻¹ * ‖principalLambdaMainError y q‖ +
        (q.totient : ℝ)⁻¹ *
          ‖∑ χ ∈ nonprincipalCharacters q,
            star (χ (a : ZMod q)) * lambdaCharacterPrefix y q χ‖ := by
      simp
    _ ≤ (q.totient : ℝ)⁻¹ * ‖principalLambdaMainError y q‖ +
        (q.totient : ℝ)⁻¹ *
          ∑ χ ∈ nonprincipalCharacters q,
            ‖star (χ (a : ZMod q)) * lambdaCharacterPrefix y q χ‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (q.totient : ℝ)⁻¹ * ‖principalLambdaMainError y q‖ +
        (q.totient : ℝ)⁻¹ *
          ∑ χ ∈ nonprincipalCharacters q, ‖lambdaCharacterPrefix y q χ‖ := by
      gcongr with χ hχ
      rw [norm_mul, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (χ.norm_le_one (a : ZMod q))
    _ = _ := by ring

def principalLambdaPrefixMaxError (N q : ℕ) : ℝ :=
  ((Finset.range (N + 1)).image
    (fun y => ‖principalLambdaMainError y q‖)).max'
      (Finset.image_nonempty.mpr ⟨0, by simp⟩)

def lambdaCharacterPrefixMaxAmplitude
    (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  ((Finset.range (N + 1)).image
    (fun y => ‖lambdaCharacterPrefix y q χ‖)).max'
      (Finset.image_nonempty.mpr ⟨0, by simp⟩)

def lambdaAPPrefixMaxError (N q : ℕ) : ℝ :=
  (insert 0 (((Finset.range (N + 1)).product
    (AnalyticNumberTheory.Sieve.unitResidues q)).image
      (fun p => ‖lambdaAPMainError p.1 q p.2‖))).max' (by simp)

theorem lambdaAPPrefixMaxError_le_character_majorant
    {q N : ℕ} (hq : 0 < q) :
    lambdaAPPrefixMaxError N q ≤
      (q.totient : ℝ)⁻¹ *
        (principalLambdaPrefixMaxError N q +
          ∑ χ ∈ nonprincipalCharacters q,
            lambdaCharacterPrefixMaxAmplitude N q χ) := by
  have hprincipal (y : ℕ) (hy : y ∈ Finset.range (N + 1)) :
      ‖principalLambdaMainError y q‖ ≤ principalLambdaPrefixMaxError N q := by
    unfold principalLambdaPrefixMaxError
    exact Finset.le_max'
      ((Finset.range (N + 1)).image (fun y => ‖principalLambdaMainError y q‖)) _
      (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  have hcharacter (y : ℕ) (hy : y ∈ Finset.range (N + 1))
      (χ : DirichletCharacter ℂ q) :
      ‖lambdaCharacterPrefix y q χ‖ ≤ lambdaCharacterPrefixMaxAmplitude N q χ := by
    unfold lambdaCharacterPrefixMaxAmplitude
    exact Finset.le_max'
      ((Finset.range (N + 1)).image (fun y => ‖lambdaCharacterPrefix y q χ‖)) _
      (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  unfold lambdaAPPrefixMaxError
  apply Finset.max'_le
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | ⟨p, hp, rfl⟩
  · have hzero : 0 ∈ Finset.range (N + 1) := by simp
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (add_nonneg ((norm_nonneg _).trans (hprincipal 0 hzero))
        (Finset.sum_nonneg fun χ _ =>
          (norm_nonneg _).trans (hcharacter 0 hzero χ)))
  · rcases Finset.mem_product.mp hp with ⟨hyN, haq⟩
    have haCoprime : p.2.Coprime q := by
      have h := haq
      simp [AnalyticNumberTheory.Sieve.unitResidues] at h
      exact h.2
    refine (norm_lambdaAPMainError_le_principal_add_nonprincipal
      hq haCoprime p.1).trans ?_
    apply mul_le_mul_of_nonneg_left
    · exact add_le_add (hprincipal p.1 hyN)
        (Finset.sum_le_sum fun χ _ => hcharacter p.1 hyN χ)
    · exact inv_nonneg.mpr (by positivity)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrimeAPPartialSummation

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset

open scoped BigOperators ArithmeticFunction

noncomputable section

def realPrefix (c : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ n ∈ range (y + 1), c n

theorem sum_range_mul_eq_discreteAbel (c w : ℕ → ℝ) (y : ℕ) :
    (∑ n ∈ range (y + 1), w n * c n) =
      w y * realPrefix c y +
        ∑ n ∈ range y, (w n - w (n + 1)) * realPrefix c n := by
  induction y with
  | zero => simp [realPrefix]
  | succ y ih =>
      simp only [Finset.sum_range_succ, realPrefix] at ih ⊢
      rw [ih]
      ring

def reciprocalLogWeight (n : ℕ) : ℝ :=
  if 2 ≤ n then (Real.log (n : ℝ))⁻¹ else 0

def primeThetaAPIncrement (q a n : ℕ) : ℝ :=
  if n.Prime ∧ n ≡ a [MOD q] then Real.log (n : ℝ) else 0

def primeAPIncrement (q a n : ℕ) : ℝ :=
  if n.Prime ∧ n ≡ a [MOD q] then 1 else 0

def primeThetaAPPrefix (y q a : ℕ) : ℝ :=
  realPrefix (primeThetaAPIncrement q a) y

theorem reciprocalLogWeight_mul_primeThetaAPIncrement (q a n : ℕ) :
    reciprocalLogWeight n * primeThetaAPIncrement q a n = primeAPIncrement q a n := by
  unfold reciprocalLogWeight primeThetaAPIncrement primeAPIncrement
  by_cases h : n.Prime ∧ n ≡ a [MOD q]
  · rw [ite_eq_left h, ite_eq_left h]
    have hn2 : 2 ≤ n := h.1.two_le
    rw [ite_eq_left hn2]
    have hlog : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast h.1.one_lt)).ne'
    field_simp
  · simp [h]

theorem cast_primesInAP_eq_sum_primeAPIncrement (y q a : ℕ) :
    (MathlibNt.SieveTheory.BombieriVinogradov.primesInAP y q a : ℝ) =
      ∑ n ∈ range (y + 1), primeAPIncrement q a n := by
  simp [MathlibNt.SieveTheory.BombieriVinogradov.primesInAP, primeAPIncrement]

theorem primesInAP_eq_discreteAbel (y q a : ℕ) :
    (MathlibNt.SieveTheory.BombieriVinogradov.primesInAP y q a : ℝ) =
      reciprocalLogWeight y * primeThetaAPPrefix y q a +
        ∑ n ∈ range y,
          (reciprocalLogWeight n - reciprocalLogWeight (n + 1)) *
            primeThetaAPPrefix n q a := by
  rw [cast_primesInAP_eq_sum_primeAPIncrement]
  simp_rw [← reciprocalLogWeight_mul_primeThetaAPIncrement q a]
  exact sum_range_mul_eq_discreteAbel _ _ _

def discreteAbelLiMain (y : ℕ) : ℝ :=
  reciprocalLogWeight y * y +
    ∑ n ∈ range y,
      (reciprocalLogWeight n - reciprocalLogWeight (n + 1)) * n

def discreteAbelAmplifier (y : ℕ) : ℝ :=
  |reciprocalLogWeight y| +
    ∑ n ∈ range y, |reciprocalLogWeight n - reciprocalLogWeight (n + 1)|

def thetaAPMainError (y q a : ℕ) : ℝ :=
  primeThetaAPPrefix y q a - (q.totient : ℝ)⁻¹ * y

def lambdaPrimePowerCorrection (y q a : ℕ) : ℂ :=
  lambdaAPPrefix y q a - (primeThetaAPPrefix y q a : ℂ)

theorem lambdaPrimePowerCorrection_eq_nonprime_sum (y q a : ℕ) :
    lambdaPrimePowerCorrection y q a =
      ∑ n ∈ range (y + 1),
        if (n : ZMod q) = (a : ZMod q) ∧ ¬ n.Prime then lambdaNatCoeff n else 0 := by
  unfold lambdaPrimePowerCorrection lambdaAPPrefix primeThetaAPPrefix realPrefix
    primeThetaAPIncrement
  rw [Finset.sum_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hr : (n : ZMod q) = (a : ZMod q)
  · have hmod : n ≡ a [MOD q] :=
      (ZMod.natCast_eq_natCast_iff n a q).mp hr
    by_cases hp : n.Prime
    · simp [hr, hmod, hp, lambdaNatCoeff,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hr, hmod, hp]
  · have hnotmod : ¬ n ≡ a [MOD q] := by
      simpa only [ZMod.natCast_eq_natCast_iff] using hr
    simp [hr, hnotmod]

theorem abs_thetaAPMainError_le_lambda_add_primePower (y q a : ℕ) :
    |thetaAPMainError y q a| ≤
      ‖lambdaAPMainError y q a‖ + ‖lambdaPrimePowerCorrection y q a‖ := by
  have hid : ((thetaAPMainError y q a : ℝ) : ℂ) =
      lambdaAPMainError y q a - lambdaPrimePowerCorrection y q a := by
    unfold thetaAPMainError lambdaAPMainError lambdaPrimePowerCorrection
    push_cast
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid]
  exact norm_sub_le _ _

def globalChebyshevToLiSourceError (y : ℕ) : ℝ :=
  |discreteAbelLiMain y -
    MathlibNt.SieveTheory.BombieriVinogradov.trueLogarithmicIntegral y|

theorem abs_discreteAbel_le
    (E : ℕ → ℝ) (M : ℝ) (y : ℕ)
    (hE : ∀ n ≤ y, |E n| ≤ M) :
    |reciprocalLogWeight y * E y +
        ∑ n ∈ range y,
          (reciprocalLogWeight n - reciprocalLogWeight (n + 1)) * E n| ≤
      discreteAbelAmplifier y * M := by
  calc
    _ ≤ |reciprocalLogWeight y * E y| +
        ∑ n ∈ range y,
          |(reciprocalLogWeight n - reciprocalLogWeight (n + 1)) * E n| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ |reciprocalLogWeight y| * M +
        ∑ n ∈ range y,
          |reciprocalLogWeight n - reciprocalLogWeight (n + 1)| * M := by
      simp only [abs_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hE y le_rfl) (abs_nonneg _)
      · exact sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (hE n (Nat.le_of_lt (mem_range.mp hn))) (abs_nonneg _)
    _ = _ := by
      unfold discreteAbelAmplifier
      rw [add_mul, sum_mul]

def thetaAPResiduePrefixMaxError (N q a : ℕ) : ℝ :=
  ((range (N + 1)).image (fun y => |thetaAPMainError y q a|)).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

theorem abs_thetaAPMainError_le_residuePrefixMax
    {y N q a : ℕ} (hy : y ≤ N) :
    |thetaAPMainError y q a| ≤ thetaAPResiduePrefixMaxError N q a := by
  unfold thetaAPResiduePrefixMaxError
  exact Finset.le_max'
    ((range (N + 1)).image (fun y : ℕ => |thetaAPMainError y q a|)) _
    (Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hy), rfl⟩)

private theorem wu127_thetaAPResiduePrefixMaxError_mono
    {y N q a : ℕ} (hy : y ≤ N) :
    thetaAPResiduePrefixMaxError y q a ≤ thetaAPResiduePrefixMaxError N q a := by
  unfold thetaAPResiduePrefixMaxError
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
  exact abs_thetaAPMainError_le_residuePrefixMax
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans hy)

theorem abs_standardPrimeAPError_le_abel
    {y q a : ℕ} (hq : 0 < q) :
    |MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPError y q a| ≤
      discreteAbelAmplifier y * thetaAPResiduePrefixMaxError y q a +
        (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourceError y := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  let E : ℕ → ℝ := fun n => thetaAPMainError n q a
  have hrewrite (n : ℕ) :
      primeThetaAPPrefix n q a = (q.totient : ℝ)⁻¹ * n + E n := by
    dsimp [E]
    unfold thetaAPMainError
    ring
  have heq :
      MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPError y q a =
        (reciprocalLogWeight y * E y +
          ∑ n ∈ range y,
            (reciprocalLogWeight n - reciprocalLogWeight (n + 1)) * E n) +
        (q.totient : ℝ)⁻¹ *
          (discreteAbelLiMain y -
            MathlibNt.SieveTheory.BombieriVinogradov.trueLogarithmicIntegral y) := by
    rw [MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPError,
      primesInAP_eq_discreteAbel]
    simp_rw [hrewrite, mul_add]
    rw [sum_add_distrib]
    unfold discreteAbelLiMain
    have hfactor :
        (∑ n ∈ range y,
          (reciprocalLogWeight n - reciprocalLogWeight (n + 1)) *
            ((q.totient : ℝ)⁻¹ * n)) =
        (q.totient : ℝ)⁻¹ *
          ∑ n ∈ range y,
            (reciprocalLogWeight n - reciprocalLogWeight (n + 1)) * n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [hfactor]
    ring
  rw [heq]
  calc
    _ ≤ |reciprocalLogWeight y * E y +
          ∑ n ∈ range y,
            (reciprocalLogWeight n - reciprocalLogWeight (n + 1)) * E n| +
        |(q.totient : ℝ)⁻¹ *
          (discreteAbelLiMain y -
            MathlibNt.SieveTheory.BombieriVinogradov.trueLogarithmicIntegral y)| :=
      abs_add_le _ _
    _ ≤ discreteAbelAmplifier y * thetaAPResiduePrefixMaxError y q a +
        (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourceError y := by
      apply add_le_add
      · apply abs_discreteAbel_le
        intro n hn
        exact abs_thetaAPMainError_le_residuePrefixMax hn
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hφ)]
        unfold globalChebyshevToLiSourceError
        rfl

def lambdaPrimePowerCorrectionPrefixMaxError (N q : ℕ) : ℝ :=
  (insert 0 (((range (N + 1)).product
    (AnalyticNumberTheory.Sieve.unitResidues q)).image
      (fun p => ‖lambdaPrimePowerCorrection p.1 q p.2‖))).max' (by simp)

def discreteAbelAmplifierPrefixMax (N : ℕ) : ℝ :=
  ((range (N + 1)).image discreteAbelAmplifier).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

def globalChebyshevToLiSourcePrefixMaxError (N : ℕ) : ℝ :=
  ((range (N + 1)).image globalChebyshevToLiSourceError).max'
    (Finset.image_nonempty.mpr ⟨0, by simp⟩)

private theorem wu127_norm_lambdaAPMainError_le_prefixMax
    {y N q a : ℕ} (hy : y ≤ N)
    (ha : a ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    ‖lambdaAPMainError y q a‖ ≤ lambdaAPPrefixMaxError N q := by
  unfold lambdaAPPrefixMaxError
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(y, a), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hy), ha⟩, rfl⟩)

private theorem wu127_norm_primePowerCorrection_le_prefixMax
    {y N q a : ℕ} (hy : y ≤ N)
    (ha : a ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    ‖lambdaPrimePowerCorrection y q a‖ ≤
      lambdaPrimePowerCorrectionPrefixMaxError N q := by
  unfold lambdaPrimePowerCorrectionPrefixMaxError
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(y, a), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hy), ha⟩, rfl⟩)

private theorem wu127_discreteAbelAmplifier_le_prefixMax
    {y N : ℕ} (hy : y ≤ N) :
    discreteAbelAmplifier y ≤ discreteAbelAmplifierPrefixMax N := by
  unfold discreteAbelAmplifierPrefixMax
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨y, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hy), rfl⟩)

private theorem wu127_discreteAbelAmplifier_nonneg (y : ℕ) :
    0 ≤ discreteAbelAmplifier y := by
  unfold discreteAbelAmplifier
  exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem discreteAbelAmplifierPrefixMax_nonneg (N : ℕ) :
    0 ≤ discreteAbelAmplifierPrefixMax N :=
  (wu127_discreteAbelAmplifier_nonneg 0).trans
    (wu127_discreteAbelAmplifier_le_prefixMax (Nat.zero_le N))

private theorem wu127_globalSourceError_le_prefixMax
    {y N : ℕ} (hy : y ≤ N) :
    globalChebyshevToLiSourceError y ≤
      globalChebyshevToLiSourcePrefixMaxError N := by
  unfold globalChebyshevToLiSourcePrefixMaxError
  exact Finset.le_max' _ _ (Finset.mem_image.mpr
    ⟨y, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hy), rfl⟩)

theorem thetaAPResiduePrefixMaxError_le_lambda_add_primePower
    {N q a : ℕ} (ha : a ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    thetaAPResiduePrefixMaxError N q a ≤
      lambdaAPPrefixMaxError N q +
        lambdaPrimePowerCorrectionPrefixMaxError N q := by
  unfold thetaAPResiduePrefixMaxError
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  exact (abs_thetaAPMainError_le_lambda_add_primePower y q a).trans
    (add_le_add (wu127_norm_lambdaAPMainError_le_prefixMax hyN ha)
      (wu127_norm_primePowerCorrection_le_prefixMax hyN ha))

private theorem wu127_insertZeroMax_nonneg (S : Finset ℝ) :
    0 ≤ (insert 0 S).max' (by simp) :=
  Finset.le_max' (insert 0 S) 0 (Finset.mem_insert_self 0 S)

private theorem wu127_bridgeRHS_nonneg (N q : ℕ) :
    0 ≤ discreteAbelAmplifierPrefixMax N *
        (lambdaAPPrefixMaxError N q +
          lambdaPrimePowerCorrectionPrefixMaxError N q) +
      (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourcePrefixMaxError N := by
  have hA := discreteAbelAmplifierPrefixMax_nonneg N
  have hL : 0 ≤ lambdaAPPrefixMaxError N q := by
    unfold lambdaAPPrefixMaxError
    exact wu127_insertZeroMax_nonneg _
  have hP : 0 ≤ lambdaPrimePowerCorrectionPrefixMaxError N q := by
    unfold lambdaPrimePowerCorrectionPrefixMaxError
    exact wu127_insertZeroMax_nonneg _
  have hS : 0 ≤ globalChebyshevToLiSourcePrefixMaxError N :=
    (abs_nonneg _).trans (wu127_globalSourceError_le_prefixMax (Nat.zero_le N))
  positivity

theorem abs_standardPrimeAPError_le_prefix_bridge
    {y N q a : ℕ} (hq : 0 < q) (hy : y ≤ N)
    (ha : a ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPError y q a| ≤
      discreteAbelAmplifierPrefixMax N *
        (lambdaAPPrefixMaxError N q +
          lambdaPrimePowerCorrectionPrefixMaxError N q) +
      (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourcePrefixMaxError N := by
  refine (abs_standardPrimeAPError_le_abel hq).trans ?_
  apply add_le_add
  · have hTheta : 0 ≤ thetaAPResiduePrefixMaxError y q a :=
      (abs_nonneg (thetaAPMainError 0 q a)).trans
        (abs_thetaAPMainError_le_residuePrefixMax (Nat.zero_le y))
    exact mul_le_mul
      (wu127_discreteAbelAmplifier_le_prefixMax hy)
      ((wu127_thetaAPResiduePrefixMaxError_mono hy).trans
        (thetaAPResiduePrefixMaxError_le_lambda_add_primePower ha))
      hTheta (discreteAbelAmplifierPrefixMax_nonneg N)
  · exact mul_le_mul_of_nonneg_left (wu127_globalSourceError_le_prefixMax hy)
      (inv_nonneg.mpr (Nat.cast_nonneg q.totient))

theorem standardPrimeAPPrefixMaxError_le_lambda_bridge
    {N q : ℕ} (hq : 0 < q) :
    MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError N q ≤
      discreteAbelAmplifierPrefixMax N *
        (lambdaAPPrefixMaxError N q +
          lambdaPrimePowerCorrectionPrefixMaxError N q) +
      (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourcePrefixMaxError N := by
  unfold MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hyN : y ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  unfold MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPMaxError
  dsimp only
  split_ifs with hS
  · apply Finset.max'_le
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    exact abs_standardPrimeAPError_le_prefix_bridge hq hyN ha
  · exact wu127_bridgeRHS_nonneg N q

theorem standardPrimeAPPrefixMaxError_le_principal_character_bridge
    {N q : ℕ} (hq : 0 < q) :
    MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError N q ≤
      discreteAbelAmplifierPrefixMax N *
        ((q.totient : ℝ)⁻¹ *
            (principalLambdaPrefixMaxError N q +
              ∑ χ ∈ nonprincipalCharacters q,
                lambdaCharacterPrefixMaxAmplitude N q χ) +
          lambdaPrimePowerCorrectionPrefixMaxError N q) +
      (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourcePrefixMaxError N := by
  refine (standardPrimeAPPrefixMaxError_le_lambda_bridge hq).trans ?_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (discreteAbelAmplifierPrefixMax_nonneg N)
    exact add_le_add (lambdaAPPrefixMaxError_le_character_majorant hq) le_rfl
  · exact le_rfl

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrimeAPSourceClosure

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def higherPrimePowerSupport (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n =>
    ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0

def higherPrimePowerEnvelope (N : ℕ) : Finset ℕ :=
  ((Finset.range (N.sqrt + 1)).product
    (Finset.range (Nat.log2 N + 1))).image fun pk => pk.1 ^ (pk.2 + 2)

lemma higherPrimePowerSupport_subset_envelope (N : ℕ) :
    higherPrimePowerSupport N ⊆ higherPrimePowerEnvelope N := by
  intro n hn
  rw [higherPrimePowerSupport, Finset.mem_filter] at hn
  obtain ⟨p, k, hp, hk, hpow⟩ :=
    (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2)
  have hk2 : 2 ≤ k := by
    have hk1 : k ≠ 1 := by
      intro h
      subst k
      simp only [pow_one] at hpow
      exact hn.2.1 (hpow ▸ hp)
    omega
  have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn.1)
  have hp2k : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
  have hpsqrt : p ≤ N.sqrt := by
    rw [Nat.le_sqrt']
    calc
      p ^ 2 ≤ p ^ k := hp2k
      _ = n := hpow
      _ ≤ N := hnN
  have hklog : k ≤ Nat.log2 N := by
    rw [Nat.log2_eq_log_two]
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    calc
      2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      _ = n := hpow
      _ ≤ N := hnN
  rw [higherPrimePowerEnvelope, Finset.mem_image]
  refine ⟨(p, k - 2), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hpsqrt),
      Finset.mem_range.mpr (by omega)⟩
  · simp only
    rw [Nat.sub_add_cancel hk2, hpow]

theorem card_higherPrimePowerSupport_le (N : ℕ) :
    (higherPrimePowerSupport N).card ≤
      (N.sqrt + 1) * (Nat.log2 N + 1) := by
  calc
    (higherPrimePowerSupport N).card ≤ (higherPrimePowerEnvelope N).card :=
      Finset.card_le_card (higherPrimePowerSupport_subset_envelope N)
    _ ≤ (((Finset.range (N.sqrt + 1)).product
        (Finset.range (Nat.log2 N + 1))).card) := Finset.card_image_le
    _ = _ := by simp

private lemma wu128_vonMangoldt_zero_local : ArithmeticFunction.vonMangoldt 0 = 0 := by
  simp only [ArithmeticFunction.map_zero]

lemma lambda_norm_le_log_of_le {n N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) :
    ‖lambdaNatCoeff n‖ ≤ Real.log (N : ℝ) := by
  by_cases hnz : n = 0
  · subst n
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    simp [lambdaNatCoeff, Real.log_nonneg hN1]
  have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hnz
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [lambdaNatCoeff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ0]
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.strictMonoOn_log.monotoneOn hnpos hNpos (by exact_mod_cast hn))

theorem norm_lambdaPrimePowerCorrection_le_explicit
    {y N q a : ℕ} (hy : y ≤ N) :
    ‖lambdaPrimePowerCorrection y q a‖ ≤
      ((N.sqrt + 1 : ℕ) : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
  by_cases hN : 2 ≤ N
  · have hlog : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    rw [lambdaPrimePowerCorrection_eq_nonprime_sum]
    calc
      _ ≤ ∑ n ∈ Finset.range (y + 1),
          ‖if (n : ZMod q) = (a : ZMod q) ∧ ¬ n.Prime then lambdaNatCoeff n else 0‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (y + 1),
          if n ∈ higherPrimePowerSupport N then Real.log (N : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n ≤ N :=
          (Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans hy
        by_cases hr : (n : ZMod q) = (a : ZMod q) ∧ ¬ n.Prime
        · rw [ite_eq_left hr]
          by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
          · simp [lambdaNatCoeff, hΛ, higherPrimePowerSupport]
          · rw [ite_eq_left]
            · exact lambda_norm_le_log_of_le hnN hN
            · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                (Nat.lt_succ_iff.mpr hnN), hr.2, hΛ⟩
        · simp only [ite_eq_right hr, norm_zero]
          by_cases hm : n ∈ higherPrimePowerSupport N <;> simp [hm, hlog]
      _ ≤ ((higherPrimePowerSupport N).card : ℝ) * Real.log (N : ℝ) := by
        rw [← Finset.sum_filter]
        calc
          (∑ _n ∈ (Finset.range (y + 1)).filter
              (fun n => n ∈ higherPrimePowerSupport N), Real.log (N : ℝ)) =
              (((Finset.range (y + 1)).filter
                (fun n => n ∈ higherPrimePowerSupport N)).card : ℝ) *
                Real.log (N : ℝ) := by simp
          _ ≤ ((higherPrimePowerSupport N).card : ℝ) * Real.log (N : ℝ) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast Finset.card_le_card (by
                intro n hn
                exact (Finset.mem_filter.mp hn).2)
            · exact hlog
      _ ≤ ((N.sqrt + 1 : ℕ) : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast card_higherPrimePowerSupport_le N
        · exact hlog

  · have hNle : N ≤ 1 := by omega
    have hcorr : lambdaPrimePowerCorrection y q a = 0 := by
      rw [lambdaPrimePowerCorrection_eq_nonprime_sum]
      apply Finset.sum_eq_zero
      intro n hn
      have hn1 : n ≤ 1 :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans (hy.trans hNle)
      have hΛ : ArithmeticFunction.vonMangoldt n = 0 := by
        interval_cases n
        · exact wu128_vonMangoldt_zero_local
        · exact ArithmeticFunction.vonMangoldt_apply_one
      simp [lambdaNatCoeff, hΛ]
    rw [hcorr, norm_zero]
    interval_cases N <;> norm_num

theorem lambdaPrimePowerCorrectionPrefixMaxError_le_explicit (N q : ℕ) :
    lambdaPrimePowerCorrectionPrefixMaxError N q ≤
      ((N.sqrt + 1 : ℕ) : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
  unfold lambdaPrimePowerCorrectionPrefixMaxError
  apply Finset.max'_le
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | ⟨p, hp, rfl⟩
  · positivity
  · rcases Finset.mem_product.mp hp with ⟨hy, ha⟩
    exact norm_lambdaPrimePowerCorrection_le_explicit
      (Nat.le_of_lt_succ (Finset.mem_range.mp hy))

def primePowerCorrectionExplicitBound (N : ℕ) : ℝ :=
  ((N.sqrt + 1 : ℕ) : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ)

theorem sum_lambdaPrimePowerCorrectionPrefixMaxError_le
    (N Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, lambdaPrimePowerCorrectionPrefixMaxError N q) ≤
      (Q : ℝ) * primePowerCorrectionExplicitBound N := by
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, primePowerCorrectionExplicitBound N := by
      exact Finset.sum_le_sum fun q _ =>
        lambdaPrimePowerCorrectionPrefixMaxError_le_explicit N q
    _ = (Q : ℝ) * primePowerCorrectionExplicitBound N := by simp

def globalPartialSummationSource (N : ℕ) : ℝ :=
  discreteAbelAmplifierPrefixMax N * principalLambdaPrefixMaxError N 1 +
    globalChebyshevToLiSourcePrefixMaxError N

def GlobalChebyshevToLiPrincipalPNTSourceContract : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N →
        globalPartialSummationSource N ≤
          C * (N : ℝ) / Real.log N ^ A

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrincipalLambdaGlobalReduction

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

def principalBadLambdaSupport (q N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n =>
    ArithmeticFunction.vonMangoldt n ≠ 0 ∧ ¬ n.Coprime q

def principalBadPrimePowers (q N : ℕ) : Finset ℕ :=
  q.primeFactors.biUnion fun p =>
    (Finset.range (Nat.log2 N + 1)).image fun k => p ^ (k + 1)

theorem principalBadLambdaSupport_subset_primePowers
    {q : ℕ} (hq : 0 < q) (N : ℕ) :
    principalBadLambdaSupport q N ⊆ principalBadPrimePowers q N := by
  intro n hn
  rw [principalBadLambdaSupport, Finset.mem_filter] at hn
  have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn.1)
  obtain ⟨p, k, hp, hk, hpow⟩ :=
    (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.1)
  have hgcd : n.gcd q ≠ 1 := by
    simpa [Nat.coprime_iff_gcd_eq_one] using hn.2.2
  obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hgcd
  have hrn : r ∣ n := hrg.trans (Nat.gcd_dvd_left n q)
  have hrq : r ∣ q := hrg.trans (Nat.gcd_dvd_right n q)
  have hrp : r ∣ p := by
    rw [← hpow] at hrn
    exact hr.dvd_of_dvd_pow hrn
  have hr_eq : r = p := (Nat.dvd_prime hp).mp hrp |>.resolve_left hr.ne_one
  have hklog : k ≤ Nat.log2 N := by
    rw [Nat.log2_eq_log_two]
    apply Nat.le_log_of_pow_le Nat.one_lt_two
    calc
      2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      _ = n := hpow
      _ ≤ N := hnN
  rw [principalBadPrimePowers, Finset.mem_biUnion]
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, ?_, hq.ne'⟩, Finset.mem_image.mpr ?_⟩
  · simpa [hr_eq] using hrq
  · refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hk, hpow]

theorem card_principalBadLambdaSupport_le
    {q : ℕ} (hq : 0 < q) (N : ℕ) :
    (principalBadLambdaSupport q N).card ≤
      q.primeFactors.card * (Nat.log2 N + 1) := by
  calc
    (principalBadLambdaSupport q N).card ≤ (principalBadPrimePowers q N).card :=
      Finset.card_le_card (principalBadLambdaSupport_subset_primePowers hq N)
    _ ≤ ∑ p ∈ q.primeFactors,
        ((Finset.range (Nat.log2 N + 1)).image fun k => p ^ (k + 1)).card := by
      unfold principalBadPrimePowers
      exact Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ q.primeFactors, (Nat.log2 N + 1) := by
      exact Finset.sum_le_sum fun _ _ =>
        Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = _ := by simp [Nat.mul_add]

def principalBadLambdaMass (y q : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (y + 1),
    if n.Coprime q then 0 else lambdaNatCoeff n

theorem coprimeLambdaPrefix_one_eq_add_badMass (y q : ℕ) :
    coprimeLambdaPrefix y 1 =
      coprimeLambdaPrefix y q + principalBadLambdaMass y q := by
  unfold coprimeLambdaPrefix principalBadLambdaMass
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hone : n.Coprime 1 := Nat.coprime_one_right n
  by_cases h : n.Coprime q
  · simp only [ite_eq_left hone, ite_eq_left h, add_zero]
  · simp only [ite_eq_left hone, ite_eq_right h, zero_add]

private lemma wu129_lambda_norm_le_log_of_le_global
    {n N : ℕ} (hn : n ≤ N) (hN : 2 ≤ N) :
    ‖lambdaNatCoeff n‖ ≤ Real.log (N : ℝ) := by
  exact AnalyticNumberTheory.LargeSieve.lambda_norm_le_log_of_le hn hN

theorem norm_principalBadLambdaMass_le_omega
    {y N q : ℕ} (hq : 0 < q) (hy : y ≤ N) (hN : 2 ≤ N) :
    ‖principalBadLambdaMass y q‖ ≤
      (q.primeFactors.card : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
  unfold principalBadLambdaMass
  calc
    _ ≤ ∑ n ∈ Finset.range (y + 1),
        ‖if n.Coprime q then 0 else lambdaNatCoeff n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (y + 1),
        if n ∈ principalBadLambdaSupport q N then Real.log (N : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : n ≤ N :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans hy
      have hlog : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      by_cases hc : n.Coprime q
      · simp only [ite_eq_left hc, norm_zero]
        split_ifs <;> positivity
      · by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
        · simp only [ite_eq_right hc, lambdaNatCoeff, hΛ, Complex.ofReal_zero, norm_zero]
          split_ifs <;> positivity
        · rw [ite_eq_right hc, ite_eq_left]
          · exact wu129_lambda_norm_le_log_of_le_global hnN hN
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (Nat.lt_succ_iff.mpr hnN), hΛ, hc⟩
    _ ≤ ((principalBadLambdaSupport q N).card : ℝ) * Real.log (N : ℝ) := by
      rw [← Finset.sum_filter]
      calc
        (∑ _n ∈ (Finset.range (y + 1)).filter
            (fun n => n ∈ principalBadLambdaSupport q N), Real.log (N : ℝ)) =
            (((Finset.range (y + 1)).filter
              (fun n => n ∈ principalBadLambdaSupport q N)).card : ℝ) *
              Real.log (N : ℝ) := by simp
        _ ≤ ((principalBadLambdaSupport q N).card : ℝ) * Real.log (N : ℝ) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast Finset.card_le_card (by
              intro n hn
              exact (Finset.mem_filter.mp hn).2)
          · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    _ ≤ (q.primeFactors.card : ℝ) * (Nat.log2 N + 1 : ℝ) *
        Real.log (N : ℝ) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast card_principalBadLambdaSupport_le hq N
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))

theorem norm_principalBadLambdaMass_le_log2
    {y N q : ℕ} (hq : 0 < q) (hy : y ≤ N) (hN : 2 ≤ N) :
    ‖principalBadLambdaMass y q‖ ≤
      (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
  refine (norm_principalBadLambdaMass_le_omega hq hy hN).trans ?_
  gcongr
  exact_mod_cast card_primeFactors_le_log2 hq

theorem norm_principalLambdaMainError_le_global_add_bad
    {y N q : ℕ} (hq : 0 < q) (hy : y ≤ N) (hN : 2 ≤ N) :
    ‖principalLambdaMainError y q‖ ≤
      ‖principalLambdaMainError y 1‖ +
        (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
  have hid : principalLambdaMainError y q =
      principalLambdaMainError y 1 - principalBadLambdaMass y q := by
    unfold principalLambdaMainError
    rw [coprimeLambdaPrefix_one_eq_add_badMass y q]
    ring
  rw [hid]
  exact (norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_principalBadLambdaMass_le_log2 hq hy hN))

theorem principalLambdaPrefixMaxError_le_global_add_bad
    {N q : ℕ} (hq : 0 < q) (hN : 2 ≤ N) :
    principalLambdaPrefixMaxError N q ≤
      principalLambdaPrefixMaxError N 1 +
        (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) := by
  unfold principalLambdaPrefixMaxError
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  refine (norm_principalLambdaMainError_le_global_add_bad hq
    (Nat.le_of_lt_succ (Finset.mem_range.mp hy)) hN).trans ?_
  exact add_le_add
    (Finset.le_max'
      ((Finset.range (N + 1)).image
        (fun y => ‖principalLambdaMainError y 1‖)) _
      (Finset.mem_image.mpr ⟨y, hy, rfl⟩)) le_rfl

theorem standardPrimeAPPrefixMaxError_le_global_principal_bridge
    {N q : ℕ} (hq : 0 < q) (hN : 2 ≤ N) :
    MathlibNt.SieveTheory.BombieriVinogradov.standardPrimeAPPrefixMaxError N q ≤
      discreteAbelAmplifierPrefixMax N *
        ((q.totient : ℝ)⁻¹ *
            (principalLambdaPrefixMaxError N 1 +
              (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ) +
              ∑ χ ∈ nonprincipalCharacters q,
                lambdaCharacterPrefixMaxAmplitude N q χ) +
          lambdaPrimePowerCorrectionPrefixMaxError N q) +
      (q.totient : ℝ)⁻¹ * globalChebyshevToLiSourcePrefixMaxError N := by
  refine (standardPrimeAPPrefixMaxError_le_principal_character_bridge hq).trans ?_
  have hA : 0 ≤ discreteAbelAmplifierPrefixMax N := by
    have h0 : 0 ≤ discreteAbelAmplifier 0 := by unfold discreteAbelAmplifier; positivity
    exact h0.trans (by
      unfold discreteAbelAmplifierPrefixMax
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩))
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hA
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
    exact add_le_add
      (principalLambdaPrefixMaxError_le_global_add_bad hq hN) le_rfl
  · exact le_rfl

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedPsiClose

open Set Function Filter Complex Real MeasureTheory

open scoped BigOperators ArithmeticFunction

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

theorem twistedSmoothedPsiClose_aux
    (SmoothingF : ℝ → ℝ)
    (c₁ : ℝ) (c₁_pos : 0 < c₁) (c₁_lt : c₁ < 1)
    (c₂ : ℝ) (c₂_pos : 0 < c₂) (c₂_lt : c₂ < 2)
    (hc₂ : ∀ (ε x : ℝ), ε ∈ Ioo 0 1 → 1 + c₂ * ε ≤ x → Smooth1 SmoothingF ε x = 0)
    (C : ℝ) (C_eq : C = 6 * (3 * c₁ + c₂))
    (ε : ℝ) (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (X_pos : 0 < X) (X_gt_three : 3 < X)
    (X_bound_1 : 1 ≤ X * ε * c₁) (X_bound_2 : 1 ≤ X * ε * c₂)
    (smooth1BddAbove : ∀ n : ℕ, 0 < n → Smooth1 SmoothingF ε (n / X) ≤ 1)
    (smooth1BddBelow : ∀ n : ℕ, 0 < n → 0 ≤ Smooth1 SmoothingF ε (n / X))
    (smoothIs1 : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X * (1 - c₁ * ε) →
      Smooth1 SmoothingF ε (n / X) = 1)
    (smoothIs0 : ∀ n : ℕ, 1 + c₂ * ε ≤ (n : ℝ) / X →
      Smooth1 SmoothingF ε (n / X) = 0)
    (χ : DirichletCharacter ℂ q) :
    ‖twistedSmoothedPsi χ SmoothingF ε X - AnalyticNumberTheory.LargeSieve.lambdaCharacterPrefix ⌊X⌋₊ q χ‖ ≤
      2 * C * ε * X * Real.log X := by
  let Lower : (ℝ → ℝ) → ℝ → ℝ → ℝ :=
    fun ν e x => if x ≤ 1 then Smooth1 ν e x else 0
  let Upper : (ℝ → ℝ) → ℝ → ℝ → ℝ :=
    fun ν e x => if x ≤ 1 then 1 else Smooth1 ν e x

  have h_outer_gt_one : 1 < 1 + c₂ * ε := by nlinarith [mul_pos c₂_pos ε_pos]
  have h_inner_le_one : 1 - c₁ * ε ≤ 1 := by nlinarith [mul_pos c₁_pos ε_pos]

  have hLowerZero (e x : ℝ) (he : e ∈ Ioo 0 1) (hx : 1 + c₂ * e ≤ x) :
      Lower SmoothingF e x = 0 := by
    have hx1 : ¬ x ≤ 1 := by nlinarith [mul_pos c₂_pos he.1]
    simp [Lower, hx1]
  have hUpperZero (e x : ℝ) (he : e ∈ Ioo 0 1) (hx : 1 + c₂ * e ≤ x) :
      Upper SmoothingF e x = 0 := by
    have hx1 : ¬ x ≤ 1 := by nlinarith [mul_pos c₂_pos he.1]
    simp [Upper, hx1, hc₂ e x he hx]

  have hLowerAbove (n : ℕ) (hn : 0 < n) : Lower SmoothingF ε (n / X) ≤ 1 := by
    by_cases h : (n : ℝ) / X ≤ 1
    · simpa [Lower, h] using smooth1BddAbove n hn
    · simp [Lower, h]
  have hLowerBelow (n : ℕ) (hn : 0 < n) : 0 ≤ Lower SmoothingF ε (n / X) := by
    by_cases h : (n : ℝ) / X ≤ 1
    · simpa [Lower, h] using smooth1BddBelow n hn
    · simp [Lower, h]
  have hUpperAbove (n : ℕ) (hn : 0 < n) : Upper SmoothingF ε (n / X) ≤ 1 := by
    by_cases h : (n : ℝ) / X ≤ 1
    · simp [Upper, h]
    · simpa [Upper, h] using smooth1BddAbove n hn
  have hUpperBelow (n : ℕ) (hn : 0 < n) : 0 ≤ Upper SmoothingF ε (n / X) := by
    by_cases h : (n : ℝ) / X ≤ 1
    · simp [Upper, h]
    · simpa [Upper, h] using smooth1BddBelow n hn

  have hInnerCutoff (n : ℕ) (hnin : (n : ℝ) ≤ X * (1 - c₁ * ε)) :
      (n : ℝ) / X ≤ 1 := by
    rw [div_le_one X_pos]
    exact hnin.trans (mul_le_of_le_one_right X_pos.le h_inner_le_one)
  have hLowerOne (n : ℕ) (hn : 0 < n)
      (hnin : (n : ℝ) ≤ X * (1 - c₁ * ε)) : Lower SmoothingF ε (n / X) = 1 := by
    have hnx := hInnerCutoff n hnin
    simp [Lower, hnx, smoothIs1 n hn hnin]
  have hUpperOne (n : ℕ) (_hn : 0 < n)
      (hnin : (n : ℝ) ≤ X * (1 - c₁ * ε)) : Upper SmoothingF ε (n / X) = 1 := by
    have hnx := hInnerCutoff n hnin
    simp [Upper, hnx]
  have hLowerOuter (n : ℕ) (hn : 1 + c₂ * ε ≤ (n : ℝ) / X) :
      Lower SmoothingF ε (n / X) = 0 := by
    have hnx : ¬ (n : ℝ) / X ≤ 1 := by linarith
    simp [Lower, hnx]
  have hUpperOuter (n : ℕ) (hn : 1 + c₂ * ε ≤ (n : ℝ) / X) :
      Upper SmoothingF ε (n / X) = 0 := by
    have hnx : ¬ (n : ℝ) / X ≤ 1 := by linarith
    simp [Upper, hnx, smoothIs0 n hn]

  have hL := SmoothedChebyshevClose_aux SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt
    hLowerZero C C_eq ε ε_pos ε_lt_one X X_pos X_gt_three X_bound_1 X_bound_2
    hLowerAbove hLowerBelow hLowerOne hLowerOuter
  have hU := SmoothedChebyshevClose_aux SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt
    hUpperZero C C_eq ε ε_pos ε_lt_one X X_pos X_gt_three X_bound_1 X_bound_2
    hUpperAbove hUpperBelow hUpperOne hUpperOuter

  let Y := ⌊X⌋₊
  let N := ⌊X * (1 + c₂ * ε)⌋₊ + 1
  have hXN : X < (N : ℝ) := by
    have ho : X < X * (1 + c₂ * ε) := by nlinarith
    exact ho.trans (by simpa [N] using Nat.lt_floor_add_one (X * (1 + c₂ * ε)))
  have hYN : Y + 1 ≤ N := by
    have hYlt : Y < N := by
      change ⌊X⌋₊ < N
      exact (Nat.floor_lt X_pos.le).2 hXN
    omega

  have hFzero (n : ℕ) (hn : n ∉ Finset.range N) :
      Smooth1 SmoothingF ε ((n : ℝ) / X) = 0 := by
    have hnN : N ≤ n := by simpa [Finset.mem_range] using hn
    apply smoothIs0
    rw [le_div_iff₀ X_pos]
    have houtN : X * (1 + c₂ * ε) < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one (X * (1 + c₂ * ε))
    have hnNr : (N : ℝ) ≤ n := by exact_mod_cast hnN
    simpa [mul_comm] using houtN.le.trans hnNr
  have hfilt : (Finset.range N).filter (fun n => n ≤ Y) = Finset.range (Y + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hOutsideCutoff (n : ℕ) (hn : n ∉ Finset.range N) : ¬ (n : ℝ) / X ≤ 1 := by
    rw [not_le, one_lt_div X_pos]
    have hnN : N ≤ n := by simpa [Finset.mem_range] using hn
    have hnNr : (N : ℝ) ≤ n := by exact_mod_cast hnN
    exact hXN.trans_le hnNr

  have htwistedFinite : twistedSmoothedPsi χ SmoothingF ε X =
      ∑ n ∈ Finset.range N, twistedVonMangoldtCoeff χ n * Smooth1 SmoothingF ε (n / X) := by
    unfold twistedSmoothedPsi
    apply tsum_eq_sum (s := Finset.range N)
    intro n hn
    simp [hFzero n hn]
  have hprefixFinite : AnalyticNumberTheory.LargeSieve.lambdaCharacterPrefix Y q χ =
      ∑ n ∈ Finset.range N,
        twistedVonMangoldtCoeff χ n * (if n ≤ Y then (1 : ℝ) else 0) := by
    rw [AnalyticNumberTheory.LargeSieve.lambdaCharacterPrefix]
    rw [← hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    split_ifs with h
    · simp [twistedVonMangoldtCoeff, AnalyticNumberTheory.LargeSieve.lambdaNatCoeff]
    · simp

  have hLowerFinite : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Lower SmoothingF ε (n / X)) =
      ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * Lower SmoothingF ε (n / X) := by
    apply tsum_eq_sum (s := Finset.range N)
    intro n hn
    have hnx := hOutsideCutoff n hn
    simp [Lower, hnx]
  have hUpperFinite : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Upper SmoothingF ε (n / X)) =
      ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * Upper SmoothingF ε (n / X) := by
    apply tsum_eq_sum (s := Finset.range N)
    intro n hn
    have hnx := hOutsideCutoff n hn
    simp [Upper, hnx, hFzero n hn]

  have hpsi : Chebyshev.psi X = ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * (if n ≤ Y then (1 : ℝ) else 0) := by
    rw [Chebyshev.psi_eq_sum_range]
    rw [← hfilt, Finset.sum_filter]
    simp

  have hfloor (n : ℕ) : n ≤ Y ↔ (n : ℝ) / X ≤ 1 := by
    rw [div_le_one X_pos]
    exact Nat.le_floor_iff X_pos.le

  have hpoint (n : ℕ) (hn : n ∈ Finset.range N) :
      ‖twistedVonMangoldtCoeff χ n *
          (Smooth1 SmoothingF ε (n / X) - (if n ≤ Y then (1 : ℝ) else 0))‖ ≤
        ArithmeticFunction.vonMangoldt n * ((if n ≤ Y then (1 : ℝ) else 0) - Lower SmoothingF ε (n / X) +
          (Upper SmoothingF ε (n / X) - (if n ≤ Y then (1 : ℝ) else 0))) := by
    by_cases hn0 : n = 0
    · simp [hn0, twistedVonMangoldtCoeff]
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hchar : ‖χ n‖ ≤ 1 := norm_le_one χ n
    have hF0 := smooth1BddBelow n hnpos
    have hF1 := smooth1BddAbove n hnpos
    rw [norm_mul]
    rw [twistedVonMangoldtCoeff, norm_mul]
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : ArithmeticFunction.vonMangoldt n * ‖χ n‖ ≤
        ArithmeticFunction.vonMangoldt n :=
      mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hchar
    apply (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    by_cases hny : n ≤ Y
    · have hnx : (n : ℝ) / X ≤ 1 := (hfloor n).mp hny
      simp [hny, Lower, Upper, hnx, abs_of_nonpos (sub_nonpos.mpr hF1)]
    · have hnx : ¬ (n : ℝ) / X ≤ 1 := fun h => hny ((hfloor n).mpr h)
      simp [hny, Lower, Upper, hnx, abs_of_nonneg hF0]

  rw [htwistedFinite, hprefixFinite, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    ‖∑ n ∈ Finset.range N, twistedVonMangoldtCoeff χ n *
        (Smooth1 SmoothingF ε (n / X) - (if n ≤ Y then (1 : ℝ) else 0))‖
        ≤ ∑ n ∈ Finset.range N, ‖twistedVonMangoldtCoeff χ n *
          (Smooth1 SmoothingF ε (n / X) - (if n ≤ Y then (1 : ℝ) else 0))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n *
        ((if n ≤ Y then (1 : ℝ) else 0) - Lower SmoothingF ε (n / X) +
          (Upper SmoothingF ε (n / X) - (if n ≤ Y then (1 : ℝ) else 0))) :=
      Finset.sum_le_sum hpoint
    _ = ‖((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Lower SmoothingF ε (n / X) : ℝ) : ℂ) - Chebyshev.psi X‖ +
        ‖((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Upper SmoothingF ε (n / X) : ℝ) : ℂ) - Chebyshev.psi X‖ := by
      rw [hLowerFinite, hUpperFinite, hpsi]
      have hLle : (∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * Lower SmoothingF ε (n / X)) ≤
          ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * (if n ≤ Y then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases hn0 : n = 0
        · simp [hn0]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
        by_cases hny : n ≤ Y
        · have hnx : (n : ℝ) / X ≤ 1 := (hfloor n).mp hny
          simpa [hny, Lower, hnx] using smooth1BddAbove n hnpos
        · have hnx : ¬ (n : ℝ) / X ≤ 1 := fun h => hny ((hfloor n).mpr h)
          simp [hny, Lower, hnx]
      have hIleU : (∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * (if n ≤ Y then (1 : ℝ) else 0)) ≤
          ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * Upper SmoothingF ε (n / X) := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases hn0 : n = 0
        · simp [hn0, Upper]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
        by_cases hny : n ≤ Y
        · have hnx : (n : ℝ) / X ≤ 1 := (hfloor n).mp hny
          simp [hny, Upper, hnx]
        · have hnx : ¬ (n : ℝ) / X ≤ 1 := fun h => hny ((hfloor n).mpr h)
          simpa [hny, Upper, hnx] using smooth1BddBelow n hnpos
      rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hLle),
        abs_of_nonneg (sub_nonneg.mpr hIleU)]
      simp_rw [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    _ ≤ C * ε * X * Real.log X + C * ε * X * Real.log X := add_le_add hL hU
    _ = 2 * C * ε * X * Real.log X := by ring

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedQuadraticConditionalErrorAssembly

open Set Function Filter Complex Real MeasureTheory

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogDerivativeBound

noncomputable def dirichletLTwistedSmoothedQuadraticConditionalLeft
    (A c η : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  1 - dirichletLQuadraticConditionalCrossZeroWidth A c η q T

noncomputable def dirichletLTwistedSmoothedQuadraticConditionalDelta
    (A c η : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  dirichletLQuadraticConditionalCrossZeroWidth A c η q T / 4

noncomputable def dirichletLTwistedSmoothedQuadraticConditionalRight
    (A c η : ℝ) (q : ℕ) (T : ℝ) : ℝ :=
  1 + dirichletLTwistedSmoothedQuadraticConditionalDelta A c η q T

noncomputable def dirichletLTwistedSmoothedQuadraticConditionalRectangle
    (A c η : ℝ) (q : ℕ) (T : ℝ) : Set ℂ :=
  ((dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T : ℂ) - I * T).Rectangle
    (dirichletLTwistedSmoothedQuadraticConditionalRight A c η q T + I * T)

theorem norm_logDerivative_le_on_quadraticConditionalPerronLeft
    (Z : ℝ) (hZ : 0 < Z)
    (hzeta : ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {A c η T t : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hAsmall : A ≤ 1 / (16 * Z * 192 ^ 4))
    (hc : 0 < c) (hη : 0 < η) (hT : 0 < T)
    (hSiegel : c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re)
    (hw : 0 < dirichletLQuadraticConditionalCrossZeroWidth A c η q T)
    (ht : |t| ≤ T) :
    ‖deriv χ.LFunction
        (dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T + I * t) /
      χ.LFunction
        (dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T + I * t)‖ ≤
      (128 * dirichletLQuadraticConditionalCentralH q T ^ 2) /
          (c * (q : ℝ) ^ (-η)) +
        dirichletLQuadraticConditionalFixedH q
            (dirichletLQuadraticConditionalCentralHeight c η q T) T ^ 12 /
          (A * (q : ℝ) ^ (-2 * η)) := by
  apply norm_logDerivative_le_on_quadraticConditionalWholeBand
    Z hZ hzeta χ hquad hχ hA hAc hAhalf hAsmall hc hη hT hSiegel
  · rfl
  · dsimp only [dirichletLTwistedSmoothedQuadraticConditionalLeft]
    linarith
  · exact ht

theorem twistedSmoothedPerronIntegrand_holomorphicOn_quadraticConditionalRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {A A₀ c η T : ℝ} (_hAA₀ : A ≤ A₀) (_hA : 0 < A)
    (_hc : 0 < c) (_hη : 0 < η) (hT : 0 < T) (hχ : χ ≠ 1)
    (hw : 0 < dirichletLQuadraticConditionalCrossZeroWidth A c η q T)
    (hw2 : dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤ 1 / 2)
    (hwidthle : dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤
      dirichletLQuadraticConditionalCrossZeroWidth A₀ c η q T)
    (hzero : ∀ s ∈ dirichletLQuadraticConditionalCrossZeroRectangle A₀ c η q T,
      χ.LFunction s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1) :
    HolomorphicOn (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
      (dirichletLTwistedSmoothedQuadraticConditionalRectangle A c η q T) := by
  have hleftRight : dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T ≤
      dirichletLTwistedSmoothedQuadraticConditionalRight A c η q T := by
    dsimp only [dirichletLTwistedSmoothedQuadraticConditionalLeft,
      dirichletLTwistedSmoothedQuadraticConditionalRight,
      dirichletLTwistedSmoothedQuadraticConditionalDelta]
    linarith only [hw]
  have hsub : dirichletLTwistedSmoothedQuadraticConditionalRectangle A c η q T ⊆
      dirichletLQuadraticConditionalCrossZeroRectangle A₀ c η q T := by
    intro s hs
    rw [dirichletLTwistedSmoothedQuadraticConditionalRectangle, Complex.Rectangle,
      Complex.mem_reProdIm] at hs
    norm_num at hs
    rw [Set.uIcc_of_le hleftRight, Set.uIcc_of_le (by linarith : -T ≤ T)] at hs
    simp only [mem_Icc] at hs
    rw [dirichletLQuadraticConditionalCrossZeroRectangle, Complex.Rectangle,
      Complex.mem_reProdIm]
    norm_num
    have hcross : 1 - dirichletLQuadraticConditionalCrossZeroWidth A₀ c η q T ≤ 2 := by
      have hw0 : 0 ≤ dirichletLQuadraticConditionalCrossZeroWidth A₀ c η q T :=
        hwidthle.trans' hw.le
      linarith
    rw [Set.uIcc_of_le hcross, Set.uIcc_of_le (by linarith : -T ≤ T)]
    refine ⟨⟨?_, ?_⟩, hs.2⟩
    · dsimp only [dirichletLTwistedSmoothedQuadraticConditionalLeft] at hs
      linarith
    · dsimp only [dirichletLTwistedSmoothedQuadraticConditionalRight,
        dirichletLTwistedSmoothedQuadraticConditionalDelta] at hs
      linarith
  have hlog : HolomorphicOn (fun s => -deriv χ.LFunction s / χ.LFunction s)
      (dirichletLTwistedSmoothedQuadraticConditionalRectangle A c η q T) := by
    have hL : Differentiable ℂ χ.LFunction :=
      DirichletCharacter.differentiable_LFunction hχ
    exact hL.deriv.differentiableOn.neg.div hL.differentiableOn
      (fun s hs => hzero s (hsub hs))
  apply DifferentiableOn.mul
  · apply DifferentiableOn.mul hlog
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    apply Smooth1MellinDifferentiable diffν suppν ⟨hε, hε1⟩ νpos mass_one
    rw [dirichletLTwistedSmoothedQuadraticConditionalRectangle, Complex.Rectangle,
      Complex.mem_reProdIm] at hs
    norm_num at hs
    have hedge : 0 < dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T := by
      dsimp only [dirichletLTwistedSmoothedQuadraticConditionalLeft]
      linarith
    rw [Set.uIcc_of_le hleftRight] at hs
    linarith [hs.1.1]
  · intro s _
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_cpow (by fun_prop)
    left
    norm_cast
    exact ne_of_gt hX

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.DirichLTwistedSmoothedQuadraticConditionalContourNorm

open Set Function Filter Complex Real MeasureTheory

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogDerivativeBound

open DirichletLGlobalConductorLogValueBound

theorem norm_logDerivative_le_on_quadraticConditionalPerronHorizontal
    (Z : ℝ) (hZ : 0 < Z)
    (hzeta : ∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
      ‖riemannZeta (1 + x + I * u)‖ ≤
        Z * (1 + Real.log (|u| + 2) + 1 / |u|))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1)
    {A c η T σ t : ℝ}
    (hA : 0 < A) (hAc : A ≤ c / 256) (hAhalf : A ≤ 1 / 2)
    (hAsmall : A ≤ 1 / (16 * Z * 192 ^ 4))
    (hc : 0 < c) (hη : 0 < η) (hT : 3 ≤ T)
    (hSiegel : c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re)
    (ht : |t| = T)
    (hσleft : dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T ≤ σ)
    (hσright : σ ≤ dirichletLTwistedSmoothedQuadraticConditionalRight A c η q T) :
    ‖deriv χ.LFunction (σ + I * t) / χ.LFunction (σ + I * t)‖ ≤
      2 * ((128 * dirichletLQuadraticConditionalCentralH q T ^ 2) /
          (c * (q : ℝ) ^ (-η)) +
        dirichletLQuadraticConditionalFixedH q
            (dirichletLQuadraticConditionalCentralHeight c η q T) T ^ 12 /
          (A * (q : ℝ) ^ (-2 * η))) := by
  let τ := dirichletLQuadraticConditionalCentralHeight c η q T
  let H := dirichletLQuadraticConditionalFixedH q τ T
  let p : ℝ := (q : ℝ) ^ (-2 * η)
  let x : ℝ := A * p / H ^ 12
  have hT0 : 0 < T := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcentralH : 0 < dirichletLQuadraticConditionalCentralH q T := by
    dsimp only [dirichletLQuadraticConditionalCentralH]
    have hcut : (1 : ℝ) ≤ dirichletLNonquadraticConductorLogCutoff q T := by
      exact_mod_cast (show 1 ≤ dirichletLNonquadraticConductorLogCutoff q T by
        unfold dirichletLNonquadraticConductorLogCutoff
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by
          unfold dirichletLNonquadraticConductorLogHeightBlock
          omega)))
    linarith [Real.log_nonneg hcut]
  have hτ : 0 < τ := by
    dsimp only [τ, dirichletLQuadraticConditionalCentralHeight]
    exact lt_min hT0 (div_pos (mul_pos hc (Real.rpow_pos_of_pos hq _))
      (mul_pos (by norm_num) (sq_pos_of_pos hcentralH)))
  have hτT : τ ≤ T := by
    dsimp only [τ, dirichletLQuadraticConditionalCentralHeight]
    exact min_le_left _ _
  have htlow : τ ≤ |t| := by rw [ht]; exact hτT
  have htT : |t| ≤ T := ht.le
  have hfixed : dirichletLQuadraticConditionalPowerZeroFreeH q t ≤ H := by
    simpa only [H, τ] using
      dirichletLQuadraticConditionalPowerZeroFreeH_le_fixedH hτ hτT htlow htT
  have hH1 : 1 ≤ H :=
    (one_le_dirichletLQuadraticConditionalPowerZeroFreeH q t).trans hfixed
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : 0 < p := by
    dsimp only [p]
    exact Real.rpow_pos_of_pos hq _
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hxhalf : x ≤ 1 / 2 := by
    dsimp only [x]
    exact (div_le_self (mul_nonneg hA.le hp.le) (one_le_pow₀ hH1)).trans
      ((mul_le_of_le_one_right hA.le hp1).trans hAhalf)
  have hleft : dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T = 1 - x := by
    rfl
  have hright : dirichletLTwistedSmoothedQuadraticConditionalRight A c η q T =
      1 + x / 4 := by rfl
  by_cases hσone : σ ≤ 1
  · have hband := norm_logDerivative_le_on_quadraticConditionalWholeBand
      Z hZ hzeta χ hquad hχ hA hAc hAhalf hAsmall hc hη hT0 hSiegel
      (by simpa only [dirichletLTwistedSmoothedQuadraticConditionalLeft] using hσleft)
      hσone htT
    exact hband.trans (by
      have hcentral : 0 ≤ (128 * dirichletLQuadraticConditionalCentralH q T ^ 2) /
          (c * (q : ℝ) ^ (-η)) := by positivity
      have hann : 0 ≤ H ^ 12 / (A * p) := by positivity
      dsimp only [H, p, τ] at hann ⊢
      nlinarith)
  · have hσone' : 1 ≤ σ := le_of_not_ge hσone
    have hσtwo : σ ≤ 2 := by
      rw [hright] at hσright
      linarith
    have hnear1 : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ 1 :=
      sub_le_self _ (one_div_pos.mpr (log_conductorHeightCutoff_pos χ hχ t)).le
    have hlog0 : 0 ≤ 1 + Real.log (dirichletLConductorHeightCutoff q t) := by
      linarith [log_conductorHeightCutoff_pos χ hχ t]
    have hlogH : 1 + Real.log (dirichletLConductorHeightCutoff q t) ≤ H :=
      (one_add_log_conductorHeightCutoff_le_quadraticH q t).trans hfixed
    have hlower1 : 64 * H ^ 2 * x ≤ ‖χ.LFunction (1 + I * t)‖ := by
      have h := norm_LFunction_ge_on_quadraticConditionalAnnulus
        Z hZ hzeta χ hquad hχ hA hAhalf hAsmall hη hτ hτT
        (β := 1) (t := t) (by
          dsimp only [dirichletLQuadraticConditionalFixedLeft, x, p, H, τ]
          linarith) (le_refl 1) htlow htT
      change 64 * H ^ 2 * x ≤ ‖χ.LFunction (1 + I * t)‖
      exact h
    have hdiff0 := norm_LFunction_sub_le_sixtyfour_mul_conductorHeightLogSq
      χ hχ (σ₁ := 1) (σ₂ := σ) (t := t) (by norm_num) hnear1 hσone' hσtwo
    have hdiff : ‖χ.LFunction (σ + I * t) - χ.LFunction (1 + I * t)‖ ≤
        16 * H ^ 2 * x := by
      calc
        _ ≤ 64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 *
            (σ - 1) := by convert hdiff0 using 1; push_cast; ring
        _ ≤ 64 * H ^ 2 * (x / 4) := by
          rw [hright] at hσright
          apply mul_le_mul
          · gcongr
          · linarith
          · linarith
          · positivity
        _ = 16 * H ^ 2 * x := by ring
    have hlowerσ : 48 * H ^ 2 * x ≤ ‖χ.LFunction (σ + I * t)‖ := by
      have htri := norm_add_le
        (χ.LFunction (1 + I * t) - χ.LFunction (σ + I * t))
        (χ.LFunction (σ + I * t))
      rw [sub_add_cancel, norm_sub_rev] at htri
      linarith only [hlower1, hdiff, htri]
    have hnearσ : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ σ :=
      hnear1.trans hσone'
    have hderiv :=
      norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
        χ hχ (σ := σ) (t := t) (by linarith) hσtwo hnearσ
    have hderivH : ‖deriv χ.LFunction (σ + I * t)‖ ≤ 64 * H ^ 2 :=
      hderiv.trans (by gcongr)
    have hquot : ‖deriv χ.LFunction (σ + I * t) / χ.LFunction (σ + I * t)‖ ≤
        2 / x := by
      rw [norm_div]
      calc
        _ ≤ (64 * H ^ 2) / (48 * H ^ 2 * x) :=
          div_le_div₀ (by positivity) hderivH (by positivity) hlowerσ
        _ ≤ 2 / x := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hH]
    calc
      _ ≤ 2 / x := hquot
      _ = 2 * (H ^ 12 / (A * p)) := by
        dsimp only [x]
        field_simp [hA.ne', hp.ne', hH.ne']
      _ ≤ 2 * ((128 * dirichletLQuadraticConditionalCentralH q T ^ 2) /
            (c * (q : ℝ) ^ (-η)) + H ^ 12 / (A * p)) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)
      _ = _ := by rfl

theorem exists_dirichletLTwistedSmoothedQuadraticConditionalContourNormBounds
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : support ν ⊆ Icc (1 / 2) 2) :
    ∃ C > 0, ∀ (Z : ℝ), 0 < Z →
      (∀ (x u : ℝ), 0 < x → x ≤ 1 → u ≠ 0 →
        ‖riemannZeta (1 + x + I * u)‖ ≤
          Z * (1 + Real.log (|u| + 2) + 1 / |u|)) →
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
        {A c η T ε X : ℝ}, χ ^ 2 = 1 → χ ≠ 1 →
        0 < A → A ≤ c / 256 → A ≤ 1 / 2 →
        A ≤ 1 / (16 * Z * 192 ^ 4) → 0 < c → 0 < η → 3 ≤ T →
        c * (q : ℝ) ^ (-η) ≤ (χ.LFunction 1).re →
        0 < ε → ε < 1 → 1 ≤ X →
        let Q := (128 * dirichletLQuadraticConditionalCentralH q T ^ 2) /
              (c * (q : ℝ) ^ (-η)) +
            dirichletLQuadraticConditionalFixedH q
                (dirichletLQuadraticConditionalCentralHeight c η q T) T ^ 12 /
              (A * (q : ℝ) ^ (-2 * η))
        let a := dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T
        let b := dirichletLTwistedSmoothedQuadraticConditionalRight A c η q T
        ‖VIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
            a (-T) T‖ ≤ C * T * Q * X ^ a / ε ∧
        ‖HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
            a b T‖ ≤ C * Q * X ^ b / (ε * (1 + T ^ 2)) ∧
        ‖HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X)
            a b (-T)‖ ≤ C * Q * X ^ b / (ε * (1 + T ^ 2)) := by
  obtain ⟨M, hM, hMellin⟩ := MellinOfSmooth1b diffν suppν
  refine ⟨16 * M, by positivity, ?_⟩
  intro Z hZ hzeta q _ χ A c η T ε X hquad hχ hA hAc hAhalf hAsmall hc hη hT
    hSiegel hε hε1 hX
  dsimp only
  let Q := (128 * dirichletLQuadraticConditionalCentralH q T ^ 2) /
        (c * (q : ℝ) ^ (-η)) +
      dirichletLQuadraticConditionalFixedH q
          (dirichletLQuadraticConditionalCentralHeight c η q T) T ^ 12 /
        (A * (q : ℝ) ^ (-2 * η))
  let a := dirichletLTwistedSmoothedQuadraticConditionalLeft A c η q T
  let b := dirichletLTwistedSmoothedQuadraticConditionalRight A c η q T
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hT0 : 0 < T := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hcut : (1 : ℝ) ≤ dirichletLNonquadraticConductorLogCutoff q T := by
    exact_mod_cast (show 1 ≤ dirichletLNonquadraticConductorLogCutoff q T by
      unfold dirichletLNonquadraticConductorLogCutoff
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne q) (by
        unfold dirichletLNonquadraticConductorLogHeightBlock
        omega)))
  have hcentralH : 0 < dirichletLQuadraticConditionalCentralH q T := by
    dsimp only [dirichletLQuadraticConditionalCentralH]
    linarith [Real.log_nonneg hcut]
  have htau : 0 < dirichletLQuadraticConditionalCentralHeight c η q T := by
    dsimp only [dirichletLQuadraticConditionalCentralHeight]
    exact lt_min hT0 (div_pos (mul_pos hc (Real.rpow_pos_of_pos hq _))
      (mul_pos (by norm_num) (sq_pos_of_pos hcentralH)))
  have hH1 : 1 ≤ dirichletLQuadraticConditionalFixedH q
      (dirichletLQuadraticConditionalCentralHeight c η q T) T := by
    dsimp only [dirichletLQuadraticConditionalFixedH]
    have hlog : 0 ≤ Real.log (dirichletLNonquadraticConductorLogCutoff q T) :=
      Real.log_nonneg hcut
    have hlogT : 0 ≤ Real.log (2 * T + 2) := Real.log_nonneg (by linarith)
    have hinv : 0 < 1 / (2 * dirichletLQuadraticConditionalCentralHeight c η q T) := by
      positivity
    linarith
  have hH : 0 < dirichletLQuadraticConditionalFixedH q
      (dirichletLQuadraticConditionalCentralHeight c η q T) T :=
    lt_of_lt_of_le zero_lt_one hH1
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hw : 0 < dirichletLQuadraticConditionalCrossZeroWidth A c η q T := by
    dsimp only [dirichletLQuadraticConditionalCrossZeroWidth]
    positivity
  have hp1 : (q : ℝ) ^ (-2 * η) ≤ 1 := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : -2 * η ≤ 0)
  have hpow : 1 ≤ dirichletLQuadraticConditionalFixedH q
      (dirichletLQuadraticConditionalCentralHeight c η q T) T ^ 12 := one_le_pow₀ hH1
  have hw2 : dirichletLQuadraticConditionalCrossZeroWidth A c η q T ≤ 1 / 2 := by
    dsimp only [dirichletLQuadraticConditionalCrossZeroWidth]
    calc
      A * (q : ℝ) ^ (-2 * η) /
          dirichletLQuadraticConditionalFixedH q
              (dirichletLQuadraticConditionalCentralHeight c η q T) T ^ 12 ≤ A := by
        exact (div_le_self (by positivity) hpow).trans
          (mul_le_of_le_one_right hA.le hp1)
      _ ≤ 1 / 2 := hAhalf
  have ha : (1 / 2 : ℝ) ≤ a := by
    dsimp only [a, dirichletLTwistedSmoothedQuadraticConditionalLeft]
    linarith
  have hb : b ≤ 2 := by
    dsimp only [b, dirichletLTwistedSmoothedQuadraticConditionalRight,
      dirichletLTwistedSmoothedQuadraticConditionalDelta]
    linarith
  have hab : a ≤ b := by
    dsimp only [a, b, dirichletLTwistedSmoothedQuadraticConditionalLeft,
      dirichletLTwistedSmoothedQuadraticConditionalRight,
      dirichletLTwistedSmoothedQuadraticConditionalDelta]
    linarith
  have verticalPoint (t : ℝ) (ht' : |t| ≤ T) :
      ‖DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X (a + t * I)‖ ≤
        Q * (4 * M / ε) * X ^ a := by
    have hlog := norm_logDerivative_le_on_quadraticConditionalPerronLeft
      Z hZ hzeta χ hquad hχ hA hAc hAhalf hAsmall hc hη hT0 hSiegel hw ht'
    have hm := hMellin (1 / 2) (by norm_num) (a + t * I)
      (by simp; norm_num at ha ⊢; exact ha) (by simp; exact (hab.trans hb)) ε hε hε1
    have hnormsq : (1 / 4 : ℝ) ≤ ‖(a : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith [sq_nonneg t]
    have hm' : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (a + t * I)‖ ≤ 4 * M / ε := by
      calc
        _ ≤ M * (ε * ‖(a : ℂ) + t * I‖ ^ 2)⁻¹ := hm
        _ ≤ M * (ε * (1 / 4))⁻¹ := by gcongr
        _ = 4 * M / ε := by field_simp
    have hXnorm : ‖(X : ℂ) ^ ((a : ℂ) + t * I)‖ = X ^ a := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      simp
    dsimp only [DirichletCharacter.twistedSmoothedPerronIntegrand]
    rw [norm_mul, norm_mul, hXnorm]
    have hlog' : ‖-deriv χ.LFunction (a + t * I) / χ.LFunction (a + t * I)‖ ≤ Q := by
      simpa only [neg_div, norm_neg, a, Q, mul_comm] using hlog
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hlog' hm' (norm_nonneg _) (by positivity)) (Real.rpow_nonneg hX0.le _)
  have horizontalPoint (σ t : ℝ) (hσa : a ≤ σ) (hσb : σ ≤ b) (ht' : |t| = T) :
      ‖DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X (σ + t * I)‖ ≤
        (2 * Q) * (2 * M / (ε * (1 + T ^ 2))) * X ^ b := by
    have hlog := norm_logDerivative_le_on_quadraticConditionalPerronHorizontal
      Z hZ hzeta χ hquad hχ hA hAc hAhalf hAsmall hc hη hT hSiegel ht'
      (by simpa only [a] using hσa) (by simpa only [b] using hσb)
    have hm := hMellin (1 / 2) (by norm_num) (σ + t * I)
      (by simp; linarith) (by simp; exact hσb.trans hb) ε hε hε1
    have hnormsq : T ^ 2 ≤ ‖(σ : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      have ht2 := congrArg (fun u : ℝ => u ^ 2) ht'
      rw [sq_abs] at ht2
      nlinarith [sq_nonneg σ]
    have hinvDen : (T ^ 2)⁻¹ ≤ 2 * (1 + T ^ 2)⁻¹ := by
      rw [show (T ^ 2)⁻¹ = 1 / T ^ 2 by rw [one_div],
        show 2 * (1 + T ^ 2)⁻¹ = 2 / (1 + T ^ 2) by rw [div_eq_mul_inv]]
      rw [div_le_div_iff₀ (sq_pos_of_pos hT0) (by positivity)]
      nlinarith [sq_nonneg T]
    have hm' : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I)‖ ≤
        2 * M / (ε * (1 + T ^ 2)) := by
      calc
        _ ≤ M * (ε * ‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ := hm
        _ ≤ M * (2 / (ε * (1 + T ^ 2))) := by
          gcongr
          rw [mul_inv_rev]
          calc
            (‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ * ε⁻¹ ≤
                (2 * (1 + T ^ 2)⁻¹) * ε⁻¹ := by
              gcongr
              exact (inv_anti₀ (sq_pos_of_pos hT0) hnormsq).trans hinvDen
            _ = 2 / (ε * (1 + T ^ 2)) := by field_simp [hε.ne']
        _ = 2 * M / (ε * (1 + T ^ 2)) := by ring
    have hXnorm : ‖(X : ℂ) ^ ((σ : ℂ) + t * I)‖ = X ^ σ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      simp
    have hXpow : X ^ σ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX hσb
    dsimp only [DirichletCharacter.twistedSmoothedPerronIntegrand]
    rw [norm_mul, norm_mul, hXnorm]
    have hlog' : ‖-deriv χ.LFunction (σ + t * I) / χ.LFunction (σ + t * I)‖ ≤
        2 * Q := by
      simpa only [neg_div, norm_neg, Q, mul_comm] using hlog
    calc
      _ ≤ (2 * Q) * (2 * M / (ε * (1 + T ^ 2))) * X ^ σ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hlog' hm' (norm_nonneg _) (by positivity)) (Real.rpow_nonneg hX0.le _)
      _ ≤ _ := by gcongr
  have hvertical : ‖VIntegral
      (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X) a (-T) T‖ ≤
      (16 * M) * T * Q * X ^ a / ε := by
    rw [VIntegral, norm_smul, norm_I, one_mul]
    calc
      _ ≤ (Q * (4 * M / ε) * X ^ a) * |T - (-T)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht'
        rw [uIoc_of_le (by linarith)] at ht'
        apply verticalPoint t
        rw [abs_le]
        exact ⟨ht'.1.le, ht'.2⟩
      _ ≤ (16 * M) * T * Q * X ^ a / ε := by
        rw [abs_of_nonneg (by linarith)]
        field_simp [hε.ne']
        nlinarith [Real.rpow_nonneg hX0.le a]
  have horizontalBound (t : ℝ) (ht' : |t| = T) :
      ‖HIntegral (DirichletCharacter.twistedSmoothedPerronIntegrand χ ν ε X) a b t‖ ≤
      (16 * M) * Q * X ^ b / (ε * (1 + T ^ 2)) := by
    rw [HIntegral]
    calc
      _ ≤ ((2 * Q) * (2 * M / (ε * (1 + T ^ 2))) * X ^ b) * |b - a| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro σ hσ
        rw [uIoc_of_le hab] at hσ
        exact horizontalPoint σ t hσ.1.le hσ.2 ht'
      _ ≤ (16 * M) * Q * X ^ b / (ε * (1 + T ^ 2)) := by
        have hlen : |b - a| ≤ 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]
          dsimp only [a, b, dirichletLTwistedSmoothedQuadraticConditionalLeft,
            dirichletLTwistedSmoothedQuadraticConditionalRight,
            dirichletLTwistedSmoothedQuadraticConditionalDelta]
          linarith
        have hden : 0 < ε * (1 + T ^ 2) := by positivity
        calc
          _ ≤ ((2 * Q) * (2 * M / (ε * (1 + T ^ 2))) * X ^ b) * 2 := by
            gcongr
          _ ≤ (16 * M) * Q * X ^ b / (ε * (1 + T ^ 2)) := by
            field_simp [hden.ne']
            nlinarith [Real.rpow_nonneg hX0.le b]
  exact ⟨hvertical,
    horizontalBound T (by simp [abs_of_nonneg hT0.le]),
    horizontalBound (-T) (by rw [abs_neg, abs_of_nonneg hT0.le])⟩

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Chen1973.Chen1973Lemma6Equation21FiniteContour

noncomputable section

open Classical Complex Finset MeasureTheory Set Filter

open scoped BigOperators ArithmeticFunction Topology

namespace AnalyticNumberTheory.LargeSieve

theorem Eq21FiniteContour_rectangle_vertical_identity
    {f : ℂ → ℂ} {β α T : ℝ}
    (hβα : β ≤ α)
    (hT : 0 ≤ T)
    (hf : DifferentiableOn ℂ f {s : ℂ | β ≤ s.re ∧ s.re ≤ α ∧ |s.im| ≤ T}) :
    (∫ t in -T..T, chen1973VerticalSection f α t) -
        (∫ t in -T..T, chen1973VerticalSection f β t) =
      I * chen1973HorizontalSection f β α T := by
  have hrect : DifferentiableOn ℂ f
      (Set.uIcc (((β : ℂ) - T * I).re) (((α : ℂ) + T * I).re) ×ℂ
       Set.uIcc (((β : ℂ) - T * I).im) (((α : ℂ) + T * I).im)) := by
    apply hf.mono
    intro z hz
    have hzre : z.re ∈ Set.uIcc β α := by
      simpa [sub_re, mul_re, mul_zero, zero_mul] using hz.1
    have hzim : z.im ∈ Set.uIcc (-T) T := by
      simpa using hz.2
    rw [Set.uIcc_of_le hβα] at hzre
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hzim
    exact ⟨hzre.1, hzre.2, abs_le.mpr hzim⟩
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn f
    ((β : ℂ) - T * I) ((α : ℂ) + T * I) hrect
  simp only [sub_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, add_re, sub_im, mul_im, zero_add, mul_one, add_im,
    smul_eq_mul] at hc
  have hc' :
      ((∫ u in β..α, f (u + (-T) * I)) - ∫ u in β..α, f (u + T * I)) +
        I * (∫ t in -T..T, f (α + t * I)) -
        I * (∫ t in -T..T, f (β + t * I)) = 0 := by
    simpa only [zero_add, add_zero, ofReal_neg, sub_eq_add_neg] using hc
  have hc0 : chen1973HorizontalSection f β α T + I *
      ((∫ t in -T..T, chen1973VerticalSection f α t) -
        ∫ t in -T..T, chen1973VerticalSection f β t) = 0 := by
    unfold chen1973HorizontalSection chen1973VerticalSection
    linear_combination hc'
  have hc1 : I *
      ((∫ t in -T..T, chen1973VerticalSection f α t) -
        ∫ t in -T..T, chen1973VerticalSection f β t) =
      -chen1973HorizontalSection f β α T := by
    linear_combination hc0
  calc
    (∫ t in -T..T, chen1973VerticalSection f α t) -
          (∫ t in -T..T, chen1973VerticalSection f β t) =
        (-I) * (I * ((∫ t in -T..T, chen1973VerticalSection f α t) -
          ∫ t in -T..T, chen1973VerticalSection f β t)) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I]
            ring
    _ = (-I) * (-chen1973HorizontalSection f β α T) := by rw [hc1]
    _ = I * chen1973HorizontalSection f β α T := by ring

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Chen1973.Chen1973Lemma6Equation19UniformMoments

noncomputable section

open Classical Complex Finset Set

open scoped BigOperators ArithmeticFunction

namespace AnalyticNumberTheory.LargeSieve

set_option maxHeartbeats 800000 in

private theorem wu743_eq19SharpRealPackage : Chen1973Lemma2EquationThree :=
  chen1973Lemma2_equationThree_of_equationTwo
    (chen1973Lemma2_equationTwo_of_fareyEquationFour chen1973FareyEquationFour)

set_option maxHeartbeats 800000 in

def chen1973Lemma6Eq19SharpConstant : ℝ :=
  2 * Classical.choose wu743_eq19SharpRealPackage

set_option maxHeartbeats 800000 in

lemma chen1973Lemma6_eq19SharpConstant_pos :
    0 < chen1973Lemma6Eq19SharpConstant := by
  unfold chen1973Lemma6Eq19SharpConstant
  exact mul_pos (by norm_num) (Classical.choose_spec wu743_eq19SharpRealPackage).1

set_option maxHeartbeats 800000 in

theorem chen1973Lemma2_equationThree_complex_fixed
    (c : ℤ → ℂ) (M : ℤ) (N D Q : ℕ) (hD : 0 < D) :
    (∑ q ∈ Ioc D Q, (1 / (q.totient : ℝ)) *
      ∑ χ : PrimitiveCharacter q,
        ‖∑ n ∈ Icc (M + 1) (M + N), c n * χ.1 (n : ZMod q)‖ ^ 2) ≤
      chen1973Lemma6Eq19SharpConstant *
        ((Q : ℝ) + (N : ℝ) / D) *
        ∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2 := by
  let C : ℝ := Classical.choose wu743_eq19SharpRealPackage
  change _ ≤ 2 * C * ((Q : ℝ) + (N : ℝ) / D) *
    ∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2
  have hC := (Classical.choose_spec wu743_eq19SharpRealPackage).2
  let aR : ℤ → ℝ := fun n => (c n).re
  let aI : ℤ → ℝ := fun n => (c n).im
  have hp (q : ℕ) (χ : PrimitiveCharacter q) :
      ‖∑ n ∈ Icc (M + 1) (M + N), c n * χ.1 (n : ZMod q)‖ ^ 2 ≤
        2 * (‖chen1973PrimitiveAmplitude aR M N q χ‖ ^ 2 +
          ‖chen1973PrimitiveAmplitude aI M N q χ‖ ^ 2) := by
    let AR := chen1973PrimitiveAmplitude aR M N q χ
    let AI := chen1973PrimitiveAmplitude aI M N q χ
    have heq : (∑ n ∈ Icc (M + 1) (M + N), c n * χ.1 (n : ZMod q)) =
        AR + I * AI := by
      dsimp [AR, AI, chen1973PrimitiveAmplitude]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [aR, aI]
      calc
        c n * χ.1 (n : ZMod q) =
            (((c n).re : ℂ) + ((c n).im : ℂ) * I) * χ.1 (n : ZMod q) := by
              rw [Complex.re_add_im]
        _ = ((c n).re : ℂ) * χ.1 (n : ZMod q) +
            I * (((c n).im : ℂ) * χ.1 (n : ZMod q)) := by ring
    rw [heq]
    have h := norm_add_le AR (I * AI)
    have hI : ‖I * AI‖ = ‖AI‖ := by simp
    rw [hI] at h
    have hsquare : ‖AR + I * AI‖ ^ 2 ≤ (‖AR‖ + ‖AI‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    dsimp [AR, AI]
    nlinarith [sq_nonneg (‖AR‖ - ‖AI‖)]
  have hR := hC aR M N D Q hD
  have hI := hC aI M N D Q hD
  calc
    _ ≤ ∑ q ∈ Ioc D Q, (1 / (q.totient : ℝ)) *
        ∑ χ : PrimitiveCharacter q,
          2 * (‖chen1973PrimitiveAmplitude aR M N q χ‖ ^ 2 +
            ‖chen1973PrimitiveAmplitude aI M N q χ‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun χ hχ => hp q χ) (by positivity)
    _ = 2 * ((∑ q ∈ Ioc D Q, (1 / (q.totient : ℝ)) *
          ∑ χ : PrimitiveCharacter q, ‖chen1973PrimitiveAmplitude aR M N q χ‖ ^ 2) +
        (∑ q ∈ Ioc D Q, (1 / (q.totient : ℝ)) *
          ∑ χ : PrimitiveCharacter q, ‖chen1973PrimitiveAmplitude aI M N q χ‖ ^ 2)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      have hmul (a b : ℝ) : a * (2 * b) = 2 * (a * b) := by ring
      simp_rw [hmul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (C * ((Q : ℝ) + (N : ℝ) / D) * chen1973CoefficientEnergy aR M N +
        C * ((Q : ℝ) + (N : ℝ) / D) * chen1973CoefficientEnergy aI M N) := by
      gcongr
    _ = 2 * C * ((Q : ℝ) + (N : ℝ) / D) *
        ∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2 := by
      unfold chen1973CoefficientEnergy
      rw [show 2 * C * ((Q : ℝ) + (N : ℝ) / D) *
          (∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2) =
        2 * (C * ((Q : ℝ) + (N : ℝ) / D) *
          ∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2) by ring]
      apply congrArg (fun z : ℝ => 2 * z)
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply congrArg (fun z : ℝ => C * ((Q : ℝ) + (N : ℝ) / D) * z)
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [aR, aI]
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, sq_abs]
      ring

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingEquation223Contour

noncomputable section

open Classical Complex Finset MeasureTheory Set Filter

open scoped BigOperators Topology

namespace AnalyticNumberTheory.LargeSieve

set_option maxHeartbeats 800000 in

def panSourceG (f : ℕ → ℂ) (m n : ℕ) : ℂ :=
  if Nat.Coprime n m then f n else 0

set_option maxHeartbeats 800000 in

def panSourceD (m n : ℕ) : ℂ :=
  if Nat.Coprime n m ∧ Nat.Prime n then 1 else 0

set_option maxHeartbeats 800000 in

def panShortF₁ {q : ℕ} (m H : ℕ) (χ : PrimitiveCharacter q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 H, panSourceD m n * χ.1 (n : ZMod q) / (n : ℂ) ^ s

set_option maxHeartbeats 800000 in

def panDyadicG {q : ℕ} (f : ℕ → ℂ) (m A₁ A₂ k : ℕ)
    (χ : PrimitiveCharacter q) (s : ℂ) : ℂ :=
  ∑ a ∈ Finset.Ioc (2 ^ k * A₁) (min (2 ^ (k + 1) * A₁) A₂),
    panSourceG f m a * χ.1 (a : ZMod q) / (a : ℂ) ^ s

set_option maxHeartbeats 800000 in

theorem panFinitePolynomial_differentiable (S : Finset ℕ) (c : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) :
    Differentiable ℂ (fun s : ℂ => ∑ n ∈ S, c n / (n : ℂ) ^ s) := by
  apply Differentiable.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (hS n hn).ne'
  exact (differentiable_const _).div
    (differentiable_id.const_cpow (Or.inl hn0))
    (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))

set_option maxHeartbeats 800000 in

theorem panShortF₁_differentiable {q : ℕ} (m H : ℕ) (χ : PrimitiveCharacter q) :
    Differentiable ℂ (panShortF₁ m H χ) := by
  apply panFinitePolynomial_differentiable
  intro n hn
  exact (Finset.mem_Icc.mp hn).1

set_option maxHeartbeats 800000 in

theorem panSourceG_norm_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (m n : ℕ) :
    ‖panSourceG f m n‖ ≤ 1 := by
  unfold panSourceG
  split_ifs <;> simp [hf]

set_option maxHeartbeats 800000 in

theorem panSourceD_norm_le (m n : ℕ) : ‖panSourceD m n‖ ≤ 1 := by
  unfold panSourceD
  split_ifs <;> norm_num

set_option maxHeartbeats 800000 in

def panHalfSum (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (Real.sqrt n)⁻¹

set_option maxHeartbeats 800000 in

theorem panHalfSum_nonneg (N : ℕ) : 0 ≤ panHalfSum N := by
  unfold panHalfSum
  positivity

set_option maxHeartbeats 800000 in

theorem panFinitePolynomial_norm_le (S : Finset ℕ) (c : ℕ → ℂ)
    (N : ℕ) (hS : S ⊆ Finset.Icc 1 N) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖∑ n ∈ S, c n / (n : ℂ) ^ s‖ ≤ panHalfSum N := by
  calc
    _ ≤ ∑ n ∈ S, ‖c n / (n : ℂ) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (Real.sqrt n)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).1
      have hn0 : (0 : ℝ) < n := by linarith
      rw [norm_div, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      calc
        ‖c n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right (hc n hn) (Real.rpow_nonneg hn0.le _)
        _ ≤ 1 / Real.sqrt n := by
          apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn0)
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hn1 hs
        _ = _ := one_div _
    _ ≤ panHalfSum N := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS
      intro n _ _
      positivity

set_option maxHeartbeats 800000 in

theorem panShortF₁_norm_le {q : ℕ} (m H : ℕ) (χ : PrimitiveCharacter q)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) : ‖panShortF₁ m H χ s‖ ≤ panHalfSum H := by
  apply panFinitePolynomial_norm_le _ _ H (fun _ h => h) _ s hs
  intro n _
  rw [norm_mul]
  simpa only [one_mul] using
    mul_le_mul (panSourceD_norm_le m n) (χ.1.norm_le_one _)
      (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)

set_option maxHeartbeats 800000 in

theorem panDyadicG_norm_le {q : ℕ} (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (m A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) : ‖panDyadicG f m A₁ A₂ k χ s‖ ≤ panHalfSum A₂ := by
  apply panFinitePolynomial_norm_le _ _ A₂ _ _ s hs
  · intro a ha
    rcases Finset.mem_Ioc.mp ha with ⟨ha, hb⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hb.trans (min_le_right _ _)⟩
  · intro a _
    rw [norm_mul]
    simpa only [one_mul] using
      mul_le_mul (panSourceG_norm_le f hf m a) (χ.1.norm_le_one _)
        (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PanWangDingEquation223Source

noncomputable section

open Classical Complex Finset MeasureTheory Set Filter

open scoped BigOperators Topology

namespace AnalyticNumberTheory.LargeSieve

set_option maxHeartbeats 800000 in

def panSourceSigma (x : ℕ) : ℝ := 1 + 1 / Real.log x

set_option maxHeartbeats 800000 in

def panSourceHeight (x : ℕ) : ℝ := Real.exp (2 * (Real.log x) ^ 2)

set_option maxHeartbeats 800000 in

theorem panHalfSum_le (N : ℕ) : panHalfSum N ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp [panHalfSum]
  | succ N ih =>
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hNp : (0 : ℝ) < N + 1 := by positivity
    have ha := Real.sq_sqrt hN
    have hb := Real.sq_sqrt hNp.le
    have hab : Real.sqrt N ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hab0 := Real.sqrt_nonneg (N : ℝ)
    have hbp := Real.sqrt_pos.mpr hNp
    have hinv : (Real.sqrt ((N : ℝ) + 1))⁻¹ ≤
        2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N) := by
      rw [inv_eq_one_div, div_le_iff₀ hbp]
      nlinarith [sq_nonneg (Real.sqrt ((N : ℝ) + 1) - Real.sqrt N)]
    rw [panHalfSum, Finset.sum_Icc_succ_top (by omega)]
    change panHalfSum N + (Real.sqrt (↑(N + 1) : ℝ))⁻¹ ≤ _
    push_cast
    linarith

set_option maxHeartbeats 800000 in

theorem panSourceSigma_bounds {x : ℕ} (hx : 1 ≤ Real.log x) :
    1 / 2 ≤ panSourceSigma x ∧ panSourceSigma x ≤ 2 := by
  have hp : 0 < Real.log x := by linarith
  have hpos := one_div_pos.mpr hp
  have hle : 1 / Real.log x ≤ 1 := (div_le_one hp).mpr hx
  unfold panSourceSigma
  constructor <;> linarith

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerCutoff

noncomputable section

open Classical Complex Finset MeasureTheory Filter

open scoped BigOperators Topology

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

def lowConductor (x : ℕ) (B : ℝ) : ℝ := Real.log x ^ B

def upperConductor (x : ℕ) (B : ℝ) : ℝ :=
  Real.sqrt x / lowConductor x B

def conductorRadius (x : ℕ) (B : ℝ) (j : ℕ) : ℝ :=
  2 ^ j * lowConductor x B

def shortCutoff (R : ℝ) : ℕ := ⌊R ^ 2⌋₊

def conductorCell (R : ℝ) : Finset ℕ := Ioc ⌊R⌋₊ ⌊2 * R⌋₊

theorem mem_conductorCell_iff {R : ℝ} (hR : 0 ≤ R) (q : ℕ) :
    q ∈ conductorCell R ↔ R < q ∧ (q : ℝ) ≤ 2 * R := by
  simp only [conductorCell, mem_Ioc, Nat.floor_lt hR,
    Nat.le_floor_iff (by positivity : 0 ≤ 2 * R)]

theorem le_shortCutoff_iff (R : ℝ) (n : ℕ) :
    n ≤ shortCutoff R ↔ (n : ℝ) ≤ R ^ 2 :=
  Nat.le_floor_iff (sq_nonneg R)

theorem shortCutoff_le_square (R : ℝ) : (shortCutoff R : ℝ) ≤ R ^ 2 :=
  Nat.floor_le (sq_nonneg R)

theorem square_lt_shortCutoff_add_one (R : ℝ) :
    R ^ 2 < (shortCutoff R : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem shortCutoff_pos {R : ℝ} (hR : 1 ≤ R) : 1 ≤ shortCutoff R := by
  apply (le_shortCutoff_iff R 1).mpr
  simp only [Nat.cast_one]
  nlinarith

theorem square_le_two_mul_shortCutoff {R : ℝ} (hR : 1 ≤ R) :
    R ^ 2 ≤ 2 * (shortCutoff R : ℝ) := by
  have hH : (1 : ℝ) ≤ shortCutoff R := by exact_mod_cast shortCutoff_pos hR
  linarith [square_lt_shortCutoff_add_one R]

theorem radius_le_two_mul_floor {R : ℝ} (hR : 1 ≤ R) :
    R ≤ 2 * (⌊R⌋₊ : ℝ) := by
  have hfloor : (1 : ℝ) ≤ ⌊R⌋₊ := by
    have hn : 1 ≤ ⌊R⌋₊ :=
      (Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr (by simpa using hR)
    exact_mod_cast hn
  linarith [Nat.lt_floor_add_one R]

theorem lowConductor_ge_one {x : ℕ} {B : ℝ}
    (hx : 1 ≤ Real.log x) (hB : 0 ≤ B) : 1 ≤ lowConductor x B :=
  Real.one_le_rpow hx hB

theorem conductorRadius_ge_one {x : ℕ} {B : ℝ} (j : ℕ)
    (hx : 1 ≤ Real.log x) (hB : 0 ≤ B) : 1 ≤ conductorRadius x B j := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le hp (lowConductor_ge_one hx hB)

theorem upperConductor_square (x : ℕ) (B : ℝ) :
    upperConductor x B ^ 2 = (x : ℝ) / lowConductor x B ^ 2 := by
  rw [upperConductor, div_pow, Real.sq_sqrt (Nat.cast_nonneg x)]

theorem upperConductor_le_sqrt {x : ℕ} {B : ℝ}
    (hx : 1 ≤ Real.log x) (hB : 0 ≤ B) :
    upperConductor x B ≤ Real.sqrt x := by
  exact div_le_self (Real.sqrt_nonneg _) (lowConductor_ge_one hx hB)

theorem shortCutoff_le_x {x : ℕ} {B R : ℝ}
    (hx : 1 ≤ Real.log x) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hRD : R ≤ upperConductor x B) : shortCutoff R ≤ x := by
  apply Nat.floor_le_of_le
  have hRs := hRD.trans (upperConductor_le_sqrt hx hB)
  calc
    R ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ hR hRs 2
    _ = (x : ℝ) := Real.sq_sqrt (Nat.cast_nonneg x)

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.Chen1973.Chen1973Lemma6Equation19SourceParameters

noncomputable section

open Classical Complex Finset Set

open scoped BigOperators ArithmeticFunction

namespace AnalyticNumberTheory.LargeSieve

set_option maxRecDepth 1024 in

structure Chen1973Lemma6Eq19SourceParameters
    (x L B lastD level k : ℕ) : Prop where
  hx : 3 ≤ x
  hL : 0 < L
  hB : 0 < B
  hlevel : 1 ≤ level
  hlog_one : 1 ≤ Real.log x
  hL_lower : (L : ℝ) ≤ Real.log x ^ (100 : ℕ)
  hL_upper : Real.log x ^ (100 : ℕ) < L + 1
  hB_lower : (B : ℝ) ≤ (x : ℝ) ^ ((13 : ℝ) / 30)
  hB_upper : (x : ℝ) ^ ((13 : ℝ) / 30) < B + 1
  hbranch : chen1973Lemma6Eq19Cell x L B lastD level k

lemma chen1973Lemma6Eq19SourceParameters.log_pos
    {x L B lastD level k : ℕ}
    (P : Chen1973Lemma6Eq19SourceParameters x L B lastD level k) :
    0 < Real.log x := by
  exact lt_of_lt_of_le zero_lt_one P.hlog_one

end AnalyticNumberTheory.LargeSieve

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9LevelTransport

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem SignedWellFactorable.level_mono {k : ℕ} {L L' : ℝ} {c : ℕ → ℝ}
    (hc : SignedWellFactorable k L c) (hL : 1 ≤ L) (hLL' : L ≤ L') :
    SignedWellFactorable k L' c := by
  refine ⟨hc.1, ?_⟩
  intro R S hR hS hRS
  by_cases hLR : L ≤ R
  · obtain ⟨γ, ζ, hγ, hζ, hγb, hζb, heq⟩ := hc.2 L 1 hL le_rfl (mul_one L)
    exact ⟨γ, ζ, (fun n hn => ⟨(hγ n hn).1, (hγ n hn).2.trans hLR⟩),
      (fun n hn => ⟨(hζ n hn).1, (hζ n hn).2.trans hS⟩), hγb, hζb, heq⟩
  · have hR0 : 0 < R := by linarith
    have hdiv : 1 ≤ L / R := (le_div_iff₀ hR0).2 (by linarith)
    have hdivS : L / R ≤ S := (div_le_iff₀ hR0).2 (by nlinarith [hLL'])
    have hprod : R * (L / R) = L := by field_simp
    obtain ⟨γ, ζ, hγ, hζ, hγb, hζb, heq⟩ := hc.2 R (L / R) hR hdiv hprod
    exact ⟨γ, ζ, hγ,
      (fun n hn => ⟨(hζ n hn).1, (hζ n hn).2.trans hdivS⟩), hγb, hζb, heq⟩

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
