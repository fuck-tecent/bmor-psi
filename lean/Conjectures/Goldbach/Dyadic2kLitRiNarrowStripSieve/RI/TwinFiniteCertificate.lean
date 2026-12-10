import Conjectures.Goldbach.Dyadic2kLitP3starUpperSieveGrh.Proof1

open Finset

namespace Dyadic2k.RI
noncomputable section

open Dyadic2k.P3star (twinDefect twinFactor)

private def scaleNat : ℕ := 10 ^ 10

private def twinInitialBound : ℕ :=
  Classical.choose (show ∃ n : ℕ, n = 1001 from ⟨1001, rfl⟩)

private theorem twinInitialBound_eq : twinInitialBound = 1001 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 1001 from ⟨1001, rfl⟩)

def twinInitialRange : Finset ℕ := range twinInitialBound

theorem mem_twinInitialRange {n : ℕ} : n ∈ twinInitialRange ↔ n < 1001 := by
  rw [twinInitialRange, mem_range, twinInitialBound_eq]

private def roundedProductStep (n c : ℕ) : ℕ :=
  if n.Prime ∧ 2 < n then c * ((n - 1) ^ 2 - 1) / (n - 1) ^ 2 else c

private def roundedProductAt (lo init : ℕ) : ℕ → ℕ
  | 0 => init
  | n + 1 => roundedProductStep (lo + n) (roundedProductAt lo init n)

private def roundedProduct (n : ℕ) : ℕ := roundedProductAt 0 scaleNat n

private theorem roundedProduct_succ (n : ℕ) :
    roundedProduct (n + 1) = if n.Prime ∧ 2 < n then
      roundedProduct n * ((n - 1) ^ 2 - 1) / (n - 1) ^ 2 else roundedProduct n := by
  simp only [roundedProduct, roundedProductAt, zero_add, roundedProductStep]

private theorem roundedProductAt_add (lo init n m : ℕ) :
    roundedProductAt lo init (n + m) =
      roundedProductAt (lo + n) (roundedProductAt lo init n) m := by
  induction m with
  | zero => simp [roundedProductAt]
  | succ m ih =>
    rw [Nat.add_succ, roundedProductAt, roundedProductAt, ← Nat.add_assoc, ih]

private theorem rounded_mul_le (m p : ℕ) (hp : p.Prime ∧ 2 < p) :
    ((m * ((p - 1) ^ 2 - 1) / (p - 1) ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) * twinFactor p := by
  let d : ℕ := (p - 1) ^ 2
  have hp1 : 1 ≤ p := by omega
  have hd : 1 ≤ d := by
    have hp0 : 0 < p - 1 := by omega
    dsimp [d]
    exact Nat.pow_pos hp0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : ((m * (d - 1) / d : ℕ) : ℝ) * d ≤ (m : ℝ) * (d - 1) := by
    have hnat := Nat.div_mul_le_self (m * (d - 1)) d
    rw [← (show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub hd, Nat.cast_one])]
    exact_mod_cast hnat
  have heq : twinFactor p = 1 - 1 / (d : ℝ) := by
    unfold twinFactor twinDefect
    rw [ite_eq_left hp]
    simp [d, Nat.cast_sub hp1]
  change ((m * (d - 1) / d : ℕ) : ℝ) ≤ (m : ℝ) * twinFactor p
  apply (le_div_iff₀ hdR).mpr at hR
  calc
    _ ≤ (m : ℝ) * ((d : ℝ) - 1) / d := hR
    _ = _ := by rw [heq]; field_simp

private theorem roundedProduct_lower (n : ℕ) :
    (roundedProduct n : ℝ) / (scaleNat : ℝ) ≤ ∏ m ∈ range n, twinFactor m := by
  induction n with
  | zero => norm_num [roundedProduct, roundedProductAt, scaleNat]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    by_cases h : n.Prime ∧ 2 < n
    · simp only [roundedProduct_succ, h]
      calc
        _ ≤ (roundedProduct n : ℝ) * twinFactor n / (scaleNat : ℝ) :=
          div_le_div_of_nonneg_right (rounded_mul_le _ _ h) (by positivity)
        _ = ((roundedProduct n : ℝ) / (scaleNat : ℝ)) * twinFactor n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (Dyadic2k.P3star.twinFactor_pos n).le
    · simpa [roundedProduct_succ, twinFactor, twinDefect, h] using ih

set_option maxRecDepth 4096 in
private theorem certificate0 : roundedProductAt 0 10000000000 25 = 6659878706 := by decide

set_option maxRecDepth 4096 in
private theorem certificate1 : roundedProductAt 25 6659878706 25 = 6627822803 := by decide

set_option maxRecDepth 4096 in
private theorem certificate2 : roundedProductAt 50 6627822803 25 = 6617414472 := by decide

set_option maxRecDepth 4096 in
private theorem certificate3 : roundedProductAt 75 6617414472 25 = 6613770838 := by decide

set_option maxRecDepth 4096 in
private theorem certificate4 : roundedProductAt 100 6613770838 25 = 6610791406 := by decide

set_option maxRecDepth 4096 in
private theorem certificate5 : roundedProductAt 125 6610791406 25 = 6608977672 := by decide

set_option maxRecDepth 4096 in
private theorem certificate6 : roundedProductAt 150 6608977672 25 = 6607697401 := by decide

set_option maxRecDepth 4096 in
private theorem certificate7 : roundedProductAt 175 6607697401 25 = 6606582151 := by decide

set_option maxRecDepth 4096 in
private theorem certificate8 : roundedProductAt 200 6606582151 25 = 6606298292 := by decide

set_option maxRecDepth 4096 in
private theorem certificate9 : roundedProductAt 225 6606298292 25 = 6605687826 := by decide

set_option maxRecDepth 4096 in
private theorem certificate10 : roundedProductAt 250 6605687826 25 = 6605202536 := by decide

set_option maxRecDepth 4096 in
private theorem certificate11 : roundedProductAt 275 6605202536 25 = 6604871054 := by decide

set_option maxRecDepth 4096 in
private theorem certificate12 : roundedProductAt 300 6604871054 25 = 6604597795 := by decide

set_option maxRecDepth 4096 in
private theorem certificate13 : roundedProductAt 325 6604597795 25 = 6604368940 := by decide

set_option maxRecDepth 4096 in
private theorem certificate14 : roundedProductAt 350 6604368940 25 = 6604167080 := by decide

set_option maxRecDepth 4096 in
private theorem certificate15 : roundedProductAt 375 6604167080 25 = 6603989618 := by decide

set_option maxRecDepth 4096 in
private theorem certificate16 : roundedProductAt 400 6603989618 25 = 6603833437 := by decide

set_option maxRecDepth 4096 in
private theorem certificate17 : roundedProductAt 425 6603833437 25 = 6603661206 := by decide

set_option maxRecDepth 4096 in
private theorem certificate18 : roundedProductAt 450 6603661206 25 = 6603536889 := by decide

set_option maxRecDepth 4096 in
private theorem certificate19 : roundedProductAt 475 6603536889 25 = 6603425898 := by decide

set_option maxRecDepth 4096 in
private theorem certificate20 : roundedProductAt 500 6603425898 25 = 6603325450 := by decide

set_option maxRecDepth 4096 in
private theorem certificate21 : roundedProductAt 525 6603325450 25 = 6603280653 := by decide

set_option maxRecDepth 4096 in
private theorem certificate22 : roundedProductAt 550 6603280653 25 = 6603197593 := by decide

set_option maxRecDepth 4096 in
private theorem certificate23 : roundedProductAt 575 6603197593 25 = 6603121153 := by decide

set_option maxRecDepth 4096 in
private theorem certificate24 : roundedProductAt 600 6603121153 25 = 6603032508 := by decide

set_option maxRecDepth 4096 in
private theorem certificate25 : roundedProductAt 625 6603032508 25 = 6602967906 := by decide

set_option maxRecDepth 4096 in
private theorem certificate26 : roundedProductAt 650 6602967906 25 = 6602907341 := by decide

set_option maxRecDepth 4096 in
private theorem certificate27 : roundedProductAt 675 6602907341 25 = 6602864826 := by decide

set_option maxRecDepth 4096 in
private theorem certificate28 : roundedProductAt 700 6602864826 25 = 6602825368 := by decide

set_option maxRecDepth 4096 in
private theorem certificate29 : roundedProductAt 725 6602825368 25 = 6602776400 := by decide

set_option maxRecDepth 4096 in
private theorem certificate30 : roundedProductAt 750 6602776400 25 = 6602719402 := by decide

set_option maxRecDepth 4096 in
private theorem certificate31 : roundedProductAt 775 6602719402 25 = 6602698293 := by decide

set_option maxRecDepth 4096 in
private theorem certificate32 : roundedProductAt 800 6602698293 25 = 6602658523 := by decide

set_option maxRecDepth 4096 in
private theorem certificate33 : roundedProductAt 825 6602658523 25 = 6602629811 := by decide

set_option maxRecDepth 4096 in
private theorem certificate34 : roundedProductAt 850 6602629811 25 = 6602593849 := by decide

set_option maxRecDepth 4096 in
private theorem certificate35 : roundedProductAt 875 6602593849 25 = 6602559818 := by decide

set_option maxRecDepth 4096 in
private theorem certificate36 : roundedProductAt 900 6602559818 25 = 6602535965 := by decide

set_option maxRecDepth 4096 in
private theorem certificate37 : roundedProductAt 925 6602535965 25 = 6602505910 := by decide

set_option maxRecDepth 4096 in
private theorem certificate38 : roundedProductAt 950 6602505910 25 = 6602484530 := by decide

set_option maxRecDepth 4096 in
private theorem certificate39 : roundedProductAt 975 6602484530 25 = 6602457358 := by decide

set_option maxRecDepth 4096 in
private theorem certificate40 : roundedProductAt 1000 6602457358 1 = 6602457358 := by decide

private theorem roundedProduct_certificate :
    6602400000 < roundedProduct 1001 := by
  unfold roundedProduct scaleNat
  change 6602400000 < roundedProductAt 0 10000000000 1001
  change 6602400000 < roundedProductAt 0 10000000000 (25 + 976)
  rw [roundedProductAt_add, certificate0]
  change 6602400000 < roundedProductAt 25 6659878706 (25 + 951)
  rw [roundedProductAt_add, certificate1]
  change 6602400000 < roundedProductAt 50 6627822803 (25 + 926)
  rw [roundedProductAt_add, certificate2]
  change 6602400000 < roundedProductAt 75 6617414472 (25 + 901)
  rw [roundedProductAt_add, certificate3]
  change 6602400000 < roundedProductAt 100 6613770838 (25 + 876)
  rw [roundedProductAt_add, certificate4]
  change 6602400000 < roundedProductAt 125 6610791406 (25 + 851)
  rw [roundedProductAt_add, certificate5]
  change 6602400000 < roundedProductAt 150 6608977672 (25 + 826)
  rw [roundedProductAt_add, certificate6]
  change 6602400000 < roundedProductAt 175 6607697401 (25 + 801)
  rw [roundedProductAt_add, certificate7]
  change 6602400000 < roundedProductAt 200 6606582151 (25 + 776)
  rw [roundedProductAt_add, certificate8]
  change 6602400000 < roundedProductAt 225 6606298292 (25 + 751)
  rw [roundedProductAt_add, certificate9]
  change 6602400000 < roundedProductAt 250 6605687826 (25 + 726)
  rw [roundedProductAt_add, certificate10]
  change 6602400000 < roundedProductAt 275 6605202536 (25 + 701)
  rw [roundedProductAt_add, certificate11]
  change 6602400000 < roundedProductAt 300 6604871054 (25 + 676)
  rw [roundedProductAt_add, certificate12]
  change 6602400000 < roundedProductAt 325 6604597795 (25 + 651)
  rw [roundedProductAt_add, certificate13]
  change 6602400000 < roundedProductAt 350 6604368940 (25 + 626)
  rw [roundedProductAt_add, certificate14]
  change 6602400000 < roundedProductAt 375 6604167080 (25 + 601)
  rw [roundedProductAt_add, certificate15]
  change 6602400000 < roundedProductAt 400 6603989618 (25 + 576)
  rw [roundedProductAt_add, certificate16]
  change 6602400000 < roundedProductAt 425 6603833437 (25 + 551)
  rw [roundedProductAt_add, certificate17]
  change 6602400000 < roundedProductAt 450 6603661206 (25 + 526)
  rw [roundedProductAt_add, certificate18]
  change 6602400000 < roundedProductAt 475 6603536889 (25 + 501)
  rw [roundedProductAt_add, certificate19]
  change 6602400000 < roundedProductAt 500 6603425898 (25 + 476)
  rw [roundedProductAt_add, certificate20]
  change 6602400000 < roundedProductAt 525 6603325450 (25 + 451)
  rw [roundedProductAt_add, certificate21]
  change 6602400000 < roundedProductAt 550 6603280653 (25 + 426)
  rw [roundedProductAt_add, certificate22]
  change 6602400000 < roundedProductAt 575 6603197593 (25 + 401)
  rw [roundedProductAt_add, certificate23]
  change 6602400000 < roundedProductAt 600 6603121153 (25 + 376)
  rw [roundedProductAt_add, certificate24]
  change 6602400000 < roundedProductAt 625 6603032508 (25 + 351)
  rw [roundedProductAt_add, certificate25]
  change 6602400000 < roundedProductAt 650 6602967906 (25 + 326)
  rw [roundedProductAt_add, certificate26]
  change 6602400000 < roundedProductAt 675 6602907341 (25 + 301)
  rw [roundedProductAt_add, certificate27]
  change 6602400000 < roundedProductAt 700 6602864826 (25 + 276)
  rw [roundedProductAt_add, certificate28]
  change 6602400000 < roundedProductAt 725 6602825368 (25 + 251)
  rw [roundedProductAt_add, certificate29]
  change 6602400000 < roundedProductAt 750 6602776400 (25 + 226)
  rw [roundedProductAt_add, certificate30]
  change 6602400000 < roundedProductAt 775 6602719402 (25 + 201)
  rw [roundedProductAt_add, certificate31]
  change 6602400000 < roundedProductAt 800 6602698293 (25 + 176)
  rw [roundedProductAt_add, certificate32]
  change 6602400000 < roundedProductAt 825 6602658523 (25 + 151)
  rw [roundedProductAt_add, certificate33]
  change 6602400000 < roundedProductAt 850 6602629811 (25 + 126)
  rw [roundedProductAt_add, certificate34]
  change 6602400000 < roundedProductAt 875 6602593849 (25 + 101)
  rw [roundedProductAt_add, certificate35]
  change 6602400000 < roundedProductAt 900 6602559818 (25 + 76)
  rw [roundedProductAt_add, certificate36]
  change 6602400000 < roundedProductAt 925 6602535965 (25 + 51)
  rw [roundedProductAt_add, certificate37]
  change 6602400000 < roundedProductAt 950 6602505910 (25 + 26)
  rw [roundedProductAt_add, certificate38]
  change 6602400000 < roundedProductAt 975 6602484530 (25 + 1)
  rw [roundedProductAt_add, certificate39]
  change 6602400000 < roundedProductAt 1000 6602457358 1
  rw [certificate40]
  norm_num

private theorem finiteProduct_lower_of_round (n : ℕ) (hR : 6602400000 < roundedProduct n) :
    (66024 : ℝ) / 100000 < ∏ m ∈ range n, twinFactor m := by
  have hRR : (6602400000 : ℝ) < roundedProduct n := by exact_mod_cast hR
  have hratio : (66024 : ℝ) / 100000 < (roundedProduct n : ℝ) / (scaleNat : ℝ) := by
    apply (lt_div_iff₀ (by norm_num [scaleNat] : (0 : ℝ) < scaleNat)).mpr
    calc
      (66024 : ℝ) / 100000 * (scaleNat : ℝ) = 6602400000 := by norm_num [scaleNat]
      _ < _ := hRR
  exact hratio.trans_le (roundedProduct_lower n)

set_option maxRecDepth 16384 in
theorem twinFiniteProduct_lower :
    (66024 : ℝ) / 100000 < ∏ n ∈ twinInitialRange, twinFactor n := by
  apply finiteProduct_lower_of_round twinInitialBound
  rw [twinInitialBound_eq]
  exact roundedProduct_certificate


end
end Dyadic2k.RI
