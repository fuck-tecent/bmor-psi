import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart004
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart005
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart006

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqBuchstabBaseEstimate

namespace LiLiuPrereqBuchstab

theorem primeCutoff_le_primeCounting {x y : ℝ} (hx : 0 ≤ x) (hyx : y ≤ x) :
    Nat.primeCounting' ⌈y⌉₊ ≤ Nat.primeCounting ⌊x⌋₊ := by
  rw [Nat.primeCounting_eq_primeCounting'_succ,
    ← Nat.primesBelow_card_eq_primeCounting', ← Nat.primesBelow_card_eq_primeCounting']
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpy, hp⟩ := Nat.mem_primesBelow.mp hp
  exact Nat.mem_primesBelow.mpr
    ⟨Nat.lt_succ_iff.mpr ((Nat.le_floor_iff hx).mpr ((Nat.lt_ceil.mp hpy).le.trans hyx)), hp⟩

theorem squareCorrection_le_one (x y : ℝ) : squareCorrection x y ≤ 1 := by
  classical
  unfold squareCorrection
  split_ifs <;> omega

theorem roughCount_le_sq_real {x y : ℝ} (hy : 0 ≤ y) (hx1 : 1 ≤ x)
    (hyx : y ≤ x) (hxy : x ≤ y ^ 2) :
    (roughCount x y : ℝ) =
      1 + primePi x - (Nat.primeCounting' ⌈y⌉₊ : ℝ) + squareCorrection x y := by
  rw [roughCount_le_sq_primeCounting hy hx1 hyx hxy]
  push_cast [Nat.cast_sub (primeCutoff_le_primeCounting (by linarith) hyx)]
  unfold primePi
  ring

theorem roughCount_base_error {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hyx : y ≤ x) (hxy : x ≤ y ^ 2) :
    |(roughCount x y : ℝ) - x / Real.log x| ≤
      primeErrorEnvelope y * (x / Real.log x) + 4 * (y / Real.log y) := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  have hx1 : 1 < x := hy1.trans_le hyx
  have hy0 : 0 < y := by linarith
  have hyl := Real.log_pos hy1
  have he := roughCount_le_sq_real hy0.le hx1.le hyx hxy
  have hcut : (Nat.primeCounting' ⌈y⌉₊ : ℝ) ≤ primePi y := by
    unfold primePi
    exact_mod_cast primeCutoff_le_primeCounting hy0.le le_rfl
  have hc := hcut.trans (primePi_le_two_mul hy)
  have hs : (squareCorrection x y : ℝ) ≤ 1 := by
    exact_mod_cast squareCorrection_le_one x y
  have hc0 : (0 : ℝ) ≤ Nat.primeCounting' ⌈y⌉₊ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ squareCorrection x y := Nat.cast_nonneg _
  have hym : 1 ≤ y / Real.log y := by
    apply (le_div_iff₀ hyl).2
    linarith [Real.log_le_sub_one_of_pos hy0]
  have hdiff : |(roughCount x y : ℝ) - primePi x| ≤ 4 * (y / Real.log y) := by
    apply abs_le.2
    constructor <;> linarith
  calc
    _ ≤ |(roughCount x y : ℝ) - primePi x| + |primePi x - x / Real.log x| :=
      abs_sub_le _ _ _
    _ ≤ 4 * (y / Real.log y) + primeErrorEnvelope y * (x / Real.log x) := by
      exact add_le_add hdiff (primePi_error_le hy hyx)
    _ = _ := add_comm _ _

theorem base_log_ratio_mem {x y : ℝ} (hy : 1 < y)
    (hyx : y ≤ x) (hxy : x ≤ y ^ 2) :
    1 ≤ Real.log x / Real.log y ∧ Real.log x / Real.log y ≤ 2 := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := hy0.trans_le hyx
  have hyl := Real.log_pos hy
  constructor
  · apply (le_div_iff₀ hyl).2
    simpa using Real.log_le_log hy0 hyx
  · apply (div_le_iff₀ hyl).2
    have h := Real.log_le_log hx0 hxy
    simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem base_buchstab_main_eq {x y : ℝ} (hy : 1 < y)
    (hyx : y ≤ x) (hxy : x ≤ y ^ 2) :
    x * buchstab (Real.log x / Real.log y) / Real.log y = x / Real.log x := by
  obtain ⟨hu1, hu2⟩ := base_log_ratio_mem hy hyx hxy
  rw [buchstab_eq_one_div hu1 hu2]
  have hlx := (Real.log_pos (hy.trans_le hyx)).ne'
  have hly := (Real.log_pos hy).ne'
  field_simp

theorem roughCount_base_buchstab_error {x y : ℝ}
    (hy : primeErrorStart ≤ y) (hyx : y ≤ x) (hxy : x ≤ y ^ 2) :
    |(roughCount x y : ℝ) -
        x * buchstab (Real.log x / Real.log y) / Real.log y| ≤
      primeErrorEnvelope y * (x / Real.log y) + 4 * (y / Real.log y) := by
  have hy1 : 1 < y := by linarith [primeErrorStart_spec.1]
  rw [base_buchstab_main_eq hy1 hyx hxy]
  apply (roughCount_base_error hy hyx hxy).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (primeErrorEnvelope_nonneg y)
  exact div_le_div_of_nonneg_left (by linarith) (Real.log_pos hy1)
    (Real.log_le_log (by linarith) hyx)

end LiLiuPrereqBuchstab

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherLists

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

noncomputable def fourthRowMotherPrefixes (s : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => s.image fun p => [p]
  | r + 2 => if hs : s.Nonempty then
      (fourthRowMotherPrefixes (s.erase (s.min' hs)) (r + 1)).image
        (List.cons (s.min' hs))
    else ∅

theorem fourthRowMother_prefixes_zero (s : Finset ℕ) :
    fourthRowMotherPrefixes s 0 = {[]} := rfl

theorem fourthRowMother_prefixes_one (s : Finset ℕ) :
    fourthRowMotherPrefixes s 1 = s.image fun p => [p] := rfl

theorem fourthRowMother_prefixes_empty (r : ℕ) :
    fourthRowMotherPrefixes ∅ (r + 1) = ∅ := by
  cases r <;> simp [fourthRowMotherPrefixes]

theorem fourthRowMother_prefixes_cons (s : Finset ℕ) (hs : s.Nonempty) (r : ℕ) :
    fourthRowMotherPrefixes s (r + 2) =
      (fourthRowMotherPrefixes (s.erase (s.min' hs)) (r + 1)).image
        (List.cons (s.min' hs)) := by
  simp only [fourthRowMotherPrefixes, dite_eq_left hs]

theorem fourthRowMother_prefix_length {s : Finset ℕ} {r : ℕ} {l : List ℕ}
    (hl : l ∈ fourthRowMotherPrefixes s r) : l.length = r := by
  induction r using Nat.twoStepInduction generalizing s l with
  | zero =>
      have he := mem_singleton.mp hl
      subst l
      rfl
  | one =>
      obtain ⟨p, _, rfl⟩ := mem_image.mp hl
      rfl
  | more r _ ih =>
      by_cases hs : s.Nonempty
      · rw [fourthRowMother_prefixes_cons s hs r] at hl
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hl
        simp only [List.length_cons, ih ht]
      · rw [not_nonempty_iff_eq_empty.mp hs, fourthRowMother_prefixes_empty] at hl
        exact False.elim (notMem_empty _ hl)

noncomputable def fourthRowMotherColourCount (s : Finset ℕ) (χ : ℕ → ℕ) (j : ℕ) : ℕ :=
  (s.filter fun p => χ p = j).card

noncomputable def fourthRowMotherColoured (s : Finset ℕ) (χ : ℕ → ℕ) (cs : List ℕ) :
    Finset (List ℕ) :=
  (fourthRowMotherPrefixes s cs.length).filter fun l => l.map χ = cs

theorem fourthRowMother_coloured_single (s : Finset ℕ) (χ : ℕ → ℕ) (j : ℕ) :
    (fourthRowMotherColoured s χ [j]).card = fourthRowMotherColourCount s χ j := by
  have he : fourthRowMotherColoured s χ [j] =
      (s.filter fun p => χ p = j).image (fun p => [p]) := by
    ext l
    simp only [fourthRowMotherColoured, List.length_singleton,
      fourthRowMother_prefixes_one, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hc⟩
      exact ⟨p, ⟨hp, by simpa using hc⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by simp [hc]⟩
  rw [he, card_image_of_injective]
  · rfl
  · intro a b h
    simpa using h

theorem fourthRowMother_coloured_cons (s : Finset ℕ) (hs : s.Nonempty)
    (χ : ℕ → ℕ) (j h : ℕ) (cs : List ℕ) :
    (fourthRowMotherColoured s χ (j :: h :: cs)).card =
      if χ (s.min' hs) = j then
        (fourthRowMotherColoured (s.erase (s.min' hs)) χ (h :: cs)).card else 0 := by
  have he : fourthRowMotherColoured s χ (j :: h :: cs) =
      if χ (s.min' hs) = j then
        (fourthRowMotherColoured (s.erase (s.min' hs)) χ (h :: cs)).image
          (List.cons (s.min' hs)) else ∅ := by
    unfold fourthRowMotherColoured
    simp only [List.length_cons, Nat.add_assoc]
    rw [fourthRowMother_prefixes_cons s hs cs.length]
    by_cases hc : χ (s.min' hs) = j
    · simp only [ite_eq_left hc]
      ext l
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hl⟩
        exact ⟨t, ⟨ht, (List.cons.inj hl).2⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hl⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, by simp only [List.map_cons, hc, hl]⟩
    · simp only [ite_eq_right hc]
      ext l
      simp only [mem_filter, mem_image, notMem_empty, iff_false]
      rintro ⟨⟨t, _, rfl⟩, hl⟩
      exact hc (List.cons.inj hl).1
  rw [he]
  split_ifs
  · apply card_image_of_injective
    intro a b h
    exact (List.cons.inj h).2
  · rfl

theorem fourthRowMother_colour_erase {s : Finset ℕ} {χ : ℕ → ℕ} {p : ℕ}
    (hp : p ∈ s) (j : ℕ) :
    fourthRowMotherColourCount (s.erase p) χ j =
      fourthRowMotherColourCount s χ j - if χ p = j then 1 else 0 := by
  unfold fourthRowMotherColourCount
  rw [filter_erase]
  by_cases hc : χ p = j
  · rw [ite_eq_left hc, card_erase_of_mem (mem_filter.mpr ⟨hp, hc⟩)]
  · rw [ite_eq_right hc, erase_eq_of_notMem (by simp [hc]), Nat.sub_zero]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalParameters

namespace Wu2008DoubleSieve

structure SecondFunctionalParameters where
  s : ℝ
  S : ℝ
  kappa1 : ℝ
  kappa2 : ℝ
  kappa3 : ℝ

namespace SecondFunctionalParameters

structure MotherAdmissible (p : SecondFunctionalParameters) : Prop where
  one_le_s : 1 ≤ p.s
  s_le_kappa3 : p.s ≤ p.kappa3
  kappa3_lt_kappa2 : p.kappa3 < p.kappa2
  kappa2_lt_kappa1 : p.kappa2 < p.kappa1
  kappa1_le_S : p.kappa1 ≤ p.S
  S_le_ten : p.S ≤ 10

noncomputable def row1 : SecondFunctionalParameters := ⟨220/100, 454/100, 353/100, 290/100, 244/100⟩

noncomputable def row2 : SecondFunctionalParameters := ⟨230/100, 450/100, 354/100, 288/100, 243/100⟩

noncomputable def row3 : SecondFunctionalParameters := ⟨240/100, 446/100, 357/100, 287/100, 240/100⟩

noncomputable def row4 : SecondFunctionalParameters := ⟨250/100, 412/100, 356/100, 291/100, 250/100⟩

theorem row1_motherAdmissible : row1.MotherAdmissible := by
  constructor <;> norm_num [row1]

theorem row2_motherAdmissible : row2.MotherAdmissible := by
  constructor <;> norm_num [row2]

theorem row3_motherAdmissible : row3.MotherAdmissible := by
  constructor <;> norm_num [row3]

theorem row4_motherAdmissible : row4.MotherAdmissible := by
  constructor <;> norm_num [row4]

end SecondFunctionalParameters

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherScalar

namespace Wu2008DoubleSieve

noncomputable def secondFunctionalMotherScalar (x y z w : ℕ) : ℝ :=
  4 + (if x = 0 then 1 else 0) - 3*x - 3*y - 2*z - w +
    ((x+y).choose 2 : ℝ) + (x : ℝ)*z + (x-1 : ℕ) +
    (if 0 < x then (y : ℝ) else 0) +
    (if x = 0 then (y+z-2 : ℕ) else 0) +
    (if x = 0 ∧ 2 ≤ y then (z+w : ℕ) else 0) +
    (if x = 0 ∧ y = 1 then (z-1 : ℕ) else 0) +
    (if 2 ≤ x then (w : ℝ) else 0) +
    (if x = 1 ∧ 1 ≤ y then (z+w : ℕ) else 0) +
    (if x = 1 ∧ y = 0 then (z+w-1 : ℕ) else 0) +
    (if x = 0 ∧ y = 1 ∧ 1 ≤ z then (w : ℝ) else 0) +
    (if x = 0 ∧ y = 0 then (z-3 : ℕ) else 0) +
    (if x = 0 ∧ y = 0 ∧ 3 ≤ z then (w : ℝ) else 0) +
    (if x = 0 ∧ y = 0 ∧ z = 2 then (w-1 : ℕ) else 0) +
    (if x = 0 ∧ y = 1 ∧ z = 0 then (w-2 : ℕ) else 0) +
    (if x = 0 ∧ y = 0 ∧ z = 1 then (w-3 : ℕ) else 0) +
    (if x = 0 ∧ y = 0 ∧ z = 0 then (w-5 : ℕ) else 0)

theorem secondFunctionalMother_cast_sub_lower (n r : ℕ) :
    (n : ℝ) - r ≤ (n-r : ℕ) := by
  by_cases h : r ≤ n
  · rw [Nat.cast_sub h]
  · have hn : (n : ℝ) ≤ r := by exact_mod_cast (show n ≤ r by omega)
    exact le_trans (sub_nonpos.mpr hn) (Nat.cast_nonneg _)

theorem secondFunctionalMother_scalar (x y z w : ℕ) :
    (if x+y+z+w = 0 then (5 : ℝ) else 0) ≤ secondFunctionalMotherScalar x y z w := by
  have hw1 := secondFunctionalMother_cast_sub_lower w 1
  have hw2 := secondFunctionalMother_cast_sub_lower w 2
  have hw3 := secondFunctionalMother_cast_sub_lower w 3
  have hw5 := secondFunctionalMother_cast_sub_lower w 5
  norm_num at hw1 hw2 hw3 hw5
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  rcases (show x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with hx | hx | hx
  · subst x
    rcases (show y = 0 ∨ y = 1 ∨ 2 ≤ y by omega) with hy | hy | hy
    · subst y
      rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ 3 ≤ z by omega) with hz | hz | hz | hz
      · subst z
        by_cases hw : w = 0
        · norm_num [hw, secondFunctionalMotherScalar]
        · simp [secondFunctionalMotherScalar, hw]
          linarith
      · subst z
        norm_num [secondFunctionalMotherScalar]
        linarith
      · subst z
        norm_num [secondFunctionalMotherScalar]
        linarith
      · have hz1 : z ≠ 1 := by omega
        have hz2 : z ≠ 2 := by omega
        have hzN : z ≠ 0 := by omega
        simp [secondFunctionalMotherScalar, hz, hz1, hz2, hzN,
          Nat.cast_sub hz,
          Nat.cast_sub (show 2 ≤ z by omega)]
        linarith
    · subst y
      by_cases hz : z = 0
      · norm_num [hz, secondFunctionalMotherScalar]
        linarith
      · have hz1 : 1 ≤ z := by omega
        simp [secondFunctionalMotherScalar, hz, hz1,
          show 1+z-2 = z-1 by omega, Nat.cast_sub hz1]
        linarith
    · have hyN : y ≠ 0 := by omega
      have hy1 : y ≠ 1 := by omega
      have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
      simp [secondFunctionalMotherScalar, hy, hyN, hy1,
        Nat.cast_sub (show 2 ≤ y+z by omega),
        Nat.cast_choose_two]
      by_cases hy2 : y = 2
      · norm_num [hy2]
        linarith
      · have hyR3 : (3 : ℝ) ≤ y := by exact_mod_cast (show 3 ≤ y by omega)
        nlinarith
  · subst x
    by_cases hy : y = 0
    · subst y
      have hzw := secondFunctionalMother_cast_sub_lower (z+w) 1
      norm_num [secondFunctionalMotherScalar]
      push_cast at hzw
      linarith
    · have hy1 : 1 ≤ y := by omega
      simp [secondFunctionalMotherScalar, hy, hy1, Nat.cast_choose_two]
      by_cases hy2 : y = 1
      · norm_num [hy2]
        linarith
      · have hyR2 : (2 : ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
        nlinarith
  · have hxN : x ≠ 0 := by omega
    have hx1 : x ≠ 1 := by omega
    have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    simp [secondFunctionalMotherScalar, hx, hxN, hx1,
      show 0 < x by omega,
      Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_choose_two]
    have hprod : 0 ≤ ((x : ℝ)-2)*z := mul_nonneg (by linarith) hz0
    by_cases hm : x+y = 2
    · have hmR : (x : ℝ)+y = 2 := by exact_mod_cast hm
      nlinarith
    · have hmR : (3 : ℝ) ≤ x+y := by exact_mod_cast (show 3 ≤ x+y by omega)
      nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherColourCounts

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def secondFunctionalMotherBandCount (x y z w : ℕ) : List ℕ → ℕ
  | [] => 1
  | [j] => if j = 0 then x else if j = 1 then y else if j = 2 then z
      else if j = 3 then w else 0
  | j :: h :: cs =>
      if 0 < x then
        if j = 0 then secondFunctionalMotherBandCount (x-1) y z w (h::cs) else 0
      else if 0 < y then
        if j = 1 then secondFunctionalMotherBandCount x (y-1) z w (h::cs) else 0
      else if 0 < z then
        if j = 2 then secondFunctionalMotherBandCount x y (z-1) w (h::cs) else 0
      else if 0 < w then
        if j = 3 then secondFunctionalMotherBandCount x y z (w-1) (h::cs) else 0
      else 0

theorem secondFunctionalMother_min_colour {s : Finset ℕ} (hs : s.Nonempty)
    {χ : ℕ → ℕ} (hχ : Monotone χ) (hcap : ∀ p ∈ s, χ p ≤ 3) :
    χ (s.min' hs) =
      if 0 < fourthRowMotherColourCount s χ 0 then 0
      else if 0 < fourthRowMotherColourCount s χ 1 then 1
      else if 0 < fourthRowMotherColourCount s χ 2 then 2 else 3 := by
  have ha := s.min'_mem hs
  have hle := hcap _ ha
  have hc (j : ℕ) (hj : 0 < fourthRowMotherColourCount s χ j) :
      χ (s.min' hs) ≤ j := by
    obtain ⟨p, hp⟩ := card_pos.mp hj
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact he ▸ hχ (s.min'_le p hp)
  have hpos : 0 < fourthRowMotherColourCount s χ (χ (s.min' hs)) :=
    card_pos.mpr ⟨s.min' hs, mem_filter.mpr ⟨ha, rfl⟩⟩
  split_ifs with h0 h1 h2
  · exact Nat.eq_zero_of_le_zero (hc 0 h0)
  · have hh := hc 1 h1
    have hn : χ (s.min' hs) ≠ 0 := fun he => h0 (he ▸ hpos)
    omega
  · have hh := hc 2 h2
    have hn0 : χ (s.min' hs) ≠ 0 := fun he => h0 (he ▸ hpos)
    have hn1 : χ (s.min' hs) ≠ 1 := fun he => h1 (he ▸ hpos)
    omega
  · have hn0 : χ (s.min' hs) ≠ 0 := fun he => h0 (he ▸ hpos)
    have hn1 : χ (s.min' hs) ≠ 1 := fun he => h1 (he ▸ hpos)
    have hn2 : χ (s.min' hs) ≠ 2 := fun he => h2 (he ▸ hpos)
    omega

theorem secondFunctionalMother_colour_count_sum (s : Finset ℕ) (χ : ℕ → ℕ)
    (hcap : ∀ p ∈ s, χ p ≤ 3) :
    fourthRowMotherColourCount s χ 0 + fourthRowMotherColourCount s χ 1 +
      fourthRowMotherColourCount s χ 2 + fourthRowMotherColourCount s χ 3 = s.card := by
  have he : (s.filter fun p => χ p = 0) ∪ (s.filter fun p => χ p = 1) ∪
      (s.filter fun p => χ p = 2) ∪ (s.filter fun p => χ p = 3) = s := by
    ext p
    simp only [mem_union, mem_filter]
    constructor
    · tauto
    · intro hp
      have hc := hcap p hp
      have hh : χ p = 0 ∨ χ p = 1 ∨ χ p = 2 ∨ χ p = 3 := by omega
      tauto
  have hd01 : Disjoint (s.filter fun p => χ p = 0) (s.filter fun p => χ p = 1) := by
    simp only [disjoint_left, mem_filter]
    omega
  have hd2 : Disjoint ((s.filter fun p => χ p = 0) ∪ (s.filter fun p => χ p = 1))
      (s.filter fun p => χ p = 2) := by
    simp only [disjoint_left, mem_union, mem_filter]
    omega
  have hd3 : Disjoint ((s.filter fun p => χ p = 0) ∪ (s.filter fun p => χ p = 1) ∪
      (s.filter fun p => χ p = 2)) (s.filter fun p => χ p = 3) := by
    simp only [disjoint_left, mem_union, mem_filter]
    omega
  simpa only [fourthRowMotherColourCount, card_union_of_disjoint hd3,
    card_union_of_disjoint hd2, card_union_of_disjoint hd01] using congrArg card he

theorem secondFunctionalMother_coloured_card (s : Finset ℕ) (χ : ℕ → ℕ)
    (hχ : Monotone χ) (hcap : ∀ p ∈ s, χ p ≤ 3) (cs : List ℕ) :
    (fourthRowMotherColoured s χ cs).card =
      secondFunctionalMotherBandCount (fourthRowMotherColourCount s χ 0)
        (fourthRowMotherColourCount s χ 1) (fourthRowMotherColourCount s χ 2)
        (fourthRowMotherColourCount s χ 3) cs := by
  induction cs using List.twoStepInduction generalizing s with
  | nil =>
      simp only [fourthRowMotherColoured, List.length_nil, fourthRowMother_prefixes_zero,
        filter_singleton, List.map_nil, ite_true, card_singleton, secondFunctionalMotherBandCount]
  | singleton j =>
      rw [fourthRowMother_coloured_single, secondFunctionalMotherBandCount]
      split_ifs with h0 h1 h2 h3
      · rw [h0]
      · rw [h1]
      · rw [h2]
      · rw [h3]
      · unfold fourthRowMotherColourCount
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp, he⟩ := mem_filter.mp hp
        have hh := hcap p hp
        omega
  | cons_cons j h cs _ ih =>
      by_cases hs : s.Nonempty
      · have ha := s.min'_mem hs
        have he := secondFunctionalMother_min_colour hs hχ hcap
        have hpos : 0 < fourthRowMotherColourCount s χ (χ (s.min' hs)) :=
          card_pos.mpr ⟨s.min' hs, mem_filter.mpr ⟨ha, rfl⟩⟩
        rw [fourthRowMother_coloured_cons s hs χ j h cs,
          ih h (s.erase (s.min' hs)) (fun p hp => hcap p (mem_erase.mp hp).2)]
        simp only [fourthRowMother_colour_erase ha]
        rw [secondFunctionalMotherBandCount]
        by_cases hx : 0 < fourthRowMotherColourCount s χ 0
        · simp only [ite_eq_left hx] at he ⊢
          rw [he]
          by_cases hj : j = 0 <;> simp [hj, eq_comm]
        · simp only [ite_eq_right hx] at he ⊢
          by_cases hy : 0 < fourthRowMotherColourCount s χ 1
          · simp only [ite_eq_left hy] at he ⊢
            rw [he]
            by_cases hj : j = 1 <;> simp [hj, eq_comm]
          · simp only [ite_eq_right hy] at he ⊢
            by_cases hz : 0 < fourthRowMotherColourCount s χ 2
            · simp only [ite_eq_left hz] at he ⊢
              rw [he]
              by_cases hj : j = 2 <;> simp [hj, eq_comm]
            · simp only [ite_eq_right hz] at he ⊢
              rw [he] at hpos
              rw [ite_eq_left hpos, he]
              by_cases hj : j = 3 <;> simp [hj, eq_comm]
      · have he := not_nonempty_iff_eq_empty.mp hs
        subst s
        simp [fourthRowMotherColoured, fourthRowMother_prefixes_empty,
          fourthRowMotherColourCount, secondFunctionalMotherBandCount]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMotherBandFormulas

namespace Wu2008DoubleSieve

def secondFunctionalMotherGammaWords : ℕ → List (List ℕ)
  | 7 => [[0, 0]]
  | 8 => [[0, 1]]
  | 9 => [[1, 1, 1], [1, 1, 2], [1, 2, 2], [2, 2, 2]]
  | 10 => [[1, 1, 2], [1, 1, 3]]
  | 11 => [[1, 2, 2]]
  | 12 => [[0, 0, 3]]
  | 13 => [[0, 1, 2], [0, 1, 3]]
  | 14 => [[0, 2, 2], [0, 2, 3], [0, 3, 3]]
  | 15 => [[1, 2, 3]]
  | 16 => [[2, 2, 2, 2]]
  | 17 => [[2, 2, 2, 3]]
  | 18 => [[2, 2, 3, 3]]
  | 19 => [[1, 3, 3, 3]]
  | 20 => [[2, 3, 3, 3, 3]]
  | 21 => [[3, 3, 3, 3, 3, 3]]
  | _ => []

def secondFunctionalMotherGammaBand (x y z w i : ℕ) : ℕ :=
  ((secondFunctionalMotherGammaWords i).map (secondFunctionalMotherBandCount x y z w)).sum

theorem secondFunctionalMother_gamma7_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 7 = (x-1) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  omega

theorem secondFunctionalMother_gamma8_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 8 = (if 0 < x then y else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]

theorem secondFunctionalMother_gamma9_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 9 = (if x = 0 then y+z-2 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma10_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 10 = (if x = 0 ∧ 2 ≤ y then z+w else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma11_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 11 = (if x = 0 ∧ y = 1 then z-1 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma12_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 12 = (if 2 ≤ x then w else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma13_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 13 = (if x = 1 ∧ 1 ≤ y then z+w else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma14_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 14 = (if x = 1 ∧ y = 0 then z+w-1 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma15_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 15 = (if x = 0 ∧ y = 1 ∧ 1 ≤ z then w else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma16_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 16 = (if x = 0 ∧ y = 0 then z-3 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma17_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 17 = (if x = 0 ∧ y = 0 ∧ 3 ≤ z then w else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma18_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 18 = (if x = 0 ∧ y = 0 ∧ z = 2 then w-1 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma19_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 19 = (if x = 0 ∧ y = 1 ∧ z = 0 then w-2 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma20_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 20 = (if x = 0 ∧ y = 0 ∧ z = 1 then w-3 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

theorem secondFunctionalMother_gamma21_formula (x y z w : ℕ) :
    secondFunctionalMotherGammaBand x y z w 21 = (if x = 0 ∧ y = 0 ∧ z = 0 then w-5 else 0) := by
  norm_num [secondFunctionalMotherGammaBand, secondFunctionalMotherGammaWords,
    secondFunctionalMotherBandCount]
  split_ifs <;> omega

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourthRowMotherPrefixMembers

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem fourthRowMother_mem_cons {s : Finset ℕ} {a b : ℕ} {l : List ℕ} :
    a :: b :: l ∈ fourthRowMotherPrefixes s (l.length + 2) ↔
      a ∈ s ∧ (∀ q ∈ s, a ≤ q) ∧
        b :: l ∈ fourthRowMotherPrefixes (s.erase a) (l.length + 1) := by
  by_cases hs : s.Nonempty
  · rw [fourthRowMother_prefixes_cons s hs]
    constructor
    · intro h
      obtain ⟨t, ht, he⟩ := mem_image.mp h
      obtain ⟨ha, rfl⟩ := List.cons.inj he
      subst a
      exact ⟨s.min'_mem hs, fun q hq => s.min'_le q hq, ht⟩
    · rintro ⟨ha, hmin, ht⟩
      have he : s.min' hs = a := le_antisymm (s.min'_le a ha) (hmin _ (s.min'_mem hs))
      rw [he]
      exact mem_image.mpr ⟨b :: l, ht, rfl⟩
  · rw [not_nonempty_iff_eq_empty.mp hs, fourthRowMother_prefixes_empty]
    simp

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWGCD

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

structure WGCDData where
  d : ℕ
  d₁ : ℕ
  δ : ℕ
  δ₁ : ℕ
  δ₂ : ℕ
  k₁ : ℕ
  k₂ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  deriving DecidableEq

theorem WGCDData.ext {x y : WGCDData}
    (hd : x.d = y.d) (hd₁ : x.d₁ = y.d₁)
    (hδ : x.δ = y.δ) (hδ₁ : x.δ₁ = y.δ₁) (hδ₂ : x.δ₂ = y.δ₂)
    (hk₁ : x.k₁ = y.k₁) (hk₂ : x.k₂ = y.k₂)
    (hn₁ : x.n₁ = y.n₁) (hn₂ : x.n₂ = y.n₂) : x = y := by
  cases x
  cases y
  dsimp only at hd hd₁ hδ hδ₁ hδ₂ hk₁ hk₂ hn₁ hn₂
  subst_vars
  rfl

def wGCDData (q r N₁ N₂ : ℕ) : WGCDData :=
  let d := N₁.gcd N₂
  let δ := q.gcd r
  { d := d, d₁ := supportedPart (N₁ / d) d
    δ := δ, δ₁ := supportedPart (q / δ) δ, δ₂ := supportedPart (r / δ) δ
    k₁ := coprimePart (q / δ) δ, k₂ := coprimePart (r / δ) δ
    n₁ := coprimePart (N₁ / d) d, n₂ := N₂ / d }

def WGCDData.D (v : WGCDData) : ℕ := v.δ * v.δ₁ * v.δ₂

def WGCDData.D' (v : WGCDData) : ℕ := v.d * v.d₁ * v.D

structure WGCDData.Valid (v : WGCDData) (q r N₁ N₂ : ℕ) : Prop where
  d_pos : 0 < v.d
  d₁_pos : 0 < v.d₁
  δ_pos : 0 < v.δ
  δ₁_pos : 0 < v.δ₁
  δ₂_pos : 0 < v.δ₂
  k₁_pos : 0 < v.k₁
  k₂_pos : 0 < v.k₂
  n₁_pos : 0 < v.n₁
  n₂_pos : 0 < v.n₂
  q_eq : q = v.δ * v.δ₁ * v.k₁
  r_eq : r = v.δ * v.δ₂ * v.k₂
  N₁_eq : N₁ = v.d * v.d₁ * v.n₁
  N₂_eq : N₂ = v.d * v.n₂
  d_eq : v.d = N₁.gcd N₂
  δ_eq : v.δ = q.gcd r
  d₁_support : ∀ p : ℕ, p.Prime → p ∣ v.d₁ → p ∣ v.d
  δ₁_support : ∀ p : ℕ, p.Prime → p ∣ v.δ₁ → p ∣ v.δ
  δ₂_support : ∀ p : ℕ, p.Prime → p ∣ v.δ₂ → p ∣ v.δ
  n₁_d : v.n₁.Coprime v.d
  k₁_δ : v.k₁.Coprime v.δ
  k₂_δ : v.k₂.Coprime v.δ
  n_primitive : (v.d₁ * v.n₁).Coprime v.n₂
  k_primitive : (v.δ₁ * v.k₁).Coprime (v.δ₂ * v.k₂)

private theorem wu1472_gcd_quotients_coprime {u v : ℕ} (hu : 0 < u) :
    (u / u.gcd v).Coprime (v / u.gcd v) := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  change (u / u.gcd v).gcd (v / u.gcd v) = 1
  apply Nat.mul_left_cancel hg
  rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' (Nat.gcd_dvd_left u v),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right u v), mul_one]

theorem wGCDData_valid {q r N₁ N₂ : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    (wGCDData q r N₁ N₂).Valid q r N₁ N₂ := by
  have hd := Nat.gcd_pos_of_pos_left N₂ hN₁
  have hδ := Nat.gcd_pos_of_pos_left r hq
  have hu := Nat.div_pos (Nat.le_of_dvd hN₁ (Nat.gcd_dvd_left N₁ N₂)) hd
  have hv := Nat.div_pos (Nat.le_of_dvd hN₂ (Nat.gcd_dvd_right N₁ N₂)) hd
  have hk := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) hδ
  have hl := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right q r)) hδ
  refine ⟨hd, supportedPart_pos _ _, hδ, supportedPart_pos _ _,
    supportedPart_pos _ _, coprimePart_pos _ _, coprimePart_pos _ _,
    coprimePart_pos _ _, hv, ?_, ?_, ?_, ?_, rfl, rfl,
    (fun _ hp hps ↦ prime_dvd_supportedPart hp hps),
    (fun _ hp hps ↦ prime_dvd_supportedPart hp hps),
    (fun _ hp hps ↦ prime_dvd_supportedPart hp hps),
    coprimePart_coprime _ _, coprimePart_coprime _ _, coprimePart_coprime _ _,
    ?_, ?_⟩
  · dsimp [wGCDData]
    rw [mul_assoc, supportedPart_mul_coprimePart hk,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)]
  · dsimp [wGCDData]
    rw [mul_assoc, supportedPart_mul_coprimePart hl,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)]
  · dsimp [wGCDData]
    rw [mul_assoc, supportedPart_mul_coprimePart hu,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)]
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂)).symm
  · dsimp [wGCDData]
    rw [supportedPart_mul_coprimePart hu]
    exact wu1472_gcd_quotients_coprime hN₁
  · dsimp [wGCDData]
    rw [supportedPart_mul_coprimePart hk, supportedPart_mul_coprimePart hl]
    exact wu1472_gcd_quotients_coprime hq

namespace WGCDData.Valid

variable {v : WGCDData} {q r N₁ N₂ : ℕ} (hv : v.Valid q r N₁ N₂)

include hv

theorem D_pos : 0 < v.D := Nat.mul_pos (Nat.mul_pos hv.δ_pos hv.δ₁_pos) hv.δ₂_pos

theorem D'_pos : 0 < v.D' := Nat.mul_pos (Nat.mul_pos hv.d_pos hv.d₁_pos) hv.D_pos

theorem k₁_dvd : v.k₁ ∣ q := by rw [hv.q_eq]; exact dvd_mul_left _ _

theorem k₂_dvd : v.k₂ ∣ r := by rw [hv.r_eq]; exact dvd_mul_left _ _

theorem k_coprime : v.k₁.Coprime v.k₂ :=
  hv.k_primitive.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _)

theorem δ_coprime : v.δ₁.Coprime v.δ₂ :=
  hv.k_primitive.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem lcm_eq : q.lcm r = v.D * v.k₁ * v.k₂ := by
  apply Nat.mul_left_cancel hv.δ_pos
  calc
    v.δ * q.lcm r = q * r := by rw [hv.δ_eq, Nat.gcd_mul_lcm]
    _ = v.δ * (v.D * v.k₁ * v.k₂) := by rw [hv.q_eq, hv.r_eq]; unfold D; ring

theorem k_D : (v.k₁ * v.k₂).Coprime v.D := by
  have hkδ := hv.k₁_δ.mul_left hv.k₂_δ
  exact (hkδ.mul_right (coprime_of_prime_support hkδ hv.δ₁_support)).mul_right
    (coprime_of_prime_support hkδ hv.δ₂_support)

theorem n₁_n₂ : v.n₁.Coprime v.n₂ :=
  hv.n_primitive.of_dvd_left (dvd_mul_left _ _)

omit hv in

private theorem wu1472_quotient_of_product {s n t : ℕ} (hs : 0 < s) (he : n = s * t) :
    n / s = t := by
  apply Nat.mul_left_cancel hs
  rw [Nat.mul_div_cancel' ⟨t, he⟩]
  exact he

theorem eq_canonical : v = wGCDData q r N₁ N₂ := by
  have hq : q / v.δ = v.δ₁ * v.k₁ :=
    wu1472_quotient_of_product hv.δ_pos (by rw [hv.q_eq, mul_assoc])
  have hr : r / v.δ = v.δ₂ * v.k₂ :=
    wu1472_quotient_of_product hv.δ_pos (by rw [hv.r_eq, mul_assoc])
  have hN₁ : N₁ / v.d = v.d₁ * v.n₁ :=
    wu1472_quotient_of_product hv.d_pos (by rw [hv.N₁_eq, mul_assoc])
  have hN₂ : N₂ / v.d = v.n₂ := wu1472_quotient_of_product hv.d_pos hv.N₂_eq
  have hs₁ := prime_support_split_unique
    (show 0 < N₁ / v.d by rw [hN₁]; exact Nat.mul_pos hv.d₁_pos hv.n₁_pos)
    hN₁.symm hv.d₁_support hv.n₁_d
  have hs₂ := prime_support_split_unique
    (show 0 < q / v.δ by rw [hq]; exact Nat.mul_pos hv.δ₁_pos hv.k₁_pos)
    hq.symm hv.δ₁_support hv.k₁_δ
  have hs₃ := prime_support_split_unique
    (show 0 < r / v.δ by rw [hr]; exact Nat.mul_pos hv.δ₂_pos hv.k₂_pos)
    hr.symm hv.δ₂_support hv.k₂_δ
  apply WGCDData.ext
  · exact hv.d_eq
  · simpa only [wGCDData, ← hv.d_eq] using hs₁.1
  · exact hv.δ_eq
  · simpa only [wGCDData, ← hv.δ_eq] using hs₂.1
  · simpa only [wGCDData, ← hv.δ_eq] using hs₃.1
  · simpa only [wGCDData, ← hv.δ_eq] using hs₂.2
  · simpa only [wGCDData, ← hv.δ_eq] using hs₃.2
  · simpa only [wGCDData, ← hv.d_eq] using hs₁.2
  · simpa only [wGCDData, ← hv.d_eq] using hN₂.symm

theorem N₁_D (hc : WCompatible q r N₁ N₂) : N₁.Coprime v.D := by
  have hNδ : N₁.Coprime v.δ := by
    rw [hv.δ_eq]
    exact hc.1.of_dvd_right (Nat.gcd_dvd_left q r)
  exact (hNδ.mul_right (coprime_of_prime_support hNδ hv.δ₁_support)).mul_right
    (coprime_of_prime_support hNδ hv.δ₂_support)

theorem phase_coprime (hc : WCompatible q r N₁ N₂) :
    (v.n₁ * v.k₁ * v.k₂).Coprime v.D' ∧
      v.k₁.Coprime (v.n₁ * v.k₂) ∧ v.n₂.Coprime (v.n₁ * v.k₂) := by
  have hN₁ : (v.d * v.d₁ * v.n₁).Coprime q := hv.N₁_eq ▸ hc.1
  have hN₂ : (v.d * v.n₂).Coprime r := hv.N₂_eq ▸ hc.2.1
  have hnq := hN₁.of_dvd_right hv.k₁_dvd
  have hnr := hN₂.of_dvd_right hv.k₂_dvd
  have hk₁d : v.k₁.Coprime v.d :=
    (hnq.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).symm
  have hk₂d : v.k₂.Coprime v.d :=
    (hnr.of_dvd_left (dvd_mul_right _ _)).symm
  have hn₁D : v.n₁.Coprime v.D := by
    apply (hv.N₁_D hc).of_dvd_left
    rw [hv.N₁_eq]; exact dvd_mul_left _ _
  have hnd : (v.n₁ * v.k₁ * v.k₂).Coprime v.d :=
    (hv.n₁_d.mul_left hk₁d).mul_left hk₂d
  have hnd₁ := coprime_of_prime_support hnd hv.d₁_support
  have hnD : (v.n₁ * v.k₁ * v.k₂).Coprime v.D := by
    simpa only [mul_assoc] using hn₁D.mul_left hv.k_D
  refine ⟨(hnd.mul_right hnd₁).mul_right hnD, ?_, ?_⟩
  · exact (hnq.of_dvd_left (dvd_mul_left _ _)).symm.mul_right hv.k_coprime
  · exact hv.n₁_n₂.symm.mul_right (hnr.of_dvd_left (dvd_mul_left _ _))

end WGCDData.Valid

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWGCDReindex

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

abbrev WOriginalTuple := (ℕ × ℕ) × (ℕ × ℕ)

def WGCDData.original (v : WGCDData) : WOriginalTuple :=
  ((v.δ * v.δ₁ * v.k₁, v.δ * v.δ₂ * v.k₂),
    (v.d * v.d₁ * v.n₁, v.d * v.n₂))

def wGCDTuple (t : WOriginalTuple) : WGCDData :=
  wGCDData t.1.1 t.1.2 t.2.1 t.2.2

def wOriginalTuples (N Q : Finset ℕ) (a : ℤ) : Finset WOriginalTuple :=
  ((reducedModuli Q a ×ˢ reducedModuli Q a) ×ˢ (N ×ˢ N)).filter
    (fun t ↦ WCompatible t.1.1 t.1.2 t.2.1 t.2.2)

def wOriginalTerm (M : ℝ) (H : ℕ → ℕ → ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (t : WOriginalTuple) : ℝ :=
  (c t.1.1 * c t.1.2 * β t.2.1 * β t.2.2) *
    (∑ h ∈ Finset.Icc (-(H t.1.1 t.1.2 : ℤ)) (H t.1.1 t.1.2),
      wPoissonFrequency M a t.1.1 t.1.2 t.2.1 t.2.2 h).re

theorem truncatedWNonzeroMode_eq_originalTuples
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    truncatedWNonzeroMode M H N Q β c a =
      ∑ t ∈ wOriginalTuples N Q a, wOriginalTerm M H β c a t := by
  simp only [wOriginalTuples, Finset.sum_filter, Finset.sum_product,
    truncatedWNonzeroMode, wOriginalTerm]

def WGCDData.key (v : WGCDData) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (v.d, v.d₁, v.δ, v.δ₁, v.δ₂)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMaskedW

noncomputable section

open Classical

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wMaskedTuples (N Q : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop) :
    Finset WOriginalTuple :=
  (wOriginalTuples N Q a).filter P

def wTupleCoefficient (β c : ℕ → ℝ) (t : WOriginalTuple) : ℝ :=
  c t.1.1 * c t.1.2 * β t.2.1 * β t.2.2

def wMaskedOriginal (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) : ℝ :=
  ∑ t ∈ wMaskedTuples N Q a P, wTupleCoefficient β c t *
    productProgressionWeight (dyadicCutoffNatSupport M)
      (fun m ↦ scaledDyadicCutoff M m) a t.1.1 t.1.2 t.2.1 t.2.2

def wMaskedZeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) : ℝ :=
  ∑ t ∈ wMaskedTuples N Q a P, wTupleCoefficient β c t *
    ((M / (t.1.1.lcm t.1.2 : ℝ)) * dyadicCutoffMass)

def wMaskedTruncated (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) : ℝ :=
  ∑ t ∈ wMaskedTuples N Q a P, wOriginalTerm M H β c a t

def wMaskedTail (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) : ℝ :=
  ∑ t ∈ wMaskedTuples N Q a P, wTupleCoefficient β c t *
    ((∑' h : ℤ, wPoissonFrequency M a t.1.1 t.1.2 t.2.1 t.2.2 h) -
      ∑ h ∈ Finset.Icc (-(H t.1.1 t.1.2 : ℤ)) (H t.1.1 t.1.2),
        wPoissonFrequency M a t.1.1 t.1.2 t.2.1 t.2.2 h).re

def wMaskedTailEnvelope (k : ℕ) (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) : ℝ :=
  ∑ t ∈ wMaskedTuples N Q a P, |wTupleCoefficient β c t| /
    (1 + (M / (t.1.1.lcm t.1.2 : ℝ)) * H t.1.1 t.1.2) ^ k

theorem wMaskedTuples_spec {N Q : Finset ℕ} {a : ℤ} {P : WOriginalTuple → Prop}
    {t : WOriginalTuple} (ht : t ∈ wMaskedTuples N Q a P) :
    t.1.1 ∈ Q ∧ t.1.2 ∈ Q ∧
      WCompatible t.1.1 t.1.2 t.2.1 t.2.2 ∧ P t := by
  obtain ⟨ht, hP⟩ := Finset.mem_filter.mp ht
  obtain ⟨hs, hc⟩ := Finset.mem_filter.mp ht
  simp only [Finset.mem_product] at hs
  exact ⟨(Finset.mem_filter.mp hs.1.1).1,
    (Finset.mem_filter.mp hs.1.2).1, hc, hP⟩

theorem wMaskedOriginal_eq_zero_add_truncated_add_tail
    {M : ℝ} (hM : 0 < M) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    wMaskedOriginal M N Q β c a P =
      wMaskedZeroMode M N Q β c a P +
        wMaskedTruncated M H N Q β c a P + wMaskedTail M H N Q β c a P := by
  unfold wMaskedOriginal wMaskedZeroMode wMaskedTruncated wMaskedTail
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hq, hr, hc, _⟩ := wMaskedTuples_spec ht
  rw [productProgressionWeight_eq_main_add_fourier hM a (hQ _ hq) (hQ _ hr) hc]
  simp only [wOriginalTerm, wTupleCoefficient, Complex.sub_re]
  ring

theorem wMaskedTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ H : ℕ → ℕ → ℕ,
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      ∀ P : WOriginalTuple → Prop, (∀ q ∈ Q, q ≠ 0) →
      |wMaskedTail M H N Q β c a P| ≤
        C * wMaskedTailEnvelope k M H N Q β c a P := by
  obtain ⟨C, hC, hb⟩ := wPoissonFrequency_truncation_error k
  refine ⟨C, hC, fun M hM H N Q β c a P hQ ↦ ?_⟩
  unfold wMaskedTail wMaskedTailEnvelope
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨hq, hr, _, _⟩ := wMaskedTuples_spec ht
  rw [abs_mul]
  calc
    _ ≤ |wTupleCoefficient β c t| *
        (C / (1 + (M / (t.1.1.lcm t.1.2 : ℝ)) * H t.1.1 t.1.2) ^ k) :=
      mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans
          (hb M hM _ _ (hQ _ hq) (hQ _ hr) a _ _ _)) (abs_nonneg _)
    _ = _ := by ring

open Finset

theorem wMaskedTruncated_dyadic_power_payment
    {M T x E b : ℝ} {u A : ℕ}
    (hM0 : 0 < M) (hT0 : 0 < T) (hx0 : 0 < x)
    (hMT : M * (2 * T) ≤ x) (hlog : 2 ≤ Real.log x)
    (hα0 : 0 ≤ E) (hAlpha : E ≤ 2 * M * (1 + Real.log x) ^ u)
    (hpay : 4 * (1 + Real.log x) ^ (u + (A + 1)) * x ^ b ≤ 1)
    (cutoff : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (hQpos : ∀ q ∈ Q, q ≠ 0)
    (hheadPower : |wMaskedOriginal M N Q β c a P| +
      |wMaskedZeroMode M N Q β c a P| ≤ 2 * M * (2 * T) ^ 2 * x ^ b)
    (htailPay : E * |wMaskedTail M cutoff N Q β c a P| ≤
      x ^ 2 / Real.log x ^ (A + 1)) :
    E * |wMaskedTruncated M cutoff N Q β c a P| ≤ x ^ 2 / Real.log x ^ A := by
  let H := 1 + Real.log x
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hheadPay :
      E *
          (|wMaskedOriginal M N Q β c a P| +
            |wMaskedZeroMode M N Q β c a P|) ≤
        x ^ 2 / Real.log x ^ (A + 1) := by
    apply (le_div_iff₀ (pow_pos hlog0 (A + 1))).mpr
    calc
      _ ≤ (2 * M * H ^ u) *
          (2 * M * (2 * T) ^ 2 * x ^ b) * H ^ (A + 1) := by
        apply mul_le_mul
          (mul_le_mul hAlpha hheadPower (by positivity) (by positivity))
          (pow_le_pow_left₀ hlog0.le (by dsimp [H]; linarith) _) (by positivity)
          (by positivity)
      _ = (M * (2 * T)) ^ 2 *
          (4 * H ^ (u + (A + 1)) * x ^ b) := by
        rw [pow_add]
        ring
      _ ≤ x ^ 2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hMT 2)
          hpay (by positivity) (sq_nonneg _)
      _ = _ := mul_one _
  have he := wMaskedOriginal_eq_zero_add_truncated_add_tail hM0
    cutoff N Q β c a P
    hQpos
  have htrunc :
      wMaskedTruncated M cutoff N Q β c a P =
        (wMaskedOriginal M N Q β c a P -
          wMaskedZeroMode M N Q β c a P) -
            wMaskedTail M cutoff N Q β c a P := by
    linarith
  have htri :
      |wMaskedTruncated M cutoff N Q β c a P| ≤
        |wMaskedOriginal M N Q β c a P| +
          |wMaskedZeroMode M N Q β c a P| +
            |wMaskedTail M cutoff N Q β c a P| := by
    rw [htrunc]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have htwo : 2 * (x ^ 2 / Real.log x ^ (A + 1)) ≤
      x ^ 2 / Real.log x ^ A := by
    rw [pow_succ (Real.log x) A, div_mul_eq_div_div, ← mul_div_assoc]
    apply (div_le_iff₀ hlog0).mpr
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ x ^ 2 / Real.log x ^ A)
  calc
    _ ≤ E *
        (|wMaskedOriginal M N Q β c a P| +
          |wMaskedZeroMode M N Q β c a P| +
            |wMaskedTail M cutoff N Q β c a P|) :=
      mul_le_mul_of_nonneg_left htri hα0
    _ ≤ 2 * (x ^ 2 / Real.log x ^ (A + 1)) := by
      rw [mul_add]
      linarith
    _ ≤ _ := htwo

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLargeSupport

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem squarefree_dvd_of_prime_support {a d : ℕ} (ha : Squarefree a)
    (hd : 0 < d) (hs : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ d) : a ∣ d := by
  rw [← Nat.prod_primeFactors_of_squarefree ha]
  apply (Nat.prod_primeFactors_dvd_iff hd.ne').mpr
  intro p hp
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
      hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hd.ne'⟩

theorem exists_square_dvd_of_prime_support {s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (hsd : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ d) :
    ∃ b : ℕ, 0 < b ∧ s ≤ b ^ 2 ∧ b ^ 2 ∣ d * s := by
  obtain ⟨a, c, ha, hc, he, hsq⟩ := Nat.sq_mul_squarefree_of_pos hs
  have has : a ∣ s := he ▸ dvd_mul_left a (c ^ 2)
  have had : a ∣ d :=
    squarefree_dvd_of_prime_support hsq hd (fun p hp hpa => hsd p hp (hpa.trans has))
  have hb : (c * a) ^ 2 = a * s := by rw [← he]; ring
  refine ⟨c * a, Nat.mul_pos hc ha, ?_, ?_⟩
  · rw [hb]
    exact Nat.le_mul_of_pos_left s ha
  · rw [hb]
    exact mul_dvd_mul_right had s

theorem exists_square_dvd_of_supported_mul_dvd {s d n : ℕ}
    (hs : 0 < s) (hd : 0 < d)
    (hsd : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ d) (hn : d * s ∣ n) :
    ∃ b : ℕ, 0 < b ∧ s ≤ b ^ 2 ∧ b ^ 2 ∣ n := by
  obtain ⟨b, hb, hsb, hbd⟩ := exists_square_dvd_of_prime_support hs hd hsd
  exact ⟨b, hb, hsb, hbd.trans hn⟩

theorem wGCDData_exists_square_dvd_N₁ (q r N₂ : ℕ) {N₁ : ℕ} (hN₁ : 0 < N₁) :
    ∃ b : ℕ, 0 < b ∧ (wGCDData q r N₁ N₂).d₁ ≤ b ^ 2 ∧ b ^ 2 ∣ N₁ := by
  let d := N₁.gcd N₂
  have hd : 0 < d := Nat.gcd_pos_of_pos_left N₂ hN₁
  have hu : 0 < N₁ / d :=
    Nat.div_pos (Nat.le_of_dvd hN₁ (Nat.gcd_dvd_left N₁ N₂)) hd
  apply exists_square_dvd_of_supported_mul_dvd (supportedPart_pos _ _) hd
    (fun _ hp hps => prime_dvd_supportedPart hp hps)
  calc
    d * supportedPart (N₁ / d) d ∣ d * (N₁ / d) :=
      mul_dvd_mul_left d (supportedPart_dvd hu d)
    _ = N₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLargeSupportDensity

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

def largeSquareDivisorSet (T : ℕ) (Z : ℝ) : Finset ℕ := by
  classical
  exact (Ioc 0 T).filter (fun n => ∃ b : ℕ, Z < (b : ℝ) ∧ b ^ 2 ∣ n)

theorem largeSquareDivisorSet_eq_biUnion (T : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    largeSquareDivisorSet T Z =
      (Ioc ⌊Z⌋₊ T.sqrt).biUnion (fun b => (Ioc 0 T).filter (fun n => b ^ 2 ∣ n)) := by
  ext n
  simp only [largeSquareDivisorSet, mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hn, b, hb, hbn⟩
    refine ⟨b, mem_Ioc.mpr ⟨(Nat.floor_lt hZ).mpr hb, ?_⟩, hn, hbn⟩
    exact Nat.le_sqrt'.mpr ((Nat.le_of_dvd (mem_Ioc.mp hn).1 hbn).trans
      (mem_Ioc.mp hn).2)
  · rintro ⟨b, hb, hn, hbn⟩
    exact ⟨hn, b, (Nat.floor_lt hZ).mp (mem_Ioc.mp hb).1, hbn⟩

theorem card_largeSquareDivisorSet_le_floor_sum (T : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    (largeSquareDivisorSet T Z).card ≤ ∑ b ∈ Ioc ⌊Z⌋₊ T.sqrt, T / b ^ 2 := by
  rw [largeSquareDivisorSet_eq_biUnion T hZ]
  calc
    _ ≤ ∑ b ∈ Ioc ⌊Z⌋₊ T.sqrt, ((Ioc 0 T).filter (fun n => b ^ 2 ∣ n)).card :=
      card_biUnion_le
    _ = _ := sum_congr rfl (fun b _ => Nat.Ioc_filter_dvd_card_eq_div T (b ^ 2))

theorem card_largeSquareDivisorSet_le_floor (T : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    ((largeSquareDivisorSet T Z).card : ℝ) ≤ 2 * T / ((⌊Z⌋₊ : ℝ) + 1) := by
  have htail :
      (∑ b ∈ Ioc ⌊Z⌋₊ T.sqrt, ((b : ℝ) ^ 2)⁻¹) ≤ 2 / ((⌊Z⌋₊ : ℝ) + 1) := by
    calc
      _ = ∑ b ∈ Ioo ⌊Z⌋₊ (T.sqrt + 1), ((b : ℝ) ^ 2)⁻¹ := by
        congr 1
        ext b
        simp only [mem_Ioc, mem_Ioo]
        omega
      _ ≤ _ := sum_Ioo_inv_sq_le _ _
  calc
    _ ≤ ∑ b ∈ Ioc ⌊Z⌋₊ T.sqrt, ((T / b ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast card_largeSquareDivisorSet_le_floor_sum T hZ
    _ ≤ ∑ b ∈ Ioc ⌊Z⌋₊ T.sqrt, (T : ℝ) / (b : ℝ) ^ 2 := by
      apply sum_le_sum
      intro b _
      exact_mod_cast (Nat.cast_div_le (m := T) (n := b ^ 2) (α := ℝ))
    _ = (T : ℝ) * ∑ b ∈ Ioc ⌊Z⌋₊ T.sqrt, ((b : ℝ) ^ 2)⁻¹ := by
      simp only [div_eq_mul_inv, mul_sum]
    _ ≤ (T : ℝ) * (2 / ((⌊Z⌋₊ : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg T)
    _ = _ := by ring

theorem card_largeSquareDivisorSet_le (T : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    ((largeSquareDivisorSet T Z).card : ℝ) ≤ 2 * T / Z := by
  calc
    _ ≤ 2 * T / ((⌊Z⌋₊ : ℝ) + 1) := card_largeSquareDivisorSet_le_floor T hZ.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hZ (Nat.lt_floor_add_one Z).le

theorem card_largeSquareDivisorSet_le_real {T Z : ℝ} (hT : 0 ≤ T) (hZ : 0 < Z) :
    ((largeSquareDivisorSet ⌊T⌋₊ Z).card : ℝ) ≤ 2 * T / Z := by
  calc
    _ ≤ 2 * (⌊T⌋₊ : ℝ) / Z := card_largeSquareDivisorSet_le ⌊T⌋₊ hZ
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le hT) (by positivity)) hZ.le

theorem wGCDData_mem_largeSquareDivisorSet (q r N₂ : ℕ) {N₁ T : ℕ} {Y : ℝ}
    (hN₁ : N₁ ∈ Ioc 0 T) (hY : 0 ≤ Y)
    (hlarge : Y < ((wGCDData q r N₁ N₂).d₁ : ℝ)) :
    N₁ ∈ largeSquareDivisorSet T (Real.sqrt Y) := by
  classical
  obtain ⟨b, hb, hsb, hbn⟩ :=
    wGCDData_exists_square_dvd_N₁ q r N₂ (mem_Ioc.mp hN₁).1
  refine mem_filter.mpr ⟨hN₁, b, (Real.sqrt_lt hY (Nat.cast_nonneg b)).mpr ?_, hbn⟩
  exact hlarge.trans_le (by exact_mod_cast hsb)

def largeSupportPairs (N : Finset ℕ) (Y : ℝ) : Finset (ℕ × ℕ) :=
  (N ×ˢ N).filter
    (fun p => Y < (supportedPart (p.1 / p.1.gcd p.2) (p.1.gcd p.2) : ℝ))

theorem largeSupportPairs_subset (N : Finset ℕ) {T : ℕ} {Y : ℝ}
    (hN : N ⊆ Ioc 0 T) (hY : 0 ≤ Y) :
    largeSupportPairs N Y ⊆ largeSquareDivisorSet T (Real.sqrt Y) ×ˢ N := by
  intro p hp
  obtain ⟨hpN, hpY⟩ := mem_filter.mp hp
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hpN
  exact mem_product.mpr
    ⟨wGCDData_mem_largeSquareDivisorSet 0 0 p.2 (hN hp₁) hY hpY, hp₂⟩

theorem card_largeSupportPairs_le {T Y : ℝ} (hT : 0 ≤ T) (hY : 0 < Y)
    (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) :
    ((largeSupportPairs N Y).card : ℝ) ≤ 2 * T ^ 2 / Real.sqrt Y := by
  have hcard : (N.card : ℝ) ≤ T := by
    calc
      _ ≤ ((Ioc 0 ⌊T⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hN)
      _ = (⌊T⌋₊ : ℝ) := by simp
      _ ≤ T := Nat.floor_le hT
  calc
    _ ≤ ((largeSquareDivisorSet ⌊T⌋₊ (Real.sqrt Y)).card : ℝ) * (N.card : ℝ) := by
      exact_mod_cast (card_le_card (largeSupportPairs_subset N hN hY.le)).trans_eq
        (card_product _ _)
    _ ≤ (2 * T / Real.sqrt Y) * T :=
      mul_le_mul (card_largeSquareDivisorSet_le_real hT (Real.sqrt_pos.mpr hY)) hcard
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWSmallRoot

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem WCompatible.of_dvd {q r p s N₁ N₂ : ℕ}
    (hc : WCompatible q r N₁ N₂) (hp : p ∣ q) (hs : s ∣ r) :
    WCompatible p s N₁ N₂ :=
  ⟨hc.1.of_dvd_right hp, hc.2.1.of_dvd_right hs,
    hc.2.2.of_dvd (Nat.dvd_gcd ((Nat.gcd_dvd_left p s).trans hp)
      ((Nat.gcd_dvd_right p s).trans hs))⟩

theorem productCRTResidue_restrict {q r p s N₁ N₂ : ℕ}
    (hc : WCompatible q r N₁ N₂) (hp : p ∣ q) (hs : s ∣ r) (a : ℤ) :
    Int.ModEq (p.lcm s) (productCRTResidue q r N₁ N₂ a)
      (productCRTResidue p s N₁ N₂ a) := by
  have hb := productCRTResidue_spec a hc
  apply (productCRTResidue_spec a (hc.of_dvd hp hs)).2.2 _ |>.mp
  exact ⟨hb.1.of_dvd (by exact_mod_cast hp),
    hb.2.1.of_dvd (by exact_mod_cast hs)⟩

theorem productCRTResidue_congr {p s N₁ N₂ N₁' N₂' : ℕ}
    (hc : WCompatible p s N₁ N₂) (hc' : WCompatible p s N₁' N₂')
    (h₁ : Nat.ModEq p N₁ N₁') (h₂ : Nat.ModEq s N₂ N₂') (a : ℤ) :
    Int.ModEq (p.lcm s) (productCRTResidue p s N₁ N₂ a)
      (productCRTResidue p s N₁' N₂' a) := by
  have hb := productCRTResidue_spec a hc
  apply (productCRTResidue_spec a hc').2.2 _ |>.mp
  exact ⟨((Int.natCast_modEq_iff.mpr h₁).symm.mul_left _).trans hb.1,
    ((Int.natCast_modEq_iff.mpr h₂).symm.mul_left _).trans hb.2.1⟩

theorem wPhaseInverse_congr {u v m : ℕ} (hu : u.Coprime m)
    (hv : v.Coprime m) (h : Nat.ModEq m u v) :
    Int.ModEq m (wPhaseInverse u m) (wPhaseInverse v m) := by
  apply (product_modEq_iff_of_coprime hu
    (b := wPhaseInverse v m) (a := 1) ?_).mp
  · simpa only [mul_comm] using wPhaseInverse_spec hu
  · exact ((Int.natCast_modEq_iff.mpr h).mul_left _).trans
      (by simpa only [mul_comm] using wPhaseInverse_spec hv)

def smallWCRTResidue (d d₁ δ δ₁ δ₂ n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  productCRTResidue (δ * δ₁) (δ * δ₂) (d * d₁ * n₁) (d * n₂) a

theorem WGCDData.Valid.small_lcm {v : WGCDData} {q r N₁ N₂ : ℕ}
    (hv : v.Valid q r N₁ N₂) : (v.δ * v.δ₁).lcm (v.δ * v.δ₂) = v.D := by
  rw [Nat.lcm_mul_left, hv.δ_coprime.lcm_eq_mul]
  exact (mul_assoc _ _ _).symm

theorem WGCDData.Valid.small_compatible {v : WGCDData} {q r N₁ N₂ : ℕ}
    (hv : v.Valid q r N₁ N₂) (hc : WCompatible q r N₁ N₂) :
    WCompatible (v.δ * v.δ₁) (v.δ * v.δ₂)
      (v.d * v.d₁ * v.n₁) (v.d * v.n₂) := by
  rw [← hv.N₁_eq, ← hv.N₂_eq]
  apply hc.of_dvd
  · rw [hv.q_eq]; exact dvd_mul_right _ _
  · rw [hv.r_eq]; exact dvd_mul_right _ _

theorem WGCDData.Valid.residue_modEq_small {v : WGCDData} {q r N₁ N₂ : ℕ}
    (hv : v.Valid q r N₁ N₂) (hc : WCompatible q r N₁ N₂) (a : ℤ) :
    Int.ModEq v.D (productCRTResidue q r N₁ N₂ a)
      (smallWCRTResidue v.d v.d₁ v.δ v.δ₁ v.δ₂ v.n₁ v.n₂ a) := by
  have h := productCRTResidue_restrict hc
    (show v.δ * v.δ₁ ∣ q by rw [hv.q_eq]; exact dvd_mul_right _ _)
    (show v.δ * v.δ₂ ∣ r by rw [hv.r_eq]; exact dvd_mul_right _ _) a
  simpa only [smallWCRTResidue, hv.small_lcm, hv.N₁_eq, hv.N₂_eq] using h

theorem smallWCRTResidue_congr
    {d d₁ δ δ₁ δ₂ n₁ n₂ n₁' n₂' : ℕ}
    (hδ : δ₁.Coprime δ₂)
    (hc : WCompatible (δ * δ₁) (δ * δ₂) (d * d₁ * n₁) (d * n₂))
    (hc' : WCompatible (δ * δ₁) (δ * δ₂) (d * d₁ * n₁') (d * n₂'))
    (h₁ : Nat.ModEq (δ * δ₁ * δ₂) n₁ n₁')
    (h₂ : Nat.ModEq (δ * δ₁ * δ₂) n₂ n₂') (a : ℤ) :
    Int.ModEq (δ * δ₁ * δ₂)
      (smallWCRTResidue d d₁ δ δ₁ δ₂ n₁ n₂ a)
      (smallWCRTResidue d d₁ δ δ₁ δ₂ n₁' n₂' a) := by
  have hp : δ * δ₁ ∣ δ * δ₁ * δ₂ := dvd_mul_right _ _
  have hs : δ * δ₂ ∣ δ * δ₁ * δ₂ := ⟨δ₁, by ring⟩
  have he := productCRTResidue_congr hc hc'
    ((h₁.of_dvd hp).mul_left (d * d₁)) ((h₂.of_dvd hs).mul_left d) a
  simpa only [smallWCRTResidue, Nat.lcm_mul_left, hδ.lcm_eq_mul, Nat.cast_mul,
    mul_assoc] using he

def wSmallRootPhase (d d₁ δ δ₁ δ₂ k₁ k₂ n₁ n₂ : ℕ) (a : ℤ) : UnitAddCircle :=
  let D := δ * δ₁ * δ₂
  let D' := d * d₁ * D
  (((smallWCRTResidue d d₁ δ δ₁ δ₂ n₁ n₂ a : ℝ) *
    wPhaseInverse (k₁ * k₂) D / D -
    (a : ℝ) * wPhaseInverse (n₁ * k₁ * k₂) D' / D' : ℝ) : UnitAddCircle)

theorem WGCDData.Valid.rootPhase_eq {v : WGCDData} {q r N₁ N₂ : ℕ}
    (hv : v.Valid q r N₁ N₂) (hc : WCompatible q r N₁ N₂) (a : ℤ) :
    (((productCRTResidue q r N₁ N₂ a : ℝ) * wPhaseInverse (v.k₁ * v.k₂) v.D / v.D -
      (a : ℝ) * wPhaseInverse (v.n₁ * v.k₁ * v.k₂) v.D' / v.D' : ℝ) : UnitAddCircle) =
      wSmallRootPhase v.d v.d₁ v.δ v.δ₁ v.δ₂ v.k₁ v.k₂ v.n₁ v.n₂ a := by
  have he := wPhase_circle_eq_of_modEq hv.D_pos
    ((hv.residue_modEq_small hc a).mul_right (wPhaseInverse (v.k₁ * v.k₂) v.D))
  push_cast at he
  simpa only [wSmallRootPhase, WGCDData.D, WGCDData.D', AddCircle.coe_sub] using
    congrArg (fun z : UnitAddCircle ↦ z -
      (((a : ℝ) * wPhaseInverse (v.n₁ * v.k₁ * v.k₂) v.D' / v.D' : ℝ) :
        UnitAddCircle)) he

theorem productCRTResidue_phase_smallRoot
    {v : WGCDData} {q r N₁ N₂ : ℕ} (hv : v.Valid q r N₁ N₂)
    (hc : WCompatible q r N₁ N₂) (a : ℤ) :
    (((productCRTResidue q r N₁ N₂ a : ℝ) / (q.lcm r) : ℝ) : UnitAddCircle) =
      wSmallRootPhase v.d v.d₁ v.δ v.δ₁ v.δ₂ v.k₁ v.k₂ v.n₁ v.n₂ a +
      (((a : ℝ) / ((v.n₁ : ℝ) * v.k₁ * v.k₂ * v.D') : ℝ) : UnitAddCircle) +
      (((a : ℝ) * ((v.d₁ : ℝ) * v.n₁ - v.n₂) *
        wPhaseInverse (v.D' * v.n₂ * v.k₁) (v.n₁ * v.k₂) /
        ((v.n₁ : ℝ) * v.k₂) : ℝ) : UnitAddCircle) := by
  have hp := hv.phase_coprime hc
  have hc' : WCompatible q r (v.d * v.d₁ * v.n₁) (v.d * v.n₂) := by
    simpa only [← hv.N₁_eq, ← hv.N₂_eq] using hc
  have he := productCRTResidue_phase_threeFactor hv.d_pos hv.d₁_pos hv.D_pos
    hv.k₁_pos hv.k₂_pos hv.n₁_pos hv.lcm_eq hv.k₁_dvd hv.k₂_dvd
    hv.k_D hp.1 hp.2.1 hp.2.2 hc' a
  dsimp only at he
  rw [← hv.N₁_eq, ← hv.N₂_eq] at he
  have hroot := hv.rootPhase_eq hc a
  unfold WGCDData.D' at hroot
  rw [hroot] at he
  exact he

theorem wSmallRootPhase_congr
    {d d₁ δ δ₁ δ₂ k₁ k₂ k₁' k₂' n₁ n₂ n₁' n₂' : ℕ}
    (hd : 0 < d) (hd₁ : 0 < d₁) (hD : 0 < δ * δ₁ * δ₂)
    (hδ : δ₁.Coprime δ₂)
    (hc : WCompatible (δ * δ₁) (δ * δ₂) (d * d₁ * n₁) (d * n₂))
    (hc' : WCompatible (δ * δ₁) (δ * δ₂) (d * d₁ * n₁') (d * n₂'))
    (hk : (k₁ * k₂).Coprime (δ * δ₁ * δ₂))
    (hk' : (k₁' * k₂').Coprime (δ * δ₁ * δ₂))
    (hnk : (n₁ * k₁ * k₂).Coprime (d * d₁ * (δ * δ₁ * δ₂)))
    (hnk' : (n₁' * k₁' * k₂').Coprime (d * d₁ * (δ * δ₁ * δ₂)))
    (hn₁ : Nat.ModEq (d * d₁ * (δ * δ₁ * δ₂)) n₁ n₁')
    (hn₂ : Nat.ModEq (δ * δ₁ * δ₂) n₂ n₂')
    (hkk : Nat.ModEq (d * d₁ * (δ * δ₁ * δ₂)) (k₁ * k₂) (k₁' * k₂'))
    (a : ℤ) :
    wSmallRootPhase d d₁ δ δ₁ δ₂ k₁ k₂ n₁ n₂ a =
      wSmallRootPhase d d₁ δ δ₁ δ₂ k₁' k₂' n₁' n₂' a := by
  let D := δ * δ₁ * δ₂
  have hdiv : D ∣ d * d₁ * D := dvd_mul_left _ _
  have hu := smallWCRTResidue_congr hδ hc hc' (hn₁.of_dvd hdiv) hn₂ a
  have hi := wPhaseInverse_congr hk hk' (hkk.of_dvd hdiv)
  have hj := wPhaseInverse_congr hnk hnk'
    (by simpa only [mul_assoc] using hn₁.mul hkk)
  have he₁ := wPhase_circle_eq_of_modEq hD (hu.mul hi)
  have he₂ := wPhase_circle_eq_of_modEq (Nat.mul_pos (Nat.mul_pos hd hd₁) hD)
    (hj.mul_left a)
  push_cast at he₁ he₂
  simpa only [wSmallRootPhase, Nat.cast_mul, AddCircle.coe_sub] using
    congrArg₂ (fun x y : UnitAddCircle ↦ x - y) he₁ he₂

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryLargeGCDBetaMass

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

def largeGCDPairs (N : Finset ℕ) (Y : ℝ) : Finset (ℕ × ℕ) :=
  (N ×ˢ N).filter (fun p => Y < (p.1.gcd p.2 : ℝ))

theorem sum_gcd_pairs_le_log {T : ℝ} (hT : 1 ≤ T)
    (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) :
    (∑ p ∈ N ×ˢ N, (p.1.gcd p.2 : ℝ)) ≤ T ^ 2 * (1 + Real.log T) := by
  have hT0 : 0 ≤ T := by linarith
  calc
    _ = ∑ n ∈ N, ∑ m ∈ N, (n.gcd m : ℝ) := sum_product _ _ _
    _ ≤ ∑ n ∈ N, T * (fouvryTau 2 n : ℝ) := by
      apply sum_le_sum
      intro n hn
      calc
        _ ≤ ∑ m ∈ Ioc 0 ⌊T⌋₊, (n.gcd m : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)
        _ ≤ (⌊T⌋₊ : ℝ) * (n.divisors.card : ℝ) := by
          exact_mod_cast sum_gcd_le (mem_Ioc.mp (hN hn)).1.ne' ⌊T⌋₊
        _ ≤ T * (n.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hT0) (by positivity)
        _ = _ := by rw [fouvryTau_two]
    _ = T * ∑ n ∈ N, (fouvryTau 2 n : ℝ) := (mul_sum _ _ _).symm
    _ ≤ T * ∑ n ∈ Ioc 0 ⌊T⌋₊, (fouvryTau 2 n : ℝ) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)) hT0
    _ ≤ T * (T * (1 + Real.log T)) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa using sum_fouvryTau_le_real (k := 2) (by norm_num) hT) hT0
    _ = _ := by ring

theorem card_largeGCDPairs_le {T Y : ℝ} (hT : 1 ≤ T) (hY : 0 < Y)
    (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) :
    ((largeGCDPairs N Y).card : ℝ) ≤ T ^ 2 * (1 + Real.log T) / Y := by
  apply (le_div_iff₀ hY).mpr
  calc
    _ = ∑ _p ∈ largeGCDPairs N Y, Y := by simp
    _ ≤ ∑ p ∈ largeGCDPairs N Y, (p.1.gcd p.2 : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact (mem_filter.mp hp).2.le
    _ ≤ ∑ p ∈ N ×ˢ N, (p.1.gcd p.2 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := sum_gcd_pairs_le_log hT N hN

theorem sum_abs_pair_mul_le_sqrt_card {ι : Type*}
    (N : Finset ι) (S : Finset (ι × ι)) (hS : S ⊆ N ×ˢ N) (β : ι → ℝ) :
    (∑ p ∈ S, |β p.1 * β p.2|) ≤
      Real.sqrt (S.card : ℝ) * ∑ n ∈ N, β n ^ 2 := by
  have hsq :
      (∑ p ∈ S, (β p.1 * β p.2) ^ 2) ≤ (∑ n ∈ N, β n ^ 2) ^ 2 := by
    calc
      _ ≤ ∑ p ∈ N ×ˢ N, (β p.1 * β p.2) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        simp only [sum_product, pow_two, sum_mul_sum]
        apply sum_congr rfl
        intro n _
        apply sum_congr rfl
        intro m _
        ring
  calc
    _ ≤ Real.sqrt (S.card : ℝ) *
        Real.sqrt (∑ p ∈ S, (β p.1 * β p.2) ^ 2) := by
      simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun p => |β p.1 * β p.2|)
    _ ≤ Real.sqrt (S.card : ℝ) * Real.sqrt ((∑ n ∈ N, β n ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq (sum_nonneg (fun _ _ => sq_nonneg _))]

theorem sum_abs_largeGCDPairs_le {k : ℕ} (hk : 1 ≤ k) {T Y : ℝ}
    (hT : 1 ≤ T) (hY : 0 < Y)
    (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) (β : ℕ → ℝ)
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) :
    (∑ p ∈ largeGCDPairs N Y, |β p.1 * β p.2|) ≤
      T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
        Real.sqrt ((1 + Real.log T) / Y) := by
  have hT0 : 0 ≤ T := by linarith
  have hcard :
      Real.sqrt ((largeGCDPairs N Y).card : ℝ) ≤
        T * Real.sqrt ((1 + Real.log T) / Y) := by
    calc
      _ ≤ Real.sqrt (T ^ 2 * (1 + Real.log T) / Y) :=
        Real.sqrt_le_sqrt (card_largeGCDPairs_le hT hY N hN)
      _ = _ := by
        rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT0]
  calc
    _ ≤ Real.sqrt ((largeGCDPairs N Y).card : ℝ) * ∑ n ∈ N, β n ^ 2 :=
      sum_abs_pair_mul_le_sqrt_card N (largeGCDPairs N Y) (filter_subset _ _) β
    _ ≤ (T * Real.sqrt ((1 + Real.log T) / Y)) *
        (T * (1 + Real.log T) ^ (k ^ 2 - 1)) :=
      mul_le_mul hcard (sum_alpha_sq_le_fouvryTau hk hT N hN β hβ)
        (sum_nonneg (fun _ _ => sq_nonneg _)) (mul_nonneg hT0 (Real.sqrt_nonneg _))
    _ = _ := by ring

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeGCDOriginal

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem mul_sub_ne_zero_of_not_dvd (m n : ℕ) (a : ℤ)
    (hn : ¬(n : ℤ) ∣ a) : (m : ℤ) * n - a ≠ 0 := by
  intro h
  apply hn
  exact ⟨m, by nlinarith⟩

theorem sum_modEq_abs_le_fouvryTau (j : ℕ) (Q : Finset ℕ)
    (c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (m n : ℕ) (a : ℤ) (hne : (m : ℤ) * n - a ≠ 0) :
    (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤
      (fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) := by
  rw [← sum_filter, fouvryTau_succ, Nat.cast_sum]
  calc
    _ ≤ ∑ q ∈ Q.filter (fun q : ℕ ↦ Int.ModEq q ((m : ℤ) * n) a),
        (fouvryTau j q : ℝ) :=
      sum_le_sum (fun q hq ↦ hc q (mem_filter.mp hq).1)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hq, he⟩ := mem_filter.mp hq
        apply Nat.mem_divisors.mpr
        refine ⟨?_, Int.natAbs_ne_zero.mpr hne⟩
        have hd : (q : ℤ) ∣ (m : ℤ) * n - a := Int.modEq_iff_dvd.mp he.symm
        exact_mod_cast (Int.natAbs_dvd_natAbs.mpr hd)
      · intro q _ _
        positivity

theorem wMaskedOriginal_abs_le_modulus_sums
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (Y : ℝ)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.2.1.gcd t.2.2 : ℝ)) :
    |wMaskedOriginal M N Q β c a P| ≤
      ∑ p ∈ largeGCDPairs N Y, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
          (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) := by
  let F : WOriginalTuple → ℝ := fun t ↦ |wTupleCoefficient β c t| *
    productProgressionWeight (dyadicCutoffNatSupport M)
      (fun m ↦ scaledDyadicCutoff M m) a t.1.1 t.1.2 t.2.1 t.2.2
  have hw (q r n₁ n₂ : ℕ) : 0 ≤
      productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ := by
    apply sum_nonneg
    intro m _
    split_ifs
    · exact scaledDyadicCutoff_nonneg M m
    · rfl
  have hF (t : WOriginalTuple) : 0 ≤ F t := mul_nonneg (abs_nonneg _) (hw _ _ _ _)
  calc
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P, F t := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro t _
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (hw _ _ _ _)]
    _ ≤ ∑ t ∈ (Q ×ˢ Q) ×ˢ largeGCDPairs N Y, F t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨ho, hp⟩ := mem_filter.mp ht
        obtain ⟨hs, _⟩ := mem_filter.mp ho
        obtain ⟨hqr, hn⟩ := mem_product.mp hs
        obtain ⟨hq, hr⟩ := mem_product.mp hqr
        exact mem_product.mpr ⟨mem_product.mpr
          ⟨(mem_filter.mp hq).1, (mem_filter.mp hr).1⟩,
          mem_filter.mpr ⟨hn, hP t ho hp⟩⟩
      · intro t _ _
        exact hF t
    _ = _ := by
      rw [sum_product, sum_comm]
      apply sum_congr rfl
      intro p _
      simp only [sum_product, F, productProgressionWeight, mul_sum]
      rw [sum_comm]
      conv_lhs => arg 2; ext r; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      simp only [sum_mul]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro q _
      dsimp [wTupleCoefficient]
      simp only [abs_mul]
      split_ifs <;> simp_all
      ring

theorem sum_scaledDyadicCutoff_le {M : ℝ} (hM : 1 ≤ M) :
    (∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m) ≤ 5 * M := by
  calc
    _ ≤ ∑ _m ∈ dyadicCutoffNatSupport M, (1 : ℝ) :=
      sum_le_sum (fun m _ ↦ scaledDyadicCutoff_le_one M m)
    _ = (⌈3 * M⌉₊ : ℝ) + 1 := by simp [dyadicCutoffNatSupport]
    _ ≤ _ := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 3 * M)
      linarith

theorem natAbs_mul_sub_le_of_cutoff {M T x : ℝ} (hM : 0 < M)
    (hMT : M * T ≤ x) {m n : ℕ} (hn : (n : ℝ) ≤ T)
    (hm : scaledDyadicCutoff M m ≠ 0) (a : ℤ) (ha : |(a : ℝ)| ≤ x) :
    (((m : ℤ) * n - a).natAbs : ℝ) ≤ 4 * x := by
  have hm3 := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  have hmn : (m : ℝ) * n ≤ 3 * x := by
    calc
      _ ≤ (3 * M) * T := mul_le_mul hm3 hn (by positivity) (by positivity)
      _ ≤ 3 * x := by linarith
  calc
    _ = |(m : ℝ) * n - a| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast
      rfl
    _ ≤ |(m : ℝ) * n| + |(a : ℝ)| := abs_sub _ _
    _ ≤ 4 * x := by rw [abs_of_nonneg (by positivity)]; linarith

theorem wMaskedOriginal_abs_le_largeGCD_pair_mass (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T x : ℝ, 1 ≤ M → 1 ≤ T → 1 ≤ x → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ (Y : ℝ) (P : WOriginalTuple → Prop),
        (∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.2.1.gcd t.2.2 : ℝ)) →
      |wMaskedOriginal M N Q β c a P| ≤
        C * M * x ^ ε * ∑ p ∈ largeGCDPairs N Y, |β p.1 * β p.2| := by
  obtain ⟨D, hD, hdiv⟩ := fouvryTau_le_const_rpow (k := j + 1) (by omega)
    (show 0 < ε / 2 by linarith)
  refine ⟨5 * D ^ 2 * (4 : ℝ) ^ ε, by positivity, ?_⟩
  intro M T x hM hT hx hMT N Q hN β c hc a ha hsupport Y P hP
  let A : ℝ := D * (4 * x) ^ (ε / 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrow (n m : ℕ) (hn : n ∈ N) (hβn : β n ≠ 0)
      (hm : scaledDyadicCutoff M m ≠ 0) :
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ A := by
    have hne := mul_sub_ne_zero_of_not_dvd m n a (hsupport n hn hβn)
    have hnT : (n : ℝ) ≤ T :=
      (by exact_mod_cast (mem_Ioc.mp (hN hn)).2 : (n : ℝ) ≤ ⌊T⌋₊).trans
        (Nat.floor_le (by linarith))
    calc
      _ ≤ (fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) :=
        sum_modEq_abs_le_fouvryTau j Q c hc m n a hne
      _ ≤ D * (((m : ℤ) * n - a).natAbs : ℝ) ^ (ε / 2) :=
        hdiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne))
      _ ≤ A := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact Real.rpow_le_rpow (by positivity)
          (natAbs_mul_sub_le_of_cutoff (by linarith) hMT hnT hm a ha)
          (by linarith)
  have hrow0 (m n : ℕ) : 0 ≤
      ∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0 := by
    apply sum_nonneg
    intro q _
    split_ifs <;> positivity
  have hAsq : A ^ 2 = D ^ 2 * (4 : ℝ) ^ ε * x ^ ε := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4 * x)]
    norm_num
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ x)]
    ring
  calc
    _ ≤ ∑ p ∈ largeGCDPairs N Y, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
          (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) :=
      wMaskedOriginal_abs_le_modulus_sums M N Q β c a P Y hP
    _ ≤ ∑ p ∈ largeGCDPairs N Y,
        |β p.1 * β p.2| * (∑ m ∈ dyadicCutoffNatSupport M,
          scaledDyadicCutoff M m) * A ^ 2 := by
      apply sum_le_sum
      intro p hp
      rw [mul_sum, sum_mul]
      apply sum_le_sum
      intro m _
      by_cases hb₁ : β p.1 = 0
      · simp [hb₁]
      by_cases hb₂ : β p.2 = 0
      · simp [hb₂]
      by_cases hm : scaledDyadicCutoff M m = 0
      · simp [hm]
      obtain ⟨hn₁, hn₂⟩ := mem_product.mp (mem_filter.mp hp).1
      calc
        _ = (|β p.1 * β p.2| * scaledDyadicCutoff M m) *
            ((∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
              (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0)) := by ring
        _ ≤ (|β p.1 * β p.2| * scaledDyadicCutoff M m) * (A * A) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hrow _ _ hn₁ hb₁ hm) (hrow _ _ hn₂ hb₂ hm) (hrow0 _ _) hA)
            (mul_nonneg (abs_nonneg _) (scaledDyadicCutoff_nonneg M m))
        _ = _ := by ring
    _ ≤ ∑ p ∈ largeGCDPairs N Y, |β p.1 * β p.2| * (5 * M) * A ^ 2 := by
      apply sum_le_sum
      intro p _
      gcongr
      exact sum_scaledDyadicCutoff_le hM
    _ = _ := by
      rw [hAsq]
      simp only [mul_sum]
      apply sum_congr rfl
      intro p _
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeDeltaOriginal

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem card_product_modEq_le (K d n : ℕ) (a : ℤ) (hn : n.Coprime d) :
    ((Icc 0 K).filter (fun m : ℕ ↦ Int.ModEq d ((m : ℤ) * n) a)).card ≤
      K / d + 1 := by
  calc
    _ ≤ (range (K / d + 1)).card := by
      apply card_le_card_of_injOn (fun m : ℕ ↦ m / d)
      · intro m hm
        exact mem_range.mpr (Nat.lt_succ_of_le
          (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hm).1).2))
      · intro m hm b hb he
        apply Nat.ext_div_modEq he
        apply Int.natCast_modEq_iff.mp
        exact (product_modEq_iff_of_coprime hn (mem_filter.mp hb).2).mp
          (mem_filter.mp hm).2
    _ = _ := card_range _

theorem sum_cutoff_product_modEq_le {M : ℝ} (hM : 1 ≤ M)
    {d n : ℕ} (hd : 0 < d) (hn : n.Coprime d) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq d ((m : ℤ) * n) a then scaledDyadicCutoff M m else 0) ≤
      4 * M / d + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hceil : (⌈3 * M⌉₊ : ℝ) ≤ 4 * M := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ 3 * M)
    linarith
  calc
    _ ≤ ∑ m ∈ dyadicCutoffNatSupport M,
        if Int.ModEq d ((m : ℤ) * n) a then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro m _
      split_ifs
      · exact scaledDyadicCutoff_le_one M m
      · rfl
    _ = (((Icc 0 ⌈3 * M⌉₊).filter
        (fun m : ℕ ↦ Int.ModEq d ((m : ℤ) * n) a)).card : ℝ) := by
      simp [dyadicCutoffNatSupport, sum_boole]
    _ ≤ (⌈3 * M⌉₊ / d + 1 : ℕ) := by
      exact_mod_cast card_product_modEq_le ⌈3 * M⌉₊ d n a hn
    _ ≤ (⌈3 * M⌉₊ : ℝ) / d + 1 := by
      push_cast
      gcongr
      exact Nat.cast_div_le
    _ ≤ _ := by gcongr

def WLargeDeltaWitness (Y : ℝ) (a : ℤ) (n₁ n₂ m : ℕ) : Prop :=
  n₁ = n₂ ∨ ∃ d ∈ ((n₁ : ℤ) - n₂).natAbs.divisors,
    Y < (d : ℝ) ∧ n₁.Coprime d ∧ Int.ModEq d ((m : ℤ) * n₁) a

theorem wLargeDeltaWitness_of_compatible {Y : ℝ} {a : ℤ}
    {q r n₁ n₂ m : ℕ} (hc : WCompatible q r n₁ n₂)
    (hY : Y < (q.gcd r : ℝ)) (hm : Int.ModEq q ((m : ℤ) * n₁) a) :
    WLargeDeltaWitness Y a n₁ n₂ m := by
  by_cases he : n₁ = n₂
  · exact Or.inl he
  · apply Or.inr
    refine ⟨q.gcd r, Nat.mem_divisors.mpr ⟨?_, ?_⟩, hY,
      hc.1.of_dvd_right (Nat.gcd_dvd_left q r), ?_⟩
    · have hd := Int.modEq_iff_dvd.mp
        (Int.natCast_modEq_iff.mpr hc.2.2.symm)
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
    · apply Int.natAbs_ne_zero.mpr
      exact sub_ne_zero.mpr (by exact_mod_cast he)
    · exact hm.of_dvd (by exact_mod_cast Nat.gcd_dvd_left q r)

theorem sum_cutoff_largeDeltaWitness_le {M Y : ℝ} (hM : 1 ≤ M) (hY : 0 < Y)
    (a : ℤ) (n₁ n₂ : ℕ) (hne : n₁ ≠ n₂) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if WLargeDeltaWitness Y a n₁ n₂ m then scaledDyadicCutoff M m else 0) ≤
      (4 * M / Y + 1) * (fouvryTau 2 ((n₁ : ℤ) - n₂).natAbs : ℝ) := by
  let D := ((n₁ : ℤ) - n₂).natAbs.divisors.filter
    (fun d : ℕ ↦ Y < (d : ℝ) ∧ n₁.Coprime d)
  calc
    _ ≤ ∑ m ∈ dyadicCutoffNatSupport M, ∑ d ∈ D,
        if Int.ModEq d ((m : ℤ) * n₁) a then scaledDyadicCutoff M m else 0 := by
      apply sum_le_sum
      intro m _
      split_ifs with hw
      · obtain ⟨d, hd, hYd, hnd, hmd⟩ := hw.resolve_left hne
        have hs := single_le_sum (s := D)
          (f := fun d : ℕ ↦
            if Int.ModEq d ((m : ℤ) * n₁) a then scaledDyadicCutoff M m else 0)
          (fun e _ ↦ by split_ifs <;>
            first | rfl | exact scaledDyadicCutoff_nonneg M m)
          (mem_filter.mpr ⟨hd, hYd, hnd⟩)
        simpa only [ite_eq_left hmd] using hs
      · exact sum_nonneg (fun d _ ↦ by
          split_ifs <;> first | rfl | exact scaledDyadicCutoff_nonneg M m)
    _ = ∑ d ∈ D, ∑ m ∈ dyadicCutoffNatSupport M,
        if Int.ModEq d ((m : ℤ) * n₁) a then scaledDyadicCutoff M m else 0 :=
      sum_comm
    _ ≤ ∑ _d ∈ D, (4 * M / Y + 1) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨_, hYd, hnd⟩ := mem_filter.mp hd
      have hdR : (0 : ℝ) < d := hY.trans hYd
      exact (sum_cutoff_product_modEq_le hM (by exact_mod_cast hdR) hnd a).trans
        (by gcongr)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm, fouvryTau_two]
      gcongr
      exact filter_subset _ _

theorem wMaskedOriginal_abs_le_largeDelta_modulus_sums
    (M Y : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.1.1.gcd t.1.2 : ℝ)) :
    |wMaskedOriginal M N Q β c a P| ≤
      ∑ p ∈ N ×ˢ N, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
          (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) *
          (if WLargeDeltaWitness Y a p.1 p.2 m then 1 else 0) := by
  let F : WOriginalTuple → ℝ := fun t ↦ |wTupleCoefficient β c t| *
    ∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq t.1.1 ((m : ℤ) * t.2.1) a ∧
          Int.ModEq t.1.2 ((m : ℤ) * t.2.2) a then
        scaledDyadicCutoff M m *
          (if WLargeDeltaWitness Y a t.2.1 t.2.2 m then 1 else 0) else 0
  have hF (t : WOriginalTuple) : 0 ≤ F t := by
    apply mul_nonneg (abs_nonneg _)
    apply sum_nonneg
    intro m _
    split_ifs <;> simp [scaledDyadicCutoff_nonneg]
  have hw (q r n₁ n₂ : ℕ) : 0 ≤
      productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ := by
    apply sum_nonneg
    intro m _
    split_ifs <;> first | rfl | exact scaledDyadicCutoff_nonneg M m
  calc
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P, |wTupleCoefficient β c t| *
        productProgressionWeight (dyadicCutoffNatSupport M)
          (fun m ↦ scaledDyadicCutoff M m) a t.1.1 t.1.2 t.2.1 t.2.2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro t _
      rw [abs_mul, abs_of_nonneg (hw _ _ _ _)]
    _ = ∑ t ∈ wMaskedTuples N Q a P, F t := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨ho, hp⟩ := mem_filter.mp ht
      congr 1
      apply sum_congr rfl
      intro m _
      by_cases hm : Int.ModEq t.1.1 ((m : ℤ) * t.2.1) a ∧
          Int.ModEq t.1.2 ((m : ℤ) * t.2.2) a
      · simp only [ite_eq_left hm, ite_eq_left (wLargeDeltaWitness_of_compatible
          (mem_filter.mp ho).2 (hP t ho hp) hm.1), mul_one]
      · simp only [ite_eq_right hm]
    _ ≤ ∑ t ∈ (Q ×ˢ Q) ×ˢ (N ×ˢ N), F t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨ho, _⟩ := mem_filter.mp ht
        obtain ⟨hs, _⟩ := mem_filter.mp ho
        obtain ⟨hqr, hn⟩ := mem_product.mp hs
        obtain ⟨hq, hr⟩ := mem_product.mp hqr
        exact mem_product.mpr ⟨mem_product.mpr
          ⟨(mem_filter.mp hq).1, (mem_filter.mp hr).1⟩, hn⟩
      · intro t _ _
        exact hF t
    _ = _ := by
      rw [sum_product, sum_comm]
      apply sum_congr rfl
      intro p _
      simp only [sum_product, F, mul_sum]
      rw [sum_comm]
      conv_lhs => arg 2; ext r; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      simp only [sum_mul]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro q _
      dsimp [wTupleCoefficient]
      simp only [abs_mul]
      split_ifs <;> simp_all
      ring

theorem wMaskedOriginal_abs_le_largeDelta_row_cap
    {M Y A : ℝ} (hM : 1 ≤ M) (hY : 0 < Y) (hA : 0 ≤ A)
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hrow : ∀ n ∈ N, β n ≠ 0 → ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 →
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ A)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.1.1.gcd t.1.2 : ℝ)) :
    |wMaskedOriginal M N Q β c a P| ≤
      A ^ 2 * ∑ p ∈ N ×ˢ N, |β p.1 * β p.2| *
        (if p.1 = p.2 then 5 * M else
          (4 * M / Y + 1) * (fouvryTau 2 ((p.1 : ℤ) - p.2).natAbs : ℝ)) := by
  have hr0 (m n : ℕ) : 0 ≤
      ∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0 := by
    apply sum_nonneg
    intro q _
    split_ifs <;> positivity
  calc
    _ ≤ ∑ p ∈ N ×ˢ N, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
          (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) *
          (if WLargeDeltaWitness Y a p.1 p.2 m then 1 else 0) :=
      wMaskedOriginal_abs_le_largeDelta_modulus_sums M Y N Q β c a P hP
    _ ≤ ∑ p ∈ N ×ˢ N, A ^ 2 * (|β p.1 * β p.2| *
        ∑ m ∈ dyadicCutoffNatSupport M,
          if WLargeDeltaWitness Y a p.1 p.2 m then scaledDyadicCutoff M m else 0) := by
      apply sum_le_sum
      intro p hp
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro m _
      by_cases hb₁ : β p.1 = 0
      · simp [hb₁]
      by_cases hb₂ : β p.2 = 0
      · simp [hb₂]
      by_cases hm : scaledDyadicCutoff M m = 0
      · simp [hm]
      split_ifs
      · simp only [mul_one]
        have hh := mul_le_mul (hrow _ (mem_product.mp hp).1 hb₁ m hm)
          (hrow _ (mem_product.mp hp).2 hb₂ m hm) (hr0 _ _) hA
        have hnon := mul_nonneg (abs_nonneg (β p.1 * β p.2))
          (scaledDyadicCutoff_nonneg M m)
        nlinarith [mul_le_mul_of_nonneg_left hh hnon]
      · simp
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      split_ifs with he
      · simpa only [WLargeDeltaWitness, he, true_or, ite_true] using
          sum_scaledDyadicCutoff_le hM
      · exact sum_cutoff_largeDeltaWitness_le hM hY a p.1 p.2 he

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeDeltaOriginalBound

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem kDelta_natAbs_mul_sub_le_of_cutoff {M T x Cscale : ℝ}
    (hCscale : 1 ≤ Cscale) (hx : 1 ≤ x) (hM : 0 < M)
    (hMT : M * T ≤ x) {m n : ℕ} (hn : (n : ℝ) ≤ T)
    (hm : scaledDyadicCutoff M m ≠ 0) (a : ℤ)
    (ha : |(a : ℝ)| ≤ Cscale * x) :
    (((m : ℤ) * n - a).natAbs : ℝ) ≤ (4 * Cscale) * x := by
  have hxx : x ≤ Cscale * x := le_mul_of_one_le_left (by linarith) hCscale
  simpa only [mul_assoc] using
    natAbs_mul_sub_le_of_cutoff hM (hMT.trans hxx) hn hm a ha

private theorem wu1500_kDelta_pair_sum_le {M Y B : ℝ}
    (hM : 1 ≤ M) (hY : 0 < Y) (hB : 1 ≤ B)
    (N : Finset ℕ) (β : ℕ → ℝ)
    (hdiff : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ →
      (fouvryTau 2 ((n₁ : ℤ) - n₂).natAbs : ℝ) ≤ B) :
    (∑ p ∈ N ×ˢ N, |β p.1 * β p.2| *
      (if p.1 = p.2 then 5 * M else
        (4 * M / Y + 1) * (fouvryTau 2 ((p.1 : ℤ) - p.2).natAbs : ℝ))) ≤
      5 * B * (M * (∑ n ∈ N, β n ^ 2) +
        (M / Y + 1) * (∑ n ∈ N, |β n|) ^ 2) := by
  have hMY : 0 ≤ M / Y := div_nonneg (by linarith) hY.le
  have hmass : 0 ≤ ∑ n ∈ N, β n ^ 2 := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hfull : (∑ p ∈ N ×ˢ N, |β p.1 * β p.2|) = (∑ n ∈ N, |β n|) ^ 2 := by
    simp only [sum_product, abs_mul, ← mul_sum, ← sum_mul, pow_two]
  calc
    _ ≤ ∑ p ∈ N ×ˢ N,
        ((if p.1 = p.2 then 5 * M * |β p.1 * β p.2| else 0) +
          ((4 * M / Y + 1) * B) * |β p.1 * β p.2|) := by
      apply sum_le_sum
      intro p hp
      split_ifs with he
      · have hh : 0 ≤ ((4 * M / Y + 1) * B) * |β p.1 * β p.2| := by positivity
        nlinarith
      · simp only [zero_add]
        have hh := hdiff _ (mem_product.mp hp).1 _ (mem_product.mp hp).2 he
        have hh' := mul_le_mul_of_nonneg_left hh
          (show 0 ≤ |β p.1 * β p.2| * (4 * M / Y + 1) by positivity)
        nlinarith
    _ = 5 * M * (∑ n ∈ N, β n ^ 2) +
        ((4 * M / Y + 1) * B) * (∑ n ∈ N, |β n|) ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, hfull]
      congr 1
      simp [sum_product, ← mul_sum, ← pow_two]
    _ ≤ _ := by
      have hdiag : 5 * M * (∑ n ∈ N, β n ^ 2) ≤
          5 * B * (M * (∑ n ∈ N, β n ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right hB
          (show 0 ≤ 5 * M * (∑ n ∈ N, β n ^ 2) by positivity)]
      have hoff : ((4 * M / Y + 1) * B) * (∑ n ∈ N, |β n|) ^ 2 ≤
          5 * B * ((M / Y + 1) * (∑ n ∈ N, |β n|) ^ 2) := by
        have hscalar : (4 * M / Y + 1) * B ≤ 5 * B * (M / Y + 1) := by
          rw [mul_div_assoc]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hscalar (sq_nonneg (∑ n ∈ N, |β n|))]
      linarith

theorem wMaskedOriginal_abs_le_largeDelta_pair_mass_kscale (j : ℕ)
    {ε Cscale : ℝ} (hε : 0 < ε) (hCscale : 1 ≤ Cscale) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T x : ℝ, 1 ≤ M → 1 ≤ T → 1 ≤ x → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ Y : ℝ, 0 < Y → ∀ P : WOriginalTuple → Prop,
        (∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.1.1.gcd t.1.2 : ℝ)) →
      |wMaskedOriginal M N Q β c a P| ≤
        C * x ^ ε * (M * (∑ n ∈ N, β n ^ 2) +
          (M / Y + 1) * (∑ n ∈ N, |β n|) ^ 2) := by
  obtain ⟨D, hD, hdiv⟩ := fouvryTau_le_const_rpow (k := j + 1) (by omega)
    (show 0 < ε / 3 by linarith)
  obtain ⟨E, hE, htwo⟩ := fouvryTau_le_const_rpow (k := 2) (by norm_num)
    (show 0 < ε / 3 by linarith)
  refine ⟨5 * D ^ 2 * (4 * Cscale) ^ (2 * ε / 3) * (1 + E), by positivity, ?_⟩
  intro M T x hM hT hx hMT N Q hN β c hc a ha hsupport Y hY P hP
  let A : ℝ := D * (4 * Cscale * x) ^ (ε / 3)
  let B : ℝ := (1 + E) * x ^ (ε / 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hx0 : 0 < x := by linarith
  have hB : 1 ≤ B := by
    have hp := Real.one_le_rpow hx (show 0 ≤ ε / 3 by linarith)
    dsimp [B]
    nlinarith
  have hnT (n : ℕ) (hn : n ∈ N) : (n : ℝ) ≤ T :=
    (by exact_mod_cast (mem_Ioc.mp (hN hn)).2 : (n : ℝ) ≤ ⌊T⌋₊).trans
      (Nat.floor_le (by linarith))
  have hrow (n : ℕ) (hn : n ∈ N) (hβn : β n ≠ 0)
      (m : ℕ) (hm : scaledDyadicCutoff M m ≠ 0) :
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ A := by
    have hne := mul_sub_ne_zero_of_not_dvd m n a (hsupport n hn hβn)
    calc
      _ ≤ (fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) :=
        sum_modEq_abs_le_fouvryTau j Q c hc m n a hne
      _ ≤ D * (((m : ℤ) * n - a).natAbs : ℝ) ^ (ε / 3) :=
        hdiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne))
      _ ≤ A := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        exact Real.rpow_le_rpow (by positivity)
          (kDelta_natAbs_mul_sub_le_of_cutoff hCscale hx (by linarith) hMT (hnT n hn) hm a ha)
          (by linarith)
  have hdiff (n₁ : ℕ) (hn₁ : n₁ ∈ N) (n₂ : ℕ) (hn₂ : n₂ ∈ N)
      (hne : n₁ ≠ n₂) :
      (fouvryTau 2 ((n₁ : ℤ) - n₂).natAbs : ℝ) ≤ B := by
    have hne' : (n₁ : ℤ) - n₂ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hTx : T ≤ x := by nlinarith
    have hnx : (((n₁ : ℤ) - n₂).natAbs : ℝ) ≤ x := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast
      apply abs_sub_le_iff.mpr
      constructor <;> nlinarith [hnT n₁ hn₁, hnT n₂ hn₂,
        Nat.cast_nonneg (α := ℝ) n₁, Nat.cast_nonneg (α := ℝ) n₂]
    calc
      _ ≤ E * (((n₁ : ℤ) - n₂).natAbs : ℝ) ^ (ε / 3) :=
        htwo _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne'))
      _ ≤ E * x ^ (ε / 3) := by
        apply mul_le_mul_of_nonneg_left _ hE.le
        exact Real.rpow_le_rpow (by positivity) hnx (by linarith)
      _ ≤ B := by dsimp [B]; nlinarith [Real.rpow_nonneg hx0.le (ε / 3)]
  have hAsq : A ^ 2 = D ^ 2 * (4 * Cscale) ^ (2 * ε / 3) * x ^ (2 * ε / 3) := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4 * Cscale * x)]
    norm_num
    rw [show ε / 3 * 2 = 2 * ε / 3 by ring,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Cscale) hx0.le]
    ring
  have hAB : A ^ 2 * (5 * B) =
      (5 * D ^ 2 * (4 * Cscale) ^ (2 * ε / 3) * (1 + E)) * x ^ ε := by
    rw [hAsq]
    dsimp [B]
    calc
      _ = (5 * D ^ 2 * (4 * Cscale) ^ (2 * ε / 3) * (1 + E)) *
          (x ^ (2 * ε / 3) * x ^ (ε / 3)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx0, show 2 * ε / 3 + ε / 3 = ε by ring]
  calc
    _ ≤ A ^ 2 * ∑ p ∈ N ×ˢ N, |β p.1 * β p.2| *
        (if p.1 = p.2 then 5 * M else
          (4 * M / Y + 1) * (fouvryTau 2 ((p.1 : ℤ) - p.2).natAbs : ℝ)) :=
      wMaskedOriginal_abs_le_largeDelta_row_cap hM hY hA N Q β c a hrow P hP
    _ ≤ A ^ 2 * (5 * B * (M * (∑ n ∈ N, β n ^ 2) +
        (M / Y + 1) * (∑ n ∈ N, |β n|) ^ 2)) :=
      mul_le_mul_of_nonneg_left (wu1500_kDelta_pair_sum_le hM hY hB N β hdiff) (sq_nonneg A)
    _ = _ := by rw [← mul_assoc, hAB]

theorem wMaskedOriginal_abs_le_largeDelta_kscale {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    {ε Cscale : ℝ} (hε : 0 < ε) (hCscale : 1 ≤ Cscale) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T x : ℝ, 1 ≤ M → 1 ≤ T → 1 ≤ x → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ Y : ℝ, 0 < Y → ∀ P : WOriginalTuple → Prop,
        (∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.1.1.gcd t.1.2 : ℝ)) →
      |wMaskedOriginal M N Q β c a P| ≤
        C * x ^ ε * (M * T * (1 + Real.log T) ^ (k ^ 2 - 1) +
          (M / Y + 1) * (T * (1 + Real.log T) ^ (k - 1)) ^ 2) := by
  obtain ⟨C, hC, hb⟩ := wMaskedOriginal_abs_le_largeDelta_pair_mass_kscale j hε hCscale
  refine ⟨C, hC, ?_⟩
  intro M T x hM hT hx hMT N Q hN β c hβ hc a ha hsupport Y hY P hP
  apply (hb M T x hM hT hx hMT N Q hN β c hc a ha hsupport Y hY P hP).trans
  have hsq := sum_alpha_sq_le_fouvryTau hk hT N hN β hβ
  have habs : (∑ n ∈ N, |β n|) ≤ T * (1 + Real.log T) ^ (k - 1) := by
    calc
      _ ≤ ∑ n ∈ N, (fouvryTau k n : ℝ) := sum_le_sum hβ
      _ ≤ ∑ n ∈ Ioc 0 ⌊T⌋₊, (fouvryTau k n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ ≤ _ := sum_fouvryTau_le_real hk hT
  rw [mul_assoc M T]
  gcongr

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCovariance

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

def betaReducedResidues (δ : ℕ) : Finset ℕ :=
  (Finset.range δ).filter (fun b ↦ b.Coprime δ)

theorem betaReducedResidues_card (δ : ℕ) :
    (betaReducedResidues δ).card = δ.totient := by
  simp only [betaReducedResidues, Nat.totient_eq_card_coprime, Nat.coprime_comm]

def betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ) (q δ b : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q ∧ Nat.ModEq δ n b then β n else 0

private theorem wu1460_sum_betaReducedResidues_indicator {δ n : ℕ}
    (hδ : 0 < δ) (hn : n.Coprime δ) (z : ℝ) :
    (∑ b ∈ betaReducedResidues δ, if Nat.ModEq δ n b then z else 0) = z := by
  have hm : n % δ ∈ betaReducedResidues δ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
    change (n % δ).gcd δ = 1
    rw [(Nat.mod_modEq n δ).gcd_eq, hn.gcd_eq_one]
  rw [Finset.sum_eq_single (n % δ)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply ite_eq_right
    intro he
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he' : n % δ = b := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h ↦ (h hm).elim

theorem sum_betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ)
    {q δ : ℕ} (hδ : 0 < δ) (hdq : δ ∣ q) :
    (∑ b ∈ betaReducedResidues δ, betaResidueMass N β q δ b) =
      coprimeMass N β q := by
  unfold betaResidueMass coprimeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Coprime q
  · have hn' := hn
    simp only [Nat.Coprime] at hn ⊢
    simp only [hn, true_and, ite_true]
    exact wu1460_sum_betaReducedResidues_indicator hδ (hn'.of_dvd_right hdq) _
  · simp [hn]

private theorem wu1460_beta_pair_indicator {q r n₁ n₂ : ℕ}
    (hq : 0 < q) (z₁ z₂ : ℝ) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      (if n₁.Coprime q ∧ Nat.ModEq (q.gcd r) n₁ b then z₁ else 0) *
      (if n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₂ b then z₂ else 0)) =
        if WCompatible q r n₁ n₂ then z₁ * z₂ else 0 := by
  classical
  by_cases h₁ : n₁.Coprime q
  · by_cases h₂ : n₂.Coprime r
    · have h₁' := h₁
      simp only [Nat.Coprime] at h₁ h₂
      simp only [WCompatible, Nat.Coprime, h₁, h₂, true_and]
      by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
      · rw [ite_eq_left hc]
        have he (b : ℕ) :
            Nat.ModEq (q.gcd r) n₁ b ↔ Nat.ModEq (q.gcd r) n₂ b :=
          ⟨fun h ↦ hc.symm.trans h, fun h ↦ hc.trans h⟩
        simp_rw [← he]
        simp only [ite_mul_ite, mul_zero]
        exact wu1460_sum_betaReducedResidues_indicator (Nat.gcd_pos_of_pos_left r hq)
          (h₁'.of_dvd_right (Nat.gcd_dvd_left q r)) _
      · rw [ite_eq_right hc]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : Nat.ModEq (q.gcd r) n₁ b
        · have hb' : ¬Nat.ModEq (q.gcd r) n₂ b :=
            fun h ↦ hc (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · simp [h₂, WCompatible]
  · simp [h₁, WCompatible]

theorem compatible_beta_sum_eq_residue_products
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0) =
        ∑ b ∈ betaReducedResidues (q.gcd r),
          betaResidueMass N β q (q.gcd r) b *
          betaResidueMass N β r (q.gcd r) b := by
  classical
  simp only [betaResidueMass, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  exact (wu1460_beta_pair_indicator hq (β n₁) (β n₂)).symm

def betaCovariance (N : Finset ℕ) (β : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ b ∈ betaReducedResidues (q.gcd r),
    (betaResidueMass N β q (q.gcd r) b -
      coprimeMass N β q / ((q.gcd r).totient : ℝ)) *
    (betaResidueMass N β r (q.gcd r) b -
      coprimeMass N β r / ((q.gcd r).totient : ℝ))

theorem beta_covariance_identity
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      betaResidueMass N β q (q.gcd r) b *
      betaResidueMass N β r (q.gcd r) b) -
        coprimeMass N β q * coprimeMass N β r / ((q.gcd r).totient : ℝ) =
      betaCovariance N β q r := by
  have hδ := Nat.gcd_pos_of_pos_left r hq
  have hφ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  unfold betaCovariance
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, betaReducedResidues_card,
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_left q r),
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_right q r)]
  field_simp
  ring

theorem totient_pair_density_eq_lcm {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((q * r).totient : ℝ) /
        ((q.totient : ℝ) * (r.totient : ℝ) * (q * r : ℕ)) =
      1 / ((q.lcm r : ℝ) * ((q.gcd r).totient : ℝ)) := by
  have hφq : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hφr : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)).ne'
  have hqr : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hl : (q.lcm r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hq hr)
  have hφδ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hq))).ne'
  have ht : ((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ) =
      (q.totient : ℝ) * (r.totient : ℝ) * (q.gcd r : ℝ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul q r
  have hlcm : (q.gcd r : ℝ) * (q.lcm r : ℝ) = (q * r : ℕ) := by
    exact_mod_cast Nat.gcd_mul_lcm q r
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hφq hφr) hqr)
    (mul_ne_zero hl hφδ)).mpr
  calc
    _ = (((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ)) * (q.lcm r : ℝ) := by ring
    _ = _ := by rw [ht, mul_assoc _ (q.gcd r : ℝ), hlcm, one_mul]

theorem uModulusCoefficient_zeroMode_eq
    (N : Finset ℕ) (β c : ℕ → ℝ) {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    uModulusCoefficient N β c q r *
        (((q * r).totient : ℝ) / (q * r : ℕ)) =
      (c q * c r / ((q.lcm r : ℝ) * ((q.gcd r).totient : ℝ))) *
        coprimeMass N β q * coprimeMass N β r := by
  calc
    _ = (c q * c r * coprimeMass N β q * coprimeMass N β r) *
        (((q * r).totient : ℝ) /
          ((q.totient : ℝ) * (r.totient : ℝ) * (q * r : ℕ))) := by
      simp only [uModulusCoefficient, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [totient_pair_density_eq_lcm hq hr]; ring

theorem smoothUMain_eq_residue_means
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    smoothUMain M N Q β c a =
      (M * dyadicCutoffMass) *
        ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          (c q * c r / (q.lcm r : ℝ)) *
            (coprimeMass N β q * coprimeMass N β r /
              ((q.gcd r).totient : ℝ)) := by
  unfold smoothUMain
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  calc
    _ = (M * dyadicCutoffMass) * (uModulusCoefficient N β c q r *
        (((q * r).totient : ℝ) / (q * r : ℕ))) := by ring
    _ = _ := by
      rw [uModulusCoefficient_zeroMode_eq N β c
        (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem smoothWMain_sub_smoothUMain_eq_betaCovariance
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    smoothWMain M N Q β c a - smoothUMain M N Q β c a =
      (M * dyadicCutoffMass) *
        ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
          (c q * c r / (q.lcm r : ℝ)) * betaCovariance N β q r := by
  rw [smoothUMain_eq_residue_means M N Q β c a hQ]
  unfold smoothWMain
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_sub, compatible_beta_sum_eq_residue_products N β
    (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1)),
    beta_covariance_identity N β (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))]

def betaCoprimeAPDiscrepancy (N : Finset ℕ) (β : ℕ → ℝ) (d h b : ℕ) : ℝ :=
  (∑ n ∈ N, if n.Coprime h ∧ Nat.ModEq d n b then β n else 0) -
    coprimeMass N β (d * h) / (d.totient : ℝ)

theorem betaResidueMass_eq_quotientSieve (N : Finset ℕ) (β : ℕ → ℝ)
    {q δ b : ℕ} (hdq : δ ∣ q) (hb : b.Coprime δ) :
    betaResidueMass N β q δ b =
      ∑ n ∈ N, if n.Coprime (q / δ) ∧ Nat.ModEq δ n b then β n else 0 := by
  apply Finset.sum_congr rfl
  intro n _
  have he : (n.Coprime q ∧ Nat.ModEq δ n b) ↔
      (n.Coprime (q / δ) ∧ Nat.ModEq δ n b) := by
    constructor
    · exact fun h ↦ ⟨h.1.of_dvd_right (Nat.div_dvd_of_dvd hdq), h.2⟩
    · rintro ⟨hn, hc⟩
      have hnδ : n.Coprime δ := by
        change n.gcd δ = 1
        rw [hc.gcd_eq, hb.gcd_eq_one]
      refine ⟨?_, hc⟩
      rw [← Nat.mul_div_cancel' hdq]
      exact hnδ.mul_right hn
  exact if_congr he rfl rfl

theorem betaResidueMass_centered_eq_coprimeAPDiscrepancy
    (N : Finset ℕ) (β : ℕ → ℝ) {q δ b : ℕ}
    (hdq : δ ∣ q) (hb : b.Coprime δ) :
    betaResidueMass N β q δ b - coprimeMass N β q / (δ.totient : ℝ) =
      betaCoprimeAPDiscrepancy N β δ (q / δ) b := by
  rw [betaResidueMass_eq_quotientSieve N β hdq hb]
  simp only [betaCoprimeAPDiscrepancy, Nat.mul_div_cancel' hdq]

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothErrorBounds

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Finset

noncomputable section

theorem card_divisors_mul_le (q r : ℕ) :
    (q * r).divisors.card ≤ q.divisors.card * r.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

theorem sum_abs_le_fouvryTau_mean {k : ℕ} (hk : 1 ≤ k)
    {T : ℝ} (hT : 1 ≤ T) (N : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊)
    (β : ℕ → ℝ) (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) :
    (∑ n ∈ N, |β n|) ≤ T * (1 + Real.log T) ^ (k - 1) := by
  calc
    _ ≤ ∑ n ∈ N, (fouvryTau k n : ℝ) := sum_le_sum hβ
    _ ≤ ∑ n ∈ Ioc 0 ⌊T⌋₊, (fouvryTau k n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := sum_fouvryTau_le_real hk hT

theorem coprimeMass_abs_le_sum_abs (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) :
    |coprimeMass N β q| ≤ ∑ n ∈ N, |β n| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro n _
  split_ifs <;> simp

theorem coprimeMass_of_abs_le_sum_abs (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) :
    coprimeMass N (fun n => |β n|) q ≤ ∑ n ∈ N, |β n| := by
  apply sum_le_sum
  intro n _
  split_ifs <;> simp

theorem sum_reduced_abs_mul_card_divisors_div_totient_le
    (j : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (Q : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ) :
    (∑ q ∈ reducedModuli Q a,
      |c q| * (q.divisors.card : ℝ) / q.totient) ≤ (1 + Real.log L) ^ (4 * j) := by
  calc
    _ ≤ ∑ q ∈ reducedModuli Q a, (fouvryTau (2 * j) q : ℝ) / q.totient := by
      apply sum_le_sum
      intro q hq
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc
        _ ≤ (fouvryTau j q : ℝ) * fouvryTau 2 q := by
          rw [fouvryTau_two]
          exact mul_le_mul_of_nonneg_right (hc q (mem_filter.mp hq).1) (Nat.cast_nonneg _)
        _ ≤ _ := by
          exact_mod_cast (by simpa [Nat.mul_comm] using fouvryTau_mul_le j 2 q)
    _ ≤ ∑ q ∈ Ioc 0 ⌊L⌋₊, (fouvryTau (2 * j) q : ℝ) / q.totient :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hQ)
        (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simpa only [← Nat.mul_assoc, show 2 * 2 = 4 from rfl] using
        sum_fouvryTau_div_totient_le_real (2 * j) hL

theorem smoothUErrorEnvelope_le_fouvryTau
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {T L : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L)
    (N Q : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (β c : ℕ → ℝ) (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ) :
    smoothUErrorEnvelope N Q β c a ≤
      (T * (1 + Real.log T) ^ (k - 1)) ^ 2 * (1 + Real.log L) ^ (8 * j) := by
  let B := T * (1 + Real.log T) ^ (k - 1)
  let w := fun q : ℕ => |c q| * (q.divisors.card : ℝ) / q.totient
  have hlogT := Real.log_nonneg hT
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hw : ∀ q, 0 ≤ w q := fun q => by dsimp [w]; positivity
  have hmass : ∀ q, |coprimeMass N β q| ≤ B := fun q =>
    (coprimeMass_abs_le_sum_abs N β q).trans (sum_abs_le_fouvryTau_mean hk hT N hN β hβ)
  calc
    _ ≤ ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a, B ^ 2 * (w q * w r) := by
      apply sum_le_sum
      intro q _
      apply sum_le_sum
      intro r _
      have hd : ((q * r).divisors.card : ℝ) ≤
          (q.divisors.card : ℝ) * r.divisors.card := by
        exact_mod_cast card_divisors_mul_le q r
      calc
        _ ≤ (|c q| * |c r| / ((q.totient : ℝ) * r.totient) * B * B) *
            ((q.divisors.card : ℝ) * r.divisors.card) := by
          simp only [uModulusCoefficient, abs_mul, abs_div, Nat.abs_cast]
          gcongr
          · exact hmass q
          · exact hmass r
        _ = _ := by dsimp [w]; ring
    _ = B ^ 2 * (∑ q ∈ reducedModuli Q a, w q) ^ 2 := by
      rw [pow_two (∑ q ∈ reducedModuli Q a, w q), sum_mul_sum]
      simp only [mul_sum]
    _ ≤ B ^ 2 * ((1 + Real.log L) ^ (4 * j)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ (sum_nonneg (fun q _ => hw q))
        (sum_reduced_abs_mul_card_divisors_div_totient_le j hL Q hQ c hc a) 2
    _ = _ := by rw [← pow_mul]; congr 2; omega

theorem smoothVErrorEnvelope_le_fouvryTau
    {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) {T L : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L)
    (N Q : Finset ℕ) (hN : N ⊆ Ioc 0 ⌊T⌋₊) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊)
    (β c : ℕ → ℝ) (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (a : ℤ) :
    smoothVErrorEnvelope N Q β c a ≤
      (T * (1 + Real.log T) ^ (k - 1)) ^ 2 * L *
        (1 + Real.log L) ^ (5 * j - 1) := by
  let B := T * (1 + Real.log T) ^ (k - 1)
  let w := fun q : ℕ => |c q| * (q.divisors.card : ℝ) / q.totient
  have hlogT := Real.log_nonneg hT
  have hlogL := Real.log_nonneg hL
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hw : ∀ q, 0 ≤ w q := fun q => by dsimp [w]; positivity
  have hmass : ∀ q, |coprimeMass N β q| ≤ B := fun q =>
    (coprimeMass_abs_le_sum_abs N β q).trans (sum_abs_le_fouvryTau_mean hk hT N hN β hβ)
  have habs : ∀ q, coprimeMass N (fun n => |β n|) q ≤ B := fun q =>
    (coprimeMass_of_abs_le_sum_abs N β q).trans (sum_abs_le_fouvryTau_mean hk hT N hN β hβ)
  calc
    _ ≤ ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a, B ^ 2 * (|c q| * w r) := by
      apply sum_le_sum
      intro q _
      apply sum_le_sum
      intro r _
      calc
        _ ≤ (|c q| * |c r| / (r.totient : ℝ) * B) * B * (r.divisors.card : ℝ) := by
          simp only [vModulusCoefficient, abs_mul, abs_div, Nat.abs_cast]
          gcongr
          · exact sum_nonneg (fun n _ => by split_ifs <;> positivity)
          · exact hmass r
          · exact habs q
        _ = _ := by dsimp [w]; ring
    _ = B ^ 2 * (∑ q ∈ reducedModuli Q a, |c q|) * (∑ r ∈ reducedModuli Q a, w r) := by
      rw [mul_assoc, sum_mul_sum]
      simp only [mul_sum]
    _ ≤ B ^ 2 * (L * (1 + Real.log L) ^ (j - 1)) *
        (1 + Real.log L) ^ (4 * j) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact sum_abs_le_fouvryTau_mean hj hL _ ((filter_subset _ _).trans hQ) c
          (fun q hq => hc q (mem_filter.mp hq).1)
      · exact sum_reduced_abs_mul_card_divisors_div_totient_le j hL Q hQ c hc a
      · exact sum_nonneg (fun r _ => hw r)
      · positivity
    _ = _ := by
      rw [show 5 * j - 1 = (j - 1) + 4 * j by omega, pow_add]
      ring

end

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end
