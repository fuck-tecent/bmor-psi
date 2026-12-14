import Conjectures.Goldbach.Ogp12FiPrimes.Core
import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.AuthorJacobi

namespace Conjectures.Goldbach.Ogp12FiPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset JacobiTwoSquaresPort
noncomputable section

lemma repTwoSquaresFinset_prime_card_le {p : ℕ} (hp : p.Prime) :
    (repTwoSquaresFinset p).card ≤ 8 := by
  have hrep : (repTwoSquares p : ℤ) ≤ 8 := by
    rw [repTwoSquares_eq_four_mul_sum_chi4 hp.pos, hp.divisors,
      sum_pair hp.ne_one.symm]
    have h1 : ZMod.χ₄ (1 : ℕ) ≤ 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; decide
    have hp4 : ZMod.χ₄ p ≤ 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num
    linarith
  rw [repTwoSquaresFinset_card]
  exact_mod_cast hrep

lemma prime_two_squares_eq_eight {p u w : ℕ} (hp : p.Prime) (hu : 0 < u) (hw : 0 < w)
    (hne : u ≠ w) (hsum : u ^ 2 + w ^ 2 = p) :
    repTwoSquaresFinset p =
      ({((u : ℤ), (w : ℤ)), ((u : ℤ), -(w : ℤ)), (-(u : ℤ), (w : ℤ)), (-(u : ℤ), -(w : ℤ)),
        ((w : ℤ), (u : ℤ)), ((w : ℤ), -(u : ℤ)), (-(w : ℤ), (u : ℤ)), (-(w : ℤ), -(u : ℤ))} :
        Finset (ℤ × ℤ)) := by
  let a : ℤ := u
  let b : ℤ := w
  let E : Finset (ℤ × ℤ) :=
    {(a, b), (a, -b), (-a, b), (-a, -b), (b, a), (b, -a), (-b, a), (-b, -a)}
  have hab : a ^ 2 + b ^ 2 = (p : ℤ) := by
    show (u : ℤ) ^ 2 + (w : ℤ) ^ 2 = (p : ℤ)
    exact_mod_cast hsum
  have ha0 : 0 < a := Int.natCast_pos.mpr hu
  have hb0 : 0 < b := Int.natCast_pos.mpr hw
  have habne : a ≠ b := by
    show (u : ℤ) ≠ (w : ℤ)
    exact_mod_cast hne
  have hsub : E ⊆ repTwoSquaresFinset p := by
    intro z hz
    rw [mem_repTwoSquaresFinset]
    simp only [E, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> linarith
  have hcard : E.card = 8 := by
    dsimp only [E]
    repeat (rw [card_insert_of_notMem]; swap; · simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega)
    rw [card_singleton]
  exact (eq_of_subset_of_card_le hsub ((repTwoSquaresFinset_prime_card_le hp).trans_eq hcard.symm)).symm

lemma prime_fiber_bounds {y : ℝ} {q c p : ℕ}
    (hp : p ∈ ((pairs y q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime)).image normSq) :
    let F := ((pairs y q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime)).filter (fun z => normSq z = p)
    2 ≤ F.card ∧ F.card ≤ 4 ∧
      (F.card ≠ 2 → ∃ t : ℕ, t ≤ ⌊Real.sqrt y⌋₊ ∧ p = 4 + t ^ 2) := by
  classical
  dsimp only
  let S := (pairs y q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime)
  let F := S.filter (fun z => normSq z = p)
  obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp hp
  obtain ⟨hz₀p, hu₀, hpprime⟩ := mem_filter.mp hz₀
  obtain ⟨hu₀1, hnormle, hmod⟩ := mem_pairs.mp hz₀p
  let u := z₀.1
  let w := z₀.2.natAbs
  have hsum : u ^ 2 + w ^ 2 = normSq z₀ := by rw [normSq_eq]
  have hp4 : 4 ≤ normSq z₀ := by nlinarith [hu₀.two_le]
  have hpodd : Odd (normSq z₀) := hpprime.odd_of_ne_two (by omega)
  have hw0 : 0 < w := by
    by_contra h
    have hwz : w = 0 := by omega
    have hsq : normSq z₀ = u * u := by rw [← hsum, hwz]; ring
    have := Nat.not_prime_mul hu₀.ne_one hu₀.ne_one
    exact this (hsq ▸ hpprime)
  have hne : u ≠ w := by
    intro he
    have heven : Even (normSq z₀) := ⟨u ^ 2, by rw [← hsum, he]⟩
    exact (Nat.not_even_iff_odd.mpr hpodd) heven
  have hE := prime_two_squares_eq_eight hpprime hu₀.pos hw0 hne hsum
  have hmem_pair (a : ℕ) (b : ℤ) (ha : a.Prime) (hn : normSq (a, b) = normSq z₀) :
      (a, b) ∈ F := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_pairs.mpr ⟨ha.pos, hn.symm ▸ hnormle,
      hn.symm ▸ hmod⟩, ha, hn.symm ▸ hpprime⟩, hn⟩
  have hpos1 : (u, (w : ℤ)) ∈ F := hmem_pair u w hu₀ (by rw [normSq_eq, Int.natAbs_natCast]; exact hsum)
  have hpos2 : (u, -(w : ℤ)) ∈ F := hmem_pair u (-w) hu₀ (by rw [normSq_eq, Int.natAbs_neg, Int.natAbs_natCast]; exact hsum)
  have h2ne : (u, (w : ℤ)) ≠ (u, -(w : ℤ)) := by
    intro h; have := congrArg Prod.snd h; omega
  have htwo_le : 2 ≤ F.card := by
    have hsub : ({(u, (w : ℤ)), (u, -(w : ℤ))} : Finset (ℕ × ℤ)) ⊆ F := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (by rw [card_pair h2ne] : 2 = ({(u, (w : ℤ)), (u, -(w : ℤ))} : Finset (ℕ × ℤ)).card).trans_le
      (card_le_card hsub)
  have hsub4 : F ⊆ ({(u, (w : ℤ)), (u, -(w : ℤ)), (w, (u : ℤ)), (w, -(u : ℤ))} : Finset (ℕ × ℤ)) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨habS, hnorm⟩ := mem_filter.mp hab
    obtain ⟨_, haP, _⟩ := mem_filter.mp habS
    have hrep : ((a : ℤ), b) ∈ repTwoSquaresFinset (normSq z₀) := by
      rw [mem_repTwoSquaresFinset]
      have hn : (normSq (a, b) : ℤ) = (normSq z₀ : ℤ) := by exact_mod_cast hnorm
      rw [normSq_eq] at hn
      simpa only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq] using hn
    rw [hE] at hrep
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hrep ⊢
    have ha0 := haP.pos
    have hu0 := hu₀.pos
    rcases hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by omega, h2⟩
    · right; left; exact ⟨by omega, h2⟩
    · omega
    · omega
    · right; right; left; exact ⟨by omega, h2⟩
    · right; right; right; exact ⟨by omega, h2⟩
    · omega
    · omega
  have hle4 : F.card ≤ 4 :=
    (card_le_card hsub4).trans (by
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))))
  refine ⟨htwo_le, hle4, ?_⟩
  intro hne2
  have hwP : w.Prime := by
    by_contra hnw
    have hsub2 : F ⊆ ({(u, (w : ℤ)), (u, -(w : ℤ))} : Finset (ℕ × ℤ)) := by
      intro z hz
      have h4 := hsub4 hz
      simp only [mem_insert, mem_singleton] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact (hnw (mem_filter.mp (mem_filter.mp hz).1).2.1).elim
      · exact (hnw (mem_filter.mp (mem_filter.mp hz).1).2.1).elim
    have hle2 : F.card ≤ 2 := (card_le_card hsub2).trans (by rw [card_pair h2ne])
    exact hne2 (le_antisymm hle2 htwo_le)
  have hor : u = 2 ∨ w = 2 := by
    rcases hu₀.eq_two_or_odd with hu2 | huodd
    · left; exact hu2
    · rcases hwP.eq_two_or_odd with hw2 | hwodd
      · right; exact hw2
      · exfalso
        have hpar : (u ^ 2 + w ^ 2) % 2 = 0 := by
          rw [Nat.add_mod, Nat.pow_mod u, Nat.pow_mod w, show u % 2 = 1 from huodd, hwodd]
        have := Nat.odd_iff.mp hpodd
        omega
  have hy0 : 0 ≤ y := by
    by_contra h
    have hf : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  have hfloor : (normSq z₀ : ℝ) ≤ y := (Nat.cast_le.mpr hnormle).trans (Nat.floor_le hy0)
  rcases hor with hu2 | hw2
  · refine ⟨w, Nat.le_floor ?_, by rw [← hsum, hu2]; ring⟩
    rw [Real.le_sqrt (by positivity) hy0]
    have hcast : (w : ℝ) ^ 2 ≤ (normSq z₀ : ℝ) := by
      exact_mod_cast (show w ^ 2 ≤ normSq z₀ by omega)
    exact hcast.trans hfloor
  · refine ⟨u, Nat.le_floor ?_, by rw [← hsum, hw2]; ring⟩
    rw [Real.le_sqrt (by positivity) hy0]
    have hcast : (u : ℝ) ^ 2 ≤ (normSq z₀ : ℝ) := by
      exact_mod_cast (show u ^ 2 ≤ normSq z₀ by omega)
    exact hcast.trans hfloor

theorem primeMass_sub_half_pairCount {y : ℝ} (_hy : 0 ≤ y) (q c : ℕ) :
    |primeMass y q c - pairCount y q c / 2| ≤ 2 * (Real.sqrt y + 1) := by
  classical
  let S := (pairs y q c).filter (fun z => z.1.Prime ∧ (normSq z).Prime)
  let I := S.image normSq
  let E := (range (⌊Real.sqrt y⌋₊ + 1)).image (fun t => 4 + t ^ 2)
  have hS : (S.card : ℝ) = ∑ p ∈ I, ((S.filter (fun z => normSq z = p)).card : ℝ) := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_image normSq S]
  have hI : 2 * (I.card : ℝ) = ∑ _p ∈ I, (2 : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hdiff : pairCount y q c - 2 * primeMass y q c =
      ∑ p ∈ I, (((S.filter (fun z => normSq z = p)).card : ℝ) - 2) := by
    change (S.card : ℝ) - 2 * (I.card : ℝ) = _
    rw [hS, hI, sum_sub_distrib]
  have hnonneg : 0 ≤ pairCount y q c - 2 * primeMass y q c := by
    rw [hdiff]
    refine sum_nonneg fun p hp => ?_
    have h2 := (prime_fiber_bounds hp).1
    have h2' : (2 : ℝ) ≤ ((S.filter (fun z => normSq z = p)).card : ℝ) := by exact_mod_cast h2
    linarith
  have hupper : pairCount y q c - 2 * primeMass y q c ≤ 2 * (E.card : ℝ) := by
    rw [hdiff]
    calc
      _ = ∑ p ∈ I with (S.filter (fun z => normSq z = p)).card ≠ 2,
            (((S.filter (fun z => normSq z = p)).card : ℝ) - 2) := by
        symm
        refine sum_subset (filter_subset _ _) fun p hp hnot => ?_
        have heq : (S.filter (fun z => normSq z = p)).card = 2 :=
          by_contra fun h => hnot (mem_filter.mpr ⟨hp, h⟩)
        simp [heq]
      _ ≤ ∑ _p ∈ I with (S.filter (fun z => normSq z = _p)).card ≠ 2, (2 : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have h4 := (prime_fiber_bounds (mem_filter.mp hp).1).2.1
        have h4' : ((S.filter (fun z => normSq z = p)).card : ℝ) ≤ 4 := by exact_mod_cast h4
        linarith
      _ ≤ ∑ _p ∈ E, (2 : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by norm_num)
        intro p hp
        obtain ⟨hpI, hne⟩ := mem_filter.mp hp
        obtain ⟨t, ht, rfl⟩ := (prime_fiber_bounds hpI).2.2 hne
        exact mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩
      _ = 2 * (E.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hE : (E.card : ℝ) ≤ Real.sqrt y + 1 := by
    refine (Nat.cast_le.mpr (card_image_le.trans (by rw [card_range]))).trans ?_
    push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg y)]
  rw [abs_sub_comm, show pairCount y q c / 2 - primeMass y q c =
      (pairCount y q c - 2 * primeMass y q c) / 2 by ring,
    abs_of_nonneg (div_nonneg hnonneg (by norm_num))]
  linarith

end
end Conjectures.Goldbach.Ogp12FiPrimes_aux
