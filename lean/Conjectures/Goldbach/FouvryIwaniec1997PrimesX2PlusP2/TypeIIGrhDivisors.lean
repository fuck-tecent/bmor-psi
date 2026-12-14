import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhRect
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhPairMap
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhSingle
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIIGrhEllipse

open scoped BigOperators Classical
open Finset Filter Topology GaussianChen ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Bad-Prime Bounds and Congruence Decomposition for `F_1(d; z)` and `F_2(d; z_1, z_2)` -/

/-- If a prime `q ≡ 3 (mod 4)` divides `gnorm w`, then `q ∣ w.re` and `q ∣ w.im`. -/
lemma inert_prime_dvd_re_im {q : ℕ} (hq : Nat.Prime q) (hq3 : q % 4 = 3)
    {w : GaussianInt} (hdvd : q ∣ gnorm w) :
    (q : ℤ) ∣ w.re ∧ (q : ℤ) ∣ w.im := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hsq0 : (w.re : ZMod q) ^ 2 + (w.im : ZMod q) ^ 2 = 0 := by
    have h1 : ((gnorm w : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hdvd
    have h2 := congrArg (Int.cast (R := ZMod q)) (gnorm_eq_int w)
    push_cast at h2; rw [h1] at h2; exact h2.symm
  have hnot_sq : ¬ IsSquare (-1 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hre0 : (w.re : ZMod q) = 0 := by
    by_contra hne
    have hu : IsUnit (w.re : ZMod q) := isUnit_iff_ne_zero.2 hne
    have hinv : ((w.im : ZMod q) * (w.re : ZMod q)⁻¹) ^ 2 = -1 := by
      have hmul : (w.re : ZMod q) * (w.re : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
      calc ((w.im : ZMod q) * (w.re : ZMod q)⁻¹) ^ 2
          = (w.im : ZMod q) ^ 2 * ((w.re : ZMod q)⁻¹) ^ 2 := by ring
        _ = -(w.re : ZMod q) ^ 2 * ((w.re : ZMod q)⁻¹) ^ 2 := by
            rw [show (w.im : ZMod q) ^ 2 = -(w.re : ZMod q) ^ 2 from eq_neg_of_add_eq_zero_right hsq0]
        _ = -((w.re : ZMod q) * (w.re : ZMod q)⁻¹) ^ 2 := by ring
        _ = -1 := by rw [hmul, one_pow]
    exact hnot_sq ⟨(w.im : ZMod q) * (w.re : ZMod q)⁻¹, by rw [← sq, hinv]⟩
  have him0 : (w.im : ZMod q) = 0 := by
    rw [hre0, zero_pow (by norm_num), zero_add] at hsq0
    exact sq_eq_zero_iff.1 hsq0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hre0, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 him0⟩

/-- Universal decomposition of `∑_{w ∈ oddEvenBall M, d ∣ gnorm w} f w` into the `rhoSqNegOne d`
congruences `w.im ≡ t * w.re (mod d)` for any good modulus `d` and nonnegative weight `f`. -/
lemma oddEvenBall_dvd_gnorm_decomp (M d : ℕ) (hd : IsGoodModulus d)
    (f : GaussianInt → ℝ) (hf : ∀ w, 0 ≤ f w) :
    let R := (Finset.range d).filter (fun t => (t ^ 2 + 1) % d = 0)
    |(∑ w ∈ (oddEvenBall M).filter (fun w => d ∣ gnorm w), f w) -
      ∑ t ∈ R, ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w| ≤
      ((rhoSqNegOne d : ℝ) + 1) * ∑ p ∈ d.primeFactors,
        ∑ w ∈ (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im), f w := by
  dsimp only
  have hd1 : 1 ≤ d := hd.1
  have : NeZero d := ⟨by omega⟩
  set R := (Finset.range d).filter (fun t => (t ^ 2 + 1) % d = 0)
  set Wgood := (oddEvenBall M).filter (fun w => d ∣ gnorm w ∧ ∀ p ∈ d.primeFactors, ¬ ((p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im))
  set Wbad := (oddEvenBall M).filter (fun w => ∃ p ∈ d.primeFactors, (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)
  have hcop_good : ∀ w ∈ Wgood, Nat.Coprime w.re.natAbs d := by
    intro w hw
    rcases Finset.mem_filter.1 hw with ⟨_, hdvd, hnbad⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hp_re : (p : ℤ) ∣ w.re := Int.natCast_dvd.2 (hpg.trans (Nat.gcd_dvd_left _ _))
    have hp_d : p ∣ d := hpg.trans (Nat.gcd_dvd_right _ _)
    have hp_gn : (p : ℤ) ∣ w.re ^ 2 + w.im ^ 2 := by
      rw [← gnorm_eq_int w]; exact_mod_cast (hp_d.trans hdvd)
    have hp_im2 : (p : ℤ) ∣ w.im ^ 2 := (dvd_add_right (dvd_pow hp_re (by norm_num))).1 hp_gn
    have hp_im : (p : ℤ) ∣ w.im := by
      have : p ∣ w.im.natAbs ^ 2 := by
        have h1 : (p : ℤ) ∣ (w.im.natAbs : ℤ) ^ 2 := by rwa [Int.natAbs_sq]
        exact_mod_cast h1
      exact Int.natCast_dvd.2 (hp.dvd_of_dvd_pow this)
    exact hnbad p (Nat.mem_primeFactors.2 ⟨hp, hp_d, by omega⟩) ⟨hp_re, hp_im⟩
  have hsum_dvd_split : ∑ w ∈ (oddEvenBall M).filter (fun w => d ∣ gnorm w), f w =
      (∑ w ∈ Wgood, f w) + ∑ w ∈ Wbad.filter (fun w => d ∣ gnorm w), f w := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp only [Wgood, Wbad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hwB, hdvd⟩
        by_cases h : ∃ p ∈ d.primeFactors, (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im
        · right; exact ⟨⟨hwB, h⟩, hdvd⟩
        · left; exact ⟨hwB, hdvd, fun p hp hdiv => h ⟨p, hp, hdiv⟩⟩
      · rintro (⟨hwB, hdvd, _⟩ | ⟨⟨hwB, _⟩, hdvd⟩) <;> exact ⟨hwB, hdvd⟩
    · rw [Finset.disjoint_left]; intro w h1 h2
      rcases Finset.mem_filter.1 h1 with ⟨_, _, hnb⟩
      rcases Finset.mem_filter.1 (Finset.mem_filter.1 h2).1 with ⟨_, ⟨p, hp, hdiv⟩⟩
      exact hnb p hp hdiv
  have hgood_eq_t : ∑ t ∈ R, ∑ w ∈ Wgood.filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w =
      ∑ w ∈ Wgood, f w := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hw, _⟩; exact hw
      · intro hw
        have hcop := hcop_good w hw
        have hu : IsUnit (w.re : ZMod d) := by
          have h1 : IsUnit (w.re.natAbs : ZMod d) := (ZMod.isUnit_iff_coprime w.re.natAbs d).2 hcop
          rcases Int.natAbs_eq w.re with h | h
          · rw [h, Int.cast_natCast]; exact h1
          · rw [h, Int.cast_neg, Int.cast_natCast]; exact h1.neg
        have hu_inv : (↑(hu.unit⁻¹) : ZMod d) * (w.re : ZMod d) = 1 := by
          have h := congrArg (Units.val (α := ZMod d)) (inv_mul_cancel hu.unit)
          simp only [Units.val_mul, Units.val_one, hu.unit_spec] at h; exact h
        let tZ : ZMod d := (w.im : ZMod d) * (↑(hu.unit⁻¹) : ZMod d)
        let t : ℕ := tZ.val
        have ht_lt : t < d := tZ.val_lt
        have ht_cast : (t : ZMod d) = tZ := ZMod.natCast_zmod_val tZ
        have htre : (t : ZMod d) * (w.re : ZMod d) = (w.im : ZMod d) := by
          rw [ht_cast]; dsimp only [tZ]; rw [mul_assoc, hu_inv, mul_one]
        have hmod : (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0 := by
          rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [htre, sub_self]
        have htsq : (t ^ 2 + 1) % d = 0 := by
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]; push_cast
          have hgn0 : (w.re : ZMod d) ^ 2 + (w.im : ZMod d) ^ 2 = 0 := by
            have h1 : ((gnorm w : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).2 (Finset.mem_filter.1 hw).2.1
            have h2 := congrArg (Int.cast (R := ZMod d)) (gnorm_eq_int w)
            push_cast at h2; rw [h1] at h2; exact h2.symm
          have hmul : (w.re : ZMod d) ^ 2 * ((t : ZMod d) ^ 2 + 1) = 0 := by
            calc (w.re : ZMod d) ^ 2 * ((t : ZMod d) ^ 2 + 1)
                = ((t : ZMod d) * (w.re : ZMod d)) ^ 2 + (w.re : ZMod d) ^ 2 := by ring
              _ = (w.im : ZMod d) ^ 2 + (w.re : ZMod d) ^ 2 := by rw [htre]
              _ = 0 := by rw [add_comm, hgn0]
          calc (t : ZMod d) ^ 2 + 1
              = (↑(hu.unit⁻¹) : ZMod d) ^ 2 * ((w.re : ZMod d) ^ 2 * ((t : ZMod d) ^ 2 + 1)) := by
                calc (t : ZMod d) ^ 2 + 1 = ((↑(hu.unit⁻¹) : ZMod d) * (w.re : ZMod d)) ^ 2 * ((t : ZMod d) ^ 2 + 1) := by
                      rw [hu_inv, one_pow, one_mul]
                  _ = _ := by ring
            _ = 0 := by rw [hmul, mul_zero]
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht_lt, htsq⟩, hw, hmod⟩
    · intro t1 ht1 t2 ht2 hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases Finset.mem_filter.1 hw1 with ⟨hwG, hm1⟩
      rcases Finset.mem_filter.1 hw2 with ⟨_, hm2⟩
      have hcop := hcop_good w hwG
      have hu : IsUnit (w.re : ZMod d) := by
        have h1 : IsUnit (w.re.natAbs : ZMod d) := (ZMod.isUnit_iff_coprime w.re.natAbs d).2 hcop
        rcases Int.natAbs_eq w.re with h | h
        · rw [h, Int.cast_natCast]; exact h1
        · rw [h, Int.cast_neg, Int.cast_natCast]; exact h1.neg
      have hz1 : (w.im : ZMod d) = (t1 : ZMod d) * (w.re : ZMod d) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero hm1)
        push_cast at h0; exact sub_eq_zero.1 h0
      have hz2 : (w.im : ZMod d) = (t2 : ZMod d) * (w.re : ZMod d) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero hm2)
        push_cast at h0; exact sub_eq_zero.1 h0
      have htZ : (t1 : ZMod d) = (t2 : ZMod d) := hu.mul_right_cancel (hz1.symm.trans hz2)
      have ht_mod := (ZMod.natCast_eq_natCast_iff' t1 t2 d).1 htZ
      rw [Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 ht1).1),
        Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 ht2).1)] at ht_mod
      exact hne ht_mod
  have hsum_t_split : ∀ t ∈ R,
      ∑ w ∈ (oddEvenBall M).filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w =
        (∑ w ∈ Wgood.filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w) +
        ∑ w ∈ Wbad.filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w := by
    intro t ht
    have htsq := (Finset.mem_filter.1 ht).2
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w; simp only [Wgood, Wbad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hwB, hmod⟩
        have hdvd : d ∣ gnorm w := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hgn : ((gnorm w : ℕ) : ZMod d) = (w.re : ZMod d) ^ 2 + (w.im : ZMod d) ^ 2 := by
            have := congrArg (Int.cast (R := ZMod d)) (gnorm_eq_int w); simpa using this
          have hwm : (w.im : ZMod d) = (t : ZMod d) * (w.re : ZMod d) := by
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero hmod)
            push_cast at h0; exact sub_eq_zero.1 h0
          have ht2 : (t : ZMod d) ^ 2 + 1 = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
            exact Nat.dvd_of_mod_eq_zero htsq
          rw [hgn, hwm]; linear_combination (w.re : ZMod d) ^ 2 * ht2
        by_cases hbad : ∃ p ∈ d.primeFactors, (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im
        · right; exact ⟨⟨hwB, hbad⟩, hmod⟩
        · left; exact ⟨⟨hwB, hdvd, fun p hp hdiv => hbad ⟨p, hp, hdiv⟩⟩, hmod⟩
      · rintro (⟨⟨hwB, _, _⟩, hmod⟩ | ⟨⟨hwB, _⟩, hmod⟩) <;> exact ⟨hwB, hmod⟩
    · rw [Finset.disjoint_left]; intro w h1 h2
      rcases Finset.mem_filter.1 (Finset.mem_filter.1 h1).1 with ⟨_, _, hnb⟩
      rcases Finset.mem_filter.1 (Finset.mem_filter.1 h2).1 with ⟨_, ⟨p, hp, hdiv⟩⟩
      exact hnb p hp hdiv
  have hbad_le : ∑ w ∈ Wbad, f w ≤
      ∑ p ∈ d.primeFactors, ∑ w ∈ (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im), f w := by
    have hsub : Wbad ⊆ d.primeFactors.biUnion (fun p => (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)) := by
      intro w hw; rcases Finset.mem_filter.1 hw with ⟨hwB, p, hp, hdiv⟩
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hwB, hdiv⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hf w).trans
      (sum_biUnion_le_of_nonneg _ _ _ hf)
  have h1_le : ∑ w ∈ Wbad.filter (fun w => d ∣ gnorm w), f w ≤ ∑ w ∈ Wbad, f w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => hf w
  have h2_le : ∑ t ∈ R, ∑ w ∈ Wbad.filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w ≤
      (rhoSqNegOne d : ℝ) * ∑ w ∈ Wbad, f w := by
    calc _ ≤ ∑ _t ∈ R, ∑ w ∈ Wbad, f w :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun w _ _ => hf w
      _ = (rhoSqNegOne d : ℝ) * ∑ w ∈ Wbad, f w := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have h1_nn : 0 ≤ ∑ w ∈ Wbad.filter (fun w => d ∣ gnorm w), f w :=
    Finset.sum_nonneg fun w _ => hf w
  have h2_nn : 0 ≤ ∑ t ∈ R, ∑ w ∈ Wbad.filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun w _ => hf w
  rw [hsum_dvd_split, Finset.sum_congr rfl hsum_t_split, Finset.sum_add_distrib, hgood_eq_t]
  rw [show (∑ w ∈ Wgood, f w) + (∑ w ∈ Wbad.filter (fun w => d ∣ gnorm w), f w) -
      ((∑ w ∈ Wgood, f w) + ∑ t ∈ R, ∑ w ∈ Wbad.filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w) =
      (∑ w ∈ Wbad.filter (fun w => d ∣ gnorm w), f w) -
      ∑ t ∈ R, ∑ w ∈ Wbad.filter (fun w => (w.im - (t : ℤ) * w.re) % (d : ℤ) = 0), f w by ring]
  have hrho_nn : (0 : ℝ) ≤ (rhoSqNegOne d : ℝ) := by positivity
  rw [abs_le]; constructor <;> nlinarith [h1_le, h2_le, hbad_le, h1_nn, h2_nn, hrho_nn]

/-- Bad-prime (`p ∣ w.re ∧ p ∣ w.im`) bound for `F_2`: at most `4 * (log Y)^2`! -/
lemma pair_bad_prime_sum_le (M p : ℕ) (z1 z2 : GaussianInt)
    (hM : 16 ≤ M) (hp : Nat.Prime p) (hΔ_ne : z1.re * z2.im - z1.im * z2.re ≠ 0) :
    let Y : ℕ := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
    ∑ w ∈ (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im),
        vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      4 * (Real.log (Y : ℝ)) ^ 2 := by
  dsimp only
  set Y : ℕ := max 2 (max (Nat.sqrt (M * gnorm z1)) (Nat.sqrt (M * gnorm z2)))
  have hY2 : 2 ≤ Y := le_max_left _ _
  set Wp := (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)
  set P1 := (Finset.Icc 1 Y).filter (fun k => p ∣ k)
  -- Split Wp into 4 sign quadrants for ((w*z1).re, (w*z2).re)!
  have hquad : ∀ (s1 s2 : ℤ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∑ w ∈ Wp.filter (fun w => 0 < s1 * (w * z1).re ∧ 0 < s2 * (w * z2).re),
        vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤ (Real.log (Y : ℝ)) ^ 2 := by
    intro s1 s2 hs1 hs2
    set Q := Wp.filter (fun w => 0 < s1 * (w * z1).re ∧ 0 < s2 * (w * z2).re)
    have hmap : ∑ w ∈ Q, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
        ∑ q ∈ P1 ×ˢ P1, vonMangoldt q.1 * vonMangoldt q.2 := by
      have hinj : ∀ w1 ∈ Q, ∀ w2 ∈ Q,
          ((w1 * z1).re.natAbs, (w1 * z2).re.natAbs) = ((w2 * z1).re.natAbs, (w2 * z2).re.natAbs) → w1 = w2 := by
        intro w1 hw1 w2 hw2 heq
        simp only [Prod.mk.injEq] at heq
        have h1 := (Finset.mem_filter.1 hw1).2; have h2 := (Finset.mem_filter.1 hw2).2
        have hre1 : (w1 * z1).re = (w2 * z1).re := by
          rcases hs1 with rfl | rfl <;> omega
        have hre2 : (w1 * z2).re = (w2 * z2).re := by
          rcases hs2 with rfl | rfl <;> omega
        rw [gmul_re, gmul_re] at hre1 hre2
        have hda : (z1.re * z2.im - z1.im * z2.re) * w1.re = (z1.re * z2.im - z1.im * z2.re) * w2.re := by
          linear_combination z2.im * hre1 - z1.im * hre2
        have hdb : (z1.re * z2.im - z1.im * z2.re) * w1.im = (z1.re * z2.im - z1.im * z2.re) * w2.im := by
          linear_combination z2.re * hre1 - z1.re * hre2
        ext
        · exact Int.eq_of_mul_eq_mul_left hΔ_ne hda
        · exact Int.eq_of_mul_eq_mul_left hΔ_ne hdb
      have hsub : Q.image (fun w => ((w * z1).re.natAbs, (w * z2).re.natAbs)) ⊆ P1 ×ˢ P1 := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨w, hwQ, rfl⟩
        rcases Finset.mem_filter.1 hwQ with ⟨hwWp, hpos1, hpos2⟩
        rcases Finset.mem_filter.1 hwWp with ⟨hwB, hpre, hpim⟩
        have hwn : gnorm w ≤ M := mem_gBall.1 (Finset.mem_filter.1 hwB).1
        have hle_j : ∀ z : GaussianInt, (w * z).re.natAbs ≤ Nat.sqrt (M * gnorm z) := by
          intro z
          have hsq : ((w * z).re.natAbs : ℤ) ^ 2 ≤ ((M * gnorm z : ℕ) : ℤ) := by
            have h1 : (w * z).re ^ 2 ≤ (gnorm (w * z) : ℤ) := by
              rw [gnorm_eq_int]; nlinarith [sq_nonneg (w * z).im]
            rw [Int.natAbs_sq]
            calc (w * z).re ^ 2 ≤ (gnorm (w * z) : ℤ) := h1
              _ = ((gnorm w * gnorm z : ℕ) : ℤ) := by rw [gnorm_mul]
              _ ≤ ((M * gnorm z : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_right _ hwn
          have hnat : (w * z).re.natAbs * (w * z).re.natAbs ≤ M * gnorm z := by
            rw [← sq]; exact_mod_cast hsq
          exact Nat.le_sqrt.2 hnat
        have hpdvd : ∀ z : GaussianInt, p ∣ (w * z).re.natAbs := fun z => by
          rw [← Int.natCast_dvd, gmul_re]
          exact dvd_sub (dvd_mul_of_dvd_left hpre _) (dvd_mul_of_dvd_left hpim _)
        have h1_pos : 1 ≤ (w * z1).re.natAbs := by rcases hs1 with rfl | rfl <;> omega
        have h2_pos : 1 ≤ (w * z2).re.natAbs := by rcases hs2 with rfl | rfl <;> omega
        exact Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1_pos, (hle_j z1).trans (le_trans (le_max_left _ _) (le_max_right _ _))⟩, hpdvd z1⟩,
           Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h2_pos, (hle_j z2).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩, hpdvd z2⟩⟩
      rw [← Finset.sum_image (f := fun q : ℕ × ℕ => vonMangoldt q.1 * vonMangoldt q.2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    calc _ ≤ ∑ q ∈ P1 ×ˢ P1, vonMangoldt q.1 * vonMangoldt q.2 := hmap
      _ = (∑ k ∈ P1, vonMangoldt k) ^ 2 := by rw [Finset.sum_product, ← Finset.sum_mul_sum, ← sq]
      _ ≤ (Real.log (Y : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg)
            (sum_vonMangoldt_prime_pows_le p Y hp (by omega)) 2
  set Qpp := Wp.filter (fun w => 0 < (1 : ℤ) * (w * z1).re ∧ 0 < (1 : ℤ) * (w * z2).re)
  set Qpm := Wp.filter (fun w => 0 < (1 : ℤ) * (w * z1).re ∧ 0 < (-1 : ℤ) * (w * z2).re)
  set Qmp := Wp.filter (fun w => 0 < (-1 : ℤ) * (w * z1).re ∧ 0 < (1 : ℤ) * (w * z2).re)
  set Qmm := Wp.filter (fun w => 0 < (-1 : ℤ) * (w * z1).re ∧ 0 < (-1 : ℤ) * (w * z2).re)
  have hcov : ∑ w ∈ Wp, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
      ∑ w ∈ Qpp ∪ Qpm ∪ Qmp ∪ Qmm, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs := by
    refine le_of_eq ?_
    symm
    refine Finset.sum_subset ?_ fun w hw hnot => ?_
    · refine Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    · by_cases h1 : (w * z1).re = 0
      · simp [h1]
      · by_cases h2 : (w * z2).re = 0
        · simp [h2]
        · exfalso; apply hnot
          simp only [Qpp, Qpm, Qmp, Qmm, Finset.mem_union, Finset.mem_filter]
          rcases lt_or_gt_of_ne h1 with h1l | h1g <;> rcases lt_or_gt_of_ne h2 with h2l | h2g
          · right; exact ⟨hw, by omega, by omega⟩
          · left; right; exact ⟨hw, by omega, by omega⟩
          · left; left; right; exact ⟨hw, by omega, by omega⟩
          · left; left; left; exact ⟨hw, by omega, by omega⟩
  have hnn : ∀ w : GaussianInt, 0 ≤ vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs :=
    fun _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hsum_u : ∀ s₁ s₂ : Finset GaussianInt,
      ∑ w ∈ s₁ ∪ s₂, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs ≤
        (∑ w ∈ s₁, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) +
        (∑ w ∈ s₂, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs) := fun s₁ s₂ => by
    have hi := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
      (f := fun w => vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs)
    have hnn_i : 0 ≤ ∑ w ∈ s₁ ∩ s₂, vonMangoldt (w * z1).re.natAbs * vonMangoldt (w * z2).re.natAbs :=
      Finset.sum_nonneg fun w _ => hnn w
    linarith
  have hu := hsum_u (Qpp ∪ Qpm ∪ Qmp) Qmm
  have hu2 := hsum_u (Qpp ∪ Qpm) Qmp
  have hu3 := hsum_u Qpp Qpm
  have h1 := hquad 1 1 (Or.inl rfl) (Or.inl rfl)
  have h2 := hquad 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have h3 := hquad (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have h4 := hquad (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  linarith

/-- Uniform upper bound on the bad-prime contribution `p ∣ w.re ∧ p ∣ w.im` for a single Gaussian
prime `z` (`Nat.Prime (gnorm z)`, `gnorm z % 4 = 1`): at most `(4 * √(M / gnorm z) + 6) * log Y`. -/
lemma single_bad_prime_sum_le (M : ℕ) (z : GaussianInt) (p : ℕ)
    (hM : 1 ≤ M) (hz : Nat.Prime (gnorm z)) (hp : Nat.Prime p) :
    let Y := max 2 (Nat.sqrt (M * gnorm z))
    ∑ w ∈ (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im),
      vonMangoldt (w * z).re.natAbs ≤
      (4 * Real.sqrt ((M : ℝ) / (gnorm z : ℝ)) + 6) * Real.log (Y : ℝ) := by
  intro Y
  set Wp := (oddEvenBall M).filter (fun w => (p : ℤ) ∣ w.re ∧ (p : ℤ) ∣ w.im)
  set P1 := (Finset.Icc 1 Y).filter (fun k => p ∣ k)
  set N := gnorm z
  have hN_pos : 1 ≤ N := hz.one_lt.le
  have hN_Rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hre_ne : z.re ≠ 0 := by
    intro h0
    have hgn : gnorm z = z.im.natAbs ^ 2 := by
      have : (gnorm z : ℤ) = (z.im.natAbs : ℤ) ^ 2 := by
        rw [gnorm_eq_int, h0, Int.natAbs_sq]; ring
      exact_mod_cast this
    have hsq : IsSquare (gnorm z) := ⟨z.im.natAbs, by rw [hgn, sq]⟩
    exact hz.not_isSquare hsq
  have him_ne : z.im ≠ 0 := by
    intro h0
    have hgn : gnorm z = z.re.natAbs ^ 2 := by
      have : (gnorm z : ℤ) = (z.re.natAbs : ℤ) ^ 2 := by
        rw [gnorm_eq_int, h0, Int.natAbs_sq]; ring
      exact_mod_cast this
    have hsq : IsSquare (gnorm z) := ⟨z.re.natAbs, by rw [hgn, sq]⟩
    exact hz.not_isSquare hsq
  have hre_lt : z.re.natAbs < N := by
    have hgn : z.re.natAbs ^ 2 + z.im.natAbs ^ 2 = N := by
      have : (z.re.natAbs : ℤ) ^ 2 + (z.im.natAbs : ℤ) ^ 2 = (N : ℤ) := by
        rw [Int.natAbs_sq, Int.natAbs_sq, gnorm_eq_int]
      exact_mod_cast this
    have h1 : 1 ≤ z.re.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hre_ne)
    have h2 : 1 ≤ z.im.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 him_ne)
    nlinarith
  have hcop : Nat.Coprime z.re.natAbs N := by
    refine ((Nat.Prime.coprime_iff_not_dvd hz).2 fun hdvd => ?_).symm
    have h1 : 1 ≤ z.re.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hre_ne)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have : NeZero N := ⟨by omega⟩
  have hre_unit : IsUnit (z.re : ZMod N) := by
    have h1 : IsUnit (z.re.natAbs : ZMod N) := (ZMod.isUnit_iff_coprime z.re.natAbs N).2 hcop
    rcases Int.natAbs_eq z.re with h | h
    · rw [h, Int.cast_natCast]; exact h1
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact h1.neg
  have hre_inv : (↑(hre_unit.unit⁻¹) : ZMod N) * (z.re : ZMod N) = 1 := by
    have h := congrArg (Units.val (α := ZMod N)) (inv_mul_cancel hre_unit.unit)
    simp only [Units.val_mul, Units.val_one, hre_unit.unit_spec] at h; exact h
  set sMN : ℝ := Real.sqrt ((M : ℝ) * (N : ℝ))
  set IB := Finset.Icc (-⌊sMN⌋) ⌊sMN⌋
  have hquad : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∑ w ∈ Wp.filter (fun w => 0 < s * (w * z).re), vonMangoldt (w * z).re.natAbs ≤
        (2 * Real.sqrt ((M : ℝ) / (N : ℝ)) + 3) * Real.log (Y : ℝ) := by
    intro s hs
    set Q := Wp.filter (fun w => 0 < s * (w * z).re)
    let r_of : ℕ → ℤ := fun k => ((((s * (k : ℤ) : ℤ) : ZMod N) * (z.im : ZMod N) * (↑(hre_unit.unit⁻¹) : ZMod N)).val : ℤ)
    have hfib : ∀ k ∈ P1,
        ((Q.filter (fun w => (w * z).re.natAbs = k)).card : ℝ) ≤ 2 * Real.sqrt ((M : ℝ) / (N : ℝ)) + 3 := by
      intro k _
      have hinj : Set.InjOn (fun w : GaussianInt => (w * z).im)
          (Q.filter (fun w => (w * z).re.natAbs = k) : Set GaussianInt) := by
        intro w1 hw1 w2 hw2 heq
        rcases Finset.mem_filter.1 hw1 with ⟨hw1Q, hk1⟩
        rcases Finset.mem_filter.1 hw2 with ⟨hw2Q, hk2⟩
        have hs1 := (Finset.mem_filter.1 hw1Q).2
        have hs2 := (Finset.mem_filter.1 hw2Q).2
        have hre_eq : (w1 * z).re = (w2 * z).re := by
          rcases hs with rfl | rfl <;> omega
        have hmul_eq : w1 * z = w2 * z := Zsqrtd.ext hre_eq heq
        have hz_ne : z ≠ 0 := fun h0 => by rw [h0] at hre_ne; exact hre_ne rfl
        exact mul_right_cancel₀ hz_ne hmul_eq
      have hsub : (Q.filter (fun w => (w * z).re.natAbs = k)).image (fun w => (w * z).im) ⊆
          IB.filter (fun b : ℤ => b % (N : ℤ) = r_of k % (N : ℤ)) := by
        intro b hb
        rcases Finset.mem_image.1 hb with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.1 hw with ⟨hwQ, hk⟩
        rcases Finset.mem_filter.1 hwQ with ⟨hwWp, hspos⟩
        have hwn : gnorm w ≤ M := mem_gBall.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hwWp).1).1
        have hb_sq : (w * z).im ^ 2 ≤ ((M * N : ℕ) : ℤ) := by
          have h1 : (w * z).im ^ 2 ≤ (gnorm (w * z) : ℤ) := by
            rw [gnorm_eq_int]; nlinarith [sq_nonneg (w * z).re]
          calc (w * z).im ^ 2 ≤ (gnorm (w * z) : ℤ) := h1
            _ = ((gnorm w * N : ℕ) : ℤ) := by rw [gnorm_mul]
            _ ≤ ((M * N : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_right N hwn
        have hbI : (w * z).im ∈ IB := by
          have hab : |((w * z).im : ℝ)| ≤ sMN := by
            rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt (by positivity)]
            exact_mod_cast hb_sq
          have hlr := abs_le.1 hab
          exact Finset.mem_Icc.2 ⟨by have : -(w * z).im ≤ ⌊sMN⌋ := Int.le_floor.2 (by rw [Int.cast_neg]; linarith); omega,
            Int.le_floor.2 hlr.2⟩
        have hare_eq : (w * z).re = s * (k : ℤ) := by rcases hs with rfl | rfl <;> omega
        have hN_dvd : (N : ℤ) ∣ (w * z).im * z.re - (w * z).re * z.im := by
          refine ⟨w.im, ?_⟩
          rw [gmul_re, gmul_im, gnorm_eq_int]; ring
        have hmod : (w * z).im % (N : ℤ) = r_of k % (N : ℤ) := by
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; dsimp only [r_of]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hN_dvd
          push_cast at h0
          rw [hare_eq] at h0
          have heq : ((w * z).im : ZMod N) * (z.re : ZMod N) = (((s * (k : ℤ) : ℤ) : ZMod N)) * (z.im : ZMod N) := by
            push_cast at h0 ⊢; exact sub_eq_zero.1 h0
          have hres : ((w * z).im : ZMod N) = (((s * (k : ℤ) : ℤ) : ZMod N)) * (z.im : ZMod N) * (↑(hre_unit.unit⁻¹) : ZMod N) := by
            calc ((w * z).im : ZMod N) = (↑(hre_unit.unit⁻¹) : ZMod N) * ((z.re : ZMod N) * ((w * z).im : ZMod N)) := by
                  rw [← mul_assoc, hre_inv, one_mul]
              _ = (↑(hre_unit.unit⁻¹) : ZMod N) * (((w * z).im : ZMod N) * (z.re : ZMod N)) := by ring
              _ = (↑(hre_unit.unit⁻¹) : ZMod N) * ((((s * (k : ℤ) : ℤ) : ZMod N)) * (z.im : ZMod N)) := by rw [heq]
              _ = _ := by ring
          rw [hres, sub_self]
        exact Finset.mem_filter.2 ⟨hbI, hmod⟩
      have hcard_le : (Q.filter (fun w => (w * z).re.natAbs = k)).card ≤
          (IB.filter (fun b : ℤ => b % (N : ℤ) = r_of k % (N : ℤ))).card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
      have happ := card_Icc_int_mod_approx sMN (Real.sqrt_nonneg _) N hN_pos (r_of k)
      have hsqrt_div : sMN / (N : ℝ) = Real.sqrt ((M : ℝ) / (N : ℝ)) := by
        dsimp only [sMN]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by positivity)
        have hne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN_Rpos).ne'
        field_simp [hN_Rpos.ne', hne]; linarith
      calc ((Q.filter (fun w => (w * z).re.natAbs = k)).card : ℝ)
          ≤ ((IB.filter (fun b : ℤ => b % (N : ℤ) = r_of k % (N : ℤ))).card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ 2 * sMN / (N : ℝ) + 3 := by linarith [(abs_le.1 happ).2]
        _ = 2 * Real.sqrt ((M : ℝ) / (N : ℝ)) + 3 := by rw [mul_div_assoc, hsqrt_div]
    have hmap_mem : ∀ w ∈ Q, (w * z).re.natAbs ∈ P1 := by
      intro w hwQ
      rcases Finset.mem_filter.1 hwQ with ⟨hwWp, hspos⟩
      rcases Finset.mem_filter.1 hwWp with ⟨hwB, hpre, hpim⟩
      have hwn : gnorm w ≤ M := mem_gBall.1 (Finset.mem_filter.1 hwB).1
      have hle : (w * z).re.natAbs ≤ Nat.sqrt (M * N) := by
        have hsq : ((w * z).re.natAbs : ℤ) ^ 2 ≤ ((M * N : ℕ) : ℤ) := by
          rw [Int.natAbs_sq]
          have h1 : (w * z).re ^ 2 ≤ (gnorm (w * z) : ℤ) := by rw [gnorm_eq_int]; nlinarith [sq_nonneg (w * z).im]
          calc (w * z).re ^ 2 ≤ (gnorm (w * z) : ℤ) := h1
            _ = ((gnorm w * N : ℕ) : ℤ) := by rw [gnorm_mul]
            _ ≤ ((M * N : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_right N hwn
        exact Nat.le_sqrt.2 (by rw [← sq]; exact_mod_cast hsq)
      have hpdvd : p ∣ (w * z).re.natAbs := by
        rw [← Int.natCast_dvd, gmul_re]
        exact dvd_sub (dvd_mul_of_dvd_left hpre _) (dvd_mul_of_dvd_left hpim _)
      have hpos : 1 ≤ (w * z).re.natAbs := by rcases hs with rfl | rfl <;> omega
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpos, hle.trans (le_max_right _ _)⟩, hpdvd⟩
    have hpart : ∑ w ∈ Q, vonMangoldt (w * z).re.natAbs =
        ∑ k ∈ P1, ((Q.filter (fun w => (w * z).re.natAbs = k)).card : ℝ) * vonMangoldt k := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.1 hw).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hpart]
    calc ∑ k ∈ P1, ((Q.filter (fun w => (w * z).re.natAbs = k)).card : ℝ) * vonMangoldt k
        ≤ ∑ k ∈ P1, (2 * Real.sqrt ((M : ℝ) / (N : ℝ)) + 3) * vonMangoldt k :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hfib k hk) vonMangoldt_nonneg
      _ = (2 * Real.sqrt ((M : ℝ) / (N : ℝ)) + 3) * ∑ k ∈ P1, vonMangoldt k := by rw [← Finset.mul_sum]
      _ ≤ (2 * Real.sqrt ((M : ℝ) / (N : ℝ)) + 3) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_prime_pows_le p Y hp (by omega)) (by positivity)
  set Qp := Wp.filter (fun w => 0 < (1 : ℤ) * (w * z).re)
  set Qm := Wp.filter (fun w => 0 < (-1 : ℤ) * (w * z).re)
  have hcov : ∑ w ∈ Wp, vonMangoldt (w * z).re.natAbs =
      ∑ w ∈ Qp ∪ Qm, vonMangoldt (w * z).re.natAbs := by
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      fun w hw hnot => ?_
    by_cases h0 : (w * z).re = 0
    · simp [h0]
    · exfalso; apply hnot
      simp only [Qp, Qm, Finset.mem_union, Finset.mem_filter]
      rcases lt_or_gt_of_ne h0 with hl | hg
      · right; exact ⟨hw, by omega⟩
      · left; exact ⟨hw, by omega⟩
  have hu : ∑ w ∈ Qp ∪ Qm, vonMangoldt (w * z).re.natAbs ≤
      (∑ w ∈ Qp, vonMangoldt (w * z).re.natAbs) + ∑ w ∈ Qm, vonMangoldt (w * z).re.natAbs := by
    have hi := Finset.sum_union_inter (s₁ := Qp) (s₂ := Qm) (f := fun w => vonMangoldt (w * z).re.natAbs)
    have hnn_i : 0 ≤ ∑ w ∈ Qp ∩ Qm, vonMangoldt (w * z).re.natAbs := Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    linarith
  have h1 := hquad 1 (Or.inl rfl)
  have h2 := hquad (-1) (Or.inr rfl)
  linarith

end

end FouvryIwaniec1997
