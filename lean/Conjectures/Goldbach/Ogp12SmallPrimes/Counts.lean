import Conjectures.Goldbach.Ogp12SmallPrimes.Tools

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter ArithmeticFunction
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (moduli tau unit_square_fiber tau_mangoldt_le smallCut largeCut typeI typeII)
noncomputable section

def form (b u v : ℕ) := 1 * u ^ 2 + b * v ^ 2

def value (b : ℕ) (z : ℕ × ℤ) := form b z.1 z.2.natAbs

def box (b : ℕ) (y : ℝ) (q c : ℕ) :=
  (Icc 1 ⌊y⌋₊ ×ˢ Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter fun z =>
    value b z ≤ ⌊y⌋₊ ∧ value b z % q = c % q

def primes (b : ℕ) (y : ℝ) (q c : ℕ) := (box b y q c).filter fun z =>
  z.1.Prime ∧ (value b z).Prime

def primeLog (b : ℕ) (y : ℝ) (q c : ℕ) := ∑ z ∈ primes b y q c, vonMangoldt (value b z)

def primitive (b : ℕ) (X : ℝ) (q c : ℕ) := ((box b X q c).filter fun z =>
  z.1.Prime ∧ X ^ (3 / 8 : ℝ) < (z.1 : ℝ)).filter fun z =>
    z.1.Coprime z.2.natAbs ∧ Odd (value b z)

def first (b : ℕ) (X θ : ℝ) (q c : ℕ) := ∑ z ∈ primitive b X q c,
  typeI (smallCut X θ) (largeCut X) (value b z)

def second (b : ℕ) (X θ : ℝ) (q c : ℕ) := ∑ z ∈ primitive b X q c,
  typeII (smallCut X θ) (largeCut X) (value b z)

lemma value_eq (b : ℕ) (z : ℕ × ℤ) : value b z = z.1 ^ 2 + b * z.2.natAbs ^ 2 := by
  simp only [value, form, one_mul]

variable {b q c n : ℕ} {X y : ℝ} {z : ℕ × ℤ}

lemma mem_box (hb : 1 ≤ b) : z ∈ box b y q c ↔
    1 ≤ z.1 ∧ value b z ≤ ⌊y⌋₊ ∧ value b z % q = c % q := by
  simp only [box, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun hz => ⟨hz.1.1.1, hz.2⟩
  · rintro ⟨hu, hn, hc⟩
    have hsq := hn
    rw [value_eq] at hsq
    have hv : z.2.natAbs ≤ ⌊y⌋₊ := by nlinarith [Nat.le_mul_of_pos_left (z.2.natAbs ^ 2) hb]
    exact ⟨⟨⟨hu, by nlinarith⟩, by omega⟩, hn, hc⟩

lemma box_value (hb : 1 ≤ b) (hz : z ∈ box b y q c) : value b z ∈ Icc 1 ⌊y⌋₊ := by
  obtain ⟨hu, hn, _⟩ := (mem_box hb).mp hz
  exact mem_Icc.mpr ⟨by rw [value_eq]; nlinarith, hn⟩

lemma prime_value (hu : z.1.Prime) : z.1 < value b z ∧ 4 ≤ value b z := by
  rw [value_eq]
  constructor <;> nlinarith [hu.two_le]

lemma prime_coprime (hu : z.1.Prime) (hp : (value b z).Prime) : z.1.Coprime (value b z) :=
  (Nat.coprime_primes hu hp).mpr (prime_value hu).1.ne

lemma primes_mono (hb : 1 ≤ b) (hy : y ≤ X) : primes b y q c ⊆ primes b X q c := by
  refine filter_subset_filter _ ?_
  intro z hz
  obtain ⟨hu, hn, hc⟩ := (mem_box hb).mp hz
  exact (mem_box hb).mpr ⟨hu, hn.trans (Nat.floor_mono hy), hc⟩

lemma primeLog_mono (hb : 1 ≤ b) (q c : ℕ) : Monotone (fun y => primeLog b y q c) := by
  intro y X h
  exact sum_le_sum_of_subset_of_nonneg (primes_mono hb h) fun _ _ _ => vonMangoldt_nonneg

lemma primeLog_nonneg (b : ℕ) (y : ℝ) (q c : ℕ) : 0 ≤ primeLog b y q c :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

def slope (n : ℕ) (z : ℕ × ℤ) := ((z.1 : ZMod n)⁻¹ * (z.2.natAbs : ZMod n)).val

lemma slope_product [NeZero n] (hz : z.1.Coprime n) :
    (z.1 : ZMod n) * (slope n z : ZMod n) = z.2.natAbs := by
  rw [slope, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _
    ((ZMod.isUnit_iff_coprime _ _).mpr hz), one_mul]

lemma slope_root [NeZero n] (hz : z.1.Coprime n) (he : value b z = n) :
    (b : ZMod n) * (slope n z : ZMod n) ^ 2 = -1 := by
  have hv : (z.1 : ZMod n) ^ 2 + b * (z.2.natAbs : ZMod n) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, ← value_eq, he,
      ZMod.natCast_self]
  rw [← slope_product hz, mul_pow, mul_left_comm] at hv
  apply (((ZMod.isUnit_iff_coprime _ _).mpr hz).pow 2).mul_left_cancel
  rw [mul_neg, mul_one, eq_neg_iff_add_eq_zero, add_comm]
  exact hv

lemma slope_injective (hb : 1 ≤ b) (hn : 0 < n) {w : ℕ × ℤ}
    (hu : 1 ≤ z.1) (hu' : 1 ≤ w.1) (hz : z.1.Coprime n) (hw : w.1.Coprime n)
    (he : value b z = n) (he' : value b w = n) (hs : slope n z = slope n w)
    (hsign : 0 ≤ z.2 ↔ 0 ≤ w.2) : z = w := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hm : Nat.ModEq n (z.1 * w.2.natAbs) (w.1 * z.2.natAbs) := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul, ← slope_product hw,
      ← slope_product hz, hs, mul_left_comm]
  rw [value_eq] at he he'
  have cross {u v r s : ℕ} (hr : 1 ≤ r) (huv : u ^ 2 + b * v ^ 2 = n)
      (hrs : r ^ 2 + b * s ^ 2 = n) : u * s < n := by
    have hs' : s ^ 2 < n := by nlinarith [Nat.le_mul_of_pos_left (s ^ 2) hb]
    have hp : (u * s) ^ 2 < n ^ 2 := by
      rw [mul_pow, sq n]
      exact (Nat.mul_le_mul_right _ (show u ^ 2 ≤ n by omega)).trans_lt
        (Nat.mul_lt_mul_of_pos_left hs' hn)
    exact lt_of_not_ge fun h => hp.not_ge (Nat.pow_le_pow_left h 2)
  have hmul := hm.eq_of_lt_of_lt (cross hu' he he') (cross hu he' he)
  have hsq : z.1 ^ 2 * n = w.1 ^ 2 * n := by
    calc
      _ = z.1 ^ 2 * w.1 ^ 2 + b * (z.1 * w.2.natAbs) ^ 2 := by rw [← he']; ring
      _ = _ := by rw [hmul, ← he]; ring
  have hfst : z.1 = w.1 := by nlinarith [Nat.eq_of_mul_eq_mul_right hn hsq]
  rw [hfst] at hmul
  have := Nat.eq_of_mul_eq_mul_left hu' hmul
  exact Prod.ext hfst (by omega)

theorem fiber_bound (hb : 1 ≤ b) (hn : 0 < n) (S : Finset (ℕ × ℤ))
    (hs : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1.Coprime n ∧ value b z = n) :
    S.card ≤ 4 * n.divisors.card := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hroot (z : ℕ × ℤ) (hz : z ∈ S) := slope_root (hs z hz).2.1 (hs z hz).2.2
  have hunit (z : ℕ × ℤ) (hz : z ∈ S) : IsUnit ((slope n z : ℕ) : ZMod n) := by
    have hu : IsUnit ((b : ZMod n) * (slope n z : ZMod n) ^ 2) := by
      rw [hroot z hz]; exact isUnit_one.neg
    rw [sq, ← mul_assoc] at hu
    exact isUnit_of_mul_isUnit_right hu
  have bound (T : Finset (ℕ × ℤ)) (ht : T ⊆ S)
      (hsign : ∀ z ∈ T, ∀ w ∈ T, 0 ≤ z.2 ↔ 0 ≤ w.2) : T.card ≤ 2 * n.divisors.card := by
    refine unit_square_fiber T (slope n) hn ?_ (fun _ _ => ZMod.val_lt _) ?_ ?_
    · intro z hz w hw he
      obtain ⟨hu, hcop, hval⟩ := hs z (ht hz)
      obtain ⟨hu', hcop', hval'⟩ := hs w (ht hw)
      exact slope_injective hb hn hu hu' hcop hcop' hval hval' he (hsign z hz w hw)
    · exact fun z hz => (ZMod.isUnit_iff_coprime _ _).mp (hunit z (ht hz))
    · intro z hz w hw
      have hu : IsUnit ((b : ℕ) : ZMod n) := isUnit_of_mul_isUnit_left
        (show IsUnit ((b : ZMod n) * (slope n z : ZMod n) ^ 2) by
          rw [hroot z (ht hz)]; exact isUnit_one.neg)
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
      exact hu.mul_left_cancel ((hroot z (ht hz)).trans (hroot w (ht hw)).symm)
  rw [← card_filter_add_card_filter_not (s := S) (fun z => 0 ≤ z.2)]
  refine (add_le_add (bound _ (filter_subset _ _) ?_) (bound _ (filter_subset _ _) ?_)).trans
    (by omega)
  · exact fun _ hz _ hw => iff_of_true (mem_filter.mp hz).2 (mem_filter.mp hw).2
  · exact fun _ hz _ hw => iff_of_false (mem_filter.mp hz).2 (mem_filter.mp hw).2

lemma mass_values (hb : 1 ≤ b) {S : Finset (ℕ × ℤ)} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 ⌊X⌋₊) (hs : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1.Coprime (value b z) ∧ value b z ∈ T) :
    ∑ z ∈ S, vonMangoldt (value b z) ≤ T.card * (8 * Real.log X) := by
  have hmap : ∀ z ∈ S, value b z ∈ T := fun z hz => (hs z hz).2.2
  rw [← sum_fiberwise_of_maps_to hmap (fun z => vonMangoldt (value b z)), ← nsmul_eq_mul,
    ← sum_const]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hpos, hle⟩ := mem_Icc.mp (ht hn)
  let U := S.filter fun z => value b z = n
  have hu : U.card ≤ 4 * n.divisors.card := by
    refine fiber_bound hb hpos U fun z hz => ?_
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact ⟨(hs z hz).1, he ▸ (hs z hz).2.1, he⟩
  have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr hle).trans (Nat.floor_le
    ((Nat.floor_pos.mp (hpos.trans hle)).trans' zero_le_one))
  calc
    _ = ∑ _z ∈ U, vonMangoldt n := sum_congr rfl fun _ hz => congrArg _ (mem_filter.mp hz).2
    _ ≤ (4 * tau n) * vonMangoldt n := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by unfold tau; exact_mod_cast hu) vonMangoldt_nonneg
    _ ≤ 8 * Real.log X := by
      linarith only [tau_mangoldt_le n, Real.log_le_log (Nat.cast_pos.mpr hpos) hnX]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux
