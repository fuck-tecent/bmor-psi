import Conjectures.Goldbach.Ogp12ErdosDistinct.Moments

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter ArithmeticFunction
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers
noncomputable section

def powers (N : ℕ) := (Icc 1 N).filter fun n => IsPrimePow n ∧ ¬ n.Prime

lemma powers_le {N : ℕ} {Y X : ℝ} (hn : 2 ≤ N) (hY : (N : ℝ) ≤ Y) (hX : Y ≤ X) :
    ((powers N).card : ℝ) ≤ Real.sqrt Y * (2 * Real.log X) := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hs : (Nat.sqrt N : ℝ) ≤ Real.sqrt Y := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    exact le_trans (by exact_mod_cast (by simpa only [sq] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)) hY
  have hl : (Nat.log 2 N : ℝ) ≤ 2 * Real.log X := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ X := le_trans
      (by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)) (hY.trans hX)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  refine le_trans (b := (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ)) ?_ (by gcongr)
  unfold powers
  exact_mod_cast proper_prime_power_card_le N hn

lemma support_mass (S : Finset (ℕ × ℤ)) :
    ∑ z ∈ S, weight z = ∑ z ∈ S with weight z ≠ 0, weight z := by
  symm
  exact sum_subset (filter_subset _ _) fun z hz he => by simpa [hz] using he

lemma powers_of_weight {z : ℕ × ℤ} (hz : weight z ≠ 0) :
    IsPrimePow z.1 ∧ IsPrimePow (normSq z) := by
  by_cases hp : z.1.Prime
  · rw [weight, ite_eq_left hp] at hz
    exact ⟨hp.isPrimePow, vonMangoldt_ne_zero_iff.mp hz⟩
  · exact (hz (ite_eq_right hp)).elim

lemma sqrt_bounds {X : ℝ} (hx : 4 ≤ X) : 2 ≤ Real.sqrt X ∧ Real.sqrt X ≤ X := by
  constructor
  · exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  · nlinarith [Real.sq_sqrt (show 0 ≤ X by linarith)]

lemma axis_le {X : ℝ} (hx : 4 ≤ X) {z : ℕ × ℤ} {q c : ℕ} (hz : z ∈ pairs X q c) :
    z.1 ≤ ⌊Real.sqrt X⌋₊ ∧ z.2.natAbs ≤ ⌊Real.sqrt X⌋₊ := by
  have hn := (mem_pairs.mp hz).2.1
  rw [normSq_eq] at hn
  have hb (n : ℕ) (he : n ^ 2 ≤ ⌊X⌋₊) : n ≤ ⌊Real.sqrt X⌋₊ := by
    apply Nat.le_floor
    rw [Real.le_sqrt (by positivity) (by linarith), ← Nat.cast_pow]
    exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith))
  exact ⟨hb _ (by omega), hb _ (by omega)⟩

theorem nonunit_mass {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {q c : ℕ}
    (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ Real.sqrt X) (hc : ¬ c.Coprime q) :
    mass X q c ≤ 24 * Real.log X ^ 3 * Real.sqrt X := by
  let T := Icc 1 q ∪ powers ⌊X⌋₊
  have hq' := Nat.le_floor (hqx.trans (sqrt_bounds hx).2)
  have hT : T ⊆ Icc 1 ⌊X⌋₊ := union_subset (Icc_subset_Icc le_rfl hq') (filter_subset _ _)
  have hm : ∀ z ∈ (pairs X q c).filter (fun z => weight z ≠ 0), normSq z ∈ T := by
    intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp hz
    have hn := norm_mem hz
    by_cases hp : (normSq z).Prime
    · have hd : normSq z ∣ q := by
        by_contra h
        have hh := hp.coprime_iff_not_dvd.mpr h
        have he : Nat.ModEq q (normSq z) c := (mem_pairs.mp hz).2.2
        exact hc (show c.gcd q = 1 by rw [← he.gcd_eq]; exact hh)
      exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, Nat.le_of_dvd hq hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, (powers_of_weight hw).2, hp⟩)
  have ht : (T.card : ℝ) ≤ 3 * Real.sqrt X * Real.log X := by
    have hp := powers_le (N := ⌊X⌋₊) (Nat.le_floor (by push_cast; linarith))
      (Nat.floor_le (by linarith : 0 ≤ X)) le_rfl
    refine (Nat.cast_le.mpr (card_union_le (Icc 1 q) (powers ⌊X⌋₊))).trans ?_
    rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel]
    nlinarith [Real.sqrt_nonneg X]
  rw [mass, support_mass]
  refine (mass_on_norms (by linarith) hl hT hm).trans ?_
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 8 * Real.log X ^ 2)).trans_eq (by ring)

def retained (X : ℝ) (q c : ℕ) := (pairs X q c).filter fun z =>
  z.1.Prime ∧ X ^ (3 / 8 : ℝ) < (z.1 : ℝ)

def trimmed (X : ℝ) (q c : ℕ) := ∑ z ∈ retained X q c, weight z

lemma retained_subset (X : ℝ) (q c : ℕ) : retained X q c ⊆ pairs X q c := filter_subset _ _

lemma trim_card {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    (((pairs X q c \ retained X q c).filter (fun z => weight z ≠ 0)).card : ℝ) ≤
      9 * Real.log X * X ^ (7 / 8 : ℝ) := by
  let R := ⌊Real.sqrt X⌋₊
  let U := Icc 1 ⌊X ^ (3 / 8 : ℝ)⌋₊ ∪ powers R
  let V := Icc (-(R : ℤ)) (R : ℤ)
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hr := (sqrt_bounds hx).1
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hr)
  have hR' : (R : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
  have hs : ((pairs X q c \ retained X q c).filter (fun z => weight z ≠ 0)) ⊆ U ×ˢ V := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    obtain ⟨hz, he⟩ := mem_sdiff.mp hz
    obtain ⟨hu, hv⟩ := axis_le hx hz
    change z.2.natAbs ≤ R at hv
    refine mem_product.mpr ⟨?_, mem_Icc.mpr (by omega)⟩
    by_cases hp : z.1.Prime
    · have hle : (z.1 : ℝ) ≤ X ^ (3 / 8 : ℝ) :=
        le_of_not_gt fun h => he (mem_filter.mpr ⟨hz, hp, h⟩)
      exact mem_union_left _ (mem_Icc.mpr ⟨(mem_pairs.mp hz).1, Nat.le_floor hle⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(mem_pairs.mp hz).1, hu⟩, (powers_of_weight hn).1, hp⟩)
  have hV : (V.card : ℝ) ≤ 3 * Real.sqrt X := by
    have he : V.card = 2 * R + 1 := by unfold V; rw [Int.card_Icc]; omega
    rw [he]; push_cast; linarith
  have hU : (U.card : ℝ) ≤ 3 * Real.log X * X ^ (3 / 8 : ℝ) := by
    have hp := powers_le hR hR' (sqrt_bounds hx).2
    have hsqr : Real.sqrt (Real.sqrt X) ≤ X ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hb := hp.trans (mul_le_mul_of_nonneg_right hsqr (by positivity))
    have hw : 0 < X ^ (3 / 8 : ℝ) := by positivity
    refine (Nat.cast_le.mpr (card_union_le (Icc 1 ⌊X ^ (3 / 8 : ℝ)⌋₊) (powers R))).trans ?_
    rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel]
    nlinarith only [hb, Nat.floor_le hw.le, mul_nonneg (sub_nonneg.mpr hl) hw.le]
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product, Nat.cast_mul]
  refine (mul_le_mul hU hV (by positivity) (by positivity)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, show (7 / 8 : ℝ) = 3 / 8 + 1 / 2 by norm_num, Real.rpow_add hx0]
  ring

theorem trim_error {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |mass X q c - trimmed X q c| ≤ 9 * Real.log X ^ 3 * X ^ (7 / 8 : ℝ) := by
  rw [mass, trimmed, ← sum_sdiff_eq_sub (retained_subset X q c),
    abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg z), support_mass]
  refine (sum_le_card_nsmul _ _ (Real.log X ^ 2) fun z hz => weight_le (by linarith : 1 ≤ X) hl
    (mem_sdiff.mp (mem_filter.mp hz).1).1).trans ?_
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (trim_card hx hl q c) (sq_nonneg _)).trans_eq (by ring)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
