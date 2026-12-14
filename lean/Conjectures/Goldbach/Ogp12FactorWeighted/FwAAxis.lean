import Conjectures.Goldbach.Ogp12FactorWeighted.FwAArc
import Conjectures.Goldbach.Ogp12FiWeighted.TypeIAxis

/- Adapted from TypeIRows and TypeIAxis in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def fwAxisSum (X : ℝ) (q c : ℕ) := ∑ z ∈ fwPrimitivePairs X q c, Real.log z.1

lemma fwPrimitiveCode {X : ℝ} {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (7 / 16 : ℝ))
    {z : ℕ × ℤ} (hz : z ∈ fwPrimitivePairs X q c) : typeICode q z ∈ typeIConic q c := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨hz, _, _⟩ := mem_filter.mp hz
  obtain ⟨hz, hp, hn⟩ := mem_filter.mp hz
  have hlt : q < z.1 := Nat.cast_lt.mp (hq'.trans_lt hn)
  have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hq hd))
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    mem_range.mpr (ZMod.val_lt _)⟩, ?_, (typeICode_norm z).trans (mem_pairs.mp hz).2.2⟩
  exact (Nat.mod_modEq z.1 q).gcd_eq.trans hcop

theorem fwPrimitiveCode_iff {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (7 / 16 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) {r : ℕ × ℕ} (hr : r ∈ typeIConic q c)
    (n : ℕ) (m : ℤ) :
    (n, m) ∈ fwPrimitivePairs X q c ∧ typeICode q (n, m) = r ↔
      n ∈ fwPrimes X (Real.sqrt X) q r.1 ∧ m ∈ typeILine X q r.2 n := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨hr, _, hrc⟩ := mem_filter.mp hr
  have hv := mem_range.mp (mem_product.mp hr).2
  have hodd (hp : n.Prime) (hn : X ^ (7 / 16 : ℝ) < (n : ℝ)) : Odd n :=
    hp.odd_of_ne_two (by rintro rfl; norm_num at hn; linarith)
  rw [fwPrimes_mem (Real.sqrt_nonneg _), typeILine, mem_filter,
    typeIRow_mem (arcHeight_bounds X n).1]
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨hz, hcop, ho⟩ := mem_filter.mp hz
    obtain ⟨hz, hp, hn⟩ := mem_filter.mp hz
    obtain ⟨h1, h2⟩ := (typeICode_eq hv).mp he
    obtain ⟨hn', hm⟩ := (normSq_le_iff hx n m).mp (mem_pairs.mp hz).2.1
    exact ⟨⟨hn', h1, hp, hn⟩, ⟨hm, h2, fun _ => (odd_norm_iff (hodd hp hn) m).mp ho⟩, hcop⟩
  · rintro ⟨⟨hn', h1, hp, hn⟩, ⟨hm, h2, heven⟩, hcop⟩
    have he : typeICode q (n, m) = r := (typeICode_eq hv).mpr ⟨h1, h2⟩
    have hmod : Nat.ModEq q (normSq (n, m)) c := by
      unfold Nat.ModEq
      rw [← typeICode_norm, he, hrc]
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_pairs.mpr ⟨hp.pos,
      (normSq_le_iff hx n m).mpr ⟨hn', hm⟩, hmod⟩, hp, hn⟩, hcop, ?_⟩, he⟩
    by_cases hqodd : Odd q
    · exact (odd_norm_iff (hodd hp hn) m).mpr (heven hqodd)
    · have hcop' : (normSq (n, m)).Coprime q := hmod.gcd_eq.trans hc
      exact Nat.coprime_two_right.mp (hcop'.of_dvd_right (by rw [Nat.odd_iff] at hqodd; omega))

theorem fwAxisSum_fibers {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (7 / 16 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (7 / 16 : ℝ)) (hc : c.Coprime q) :
    fwAxisSum X q c = ∑ r ∈ typeIConic q c, ∑ n ∈ fwPrimes X (Real.sqrt X) q r.1,
      Real.log n * ((typeILine X q r.2 n).card : ℝ) := by
  rw [fwAxisSum, ← sum_fiberwise_of_maps_to (fun _ hz => fwPrimitiveCode hq hq' hz)]
  refine sum_congr rfl fun r hr => ?_
  have he (z : ℕ × ℤ) := fwPrimitiveCode_iff hx hx' hq hc hr z.1 z.2
  rw [← sum_fiberwise_of_maps_to (fun z hz => ((he z).mp (mem_filter.mp hz)).1)]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨mem_filter.mpr ((he (n, m)).mpr ⟨hn, hm⟩), rfl⟩
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [← h]; exact ((he z).mp (mem_filter.mp hz)).2
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

def fwLineMass (X : ℝ) (q : ℕ) (r : ℕ × ℕ) :=
  ∑ n ∈ fwPrimes X (Real.sqrt X) q r.1, Real.log n * ((typeILine X q r.2 n).card : ℝ)

lemma fwLineMass_error {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {q : ℕ} (hq : 1 ≤ q)
    (hqX : (q : ℝ) ≤ X ^ (5 / 32 : ℝ)) (r : ℕ × ℕ) :
    |fwLineMass X q r - rowScale q * fwArcMass X q r.1| ≤
      12 * Real.log X ^ 2 * X ^ (15 / 16 : ℝ) / (q : ℝ) ^ 2 := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S := fwPrimes X (Real.sqrt X) q r.1
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
    have hs : S ⊆ range (⌊Real.sqrt X⌋₊ + 1) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [(sqrt_bounds hx).1, Nat.floor_le (Real.sqrt_nonneg X)]
  rw [fwLineMass, fwArcMass, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ S, Real.log X * (6 * X ^ (1 / 8 : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨hn, _, hp, hcut⟩ := (fwPrimes_mem (Real.sqrt_nonneg _)).mp hn
      rw [mul_left_comm (rowScale q), ← mul_sub, abs_mul, abs_of_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)), rowScale, div_mul_eq_mul_div]
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (hn.trans (sqrt_bounds hx).2))
        (typeILine_bound hx1 hq r.2 hp ((Real.rpow_le_rpow_of_exponent_le hx1
          (by norm_num : (3 / 8 : ℝ) ≤ 7 / 16)).trans_lt hcut)) (abs_nonneg _) hL.le
    _ ≤ 2 * Real.sqrt X * (Real.log X * (6 * X ^ (1 / 8 : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ (sq_pos_of_pos hqr), Real.sqrt_eq_rpow]
      have hqq : (q : ℝ) ^ 2 ≤ X ^ (5 / 16 : ℝ) := by
        refine (pow_le_pow_left₀ hqr.le hqX 2).trans_eq ?_
        rw [← Real.rpow_mul_natCast hx0.le]
        norm_num
      have he : X ^ (15 / 16 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (5 / 16 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      rw [he]
      have hm := mul_le_mul (show Real.log X ≤ Real.log X ^ 2 by nlinarith) hqq (sq_nonneg _) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hm (by positivity :
        0 ≤ 12 * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ))]

theorem fw_axis_discrepancy : ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    2 ≤ X ^ (7 / 16 : ℝ) → ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (5 / 32 : ℝ) → c.Coprime q →
    |fwAxisSum X q c * normalizer q - mainTerm X q c| ≤
      B * Real.log X ^ 2 * X ^ (15 / 16 : ℝ) * (tau q ^ 3 / q) := by
  obtain ⟨A, hA, ha⟩ := fwArcMass_estimate
  have hp := psi_one.1
  refine ⟨(12 + 2 * A) * (2 * psi 1), by positivity, ?_⟩
  intro X hx hl hx' q c hq hqX hc
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (5 / 32 : ℝ) ≤ 7 / 16))
  have hrow : 0 ≤ rowScale q ∧ rowScale q ≤ 2 / q := by
    rw [rowScale]
    refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) hqr ?_⟩
    exact le_mul_of_one_le_left hqr.le (Nat.one_le_cast.mpr (parityScale_pos q))
  let E := (12 + 2 * A) * Real.log X ^ 2 * X ^ (15 / 16 : ℝ) / (q : ℝ) ^ 2
  have hone (r : ℕ × ℕ) (hr : r ∈ typeIConic q c) :
      |fwLineMass X q r - rowScale q * (Real.pi / 4 * X / q.totient)| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale q * fwArcMass X q r.1) _).trans
      ((add_le_add (fwLineMass_error hx hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A * Real.log X ^ 2 * (X ^ (15 / 16 : ℝ) / q)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      exact mul_le_mul hrow.2 (ha hx hl hqX (mem_range.mp (mem_product.mp hr).1) hu)
        (abs_nonneg _) (by positivity)
    · unfold E; ring
  have hs : |fwAxisSum X q c - ∑ _r ∈ typeIConic q c,
      rowScale q * (Real.pi / 4 * X / q.totient)| ≤ tau q * q * E := by
    rw [fwAxisSum_fibers hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_le hq hc
  rw [axis_normalization hq hc, ← sub_mul, abs_mul, abs_of_nonneg (normalizer_bounds hq).1]
  refine (mul_le_mul hs (normalizer_bounds hq).2 (normalizer_bounds hq).1
    ((abs_nonneg _).trans hs)).trans_eq ?_
  unfold E; field_simp

theorem fw_axis_saving {θ : ℝ} (hθ : 1/8 ≤ θ) (hθ' : θ < 3 / 22) :
    UnitEstimate θ (fun X q c => fwAxisSum X q c * normalizer q - mainTerm X q c) := by
  obtain ⟨B, hB, hb⟩ := fw_axis_discrepancy
  intro j
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 4, log_large 1, hlarge,
    power_saving (by linarith : (15 / 16 : ℝ) < 1) (B * 2 ^ 8) 10 j] with X hx hl hx' he
  intro c
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  let N := ⌊X ^ θ⌋₊
  obtain ⟨hN, hNX⟩ := modulus_range hx1 (show 0 ≤ θ by linarith) (by linarith)
  have hmass : ∑ q ∈ unitModuli X θ c, tau q ^ 3 / q ≤ (2 * Real.log X) ^ 8 := by
    refine (sum_le_sum_of_subset_of_nonneg (show unitModuli X θ c ⊆ Icc 1 N from filter_subset _ _)
      (fun _ _ _ => by unfold tau; positivity)).trans ((harmonic_majorant hN 3).trans ?_)
    have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hlog := Real.log_nonneg hn
    have he' : Real.log N ≤ Real.log X := Real.log_le_log (zero_lt_one.trans_le hn) hNX
    exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmass (by positivity :
    0 ≤ B * Real.log X ^ 2 * X ^ (15 / 16 : ℝ))).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq, hc⟩ := mem_filter.mp hq
    obtain ⟨hq, hqX⟩ := (mem_moduli hx1).mp hq
    exact hb hx hl hx' hq (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc
  · exact le_trans (le_of_eq (by ring)) he

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
