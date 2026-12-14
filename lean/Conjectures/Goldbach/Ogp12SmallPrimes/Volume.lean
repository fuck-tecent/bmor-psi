import Conjectures.Goldbach.Ogp12SmallPrimes.Modes

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau sqrt_bounds)
open Gaussian (typeICode typeICode_eq interval_residue_bound typeIPrimes typeIPrimes_mem
  arcHeight arcHeight_bounds arcMass1 arcMass1_estimate unweightedIntegral)
noncomputable section

variable {β : ℕ}

def parityScale (β q : ℕ) : ℕ := if Odd β ∧ Odd q then 2 else 1

lemma parityScale_pos (β q : ℕ) : 1 ≤ parityScale β q := by unfold parityScale; split <;> decide

def typeIRow (β q v : ℕ) (H : ℝ) :=
  (Icc (-(⌊H⌋₊ : ℤ)) (⌊H⌋₊ : ℤ)).filter fun m =>
    Int.ModEq q m v ∧ (Odd β ∧ Odd q → (2 : ℤ) ∣ m)

lemma typeIRow_mem {q v : ℕ} {H : ℝ} (hH : 0 ≤ H) {m : ℤ} :
    m ∈ typeIRow β q v H ↔ (m.natAbs : ℝ) ≤ H ∧ Int.ModEq q m v ∧ (Odd β ∧ Odd q → (2 : ℤ) ∣ m) := by
  rw [typeIRow, mem_filter, mem_Icc, ← Nat.le_floor_iff hH]
  exact and_congr_left' (by omega)

theorem typeIRow_residue (β q v : ℕ) : ∃ b : ℕ, ∀ m : ℤ,
    (Int.ModEq q m v ∧ (Odd β ∧ Odd q → (2 : ℤ) ∣ m)) ↔ Int.ModEq (↑(parityScale β q * q)) m b := by
  by_cases ho : Odd β
  · simpa [ho, parityScale, Gaussian.parityScale] using Gaussian.typeIRow_residue q v
  · exact ⟨v, fun m => by simp [parityScale, ho]⟩

theorem typeIRow_bound {q : ℕ} (hq : 1 ≤ q) (v : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    |((typeIRow β q v H).card : ℝ) - 2 * H / (parityScale β q * (q : ℝ))| ≤ 2 := by
  obtain ⟨b, hb⟩ := typeIRow_residue β q v
  let d := parityScale β q * q
  have hd : 1 ≤ d := Nat.mul_pos (parityScale_pos β q) hq
  have hdr : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdr' : 0 < (d : ℝ) := by linarith
  have he : typeIRow β q v H = (Ioc (-(⌊H⌋₊ : ℤ) - 1) (⌊H⌋₊ : ℤ)).filter
      (fun m => Int.ModEq d m b) := by
    ext m
    rw [typeIRow, mem_filter, mem_filter, mem_Ioc, mem_Icc, hb]
    exact and_congr_left' (by omega)
  rw [he, ← Nat.cast_mul]
  refine (abs_sub_le _ _ _).trans ((add_le_add (interval_residue_bound hd _ _ b (by omega))
    (show |((↑(⌊H⌋₊ : ℤ) : ℝ) - ↑(-(⌊H⌋₊ : ℤ) - 1)) / d - 2 * H / d| ≤ 1 by
      rw [← sub_div, abs_div, abs_of_nonneg hdr'.le, div_le_iff₀ hdr', abs_le]
      push_cast
      constructor <;> linarith [Nat.floor_le hH, Nat.lt_floor_add_one H])).trans_eq (by norm_num))

def height (β : ℕ) (X : ℝ) (n : ℕ) := arcHeight X n / Real.sqrt β

lemma height_bounds (β : ℕ) (X : ℝ) (n : ℕ) :
    0 ≤ height β X n ∧ height β X n ≤ Real.sqrt X := by
  have ha := arcHeight_bounds X n
  refine ⟨div_nonneg ha.1 (Real.sqrt_nonneg _), ?_⟩
  rcases eq_or_ne β 0 with rfl | hb
  · simp [height]
  exact (div_le_self ha.1 (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hb)))).trans ha.2

def typeILine (β : ℕ) (X : ℝ) (q v n : ℕ) := (typeIRow β q v (height β X n)).filter fun m =>
  n.Coprime m.natAbs

theorem typeILine_bound {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (v : ℕ)
    {n : ℕ} (hp : n.Prime) (hn : X ^ (3 / 8 : ℝ) < (n : ℝ)) :
    |((typeILine β X q v n).card : ℝ) - 2 * height β X n / (parityScale β q * (q : ℝ))| ≤
      6 * X ^ (1 / 8 : ℝ) := by
  let S := typeIRow β q v (height β X n)
  let T := typeILine β X q v n
  let M := ⌊X ^ (1 / 8 : ℝ)⌋₊
  let U := Icc (-(M : ℤ)) (M : ℤ)
  have hx0 : 0 < X := by linarith
  have hr := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hsub : S \ T ⊆ U.image (fun m => (n : ℤ) * m) := by
    intro m hm
    obtain ⟨hm, hnot⟩ := mem_sdiff.mp hm
    have hd : n ∣ m.natAbs := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hm, hp.coprime_iff_not_dvd.mpr h⟩)
    have hbound := ((typeIRow_mem (height_bounds β X n).1).mp hm).1.trans (height_bounds β X n).2
    obtain ⟨k, rfl⟩ := Int.natCast_dvd.mpr hd
    refine mem_image.mpr ⟨k, mem_Icc.mpr ?_, rfl⟩
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hbound
    have hless : (k.natAbs : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < n)
      refine hbound.trans ?_
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 3 / 8 + 1 / 8 by norm_num, Real.rpow_add hx0]
      gcongr
    have : k.natAbs ≤ M := Nat.le_floor hless
    omega
  have hcard : ((S \ T).card : ℝ) ≤ 2 * X ^ (1 / 8 : ℝ) + 1 := by
    refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans ?_
    have he : U.card = 2 * M + 1 := by rw [Int.card_Icc]; omega
    rw [he]; push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  have hd : |(T.card : ℝ) - S.card| = ((S \ T).card : ℝ) := by
    have ht : T ⊆ S := filter_subset _ _
    rw [abs_sub_comm, card_sdiff_of_subset ht, Nat.cast_sub (card_le_card ht), abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card ht)))]
  refine (abs_sub_le _ (S.card : ℝ) _).trans ((add_le_add (hd.le.trans hcard)
    (typeIRow_bound (β := β) hq v (height_bounds β X n).1)).trans ?_)
  linarith

lemma odd_value_iff {n : ℕ} (hn : Odd n) (m : ℤ) :
    Odd (value β (n, m)) ↔ (Odd β → (2 : ℤ) ∣ m) := by
  rw [value_eq, Nat.odd_iff, Nat.add_mod, Nat.pow_mod n, Nat.odd_iff.mp hn, Nat.mul_mod,
    Nat.pow_mod m.natAbs, Nat.odd_iff, show (2 : ℤ) = ↑(2 : ℕ) by norm_num,
    Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero]
  have hm := Nat.mod_lt m.natAbs (by decide : 0 < 2)
  have hb := Nat.mod_lt β (by decide : 0 < 2)
  interval_cases m.natAbs % 2 <;> interval_cases β % 2 <;> decide

variable [NeZero β]

lemma value_le_iff {X : ℝ} (hx : 0 ≤ X) (n : ℕ) (m : ℤ) :
    value β (n, m) ≤ ⌊X⌋₊ ↔ (n : ℝ) ≤ Real.sqrt X ∧ (m.natAbs : ℝ) ≤ height β X n := by
  have hb : (0 : ℝ) < β := Nat.cast_pos.mpr (NeZero.pos _)
  rw [value_eq, Nat.le_floor_iff hx, Real.le_sqrt (by positivity) hx, height,
    le_div_iff₀ (Real.sqrt_pos.mpr hb)]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
  have he (hn : (n : ℝ) ^ 2 ≤ X) : (m.natAbs : ℝ) * Real.sqrt β ≤ arcHeight X n ↔
      (n : ℝ) ^ 2 + β * (m.natAbs : ℝ) ^ 2 ≤ X := by
    rw [arcHeight, Real.le_sqrt (by positivity) (sub_nonneg.mpr hn), mul_pow, Real.sq_sqrt hb.le]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hn := le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (β : ℝ) * (m.natAbs : ℝ) ^ 2)) h
    exact ⟨hn, (he hn).mpr h⟩
  · exact fun h => (he h.1).mp h.2

lemma primitiveCode {X : ℝ} {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ))
    {z : ℕ × ℤ} (hz : z ∈ primitive β X q c) : typeICode q z ∈ conic β q c := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨hz, _, _⟩ := mem_filter.mp hz
  obtain ⟨hz, hp, hn⟩ := mem_filter.mp hz
  have hlt : q < z.1 := Nat.cast_lt.mp (hq'.trans_lt hn)
  have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hq hd))
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    mem_range.mpr (ZMod.val_lt _)⟩, ?_, (typeICode_value β z).trans ((mem_box (NeZero.pos β)).mp hz).2.2⟩
  exact (Nat.mod_modEq z.1 q).gcd_eq.trans hcop

theorem primitiveCode_iff {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) {r : ℕ × ℕ} (hr : r ∈ conic β q c)
    (n : ℕ) (m : ℤ) :
    (n, m) ∈ primitive β X q c ∧ typeICode q (n, m) = r ↔
      n ∈ typeIPrimes X (Real.sqrt X) q r.1 ∧ m ∈ typeILine β X q r.2 n := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨hr, _, hrc⟩ := mem_filter.mp hr
  have hv := mem_range.mp (mem_product.mp hr).2
  have hodd (hp : n.Prime) (hn : X ^ (3 / 8 : ℝ) < (n : ℝ)) : Odd n :=
    hp.odd_of_ne_two (by rintro rfl; norm_num at hn; linarith)
  rw [typeIPrimes_mem (Real.sqrt_nonneg _), typeILine, mem_filter,
    typeIRow_mem (height_bounds β X n).1]
  constructor
  · rintro ⟨hz, he⟩
    obtain ⟨hz, hcop, ho⟩ := mem_filter.mp hz
    obtain ⟨hz, hp, hn⟩ := mem_filter.mp hz
    obtain ⟨h1, h2⟩ := (typeICode_eq hv).mp he
    obtain ⟨hn', hm⟩ := (value_le_iff hx n m).mp ((mem_box (NeZero.pos β)).mp hz).2.1
    exact ⟨⟨hn', h1, hp, hn⟩, ⟨hm, h2, fun h => (odd_value_iff (hodd hp hn) m).mp ho h.1⟩, hcop⟩
  · rintro ⟨⟨hn', h1, hp, hn⟩, ⟨hm, h2, heven⟩, hcop⟩
    have he : typeICode q (n, m) = r := (typeICode_eq hv).mpr ⟨h1, h2⟩
    have hmod : Nat.ModEq q (value β (n, m)) c := by
      unfold Nat.ModEq
      rw [← typeICode_value, he, hrc]
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_box (NeZero.pos β)).mpr ⟨hp.pos,
      (value_le_iff hx n m).mpr ⟨hn', hm⟩, hmod⟩, hp, hn⟩, hcop, ?_⟩, he⟩
    by_cases hqodd : Odd q
    · exact (odd_value_iff (hodd hp hn) m).mpr (fun h => heven ⟨h, hqodd⟩)
    · have hcop' : (value β (n, m)).Coprime q := hmod.gcd_eq.trans hc
      exact Nat.coprime_two_right.mp (hcop'.of_dvd_right (by rw [Nat.odd_iff] at hqodd; omega))

def rowScale (β q : ℕ) : ℝ := 2 / (parityScale β q * (q : ℝ))

def lineMass (β : ℕ) (X : ℝ) (q : ℕ) (r : ℕ × ℕ) : ℝ :=
  ∑ n ∈ typeIPrimes X (Real.sqrt X) q r.1, ((typeILine β X q r.2 n).card : ℝ)

theorem axisSum_fibers {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hc : c.Coprime q) :
    axisSum β X q c = ∑ r ∈ conic β q c, lineMass β X q r := by
  rw [axisSum, ← sum_fiberwise_of_maps_to (fun _ hz => primitiveCode hq hq' hz)]
  refine sum_congr rfl fun r hr => ?_
  have he (z : ℕ × ℤ) := primitiveCode_iff hx hx' hq hc hr z.1 z.2
  rw [lineMass, ← sum_fiberwise_of_maps_to (fun z hz => ((he z).mp (mem_filter.mp hz)).1)]
  refine sum_congr rfl fun n hn => ?_
  rw [show ((typeILine β X q r.2 n).card : ℝ) = ∑ _m ∈ typeILine β X q r.2 n, (1 : ℝ) by simp]
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨mem_filter.mpr ((he (n, m)).mpr ⟨hn, hm⟩), rfl⟩
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [← h]; exact ((he z).mp (mem_filter.mp hz)).2
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

omit [NeZero β] in
lemma lineMass_error {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {q : ℕ} (hq : 1 ≤ q)
    (hqX : (q : ℝ) ≤ X ^ (1 / 4 : ℝ)) (r : ℕ × ℕ) :
    |lineMass β X q r - rowScale β q * (arcMass1 X q r.1 / Real.sqrt β)| ≤
      12 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / q := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S := typeIPrimes X (Real.sqrt X) q r.1
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
    have hs : S ⊆ range (⌊Real.sqrt X⌋₊ + 1) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [(sqrt_bounds hx).1, Nat.floor_le (Real.sqrt_nonneg X)]
  rw [lineMass, arcMass1, sum_div, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ S, (6 * X ^ (1 / 8 : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨_, _, hp, hcut⟩ := (typeIPrimes_mem (Real.sqrt_nonneg _)).mp hn
      rw [rowScale, div_mul_eq_mul_div]
      exact typeILine_bound (β := β) hx1 hq r.2 hp hcut
    _ ≤ 2 * Real.sqrt X * (6 * X ^ (1 / 8 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ hqr, Real.sqrt_eq_rpow]
      have he : X ^ (7 / 8 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      rw [he]
      have hm := mul_le_mul (one_le_pow₀ hl (n := 2)) hqX hqr.le (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hm (by positivity :
        0 ≤ 12 * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ))]

def normalizer (β q : ℕ) : ℝ := parityScale β q * psi β q * q / q.totient

def volumeTerm (β : ℕ) (X : ℝ) (q c : ℕ) :=
  ∑ _r ∈ conic β q c, rowScale β q * (unweightedIntegral X / 2 / q.totient / Real.sqrt β)

omit [NeZero β] in
lemma normalization (β : ℕ) {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) (X : ℝ) :
    model β X q c = volumeTerm β X q c * normalizer β q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hp : 0 < (parityScale β q : ℝ) := Nat.cast_pos.mpr (parityScale_pos _ _)
  rw [model, scale, density, ite_eq_left hc, volumeTerm, sum_const, nsmul_eq_mul, rowScale, normalizer]
  field_simp

omit [NeZero β] in
theorem axis_discrepancy : ∃ B : ℝ, 0 < B ∧ ∀ {β : ℕ} [NeZero β] {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    2 ≤ X ^ (3 / 8 : ℝ) → ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (1 / 4 : ℝ) → c.Coprime q →
    |axisSum β X q c - volumeTerm β X q c| ≤
      B * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) * tau q := by
  obtain ⟨A1, hA1, ha⟩ := arcMass1_estimate
  refine ⟨2 * (12 + 2 * A1), by positivity, ?_⟩
  intro β inst X hx hl hx' q c hq hqX hc
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8))
  have hqX'' := hqX.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hrow : 0 ≤ rowScale β q ∧ rowScale β q ≤ 2 / q := by
    rw [rowScale]
    refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) hqr ?_⟩
    exact le_mul_of_one_le_left hqr.le (Nat.one_le_cast.mpr (parityScale_pos β q))
  let E := (12 + 2 * A1) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / q
  have hone (r : ℕ × ℕ) (hr : r ∈ conic β q c) :
      |lineMass β X q r - rowScale β q * (unweightedIntegral X / 2 / q.totient / Real.sqrt β)| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale β q * (arcMass1 X q r.1 / Real.sqrt β)) _).trans
      ((add_le_add (lineMass_error (β := β) hx hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A1 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul hrow.2 ((div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr
        (Nat.one_le_cast.mpr (NeZero.pos β)))).trans (ha hx hl hqX'' (mem_range.mp (mem_product.mp hr).1) hu))
        (by positivity) (by positivity)
    · unfold E; ring
  have hs : |axisSum β X q c - ∑ _r ∈ conic β q c,
      rowScale β q * (unweightedIntegral X / 2 / q.totient / Real.sqrt β)| ≤ q * (2 * tau q) * E := by
    rw [axisSum_fibers hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_bound β c hq
  refine hs.trans_eq ?_
  unfold E; field_simp

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
