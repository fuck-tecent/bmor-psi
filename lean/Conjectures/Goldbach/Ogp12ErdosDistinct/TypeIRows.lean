import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIAxisIntegral

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def parityScale (q : ℕ) : ℕ := if Odd q then 2 else 1

lemma parityScale_pos (q : ℕ) : 1 ≤ parityScale q := by unfold parityScale; split <;> decide

def typeIRow (q v : ℕ) (H : ℝ) :=
  (Icc (-(⌊H⌋₊ : ℤ)) (⌊H⌋₊ : ℤ)).filter fun m =>
    Int.ModEq q m v ∧ (Odd q → (2 : ℤ) ∣ m)

lemma typeIRow_mem {q v : ℕ} {H : ℝ} (hH : 0 ≤ H) {m : ℤ} :
    m ∈ typeIRow q v H ↔ (m.natAbs : ℝ) ≤ H ∧ Int.ModEq q m v ∧ (Odd q → (2 : ℤ) ∣ m) := by
  rw [typeIRow, mem_filter, mem_Icc, ← Nat.le_floor_iff hH]
  exact and_congr_left' (by omega)

theorem typeIRow_residue (q v : ℕ) : ∃ b : ℕ, ∀ m : ℤ,
    (Int.ModEq q m v ∧ (Odd q → (2 : ℤ) ∣ m)) ↔ Int.ModEq (↑(parityScale q * q)) m b := by
  by_cases ho : Odd q
  · let b := Nat.chineseRemainder (Nat.coprime_two_left.mpr ho) 0 v
    have hb : Int.ModEq q b.val v := Int.natCast_modEq_iff.mpr b.property.2
    have h2 : Int.ModEq 2 b.val 0 := by exact_mod_cast Int.natCast_modEq_iff.mpr b.property.1
    refine ⟨b, fun m => ?_⟩
    rw [parityScale, ite_eq_left ho, Nat.cast_mul, Nat.cast_ofNat,
      ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using Nat.coprime_two_left.mpr ho)]
    exact ⟨fun h => ⟨(Int.modEq_zero_iff_dvd.mpr (h.2 ho)).trans h2.symm, h.1.trans hb.symm⟩,
      fun h => ⟨h.2.trans hb, fun _ => Int.modEq_zero_iff_dvd.mp (h.1.trans h2)⟩⟩
  · exact ⟨v, fun m => by simp [parityScale, ho]⟩

lemma interval_residue_bound {d : ℕ} (hd : 1 ≤ d) (a b v : ℤ) (hab : a ≤ b) :
    |(((Ioc a b).filter fun m => Int.ModEq d m v).card : ℝ) - ((b : ℝ) - a) / d| ≤ 1 := by
  let lo := ((a : ℚ) - v) / d
  let hi := ((b : ℚ) - v) / d
  have hle : lo ≤ hi := by unfold lo hi; gcongr
  have hc := Int.Ioc_filter_modEq_card a b (Int.natCast_pos.mpr hd) v
  change ((_:ℕ):ℤ) = max (⌊hi⌋ - ⌊lo⌋) 0 at hc
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hle))] at hc
  have hh : (((Ioc a b).filter fun m => Int.ModEq d m v).card : ℚ) =
      (⌊hi⌋ : ℚ) - (⌊lo⌋ : ℚ) := by exact_mod_cast hc
  have hb : |(((Ioc a b).filter fun m => Int.ModEq d m v).card : ℚ) - ((b : ℚ) - a) / d| ≤ 1 := by
    rw [hh, show ((b : ℚ) - a) / d = hi - lo by unfold hi lo; ring, abs_le]
    constructor <;> linarith only [Int.floor_le lo, Int.floor_le hi,
      Int.lt_floor_add_one lo, Int.lt_floor_add_one hi]
  exact_mod_cast hb

theorem typeIRow_bound {q : ℕ} (hq : 1 ≤ q) (v : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    |((typeIRow q v H).card : ℝ) - 2 * H / (parityScale q * (q : ℝ))| ≤ 2 := by
  obtain ⟨b, hb⟩ := typeIRow_residue q v
  let d := parityScale q * q
  have hd : 1 ≤ d := Nat.mul_pos (parityScale_pos q) hq
  have hdr : 1 ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hdr' : 0 < (d : ℝ) := by linarith
  have he : typeIRow q v H = (Ioc (-(⌊H⌋₊ : ℤ) - 1) (⌊H⌋₊ : ℤ)).filter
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

def typeILine (X : ℝ) (q v n : ℕ) := (typeIRow q v (arcHeight X n)).filter fun m =>
  n.Coprime m.natAbs

theorem typeILine_bound {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (v : ℕ)
    {n : ℕ} (hp : n.Prime) (hn : X ^ (3 / 8 : ℝ) < (n : ℝ)) :
    |((typeILine X q v n).card : ℝ) - 2 * arcHeight X n / (parityScale q * (q : ℝ))| ≤
      6 * X ^ (1 / 8 : ℝ) := by
  let S := typeIRow q v (arcHeight X n)
  let T := typeILine X q v n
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
    have hbound := ((typeIRow_mem (arcHeight_bounds X n).1).mp hm).1.trans (arcHeight_bounds X n).2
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
    (typeIRow_bound hq v (arcHeight_bounds X n).1)).trans ?_)
  linarith

def typeIConic (q c : ℕ) := (range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form z.1 z.2 % q = c % q

def typeICode (q : ℕ) (z : ℕ × ℤ) : ℕ × ℕ := (z.1 % q, (z.2 : ZMod q).val)

lemma typeICode_norm {q : ℕ} [NeZero q] (z : ℕ × ℤ) :
    form (typeICode q z).1 (typeICode q z).2 % q = normSq z % q := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [cast_normSq, typeICode, form, ZMod.natCast_mod]

lemma typeICode_eq {q : ℕ} [NeZero q] {z : ℕ × ℤ} {r : ℕ × ℕ} (hr : r.2 < q) :
    typeICode q z = r ↔ z.1 % q = r.1 ∧ Int.ModEq q z.2 r.2 := by
  rw [typeICode, Prod.ext_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  exact and_congr_right' ⟨fun he => by rw [← he, ZMod.natCast_zmod_val],
    fun he => by simp [he, ZMod.val_natCast_of_lt hr]⟩

lemma primitiveCode {X : ℝ} {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ))
    {z : ℕ × ℤ} (hz : z ∈ primitivePairs X q c) : typeICode q z ∈ typeIConic q c := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨hz, _, _⟩ := mem_filter.mp hz
  obtain ⟨hz, hp, hn⟩ := mem_filter.mp hz
  have hlt : q < z.1 := Nat.cast_lt.mp (hq'.trans_lt hn)
  have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => hlt.not_ge (Nat.le_of_dvd hq hd))
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    mem_range.mpr (ZMod.val_lt _)⟩, ?_, (typeICode_norm z).trans (mem_pairs.mp hz).2.2⟩
  exact (Nat.mod_modEq z.1 q).gcd_eq.trans hcop

lemma odd_norm_iff {n : ℕ} (hn : Odd n) (m : ℤ) : Odd (normSq (n, m)) ↔ (2 : ℤ) ∣ m := by
  rw [normSq_eq, Nat.odd_iff, Nat.add_mod, Nat.pow_mod n, Nat.odd_iff.mp hn, Nat.pow_mod m.natAbs,
    show (2 : ℤ) = ↑(2 : ℕ) by norm_num, Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero]
  have h := Nat.mod_lt m.natAbs (by decide : 0 < 2)
  interval_cases m.natAbs % 2 <;> decide

lemma normSq_le_iff {X : ℝ} (hx : 0 ≤ X) (n : ℕ) (m : ℤ) :
    normSq (n, m) ≤ ⌊X⌋₊ ↔ (n : ℝ) ≤ Real.sqrt X ∧ (m.natAbs : ℝ) ≤ arcHeight X n := by
  rw [normSq_eq, Nat.le_floor_iff hx, Real.le_sqrt (by positivity) hx]
  simp only [Nat.cast_add, Nat.cast_pow]
  constructor
  · intro h
    have hn : (n : ℝ) ^ 2 ≤ X := by nlinarith
    exact ⟨hn, (Real.le_sqrt (by positivity) (sub_nonneg.mpr hn)).mpr (by linarith)⟩
  · rintro ⟨hn, hm⟩
    linarith [(Real.le_sqrt (by positivity) (sub_nonneg.mpr hn)).mp hm]

theorem primitiveCode_iff {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) {r : ℕ × ℕ} (hr : r ∈ typeIConic q c)
    (n : ℕ) (m : ℤ) :
    (n, m) ∈ primitivePairs X q c ∧ typeICode q (n, m) = r ↔
      n ∈ typeIPrimes X (Real.sqrt X) q r.1 ∧ m ∈ typeILine X q r.2 n := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨hr, _, hrc⟩ := mem_filter.mp hr
  have hv := mem_range.mp (mem_product.mp hr).2
  have hodd (hp : n.Prime) (hn : X ^ (3 / 8 : ℝ) < (n : ℝ)) : Odd n :=
    hp.odd_of_ne_two (by rintro rfl; norm_num at hn; linarith)
  rw [typeIPrimes_mem (Real.sqrt_nonneg _), typeILine, mem_filter,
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

theorem axisSum_fibers {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hc : c.Coprime q) :
    axisSum X q c = ∑ r ∈ typeIConic q c, ∑ n ∈ typeIPrimes X (Real.sqrt X) q r.1,
      ((typeILine X q r.2 n).card : ℝ) := by
  rw [axisSum, ← sum_fiberwise_of_maps_to (fun _ hz => primitiveCode hq hq' hz)]
  refine sum_congr rfl fun r hr => ?_
  have he (z : ℕ × ℤ) := primitiveCode_iff hx hx' hq hc hr z.1 z.2
  rw [← sum_fiberwise_of_maps_to (fun z hz => ((he z).mp (mem_filter.mp hz)).1)]
  refine sum_congr rfl fun n hn => ?_
  rw [← mul_one ((typeILine X q r.2 n).card : ℝ), ← nsmul_eq_mul, ← sum_const]
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨mem_filter.mpr ((he (n, m)).mpr ⟨hn, hm⟩), rfl⟩
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [← h]; exact ((he z).mp (mem_filter.mp hz)).2
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
