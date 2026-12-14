import Conjectures.Goldbach.Ogp12ErdosDistinct.PrimesElementary

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes

open Finset ArithmeticFunction

noncomputable section

def primePoints (bound : ℝ) (modulus residue : ℕ) :=
  (pairs bound modulus residue).filter (fun point =>
    Nat.Prime point.1 ∧ Nat.Prime (value point))

def distinctCount (bound : ℝ) (modulus residue : ℕ) : ℝ :=
  ((primePoints bound modulus residue).image value).card

def logCount (bound : ℝ) (modulus residue : ℕ) : ℝ :=
  ∑ point ∈ points bound modulus residue,
    vonMangoldt (value point) / Real.log (value point)

def regular (bound : ℝ) (modulus residue : ℕ) :=
  (primePoints bound modulus residue).filter (fun point => point.1 ≠ 2)

theorem regular_card (bound : ℝ) (modulus residue : ℕ) :
    (regular bound modulus residue).card =
      (regular bound modulus residue |>.image value).card * 2 := by
  rw [card_eq_sum_card_image value, ← Nat.nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun target htarget => ?_
  obtain ⟨right, hr, rfl⟩ := mem_image.mp htarget
  obtain ⟨hm, hr2⟩ := mem_filter.mp hr
  obtain ⟨hpair, hprime, hp⟩ := mem_filter.mp hm
  let mirror := (right.1, -right.2)
  have heq : value mirror = value right := by simp [value, mirror]
  have hne : right ≠ mirror := by
    intro he
    have hs : right.2 = -right.2 := congrArg Prod.snd he
    have hz : right.2 = 0 := by omega
    rw [value_eq, hz] at hp
    simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.add_zero] at hp
    exact Nat.not_prime_of_dvd_of_lt (dvd_pow_self _ (by decide : 2 ≠ 0)) hprime.two_le
      (by nlinarith [hprime.two_le]) hp
  have hmirror : mirror ∈ regular bound modulus residue := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, hprime, heq.symm ▸ hp⟩, hr2⟩
    obtain ⟨hmul, hval⟩ := mem_filter.mp hpair
    obtain ⟨hfirst, hsecond⟩ := mem_product.mp hmul
    rw [mem_Icc] at hsecond
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hfirst, mem_Icc.mpr (by dsimp [mirror]; omega)⟩,
      by rwa [heq]⟩
  have hfiber : ((regular bound modulus residue).filter fun point => value point = value right) =
      {right, mirror} := by
    ext left
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hl, he⟩
      obtain ⟨hlm, hl2⟩ := mem_filter.mp hl
      exact same_first he (prime_first_eq he hp (mem_filter.mp hlm).2.1 hprime hl2 hr2)
    · rintro (rfl | rfl)
      · exact ⟨hr, rfl⟩
      · exact ⟨hmirror, heq⟩
  rw [hfiber, card_pair_eq_two_iff.mpr hne]

theorem dedup_error {bound scale : ℝ} (hb : bound ≤ scale) (modulus residue : ℕ) :
    |2 * distinctCount bound modulus residue - (primePoints bound modulus residue).card| ≤
      2 * (2 * Real.sqrt scale + 1) := by
  let allPts := primePoints bound modulus residue
  let good := regular bound modulus residue
  let bad := allPts.filter (fun point => point.1 = 2)
  have hbad : bad ⊆ ({2} ×ˢ Icc (-(⌊Real.sqrt scale⌋₊ : ℤ)) (⌊Real.sqrt scale⌋₊ : ℤ)) := by
    intro point hpoint
    obtain ⟨hm, he⟩ := mem_filter.mp hpoint
    obtain ⟨hpair, hprime, _⟩ := mem_filter.mp hm
    have hval := (value_le (bound := bound) (modulus := modulus) (residue := residue)
      (point := point) (mem_filter.mpr ⟨hpair, hprime⟩)).trans hb
    have hle : point.2.natAbs ≤ ⌊Real.sqrt scale⌋₊ := by
      apply Nat.le_floor
      apply Real.le_sqrt_of_sq_le
      exact le_trans (by exact_mod_cast (show point.2.natAbs ^ 2 ≤ value point by
        rw [value_eq]; omega)) hval
    exact mem_product.mpr ⟨mem_singleton.mpr he, mem_Icc.mpr (by omega)⟩
  have hcount : (bad.card : ℝ) ≤ 2 * Real.sqrt scale + 1 := by
    have hn := card_le_card hbad
    rw [card_product, card_singleton, one_mul, Int.card_Icc] at hn
    have hnat : bad.card ≤ 2 * ⌊Real.sqrt scale⌋₊ + 1 := by omega
    have hcast : (bad.card : ℝ) ≤ 2 * (⌊Real.sqrt scale⌋₊ : ℝ) + 1 := by exact_mod_cast hnat
    linarith [Nat.floor_le (Real.sqrt_nonneg scale)]
  have hsub : good ⊆ allPts := filter_subset _ _
  have hunion : allPts ⊆ good ∪ bad := by
    intro point hm
    by_cases he : point.1 = 2
    · exact mem_union_right _ (mem_filter.mpr ⟨hm, he⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, he⟩)
  have h1 := card_le_card hsub
  have h2 := (card_le_card hunion).trans (card_union_le _ _)
  have h3 := card_le_card (image_mono (f := value) hsub)
  have h4 : (allPts.image value).card ≤ (good.image value).card + bad.card := by
    have hi := card_le_card (image_mono (f := value) hunion)
    rw [image_union] at hi
    exact hi.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h5 : good.card = (good.image value).card * 2 := regular_card ..
  have h6 : (allPts.card : ℝ) ≤ 2 * (allPts.image value).card + 2 * bad.card := by
    exact_mod_cast (show allPts.card ≤ 2 * (allPts.image value).card + 2 * bad.card by omega)
  have h7 : 2 * ((allPts.image value).card : ℝ) ≤ allPts.card + 2 * bad.card := by
    exact_mod_cast (show 2 * (allPts.image value).card ≤ allPts.card + 2 * bad.card by omega)
  change |2 * ((allPts.image value).card : ℝ) - allPts.card| ≤ _
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem power_error {bound scale : ℝ} (hb : bound ≤ scale) (hs : 1 ≤ scale) (modulus residue : ℕ) :
    |logCount bound modulus residue - (primePoints bound modulus residue).card| ≤
      6 * (Real.sqrt scale * (Real.log scale / Real.log 2)) := by
  classical
  let base := points bound modulus residue
  let powers := base.filter fun point => IsPrimePow (value point) ∧ ¬(value point).Prime
  have hprime : primePoints bound modulus residue = base.filter fun point => (value point).Prime := by
    simp [primePoints, base, points, filter_filter]
  have hnorm : |logCount bound modulus residue - (primePoints bound modulus residue).card| ≤
      (powers.card : ℝ) := by
    unfold logCount
    rw [hprime, ← sum_boole, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold powers
    rw [← sum_boole]
    refine sum_le_sum fun point hm => ?_
    have hl : 0 < Real.log (value point) := by
      apply Real.log_pos
      exact_mod_cast (show 1 < value point by have := value_large (mem_filter.mp hm).2; omega)
    by_cases hp : (value point).Prime
    · simp [hp, vonMangoldt_apply_prime hp, hl.ne']
    by_cases hpow : IsPrimePow (value point)
    · simp only [hp, hpow, ite_false, not_false_eq_true, and_self, ite_true, sub_zero]
      rw [abs_of_nonneg (div_nonneg vonMangoldt_nonneg hl.le)]
      exact (div_le_one hl).mpr vonMangoldt_le_log
    · simp [hp, hpow, vonMangoldt_eq_zero_iff.mpr hpow]
  let box := Icc 1 ⌊Real.sqrt scale⌋₊ ×ˢ Icc 1 ⌊Real.log scale / Real.log 2⌋₊
  have hrep (target : ℕ) (ht : target ∈ powers.image value) :
      ∃ prime exponent : ℕ, prime.Prime ∧ 2 ≤ exponent ∧ target = prime ^ exponent ∧
        (prime, exponent) ∈ box := by
    obtain ⟨point, hpoint, rfl⟩ := mem_image.mp ht
    obtain ⟨hm, hpow, hn⟩ := mem_filter.mp hpoint
    obtain ⟨prime, exponent, hp, hk, heq⟩ := (isPrimePow_nat_iff _).mp hpow
    have htwo : 2 ≤ exponent := by
      by_contra! hlt
      have he : exponent = 1 := by omega
      rw [he, pow_one] at heq
      exact hn (heq ▸ hp)
    have hval : ((prime ^ exponent : ℕ) : ℝ) ≤ scale := by rw [heq]; exact (value_le hm).trans hb
    refine ⟨prime, exponent, hp, htwo, heq.symm, mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos, ?_⟩,
      mem_Icc.mpr ⟨hk, ?_⟩⟩⟩
    · apply Nat.le_floor
      apply Real.le_sqrt_of_sq_le
      exact le_trans (by exact_mod_cast Nat.pow_le_pow_right hp.pos htwo) hval
    · apply Nat.le_floor
      apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (le_trans (by exact_mod_cast Nat.pow_le_pow_left hp.two_le exponent) hval)
  have hsize : powers.card ≤ box.card * 6 := by
    have hsub : powers.image value ⊆ box.image (fun pair => pair.1 ^ pair.2) := by
      intro target ht
      obtain ⟨prime, exponent, _, _, heq, hbox⟩ := hrep target ht
      exact mem_image.mpr ⟨(prime, exponent), hbox, heq.symm⟩
    calc
      _ = ∑ target ∈ powers.image value, (powers.filter fun point => value point = target).card :=
        card_eq_sum_card_image _ _
      _ ≤ ∑ _target ∈ powers.image value, 6 := by
        refine sum_le_sum fun target ht => ?_
        obtain ⟨prime, exponent, hp, hk, heq, _⟩ := hrep target ht
        refine power_card_le hp hk _ (fun point hm => (mem_filter.mp hm).2.trans heq) ?_
        exact fun point hm => (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).2
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right 6 ((card_le_card hsub).trans card_image_le)
  refine hnorm.trans ?_
  simp only [box, card_product, Nat.card_Icc, Nat.add_sub_cancel] at hsize
  have hscale : 0 ≤ Real.log scale / Real.log 2 :=
    div_nonneg (Real.log_nonneg hs) (Real.log_nonneg (by norm_num))
  rw [mul_comm 6]
  apply le_trans (b := ((⌊Real.sqrt scale⌋₊ : ℝ) * ⌊Real.log scale / Real.log 2⌋₊) * 6)
  · exact_mod_cast hsize
  gcongr
  · exact Nat.floor_le (Real.sqrt_nonneg scale)
  · exact Nat.floor_le hscale

theorem point_error {bound scale : ℝ} (hb : bound ≤ scale) (hs : 3 ≤ scale)
    (modulus residue : ℕ) :
    |2 * distinctCount bound modulus residue - logCount bound modulus residue| ≤
      12 / Real.log 2 * Real.sqrt scale * Real.log scale := by
  have hsqrt : 1 ≤ Real.sqrt scale := Real.le_sqrt_of_sq_le (by linarith)
  have hratio : 1 ≤ Real.log scale / Real.log 2 :=
    (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      (Real.log_le_log (by norm_num) (by linarith))
  refine (abs_sub_le _ ((primePoints bound modulus residue).card : ℝ) _).trans ?_
  rw [abs_sub_comm _ (logCount bound modulus residue)]
  apply (add_le_add (dedup_error hb modulus residue) (power_error hb (by linarith) modulus residue)).trans
  have hmul := le_mul_of_one_le_right (Real.sqrt_nonneg scale) hratio
  rw [show 12 / Real.log 2 * Real.sqrt scale * Real.log scale =
    12 * (Real.sqrt scale * (Real.log scale / Real.log 2)) by ring]
  linarith

end

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes
