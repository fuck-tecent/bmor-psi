import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473

/- Adapted from Conjectures.Cuts.Task028bf601a8ed30c702724f49 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

/- Even moduli q = 2m with m odd: the class a mod 2m consists of the odd numbers of the class
   a mod m together with the powers of two in that class. The odd moduli are covered by the
   odd-prime layer (Taskf260ade737cb9fa6fb30d473) and the odd-composite layer
   (Taska524b481c147274b52d61807), each with error at most 4√x. The powers of two contribute at
   most 19·log 2: below 10^11 < 2^37 there are at most 19 of them in one class, since two
   consecutive powers of two cannot both be ≡ a (mod m) when m ≥ 2 and (a, m) = 1. For x ≥ 10^10
   this is below log x, because 10^10 > 2^33. -/

noncomputable section

namespace EvenEightTwiceOdd

open ArithmeticFunction Finset

lemma mod_two_of_odd {n : ℕ} (h : Odd n) : n % 2 = 1 := by
  rcases h with ⟨r, rfl⟩; omega

lemma mod_two_of_even {n : ℕ} (h : Even n) : n % 2 = 0 := by
  rcases h with ⟨r, rfl⟩; omega

lemma not_even_of_mod_one {n : ℕ} (h : n % 2 = 1) : ¬ Even n := by
  intro he; rw [mod_two_of_even he] at h; omega

lemma odd_of_not_even {n : ℕ} (h : ¬ Even n) : Odd n := by
  rcases Nat.even_or_odd n with he | ho
  · exact absurd he h
  · exact ho

lemma pos_of_odd {n : ℕ} (h : Odd n) : 0 < n := by
  rcases h with ⟨r, rfl⟩; omega

lemma not_even_of_coprime_even {a q : ℕ} (hq : Even q) (h : a.Coprime q) : ¬ Even a := by
  intro ha
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hq
  have h2 : (2 : ℕ) ∣ 1 := by
    rw [← h.gcd_eq_one]; exact Nat.dvd_gcd (by omega) (by omega)
  norm_num at h2

lemma coprime_mod_left {a m : ℕ} (h : a.Coprime m) : (a % m).Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec m a, Nat.gcd_comm]
  exact h.gcd_eq_one

/-- Among the exponents below 37, at most 19 give a power of two in a fixed class mod m. -/
lemma count_pow_le (m a : ℕ) (hcop : a.Coprime m) (hm : 2 ≤ m) :
    ((Finset.range 37).filter (fun k => 2 ^ k % m = a % m)).card ≤ 19 := by
  classical
  have hmpos : 0 < m := by omega
  have hnc : ∀ k ∈ (Finset.range 37).filter (fun k => 2 ^ k % m = a % m),
      k + 1 ∉ (Finset.range 37).filter (fun k => 2 ^ k % m = a % m) := by
    intro k hk hk1
    have hk2 := (Finset.mem_filter.mp hk).2
    have hk12 := (Finset.mem_filter.mp hk1).2
    have hpm : 2 ^ (k + 1) % m = 2 ^ k % m := hk12.trans hk2.symm
    have hsub : m ∣ 2 ^ k := by
      have h1 : 2 ^ (k + 1) - 2 ^ k = 2 ^ k :=
        Nat.sub_eq_of_eq_add (by rw [Nat.pow_succ]; ring)
      have h0 : (2 ^ (k + 1) - 2 ^ k) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq hpm
      rw [h1] at h0
      exact Nat.dvd_iff_mod_eq_zero.mpr h0
    have hcop2 : (2 ^ k).Coprime m := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec m (2 ^ k), hk2,
        ← Nat.gcd_rec m a, Nat.gcd_comm]
      exact hcop.gcd_eq_one
    have hm1 : m ∣ 1 := by
      rw [← hcop2.gcd_eq_one]; exact Nat.dvd_gcd hsub (dvd_refl m)
    have hm3 : m = 1 := Nat.dvd_one.mp hm1
    omega
  have hinj : Set.InjOn (fun k => k / 2)
      ((Finset.range 37).filter (fun k => 2 ^ k % m = a % m)) := by
    intro k hk k' hk' h0
    have h : k / 2 = k' / 2 := h0
    have hk1 := Finset.mem_coe.mp hk
    have hk1' := Finset.mem_coe.mp hk'
    have hk1'2 := (Finset.mem_filter.mp hk1').2
    have hk12 := (Finset.mem_filter.mp hk1).2
    have hklt : k < 37 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
    have hklt' : k' < 37 := Finset.mem_range.mp (Finset.mem_filter.mp hk1').1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hknext : k + 1 ∈ (Finset.range 37).filter (fun k => 2 ^ k % m = a % m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [show k + 1 = k' from by omega]; exact hk1'2⟩
      exact hnc k hk1 hknext
    · have hknext : k' + 1 ∈ (Finset.range 37).filter (fun k => 2 ^ k % m = a % m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [show k' + 1 = k from by omega]; exact hk12⟩
      exact hnc k' hk1' hknext
  have himg : ∀ y ∈ Finset.image (fun k => k / 2)
      ((Finset.range 37).filter (fun k => 2 ^ k % m = a % m)), y ∈ Finset.range 19 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hk37 := (Finset.mem_filter.mp hk).1
    have hklt : k < 37 := Finset.mem_range.mp hk37
    simp only [Finset.mem_range]
    omega
  calc ((Finset.range 37).filter (fun k => 2 ^ k % m = a % m)).card
      = (Finset.image (fun k => k / 2)
          ((Finset.range 37).filter (fun k => 2 ^ k % m = a % m))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range 19).card := Finset.card_le_card himg
    _ = 19 := by simp

/-- The powers of two in the class a mod m contribute at most 19·log 2. -/
lemma power_sum_le (m a x : ℕ) (hcop : a.Coprime m) (hm : 2 ≤ m)
    (hx : x ≤ (10 : ℕ) ^ (11 : ℕ)) :
    (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) ≤
      19 * Real.log 2 := by
  classical
  have h37 : ((2 : ℕ) ^ (37 : ℕ)) > (10 : ℕ) ^ (11 : ℕ) := by decide
  have key : ∀ n ∈ Finset.range (x + 1),
      (if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) ≤
        ∑ k ∈ Finset.range 37, if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0 := by
    intro n hn
    by_cases hc : n % m = a % m ∧ Even n
    · rw [ite_eq_left hc]
      by_cases h0 : vonMangoldt n = 0
      · rw [h0]; positivity
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, not_not] at h0
        obtain ⟨p, k, hp, hk0, rfl⟩ := h0
        have hp2 : p = 2 := by
          rcases Nat.Prime.eq_two_or_odd (Nat.prime_iff.mpr hp) with h2 | h2
          · exact h2
          · exact absurd hc.2 (not_even_of_mod_one (by rw [Nat.pow_mod, h2]; norm_num))
        subst hp2
        have hk37 : k < 37 := by
          by_contra hk
          have hkx : (2 : ℕ) ^ k ≤ x := by
            have h5 := Finset.mem_range.mp hn
            omega
          have hle : (2 : ℕ) ^ (37 : ℕ) ≤ (2 : ℕ) ^ k :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hle2 : (2 : ℕ) ^ (37 : ℕ) ≤ x := le_trans hle hkx
          omega
        have hlog : (vonMangoldt ((2 : ℕ) ^ k) : ℝ) = Real.log 2 := by
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0.ne',
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
          norm_num
        have hcond : (2 : ℕ) ^ k % m = a % m := hc.1
        rw [hlog, Finset.sum_eq_single k]
        · simp [hcond]
        · intro b _ hb
          have hbk := hb
          rcases lt_or_gt_of_ne hbk with h1 | h1
          · have := Nat.pow_lt_pow_right (by omega : 1 < (2 : ℕ)) h1
            simp [Ne.symm (ne_of_lt this)]
          · have := Nat.pow_lt_pow_right (by omega : 1 < (2 : ℕ)) h1
            simp [ne_of_lt this]
        · intro h; exact absurd (Finset.mem_range.mpr hk37) h
    · rw [ite_eq_right hc]
      apply Finset.sum_nonneg
      intro k _
      positivity
  calc (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0)
      ≤ ∑ n ∈ Finset.range (x + 1),
          ∑ k ∈ Finset.range 37, if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0 :=
        Finset.sum_le_sum key
    _ = ∑ k ∈ Finset.range 37,
          ∑ n ∈ Finset.range (x + 1), if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range 37, if 2 ^ k % m = a % m then Real.log 2 else 0 := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hc : 2 ^ k % m = a % m
        · by_cases hin : 2 ^ k ∈ Finset.range (x + 1)
          · rw [Finset.sum_eq_single (2 ^ k)]
            · simp
            · intro b _ hb; rw [ite_eq_right (fun h => hb h.1)]
            · intro h; exact absurd hin h
          · have hz : (∑ n ∈ Finset.range (x + 1),
                if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0) = 0 :=
              Finset.sum_eq_zero fun n hn =>
                ite_eq_right (fun h => hin (by rw [h.1] at hn; exact hn))
            rw [hz, ite_eq_left hc]; positivity
        · have hz : (∑ n ∈ Finset.range (x + 1),
              if n = 2 ^ k ∧ 2 ^ k % m = a % m then Real.log 2 else 0) = 0 :=
            Finset.sum_eq_zero fun n hn => ite_eq_right (fun h => hc h.2)
          rw [hz, ite_eq_right hc]
    _ = ((Finset.range 37).filter (fun k => 2 ^ k % m = a % m)).card • (Real.log 2) := by
        rw [← Finset.sum_filter, Finset.sum_const]
    _ ≤ (19 : ℕ) • (Real.log 2) := by
        have hc19 := count_pow_le m a hcop hm
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc19) (Real.log_nonneg (by norm_num))
    _ = 19 * Real.log 2 := by simp

lemma sum_with (q a x : ℕ) :
    (∑ n ∈ Finset.range (x + 1) with n % q = a % q, (vonMangoldt n : ℝ)) =
      ∑ n ∈ Finset.range (x + 1), if n % q = a % q then (vonMangoldt n : ℝ) else 0 := by
  rw [Finset.sum_filter]

/-- Adding `d` does not change the remainder mod 2, so `d` is even. -/
lemma mod_two_eq_zero_of_add {u d : ℕ} (h : (u + d) % 2 = u % 2) (_hu : u % 2 < 2) : d % 2 = 0 := by
  have h1 : (u + d) % 2 = (u % 2 + d % 2) % 2 := Nat.add_mod u d 2
  have h2 : d % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

/-- A number that is 0 mod 2 is twice some number. -/
lemma exists_two_mul_of_even_mod {d : ℕ} (h : d % 2 = 0) : ∃ t, d = 2 * t :=
  ⟨d / 2, by omega⟩

/-- Chinese remainder, by hand: for m odd, an odd n in the class a mod m (a odd) lies in the
    class a mod 2m. -/
lemma mod_two_mul_of_odd {m n a : ℕ} (hmodd : Odd m) (hn : Odd n) (ha : Odd a)
    (hnm : n % m = a % m) : n % (2 * m) = a % (2 * m) := by
  have hm1 : m % 2 = 1 := mod_two_of_odd hmodd
  have F1 : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have F2 : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hn2 : (m * (n / m) + n % m) % 2 = 1 := by rw [F1]; exact mod_two_of_odd hn
  have ha2 : (m * (a / m) + a % m) % 2 = 1 := by rw [F2]; exact mod_two_of_odd ha
  rw [Nat.add_mod, Nat.mul_mod] at hn2 ha2
  rw [← hnm, hm1, one_mul] at ha2
  rw [hm1, one_mul] at hn2
  have hq2 : (n / m) % 2 = (a / m) % 2 := by
    have h1 : (n / m) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : (a / m) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h3 : (n % m) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h4 : (a % m) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rcases le_total (n / m) (a / m) with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd2 : d % 2 = 0 :=
      mod_two_eq_zero_of_add (u := n / m) (d := d) (by rw [← hd]; exact hq2.symm)
        (Nat.mod_lt _ (by decide))
    obtain ⟨t, ht⟩ : ∃ t, a / m = n / m + 2 * t := by
      obtain ⟨t, ht2⟩ := exists_two_mul_of_even_mod hd2
      exact ⟨t, by rw [hd, ht2]⟩
    have ha3 : a = n + t * (2 * m) := by
      rw [← F2, ht, ← hnm]
      calc m * (n / m + 2 * t) + n % m = m * (n / m) + n % m + t * (2 * m) := by ring
        _ = n + t * (2 * m) := by rw [F1]
    rw [ha3, Nat.add_mul_mod_self_right]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hd2 : d % 2 = 0 :=
      mod_two_eq_zero_of_add (u := a / m) (d := d) (by rw [← hd]; exact hq2)
        (Nat.mod_lt _ (by decide))
    obtain ⟨t, ht⟩ : ∃ t, n / m = a / m + 2 * t := by
      obtain ⟨t, ht2⟩ := exists_two_mul_of_even_mod hd2
      exact ⟨t, by rw [hd, ht2]⟩
    have hn3 : n = a + t * (2 * m) := by
      rw [← F1, ht, hnm]
      calc m * (a / m + 2 * t) + a % m = m * (a / m) + a % m + t * (2 * m) := by ring
        _ = a + t * (2 * m) := by rw [F2]
    rw [hn3, Nat.add_mul_mod_self_right]

end EvenEightTwiceOdd

section OddHalf
open EvenEightTwiceOdd ArithmeticFunction Finset

/-- The class a mod m splits into the class a mod 2m (its odd part) and the powers of two. -/
lemma split_odd_part (m a x : ℕ) (hna : ¬ Even a) (_hm : 2 ≤ m) (hmodd : Odd m) :
    (∑ n ∈ Finset.range (x + 1), if n % m = a % m then (vonMangoldt n : ℝ) else 0) =
      (∑ n ∈ Finset.range (x + 1), if n % (2 * m) = a % (2 * m) then (vonMangoldt n : ℝ) else 0) +
        (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) := by
  have ha1 : a % 2 = 1 := by
    rcases Nat.even_or_odd a with h | h
    · exact absurd h hna
    · exact mod_two_of_odd h
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hc2 : n % (2 * m) = a % (2 * m)
  · have h1 : n % m = a % m := by
      have hn' : n % (2 * m) % m = n % m := Nat.mod_mod_of_dvd n (dvd_mul_left m 2)
      have ha' : a % (2 * m) % m = a % m := Nat.mod_mod_of_dvd a (dvd_mul_left m 2)
      rw [← hn', hc2, ← ha']
    have h2 : n % 2 = a % 2 := by
      have hn' : n % (2 * m) % 2 = n % 2 := Nat.mod_mod_of_dvd n (by omega : 2 ∣ 2 * m)
      have ha' : a % (2 * m) % 2 = a % 2 := Nat.mod_mod_of_dvd a (by omega : 2 ∣ 2 * m)
      rw [← hn', hc2, ← ha']
    have hodd : ¬ Even n := not_even_of_mod_one (by rw [h2, ha1])
    simp [hc2, h1, hodd]
  · by_cases hme : n % m = a % m
    · by_cases hen : Even n
      · simp [hc2, hme, hen]
      · exfalso
        have haodd : Odd a := odd_of_not_even hna
        exact hc2 (mod_two_mul_of_odd hmodd (odd_of_not_even hen) haodd hme)
    · simp [hc2, hme]

end OddHalf

section Main
open EvenEightTwiceOdd ArithmeticFunction Finset

theorem Conjectures.Cuts.Task8a134f5e610b68feac708f69.HalfOdd : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → Odd (x1 / (2 : ℕ)) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a x h3 h105 hev ho2 ha hc0 hx0 _ hx1
  obtain ⟨m, rfl⟩ := hev
  have ho : Odd m := by rwa [show (m + m) / (2 : ℕ) = m by omega] at ho2
  rw [show m + m = 2 * m from by omega]
  have hm3 : 3 ≤ m := by rcases ho with ⟨t, rfl⟩; omega
  have hm52 : m ≤ 52 := by rcases ho with ⟨t, rfl⟩; omega
  have hmpos : 0 < m := pos_of_odd ho
  have hna : ¬ Even a := not_even_of_coprime_even ⟨m, rfl⟩ hc0
  have hcm : a.Coprime m := hc0.of_dvd_right (⟨2, by ring⟩ : m ∣ m + m)
  have hcm' : (a % m).Coprime m := coprime_mod_left hcm
  have hoddmod : |∑ n ∈ Finset.range (x + 1) with n % m = a % m, (vonMangoldt n : ℝ) -
      (x : ℝ) / (m.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
    by_cases hp : Nat.Prime m
    · have h1 := Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473 m (a % m) x hm3 hm52 ho hp
        (Nat.mod_lt a hmpos) hcm' hx0 hx1
      simpa only [Nat.mod_mod] using h1
    · have h1 := Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite m (a % m) x hm3 hm52 ho hp
        (Nat.mod_lt a hmpos) hcm' hx0 hx1
      simpa only [Nat.mod_mod] using h1
  have hphi : (2 * m).totient = m.totient := Nat.totient_two_mul_of_odd ho
  have hps := power_sum_le m a x hcm (by omega) hx1
  have hps0 : 0 ≤ ∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0 :=
    Finset.sum_nonneg fun n _ => by split <;> simp
  have hlog : 19 * Real.log 2 ≤ Real.log x := by
    have h33 : ((2 : ℕ) ^ (33 : ℕ)) ≤ x := by
      have : ((2 : ℕ) ^ (33 : ℕ)) ≤ (10 : ℕ) ^ (10 : ℕ) := by decide
      omega
    have h33' : Real.log ((2 : ℕ) ^ (33 : ℕ)) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by exact_mod_cast h33)
    rw [Real.log_pow] at h33'
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1933 : (19 : ℝ) ≤ 33 := by norm_num
    exact (mul_le_mul_of_nonneg_right h1933 h2).trans h33'
  have hsplit := split_odd_part m a x hna (by omega) ho
  have hS : (∑ n ∈ Finset.range (x + 1), if n % (2 * m) = a % (2 * m) then (vonMangoldt n : ℝ) else 0) =
      (∑ n ∈ Finset.range (x + 1), if n % m = a % m then (vonMangoldt n : ℝ) else 0) -
        (∑ n ∈ Finset.range (x + 1), if n % m = a % m ∧ Even n then (vonMangoldt n : ℝ) else 0) := by
    rw [hsplit]; ring
  rw [sum_with (2 * m) a x, hS, hphi, ← sum_with m a x]
  have habs := abs_le.mp hoddmod
  rw [abs_le]
  constructor <;> linarith

end Main

end
