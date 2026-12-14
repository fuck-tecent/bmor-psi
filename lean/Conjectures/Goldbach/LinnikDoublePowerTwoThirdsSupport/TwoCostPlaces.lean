import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostNat
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoCostReal -/
section

/-! Translation of the integer table to the two lag moments. -/
namespace Lin2.Wheel
open Finset
noncomputable section

def bare (p l : ℕ) : ℝ :=
  (p:ℝ)*((p:ℝ)-2+(if per p ∣ l then 1 else 0))/((p:ℝ)-1)^2

def weightedRow (q l : ℕ) : ℝ :=
  (count q l:ℝ) / 105 * (35/16)^2 * baseWeight q ^ 2 *
    ∏ p ∈ suppPrimes, factor p (slots q p) l

def weightedLag (l : ℕ) : ℝ := ∑ q ∈ range 8, weightedRow q l

def plainLag (l : ℕ) : ℝ :=
  (∑ q ∈ range 8, (count q l:ℝ)) / 105 * (35/16)^2 *
    ∏ p ∈ suppPrimes, bare p l

private theorem factor_cast {p a : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a) (l : ℕ) :
    factor p a l = (fracA p a l:ℝ)/(fracB p a:ℝ) := by
  have hsub : a ≤ fracB p a := by
    have h : a-1 ≤ (a-1)^2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (show a ≤ 2*(a-1) by omega) (Nat.mul_le_mul hp h)
  unfold fracA
  rw [Nat.cast_sub (show a ≤ fracB p a + _ from Nat.le_add_right_of_le hsub)]
  unfold factor fracB
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ite, Nat.cast_zero,
    Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one]

private theorem row_frac {q : ℕ} (hq : q ∈ range 8) (l : ℕ) :
    1000000000 * weightedRow q l = (rowA q l : ℝ)/(rowB q : ℝ) := by
  have he : (∏ p ∈ suppPrimes, factor p (slots q p) l) =
      (∏ p ∈ suppPrimes, (fracA p (slots q p) l:ℝ)) /
      ∏ p ∈ suppPrimes, (fracB p (slots q p):ℝ) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨_, h₂, _, _, hslot⟩ := supp_info p hp
    exact factor_cast h₂.le (hslot q hq) l
  unfold weightedRow
  rw [he]
  unfold rowA rowB baseWeight
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, mul_pow]
  ring

private theorem bare_cast {p : ℕ} (hp : 2 ≤ p) (l : ℕ) :
    bare p l = ((p * (p-2 + if per p ∣ l then 1 else 0) : ℕ):ℝ) /
      (((p-1)^2:ℕ):ℝ) := by
  unfold bare
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ite, Nat.cast_sub hp, Nat.cast_pow,
    Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]

private theorem plain_frac (l : ℕ) :
    1000000000 * (1.35 * plainLag l) = (baselineA l:ℝ)/(baselineB:ℝ) := by
  have he : (∏ p ∈ suppPrimes, bare p l) =
      (∏ p ∈ suppPrimes, ((p * (p-2 + if per p ∣ l then 1 else 0) : ℕ):ℝ)) /
      ∏ p ∈ suppPrimes, (((p-1)^2:ℕ):ℝ) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun p hp => bare_cast (supp_info p hp).2.1.le l
  unfold plainLag
  rw [he]
  unfold baselineA baselineB
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem certified (l : ℕ) (hl : l ∈ (360:ℕ).divisors) :
    weightedLag l + lag l ≤ 1.35 * plainLag l := by
  refine le_of_mul_le_mul_left ?_ (show (0:ℝ)<1000000000 by norm_num)
  rw [mul_add, plain_frac, weightedLag, mul_sum]
  have hs : 1000000000 * lag l = (lagPrice l:ℝ) := by unfold lag; ring
  rw [hs]
  calc
    _ ≤ (∑ q ∈ range 8, (rowCharge q l:ℝ)) + (lagPrice l:ℝ) := by
      apply add_le_add_left
      refine sum_le_sum fun q hq => ?_
      rw [row_frac hq]
      apply (div_le_iff₀ (show (0:ℝ) < rowB q by exact_mod_cast rowB_pos q hq)).2
      rw [mul_comm]
      unfold rowCharge
      exact_mod_cast (Nat.lt_mul_div_succ (rowA q l) (rowB_pos q hq)).le
    _ ≤ ((baselineA l / baselineB:ℕ):ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_add]
      exact_mod_cast okLag_all l hl
    _ ≤ _ := by
      apply (le_div_iff₀ (show (0:ℝ) < baselineB by exact_mod_cast baselineB_pos)).2
      exact_mod_cast Nat.div_mul_le_self (baselineA l) baselineB

private theorem count_gcd (q l : ℕ) : count q (l.gcd 360) = count q l := by
  have h (k : ℕ) (hk : k ∣ 360) : k ∣ l.gcd 360 ↔ k ∣ l := by
    rw [Nat.dvd_gcd_iff, and_iff_left hk]
  simp only [count, h 4 (by decide), h 3 (by decide), h 2 (by decide)]

theorem lag_bound (l : ℕ) :
    weightedLag l + lag (l.gcd 360) ≤ 1.35 * plainLag l := by
  have h (p : ℕ) (hp : p ∈ suppPrimes) : per p ∣ l.gcd 360 ↔ per p ∣ l := by
    rw [Nat.dvd_gcd_iff, and_iff_left (supp_info p hp).2.2.2.1]
  have hw : weightedLag (l.gcd 360) = weightedLag l := by
    refine sum_congr rfl fun q _ => ?_
    unfold weightedRow
    rw [count_gcd]
    congr 1
    exact prod_congr rfl fun p hp => by simp only [factor, h p hp]
  have hu : plainLag (l.gcd 360) = plainLag l := by
    unfold plainLag
    simp only [count_gcd]
    congr 1
    exact prod_congr rfl fun p hp => by simp only [bare, h p hp]
  rw [← hw, ← hu]
  exact certified _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by decide⟩)

theorem weighted_first :
    (∑ q ∈ range 8, (count q 0:ℝ) * baseWeight q) * (35/16) / 105 = 1 := by
  norm_num [sum_range_succ, count, nr, ns, baseWeight]

theorem plain_first :
    (∑ q ∈ range 8, (count q 0:ℝ)) * (35/16) / 105 = 1 := by
  norm_num [sum_range_succ, count, nr, ns]

end
end Lin2.Wheel

end

/- TwoCostPlaces -/
section

/-! Finite order and residue-class properties of the supplementary prime sets
`places p x` for `p ∈ suppPrimes` and `x < 105`. -/
namespace Lin2.Wheel
open Finset

private def checkOrderAux (p : ℕ) : ℕ → ℕ → Bool
  | 0, r => r == 1
  | n + 1, r => (r != 1) && checkOrderAux p n ((2 * r) % p)

private def checkOrder (p h : ℕ) : Bool :=
  decide (0 < h) && checkOrderAux p (h - 1) (2 % p)

private lemma checkOrderAux_spec (p : ℕ) :
    ∀ n k : ℕ, checkOrderAux p n (2 ^ k % p) = true →
      2 ^ (k + n) % p = 1 ∧ ∀ t < n, 2 ^ (k + t) % p ≠ 1
  | 0, k, h => by
    simp only [checkOrderAux, beq_iff_eq] at h
    exact ⟨by simpa using h, fun t ht => by omega⟩
  | n + 1, k, h => by
    simp only [checkOrderAux, Bool.and_eq_true, bne_iff_ne] at h
    have hstep : (2 * (2 ^ k % p)) % p = 2 ^ (k + 1) % p := by
      rw [pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hstep] at h
    obtain ⟨h1, hlt⟩ := checkOrderAux_spec p n (k + 1) h.2
    refine ⟨?_, ?_⟩
    · have hk : k + (n + 1) = k + 1 + n := by omega
      rw [hk]
      exact h1
    · intro t ht
      cases t with
      | zero => simpa using h.1
      | succ t' =>
        have hk : k + (t' + 1) = k + 1 + t' := by omega
        rw [hk]
        exact hlt t' (by omega)

private lemma checkOrder_spec {p h : ℕ} (hc : checkOrder p h = true) :
    0 < h ∧ 2 ^ h % p = 1 ∧ ∀ d : ℕ, 0 < d → d < h → 2 ^ d % p ≠ 1 := by
  simp only [checkOrder, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h2 : 2 % p = 2 ^ 1 % p := by simp
  rw [h2] at hc
  obtain ⟨h1, hlt⟩ := checkOrderAux_spec p (h - 1) 1 hc.2
  refine ⟨hc.1, ?_, ?_⟩
  · have hh : 1 + (h - 1) = h := by omega
    rw [hh] at h1
    exact h1
  · intro d hd0 hdh
    have hd : d = 1 + (d - 1) := by omega
    rw [hd]
    exact hlt (d - 1) (by omega)

private lemma supp_props :
    ∀ p ∈ suppPrimes, p.Prime ∧ 2 < p ∧ checkOrder p (per p) = true ∧
      ∀ q ∈ range 8, 2 ≤ slots q p := by
  decide +kernel

private lemma pow_two_mul_mod_eq_one {m h : ℕ} (hm : 1 < m) (h1 : 2 ^ h % m = 1) :
    ∀ q : ℕ, 2 ^ (h * q) % m = 1
  | 0 => by simp [Nat.mod_eq_of_lt hm]
  | q + 1 => by
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, pow_two_mul_mod_eq_one hm h1 q, h1, one_mul,
      Nat.mod_eq_of_lt hm]

private lemma pow_two_mod_eq_mod {m h : ℕ} (hm : 1 < m) (h1 : 2 ^ h % m = 1) (k : ℕ) :
    2 ^ k % m = 2 ^ (k % h) % m := by
  conv_lhs => rw [← Nat.div_add_mod k h]
  rw [pow_add, Nat.mul_mod, pow_two_mul_mod_eq_one hm h1 (k / h), one_mul, Nat.mod_mod]

private lemma jump_mod_eq_mod {m h : ℕ} (hm : 1 < m) (h1 : 2 ^ h % m = 1) (i : ℕ) :
    jump i % m = jump (i % h) % m := by
  unfold jump
  have hi : i + 1 = h * (i / h) + (i % h + 1) := by
    have := Nat.div_add_mod i h
    omega
  rw [hi, pow_add, Nat.mul_mod, pow_two_mul_mod_eq_one hm h1 (i / h), one_mul, Nat.mod_mod]

private lemma pow_two_mod_eq_one_iff {p h : ℕ} (hp : 1 < p) (hh : 0 < h)
    (h1 : 2 ^ h % p = 1) (hmin : ∀ d : ℕ, 0 < d → d < h → 2 ^ d % p ≠ 1) (d : ℕ) :
    2 ^ d % p = 1 ↔ h ∣ d := by
  constructor
  · intro hd
    rw [pow_two_mod_eq_mod hp h1 d] at hd
    have hlt : d % h < h := Nat.mod_lt d hh
    by_cases h0 : d % h = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact False.elim (hmin (d % h) (Nat.pos_of_ne_zero h0) hlt hd)
  · intro hd
    rw [pow_two_mod_eq_mod hp h1 d, Nat.mod_eq_zero_of_dvd hd]
    simpa using Nat.mod_eq_of_lt hp

private lemma jump_mod_eq_iff_of_le {p h : ℕ} (hp : p.Prime) (h2p : 2 < p) (hh : 0 < h)
    (h1 : 2 ^ h % p = 1) (hmin : ∀ d : ℕ, 0 < d → d < h → 2 ^ d % p ≠ 1)
    {i j : ℕ} (hji : j ≤ i) :
    jump i % p = jump j % p ↔ h ∣ (i - j) := by
  have hp1 : 1 < p := by omega
  rw [← pow_two_mod_eq_one_iff hp1 hh h1 hmin (i - j)]
  unfold jump
  have hi : i + 1 = (j + 1) + (i - j) := by omega
  rw [hi, pow_add]
  constructor
  · intro heq
    have hcop2 : Nat.Coprime (2 ^ (j + 1)) p := by
      apply Nat.Coprime.pow_left
      exact (hp.coprime_iff_not_dvd.mpr (fun hdvd => by
        have := Nat.le_of_dvd (by decide) hdvd
        omega)).symm
    have hme : Nat.ModEq p (2 ^ (j + 1) * 2 ^ (i - j)) (2 ^ (j + 1) * 1) := by
      change (2 ^ (j + 1) * 2 ^ (i - j)) % p = (2 ^ (j + 1) * 1) % p
      simpa using heq
    have hme' := Nat.ModEq.cancel_left_of_coprime hcop2.symm hme
    change 2 ^ (i - j) % p = 1 % p at hme'
    rwa [Nat.mod_eq_of_lt hp1] at hme'
  · intro hpow
    rw [Nat.mul_mod, hpow, mul_one, Nat.mod_mod]

private lemma jump_mod_eq_iff {p h : ℕ} (hp : p.Prime) (h2p : 2 < p) (hh : 0 < h)
    (h1 : 2 ^ h % p = 1) (hmin : ∀ d : ℕ, 0 < d → d < h → 2 ^ d % p ≠ 1) (i j : ℕ) :
    jump i % p = jump j % p ↔ h ∣ Nat.dist i j := by
  rcases le_total j i with hji | hij
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hji]
    exact jump_mod_eq_iff_of_le hp h2p hh h1 hmin hji
  · rw [Nat.dist_eq_sub_of_le hij, eq_comm]
    exact jump_mod_eq_iff_of_le hp h2p hh h1 hmin hij

private lemma coprime_of_mod_eq {a b m : ℕ} (h : a % m = b % m) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm a m, Nat.gcd_rec m a, Nat.gcd_comm b m, Nat.gcd_rec m b, h]

private def valid15 (u a : ℕ) : Prop := Nat.Coprime (u + (15 - jump a % 15)) 15
private def valid7 (w b : ℕ) : Prop := Nat.Coprime (w + (7 - jump b % 7)) 7

private instance (u a : ℕ) : Decidable (valid15 u a) := by unfold valid15; infer_instance
private instance (w b : ℕ) : Decidable (valid7 w b) := by unfold valid7; infer_instance

private lemma valid_iff_crt (x i : ℕ) :
    valid x i ↔ valid15 (x % 15) (i % 4) ∧ valid7 (x % 7) (i % 3) := by
  unfold valid valid15 valid7
  have hr : jump i % 105 < 105 := Nat.mod_lt _ (by decide)
  have hsub : x + 105 - jump i % 105 = x + (105 - jump i % 105) := by omega
  rw [hsub, show (105 : ℕ) = 15 * 7 by decide, Nat.coprime_mul_iff_right]
  have h15 : (x + (105 - jump i % 105)) % 15 = (x % 15 + (15 - jump (i % 4) % 15)) % 15 := by
    have hmod : (jump i % 105) % 15 = jump (i % 4) % 15 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 105)]
      exact jump_mod_eq_mod (by decide) (by decide) i
    have hdecomp : 105 - jump i % 105 = (15 - (jump i % 105) % 15) + 15 * (6 - (jump i % 105) / 15) := by
      omega
    rw [hdecomp, ← add_assoc, Nat.add_mul_mod_self_left, hmod]
    simp only [Nat.add_mod, Nat.mod_mod]
  have h7 : (x + (105 - jump i % 105)) % 7 = (x % 7 + (7 - jump (i % 3) % 7)) % 7 := by
    have hmod : (jump i % 105) % 7 = jump (i % 3) % 7 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 105)]
      exact jump_mod_eq_mod (by decide) (by decide) i
    have hdecomp : 105 - jump i % 105 = (7 - (jump i % 105) % 7) + 7 * (14 - (jump i % 105) / 7) := by
      omega
    rw [hdecomp, ← add_assoc, Nat.add_mul_mod_self_left, hmod]
    simp only [Nat.add_mod, Nat.mod_mod]
  exact and_congr (coprime_of_mod_eq h15) (coprime_of_mod_eq h7)

private lemma valid_mod_twelve (x i : ℕ) : valid x i ↔ valid x (i % 12) := by
  unfold valid
  rw [jump_mod_eq_mod (m := 105) (h := 12) (by decide) (by decide) i]

private lemma card_image_crt (x g4 g3 : ℕ) (hg4 : g4 ∣ 4) (hg3 : g3 ∣ 3) :
    (((range 12).filter (valid x)).image (fun i => i % (g4 * g3))).card =
      (((range 4).filter (valid15 (x % 15))).image (fun a => a % g4)).card *
      (((range 3).filter (valid7 (x % 7))).image (fun b => b % g3)).card := by
  have hgcop : Nat.Coprime g4 g3 :=
    Nat.Coprime.coprime_dvd_left hg4 (Nat.Coprime.coprime_dvd_right hg3 (by decide : Nat.Coprime 4 3))
  rw [← Finset.card_product]
  refine Finset.card_bij (fun t _ => (t % g4, t % g3)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    obtain ⟨_, hval⟩ := mem_filter.mp hi
    obtain ⟨h15, h7⟩ := (valid_iff_crt x i).mp hval
    refine mem_product.mpr ⟨mem_image.mpr ?_, mem_image.mpr ?_⟩
    · refine ⟨i % 4, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), h15⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd i (dvd_mul_right g4 g3), Nat.mod_mod_of_dvd i hg4]
    · refine ⟨i % 3, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), h7⟩, ?_⟩
      rw [Nat.mod_mod_of_dvd i (dvd_mul_left g3 g4), Nat.mod_mod_of_dvd i hg3]
  · intro t1 ht1 t2 ht2 heq
    obtain ⟨i1, _, rfl⟩ := mem_image.mp ht1
    obtain ⟨i2, _, rfl⟩ := mem_image.mp ht2
    have h4 : (i1 % (g4 * g3)) % g4 = (i2 % (g4 * g3)) % g4 := congrArg Prod.fst heq
    have h3 : (i1 % (g4 * g3)) % g3 = (i2 % (g4 * g3)) % g3 := congrArg Prod.snd heq
    have hme : Nat.ModEq (g4 * g3) (i1 % (g4 * g3)) (i2 % (g4 * g3)) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hgcop).mp ⟨h4, h3⟩
    change (i1 % (g4 * g3)) % (g4 * g3) = (i2 % (g4 * g3)) % (g4 * g3) at hme
    simpa [Nat.mod_mod] using hme
  · rintro ⟨c4, c3⟩ hp
    obtain ⟨hc4, hc3⟩ := mem_product.mp hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc4
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hc3
    obtain ⟨ha4, h15⟩ := mem_filter.mp ha
    obtain ⟨hb3, h7⟩ := mem_filter.mp hb
    rw [mem_range] at ha4 hb3
    let i := (9 * a + 4 * b) % 12
    have hi12 : i < 12 := Nat.mod_lt _ (by decide)
    have hi4 : i % 4 = a := by dsimp [i]; omega
    have hi3 : i % 3 = b := by dsimp [i]; omega
    have hval : valid x i := (valid_iff_crt x i).mpr ⟨by rwa [hi4], by rwa [hi3]⟩
    refine ⟨i % (g4 * g3), mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi12, hval⟩, rfl⟩, ?_⟩
    apply Prod.ext
    · rw [Nat.mod_mod_of_dvd i (dvd_mul_right g4 g3), ← Nat.mod_mod_of_dvd i hg4, hi4]
    · rw [Nat.mod_mod_of_dvd i (dvd_mul_left g3 g4), ← Nat.mod_mod_of_dvd i hg3, hi3]

private lemma card_valid15_table :
    ∀ u ∈ range 15,
      let r := ([4, 2, 2, 3, 2, 2, 3, 1, 2, 3, 2, 1, 3, 1, 1] : List ℕ)[u]?.getD 1
      1 ≤ r ∧ r ≤ 4 ∧
      ((range 4).filter (valid15 u)).card = r ∧
      (((range 4).filter (valid15 u)).image (fun a => a % 2)).card = (if r ≥ 3 then 2 else 1) := by
  decide +kernel

private lemma card_valid7_table :
    ∀ w ∈ range 7,
      let s0 := ([1, 0, 0, 1, 0, 1, 1] : List ℕ)[w]?.getD 0
      s0 ≤ 1 ∧ ((range 3).filter (valid7 w)).card = s0 + 2 := by
  decide +kernel

private lemma card_image_mod_one {S : Finset ℕ} (hS : S.Nonempty) :
    (S.image (fun a => a % 1)).card = 1 := by
  have heq : S.image (fun a => a % 1) = {0} := by
    ext y
    simp only [mem_image, Nat.mod_one, mem_singleton]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; obtain ⟨a, ha⟩ := hS; exact ⟨a, ha, rfl⟩
  rw [heq, card_singleton]

private lemma card_image_mod_self {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range n) :
    (S.image (fun a => a % n)).card = S.card := by
  have heq : S.image (fun a => a % n) = S := by
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [Nat.mod_eq_of_lt (mem_range.mp (hS ha))]
    · intro hy
      exact ⟨y, hy, Nat.mod_eq_of_lt (mem_range.mp (hS hy))⟩
  rw [heq]

private lemma shape_lt_eight (x : ℕ) : shape x < 8 := by
  have h15 := card_valid15_table (x % 15) (mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h7 := card_valid7_table (x % 7) (mem_range.mpr (Nat.mod_lt _ (by decide)))
  unfold shape
  omega

private lemma dvd_twelve_cases :
    ∀ g ∈ range 13, g ∣ 12 → g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6 ∨ g = 12 := by
  decide +kernel

private lemma card_A_eq_proj (x g : ℕ) (hg : g ∣ 12) :
    (((range 12).filter (valid x)).image (fun i => i % g)).card = proj (shape x) g := by
  have h15 := card_valid15_table (x % 15) (mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h7 := card_valid7_table (x % 7) (mem_range.mpr (Nat.mod_lt _ (by decide)))
  dsimp only at h15 h7
  let r0 := ([4, 2, 2, 3, 2, 2, 3, 1, 2, 3, 2, 1, 3, 1, 1] : List ℕ)[x % 15]?.getD 1
  let s0 := ([1, 0, 0, 1, 0, 1, 1] : List ℕ)[x % 7]?.getD 0
  have hr0_lo : 1 ≤ r0 := h15.1
  have hr0_hi : r0 ≤ 4 := h15.2.1
  have hs0_hi : s0 ≤ 1 := h7.1
  have hnr : nr (shape x) = r0 := by
    unfold nr shape
    change (2 * (r0 - 1) + s0) / 2 + 1 = r0
    omega
  have hns : ns (shape x) = s0 + 2 := by
    unfold ns shape
    change (2 * (r0 - 1) + s0) % 2 + 2 = s0 + 2
    omega
  let R := (range 4).filter (valid15 (x % 15))
  let S := (range 3).filter (valid7 (x % 7))
  have hRcard : R.card = r0 := h15.2.2.1
  have hScard : S.card = s0 + 2 := h7.2
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hR1 : (R.image (fun a => a % 1)).card = 1 := card_image_mod_one hRne
  have hR2 : (R.image (fun a => a % 2)).card = (if r0 ≥ 3 then 2 else 1) := h15.2.2.2
  have hR4 : (R.image (fun a => a % 4)).card = r0 := by
    rw [card_image_mod_self (filter_subset _ _)]
    exact hRcard
  have hS1 : (S.image (fun b => b % 1)).card = 1 := card_image_mod_one hSne
  have hS3 : (S.image (fun b => b % 3)).card = s0 + 2 := by
    rw [card_image_mod_self (filter_subset _ _)]
    exact hScard
  have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 6 ∨ g = 12 :=
    dvd_twelve_cases g (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg))) hg
  rcases hg_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc := card_image_crt x 1 1 (by decide) (by decide)
    simpa [proj, hnr, hns, R, S, hR1, hS1] using hc
  · have hc := card_image_crt x 2 1 (by decide) (by decide)
    simpa [proj, hnr, hns, R, S, hR2, hS1] using hc
  · have hc := card_image_crt x 1 3 (by decide) (by decide)
    simpa [proj, hnr, hns, R, S, hR1, hS3] using hc
  · have hc := card_image_crt x 4 1 (by decide) (by decide)
    simpa [proj, hnr, hns, R, S, hR4, hS1] using hc
  · have hc := card_image_crt x 2 3 (by decide) (by decide)
    simpa [proj, hnr, hns, R, S, hR2, hS3, Nat.mul_comm] using hc
  · have hc := card_image_crt x 4 3 (by decide) (by decide)
    simpa [proj, hnr, hns, R, S, hR4, hS3] using hc

private lemma card_filter_mod_mem {h g : ℕ} {A : Finset ℕ}
    (hg : 0 < g) (hdvd : g ∣ h) (hA : A ⊆ range g) :
    ((range h).filter (fun j => j % g ∈ A)).card = (h / g) * A.card := by
  rw [Nat.mul_comm, ← card_range (h / g), ← Finset.card_product]
  symm
  refine Finset.card_bij (fun rk _ => rk.1 + g * rk.2) ?_ ?_ ?_
  · intro rk hrk
    obtain ⟨hr, hk⟩ := mem_product.mp hrk
    have hrg : rk.1 < g := mem_range.mp (hA hr)
    have hkq : rk.2 < h / g := mem_range.mp hk
    have hgh : g * (h / g) = h := Nat.mul_div_cancel' hdvd
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have hle : g * (rk.2 + 1) ≤ g * (h / g) := Nat.mul_le_mul_left g hkq
      rw [Nat.mul_succ, hgh] at hle
      omega
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrg]
      exact hr
  · intro rk1 hrk1 rk2 hrk2 heq
    have hr1 : rk1.1 < g := mem_range.mp (hA (mem_product.mp hrk1).1)
    have hr2 : rk2.1 < g := mem_range.mp (hA (mem_product.mp hrk2).1)
    have h1 : rk1.1 = rk2.1 := by
      have hm := congrArg (fun n => n % g) heq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] using hm
    have h2 : rk1.2 = rk2.2 := by
      have hm : g * rk1.2 = g * rk2.2 := by omega
      exact Nat.eq_of_mul_eq_mul_left hg hm
    exact Prod.ext h1 h2
  · intro j hj
    obtain ⟨hj_lt, hjA⟩ := mem_filter.mp hj
    rw [mem_range] at hj_lt
    have hgh : g * (h / g) = h := Nat.mul_div_cancel' hdvd
    refine ⟨(j % g, j / g), mem_product.mpr ⟨hjA, mem_range.mpr ?_⟩, Nat.mod_add_div j g⟩
    rw [Nat.div_lt_iff_lt_mul hg, Nat.mul_comm, hgh]
    exact hj_lt

theorem places_spec {p x : ℕ} (hp : p ∈ suppPrimes) (hx : x < 105) :
    p.Prime ∧ 2 ≤ slots (shape x) p ∧
    places p x ⊆ range p ∧ (places p x).card = slots (shape x) p ∧
    (∀ i : ℕ, valid x i → jump i % p ∈ places p x) ∧
    (∀ i j : ℕ, jump i % p = jump j % p ↔ per p ∣ Nat.dist i j) := by
  have _ := hx
  obtain ⟨hprime, h2p, hord_bool, hslots⟩ := supp_props p hp
  obtain ⟨hhpos, hpow1, hmin⟩ := checkOrder_spec hord_bool
  have hppos : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have hper_iff : ∀ i j : ℕ, jump i % p = jump j % p ↔ per p ∣ Nat.dist i j :=
    jump_mod_eq_iff hprime h2p hhpos hpow1 hmin
  refine ⟨hprime, hslots (shape x) (mem_range.mpr (shape_lt_eight x)), ?_, ?_, ?_, hper_iff⟩
  · intro y hy
    unfold places at hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hppos)
  · unfold places slots
    set h := per p
    set g := Nat.gcd h 12
    set A := ((range 12).filter (valid x)).image (fun i => i % g)
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left 12 hhpos
    have hgh : g ∣ h := Nat.gcd_dvd_left h 12
    have hg12 : g ∣ 12 := Nat.gcd_dvd_right h 12
    have hinj : Set.InjOn (fun j => jump j % p) (((range h).filter (fun j => j % g ∈ A)) : Set ℕ) := by
      intro j1 hj1 j2 hj2 heq
      have h1 : j1 < h := mem_range.mp (mem_filter.mp (mem_coe.mp hj1)).1
      have h2 : j2 < h := mem_range.mp (mem_filter.mp (mem_coe.mp hj2)).1
      have hdvd : h ∣ Nat.dist j1 j2 := (hper_iff j1 j2).mp heq
      rcases le_total j1 j2 with hle | hle
      · rw [Nat.dist_eq_sub_of_le hle] at hdvd
        have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hdvd
        have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    rw [Finset.card_image_of_injOn hinj]
    have hAsub : A ⊆ range g := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hgpos)
    rw [card_filter_mod_mem hgpos hgh hAsub, card_A_eq_proj x g hg12]
  · intro i hi
    unfold places
    set h := per p
    set g := Nat.gcd h 12
    have hgh : g ∣ h := Nat.gcd_dvd_left h 12
    have hg12 : g ∣ 12 := Nat.gcd_dvd_right h 12
    have hi12 : valid x (i % 12) := (valid_mod_twelve x i).mp hi
    have hmod_mem : i % g ∈ ((range 12).filter (valid x)).image (fun k => k % g) := by
      refine mem_image.mpr ⟨i % 12, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), hi12⟩, ?_⟩
      exact Nat.mod_mod_of_dvd i hg12
    refine mem_image.mpr ⟨i % h, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hhpos), ?_⟩, ?_⟩
    · rw [Nat.mod_mod_of_dvd i hgh]
      exact hmod_mem
    · exact (jump_mod_eq_mod hp1 hpow1 i).symm

end Lin2.Wheel

end
