import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoCostLowerBound -/
section

/- Adapted from g159, TwoCostLower, with the final period and product proofs repaired. -/
/-! Fixed-period lower average of a nonnegative wheel lag weight multiplied by
exterior singular factors. -/
namespace Lin2.Wheel
open Finset Filter

private lemma rawFactor_eq {p : ℕ} (hp : 2 < p) (i j : ℕ) :
    rawFactor p i j =
      (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) *
        (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2)) := by
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  unfold rawFactor
  let d : ℝ := if jump i % p = jump j % p then 1 else 0
  change (p : ℝ) * ((p : ℝ) - 2 + d) / ((p : ℝ) - 1) ^ 2 =
    (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (1 + d / ((p : ℝ) - 2))
  field_simp [h1, h2]
  ring

private lemma one_sub_sum_le_prod {T : Finset ℕ} {u : ℕ → ℝ}
    (hu0 : ∀ p ∈ T, 0 ≤ u p) (hu1 : ∀ p ∈ T, u p ≤ 1) :
    1 - ∑ p ∈ T, u p ≤ ∏ p ∈ T, (1 - u p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun p hp => hu0 p (mem_insert_of_mem hp))
      (fun p hp => hu1 p (mem_insert_of_mem hp))
    have ha0 : 0 ≤ u a := hu0 a (mem_insert_self a s)
    have ha1 : 0 ≤ 1 - u a := sub_nonneg.mpr (hu1 a (mem_insert_self a s))
    have hs0 : 0 ≤ ∑ p ∈ s, u p := sum_nonneg fun p hp => hu0 p (mem_insert_of_mem hp)
    have hmul := mul_le_mul_of_nonneg_left ih' ha1
    nlinarith [mul_nonneg ha0 hs0]

private lemma one_add_sum_le_prod {T : Finset ℕ} {v : ℕ → ℝ}
    (hv : ∀ p ∈ T, 0 ≤ v p) :
    1 + ∑ p ∈ T, v p ≤ ∏ p ∈ T, (1 + v p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun p hp => hv p (mem_insert_of_mem hp))
    have ha0 : 0 ≤ v a := hv a (mem_insert_self a s)
    have hs0 : 0 ≤ ∑ p ∈ s, v p := sum_nonneg fun p hp => hv p (mem_insert_of_mem hp)
    have hmul := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 + v a)
    nlinarith [mul_nonneg ha0 hs0]

private lemma telescope_Ico :
    ∀ n : ℕ, ∑ k ∈ Ico 180 (180 + n), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / 179 - 1 / (179 + (n : ℝ))
  | 0 => by simp
  | n + 1 => by
    have htop : 180 + (n + 1) = (180 + n) + 1 := by omega
    rw [htop, sum_Ico_succ_top (Nat.le_add_right 180 n), telescope_Ico n]
    have hsub : ((180 + n : ℕ) : ℝ) - 1 = 179 + (n : ℝ) := by push_cast; ring
    have hadd : ((180 + n : ℕ) : ℝ) = 179 + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, hadd]
    ring

private lemma tail_sq_sum_le {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ 360 ≤ p) :
    ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / (2 * 358) := by
  let f : ℕ → ℕ := fun p => (p - 1) / 2
  have hodd : ∀ p ∈ T, p = 2 * f p + 1 ∧ 180 ≤ f p := by
    intro p hp
    have ⟨hpr, h360⟩ := hT p hp
    rcases hpr.eq_two_or_odd with rfl | hmod
    · omega
    · dsimp [f]; omega
  have hinj : Set.InjOn f T := by
    intro p hp q hq heq
    have hp' := (hodd p hp).1
    have hq' := (hodd q hq).1
    omega
  have hrew : ∑ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 =
      ∑ k ∈ T.image f, (1 : ℝ) / (4 * (k : ℝ) ^ 2) := by
    rw [sum_image hinj]
    refine sum_congr rfl fun p hp => ?_
    have hp' : (p : ℝ) = 2 * (f p : ℝ) + 1 := by
      have := (hodd p hp).1
      exact_mod_cast this
    rw [hp']
    ring
  rw [hrew]
  let K := T.image f
  let n := K.sup id + 1
  have hsub : K ⊆ Ico 180 (180 + n) := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    have hlo := (hodd p hp).2
    have hhi : f p ≤ K.sup id := le_sup (f := id) hk
    exact mem_Ico.mpr ⟨hlo, by dsimp [n]; omega⟩
  have hterm : ∀ k ∈ Ico 180 (180 + n),
      (1 : ℝ) / (4 * (k : ℝ) ^ 2) ≤ (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    intro k hk
    have hk180 : (180 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Ico.mp hk).1
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    have heq : (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        (1 : ℝ) / (4 * ((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [hk1, hk0]
      ring
    rw [heq]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  calc ∑ k ∈ K, (1 : ℝ) / (4 * (k : ℝ) ^ 2)
      ≤ ∑ k ∈ Ico 180 (180 + n), (1 : ℝ) / (4 * (k : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ k ∈ Ico 180 (180 + n), (1 / 4 : ℝ) * ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
        sum_le_sum hterm
    _ = (1 / 4 : ℝ) * (1 / 179 - 1 / (179 + (n : ℝ))) := by
        rw [← mul_sum, telescope_Ico]
    _ ≤ 1 / (2 * 358) := by
        have hpos : (0 : ℝ) ≤ 1 / (179 + (n : ℝ)) := by positivity
        linarith

private lemma pow_mod_eq_one {a p : ℕ} (hp : 1 < p) (ha : a % p = 1) :
    ∀ k : ℕ, a ^ k % p = 1
  | 0 => by simp [Nat.mod_eq_of_lt hp]
  | k + 1 => by
    rw [pow_succ, Nat.mul_mod, pow_mod_eq_one hp ha k, ha, one_mul, Nat.mod_eq_of_lt hp]

private lemma jump_mod_eq_of_dvd {p m i j : ℕ} (hp : 1 < p) (hm : 2 ^ m % p = 1)
    (hd : m ∣ Nat.dist i j) : jump i % p = jump j % p := by
  obtain ⟨k, hk⟩ := hd
  have hshift : ∀ a : ℕ, jump (a + m * k) % p = jump a % p := by
    intro a
    unfold jump
    have hexp : a + m * k + 1 = (a + 1) + m * k := by omega
    rw [hexp, pow_add, pow_mul, Nat.mul_mod, pow_mod_eq_one hp hm k, mul_one, Nat.mod_mod]
  unfold Nat.dist at hk
  by_cases hij : i ≤ j
  · have hj : j = i + m * k := by omega
    rw [hj, hshift]
  · have hi : i = j + m * k := by omega
    rw [hi, hshift]

private lemma prod_rawFactor_ge {E S : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime ∧ 2 < p) (hS : S ⊆ E)
    (hbig : ∀ p ∈ E, p ∉ S → 360 ≤ p)
    (h : ℕ → ℕ) (hh : ∀ p ∈ S, 0 < h p ∧ 2 ^ (h p) % p = 1)
    {η : ℝ} (he : 0 ≤ η)
    (he' : η ≤ 1 - (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) - 1 / (2 * 358))
    (i j : ℕ) :
    η * (1 + ∑ p ∈ S, if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0) ≤
      ∏ p ∈ E, rawFactor p i j := by
  have hfac : ∏ p ∈ E, rawFactor p i j =
      (∏ p ∈ E, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) *
        (∏ p ∈ E, (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2))) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p hp => rawFactor_eq (hE p hp).2 i j
  rw [hfac]
  have hleft : η ≤ ∏ p ∈ E, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    have hu0 : ∀ p ∈ E, 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := fun p _ => by positivity
    have hu1 : ∀ p ∈ E, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      intro p hp
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hE p hp).2
      rw [div_le_one (by nlinarith)]
      nlinarith
    have hsplit : ∑ p ∈ E, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 =
        (∑ p ∈ E \ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) +
          (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) :=
      (sum_sdiff hS).symm
    have htail : ∑ p ∈ E \ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / (2 * 358) := by
      refine tail_sq_sum_le fun p hp => ?_
      have ⟨hpE, hpS⟩ := mem_sdiff.mp hp
      exact ⟨(hE p hpE).1, hbig p hpE hpS⟩
    have hweier := one_sub_sum_le_prod hu0 hu1
    linarith
  have hright : 1 + ∑ p ∈ S, (if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0) ≤
      ∏ p ∈ E, (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2)) := by
    have h1 : 1 + ∑ p ∈ S, (if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0) ≤
        ∏ p ∈ S, (1 + (if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0)) := by
      refine one_add_sum_le_prod fun p hp => ?_
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hE p (hS hp)).2
      split_ifs <;> positivity
    have h2 : ∏ p ∈ S, (1 + (if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0)) ≤
        ∏ p ∈ S, (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2)) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro p hp
        have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hE p (hS hp)).2
        split_ifs <;> positivity
      · intro p hp
        have hp2 : 2 < p := (hE p (hS hp)).2
        have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
        by_cases hd : h p ∣ Nat.dist i j
        · have hjeq := jump_mod_eq_of_dvd (by omega) (hh p hp).2 hd
          simp [hd, hjeq]
        · simp only [hd, ↓reduceIte, add_zero]
          have : 0 ≤ (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2) := by
            split_ifs <;> positivity
          linarith
    have h3 : ∏ p ∈ S, (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2)) ≤
        ∏ p ∈ E, (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2)) := by
      rw [← prod_sdiff hS]
      have hge1 : 1 ≤ ∏ p ∈ E \ S,
          (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2)) := by
        refine one_le_prod₀ fun p hp => ?_
        have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hE p (mem_sdiff.mp hp).1).2
        have : 0 ≤ (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2) := by
          split_ifs <;> positivity
        linarith
      have hge0 : 0 ≤ ∏ p ∈ S,
          (1 + (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2)) := by
        refine prod_nonneg fun p hp => ?_
        have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hE p (hS hp)).2
        have : 0 ≤ (if jump i % p = jump j % p then (1 : ℝ) else 0) / ((p : ℝ) - 2) := by
          split_ifs <;> positivity
        linarith
      exact le_mul_of_one_le_left hge0 hge1
    exact h1.trans (h2.trans h3)
  have hpos_sum : 0 ≤ 1 + ∑ p ∈ S, if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0 := by
    have : 0 ≤ ∑ p ∈ S, if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0 := by
      refine sum_nonneg fun p hp => ?_
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hE p (hS hp)).2
      split_ifs <;> positivity
    linarith
  exact mul_le_mul hleft hright hpos_sum (he.trans hleft)

private def lagTerm (b : ℕ → ℝ) (m d : ℕ) : ℝ :=
  if m ∣ d then b (d.gcd 360) else 0

private lemma lagTerm_nonneg {b : ℕ → ℝ} (hb : ∀ l, 0 ≤ b l) (m d : ℕ) :
    0 ≤ lagTerm b m d := by
  unfold lagTerm
  split_ifs
  · exact hb _
  · exact le_rfl

private lemma dvd_add_cancel_right {c x y : ℕ} (hy : c ∣ y) :
    c ∣ x + y ↔ c ∣ x := by
  obtain ⟨u, rfl⟩ := hy
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v - u, ?_⟩
    rw [Nat.mul_sub]
    omega
  · rintro ⟨v, rfl⟩
    exact ⟨v + u, by ring⟩

private lemma dvd_of_add_eq {c x y z : ℕ} (hz : c ∣ z) (hxy : x + y = z) (hx : c ∣ x) :
    c ∣ y := by
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨v, rfl⟩ := hx
  refine ⟨u - v, ?_⟩
  rw [Nat.mul_sub]
  omega

private lemma lagTerm_add_period (b : ℕ → ℝ) (m d k : ℕ) :
    lagTerm b m (d + 360 * m * k) = lagTerm b m d := by
  unfold lagTerm
  have hdvd : (m ∣ d + 360 * m * k) ↔ (m ∣ d) :=
    dvd_add_cancel_right ⟨360 * k, by ring⟩
  have hgcd : (d + 360 * m * k).gcd 360 = d.gcd 360 := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have h1 := Nat.gcd_dvd_left (d + 360 * m * k) 360
      have h2 := Nat.gcd_dvd_right (d + 360 * m * k) 360
      exact (dvd_add_cancel_right (dvd_trans h2 ⟨m * k, by ring⟩)).mp h1
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have h1 := Nat.gcd_dvd_left d 360
      have h2 := Nat.gcd_dvd_right d 360
      exact (dvd_add_cancel_right (dvd_trans h2 ⟨m * k, by ring⟩)).mpr h1
  by_cases hm : m ∣ d
  · simp [hdvd.mpr hm, hm, hgcd]
  · have hm' : ¬ (m ∣ d + 360 * m * k) := fun h => hm (hdvd.mp h)
    simp [hm', hm]

private lemma lagTerm_reflect (b : ℕ → ℝ) {m x y k : ℕ} (hxy : x + y = 360 * m * k) :
    lagTerm b m x = lagTerm b m y := by
  unfold lagTerm
  have hm_sum : m ∣ 360 * m * k := ⟨360 * k, by ring⟩
  have h360_sum : 360 ∣ 360 * m * k := ⟨m * k, by ring⟩
  have hdvd : (m ∣ x) ↔ (m ∣ y) :=
    ⟨dvd_of_add_eq hm_sum hxy, dvd_of_add_eq hm_sum (by omega : y + x = 360 * m * k)⟩
  have hgcd : x.gcd 360 = y.gcd 360 := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      exact dvd_of_add_eq (dvd_trans (Nat.gcd_dvd_right x 360) h360_sum) hxy (Nat.gcd_dvd_left x 360)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      exact dvd_of_add_eq (dvd_trans (Nat.gcd_dvd_right y 360) h360_sum)
        (by omega : y + x = 360 * m * k) (Nat.gcd_dvd_left y 360)
  by_cases hm : m ∣ x
  · simp [hm, hdvd.mp hm, hgcd]
  · have hm' : ¬ (m ∣ y) := fun h => hm (hdvd.mpr h)
    simp [hm, hm']

private lemma lagTerm_mod (b : ℕ → ℝ) (m d : ℕ) :
    lagTerm b m (d % (360 * m)) = lagTerm b m d := by
  conv_rhs => rw [← Nat.mod_add_div d (360 * m)]
  exact (lagTerm_add_period b m (d % (360 * m)) (d / (360 * m))).symm

private lemma sum_lagTerm_period (b : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ range (360 * m), lagTerm b m r = ∑ j ∈ range 360, b ((j * m).gcd 360) := by
  let img := (range 360).image (fun j => j * m)
  have hsub : img ⊆ range (360 * m) := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) hm)
  have hzero : ∀ r ∈ range (360 * m), r ∉ img → lagTerm b m r = 0 := by
    intro r hr hn
    unfold lagTerm
    have hnd : ¬ (m ∣ r) := by
      rintro ⟨j, rfl⟩
      apply hn
      refine mem_image.mpr ⟨j, mem_range.mpr ?_, mul_comm j m⟩
      by_contra hge
      have hle : 360 * m ≤ m * j := by
        rw [mul_comm 360 m]
        exact Nat.mul_le_mul_left m (by omega)
      have := mem_range.mp hr
      omega
    simp [hnd]
  rw [← sum_subset hsub hzero]
  have hinj : Set.InjOn (fun j => j * m) (range 360) :=
    fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_right hm h
  rw [sum_image hinj]
  refine sum_congr rfl fun j _ => ?_
  unfold lagTerm
  have hdvd : m ∣ j * m := ⟨j, mul_comm j m⟩
  simp [hdvd]

private lemma sum_lagTerm_block (b : ℕ → ℝ) {m : ℕ} (hm : 0 < m) (i q : ℕ) :
    ∑ u ∈ range (360 * m), lagTerm b m (Nat.dist i (q * (360 * m) + u + 1)) =
      ∑ j ∈ range 360, b ((j * m).gcd 360) := by
  let D := 360 * m
  have hD : 0 < D := by dsimp [D]; positivity
  let c := (i + D - 1) % D
  have hc : c < D := Nat.mod_lt _ hD
  have hpoint : ∀ u ∈ range D,
      lagTerm b m (Nat.dist i (q * D + u + 1)) = lagTerm b m ((c + D - u) % D) := by
    intro u hu
    have huD : u < D := mem_range.mp hu
    have h1 : lagTerm b m (Nat.dist i (q * D + u + 1)) = lagTerm b m (i + D - (u + 1)) := by
      unfold Nat.dist
      by_cases hij : q * D + u + 1 ≤ i
      · have heq : i + D - (u + 1) =
            ((i - (q * D + u + 1)) + ((q * D + u + 1) - i)) + D * (q + 1) := by
          rw [Nat.mul_add, Nat.mul_one, mul_comm D q]
          omega
        rw [heq]
        exact (lagTerm_add_period b m _ _).symm
      · have heq : (i + D - (u + 1)) + ((i - (q * D + u + 1)) + ((q * D + u + 1) - i)) =
            D * (q + 1) := by
          rw [Nat.mul_add, Nat.mul_one, mul_comm D q]
          omega
        exact (lagTerm_reflect b heq).symm
    have h2 : lagTerm b m (i + D - (u + 1)) = lagTerm b m ((c + D - u) % D) := by
      rw [lagTerm_mod]
      have hdiv := Nat.mod_add_div (i + D - 1) D
      change c + D * ((i + D - 1) / D) = i + D - 1 at hdiv
      have heq : (c + D - u) + D * ((i + D - 1) / D) = (i + D - (u + 1)) + D * 1 := by
        rw [Nat.mul_one]
        omega
      have ha := lagTerm_add_period b m (c + D - u) ((i + D - 1) / D)
      have hb' := lagTerm_add_period b m (i + D - (u + 1)) 1
      change lagTerm b m (i + D - (u + 1)) = lagTerm b m (c + D - u)
      rw [← hb', ← heq, ha]
    exact h1.trans h2
  have hbij : ∑ u ∈ range D, lagTerm b m ((c + D - u) % D) =
      ∑ r ∈ range D, lagTerm b m r := by
    let φ : ℕ → ℕ := fun u => (c + D - u) % D
    have hφ_mem : ∀ u < D, φ u < D := fun u _ => Nat.mod_lt _ hD
    have hφ_inv : ∀ u < D, φ (φ u) = u := by
      intro u hu
      by_cases huc : u ≤ c
      · have hstep1 : φ u = c - u := by
          dsimp [φ]
          have he : c + D - u = (c - u) + D * 1 := by omega
          rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hstep1]
        dsimp [φ]
        have he2 : c + D - (c - u) = u + D * 1 := by omega
        rw [he2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
      · have hstep1 : φ u = c + D - u := by
          dsimp [φ]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hstep1]
        dsimp [φ]
        rw [show c + D - (c + D - u) = u by omega, Nat.mod_eq_of_lt hu]
    refine sum_bij' (fun u _ => φ u) (fun r _ => φ r) ?_ ?_ ?_ ?_ ?_
    · intro u hu; exact mem_range.mpr (hφ_mem u (mem_range.mp hu))
    · intro r hr; exact mem_range.mpr (hφ_mem r (mem_range.mp hr))
    · intro u hu; exact hφ_inv u (mem_range.mp hu)
    · intro r hr; exact hφ_inv r (mem_range.mp hr)
    · intro u _; rfl
  calc ∑ u ∈ range D, lagTerm b m (Nat.dist i (q * D + u + 1))
      = ∑ u ∈ range D, lagTerm b m ((c + D - u) % D) := sum_congr rfl hpoint
    _ = ∑ r ∈ range D, lagTerm b m r := hbij
    _ = ∑ j ∈ range 360, b ((j * m).gcd 360) := sum_lagTerm_period b hm

private lemma sum_blocks (f : ℕ → ℝ) (D : ℕ) :
    ∀ Q : ℕ, ∑ j ∈ Icc 1 (Q * D), f j = ∑ q ∈ range Q, ∑ u ∈ range D, f (q * D + u + 1)
  | 0 => by simp
  | Q + 1 => by
    rw [sum_range_succ, ← sum_blocks f D Q]
    have hdisj : Disjoint (Icc 1 (Q * D)) (Icc (Q * D + 1) (Q * D + D)) :=
      disjoint_left.mpr fun x h1 h2 => by simp only [mem_Icc] at h1 h2; omega
    have hunion : Icc 1 ((Q + 1) * D) = Icc 1 (Q * D) ∪ Icc (Q * D + 1) (Q * D + D) := by
      ext x
      simp only [mem_union, mem_Icc, Nat.add_mul, one_mul]
      omega
    rw [hunion, sum_union hdisj]
    congr 1
    refine sum_bij' (fun j _ => j - (Q * D + 1)) (fun u _ => Q * D + u + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
    · intro u hu; simp only [mem_Icc, mem_range] at hu ⊢; omega
    · intro j hj; simp only [mem_Icc] at hj; omega
    · intro u hu; simp only [mem_range] at hu; omega
    · intro j hj; simp only [mem_Icc] at hj; congr 1; omega

private lemma avg_lower (b : ℕ → ℝ) (hb : ∀ l, 0 ≤ b l) {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop,
      (∑ j ∈ range 360, b ((j * m).gcd 360)) / ((m : ℝ) * 360) - δ ≤
        (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b m (Nat.dist i j) := by
  let D := 360 * m
  have hD : 0 < D := by dsimp [D]; positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let S_per := ∑ j ∈ range 360, b ((j * m).gcd 360)
  have hS0 : 0 ≤ S_per := sum_nonneg fun j _ => hb _
  let L₀ := Nat.ceil ((S_per + 1) / δ) + 1
  refine eventually_atTop.mpr ⟨L₀, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := by dsimp [L₀] at hL; omega
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  let Q := L / D
  have hQD : Q * D ≤ L := Nat.div_mul_le_self L D
  have hinner : ∀ i ∈ Icc 1 L,
      (Q : ℝ) * S_per ≤ ∑ j ∈ Icc 1 L, lagTerm b m (Nat.dist i j) := by
    intro i _
    have hsub : Icc 1 (Q * D) ⊆ Icc 1 L := fun j hj =>
      mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hQD⟩
    calc (Q : ℝ) * S_per
        = ∑ _q ∈ range Q, S_per := by rw [sum_const, card_range, nsmul_eq_mul]
      _ = ∑ q ∈ range Q, ∑ u ∈ range D, lagTerm b m (Nat.dist i (q * D + u + 1)) :=
          sum_congr rfl fun q _ => (sum_lagTerm_block b hm i q).symm
      _ = ∑ j ∈ Icc 1 (Q * D), lagTerm b m (Nat.dist i j) := (sum_blocks (fun j => lagTerm b m (Nat.dist i j)) D Q).symm
      _ ≤ ∑ j ∈ Icc 1 L, lagTerm b m (Nat.dist i j) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => lagTerm_nonneg hb m _)
  have hdouble : ((Q : ℝ) / (L : ℝ)) * S_per ≤
      (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b m (Nat.dist i j) := by
    have hsum := sum_le_sum hinner
    rw [sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (L : ℝ)⁻¹ ^ 2 by positivity)
    have heq : (L : ℝ)⁻¹ ^ 2 * ((L : ℝ) * ((Q : ℝ) * S_per)) = ((Q : ℝ) / (L : ℝ)) * S_per := by
      field_simp [hLR.ne']
    linarith
  have hQL : 1 / (D : ℝ) - 1 / (L : ℝ) ≤ (Q : ℝ) / (L : ℝ) := by
    have hrem : L % D < D := Nat.mod_lt L hD
    have hdiv : L % D + D * Q = L := Nat.mod_add_div L D
    have hle : L ≤ D * Q + D := by omega
    have hleR : (L : ℝ) ≤ (D : ℝ) * (Q : ℝ) + (D : ℝ) := by exact_mod_cast hle
    have h1 : 1 / (D : ℝ) - 1 / (L : ℝ) = ((L : ℝ) - (D : ℝ)) / ((D : ℝ) * (L : ℝ)) := by
      field_simp [hDR.ne', hLR.ne']
    have h2 : (Q : ℝ) / (L : ℝ) = ((D : ℝ) * (Q : ℝ)) / ((D : ℝ) * (L : ℝ)) := by
      field_simp [hDR.ne', hLR.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have herr : S_per / (L : ℝ) ≤ δ := by
    have hceil : Nat.ceil ((S_per + 1) / δ) ≤ L := by dsimp [L₀] at hL; omega
    have h1 : (S_per + 1) / δ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : S_per + 1 ≤ (L : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    exact (div_le_iff₀ hLR).mpr (by linarith)
  have hDcast : (D : ℝ) = (m : ℝ) * 360 := by dsimp [D]; push_cast; ring
  have hstep := mul_le_mul_of_nonneg_right hQL hS0
  have halg : (1 / (D : ℝ) - 1 / (L : ℝ)) * S_per = S_per / ((m : ℝ) * 360) - S_per / (L : ℝ) := by
    rw [hDcast]
    ring
  linarith

private lemma eventually_finset_all {P : ℕ → ℕ → Prop} (T : Finset ℕ)
    (hT : ∀ p ∈ T, ∀ᶠ L : ℕ in atTop, P p L) :
    ∀ᶠ L : ℕ in atTop, ∀ p ∈ T, P p L := by
  induction T using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hp => by simp at hp
  | @insert a s ha ih =>
    have ha' := hT a (mem_insert_self a s)
    have hs' := ih fun p hp => hT p (mem_insert_of_mem hp)
    refine (ha'.and hs').mono fun L ⟨hLa, hLs⟩ p hp => ?_
    rcases mem_insert.mp hp with rfl | hps
    · exact hLa
    · exact hLs p hps

theorem lower {E S : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime ∧ 2 < p) (hS : S ⊆ E)
    (hbig : ∀ p ∈ E, p ∉ S → 360 ≤ p)
    (b : ℕ → ℝ) (hb : ∀ l, 0 ≤ b l)
    (h : ℕ → ℕ) (hh : ∀ p ∈ S, 0 < h p ∧ 2 ^ (h p) % p = 1)
    {η : ℝ} (he : 0 ≤ η)
    (he' : η ≤ 1 - (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) - 1 / (2 * 358))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      η * ((∑ j ∈ range 360, b (j.gcd 360)) / 360 +
        ∑ p ∈ S, (∑ j ∈ range 360, b ((j * h p).gcd 360)) /
            ((h p : ℝ) * 360 * ((p : ℝ) - 2))) - ε ≤
      (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        b ((Nat.dist i j).gcd 360) * ∏ p ∈ E, rawFactor p i j := by
  let C : ℝ := 1 + ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)
  have hcoeff_nn : ∀ p ∈ S, 0 ≤ (1 : ℝ) / ((p : ℝ) - 2) := by
    intro p hp
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hE p (hS hp)).2
    positivity
  have hC : 0 < C := by
    have := sum_nonneg hcoeff_nn
    dsimp [C]
    linarith
  let δ : ℝ := ε / ((η + 1) * C)
  have hδ : 0 < δ := div_pos hε (mul_pos (by linarith) hC)
  have hbase := avg_lower b hb (by decide : 0 < 1) hδ
  have hsupp : ∀ᶠ L : ℕ in atTop, ∀ p ∈ S,
      (∑ j ∈ range 360, b ((j * h p).gcd 360)) / ((h p : ℝ) * 360) - δ ≤
        (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b (h p) (Nat.dist i j) :=
    eventually_finset_all S fun p hp => avg_lower b hb (hh p hp).1 hδ
  refine (hbase.and hsupp).mono fun L ⟨hL1, hLS⟩ => ?_
  let A1 : ℝ := (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, b ((Nat.dist i j).gcd 360)
  let Ap (p : ℕ) : ℝ :=
    (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b (h p) (Nat.dist i j)
  have hA1 : (∑ j ∈ range 360, b (j.gcd 360)) / 360 - δ ≤ A1 := by
    simpa only [A1, mul_one, Nat.cast_one, one_mul, lagTerm, one_dvd, ↓reduceIte] using hL1
  have hAp : ∀ p ∈ S,
      (∑ j ∈ range 360, b ((j * h p).gcd 360)) / ((h p : ℝ) * 360 * ((p : ℝ) - 2)) -
          δ * ((1 : ℝ) / ((p : ℝ) - 2)) ≤
        ((1 : ℝ) / ((p : ℝ) - 2)) * Ap p := by
    intro p hp
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (hE p (hS hp)).2
    have hhpR : (0 : ℝ) < (h p : ℝ) := by exact_mod_cast (hh p hp).1
    have hm := mul_le_mul_of_nonneg_left (hLS p hp) (hcoeff_nn p hp)
    have heq : ((1 : ℝ) / ((p : ℝ) - 2)) *
        ((∑ j ∈ range 360, b ((j * h p).gcd 360)) / ((h p : ℝ) * 360) - δ) =
        (∑ j ∈ range 360, b ((j * h p).gcd 360)) / ((h p : ℝ) * 360 * ((p : ℝ) - 2)) -
          δ * ((1 : ℝ) / ((p : ℝ) - 2)) := by
      have hne1 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hne2 : (h p : ℝ) * 360 ≠ 0 := by positivity
      field_simp [hne1, hne2]
    dsimp only [Ap]
    linarith
  have hsum_p := sum_le_sum hAp
  rw [sum_sub_distrib, ← mul_sum] at hsum_p
  have hcomb : ((∑ j ∈ range 360, b (j.gcd 360)) / 360 +
      ∑ p ∈ S, (∑ j ∈ range 360, b ((j * h p).gcd 360)) / ((h p : ℝ) * 360 * ((p : ℝ) - 2))) -
        δ * C ≤ A1 + ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * Ap p := by
    dsimp only [C]
    linarith
  have hpoint_ij : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc 1 L,
      η * (b ((Nat.dist i j).gcd 360) +
          ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j)) ≤
        b ((Nat.dist i j).gcd 360) * ∏ p ∈ E, rawFactor p i j := by
    intro i _ j _
    have hpr := prod_rawFactor_ge hE hS hbig h hh he he' i j
    have hmul := mul_le_mul_of_nonneg_left hpr (hb ((Nat.dist i j).gcd 360))
    have hrew : b ((Nat.dist i j).gcd 360) *
        (η * (1 + ∑ p ∈ S, if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0)) =
        η * (b ((Nat.dist i j).gcd 360) +
          ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j)) := by
      have hterm : ∑ p ∈ S, b ((Nat.dist i j).gcd 360) *
            (if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0) =
          ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j) := by
        refine sum_congr rfl fun p _ => ?_
        unfold lagTerm
        split_ifs <;> ring
      calc b ((Nat.dist i j).gcd 360) *
            (η * (1 + ∑ p ∈ S, if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0))
          = η * (b ((Nat.dist i j).gcd 360) +
              b ((Nat.dist i j).gcd 360) *
                ∑ p ∈ S, if h p ∣ Nat.dist i j then (1 : ℝ) / ((p : ℝ) - 2) else 0) := by ring
        _ = η * (b ((Nat.dist i j).gcd 360) +
              ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j)) := by
            rw [mul_sum, hterm]
    linarith
  have hswap : (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        η * (b ((Nat.dist i j).gcd 360) +
          ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j)) =
      η * (A1 + ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * Ap p) := by
    have hs1 : (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
          ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j)) =
        ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) *
          (∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b (h p) (Nat.dist i j)) := by
      calc _ = ∑ i ∈ Icc 1 L, ∑ p ∈ S, ∑ j ∈ Icc 1 L,
                ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j) :=
              sum_congr rfl fun i _ => sum_comm
        _ = ∑ p ∈ S, ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
                ((1 : ℝ) / ((p : ℝ) - 2)) * lagTerm b (h p) (Nat.dist i j) := sum_comm
        _ = _ := sum_congr rfl fun p _ => by simp only [← mul_sum]
    simp only [← mul_sum, sum_add_distrib, hs1]
    dsimp only [A1, Ap]
    have hpull : (L : ℝ)⁻¹ ^ 2 *
        (∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) *
          ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b (h p) (Nat.dist i j)) =
        ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) *
          ((L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b (h p) (Nat.dist i j)) := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring
    calc (L : ℝ)⁻¹ ^ 2 * (η * ((∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, b ((Nat.dist i j).gcd 360)) +
          ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) *
            ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b (h p) (Nat.dist i j)))
        = η * ((L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, b ((Nat.dist i j).gcd 360) +
            (L : ℝ)⁻¹ ^ 2 * ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) *
              ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, lagTerm b (h p) (Nat.dist i j)) := by ring
      _ = _ := by rw [hpull]
  have hrhs : η * (A1 + ∑ p ∈ S, ((1 : ℝ) / ((p : ℝ) - 2)) * Ap p) ≤
      (L : ℝ)⁻¹ ^ 2 * ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L,
        b ((Nat.dist i j).gcd 360) * ∏ p ∈ E, rawFactor p i j := by
    rw [← hswap]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i hi => sum_le_sum fun j hj => hpoint_ij i hi j hj)
      (by positivity)
  have heps : η * (δ * C) ≤ ε := by
    have hδC : δ * C = ε / (η + 1) := by
      dsimp [δ]
      have hne : η + 1 ≠ 0 := by linarith
      field_simp [hC.ne', hne]
    rw [hδC]
    have hrat : η / (η + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hrat hε.le
    have heq : η * (ε / (η + 1)) = ε * (η / (η + 1)) := by ring
    linarith
  have hmul_eta := mul_le_mul_of_nonneg_left hcomb he
  linarith

end Lin2.Wheel

end
