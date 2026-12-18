import Mathlib

private lemma mx4_not_dvd_of_coprime {p x W : ℕ} (hp : p.Prime) (hpW : p ∣ W)
    (hcop : Nat.Coprime x W) : ¬ (p ∣ x) := by
  intro hpx
  have h1 : p ∣ Nat.gcd x W := Nat.dvd_gcd hpx hpW
  rw [hcop.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

private lemma mx4_coprime_of_forall_prime {x W : ℕ} (hW : 0 < W)
    (h : ∀ p ∈ W.primeFactors, ¬ (p ∣ x)) : Nat.Coprime x W := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g := Nat.gcd x W
  have hp : g.minFac.Prime := Nat.minFac_prime hne
  have hpx : g.minFac ∣ x := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left x W)
  have hpW : g.minFac ∣ W := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right x W)
  exact h g.minFac (Nat.mem_primeFactors.mpr ⟨hp, hpW, hW.ne'⟩) hpx

private lemma mx4_zmod_sub1 {p W n a : ℕ} (hW : 0 < W) (hpW : p ∣ W) (ha : a < W) :
    ((n + 2 * W - a : ℕ) : ZMod p) = (n : ZMod p) - (a : ZMod p) := by
  have hle1 : a ≤ n + 2 * W := by omega
  have hpW0 : (W : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff W p).mpr hpW
  have h1nat : (n + 2 * W - a) + a = n + 2 * W := Nat.sub_add_cancel hle1
  have h1c : ((n + 2 * W - a : ℕ) : ZMod p) + (a : ZMod p) = (n : ZMod p) + 2 * (W : ZMod p) := by
    have hc : (((n + 2 * W - a) + a : ℕ) : ZMod p) = ((n + 2 * W : ℕ) : ZMod p) := by rw [h1nat]
    push_cast at hc
    exact hc
  rw [hpW0, mul_zero, add_zero] at h1c
  exact eq_sub_of_add_eq h1c

private lemma mx4_zmod_sub2 {p W n a d : ℕ} (hW : 0 < W) (hpW : p ∣ W) (ha : a < W) :
    ((n + 2 * W - a - d % W : ℕ) : ZMod p) = (n : ZMod p) - (a : ZMod p) - (d : ZMod p) := by
  have hd_lt : d % W < W := Nat.mod_lt d hW
  have hle2 : d % W ≤ n + 2 * W - a := by omega
  have hpW0 : (W : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff W p).mpr hpW
  have hdmod : ((d % W : ℕ) : ZMod p) = (d : ZMod p) := by
    have hdiv : W * (d / W) + d % W = d := Nat.div_add_mod d W
    have hc : ((W * (d / W) + d % W : ℕ) : ZMod p) = (d : ZMod p) := by rw [hdiv]
    push_cast at hc
    rw [hpW0, zero_mul, zero_add] at hc
    exact hc
  have h1 := mx4_zmod_sub1 (n := n) hW hpW ha
  have h2nat : (n + 2 * W - a - d % W) + d % W = n + 2 * W - a := Nat.sub_add_cancel hle2
  have h2c : ((n + 2 * W - a - d % W : ℕ) : ZMod p) + ((d % W : ℕ) : ZMod p) =
      ((n + 2 * W - a : ℕ) : ZMod p) := by
    have hc : (((n + 2 * W - a - d % W) + d % W : ℕ) : ZMod p) =
        ((n + 2 * W - a : ℕ) : ZMod p) := by rw [h2nat]
    push_cast at hc
    exact hc
  rw [hdmod, h1] at h2c
  exact eq_sub_of_add_eq h2c

private lemma mx4_exists_good_zmod {p n d : ℕ} (hp : p.Prime)
    (hn : Even n) (hd : Even d) (h3 : 3 ∣ n ∨ 3 ∣ d) :
    ∃ r : ZMod p, r ≠ 0 ∧ r + (d : ZMod p) ≠ 0 ∧
      (n : ZMod p) - r ≠ 0 ∧ (n : ZMod p) - r - (d : ZMod p) ≠ 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨kn, rfl⟩ := hn
    obtain ⟨kd, rfl⟩ := hd
    refine ⟨1, by decide, ?_, ?_, ?_⟩
    · have h2 : ((kd + kd : ℕ) : ZMod 2) = 0 := by
        rw [(ZMod.natCast_eq_zero_iff _ 2).mpr ⟨kd, by omega⟩]
      rw [h2]
      decide
    · have h2 : ((kn + kn : ℕ) : ZMod 2) = 0 := by
        rw [(ZMod.natCast_eq_zero_iff _ 2).mpr ⟨kn, by omega⟩]
      rw [h2]
      decide
    · have hn2 : ((kn + kn : ℕ) : ZMod 2) = 0 := by
        rw [(ZMod.natCast_eq_zero_iff _ 2).mpr ⟨kn, by omega⟩]
      have hd2 : ((kd + kd : ℕ) : ZMod 2) = 0 := by
        rw [(ZMod.natCast_eq_zero_iff _ 2).mpr ⟨kd, by omega⟩]
      rw [hn2, hd2]
      decide
  · have hmem : ∃ r : ZMod p, r ∉ ({0, -(d : ZMod p), (n : ZMod p),
        (n : ZMod p) - (d : ZMod p)} : Finset (ZMod p)) := by
      classical
      by_cases hp3 : p = 3
      · subst hp3
        rcases h3 with h3n | h3d
        · have hn0 : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr h3n
          set bad3 : Finset (ZMod 3) := {0, -(d : ZMod 3)}
          have hcard : bad3.card < (Finset.univ : Finset (ZMod 3)).card := by
            have h1 : bad3.card ≤ 2 := Finset.card_le_two
            have h2 : (Finset.univ : Finset (ZMod 3)).card = 3 := by
              rw [Finset.card_univ, ZMod.card]
            omega
          obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          refine ⟨r, ?_⟩
          simp only [bad3, Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
          rw [hn0, zero_sub]
          exact ⟨hr.1, hr.2, hr.1, hr.2⟩
        · have hd0 : (d : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff d 3).mpr h3d
          set bad3 : Finset (ZMod 3) := {0, (n : ZMod 3)}
          have hcard : bad3.card < (Finset.univ : Finset (ZMod 3)).card := by
            have h1 : bad3.card ≤ 2 := Finset.card_le_two
            have h2 : (Finset.univ : Finset (ZMod 3)).card = 3 := by
              rw [Finset.card_univ, ZMod.card]
            omega
          obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          refine ⟨r, ?_⟩
          simp only [bad3, Finset.mem_insert, Finset.mem_singleton, not_or] at hr ⊢
          rw [hd0, neg_zero, sub_zero]
          exact ⟨hr.1, hr.1, hr.2, hr.2⟩
      · have hp4 : p ≠ 4 := by
          intro h4
          subst h4
          exact absurd hp (by decide)
        have hp5 : 5 ≤ p := by
          have := hp.two_le
          omega
        set bad : Finset (ZMod p) := {0, -(d : ZMod p), (n : ZMod p), (n : ZMod p) - (d : ZMod p)}
        have hbad : bad.card ≤ 4 := by
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
        have hcard : bad.card < (Finset.univ : Finset (ZMod p)).card := by
          rw [Finset.card_univ, ZMod.card]
          omega
        obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        exact ⟨r, hr⟩
    obtain ⟨r, hr⟩ := hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rcases hr with ⟨hr0, hrd, hrn, hrnd⟩
    refine ⟨r, hr0, ?_, ?_, ?_⟩
    · intro h
      exact hrd (eq_neg_of_add_eq_zero_left h)
    · exact sub_ne_zero.mpr (Ne.symm hrn)
    · intro h
      apply hrnd
      linear_combination -h

private lemma mx4_cast_eq_of_modEq {x y p : ℕ} (h : x ≡ y [MOD p]) :
    (x : ZMod p) = (y : ZMod p) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hxy : x = y := Nat.modEq_zero_iff.mp h
    rw [hxy]
  · have hp0' : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
    have hmod : x % p = y % p := h
    have hx : p * (x / p) + x % p = x := Nat.div_add_mod x p
    have hy : p * (y / p) + y % p = y := Nat.div_add_mod y p
    have hcx : ((p * (x / p) + x % p : ℕ) : ZMod p) = (x : ZMod p) := by rw [hx]
    have hcy : ((p * (y / p) + y % p : ℕ) : ZMod p) = (y : ZMod p) := by rw [hy]
    push_cast at hcx hcy
    rw [hp0', zero_mul, zero_add] at hcx hcy
    rw [← hcx, ← hcy, hmod]

private lemma mx4_crt_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (r : ∀ p : ℕ, ZMod p) :
    ∃ a : ℕ, ∀ p ∈ S, (a : ZMod p) = r p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    obtain ⟨a₀, ha₀⟩ := ih hS'
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hq (hS' p hp)).mpr (fun h => hqS (h ▸ hp))
    have : NeZero q := ⟨hq.ne_zero⟩
    set crt := Nat.chineseRemainder hcop (r q).val a₀
    refine ⟨crt.1, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with hpq | hpS
    · subst hpq
      have hm : crt.1 ≡ (r p).val [MOD p] := crt.2.1
      rw [mx4_cast_eq_of_modEq hm, ZMod.natCast_zmod_val]
    · have hdvd : p ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem _ hpS
      have hm : crt.1 ≡ a₀ [MOD p] := crt.2.2.of_dvd hdvd
      rw [mx4_cast_eq_of_modEq hm, ha₀ p hpS]

theorem Conjectures.TriangleLogSaving.Mx4 : (open scoped Classical in
∀ (W n : ℕ) (D : Finset ℕ), 0 < W → 6 ∣ W → Even n → (∀ d ∈ D, 0 < d) →
((∃ d ∈ D, ∃ a < W, Nat.Coprime a W ∧ Nat.Coprime (a+d) W ∧
  Nat.Coprime (n+2*W-a) W ∧ Nat.Coprime (n+2*W-a-d % W) W) ↔
 (∃ d ∈ D, Even d ∧ (3 ∣ n ∨ 3 ∣ d)))) := by
  intro W n D hW h6W hn_even _
  constructor
  · rintro ⟨d, hdD, a, _, hca, hcad, hcn1, hcn2⟩
    have h2W : 2 ∣ W := (by decide : 2 ∣ 6).trans h6W
    have h3W : 3 ∣ W := (by decide : 3 ∣ 6).trans h6W
    have h2a : ¬ (2 ∣ a) := mx4_not_dvd_of_coprime Nat.prime_two h2W hca
    have h2ad : ¬ (2 ∣ a + d) := mx4_not_dvd_of_coprime Nat.prime_two h2W hcad
    have hd_even : Even d := ⟨d / 2, by omega⟩
    have h3a : ¬ (3 ∣ a) := mx4_not_dvd_of_coprime Nat.prime_three h3W hca
    have h3ad : ¬ (3 ∣ a + d) := mx4_not_dvd_of_coprime Nat.prime_three h3W hcad
    have h3n1 : ¬ (3 ∣ n + 2 * W - a) := mx4_not_dvd_of_coprime Nat.prime_three h3W hcn1
    have h3n2 : ¬ (3 ∣ n + 2 * W - a - d % W) := mx4_not_dvd_of_coprime Nat.prime_three h3W hcn2
    have ha_lt : a < W := ‹a < W›
    have h3 : 3 ∣ n ∨ 3 ∣ d := by
      have ha3 : (a : ZMod 3) ≠ 0 := fun hz => h3a ((ZMod.natCast_eq_zero_iff a 3).mp hz)
      have had3 : ((a + d : ℕ) : ZMod 3) ≠ 0 :=
        fun hz => h3ad ((ZMod.natCast_eq_zero_iff (a + d) 3).mp hz)
      push_cast at had3
      have hn13 : (n : ZMod 3) - (a : ZMod 3) ≠ 0 := by
        rw [← mx4_zmod_sub1 (n := n) hW h3W ha_lt]
        exact fun hz => h3n1 ((ZMod.natCast_eq_zero_iff (n + 2 * W - a) 3).mp hz)
      have hn23 : (n : ZMod 3) - (a : ZMod 3) - (d : ZMod 3) ≠ 0 := by
        rw [← mx4_zmod_sub2 (n := n) (d := d) hW h3W ha_lt]
        exact fun hz => h3n2 ((ZMod.natCast_eq_zero_iff (n + 2 * W - a - d % W) 3).mp hz)
      have h3z : (n : ZMod 3) = 0 ∨ (d : ZMod 3) = 0 := by
        have hfin : ∀ x y z : ZMod 3, y ≠ 0 → y + z ≠ 0 → x - y ≠ 0 → x - y - z ≠ 0 →
            x = 0 ∨ z = 0 := by decide
        exact hfin (n : ZMod 3) (a : ZMod 3) (d : ZMod 3) ha3 had3 hn13 hn23
      rcases h3z with hxz | hdz
      · exact Or.inl ((ZMod.natCast_eq_zero_iff n 3).mp hxz)
      · exact Or.inr ((ZMod.natCast_eq_zero_iff d 3).mp hdz)
    exact ⟨d, hdD, hd_even, h3⟩
  · rintro ⟨d, hdD, hd_even, h3⟩
    have hr_ex : ∀ p : ℕ, ∃ r : ZMod p,
        p ∈ W.primeFactors → r ≠ 0 ∧ r + (d : ZMod p) ≠ 0 ∧
          (n : ZMod p) - r ≠ 0 ∧ (n : ZMod p) - r - (d : ZMod p) ≠ 0 := by
      intro p
      by_cases hp : p ∈ W.primeFactors
      · obtain ⟨hp_prime, _, _⟩ := Nat.mem_primeFactors.mp hp
        obtain ⟨r, hr⟩ := mx4_exists_good_zmod hp_prime hn_even hd_even h3
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun h => absurd h hp⟩
    let r : ∀ p : ℕ, ZMod p := fun p => Classical.choose (hr_ex p)
    have hr_spec : ∀ p ∈ W.primeFactors,
        r p ≠ 0 ∧ r p + (d : ZMod p) ≠ 0 ∧
          (n : ZMod p) - r p ≠ 0 ∧ (n : ZMod p) - r p - (d : ZMod p) ≠ 0 :=
      fun p hp => Classical.choose_spec (hr_ex p) hp
    obtain ⟨a₀, ha₀⟩ := mx4_crt_primes W.primeFactors
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) r
    set a := a₀ % W
    have ha_lt : a < W := Nat.mod_lt a₀ hW
    have ha_mod : ∀ p ∈ W.primeFactors, (a : ZMod p) = r p := by
      intro p hp
      have hpW : p ∣ W := (Nat.mem_primeFactors.mp hp).2.1
      have hdiv : W * (a₀ / W) + a = a₀ := Nat.div_add_mod a₀ W
      have hc : ((W * (a₀ / W) + a : ℕ) : ZMod p) = (a₀ : ZMod p) := by rw [hdiv]
      push_cast at hc
      have hpW0 : (W : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff W p).mpr hpW
      rw [hpW0, zero_mul, zero_add] at hc
      exact hc.trans (ha₀ p hp)
    refine ⟨d, hdD, a, ha_lt, ?_, ?_, ?_, ?_⟩
    · refine mx4_coprime_of_forall_prime hW fun p hp hpdvd => ?_
      have hz : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpdvd
      rw [ha_mod p hp] at hz
      exact (hr_spec p hp).1 hz
    · refine mx4_coprime_of_forall_prime hW fun p hp hpdvd => ?_
      have hz : ((a + d : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a + d) p).mpr hpdvd
      push_cast at hz
      rw [ha_mod p hp] at hz
      exact (hr_spec p hp).2.1 hz
    · refine mx4_coprime_of_forall_prime hW fun p hp hpdvd => ?_
      have hpW : p ∣ W := (Nat.mem_primeFactors.mp hp).2.1
      have hz : ((n + 2 * W - a : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (n + 2 * W - a) p).mpr hpdvd
      rw [mx4_zmod_sub1 hW hpW ha_lt, ha_mod p hp] at hz
      exact (hr_spec p hp).2.2.1 hz
    · refine mx4_coprime_of_forall_prime hW fun p hp hpdvd => ?_
      have hpW : p ∣ W := (Nat.mem_primeFactors.mp hp).2.1
      have hz : ((n + 2 * W - a - d % W : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (n + 2 * W - a - d % W) p).mpr hpdvd
      rw [mx4_zmod_sub2 hW hpW ha_lt, ha_mod p hp] at hz
      exact (hr_spec p hp).2.2.2 hz
