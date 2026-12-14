import Conjectures.Goldbach.Ogp12DiagonalWeighted.Euler

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

def solutions (a b q c : ℕ) := (range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form a b z.1 z.2 % q = c % q

lemma mem_solutions {a b q c : ℕ} {z : ℕ × ℕ} : z ∈ solutions a b q c ↔
    (z.1 < q ∧ z.2 < q) ∧ z.1.Coprime q ∧ Nat.ModEq q (form a b z.1 z.2) c := by
  simp only [solutions, mem_filter, mem_product, mem_range, Nat.ModEq]

def residue (q : ℕ) (z : ℕ × ℕ) := (z.1 % q, z.2 % q)

lemma mem_residue {a b q c : ℕ} (hq : 0 < q) (z : ℕ × ℕ) :
    residue q z ∈ solutions a b q c ↔ z.1.Coprime q ∧ Nat.ModEq q (form a b z.1 z.2) c := by
  have hx : Nat.ModEq q (z.1 % q) z.1 := Nat.mod_mod _ _
  have hy : Nat.ModEq q (z.2 % q) z.2 := Nat.mod_mod _ _
  have he : Nat.ModEq q (form a b (z.1 % q) (z.2 % q)) (form a b z.1 z.2) :=
    ((hx.pow 2).mul_left a).add ((hy.pow 2).mul_left b)
  simp only [mem_solutions, residue, Nat.mod_lt _ hq, true_and, Nat.Coprime, hx.gcd_eq]
  exact and_congr_right fun _ => ⟨he.symm.trans, he.trans⟩

theorem conic_mul {a b q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hc : q₁.Coprime q₂) (c : ℕ) :
    conic a b (q₁ * q₂) c = conic a b q₁ c * conic a b q₂ c := by
  change (solutions a b (q₁ * q₂) c).card = (solutions a b q₁ c).card * (solutions a b q₂ c).card
  rw [← card_product]
  have hmem (z : ℕ × ℕ) (hz : z.1 < q₁ * q₂ ∧ z.2 < q₁ * q₂) :
      (residue q₁ z, residue q₂ z) ∈ solutions a b q₁ c ×ˢ solutions a b q₂ c ↔
        z ∈ solutions a b (q₁ * q₂) c := by
    rw [mem_product, mem_residue hq₁, mem_residue hq₂, mem_solutions, and_iff_right hz,
      Nat.coprime_mul_iff_right, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact and_and_and_comm
  refine card_bij (fun z _ => (residue q₁ z, residue q₂ z))
    (fun z hz => (hmem z (mem_solutions.mp hz).1).mpr hz) ?_ ?_
  · intro z hz w hw he
    obtain ⟨⟨hz₁, hz₂⟩, _⟩ := mem_solutions.mp hz
    obtain ⟨⟨hw₁, hw₂⟩, _⟩ := mem_solutions.mp hw
    simp only [residue, Prod.mk.injEq] at he
    exact Prod.ext (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨he.1.1, he.2.1⟩).eq_of_lt_of_lt hz₁ hw₁)
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨he.1.2, he.2.2⟩).eq_of_lt_of_lt hz₂ hw₂)
  · rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    obtain ⟨⟨hu₁, hu₂⟩, _⟩ := mem_solutions.mp hu
    obtain ⟨⟨hv₁, hv₂⟩, _⟩ := mem_solutions.mp hv
    let x := Nat.chineseRemainder hc u.1 v.1
    let y := Nat.chineseRemainder hc u.2 v.2
    have he : (residue q₁ (x.val, y.val), residue q₂ (x.val, y.val)) = (u, v) := by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · exact Eq.trans x.property.1 (Nat.mod_eq_of_lt hu₁)
      · exact Eq.trans y.property.1 (Nat.mod_eq_of_lt hu₂)
      · exact Eq.trans x.property.2 (Nat.mod_eq_of_lt hv₁)
      · exact Eq.trans y.property.2 (Nat.mod_eq_of_lt hv₂)
    refine ⟨(x.val, y.val), (hmem _ ⟨Nat.chineseRemainder_lt_mul hc _ _ hq₁.ne' hq₂.ne',
      Nat.chineseRemainder_lt_mul hc _ _ hq₁.ne' hq₂.ne'⟩).mp ?_, he⟩
    rwa [he]

theorem conic_eq_count (a b q c : ℕ) : conic a b q c = FiDiag.count a b c q := by
  unfold conic FiDiag.count
  congr 1
  ext z
  have he : ((form a b z.1 z.2 : ℕ) : ℤ) = (a : ℤ) * (z.1 : ℤ) ^ 2 + (b : ℤ) * (z.2 : ℤ) ^ 2 := by
    simp [form]
  simp only [mem_filter, ← he, Int.natCast_modEq_iff, Nat.ModEq]

private lemma card_sq_eq_one_mod_two_pow (e : ℕ) (he : 2 ≤ e) :
    ((univ : Finset (ZMod (2 ^ e))).filter (fun u => u ^ 2 = 1)).card ≤ 4 := by
  set m := 2 ^ e
  set h := 2 ^ (e - 1)
  have hm_pos : 0 < m := pow_pos (by decide) e
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm2h : m = 2 * h := by
    dsimp [m, h]
    conv_lhs => rw [show e = e - 1 + 1 by omega, pow_succ, mul_comm]
  have hm4 : m = 4 * 2 ^ (e - 2) := by
    dsimp [m]
    conv_lhs => rw [show e = 2 + (e - 2) by omega, pow_add]
    norm_num
  have hsub : ((univ : Finset (ZMod m)).filter (fun u => u ^ 2 = 1)) ⊆
      {(1 : ZMod m), ((1 + h : ℕ) : ZMod m), ((h - 1 : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)} := by
    intro u hu
    rw [mem_filter] at hu
    have hsq : u ^ 2 = 1 := hu.2
    set v := u.val
    have hv_lt : v < m := ZMod.val_lt u
    have hmod : Nat.ModEq m (v ^ 2) 1 := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      simpa [v] using hsq
    have hodd : v % 2 = 1 := by
      have h2m : 2 ∣ m := by omega
      have h2 := hmod.of_dvd h2m
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · have : v ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, h0]
        change v ^ 2 % 2 = 1 % 2 at h2
        omega
      · exact h1
    have hv1 : 1 ≤ v := by omega
    have hdvd : m ∣ (v - 1) * (v + 1) := by
      have h1le : 1 ≤ v ^ 2 := by nlinarith
      have heq : v ^ 2 - 1 = (v - 1) * (v + 1) := by
        zify [hv1, h1le]; ring
      rw [← heq]
      exact (Nat.modEq_iff_dvd' h1le).mp hmod.symm
    obtain ⟨k, hk⟩ : ∃ k, v - 1 = 2 * k := ⟨(v - 1) / 2, by omega⟩
    have hv_add : v + 1 = 2 * (k + 1) := by omega
    have hdvd2 : 2 ^ (e - 2) ∣ k * (k + 1) := by
      rw [hk, hv_add, hm4] at hdvd
      have : 2 * k * (2 * (k + 1)) = 4 * (k * (k + 1)) := by ring
      rw [this] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hdvd
    have hcases : 2 ^ (e - 2) ∣ k ∨ 2 ^ (e - 2) ∣ k + 1 := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | hk_odd
      · left
        have hcop : (2 ^ (e - 2)).Coprime (k + 1) :=
          (Nat.coprime_two_left.mpr ⟨t, by omega⟩).pow_left (e - 2)
        exact hcop.dvd_of_dvd_mul_right hdvd2
      · right
        have hcop : (2 ^ (e - 2)).Coprime k :=
          (Nat.coprime_two_left.mpr hk_odd).pow_left (e - 2)
        exact hcop.dvd_of_dvd_mul_left hdvd2
    have hcast : (v : ZMod m) = u := ZMod.natCast_zmod_val u
    rw [← hcast]
    simp only [mem_insert, mem_singleton]
    rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
    · have h2h : h = 2 * 2 ^ (e - 2) := by
        dsimp [h]
        conv_lhs => rw [show e - 1 = e - 2 + 1 by omega, pow_succ, mul_comm]
      have hv_eq : v - 1 = h * q := by rw [hk, hq, h2h]; ring
      have hq_lt : q < 2 := by nlinarith
      interval_cases q
      · left; have : v = 1 := by omega
        simp [this]
      · right; left; have : v = 1 + h := by omega
        simp [this]
    · have h2h : h = 2 * 2 ^ (e - 2) := by
        dsimp [h]
        conv_lhs => rw [show e - 1 = e - 2 + 1 by omega, pow_succ, mul_comm]
      have hv_eq : v + 1 = h * q := by rw [hv_add, hq, h2h]; ring
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this] at hv_eq; omega
      have hq_le : q ≤ 2 := by nlinarith
      interval_cases q
      · right; right; left; have : v = h - 1 := by omega
        simp [this]
      · right; right; right; have : v = m - 1 := by omega
        simp [this]
  refine (card_le_card hsub).trans ?_
  calc
    ({(1 : ZMod m), ((1 + h : ℕ) : ZMod m), ((h - 1 : ℕ) : ZMod m),
        ((m - 1 : ℕ) : ZMod m)} : Finset (ZMod m)).card
      ≤ 1 + ({((1 + h : ℕ) : ZMod m), ((h - 1 : ℕ) : ZMod m),
          ((m - 1 : ℕ) : ZMod m)} : Finset (ZMod m)).card := by
        simpa [add_comm] using card_insert_le (1 : ZMod m)
          ({((1 + h : ℕ) : ZMod m), ((h - 1 : ℕ) : ZMod m),
            ((m - 1 : ℕ) : ZMod m)} : Finset (ZMod m))
    _ ≤ 1 + (1 + ({((h - 1 : ℕ) : ZMod m),
          ((m - 1 : ℕ) : ZMod m)} : Finset (ZMod m)).card) := by
        have := card_insert_le ((1 + h : ℕ) : ZMod m)
          ({((h - 1 : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)} : Finset (ZMod m))
        omega
    _ ≤ 1 + (1 + (1 + ({((m - 1 : ℕ) : ZMod m)} : Finset (ZMod m)).card)) := by
        have := card_insert_le ((h - 1 : ℕ) : ZMod m)
          ({((m - 1 : ℕ) : ZMod m)} : Finset (ZMod m))
        omega
    _ = 4 := by simp

private lemma card_sq_eq_mod_two_pow (e : ℕ) (he : 2 ≤ e) (d : ZMod (2 ^ e)) :
    ((univ : Finset (ZMod (2 ^ e))).filter (fun x => IsUnit x ∧ x ^ 2 = d)).card ≤ 4 := by
  set S := (univ : Finset (ZMod (2 ^ e))).filter (fun x => IsUnit x ∧ x ^ 2 = d)
  by_cases hemp : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hemp
    obtain ⟨_, hu₀, hsq₀⟩ := mem_filter.mp hx₀
    let u₀ : (ZMod (2 ^ e))ˣ := hu₀.unit
    have hu₀_val : (u₀ : ZMod (2 ^ e)) = x₀ := hu₀.unit_spec
    have hcard : S.card ≤ ((univ : Finset (ZMod (2 ^ e))).filter (fun u => u ^ 2 = 1)).card := by
      refine card_le_card_of_injOn (fun x => x * ((u₀⁻¹ : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e))) ?_ ?_
      · intro x hx
        obtain ⟨_, _, hsq⟩ := mem_filter.mp hx
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        rw [mul_pow, hsq, ← hsq₀, ← hu₀_val, ← mul_pow, Units.mul_inv, one_pow]
      · intro x _ y _ heq
        have := congrArg (· * (u₀ : ZMod (2 ^ e))) heq
        simpa [mul_assoc] using this
    exact hcard.trans (card_sq_eq_one_mod_two_pow e he)
  · rw [not_nonempty_iff_eq_empty.mp hemp, card_empty]
    omega

private lemma conic_two_pow_le {a b e c : ℕ} (hab : a.Coprime b) (he : 2 ≤ e)
    (hc : c.Coprime (2 ^ e)) : conic a b (2 ^ e) c ≤ 4 * 2 ^ e := by
  set m := 2 ^ e
  have hm_pos : 0 < m := pow_pos (by decide) e
  have : NeZero m := ⟨hm_pos.ne'⟩
  have h2m : 2 ∣ m := (pow_one 2 ▸ Nat.pow_dvd_pow 2 (by omega : 1 ≤ e))
  have hc_odd : Odd c := Nat.coprime_two_right.mp (hc.of_dvd_right h2m)
  by_cases ha_odd : Odd a
  · have ha_cop : a.Coprime m := (Nat.coprime_two_right.mpr ha_odd).pow_right e
    have ha_unit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr ha_cop
    let ua : (ZMod m)ˣ := ha_unit.unit
    have hua : (ua : ZMod m) = (a : ZMod m) := ha_unit.unit_spec
    change (solutions a b m c).card ≤ 4 * m
    have hsum : (solutions a b m c).card =
        ∑ y ∈ range m, ((range m).filter fun x =>
          x.Coprime m ∧ form a b x y % m = c % m).card := by
      rw [solutions, card_filter, sum_product_right]
      refine sum_congr rfl fun y _ => ?_
      rw [card_filter]
    rw [hsum]
    calc
      ∑ y ∈ range m, ((range m).filter fun x => x.Coprime m ∧ form a b x y % m = c % m).card
        ≤ ∑ _y ∈ range m, 4 := by
          refine sum_le_sum fun y _ => ?_
          let d : ZMod m := ((ua⁻¹ : (ZMod m)ˣ) : ZMod m) *
            ((c : ZMod m) - (b : ZMod m) * (y : ZMod m) ^ 2)
          refine le_trans ?_ (card_sq_eq_mod_two_pow e he d)
          refine card_le_card_of_injOn (fun x : ℕ => (x : ZMod m)) ?_ ?_
          · intro x hx
            simp only [mem_coe, mem_filter, mem_range] at hx ⊢
            refine ⟨mem_univ _, (ZMod.isUnit_iff_coprime x m).mpr hx.2.1, ?_⟩
            have hmod : ((form a b x y : ℕ) : ZMod m) = (c : ZMod m) :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx.2.2
            simp only [form, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hmod
            have hax : (a : ZMod m) * (x : ZMod m) ^ 2 =
                (c : ZMod m) - (b : ZMod m) * (y : ZMod m) ^ 2 :=
              eq_sub_of_add_eq hmod
            dsimp [d]
            rw [← hax, ← hua, ← mul_assoc, Units.inv_mul, one_mul]
          · intro x₁ hx₁ x₂ hx₂ heq
            simp only [mem_coe, mem_filter, mem_range] at hx₁ hx₂
            have := congrArg ZMod.val heq
            simpa only [ZMod.val_natCast_of_lt hx₁.1, ZMod.val_natCast_of_lt hx₂.1] using this
      _ = 4 * m := by simp [mul_comm]
  · have ha_even : 2 ∣ a := (Nat.not_odd_iff_even.mp ha_odd).two_dvd
    have hb_odd : Odd b := by
      by_contra hb_not
      have hb_even : 2 ∣ b := (Nat.not_odd_iff_even.mp hb_not).two_dvd
      have h2 := Nat.dvd_gcd ha_even hb_even
      rw [hab] at h2
      omega
    have hb_cop : b.Coprime m := (Nat.coprime_two_right.mpr hb_odd).pow_right e
    have hb_unit : IsUnit (b : ZMod m) := (ZMod.isUnit_iff_coprime b m).mpr hb_cop
    let ub : (ZMod m)ˣ := hb_unit.unit
    have hub : (ub : ZMod m) = (b : ZMod m) := hb_unit.unit_spec
    change (solutions a b m c).card ≤ 4 * m
    have hsum : (solutions a b m c).card =
        ∑ x ∈ range m, ((range m).filter fun y =>
          x.Coprime m ∧ form a b x y % m = c % m).card := by
      rw [solutions, card_filter, sum_product]
      refine sum_congr rfl fun x _ => ?_
      rw [card_filter]
    rw [hsum]
    calc
      ∑ x ∈ range m, ((range m).filter fun y => x.Coprime m ∧ form a b x y % m = c % m).card
        ≤ ∑ _x ∈ range m, 4 := by
          refine sum_le_sum fun x _ => ?_
          let d : ZMod m := ((ub⁻¹ : (ZMod m)ˣ) : ZMod m) *
            ((c : ZMod m) - (a : ZMod m) * (x : ZMod m) ^ 2)
          refine le_trans ?_ (card_sq_eq_mod_two_pow e he d)
          refine card_le_card_of_injOn (fun y : ℕ => (y : ZMod m)) ?_ ?_
          · intro y hy
            simp only [mem_coe, mem_filter, mem_range] at hy ⊢
            have hy_odd : Odd y := by
              have hmod2 : form a b x y % 2 = c % 2 := (Nat.ModEq.of_dvd h2m hy.2.2)
              rw [Nat.odd_iff] at hc_odd ⊢
              obtain ⟨ta, hta⟩ := ha_even
              simp only [form, hta] at hmod2
              rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
              · have : (2 * ta * x ^ 2 + b * y ^ 2) % 2 = 0 := by
                  rw [Nat.add_mod, Nat.mul_mod (2 * ta), Nat.mul_mod 2, Nat.mod_self, zero_mul,
                    Nat.zero_mod, zero_mul, Nat.zero_mod, zero_add, Nat.mul_mod b, pow_two,
                    Nat.mul_mod y, h0]
                  simp
                omega
              · exact h1
            have hy_cop : y.Coprime m := (Nat.coprime_two_right.mpr hy_odd).pow_right e
            refine ⟨mem_univ _, (ZMod.isUnit_iff_coprime y m).mpr hy_cop, ?_⟩
            have hmod : ((form a b x y : ℕ) : ZMod m) = (c : ZMod m) :=
              (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy.2.2
            simp only [form, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hmod
            have hby : (b : ZMod m) * (y : ZMod m) ^ 2 =
                (c : ZMod m) - (a : ZMod m) * (x : ZMod m) ^ 2 :=
              eq_sub_of_add_eq' hmod
            dsimp [d]
            rw [← hby, ← hub, ← mul_assoc, Units.inv_mul, one_mul]
          · intro y₁ hy₁ y₂ hy₂ heq
            simp only [mem_coe, mem_filter, mem_range] at hy₁ hy₂
            have := congrArg ZMod.val heq
            simpa only [ZMod.val_natCast_of_lt hy₁.1, ZMod.val_natCast_of_lt hy₂.1] using this
      _ = 4 * m := by simp [mul_comm]

theorem conic_prime_power {a b p e c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hp : p.Prime) (he : 0 < e) (hc : c.Coprime (p ^ e)) :
    conic a b (p ^ e) c ≤ (e + 1) * p ^ e := by
  by_cases ht : p = 2
  · subst p
    by_cases he1 : e = 1
    · subst e
      have hcard : conic a b 2 c ≤ (range 2 ×ˢ range 2).card := card_filter_le _ _
      simpa using hcard
    · by_cases he2 : e = 2
      · subst e
        have hsub : solutions a b 4 c ⊆
            ((range 4).filter fun x => x.Coprime 4) ×ˢ range 4 := by
          intro z hz
          rw [mem_solutions] at hz
          simp only [mem_product, mem_filter, mem_range]
          exact ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩
        have hcard : (solutions a b 4 c).card ≤
            (((range 4).filter fun x => x.Coprime 4) ×ˢ range 4).card := card_le_card hsub
        have hcop : ((range 4).filter fun x => x.Coprime 4).card = 2 := by decide
        rw [card_product, hcop, card_range] at hcard
        change (solutions a b 4 c).card ≤ 3 * 4
        omega
      · have he3 : 3 ≤ e := by omega
        exact (conic_two_pow_le hab (by omega) hc).trans
          (Nat.mul_le_mul_right _ (by omega))
  · have hcp := hc.of_dvd_right (dvd_pow_self p he.ne')
    rw [conic_eq_count]
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm ht)
    have hnd : ¬ (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast hp.coprime_iff_not_dvd.mp hcp.symm
    have habZ : Int.gcd (a : ℤ) (b : ℤ) = 1 := by exact_mod_cast hab
    have h := Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses.1 (a : ℤ) (b : ℤ) (c : ℤ) p e
      (by exact_mod_cast ha) (by exact_mod_cast hb) habZ hp2 he hnd
    have hl_le (x : ℤ) : legendreSym p x ≤ 1 := by
      rw [legendreSym, quadraticChar_apply, quadraticCharFun]
      split_ifs <;> norm_num
    have hl_ge (x : ℤ) : -1 ≤ legendreSym p x := by
      rw [legendreSym, quadraticChar_apply, quadraticCharFun]
      split_ifs <;> norm_num
    have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have h2pe : (2 : ℤ) * (p : ℤ) ^ e = (p : ℤ) ^ (e - 1) * (2 * p) := by
      rw [← mul_assoc, mul_comm _ (2 : ℤ), mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
    have hr : (FiDiag.count a b c (p ^ e) : ℤ) ≤ 2 * (p : ℤ) ^ e := by
      change (FiDiag.count a b c (p ^ e) : ℤ) = _ at h
      rw [h]
      split_ifs
      · nlinarith [hl_le ((c : ℤ) * a), pow_nonneg (by positivity : (0 : ℤ) ≤ p) e]
      · rw [h2pe]
        have h1 : (p - 1 : ℤ) * (1 + legendreSym p ((c : ℤ) * b)) ≤ 2 * (p : ℤ) := by
          nlinarith [hl_le ((c : ℤ) * b), hl_ge ((c : ℤ) * b)]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [h2pe]
        exact mul_le_mul_of_nonneg_left
          (by linarith [hl_ge (-4 * (a : ℤ) * b), hl_ge ((c : ℤ) * b)]) (by positivity)
    have hnat : FiDiag.count a b c (p ^ e) ≤ 2 * p ^ e := by exact_mod_cast hr
    exact hnat.trans (Nat.mul_le_mul_right _ (by omega))

theorem conic_le {a b q c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 1 ≤ q) (hc : c.Coprime q) : conic a b q c ≤ q.divisors.card * q := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (card_filter_le _ _).trans (by simp)
  | prime_pow p e hp he =>
    refine (conic_prime_power ha hb hab hp he hc).trans (Nat.mul_le_mul_right _ ?_)
    rw [Nat.divisors_prime_pow hp, card_map, card_range]
  | coprime q₁ q₂ hq₁ hq₂ hq₁₂ ia ib =>
    obtain ⟨hc₁, hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [conic_mul (by omega) (by omega) hq₁₂, hq₁₂.card_divisors_mul, mul_mul_mul_comm]
    exact Nat.mul_le_mul (ia hq₁.le hc₁) (ib hq₂.le hc₂)

lemma totient_bound {q : ℕ} (hq : 1 ≤ q) : (q : ℝ) ≤ tau q * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun _ hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  unfold tau
  exact_mod_cast h

theorem density_nonneg {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 1 ≤ q) (c : ℕ) : 0 ≤ density a b q c := by
  have := psi_pos ha hb hab hq
  rw [density]
  split <;> positivity

theorem density_le {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 1 ≤ q) (c : ℕ) : density a b q c ≤ psi a b 1 * tau q ^ 4 / q := by
  have hψ := (psi_one ha hb hab).1
  have ht : 0 ≤ tau q := zero_le_one.trans (one_le_tau hq)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [density]
  split
  next hc =>
    have hs : (conic a b q c : ℝ) ≤ tau q * q := by
      unfold tau; exact_mod_cast conic_le ha hb hab hq hc
    refine (mul_le_mul (div_le_div_of_nonneg_right (psi_le ha hb hab hq) (sq_nonneg _)) hs
      (by positivity) (by positivity)).trans ?_
    field_simp
    nlinarith only [pow_le_pow_left₀ hq'.le (totient_bound hq) 2]
  next => positivity

theorem density_mul {a b q₁ q₂ : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hc : q₁.Coprime q₂) (c : ℕ) :
    density a b (q₁ * q₂) c * psi a b 1 = density a b q₁ c * density a b q₂ c := by
  have hd : deleted a b (q₁ * q₂) = deleted a b q₁ * deleted a b q₂ := by
    unfold deleted
    rw [Nat.primeFactors_mul (by omega) (by omega), prod_union hc.disjoint_primeFactors]
  simp only [density, Nat.coprime_mul_iff_right, conic_mul hq₁ hq₂ hc, Nat.totient_mul hc,
    (psi_formula ha hb hab (Nat.mul_pos hq₁ hq₂)).1, (psi_formula ha hb hab hq₁).1,
    (psi_formula ha hb hab hq₂).1, hd, Nat.cast_mul, mul_pow, div_eq_mul_inv, mul_inv]
  split_ifs <;> first | ring1 | tauto

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
