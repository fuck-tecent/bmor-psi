import Mathlib

theorem Conjectures.TwinPrimes.LeastPrimeRebateWithASecondFactorExclusion : (by
  classical
  exact
    let w := fun t : ℝ => 4*t*(1-t) - (if 1/7 < t ∧ t ≤ 2/7 then min (4*t^2) (13/50) else 0)

    ∀ X n : ℕ, 2 ≤ X → X < n → n ≤ 2*X →
      let p := n.minFac
      let v := Real.log (p:ℝ) / Real.log (X:ℝ)
      let t := Real.log (p:ℝ) / Real.log (n:ℝ)
      let h := 4*v-8*v^2
      let g : ℝ := if 1/8 < v ∧ v ≤ 1/7 then 12/25 else
        if 1/7 < v ∧ v ≤ 1/5 then 12/25-h else if 1/5 < v ∧ v ≤ 5/24 then 1-h else 0
      let E := ∃ r k : ℕ, n = p*r*k ∧ r.Prime ∧ p < r ∧ 1 < k ∧ r < k.minFac ∧
        1/7 < v ∧ v < Real.log (r:ℝ)/Real.log (X:ℝ) ∧ v + 3*(Real.log (r:ℝ)/Real.log (X:ℝ)) < 3/5
      let G : ℝ := if (n/p).Prime ∧ p < n/p ∧ 1/7 < v then w t else 0
      G ≤ (if 1/8 < v then 12/25 else 0) + (if 1/5 < v then 13/25 else 0) - g -
        (if E then h else 0) + (if X < p^7 ∧ p^7 ≤ n then 1 else 0)) := by
  classical
  intro w X n hX hXn _ p v t h g E G
  have hb : (0 : ℝ) ≤ (if X < p^7 ∧ p^7 ≤ n then 1 else 0) := by
    split
    · exact zero_le_one
    · exact le_rfl
  have hE : E → 1/7 < v ∧ v ≤ 5/24 ∧ ¬ (n/p).Prime := by
    rintro ⟨r, k, heq, hr, _, hk, _, hv, hvr, hsum⟩
    refine ⟨hv, by linarith only [hvr, hsum], ?_⟩
    have hd : n / p = r * k := by
      rw [heq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (show 0 < p from Nat.minFac_pos n)]
    rw [hd]
    exact Nat.not_prime_mul hr.ne_one (ne_of_gt hk)
  by_cases hv : 1/7 < v
  · have hv8 : 1/8 < v := by linarith only [hv]
    have hg : (if 1/8 < v then (12:ℝ)/25 else 0) +
        (if 1/5 < v then (13:ℝ)/25 else 0) - g =
        (if v ≤ 5/24 then h else 1) := by
      have ha : ¬ (1/8 < v ∧ v ≤ 1/7) := fun a => (not_le.mpr hv) a.2
      unfold g
      rw [ite_eq_left hv8, ite_eq_right ha]
      by_cases hv5 : 1/5 < v
      · have hc : ¬ (1/7 < v ∧ v ≤ 1/5) := fun a => (not_le.mpr hv5) a.2
        rw [ite_eq_left hv5, ite_eq_right hc]
        by_cases hu : v ≤ 5/24
        · rw [ite_eq_left (And.intro hv5 hu), ite_eq_left hu]
          ring
        · have hd : ¬ (1/5 < v ∧ v ≤ 5/24) := fun a => hu a.2
          rw [ite_eq_right hd, ite_eq_right hu]
          norm_num
      · have hu : v ≤ 5/24 := by linarith only [hv5]
        rw [ite_eq_right hv5, ite_eq_left (And.intro hv (le_of_not_gt hv5)), ite_eq_left hu]
        ring
    rw [hg]
    unfold G
    by_cases he : E
    · obtain ⟨_, hu, hn⟩ := hE he
      have hf : ¬ ((n/p).Prime ∧ p < n/p ∧ 1/7 < v) := fun a => hn a.1
      rw [ite_eq_right hf, ite_eq_left hu, ite_eq_left he, sub_self, zero_add]
      exact hb
    rw [ite_eq_right he, sub_zero]
    have hw : w t ≤ 1 := by
      have hc : (0 : ℝ) ≤
          (if 1/7 < t ∧ t ≤ 2/7 then min (4*t^2) (13/50) else 0) := by
        split
        · exact le_min (by positivity) (by norm_num)
        · exact le_rfl
      unfold w
      linarith only [hc, sq_nonneg (2*t-1)]
    by_cases hu : v ≤ 5/24
    · rw [ite_eq_left hu]
      have hh : 0 ≤ h := by
        unfold h
        linarith only [mul_nonneg (show 0 ≤ v by linarith only [hv])
          (show 0 ≤ 1 - 2*v by linarith only [hu])]
      by_cases hit : (n/p).Prime ∧ p < n/p ∧ 1/7 < v
      · rw [ite_eq_left hit]
        have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
        have hxn : (X : ℝ) < n := by exact_mod_cast hXn
        have hp : 1 < (p : ℝ) := by
          exact_mod_cast (show 1 < p from (Nat.minFac_prime (show n ≠ 1 by omega)).one_lt)
        have hlx := Real.log_pos hx
        have hln := Real.log_pos (hx.trans hxn)
        have htv : t ≤ v :=
          div_le_div_of_nonneg_left (Real.log_pos hp).le hlx
            (Real.log_lt_log (by linarith only [hx]) hxn).le
        by_cases ht : 1/7 < t
        · have ht2 : t ≤ 2/7 := by linarith only [htv, hu]
          have hm : 4*t^2 ≤ 13/50 := by
            linarith only [mul_nonneg (show 0 ≤ 5/24 - t by linarith only [htv, hu])
              (show 0 ≤ 5/24 + t by linarith only [ht])]
          unfold w h
          rw [ite_eq_left (And.intro ht ht2), min_eq_left hm]
          linarith only [hb, mul_nonneg (sub_nonneg.mpr htv)
            (show 0 ≤ 4 - 8*(v+t) by linarith only [hu, htv])]
        · have hpow : Real.log ((p : ℝ)^7) = 7 * Real.log (p : ℝ) := by
            rw [Real.log_pow]
            norm_num
          have hxp : X < p^7 := by
            by_contra! hn
            have hl := Real.log_le_log (pow_pos (zero_lt_one.trans hp) 7)
              (show (p:ℝ)^7 ≤ X by exact_mod_cast hn)
            have hlv : 1/7 * Real.log (X:ℝ) < Real.log (p:ℝ) := (lt_div_iff₀ hlx).mp hv
            linarith only [hl, hpow, hlv]
          have hpn : p^7 ≤ n := by
            by_contra! hn
            have hl := Real.log_lt_log (show (0:ℝ) < n by linarith only [hx, hxn])
              (show (n:ℝ) < (p:ℝ)^7 by exact_mod_cast hn)
            have hlt : Real.log (p:ℝ) ≤ 1/7 * Real.log (n:ℝ) :=
              (div_le_iff₀ hln).mp (le_of_not_gt ht)
            linarith only [hl, hpow, hlt]
          rw [ite_eq_left (And.intro hxp hpn)]
          exact hw.trans (le_add_of_nonneg_left hh)
      · rw [ite_eq_right hit]
        exact add_nonneg hh hb
    · rw [ite_eq_right hu]
      by_cases hit : (n/p).Prime ∧ p < n/p ∧ 1/7 < v
      · rw [ite_eq_left hit]
        exact hw.trans (le_add_of_nonneg_right hb)
      · rw [ite_eq_right hit]
        exact add_nonneg zero_le_one hb
  · have he : ¬ E := fun a => hv (hE a).1
    have hf : ¬ ((n/p).Prime ∧ p < n/p ∧ 1/7 < v) := fun a => hv a.2.2
    have hv5 : ¬ 1/5 < v := by linarith only [hv]
    unfold G g
    rw [ite_eq_right hf, ite_eq_right he, ite_eq_right hv5]
    by_cases hv8 : 1/8 < v
    · rw [ite_eq_left hv8, ite_eq_left (And.intro hv8 (le_of_not_gt hv))]
      linarith only [hb]
    · have ha : ¬ (1/8 < v ∧ v ≤ 1/7) := fun a => hv8 a.1
      have hc : ¬ (1/7 < v ∧ v ≤ 1/5) := fun a => hv a.1
      have hd : ¬ (1/5 < v ∧ v ≤ 5/24) := fun a => hv5 a.1
      rw [ite_eq_right hv8, ite_eq_right ha, ite_eq_right hc, ite_eq_right hd]
      linarith only [hb]
