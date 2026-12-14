import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.SmoothNumbers

/-!
# k-th Roots of Unity Modulo m^k

Bounds the number of `k`-th roots of unity in `(ZMod (m ^ k))ˣ` by `(2 * k ^ 2) ^ ω(m)`,
and hence by `C(k, ε) * m ^ ε` for all `m ≥ 1`.
-/

open Finset

namespace Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound

/-- The finite set of units `r : (ZMod M)ˣ` satisfying `r ^ k = 1`. -/
def kthRootsUnits (k M : ℕ) [NeZero M] : Finset (ZMod M)ˣ :=
  Finset.univ.filter (fun r : (ZMod M)ˣ => r ^ k = 1)

theorem kthRootsUnits_card_congr {k M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (h : M₁ = M₂) :
    (kthRootsUnits k M₁).card = (kthRootsUnits k M₂).card := by
  subst h
  rfl

/-- Elementary 2-adic lifting lemma: for `1 ≤ k`, the number of `x ∈ range (2 ^ n)` with
`x % 4 = 1` and `2 ^ n ∣ x ^ k - 1` is at most `k`. -/
theorem card_pow_eq_one_mod_two_pow_one_mod_four (k n : ℕ) (hk : 1 ≤ k) :
    ((Finset.range (2 ^ n)).filter (fun x => x % 4 = 1 ∧ 2 ^ n ∣ x ^ k - 1)).card ≤ k := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hn : n ≤ 2
    · calc
        ((Finset.range (2 ^ n)).filter (fun x => x % 4 = 1 ∧ 2 ^ n ∣ x ^ k - 1)).card
            ≤ ((Finset.range (2 ^ n)).filter (fun x => x % 4 = 1)).card :=
              Finset.card_le_card (fun _ hx => by
                simp only [Finset.mem_filter] at hx ⊢
                exact ⟨hx.1, hx.2.1⟩)
        _ ≤ 1 := by
          interval_cases n <;> decide
        _ ≤ k := hk
    · have hn2 : 2 < n := Nat.lt_of_not_ge hn
      by_cases heven : Even k
      · obtain ⟨k', hk'⟩ := heven
        have hk'_pos : 1 ≤ k' := by omega
        have hk'_lt : k' < k := by omega
        have hstep : ∀ x, x % 4 = 1 → 2 ^ n ∣ x ^ k - 1 → 2 ^ (n - 1) ∣ x ^ k' - 1 := by
          intro x hx4 hdvd
          have hx1 : 1 ≤ x := by omega
          have hxpow1 : 1 ≤ x ^ k' := Nat.one_le_pow k' x hx1
          have hfact : x ^ k - 1 = (x ^ k' - 1) * (x ^ k' + 1) := by
            have hk_eq : k = k' * 2 := by omega
            have hpow_le : 1 ≤ x ^ (k' * 2) := Nat.one_le_pow (k' * 2) x hx1
            rw [hk_eq]
            zify [hxpow1, hpow_le]
            rw [pow_mul, sq]
            ring
          rw [hfact] at hdvd
          have hmod4 : x ^ k' % 4 = 1 := by
            have h1 : x ≡ 1 [MOD 4] := hx4
            have h2 := h1.pow k'
            simpa [Nat.ModEq] using h2
          have h2dvd : 2 ∣ x ^ k' + 1 := by omega
          obtain ⟨t, ht⟩ := h2dvd
          have hcop : Nat.Coprime (2 ^ (n - 1)) t := by
            apply Nat.Coprime.pow_left
            exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have hdvd' : 2 ^ (n - 1) * 2 ∣ (x ^ k' - 1) * (2 * t) := by
            rw [← ht]
            have hpow_eq : 2 ^ (n - 1) * 2 = 2 ^ n := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rwa [hpow_eq]
          have hdvd'' : 2 ^ (n - 1) ∣ (x ^ k' - 1) * t := by
            have hmul : 2 * 2 ^ (n - 1) ∣ 2 * ((x ^ k' - 1) * t) := by
              convert hdvd' using 1 <;> ring
            exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hmul
          exact hcop.dvd_of_dvd_mul_right hdvd''
        let S := (Finset.range (2 ^ n)).filter (fun x => x % 4 = 1 ∧ 2 ^ n ∣ x ^ k - 1)
        let T := (Finset.range (2 ^ (n - 1))).filter (fun x => x % 4 = 1 ∧ 2 ^ (n - 1) ∣ x ^ k' - 1)
        let T1 := T.image (fun y => y + 2 ^ (n - 1))
        have hsub : S ⊆ T ∪ T1 := by
          intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          have hd1 := hstep x hx.2.1 hx.2.2
          have hpow_eq : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
            have h1 : 2 ^ n = 2 ^ (n - 1) * 2 := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            omega
          rcases lt_or_ge x (2 ^ (n - 1)) with hlt | hge
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hx.2.1, hd1⟩)
          · apply Finset.mem_union_right
            rw [Finset.mem_image]
            refine ⟨x - 2 ^ (n - 1), ?_, Nat.sub_add_cancel hge⟩
            have h4dvd : 4 ∣ 2 ^ (n - 1) := by
              have h2 : 2 ≤ n - 1 := by omega
              calc
                4 = 2 ^ 2 := by norm_num
                _ ∣ 2 ^ (n - 1) := Nat.pow_dvd_pow 2 h2
            have hmod : (x - 2 ^ (n - 1)) % 4 = 1 := by omega
            have hcong : x - 2 ^ (n - 1) ≡ x [MOD 2 ^ (n - 1)] := by
              rw [Nat.ModEq]
              have : x = (x - 2 ^ (n - 1)) + 2 ^ (n - 1) := (Nat.sub_add_cancel hge).symm
              conv_rhs => rw [this]
              simp
            have hpow_cong := hcong.pow k'
            have hxd : 1 ≡ x ^ k' [MOD 2 ^ (n - 1)] := by
              have hx1 : 1 ≤ x ^ k' := Nat.one_le_pow k' x (by omega)
              exact (Nat.modEq_iff_dvd' hx1).mpr hd1
            have hy1 : 1 ≤ (x - 2 ^ (n - 1)) ^ k' := Nat.one_le_pow k' _ (by omega)
            have hyd : 2 ^ (n - 1) ∣ (x - 2 ^ (n - 1)) ^ k' - 1 :=
              (Nat.modEq_iff_dvd' hy1).mp (hxd.trans hpow_cong.symm)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod, hyd⟩
        calc
          S.card ≤ (T ∪ T1).card := Finset.card_le_card hsub
          _ ≤ T.card + T1.card := Finset.card_union_le T T1
          _ ≤ T.card + T.card := Nat.add_le_add_left Finset.card_image_le T.card
          _ = 2 * T.card := by ring
          _ ≤ 2 * k' := Nat.mul_le_mul_left 2 (ih k' hk'_lt (n - 1) hk'_pos)
          _ = k := by omega
      · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
        have hsub : (Finset.range (2 ^ n)).filter (fun x => x % 4 = 1 ∧ 2 ^ n ∣ x ^ k - 1) ⊆ {1} := by
          intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          rw [Finset.mem_singleton]
          have hx1 : 1 ≤ x := by omega
          have hfact : x ^ k - 1 = (x - 1) * ∑ i ∈ Finset.range k, x ^ i := by
            have hgeom := geom_sum_mul (x : ℤ) k
            have hcast : ((x ^ k - 1 : ℕ) : ℤ) =
                ((x - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range k, x ^ i : ℕ) : ℤ) := by
              push_cast [hx1, Nat.one_le_pow k x hx1]
              linarith
            exact_mod_cast hcast
          rw [hfact] at hx
          have hsum_odd : (∑ i ∈ Finset.range k, x ^ i) % 2 = 1 := by
            have h1 : ∀ i ∈ Finset.range k, x ^ i % 2 = 1 := by
              intro i _
              have hxmod2 : x % 2 = 1 := by omega
              have hpow := (show x ≡ 1 [MOD 2] from hxmod2).pow i
              simpa [Nat.ModEq] using hpow
            rw [Finset.sum_nat_mod]
            have h2 : ∑ i ∈ Finset.range k, x ^ i % 2 = ∑ _i ∈ Finset.range k, 1 :=
              Finset.sum_congr rfl h1
            rw [h2, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
            exact Nat.odd_iff.mp hodd
          have hcop : Nat.Coprime (2 ^ n) (∑ i ∈ Finset.range k, x ^ i) := by
            apply Nat.Coprime.pow_left
            exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have hdvd_x : 2 ^ n ∣ x - 1 := hcop.dvd_of_dvd_mul_right hx.2.2
          have hx_eq : x - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_x (by omega)
          omega
        calc
          ((Finset.range (2 ^ n)).filter (fun x => x % 4 = 1 ∧ 2 ^ n ∣ x ^ k - 1)).card
              ≤ ({1} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton 1
          _ ≤ k := hk

/-- For `p = 2` and any `n`, `k ≥ 1`, `(ZMod (2^n))ˣ` has at most `2 * k` `k`-th roots of unity. -/
theorem card_kthRootsUnits_two_pow (k n : ℕ) (hk : 1 ≤ k) :
    (kthRootsUnits k (2 ^ n)).card ≤ 2 * k := by
  by_cases hn : n ≤ 2
  · calc
      (kthRootsUnits k (2 ^ n)).card ≤ Fintype.card (ZMod (2 ^ n))ˣ := Finset.card_le_univ _
      _ = Nat.totient (2 ^ n) := ZMod.card_units_eq_totient (2 ^ n)
      _ ≤ 2 := by interval_cases n <;> decide
      _ ≤ 2 * k := by omega
  · have hn2 : 2 < n := Nat.lt_of_not_ge hn
    have h4dvd : 4 ∣ 2 ^ n := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
    let S1 := (kthRootsUnits k (2 ^ n)).filter (fun r => r.val.val % 4 = 1)
    let S3 := (kthRootsUnits k (2 ^ n)).filter (fun r => r.val.val % 4 = 3)
    have hunion : kthRootsUnits k (2 ^ n) ⊆ S1 ∪ S3 := by
      intro r hr
      have hcop : Nat.Coprime r.val.val (2 ^ n) :=
        (ZMod.isUnit_iff_coprime r.val.val (2 ^ n)).mp (by rw [ZMod.natCast_zmod_val]; exact r.isUnit)
      have h2 : Nat.Coprime r.val.val 2 := hcop.coprime_dvd_right (dvd_pow_self 2 (by omega))
      have hnot2 : ¬ (2 ∣ r.val.val) := Nat.prime_two.coprime_iff_not_dvd.mp h2.symm
      rcases (by omega : r.val.val % 4 = 1 ∨ r.val.val % 4 = 3) with h1 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h3⟩)
    let T := (Finset.range (2 ^ n)).filter (fun x => x % 4 = 1 ∧ 2 ^ n ∣ x ^ k - 1)
    have hS1 : S1.card ≤ k := by
      have hmaps : ∀ r ∈ S1, r.val.val ∈ T := by
        intro r hr
        rw [Finset.mem_filter, kthRootsUnits, Finset.mem_filter] at hr
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt r.val, hr.2, ?_⟩
        have hpow : ((r.val.val ^ k : ℕ) : ZMod (2 ^ n)) = ((1 : ℕ) : ZMod (2 ^ n)) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact congrArg Units.val hr.1.2
        have hmod : r.val.val ^ k ≡ 1 [MOD 2 ^ n] := (ZMod.natCast_eq_natCast_iff _ 1 _).mp hpow
        have h1 : 1 ≤ r.val.val ^ k := Nat.one_le_pow k _ (by omega)
        exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
      have hinj : Set.InjOn (fun r : (ZMod (2 ^ n))ˣ => r.val.val) (S1 : Set (ZMod (2 ^ n))ˣ) := by
        intro a _ b _ hab
        exact Units.ext (ZMod.val_injective (2 ^ n) hab)
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
        (card_pow_eq_one_mod_two_pow_one_mod_four k n hk)
    have hS3 : S3.card ≤ k := by
      have hmaps : ∀ r ∈ S3, ((-r).val).val ∈ T := by
        intro r hr
        rw [Finset.mem_filter, kthRootsUnits, Finset.mem_filter] at hr
        have hr_pos : 0 < r.val.val := by omega
        have hneg_val : ((-r).val).val = 2 ^ n - r.val.val := by
          change (-r.val).val = 2 ^ n - r.val.val
          rw [ZMod.neg_val]
          have hne : r.val ≠ 0 := by
            intro h0
            rw [h0, ZMod.val_zero] at hr_pos
            omega
          simp [hne]
        have hmod1 : ((-r).val).val % 4 = 1 := by
          rw [hneg_val]
          have hlt := ZMod.val_lt r.val
          omega
        have hpow_neg : (-r) ^ k = 1 := by
          by_cases heven : Even k
          · rw [heven.neg_pow, hr.1.2]
          · exfalso
            have hodd : Odd k := Nat.not_even_iff_odd.mp heven
            have hrpow : r.val ^ k = 1 := congrArg Units.val hr.1.2
            have hmod3 : r.val.val ^ k ≡ 1 [MOD 2 ^ n] := by
              apply (ZMod.natCast_eq_natCast_iff _ 1 _).mp
              push_cast
              rw [ZMod.natCast_zmod_val]
              exact hrpow
            have hmod4 : r.val.val ^ k % 4 = 1 := by
              have h := hmod3.of_dvd h4dvd
              simpa [Nat.ModEq] using h
            have hmod4' : r.val.val ^ k % 4 = 3 := by
              obtain ⟨m, rfl⟩ := hodd
              have hsq : r.val.val ^ 2 % 4 = 1 := by
                have h3 : r.val.val ≡ 3 [MOD 4] := hr.2
                have := h3.pow 2
                simpa [Nat.ModEq] using this
              have hm : (r.val.val ^ 2) ^ m % 4 = 1 := by
                have := (show r.val.val ^ 2 ≡ 1 [MOD 4] from hsq).pow m
                simpa [Nat.ModEq] using this
              calc
                r.val.val ^ (2 * m + 1) % 4 = ((r.val.val ^ 2) ^ m * r.val.val) % 4 := by
                  rw [pow_succ, pow_mul]
                _ = ((r.val.val ^ 2) ^ m % 4 * (r.val.val % 4)) % 4 := Nat.mul_mod _ _ 4
                _ = 3 := by rw [hm, hr.2]
            omega
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt (-r).val, hmod1, ?_⟩
        have hpow : ((((-r).val).val ^ k : ℕ) : ZMod (2 ^ n)) = ((1 : ℕ) : ZMod (2 ^ n)) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact congrArg Units.val hpow_neg
        have hmod : ((-r).val).val ^ k ≡ 1 [MOD 2 ^ n] := (ZMod.natCast_eq_natCast_iff _ 1 _).mp hpow
        have h1 : 1 ≤ ((-r).val).val ^ k := Nat.one_le_pow k _ (by omega)
        exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
      have hinj : Set.InjOn (fun r : (ZMod (2 ^ n))ˣ => ((-r).val).val) (S3 : Set (ZMod (2 ^ n))ˣ) := by
        intro a _ b _ hab
        have h1 : (-a).val = (-b).val := ZMod.val_injective (2 ^ n) hab
        have h2 : -a = -b := Units.ext h1
        exact neg_inj.mp h2
      exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
        (card_pow_eq_one_mod_two_pow_one_mod_four k n hk)
    calc
      (kthRootsUnits k (2 ^ n)).card ≤ (S1 ∪ S3).card := Finset.card_le_card hunion
      _ ≤ S1.card + S3.card := Finset.card_union_le S1 S3
      _ ≤ k + k := Nat.add_le_add hS1 hS3
      _ = 2 * k := by ring

/-- Elementary `p`-adic lifting lemma for an odd prime `p`: the number of `x ∈ range (p ^ n)` with
`x % p = 1` and `p ^ n ∣ x ^ k - 1` is at most `k`. -/
theorem card_pow_eq_one_mod_odd_prime_pow_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k n : ℕ) (hk : 1 ≤ k) :
    ((Finset.range (p ^ n)).filter (fun x => x % p = 1 ∧ p ^ n ∣ x ^ k - 1)).card ≤ k := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    by_cases hn : n ≤ 1
    · calc
        ((Finset.range (p ^ n)).filter (fun x => x % p = 1 ∧ p ^ n ∣ x ^ k - 1)).card
            ≤ ((Finset.range (p ^ n)).filter (fun x => x % p = 1)).card :=
              Finset.card_le_card (fun _ hx => by
                simp only [Finset.mem_filter] at hx ⊢
                exact ⟨hx.1, hx.2.1⟩)
        _ ≤ 1 := by
          rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
          · calc
              ((Finset.range (p ^ 0)).filter (fun x => x % p = 1)).card
                  ≤ (Finset.range 1).card := Finset.card_filter_le _ _
              _ = 1 := Finset.card_range 1
          · have hsub : (Finset.range (p ^ 1)).filter (fun x => x % p = 1) ⊆ {1} := by
              intro x hx
              rw [Finset.mem_filter, Finset.mem_range, pow_one] at hx
              rw [Finset.mem_singleton]
              rw [Nat.mod_eq_of_lt hx.1] at hx
              exact hx.2
            exact (Finset.card_le_card hsub).trans (by simp)
        _ ≤ k := hk
    · have hn1 : 1 < n := Nat.lt_of_not_ge hn
      by_cases hpdvd : p ∣ k
      · obtain ⟨k', hk'⟩ := hpdvd
        have hk'_pos : 1 ≤ k' := by
          by_contra h0
          have : k' = 0 := by omega
          subst this
          omega
        have hk'_lt : k' < k := by nlinarith
        have hstep : ∀ x, x % p = 1 → p ^ n ∣ x ^ k - 1 → p ^ (n - 1) ∣ x ^ k' - 1 := by
          intro x hxp hdvd
          have hx1 : 1 ≤ x := by
            by_contra hx0
            have : x = 0 := by omega
            subst this
            simp at hxp
          have hxpow1 : 1 ≤ x ^ k' := Nat.one_le_pow k' x hx1
          let y := x ^ k'
          have hy1 : 1 ≤ y := hxpow1
          have hyp : y % p = 1 := by
            have h1 : x ≡ 1 [MOD p] := by
              rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
              exact hxp
            have h2 := h1.pow k'
            simpa [y, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using h2
          have hfact : x ^ k - 1 = (y - 1) * ∑ i ∈ Finset.range p, y ^ i := by
            have hk_eq : k = k' * p := by rw [hk', mul_comm]
            have hgeom := geom_sum_mul (y : ℤ) p
            have hxk : x ^ k = y ^ p := by rw [hk_eq, pow_mul]
            have hcast : ((x ^ k - 1 : ℕ) : ℤ) =
                ((y - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range p, y ^ i : ℕ) : ℤ) := by
              rw [hxk]
              push_cast [hy1, Nat.one_le_pow p y hy1]
              linarith
            exact_mod_cast hcast
          rw [hfact] at hdvd
          have hsum_mod : (∑ i ∈ Finset.range p, y ^ i) % (p ^ 2) = p := by
            have hp_dvd_y1 : p ∣ y - 1 := by
              have h1 : 1 ≡ y [MOD p] := by
                rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
                exact hyp.symm
              exact (Nat.modEq_iff_dvd' hy1).mp h1
            obtain ⟨t, ht⟩ := hp_dvd_y1
            have hy_eq : y = 1 + p * t := by omega
            have hterm : ∀ i, y ^ i ≡ 1 + i * p * t [MOD p ^ 2] := by
              intro i
              rw [hy_eq]
              induction i with
              | zero => simp [Nat.ModEq]
              | succ m ihm =>
                have hmul := ihm.mul_right (1 + p * t)
                have h2 : (1 + m * p * t) * (1 + p * t) =
                    (1 + (m + 1) * p * t) + m * t ^ 2 * p ^ 2 := by ring
                rw [pow_succ]
                refine hmul.trans ?_
                rw [h2]
                simp [Nat.ModEq]
            have hsum_cong : ∑ i ∈ Finset.range p, y ^ i ≡
                ∑ i ∈ Finset.range p, (1 + i * p * t) [MOD p ^ 2] := by
              rw [Nat.ModEq]
              rw [Finset.sum_nat_mod]
              conv_rhs => rw [Finset.sum_nat_mod]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              exact hterm i
            have hrhs : ∑ i ∈ Finset.range p, (1 + i * p * t) =
                p + (∑ i ∈ Finset.range p, i) * (p * t) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
                Finset.sum_mul]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              ring
            have htri : p ∣ ∑ i ∈ Finset.range p, i := by
              rw [Finset.sum_range_id]
              have hp_odd : Odd p := hp.odd_of_ne_two hp2
              obtain ⟨m, hm⟩ := hp_odd
              have hdiv : p * (p - 1) / 2 = p * m := by
                have : p - 1 = 2 * m := by omega
                rw [this, show p * (2 * m) = 2 * (p * m) by ring, Nat.mul_div_right _ (by omega)]
              rw [hdiv]
              exact dvd_mul_right p m
            obtain ⟨u, hu⟩ := htri
            have hrhs2 : ∑ i ∈ Finset.range p, (1 + i * p * t) = p + (u * t) * p ^ 2 := by
              rw [hrhs, hu]
              ring
            rw [Nat.ModEq, hrhs2] at hsum_cong
            have hp_lt : p < p ^ 2 := by nlinarith
            simpa [Nat.mod_eq_of_lt hp_lt] using hsum_cong
          have hpdvd_sum : p ∣ ∑ i ∈ Finset.range p, y ^ i := by
            have h1 : (∑ i ∈ Finset.range p, y ^ i) % p = 0 := by
              have h2 := congrArg (· % p) hsum_mod
              rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.mod_self] at h2
              exact h2
            exact Nat.dvd_of_mod_eq_zero h1
          obtain ⟨q, hq⟩ := hpdvd_sum
          have hnot_p_q : ¬ (p ∣ q) := by
            intro hqp
            obtain ⟨r, hr⟩ := hqp
            have : (∑ i ∈ Finset.range p, y ^ i) % (p ^ 2) = 0 := by
              rw [hq, hr, show p * (p * r) = p ^ 2 * r by ring, Nat.mul_mod_right]
            omega
          have hcop : Nat.Coprime (p ^ (n - 1)) q :=
            (hp.coprime_iff_not_dvd.mpr hnot_p_q).pow_left (n - 1)
          have hdvd' : p * p ^ (n - 1) ∣ p * ((y - 1) * q) := by
            have hpow_eq : p * p ^ (n - 1) = p ^ n := by
              rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow_eq, show p * ((y - 1) * q) = (y - 1) * (p * q) by ring, ← hq]
            exact hdvd
          have hdvd'' : p ^ (n - 1) ∣ (y - 1) * q :=
            (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
          exact hcop.dvd_of_dvd_mul_right hdvd''
        let S := (Finset.range (p ^ n)).filter (fun x => x % p = 1 ∧ p ^ n ∣ x ^ k - 1)
        let T := (Finset.range (p ^ (n - 1))).filter (fun x => x % p = 1 ∧ p ^ (n - 1) ∣ x ^ k' - 1)
        let f : ℕ × ℕ → ℕ := fun ab => ab.1 + ab.2 * p ^ (n - 1)
        have hsub : S ⊆ (T ×ˢ Finset.range p).image f := by
          intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          have hd1 := hstep x hx.2.1 hx.2.2
          have hx1 : 1 ≤ x := by
            by_contra hx0
            have : x = 0 := by omega
            subst this
            simp at hx
          have hpow_eq : p ^ n = p ^ (n - 1) * p := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          let a := x % p ^ (n - 1)
          let b := x / p ^ (n - 1)
          have ha_lt : a < p ^ (n - 1) := Nat.mod_lt x (pow_pos hp.pos _)
          have hb_lt : b < p := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), mul_comm, ← hpow_eq]
            exact hx.1
          have hab : a + b * p ^ (n - 1) = x := by
            rw [mul_comm, Nat.mod_add_div]
          have ha_mod : a % p = 1 := by
            have hpd : p ∣ p ^ (n - 1) := dvd_pow_self p (by omega)
            rw [Nat.mod_mod_of_dvd x hpd]
            exact hx.2.1
          have ha1_pos : 1 ≤ a := by
            apply Nat.pos_of_ne_zero
            intro ha0
            rw [ha0] at ha_mod
            simp at ha_mod
          have ha_dvd : p ^ (n - 1) ∣ a ^ k' - 1 := by
            have hcong : a ≡ x [MOD p ^ (n - 1)] := Nat.mod_modEq x (p ^ (n - 1))
            have hpow_cong := hcong.pow k'
            have hxk1 : 1 ≤ x ^ k' := Nat.one_le_pow k' x hx1
            have hxd : 1 ≡ x ^ k' [MOD p ^ (n - 1)] := (Nat.modEq_iff_dvd' hxk1).mpr hd1
            have hak1 : 1 ≤ a ^ k' := Nat.one_le_pow k' a ha1_pos
            exact (Nat.modEq_iff_dvd' hak1).mp (hxd.trans hpow_cong.symm)
          rw [Finset.mem_image]
          refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr ha_lt, ha_mod, ha_dvd⟩, Finset.mem_range.mpr hb_lt⟩, hab⟩
        calc
          S.card ≤ ((T ×ˢ Finset.range p).image f).card := Finset.card_le_card hsub
          _ ≤ (T ×ˢ Finset.range p).card := Finset.card_image_le
          _ = T.card * p := by rw [Finset.card_product, Finset.card_range]
          _ ≤ k' * p := Nat.mul_le_mul_right p (ih k' hk'_lt (n - 1) hk'_pos)
          _ = k := by rw [hk', mul_comm]
      · have hsub : (Finset.range (p ^ n)).filter (fun x => x % p = 1 ∧ p ^ n ∣ x ^ k - 1) ⊆ {1} := by
          intro x hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          rw [Finset.mem_singleton]
          have hx1 : 1 ≤ x := by
            by_contra hx0
            have : x = 0 := by omega
            subst this
            simp at hx
          have hfact : x ^ k - 1 = (x - 1) * ∑ i ∈ Finset.range k, x ^ i := by
            have hgeom := geom_sum_mul (x : ℤ) k
            have hcast : ((x ^ k - 1 : ℕ) : ℤ) =
                ((x - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range k, x ^ i : ℕ) : ℤ) := by
              push_cast [hx1, Nat.one_le_pow k x hx1]
              linarith
            exact_mod_cast hcast
          rw [hfact] at hx
          have hsum_mod : (∑ i ∈ Finset.range k, x ^ i) % p = k % p := by
            have h1 : ∀ i ∈ Finset.range k, x ^ i % p = 1 % p := by
              intro i _
              have hxmod : x ≡ 1 [MOD p] := by
                rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
                exact hx.2.1
              have hpow := hxmod.pow i
              simpa [Nat.ModEq] using hpow
            rw [Finset.sum_nat_mod]
            have h2 : ∑ i ∈ Finset.range k, x ^ i % p = ∑ _i ∈ Finset.range k, 1 % p :=
              Finset.sum_congr rfl h1
            rw [h2, ← Finset.sum_nat_mod, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          have hnot_p : ¬ (p ∣ ∑ i ∈ Finset.range k, x ^ i) := by
            intro hd
            have h0 : (∑ i ∈ Finset.range k, x ^ i) % p = 0 := Nat.mod_eq_zero_of_dvd hd
            rw [hsum_mod] at h0
            exact hpdvd (Nat.dvd_of_mod_eq_zero h0)
          have hcop : Nat.Coprime (p ^ n) (∑ i ∈ Finset.range k, x ^ i) :=
            (hp.coprime_iff_not_dvd.mpr hnot_p).pow_left n
          have hdvd_x : p ^ n ∣ x - 1 := hcop.dvd_of_dvd_mul_right hx.2.2
          have hx_eq : x - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_x (by omega)
          omega
        calc
          ((Finset.range (p ^ n)).filter (fun x => x % p = 1 ∧ p ^ n ∣ x ^ k - 1)).card
              ≤ ({1} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton 1
          _ ≤ k := hk

/-- For any odd prime `p` and `n`, `k ≥ 1`, `(ZMod (p^n))ˣ` has at most `k ^ 2` `k`-th roots of unity. -/
theorem card_kthRootsUnits_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n k : ℕ)
    (hk : 1 ≤ k) :
    have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
    (kthRootsUnits k (p ^ n)).card ≤ k ^ 2 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hn0 : n = 0
  · subst hn0
    calc
      (kthRootsUnits k (p ^ 0)).card = (kthRootsUnits k 1).card :=
        kthRootsUnits_card_congr (pow_zero p)
      _ ≤ Fintype.card (ZMod 1)ˣ := Finset.card_le_univ _
      _ = 1 := by decide
      _ ≤ k ^ 2 := by nlinarith
  · have : Fact p.Prime := ⟨hp⟩
    have hdvd : p ∣ p ^ n := dvd_pow_self p hn0
    let red : (ZMod (p ^ n))ˣ →* (ZMod p)ˣ := Units.map (ZMod.castHom hdvd (ZMod p)).toMonoidHom
    let R0 := kthRootsUnits k p
    have hR0_card : R0.card ≤ k := by
      let poly : Polynomial (ZMod p) := Polynomial.X ^ k - 1
      have hne : poly ≠ 0 := by
        intro h0
        have hdeg : poly.natDegree = k := by
          dsimp [poly]
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow k
          · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
            omega
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
      have hmaps : ∀ r ∈ R0, r.val ∈ poly.roots.toFinset := by
        intro r hr
        have hr' : r ∈ kthRootsUnits k p := hr
        rw [kthRootsUnits, Finset.mem_filter] at hr'
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        simp [poly, ← Units.val_pow_eq_pow_val, hr'.2]
      have hinj : Set.InjOn (fun r : (ZMod p)ˣ => r.val) (R0 : Set (ZMod p)ˣ) :=
        fun _ _ _ _ h => Units.ext h
      calc
        R0.card ≤ poly.roots.toFinset.card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ ≤ poly.roots.card := Multiset.toFinset_card_le _
        _ ≤ poly.natDegree := Polynomial.card_roots' poly
        _ ≤ k := by
          dsimp [poly]
          exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hfiber : ∀ r0 ∈ R0, ((kthRootsUnits k (p ^ n)).filter (fun r => red r = r0)).card ≤ k := by
      intro r0 _
      let F := (kthRootsUnits k (p ^ n)).filter (fun r => red r = r0)
      change F.card ≤ k
      by_cases hne : F.Nonempty
      · obtain ⟨r1, hr1⟩ := hne
        have hr1_mem := Finset.mem_filter.mp hr1
        let T := (Finset.range (p ^ n)).filter (fun x => x % p = 1 ∧ p ^ n ∣ x ^ k - 1)
        have hmaps : ∀ r ∈ F, (r * r1⁻¹).val.val ∈ T := by
          intro r hr
          have hr_mem := Finset.mem_filter.mp hr
          let u := r * r1⁻¹
          have hu_pow : u ^ k = 1 := by
            rw [mul_pow, inv_pow, (Finset.mem_filter.mp hr_mem.1).2,
              (Finset.mem_filter.mp hr1_mem.1).2, inv_one, mul_one]
          have hu_red : red u = 1 := by
            rw [map_mul, map_inv, hr_mem.2, hr1_mem.2, mul_inv_cancel]
          have hu_modp : u.val.val % p = 1 := by
            have hcast : ZMod.castHom hdvd (ZMod p) u.val = 1 := congrArg Units.val hu_red
            have hnat : ((u.val.val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
              rw [← map_natCast (ZMod.castHom hdvd (ZMod p)), ZMod.natCast_zmod_val, hcast]
              simp
            have hmod : u.val.val ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ 1 p).mp hnat
            simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hmod
          have hu1 : 1 ≤ u.val.val := by
            by_contra hu0
            have : u.val.val = 0 := by omega
            rw [this] at hu_modp
            simp at hu_modp
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨ZMod.val_lt u.val, hu_modp, ?_⟩
          have hpow : ((u.val.val ^ k : ℕ) : ZMod (p ^ n)) = ((1 : ℕ) : ZMod (p ^ n)) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
            exact congrArg Units.val hu_pow
          have hmod : u.val.val ^ k ≡ 1 [MOD p ^ n] := (ZMod.natCast_eq_natCast_iff _ 1 _).mp hpow
          have h1 : 1 ≤ u.val.val ^ k := Nat.one_le_pow k _ hu1
          exact (Nat.modEq_iff_dvd' h1).mp hmod.symm
        have hinj : Set.InjOn (fun r : (ZMod (p ^ n))ˣ => (r * r1⁻¹).val.val) (F : Set (ZMod (p ^ n))ˣ) := by
          intro a _ b _ hab
          have h1 : (a * r1⁻¹).val = (b * r1⁻¹).val := ZMod.val_injective (p ^ n) hab
          exact mul_right_cancel (Units.ext h1)
        exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
          (card_pow_eq_one_mod_odd_prime_pow_one hp hp2 k n hk)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hmaps_red : ∀ r ∈ kthRootsUnits k (p ^ n), red r ∈ R0 := by
      intro r hr
      rw [kthRootsUnits, Finset.mem_filter] at hr
      change red r ∈ kthRootsUnits k p
      rw [kthRootsUnits, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← map_pow, hr.2, map_one]⟩
    calc
      (kthRootsUnits k (p ^ n)).card
          = ∑ r0 ∈ R0, ((kthRootsUnits k (p ^ n)).filter (fun r => red r = r0)).card := by
            rw [Finset.card_eq_sum_card_fiberwise hmaps_red]
      _ ≤ ∑ _r0 ∈ R0, k := Finset.sum_le_sum hfiber
      _ = R0.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * k := Nat.mul_le_mul_right k hR0_card
      _ = k ^ 2 := by ring

/-- For any prime `p` and `a`, `k ≥ 1`, `(ZMod (p^a))ˣ` has at most `2 * k ^ 2` `k`-th roots of unity. -/
theorem card_kthRootsUnits_prime_pow {p : ℕ} (hp : p.Prime) (a k : ℕ) (hk : 1 ≤ k) :
    have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
    (kthRootsUnits k (p ^ a)).card ≤ 2 * k ^ 2 := by
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  by_cases hp2 : p = 2
  · subst hp2
    have h1 := card_kthRootsUnits_two_pow k a hk
    have h2 : 2 * k ≤ 2 * k ^ 2 := by nlinarith
    exact h1.trans h2
  · have h1 := card_kthRootsUnits_odd_prime_pow hp hp2 a k hk
    have h2 : k ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    exact h1.trans h2

/-- CRT multiplicativity for `kthRootsUnits`. -/
theorem card_kthRootsUnits_mul {k a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b) :
    have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    (kthRootsUnits k (a * b)).card = (kthRootsUnits k a).card * (kthRootsUnits k b).card := by
  dsimp only
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let e := Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv
  let eprod : (ZMod a × ZMod b)ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ := MulEquiv.prodUnits
  let E : (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ := e.trans eprod
  have hbij : (kthRootsUnits k (a * b)).card =
      ((kthRootsUnits k a) ×ˢ (kthRootsUnits k b)).card := by
    apply Finset.card_bij (fun r _ => E r)
    · intro r hr
      rw [kthRootsUnits, Finset.mem_filter] at hr
      rw [Finset.mem_product, kthRootsUnits, kthRootsUnits, Finset.mem_filter, Finset.mem_filter]
      have hpow : E r ^ k = 1 := by rw [← map_pow, hr.2, map_one]
      have h1 : (E r).1 ^ k = 1 := congrArg Prod.fst hpow
      have h2 : (E r).2 ^ k = 1 := congrArg Prod.snd hpow
      exact ⟨⟨Finset.mem_univ _, h1⟩, ⟨Finset.mem_univ _, h2⟩⟩
    · intro r1 _ r2 _ h
      exact E.injective h
    · intro p hp
      rw [Finset.mem_product, kthRootsUnits, kthRootsUnits, Finset.mem_filter, Finset.mem_filter] at hp
      refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
      rw [kthRootsUnits, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply E.injective
      rw [map_pow, E.apply_symm_apply, map_one]
      exact Prod.ext hp.1.2 hp.2.2
  rw [hbij, Finset.card_product]

/-- Bound on `k`-th roots of unity in `(ZMod (m ^ k))ˣ`: at most `(2 * k ^ 2) ^ ω(m)`. -/
theorem card_kthRootsUnits_pow_le (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    have : NeZero (m ^ k) := ⟨(pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) k).ne'⟩
    (kthRootsUnits k (m ^ k)).card ≤ (2 * k ^ 2) ^ m.primeFactors.card := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    dsimp only
    have : NeZero (m ^ k) := ⟨(pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) k).ne'⟩
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero]
      calc
        (kthRootsUnits k (1 ^ k)).card = (kthRootsUnits k 1).card :=
          kthRootsUnits_card_congr (one_pow k)
        _ ≤ Fintype.card (ZMod 1)ˣ := Finset.card_le_univ _
        _ = 1 := by decide
    · have hm_gt : 1 < m := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm_gt.ne'
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      let a := m.factorization p
      have ha_pos : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have ha_ne : a ≠ 0 := by omega
      let q := p ^ a
      let m' := m / q
      have hq_dvd : q ∣ m := Nat.ordProj_dvd m p
      have hm_eq : q * m' = m := Nat.mul_div_cancel' hq_dvd
      have hq_pos : 1 ≤ q := Nat.one_le_pow a p hp.pos
      have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_pos
      have hm'_lt : m' < m :=
        Nat.div_lt_self (by omega) (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow ha_ne p))
      have hcop : Nat.Coprime q m' := by
        have hnot : ¬ (p ∣ m') := by
          intro hd
          have h1 : p ^ (a + 1) ∣ m := by
            rw [pow_succ, ← hm_eq]
            exact Nat.mul_dvd_mul_left q hd
          have h2 : a + 1 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hnot).pow_left a
      have hpow_eq : m ^ k = q ^ k * m' ^ k := by
        rw [← mul_pow, hm_eq]
      have hpf : m.primeFactors.card = m'.primeFactors.card + 1 := by
        have hpf_eq : m.primeFactors = insert p m'.primeFactors := by
          rw [← hm_eq, Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_pow p ha_ne,
            hp.primeFactors]
          simp
        have hp_not : p ∉ m'.primeFactors := by
          intro hmem
          have hd := (Nat.mem_primeFactors.mp hmem).2.1
          have hcp : Nat.Coprime p m' := hcop.coprime_dvd_left (dvd_pow_self p ha_ne)
          exact hp.ne_one (Nat.dvd_one.mp (Nat.dvd_gcd dvd_rfl hd |>.trans (by rw [hcp])))
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not]
      have : NeZero (q ^ k) := ⟨(pow_pos (by omega : 0 < q) k).ne'⟩
      have : NeZero (m' ^ k) := ⟨(pow_pos (by omega : 0 < m') k).ne'⟩
      have : NeZero (q ^ k * m' ^ k) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
      have hmul_card : (kthRootsUnits k (m ^ k)).card =
          (kthRootsUnits k (q ^ k)).card * (kthRootsUnits k (m' ^ k)).card :=
        (kthRootsUnits_card_congr hpow_eq).trans (card_kthRootsUnits_mul (k := k) (hcop.pow k k))
      rw [hmul_card, hpf, pow_succ, mul_comm _ (2 * k ^ 2)]
      have : NeZero (p ^ (a * k)) := ⟨(pow_pos hp.pos (a * k)).ne'⟩
      have hq_bound : (kthRootsUnits k (q ^ k)).card ≤ 2 * k ^ 2 := by
        rw [kthRootsUnits_card_congr (show q ^ k = p ^ (a * k) by rw [← pow_mul])]
        exact card_kthRootsUnits_prime_pow hp (a * k) k hk
      exact Nat.mul_le_mul hq_bound (ih m' hm'_lt hm'_pos)

/-- Asymptotic bound: for any `k ≥ 1` and `ε > 0`, `|(kthRootsUnits k (m^k))| ≤ C * m^ε`. -/
theorem card_kthRootsUnits_pow_le_rpow {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (hm : 1 ≤ m),
      have : NeZero (m ^ k) := ⟨(pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) k).ne'⟩
      ((kthRootsUnits k (m ^ k)).card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  have hB : 1 ≤ 2 * k ^ 2 := by nlinarith
  obtain ⟨C, hC, hbound⟩ := pow_card_primeFactors_le_rpow hB hε
  refine ⟨C, hC, fun m hm => ?_⟩
  dsimp only
  have : NeZero (m ^ k) := ⟨(pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) k).ne'⟩
  calc
    ((kthRootsUnits k (m ^ k)).card : ℝ)
        ≤ (((2 * k ^ 2) ^ m.primeFactors.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_kthRootsUnits_pow_le k m hk hm)
    _ = ((2 * k ^ 2 : ℕ) : ℝ) ^ m.primeFactors.card := by push_cast; rfl
    _ ≤ C * (m : ℝ) ^ ε := hbound m hm

/-!
## Part 2: Elementary Positive Density of Smooth Numbers

We prove via elementary Mertens bounds (from `n!`) and a logarithmic-weight induction
that for any `η ∈ (0, 1]`, `|smoothSet P ⌊P^η⌋| ≥ c(η) * P` for all sufficiently large `P`.
-/

/-- Lower bound `n * log n - n ≤ log (n!)` from `n^n / n! ≤ exp n`. -/
theorem log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le n
  have hmul : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hexp
  have hlog := Real.log_le_log (pow_pos hn_pos n) hmul
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog
  linarith

/-- Upper bound `log (n!) ≤ n * log n` from `n! ≤ n^n`. -/
theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hlog := Real.log_le_log hfac_pos hle
  rw [Real.log_pow] at hlog
  exact hlog

/-- Prime factorization expansion of `log (n!)` in terms of `factorization`. -/
theorem log_factorial_eq_sum_factorization (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hpf : n.factorial.primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp.one_le, (hp.dvd_factorial.mp hdvd)⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, hfac_ne⟩
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ^ (n.factorial.factorization p) := by
    have hnat : n.factorial =
        ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hfac_ne).symm
    rw [hpf] at hnat
    conv_lhs => rw [hnat]
    push_cast
    rfl
  rw [hprod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    exact (pow_pos (by exact_mod_cast hprime.pos : (0 : ℝ) < (p : ℝ)) _).ne'

/-- Elementary Mertens upper bound: `∑_{p ≤ n} (log p) / p ≤ 2 * log n`. -/
theorem sum_prime_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      ((n : ℝ) / 2) * (Real.log (p : ℝ) / (p : ℝ)) ≤
        (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hprime : p.Prime := hmem.2
    have hple : p ≤ n := (Finset.mem_Icc.mp hmem.1).2
    have hlt : n < p ^ (n + 1) := by
      calc
        n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ p ^ (n + 1) := Nat.pow_le_pow_left hprime.two_le (n + 1)
    have hval : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 1), n / p ^ i := by
      have : Fact p.Prime := ⟨hprime⟩
      rw [Nat.factorization_def _ hprime]
      exact multiplicity_factorial (Nat.log_lt_of_lt_pow (by omega) hlt)
    have hge_div : n / p ≤ n.factorial.factorization p := by
      rw [hval]
      have h1mem : 1 ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hle := Finset.single_le_sum (f := fun i => n / p ^ i)
        (fun _ _ => Nat.zero_le _) h1mem
      simpa using hle
    have hdiv_ge : (n : ℝ) / (2 * (p : ℝ)) ≤ (n / p : ℕ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ n / p := Nat.div_pos hple hprime.pos
      have hmod : n % p < p := Nat.mod_lt n hprime.pos
      have hnat : n ≤ (n / p) * (2 * p) := by
        have hdm := Nat.div_add_mod n p
        nlinarith
      exact_mod_cast hnat
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have h1 : (n : ℝ) / (2 * (p : ℝ)) ≤ (n.factorial.factorization p : ℝ) :=
      hdiv_ge.trans (by exact_mod_cast hge_div)
    calc
      ((n : ℝ) / 2) * (Real.log (p : ℝ) / (p : ℝ))
          = ((n : ℝ) / (2 * (p : ℝ))) * Real.log (p : ℝ) := by ring
      _ ≤ (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hlog_nn
  have hsum : ((n : ℝ) / 2) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ((n : ℝ) / 2) * (Real.log (p : ℝ) / (p : ℝ))
          ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum hterm
      _ = Real.log (n.factorial : ℝ) := (log_factorial_eq_sum_factorization n).symm
      _ ≤ (n : ℝ) * Real.log (n : ℝ) := log_factorial_le n hn
  nlinarith

/-- Helper: geometric tail `∑_{i=2}^{m} r^i ≤ r^2 / (1 - r)` for `0 ≤ r < 1`. -/
lemma sum_Ico_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ i ∈ Finset.Ico 2 (m + 2), r ^ i ≤ r ^ 2 / (1 - r) := by
  have hsub : 0 < 1 - r := by linarith
  induction m with
  | zero =>
    simp
    exact div_nonneg (sq_nonneg r) hsub.le
  | succ k ih =>
    have h1 : ∑ i ∈ Finset.Ico 2 (k + 1 + 2), r ^ i =
        r ^ 2 * ∑ j ∈ Finset.range (k + 1), r ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun i _ => i - 2)
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [← pow_add, show 2 + (i - 2) = i by omega]
    rw [h1, geom_sum_eq hr1.ne]
    have hnum : (r ^ (k + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have hr1' : r - 1 ≠ 0 := by linarith
      have h1r' : 1 - r ≠ 0 := by linarith
      rw [show (r ^ (k + 1) - 1) / (r - 1) = (1 - r ^ (k + 1)) / (1 - r) by
        field_simp; ring]
      apply div_le_div_of_nonneg_right _ hsub.le
      have : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _
      linarith
    calc
      r ^ 2 * ((r ^ (k + 1) - 1) / (r - 1)) ≤ r ^ 2 * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hnum (sq_nonneg r)
      _ = r ^ 2 / (1 - r) := by ring

/-- Helper: telescoping bound `∑_{m=2}^n (1/√(m-1) - 1/√m) ≤ 1`. -/
lemma sum_Icc_two_inv_sqrt_sub_le (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n,
      (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < 1
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
    · by_cases hk1 : k = 1
      · subst hk1
        have hIcc : Finset.Icc 2 2 = {2} := by decide
        rw [hIcc, Finset.sum_singleton]
        norm_num
      · have hge2 : 2 ≤ k := by omega
        have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have htel : ∀ m : ℕ, 2 ≤ m →
            ∑ j ∈ Finset.Icc 2 m,
              (1 / Real.sqrt ((j - 1 : ℕ) : ℝ) - 1 / Real.sqrt (j : ℝ)) =
            1 - 1 / Real.sqrt (m : ℝ) := by
          intro m hm
          induction m with
          | zero => omega
          | succ r ihr =>
            by_cases hr : r = 1
            · subst hr
              have : Finset.Icc 2 2 = {2} := by decide
              rw [this, Finset.sum_singleton]
              norm_num
            · have hr2 : 2 ≤ r := by omega
              have hsp : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                ext x
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              rw [hsp, Finset.sum_insert (by simp), ihr hr2]
              have hsub : ((r + 1 - 1 : ℕ) : ℝ) = (r : ℝ) := by norm_num
              rw [hsub]
              ring
        rw [htel k hge2]
        have hsub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by norm_num
        rw [hsub]
        have hpos : 0 ≤ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
        linarith

/-- Elementary Mertens lower bound: `log n - 9 ≤ ∑_{p ≤ n} (log p) / p`. -/
theorem sum_prime_log_div_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) ≤
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hprime : p.Prime := hmem.2
    have hp2 : 2 ≤ p := hprime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hlt : n < p ^ (n + 2) := by
      calc
        n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ p ^ (n + 2) := Nat.pow_le_pow_left hp2 (n + 2)
    have hval : n.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (n + 2), n / p ^ i := by
      have : Fact p.Prime := ⟨hprime⟩
      rw [Nat.factorization_def _ hprime]
      exact multiplicity_factorial (Nat.log_lt_of_lt_pow (by omega) hlt)
    have hval_split : (n.factorial.factorization p : ℝ) ≤
        (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hval]
      have hIco : Finset.Ico 1 (n + 2) = insert 1 (Finset.Ico 2 (n + 2)) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      push_cast
      have h1 : ((n / p ^ 1 : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
        rw [pow_one]
        exact Nat.cast_div_le
      have h2 : ∑ i ∈ Finset.Ico 2 (n + 2), ((n / p ^ i : ℕ) : ℝ) ≤
          (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        calc
          ∑ i ∈ Finset.Ico 2 (n + 2), ((n / p ^ i : ℕ) : ℝ)
              ≤ ∑ i ∈ Finset.Ico 2 (n + 2), (n : ℝ) * ((p : ℝ)⁻¹) ^ i := by
                apply Finset.sum_le_sum
                intro i _
                calc
                  ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) / ((p ^ i : ℕ) : ℝ) := Nat.cast_div_le
                  _ = (n : ℝ) * ((p : ℝ)⁻¹) ^ i := by
                    push_cast
                    rw [inv_pow, div_eq_mul_inv]
          _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 (n + 2), ((p : ℝ)⁻¹) ^ i := by
                rw [← Finset.mul_sum]
          _ ≤ (n : ℝ) * (((p : ℝ)⁻¹) ^ 2 / (1 - (p : ℝ)⁻¹)) := by
                apply mul_le_mul_of_nonneg_left _ hn_pos.le
                have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
                have hr1 : (p : ℝ)⁻¹ < 1 := by
                  rw [inv_lt_one_iff₀]
                  right
                  exact_mod_cast hprime.one_lt
                exact sum_Ico_two_pow_le hr0 hr1 n
          _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
                have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
                  linarith
                field_simp
      linarith
    have hlog_sqrt : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (Real.sqrt (p : ℝ)) = Real.log (p : ℝ) / 2 := Real.log_sqrt hp_pos.le
      linarith
    have htail : Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        simp
      have hp1_pos' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [hp_sub]
      have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hsp1 : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr hp1_pos'
      have hdiff : 1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ) =
          1 / (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) *
            (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1))) := by
        have hsq : Real.sqrt (p : ℝ) ^ 2 - Real.sqrt ((p : ℝ) - 1) ^ 2 = 1 := by
          rw [Real.sq_sqrt hp_pos.le, Real.sq_sqrt hp1_pos'.le]
          ring
        have hsum_pos : 0 < Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1) := by linarith
        field_simp
        nlinarith [hsq]
      rw [hdiff]
      have hden_le : Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) *
          (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) ≤
          2 * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) := by
        have h1 : Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
        have h2 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
          Real.mul_self_sqrt hp_pos.le
        calc
          Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) *
              (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1))
              ≤ Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) * (2 * Real.sqrt (p : ℝ)) := by
                apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * Real.sqrt ((p : ℝ) - 1) := by ring
          _ = 2 * (p : ℝ) * Real.sqrt ((p : ℝ) - 1) := by rw [h2]
      have h4p : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt ((p : ℝ) - 1) := by
        have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have hsq : (Real.sqrt (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((p : ℝ) - 1)) ^ 2 := by
          rw [Real.sq_sqrt hp_pos.le, mul_pow, Real.sq_sqrt hp1_pos'.le]
          nlinarith
        nlinarith [hsp, hsp1]
      calc
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
            ≤ (2 * Real.sqrt (p : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hlog_sqrt (by positivity)
        _ ≤ 4 / ((p : ℝ) * Real.sqrt ((p : ℝ) - 1)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq1 : Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1) = (p : ℝ) - 1 :=
                Real.mul_self_sqrt hp1_pos'.le
              calc
                2 * Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt ((p : ℝ) - 1))
                    ≤ 2 * (2 * Real.sqrt ((p : ℝ) - 1)) * ((p : ℝ) * Real.sqrt ((p : ℝ) - 1)) := by
                      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = 4 * ((p : ℝ) * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1))) := by ring
                _ = 4 * ((p : ℝ) * ((p : ℝ) - 1)) := by rw [hsq1]
        _ = 8 / (2 * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) := by ring
        _ ≤ 8 / (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) *
              (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1))) := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
        _ = 8 * (1 / (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) *
              (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)))) := by ring
    calc
      (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hval_split hlog_nn
      _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      _ ≤ (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) := by
            linarith [mul_le_mul_of_nonneg_left htail hn_pos.le]
  have hsub_primes : (Finset.Icc 1 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hm.2.two_le, (Finset.mem_Icc.mp hm.1).2⟩
  have htail_sum :
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) ≤ 1 := by
    calc
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))
          ≤ ∑ m ∈ Finset.Icc 2 n,
              (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub_primes
            intro m hm _
            have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
            have h1 : (0 : ℝ) < Real.sqrt ((m - 1 : ℕ) : ℝ) :=
              Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m - 1))
            have h2 : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m - 1 ≤ m))
            have h3 : 1 / Real.sqrt (m : ℝ) ≤ 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) :=
              one_div_le_one_div_of_le h1 h2
            linarith
      _ ≤ 1 := sum_Icc_two_inv_sqrt_sub_le n
  have hmain : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤
      (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
        8 * (n : ℝ) := by
    calc
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ)
          ≤ Real.log (n.factorial : ℝ) := log_factorial_ge n hn
      _ = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) :=
            log_factorial_eq_sum_factorization n
      _ ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            ((n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
              (n : ℝ) * (8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)))) :=
            Finset.sum_le_sum hterm
      _ = (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
            8 * (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            ring
      _ ≤ (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
            8 * (n : ℝ) * 1 := by
            nlinarith [htail_sum]
      _ = (n : ℝ) * (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
            8 * (n : ℝ) := by ring
  nlinarith

/-- Lower bound on `∑_{Y^(1/3) < p ≤ Y} (log p) / p` for `Y ≥ exp 60`. -/
theorem sum_prime_log_div_cube_gt_ge (Y : ℕ) (hY : Real.exp 60 ≤ (Y : ℝ)) :
    Real.log (Y : ℝ) / 6 ≤
      ∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => Y < p ^ 3),
        Real.log (p : ℝ) / (p : ℝ) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (Real.exp_pos 60) hY
  have hY_ge1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (Y : ℝ) := (Real.one_le_exp (by norm_num)).trans hY
    exact_mod_cast this
  have hlogY : 60 ≤ Real.log (Y : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 60) hY
    rwa [Real.log_exp] at h
  let Z : ℕ := Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 3))
  have hZ_le_real : (Z : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hZ_ge1 : 1 ≤ Z := by
    have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast hY_ge1) (by norm_num)
    exact Nat.le_floor h1
  have hZ_log : Real.log (Z : ℝ) ≤ Real.log (Y : ℝ) / 3 := by
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have h1 := Real.log_le_log hZ_pos hZ_le_real
    rw [Real.log_rpow hY_pos] at h1
    linarith
  have hpart :
      ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => Y < p ^ 3),
          Real.log (p : ℝ) / (p : ℝ)) +
        (∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => ¬ (Y < p ^ 3)),
          Real.log (p : ℝ) / (p : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hsmall_sub :
      ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => ¬ (Y < p ^ 3)) ⊆
        (Finset.Icc 1 Z).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp.1.1.1, ?_⟩, hp.1.2⟩
    have hp3 : (p : ℝ) ^ (3 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast (Nat.not_lt.mp hp.2)
    have hpr : (p : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : ((p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (Y : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hp3 (by norm_num)
      have h2 : ((p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    exact Nat.le_floor hpr
  have hsmall_le :
      ∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => ¬ (Y < p ^ 3)),
        Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (Z : ℝ) := by
    calc
      ∑ p ∈ ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => ¬ (Y < p ^ 3)),
          Real.log (p : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsmall_sub
            intro p hp _
            have hprime : p.Prime := (Finset.mem_filter.mp hp).2
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (by positivity)
      _ ≤ 2 * Real.log (Z : ℝ) := sum_prime_log_div_le Z hZ_ge1
  have hfull_ge := sum_prime_log_div_ge Y hY_ge1
  linarith

/-- Induction step for elementary positive density of `Y`-smooth numbers up to `X ≤ Y^((m+3)/3)`. -/
theorem smoothSet_card_ge_step (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ X Y : ℕ, Real.exp 60 ≤ (Y : ℝ) → X ^ 3 ≤ Y ^ (m + 3) →
      c * (X : ℝ) ≤ ((smoothSet X Y).card : ℝ) := by
  induction m with
  | zero =>
    refine ⟨1, one_pos, fun X Y _ hXY => ?_⟩
    simp only [zero_add] at hXY
    have hXleY : X ≤ Y := by
      by_contra h
      have hlt : Y < X := Nat.lt_of_not_ge h
      have : Y ^ 3 < X ^ 3 := Nat.pow_lt_pow_left hlt (by omega)
      omega
    have heq : smoothSet X Y = Finset.Icc 1 X := by
      ext n
      rw [mem_smoothSet, Finset.mem_Icc]
      constructor
      · intro h; exact ⟨h.1, h.2.1⟩
      · intro h
        refine ⟨h.1, h.2, fun p _ hdvd => ?_⟩
        exact (Nat.le_of_dvd (by omega) hdvd).trans (h.2.trans hXleY)
    rw [heq, Nat.card_Icc]
    have : X + 1 - 1 = X := by omega
    rw [this, one_mul]
  | succ m ih =>
    obtain ⟨c, hc_pos, hc_bound⟩ := ih
    let c' : ℝ := min 1 (c / (4 * ((m : ℝ) + 4)))
    have hc'_pos : 0 < c' := lt_min one_pos (by positivity)
    refine ⟨c', hc'_pos, fun X Y hY hXY => ?_⟩
    by_cases hXleY : X ≤ Y
    · have heq : smoothSet X Y = Finset.Icc 1 X := by
        ext n
        rw [mem_smoothSet, Finset.mem_Icc]
        constructor
        · intro h; exact ⟨h.1, h.2.1⟩
        · intro h
          refine ⟨h.1, h.2, fun p _ hdvd => ?_⟩
          exact (Nat.le_of_dvd (by omega) hdvd).trans (h.2.trans hXleY)
      rw [heq, Nat.card_Icc]
      have : X + 1 - 1 = X := by omega
      rw [this]
      have hc'1 : c' ≤ 1 := min_le_left _ _
      nlinarith
    · have hYltX : Y < X := Nat.lt_of_not_ge hXleY
      have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (Real.exp_pos 60) hY
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hlogY_pos : 0 < Real.log (Y : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 60) hY
        rw [Real.log_exp] at h
        linarith
      have hlogX_pos : 0 < Real.log (X : ℝ) :=
        lt_of_lt_of_le hlogY_pos (Real.log_le_log hY_pos (by exact_mod_cast hYltX.le))
      let Pset := ((Finset.Icc 1 Y).filter Nat.Prime).filter (fun p => Y < p ^ 3)
      have hdouble :
          ∑ p ∈ Pset, Real.log (p : ℝ) * ((smoothSet (X / p) Y).card : ℝ) ≤
            ((smoothSet X Y).card : ℝ) * Real.log (X : ℝ) := by
        have h1 : ∀ p ∈ Pset,
            ((smoothSet (X / p) Y).card : ℝ) ≤
              (((smoothSet X Y).filter (fun n => p ∣ n)).card : ℝ) := by
          intro p hp
          have hprime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hpleY : p ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          have hmaps : ∀ a ∈ smoothSet (X / p) Y, p * a ∈ (smoothSet X Y).filter (fun n => p ∣ n) := by
            intro a ha
            rw [mem_smoothSet] at ha
            rw [Finset.mem_filter, mem_smoothSet]
            refine ⟨⟨by nlinarith [hprime.pos, ha.1], ?_, ?_⟩, dvd_mul_right p a⟩
            · exact (Nat.mul_le_mul_left p ha.2.1).trans (Nat.mul_div_le X p)
            · intro q hq hdvd
              rcases hq.dvd_mul.mp hdvd with hqp | hqa
              · exact (Nat.le_of_dvd hprime.pos hqp).trans hpleY
              · exact ha.2.2 q hq hqa
          have hinj : Set.InjOn (fun a => p * a) (smoothSet (X / p) Y : Set ℕ) :=
            fun _ _ _ _ h => mul_left_cancel₀ hprime.ne_zero h
          exact_mod_cast Finset.card_le_card_of_injOn _ hmaps hinj
        have h2 : ∑ p ∈ Pset, Real.log (p : ℝ) * ((smoothSet (X / p) Y).card : ℝ) ≤
            ∑ p ∈ Pset, Real.log (p : ℝ) * (((smoothSet X Y).filter (fun n => p ∣ n)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hprime : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          exact mul_le_mul_of_nonneg_left (h1 p hp)
            (Real.log_nonneg (by exact_mod_cast hprime.one_le))
        have h3 : ∑ p ∈ Pset, Real.log (p : ℝ) * (((smoothSet X Y).filter (fun n => p ∣ n)).card : ℝ) =
            ∑ n ∈ smoothSet X Y, ∑ p ∈ Pset.filter (fun p => p ∣ n), Real.log (p : ℝ) := by
          trans ∑ p ∈ Pset, ∑ n ∈ (smoothSet X Y).filter (fun n => p ∣ n), Real.log (p : ℝ)
          · apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          · simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
        have h4 : ∀ n ∈ smoothSet X Y,
            ∑ p ∈ Pset.filter (fun p => p ∣ n), Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
          intro n hn
          rw [mem_smoothSet] at hn
          have hprod_dvd : (∏ p ∈ Pset.filter (fun p => p ∣ n), p) ∣ n := by
            apply Finset.prod_primes_dvd
            · intro p hp
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.prime
            · intro p hp
              exact (Finset.mem_filter.mp hp).2
          have hprod_le : (∏ p ∈ Pset.filter (fun p => p ∣ n), p) ≤ n :=
            Nat.le_of_dvd (by omega) hprod_dvd
          have hprod_pos : (0 : ℝ) < ((∏ p ∈ Pset.filter (fun p => p ∣ n), p : ℕ) : ℝ) := by
            have hnat : 0 < ∏ p ∈ Pset.filter (fun p => p ∣ n), p := by
              apply Finset.prod_pos
              intro p hp
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.pos
            exact_mod_cast hnat
          calc
            ∑ p ∈ Pset.filter (fun p => p ∣ n), Real.log (p : ℝ)
                = Real.log (∏ p ∈ Pset.filter (fun p => p ∣ n), (p : ℝ)) := by
                  rw [Real.log_prod]
                  intro p hp
                  exact (Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp
                    (Finset.mem_filter.mp hp).1).1).2.pos).ne'
            _ = Real.log (((∏ p ∈ Pset.filter (fun p => p ∣ n), p : ℕ) : ℝ)) := by
                  rw [Nat.cast_prod]
            _ ≤ Real.log (n : ℝ) :=
                  Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
            _ ≤ Real.log (X : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn.2.1)
        calc
          ∑ p ∈ Pset, Real.log (p : ℝ) * ((smoothSet (X / p) Y).card : ℝ)
              ≤ ∑ n ∈ smoothSet X Y, ∑ p ∈ Pset.filter (fun p => p ∣ n), Real.log (p : ℝ) :=
                h2.trans h3.le
          _ ≤ ∑ _n ∈ smoothSet X Y, Real.log (X : ℝ) := Finset.sum_le_sum h4
          _ = ((smoothSet X Y).card : ℝ) * Real.log (X : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hterm_ge : ∀ p ∈ Pset,
          (c / 2) * (X : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤
            Real.log (p : ℝ) * ((smoothSet (X / p) Y).card : ℝ) := by
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hprime : p.Prime := (Finset.mem_filter.mp hmem.1).2
        have hpleY : p ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).2
        have hYltp3 : Y < p ^ 3 := hmem.2
        have hdiv_cube : (X / p) ^ 3 ≤ Y ^ (m + 3) := by
          have h1 : (X / p) ^ 3 * p ^ 3 ≤ X ^ 3 := by
            rw [← mul_pow]
            exact Nat.pow_le_pow_left (Nat.div_mul_le_self X p) 3
          have h2 : Y ^ (m + 3) * Y = Y ^ (m + 1 + 3) := by
            rw [← pow_succ, show m + 3 + 1 = m + 1 + 3 by omega]
          have h3 : (X / p) ^ 3 * p ^ 3 ≤ Y ^ (m + 3) * Y := h1.trans (by rwa [h2])
          have h4 : (X / p) ^ 3 * Y ≤ (X / p) ^ 3 * p ^ 3 :=
            Nat.mul_le_mul_left _ hYltp3.le
          have hYpos : 0 < Y := by exact_mod_cast hY_pos
          exact Nat.le_of_mul_le_mul_right (h4.trans h3) hYpos
        have hih := hc_bound (X / p) Y hY hdiv_cube
        have hdiv_ge : (X : ℝ) / (2 * (p : ℝ)) ≤ ((X / p : ℕ) : ℝ) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
          rw [div_le_iff₀ (by positivity)]
          have hpleX : p ≤ X := hpleY.trans hYltX.le
          have h1 : 1 ≤ X / p := Nat.div_pos hpleX hprime.pos
          have hmod : X % p < p := Nat.mod_lt X hprime.pos
          have hdm := Nat.div_add_mod X p
          have hnat : X ≤ (X / p) * (2 * p) := by nlinarith
          exact_mod_cast hnat
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hprime.one_le)
        calc
          (c / 2) * (X : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
              = Real.log (p : ℝ) * (c * ((X : ℝ) / (2 * (p : ℝ)))) := by ring
          _ ≤ Real.log (p : ℝ) * (c * ((X / p : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_ge hc_pos.le) hlog_nn
          _ ≤ Real.log (p : ℝ) * ((smoothSet (X / p) Y).card : ℝ) :=
              mul_le_mul_of_nonneg_left hih hlog_nn
      have hsum_ge : (c / 2) * (X : ℝ) * (Real.log (Y : ℝ) / 6) ≤
          ((smoothSet X Y).card : ℝ) * Real.log (X : ℝ) := by
        calc
          (c / 2) * (X : ℝ) * (Real.log (Y : ℝ) / 6)
              ≤ (c / 2) * (X : ℝ) * ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) :=
                mul_le_mul_of_nonneg_left (sum_prime_log_div_cube_gt_ge Y hY) (by positivity)
          _ = ∑ p ∈ Pset, (c / 2) * (X : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
                rw [Finset.mul_sum]
          _ ≤ ∑ p ∈ Pset, Real.log (p : ℝ) * ((smoothSet (X / p) Y).card : ℝ) :=
                Finset.sum_le_sum hterm_ge
          _ ≤ ((smoothSet X Y).card : ℝ) * Real.log (X : ℝ) := hdouble
      have hlogX_le : Real.log (X : ℝ) ≤ (((m : ℝ) + 4) / 3) * Real.log (Y : ℝ) := by
        have h1 : (X : ℝ) ^ (3 : ℕ) ≤ (Y : ℝ) ^ (m + 1 + 3) := by exact_mod_cast hXY
        have h2 := Real.log_le_log (pow_pos hX_pos 3) h1
        rw [Real.log_pow, Real.log_pow] at h2
        push_cast at h2
        linarith
      have hfinal : (c / (4 * ((m : ℝ) + 4))) * (X : ℝ) ≤ ((smoothSet X Y).card : ℝ) := by
        have hden : 0 < (m : ℝ) + 4 := by positivity
        have hmul : (c / (4 * ((m : ℝ) + 4))) * (X : ℝ) * Real.log (X : ℝ) ≤
            ((smoothSet X Y).card : ℝ) * Real.log (X : ℝ) := by
          calc
            (c / (4 * ((m : ℝ) + 4))) * (X : ℝ) * Real.log (X : ℝ)
                ≤ (c / (4 * ((m : ℝ) + 4))) * (X : ℝ) * ((((m : ℝ) + 4) / 3) * Real.log (Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlogX_le (by positivity)
            _ = (c / 2) * (X : ℝ) * (Real.log (Y : ℝ) / 6) := by
                  field_simp
                  ring
            _ ≤ ((smoothSet X Y).card : ℝ) * Real.log (X : ℝ) := hsum_ge
        exact le_of_mul_le_mul_right hmul hlogX_pos
      have hc'_le : c' ≤ c / (4 * ((m : ℝ) + 4)) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hc'_le hX_pos.le).trans hfinal

/-- Positive density of smooth numbers: for any `η ∈ (0, 1]`, there exist `c > 0` and `P0 ≥ 1`
such that `|smoothSet P ⌊P^η⌋| ≥ c * P` for all `P ≥ P0`. -/
theorem exists_smoothSet_card_ge {η : ℝ} (hη0 : 0 < η) (_hη1 : η ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ P0 : ℕ, 1 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P →
      c * (P : ℝ) ≤ ((smoothSet P (Nat.floor ((P : ℝ) ^ η))).card : ℝ) := by
  let m : ℕ := Nat.ceil (3 / η) + 1
  obtain ⟨c, hc_pos, hc_bound⟩ := smoothSet_card_ge_step m
  have hm_gt : 3 / η < (m : ℝ) := by
    have h1 : 3 / η ≤ (Nat.ceil (3 / η) : ℝ) := Nat.le_ceil _
    have hm_eq : (m : ℝ) = (Nat.ceil (3 / η) : ℝ) + 1 := by simp [m]
    linarith
  have hexp_gt : 1 < η * (((m : ℝ) + 3) / 3) := by
    have h1 : 3 < η * (m : ℝ) := by
      have := mul_lt_mul_of_pos_left hm_gt hη0
      rwa [mul_div_cancel₀ _ hη0.ne'] at this
    nlinarith
  let δ : ℝ := η * (((m : ℝ) + 3) / 3) - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let P1 : ℝ := max (Real.exp (61 / η)) ((2 : ℝ) ^ (((m : ℝ) + 3) / (3 * δ)) + 1)
  let P0 : ℕ := max 2 (Nat.ceil P1)
  refine ⟨c, hc_pos, P0, by omega, fun P hP => ?_⟩
  have hP_ge2 : 2 ≤ P := le_trans (le_max_left _ _) hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hP_ge_P1 : P1 ≤ (P : ℝ) := (Nat.le_ceil P1).trans (by exact_mod_cast (le_trans (le_max_right _ _) hP))
  have hP_ge_exp : Real.exp (61 / η) ≤ (P : ℝ) := (le_max_left _ _).trans hP_ge_P1
  have hPη_ge : Real.exp 61 ≤ (P : ℝ) ^ η := by
    have h1 := Real.rpow_le_rpow (Real.exp_pos _).le hP_ge_exp hη0.le
    rw [← Real.exp_mul, div_mul_cancel₀ _ hη0.ne'] at h1
    exact h1
  let Y : ℕ := Nat.floor ((P : ℝ) ^ η)
  have hY_ge_half : (P : ℝ) ^ η / 2 ≤ (Y : ℝ) := by
    have h1 : (P : ℝ) ^ η - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ (P : ℝ) ^ η := by
      have : (2 : ℝ) ≤ Real.exp 61 := by
        have h61 := Real.add_one_le_exp (61 : ℝ)
        linarith
      exact this.trans hPη_ge
    linarith
  have hY_ge_exp60 : Real.exp 60 ≤ (Y : ℝ) := by
    have h1 : Real.exp 60 ≤ Real.exp 61 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hmul : Real.exp 60 * 2 ≤ Real.exp 60 * Real.exp 1 :=
        mul_le_mul_of_nonneg_left he (Real.exp_pos 60).le
      rw [← Real.exp_add] at hmul
      norm_num at hmul
      linarith
    linarith
  have hP_ge_two : (2 : ℝ) ^ (((m : ℝ) + 3) / (3 * δ)) ≤ (P : ℝ) := by
    have h1 : (2 : ℝ) ^ (((m : ℝ) + 3) / (3 * δ)) + 1 ≤ (P : ℝ) :=
      (le_max_right _ _).trans hP_ge_P1
    linarith
  have hcube : P ^ 3 ≤ Y ^ (m + 3) := by
    exact_mod_cast (by
      have hpow_ge : (2 : ℝ) ^ (((m : ℝ) + 3) / 3) ≤ (P : ℝ) ^ δ := by
        have h1 := Real.rpow_le_rpow (by positivity) hP_ge_two hδ.le
        rw [← Real.rpow_mul (by positivity)] at h1
        have hexp : ((m : ℝ) + 3) / (3 * δ) * δ = ((m : ℝ) + 3) / 3 := by
          field_simp
        rwa [hexp] at h1
      have hP_le : (P : ℝ) ≤ ((P : ℝ) ^ η / 2) ^ (((m : ℝ) + 3) / 3) := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hP_pos.le]
        rw [le_div_iff₀ (by positivity)]
        have hmul : (P : ℝ) * (P : ℝ) ^ δ = (P : ℝ) ^ (η * (((m : ℝ) + 3) / 3)) := by
          calc
            (P : ℝ) * (P : ℝ) ^ δ = (P : ℝ) ^ (1 : ℝ) * (P : ℝ) ^ δ := by rw [Real.rpow_one]
            _ = (P : ℝ) ^ (1 + δ) := (Real.rpow_add hP_pos 1 δ).symm
            _ = (P : ℝ) ^ (η * (((m : ℝ) + 3) / 3)) := by congr 1; dsimp [δ]; ring
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hpow_ge hP_pos.le
      have hP_le_Y : (P : ℝ) ≤ (Y : ℝ) ^ (((m : ℝ) + 3) / 3) :=
        hP_le.trans (Real.rpow_le_rpow (by positivity) hY_ge_half (by positivity))
      have h3 := Real.rpow_le_rpow hP_pos.le hP_le_Y (show (0 : ℝ) ≤ 3 by norm_num)
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num)] at h3
      have hL : (P : ℝ) ^ (3 : ℝ) = ((P ^ 3 : ℕ) : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        push_cast; rfl
      have hR : (Y : ℝ) ^ ((m : ℝ) + 3) = ((Y ^ (m + 3) : ℕ) : ℝ) := by
        rw [show (m : ℝ) + 3 = ((m + 3 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
        push_cast; rfl
      rwa [hL, hR] at h3 : ((P ^ 3 : ℕ) : ℝ) ≤ ((Y ^ (m + 3) : ℕ) : ℝ))
  exact hc_bound P Y hY_ge_exp60 hcube

end Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound
