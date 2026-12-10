import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace R32JT

/-!
Local root counts for `a^k ≡ n (mod d)`, Hensel lifting mod `q^2`,
small-prime valuation control via CRT, and GRH Mertens bounds in arithmetic progressions.
-/

/-- Exact type of `Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re`. -/
abbrev GrhProgHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
      (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

/-! ### Part A: Coprime roots of `a^k ≡ n (mod d)` and CRT multiplicativity -/

/-- Coprime residue classes `a ∈ [0, d)` satisfying `a^k ≡ n (mod d)`. -/
def rootsMod (k n d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun a => Nat.Coprime a d ∧ a ^ k % d = n % d)

/-- Number of coprime roots of `a^k ≡ n (mod d)`. -/
def rho (k n d : ℕ) : ℕ := (rootsMod k n d).card

lemma rho_one (k n : ℕ) : rho k n 1 = 1 := by
  unfold rho rootsMod
  have : (Finset.range 1).filter (fun a => Nat.Coprime a 1 ∧ a ^ k % 1 = n % 1) = {0} := by
    ext a; simp [Nat.mod_one]
  rw [this, card_singleton]

lemma coprime_mod_left_iff (a d : ℕ) : Nat.Coprime (a % d) d ↔ Nat.Coprime a d := by
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm a d, Nat.gcd_rec d a]

lemma rho_prime_dvd {k n q : ℕ} (hq : q.Prime) (hdvd : q ∣ n) : rho k n q = 0 := by
  unfold rho rootsMod
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ⟨hcop, hmod⟩
  have h0 : a ^ k % q = 0 := by rw [hmod, Nat.mod_eq_zero_of_dvd hdvd]
  have hqdvd : q ∣ a ^ k := Nat.dvd_of_mod_eq_zero h0
  have hqa : q ∣ a := hq.dvd_of_dvd_pow hqdvd
  have h1 : q ∣ Nat.gcd a q := Nat.dvd_gcd hqa dvd_rfl
  rw [hcop.gcd_eq_one] at h1
  exact hq.not_dvd_one h1

/-- In a cyclic group of order `m ≥ 1`, at most `Nat.gcd k m` elements satisfy `v^k = 1`. -/
lemma card_pow_eq_one_le_gcd {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    [DecidableEq G] (k : ℕ) :
    (Finset.univ.filter (fun v : G => v ^ k = 1)).card ≤ Nat.gcd k (Fintype.card G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  set m := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  have hord : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  set d := Nat.gcd k m
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k hm_pos
  set s := m / d
  have hds : d * s = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 => by
    rw [hs0, mul_zero] at hds; omega
  -- Map `j ∈ range d ↦ g ^ (j * s)` covers every `v` with `v^k = 1`
  have hsub : Finset.univ.filter (fun v : G => v ^ k = 1) ⊆
      (Finset.range d).image (fun j => g ^ (j * s)) := by
    intro v hv
    have hvk : v ^ k = 1 := (mem_filter.mp hv).2
    have hvmem : v ∈ Subgroup.zpowers g := hg v
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hvmem
    -- Reduce exponent mod m to `t0 ∈ range m`
    set t0 : ℕ := (t % (m : ℤ)).toNat
    have ht0_lt : t0 < m := by
      have h1 : 0 ≤ t % (m : ℤ) := Int.emod_nonneg t (by exact_mod_cast hm_pos.ne')
      have h2 : t % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hm_pos)
      omega
    have hgt : g ^ t = g ^ t0 := by
      have hmod : (t0 : ℤ) = t % (m : ℤ) := Int.toNat_of_nonneg
        (Int.emod_nonneg t (Nat.cast_ne_zero.mpr hm_pos.ne'))
      rw [← zpow_natCast, hmod, ← hord, zpow_mod_orderOf]
    rw [hgt] at hvk ⊢
    rw [← pow_mul] at hvk
    have hmdvd : m ∣ t0 * k := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hvk
    have hsdvd : s ∣ t0 := by
      have hcop : Nat.Coprime s (k / d) := by
        have h1 := Nat.coprime_div_gcd_div_gcd hd_pos (m := k) (n := m)
        exact h1.symm
      have hmul : d * s ∣ d * (t0 * (k / d)) := by
        have hk : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k m)
        rw [hds, show d * (t0 * (k / d)) = t0 * (d * (k / d)) by ring, hk]
        exact hmdvd
      have hs1 : s ∣ t0 * (k / d) := (Nat.mul_dvd_mul_iff_left hd_pos).mp hmul
      exact hcop.dvd_of_dvd_mul_right hs1
    obtain ⟨j, hj⟩ := hsdvd
    have hjd : j < d := by
      have : s * j < s * d := by rw [← hj, mul_comm s d, hds]; exact ht0_lt
      exact lt_of_mul_lt_mul_left this (Nat.zero_le s)
    rw [Finset.mem_image]
    exact ⟨j, mem_range.mpr hjd, by rw [hj, mul_comm]⟩
  calc
    (Finset.univ.filter (fun v : G => v ^ k = 1)).card
        ≤ ((Finset.range d).image (fun j => g ^ (j * s))).card := Finset.card_le_card hsub
    _ ≤ (Finset.range d).card := Finset.card_image_le
    _ = d := Finset.card_range d

/-- For any prime `q`, `rho k n q ≤ Nat.gcd k (q - 1)`. -/
lemma rho_prime_le_gcd {k n q : ℕ} (hq : q.Prime) :
    rho k n q ≤ Nat.gcd k (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  unfold rho
  by_cases hempty : (rootsMod k n q).Nonempty
  · obtain ⟨a0, ha0⟩ := hempty
    have ha0' := (mem_filter.mp ha0).2
    let u0 : (ZMod q)ˣ := ZMod.unitOfCoprime a0 ha0'.1
    have hcard_eq : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hcard_le : (rootsMod k n q).card ≤
        (Finset.univ.filter (fun v : (ZMod q)ˣ => v ^ k = 1)).card := by
      refine Finset.card_le_card_of_injOn
        (fun a => if h : Nat.Coprime a q then ZMod.unitOfCoprime a h * u0⁻¹ else 1) ?_ ?_
      · intro a ha
        simp only [Finset.mem_coe, rootsMod, mem_filter, mem_range] at ha
        obtain ⟨_, hcop, hmod⟩ := ha
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
        split_ifs
        rw [mul_pow, inv_pow, mul_inv_eq_one]
        apply Units.ext
        push_cast
        simp only [ZMod.coe_unitOfCoprime, u0]
        rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
        exact hmod.trans ha0'.2.symm
      · intro a ha b hb heq
        dsimp only at heq
        simp only [Finset.mem_coe, rootsMod, mem_filter, mem_range] at ha hb
        have ha_cop := ha.2.1
        have hb_cop := hb.2.1
        split_ifs at heq
        have hu : ZMod.unitOfCoprime a ha_cop = ZMod.unitOfCoprime b hb_cop :=
          mul_right_cancel heq
        have hval : (a : ZMod q) = (b : ZMod q) := by
          have := congrArg Units.val hu
          simpa only [ZMod.coe_unitOfCoprime] using this
        have hmod : a % q = b % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
        rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod
        exact hmod
    exact hcard_le.trans (by simpa only [hcard_eq] using card_pow_eq_one_le_gcd (G := (ZMod q)ˣ) k)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, card_empty]
    exact Nat.zero_le _

/-- CRT multiplicativity of `rho k n` on coprime moduli. -/
lemma rho_mul_coprime {k n d1 d2 : ℕ} (hcop : Nat.Coprime d1 d2) :
    rho k n (d1 * d2) = rho k n d1 * rho k n d2 := by
  by_cases hd1 : d1 = 0
  · subst hd1; simp [rho, rootsMod]
  by_cases hd2 : d2 = 0
  · subst hd2; simp [rho, rootsMod]
  unfold rho
  rw [← Finset.card_product]
  refine Finset.card_bij (fun a _ => (a % d1, a % d2)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨_, hac, hmod⟩ := mem_filter.mp ha
    have hac1 : Nat.Coprime a d1 := hac.coprime_dvd_right (dvd_mul_right d1 d2)
    have hac2 : Nat.Coprime a d2 := hac.coprime_dvd_right (dvd_mul_left d2 d1)
    have hme : a ^ k ≡ n [MOD d1 * d2] := hmod
    have hm1 : (a % d1) ^ k % d1 = n % d1 :=
      ((Nat.mod_modEq a d1).pow k).trans (hme.of_dvd (dvd_mul_right d1 d2))
    have hm2 : (a % d2) ^ k % d2 = n % d2 :=
      ((Nat.mod_modEq a d2).pow k).trans (hme.of_dvd (dvd_mul_left d2 d1))
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a (Nat.pos_of_ne_zero hd1)),
        (coprime_mod_left_iff _ _).mpr hac1, hm1⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a (Nat.pos_of_ne_zero hd2)),
        (coprime_mod_left_iff _ _).mpr hac2, hm2⟩
  · intro a ha b hb heq
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have h1 : a ≡ b [MOD d1] := congrArg Prod.fst heq
    have h2 : a ≡ b [MOD d2] := congrArg Prod.snd heq
    have h12 : a ≡ b [MOD d1 * d2] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    change a % (d1 * d2) = b % (d1 * d2) at h12
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h12
    exact h12
  · rintro ⟨a1, a2⟩ hmem
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    obtain ⟨ha1r, ha1c, ha1m⟩ := mem_filter.mp h1
    obtain ⟨ha2r, ha2c, ha2m⟩ := mem_filter.mp h2
    let crt := Nat.chineseRemainder hcop a1 a2
    let a := crt.val % (d1 * d2)
    have hlt : a < d1 * d2 := Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_ne_zero hd1) (Nat.pos_of_ne_zero hd2))
    have hm1 : a ≡ a1 [MOD d1] :=
      (Nat.mod_modEq crt.val (d1 * d2)).of_dvd (dvd_mul_right d1 d2) |>.trans crt.property.1
    have hm2 : a ≡ a2 [MOD d2] :=
      (Nat.mod_modEq crt.val (d1 * d2)).of_dvd (dvd_mul_left d2 d1) |>.trans crt.property.2
    have hcop1 : Nat.Coprime a d1 := by
      have : a % d1 = a1 % d1 := hm1
      rw [← coprime_mod_left_iff, this, coprime_mod_left_iff]; exact ha1c
    have hcop2 : Nat.Coprime a d2 := by
      have : a % d2 = a2 % d2 := hm2
      rw [← coprime_mod_left_iff, this, coprime_mod_left_iff]; exact ha2c
    have hpow1 : a ^ k ≡ n [MOD d1] := (hm1.pow k).trans ha1m
    have hpow2 : a ^ k ≡ n [MOD d2] := (hm2.pow k).trans ha2m
    have hpow12 : a ^ k % (d1 * d2) = n % (d1 * d2) :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hpow1, hpow2⟩
    refine ⟨a, mem_filter.mpr ⟨mem_range.mpr hlt, hcop1.mul_right hcop2, hpow12⟩, ?_⟩
    exact Prod.ext (Eq.trans hm1 (Nat.mod_eq_of_lt (mem_range.mp ha1r)))
                   (Eq.trans hm2 (Nat.mod_eq_of_lt (mem_range.mp ha2r)))

/-- Multiplicativity of `rho k n` over a finite set of distinct primes. -/
lemma rho_prod_primes {k n : ℕ} (D : Finset ℕ) (hpr : ∀ p ∈ D, p.Prime) :
    rho k n (∏ p ∈ D, p) = ∏ p ∈ D, rho k n p := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [rho_one]
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    have hpp : p.Prime := hpr p (mem_insert_self p S)
    have hSpr : ∀ q ∈ S, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      exact (Nat.coprime_primes hpp (hSpr q hq)).mpr hne
    rw [rho_mul_coprime hcop, ih hSpr]

/-- Hensel lift bound mod `q^2`: for prime `q` with `¬ q ∣ k` and `¬ q ∣ n`,
at most `k` residues `a ∈ [0, q^2)` satisfy `a^k ≡ n (mod q^2)`. -/
lemma card_pow_mod_sq_le {k n q : ℕ} (hk : 1 ≤ k) (hq : q.Prime)
    (hqk : ¬ q ∣ k) (hqn : ¬ q ∣ n) :
    ((Finset.range (q * q)).filter (fun a => a ^ k % (q * q) = n % (q * q))).card ≤ k := by
  have hle_rho : ((Finset.range (q * q)).filter (fun a => a ^ k % (q * q) = n % (q * q))).card ≤
      rho k n q := by
    unfold rho
    refine Finset.card_le_card_of_injOn (fun a => a % q) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, mem_filter, mem_range, rootsMod] at ha ⊢
      obtain ⟨_, hmod⟩ := ha
      have hmodq : a ^ k % q = n % q := (Nat.ModEq.of_dvd (dvd_mul_right q q) hmod)
      have hna : ¬ q ∣ a := by
        intro hqa
        have h0 : a ^ k % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hqa (by omega))
        rw [h0] at hmodq
        exact hqn (Nat.dvd_of_mod_eq_zero hmodq.symm)
      have hcop : Nat.Coprime (a % q) q :=
        (coprime_mod_left_iff a q).mpr (hq.coprime_iff_not_dvd.mpr hna).symm
      exact ⟨Nat.mod_lt a hq.pos, hcop, ((Nat.mod_modEq a q).pow k).trans hmodq⟩
    · intro a1 ha1 a2 ha2 hmodq
      simp only [Finset.mem_coe, mem_filter, mem_range] at ha1 ha2
      -- WLOG a1 ≤ a2 by symmetry
      have haux : ∀ x y : ℕ, x < q * q → y < q * q →
          x ^ k % (q * q) = n % (q * q) → y ^ k % (q * q) = n % (q * q) →
          x % q = y % q → x ≤ y → x = y := by
        intro x y hx hy hxm hym hxy hle
        have hqdvd : q ∣ y - x := by
          have : (x : ℤ) ≡ (y : ℤ) [ZMOD (q : ℤ)] := by
            rw [Int.ModEq]; exact_mod_cast hxy
          have hd : (q : ℤ) ∣ (y : ℤ) - (x : ℤ) := Int.modEq_iff_dvd.mp this
          exact_mod_cast (show (q : ℤ) ∣ ((y - x : ℕ) : ℤ) by rw [Nat.cast_sub hle]; exact hd)
        obtain ⟨t, ht⟩ := hqdvd
        have hy_eq : y = x + q * t := by omega
        -- Expand `(x + q * t)^k = x^k + k * x^(k-1) * q * t + q^2 * (...)`
        have hexp : (x + q * t) ^ k ≡ x ^ k + k * x ^ (k - 1) * (q * t) [MOD q * q] := by
          rw [add_comm x (q * t), add_pow]
          simp only [Nat.cast_id]
          have hsub : Finset.range (k + 1) = insert 0 (insert 1 ((Finset.range (k + 1)).filter (fun j => 2 ≤ j))) := by
            ext j; simp only [mem_range, mem_insert, mem_filter]; omega
          have h01 : (0 : ℕ) ∉ insert 1 ((Finset.range (k + 1)).filter (fun j => 2 ≤ j)) := by
            simp
          have h12 : (1 : ℕ) ∉ (Finset.range (k + 1)).filter (fun j => 2 ≤ j) := by
            simp
          conv_lhs => rw [hsub]
          rw [Finset.sum_insert h01, Finset.sum_insert h12]
          have hrest : (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j),
              (q * t) ^ j * x ^ (k - j) * k.choose j) ≡ 0 [MOD q * q] := by
            rw [Nat.modEq_zero_iff_dvd]
            refine Finset.dvd_sum fun j hj => ?_
            have hj2 : 2 ≤ j := (mem_filter.mp hj).2
            have hq2 : q * q ∣ (q * t) ^ j := by
              rw [mul_pow]
              have : q ^ 2 ∣ q ^ j := pow_dvd_pow q hj2
              rw [sq] at this
              exact dvd_mul_of_dvd_left this _
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq2 _) _
          have hterm0 : (q * t) ^ 0 * x ^ (k - 0) * k.choose 0 = x ^ k := by simp
          have hterm1 : (q * t) ^ 1 * x ^ (k - 1) * k.choose 1 = k * x ^ (k - 1) * (q * t) := by
            simp [Nat.choose_one_right]; ring
          rw [hterm0, hterm1, ← add_assoc]
          simpa using (Nat.ModEq.refl (x ^ k + k * x ^ (k - 1) * (q * t))).add hrest
        have hdiff : x ^ k ≡ x ^ k + k * x ^ (k - 1) * (q * t) [MOD q * q] := by
          have h1 : x ^ k ≡ y ^ k [MOD q * q] := hxm.trans hym.symm
          rw [hy_eq] at h1
          exact h1.trans hexp
        have hdiv : q * q ∣ k * x ^ (k - 1) * (q * t) := by
          have hdiff0 : x ^ k + 0 ≡ x ^ k + k * x ^ (k - 1) * (q * t) [MOD q * q] := by
            simpa only [add_zero] using hdiff
          have h0 : 0 ≡ k * x ^ (k - 1) * (q * t) [MOD q * q] :=
            Nat.ModEq.add_left_cancel' (x ^ k) hdiff0
          exact Nat.modEq_zero_iff_dvd.mp h0.symm
        have hdiv1 : q ∣ k * x ^ (k - 1) * t := by
          have : q * q ∣ q * (k * x ^ (k - 1) * t) := by
            simpa only [show q * (k * x ^ (k - 1) * t) = k * x ^ (k - 1) * (q * t) by ring] using hdiv
          exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
        have hnx : ¬ q ∣ x := by
          intro hqx
          have h0 : x ^ k % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hqx (by omega))
          have hmodx : x ^ k % q = n % q := Nat.ModEq.of_dvd (dvd_mul_right q q) hxm
          rw [h0] at hmodx
          exact hqn (Nat.dvd_of_mod_eq_zero hmodx.symm)
        have hqt : q ∣ t := by
          rcases hq.dvd_mul.mp hdiv1 with h1 | ht_dvd
          · rcases hq.dvd_mul.mp h1 with hk_dvd | hxp_dvd
            · exact absurd hk_dvd hqk
            · exact absurd (hq.dvd_of_dvd_pow hxp_dvd) hnx
          · exact ht_dvd
        have htlt : t < q := by nlinarith
        have ht0 : t = 0 := Nat.eq_zero_of_dvd_of_lt hqt htlt
        rw [ht0, mul_zero, add_zero] at hy_eq
        exact hy_eq.symm
      rcases le_total a1 a2 with hle | hle
      · exact haux a1 a2 ha1.1 ha2.1 ha1.2 ha2.2 hmodq hle
      · exact (haux a2 a1 ha2.1 ha1.1 ha2.2 ha1.2 hmodq.symm hle).symm
  exact hle_rho.trans ((rho_prime_le_gcd hq).trans (Nat.gcd_le_left (q - 1) (by omega)))

/-! ### Part B: Small-prime valuation control via LTE and CRT -/

/-- Exact valuation bound for small primes `q` with `(q - 1) ∣ k`. -/
def smallPrimeExp (k q : ℕ) : ℕ :=
  if q = 2 then (if Even k then k.factorization 2 + 2 else 1) else k.factorization q + 1

/-- Total small-prime multiplicity loss `∑_{(q-1)∣k} smallPrimeExp k q`. -/
def smallLoss (k : ℕ) : ℕ :=
  ∑ q ∈ (Finset.Icc 2 (k + 1)).filter (fun q => q.Prime ∧ (q - 1) ∣ k), smallPrimeExp k q

/-- Modulus for fixing small-prime residues up to `q0` (depends only on `k` and `q0`, not `n`). -/
def smallMod (k q0 : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 2 q0).filter Nat.Prime,
    if (q - 1) ∣ k then q ^ (smallPrimeExp k q + 1) else q

lemma smallMod_pos (k q0 : ℕ) : 0 < smallMod k q0 := by
  unfold smallMod
  refine Finset.prod_pos fun q hq => ?_
  have hqp : q.Prime := (mem_filter.mp hq).2
  split_ifs
  · exact pow_pos hqp.pos _
  · exact hqp.pos

/-- Elementary bound `j.factorization q + 2 ≤ j` for odd prime `q ≥ 3` and `2 ≤ j`. -/
lemma factorization_add_two_le_of_odd_prime {q j : ℕ} (_hq : q.Prime) (hq3 : 3 ≤ q) (hj : 2 ≤ j) :
    j.factorization q + 2 ≤ j := by
  set e := j.factorization q
  have hpow : q ^ e ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j q)
  have h3e : 3 ^ e ≤ j := (Nat.pow_le_pow_left hq3 e).trans hpow
  -- Check e = 0, e = 1, and e ≥ 2 (3^e ≥ e + 2 for all e ≥ 2)
  have hind : ∀ t : ℕ, 2 ≤ t → t + 2 ≤ 3 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht2 : t < 2
      · have : t = 1 := by omega
        subst this; norm_num
      · have h := ih (by omega)
        rw [pow_succ]; omega
  rcases lt_or_ge e 2 with hlt | hge
  · interval_cases e
    · omega
    · have : 3 ≤ j := by simpa using h3e
      omega
  · exact (hind e hge).trans h3e

/-- Elementary bound `j.factorization 2 + 3 ≤ 2 * j` for `2 ≤ j`. -/
lemma factorization_two_add_three_le {j : ℕ} (hj : 2 ≤ j) :
    j.factorization 2 + 3 ≤ 2 * j := by
  set e := j.factorization 2
  have hpow : 2 ^ e ≤ j := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j 2)
  have hind : ∀ t : ℕ, t + 1 ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ]; omega
  rcases eq_or_ne e 0 with h0 | hne
  · omega
  · have h2 : e + 1 ≤ j := (hind e).trans hpow
    omega

/-- LTE non-divisibility for odd prime `q`: `¬ q^(v_q(k) + 2) ∣ ((1 + q)^k - 1)`. -/
lemma not_dvd_one_add_prime_pow {k q : ℕ} (hk : 1 ≤ k) (hq : q.Prime) (hq3 : 3 ≤ q) :
    ¬ q ^ (k.factorization q + 2) ∣ ((1 + q) ^ k - 1) := by
  set v := k.factorization q
  have hge1 : 1 ≤ (1 + q) ^ k := one_le_pow₀ (by omega)
  -- Expand `(1 + q)^k = 1 + k * q + ∑_{j=2}^k C(k, j) q^j`
  have hsum : (1 + q) ^ k - 1 =
      k * q + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j), k.choose j * q ^ j := by
    have hbin : (1 + q) ^ k = ∑ j ∈ Finset.range (k + 1), k.choose j * q ^ j := by
      rw [add_comm 1 q, add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have hpart : Finset.range (k + 1) = insert 0 (insert 1 ((Finset.range (k + 1)).filter (fun j => 2 ≤ j))) := by
      ext j; simp only [mem_range, mem_insert, mem_filter]; omega
    have hbin2 : (1 + q) ^ k = 1 + k * q +
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j), k.choose j * q ^ j := by
      rw [hbin]
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp [Nat.choose_one_right, add_assoc]
    omega
  rw [hsum]
  -- Every term j ≥ 2 is divisible by q^(v + 2)
  have htail : q ^ (v + 2) ∣ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j), k.choose j * q ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj2 : 2 ≤ j := (mem_filter.mp hj).2
    have habs : j * (k.choose j * q ^ j) = k * (k - 1).choose (j - 1) * q ^ j := by
      have h1 : k.choose j * j = k * (k - 1).choose (j - 1) := by
        have := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
        rw [show k - 1 + 1 = k by omega, show j - 1 + 1 = j by omega] at this
        linarith
      calc j * (k.choose j * q ^ j) = (k.choose j * j) * q ^ j := by ring
        _ = (k * (k - 1).choose (j - 1)) * q ^ j := by rw [h1]
        _ = k * (k - 1).choose (j - 1) * q ^ j := by ring
    by_cases hcz : k.choose j = 0
    · simp [hcz]
    · have hne : j * (k.choose j * q ^ j) ≠ 0 := by
        exact mul_ne_zero (by omega) (mul_ne_zero hcz (pow_ne_zero j hq.ne_zero))
      have hv1 : (j * (k.choose j * q ^ j)).factorization q =
          j.factorization q + (k.choose j * q ^ j).factorization q :=
        Nat.factorization_mul (by omega) (mul_ne_zero hcz (pow_ne_zero j hq.ne_zero)) |>
          fun h => congrArg (fun f => f q) h
      have hkq_dvd : q ^ (v + j) ∣ k * (k - 1).choose (j - 1) * q ^ j := by
        rw [pow_add]
        exact mul_dvd_mul (dvd_mul_of_dvd_left (Nat.ordProj_dvd k q) _) dvd_rfl
      have hv_ge : v + j ≤ (j * (k.choose j * q ^ j)).factorization q := by
        rw [habs]
        exact (hq.pow_dvd_iff_le_factorization (habs ▸ hne)).mp hkq_dvd
      have hle_j : j.factorization q + 2 ≤ j := factorization_add_two_le_of_odd_prime hq hq3 hj2
      have hv_term : v + 2 ≤ (k.choose j * q ^ j).factorization q := by omega
      exact (hq.pow_dvd_iff_le_factorization (mul_ne_zero hcz (pow_ne_zero j hq.ne_zero))).mpr hv_term
  intro hdvd
  have hkq : q ^ (v + 2) ∣ k * q := (Nat.dvd_add_left htail).mp hdvd
  have hkq' : q ^ (v + 1) ∣ k := by
    have : q ^ (v + 1) * q ∣ k * q := by simpa [pow_succ] using hkq
    exact (Nat.mul_dvd_mul_iff_right hq.pos).mp this
  have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hkq'
  omega

/-- LTE non-divisibility for `q = 2` and `k ≥ 1`: `¬ 2^(v_2(k) + 3) ∣ (5^k - 1)`. -/
lemma not_dvd_five_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ 2 ^ (k.factorization 2 + 3) ∣ (5 ^ k - 1) := by
  set v := k.factorization 2
  have hsum : 5 ^ k - 1 =
      4 * k + ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j), k.choose j * 4 ^ j := by
    have hbin : (1 + 4) ^ k = ∑ j ∈ Finset.range (k + 1), k.choose j * 4 ^ j := by
      rw [add_comm 1 4, add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have h5 : (5 : ℕ) ^ k = (1 + 4) ^ k := by norm_num
    have hpart : Finset.range (k + 1) = insert 0 (insert 1 ((Finset.range (k + 1)).filter (fun j => 2 ≤ j))) := by
      ext j; simp only [mem_range, mem_insert, mem_filter]; omega
    have hbin2 : 5 ^ k = 1 + 4 * k +
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j), k.choose j * 4 ^ j := by
      rw [h5, hbin]
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp [Nat.choose_one_right, mul_comm, add_assoc]
    omega
  rw [hsum]
  have htail : 2 ^ (v + 3) ∣ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ≤ j), k.choose j * 4 ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj2 : 2 ≤ j := (mem_filter.mp hj).2
    have h4j : (4 : ℕ) ^ j = 2 ^ (2 * j) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    by_cases hcz : k.choose j = 0
    · simp [hcz]
    · have habs : j * (k.choose j * 4 ^ j) = k * (k - 1).choose (j - 1) * 2 ^ (2 * j) := by
        have h1 : k.choose j * j = k * (k - 1).choose (j - 1) := by
          have := Nat.add_one_mul_choose_eq (k - 1) (j - 1)
          rw [show k - 1 + 1 = k by omega, show j - 1 + 1 = j by omega] at this
          linarith
        rw [h4j]
        calc j * (k.choose j * 2 ^ (2 * j)) = (k.choose j * j) * 2 ^ (2 * j) := by ring
          _ = k * (k - 1).choose (j - 1) * 2 ^ (2 * j) := by rw [h1]
      have hne : j * (k.choose j * 4 ^ j) ≠ 0 := by positivity
      have hv1 : (j * (k.choose j * 4 ^ j)).factorization 2 =
          j.factorization 2 + (k.choose j * 4 ^ j).factorization 2 :=
        congrArg (fun f => f 2) (Nat.factorization_mul (by omega) (by positivity))
      have hkq_dvd : 2 ^ (v + 2 * j) ∣ k * (k - 1).choose (j - 1) * 2 ^ (2 * j) := by
        rw [pow_add]
        exact mul_dvd_mul (dvd_mul_of_dvd_left (Nat.ordProj_dvd k 2) _) dvd_rfl
      have hv_ge : v + 2 * j ≤ (j * (k.choose j * 4 ^ j)).factorization 2 := by
        rw [habs]
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (habs ▸ hne)).mp hkq_dvd
      have hle_j : j.factorization 2 + 3 ≤ 2 * j := factorization_two_add_three_le hj2
      have hv_term : v + 3 ≤ (k.choose j * 4 ^ j).factorization 2 := by omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hv_term
  intro hdvd
  have h4k : 2 ^ (v + 3) ∣ 4 * k := (Nat.dvd_add_left htail).mp hdvd
  have h2k : 2 ^ (v + 1) ∣ k := by
    have hpow : 2 ^ (v + 3) = 2 ^ (v + 1) * 4 := by
      rw [show v + 3 = (v + 1) + 2 by omega, pow_add]; norm_num
    have : 2 ^ (v + 1) * 4 ∣ k * 4 := by
      rw [← hpow, mul_comm k 4]; exact h4k
    exact (Nat.mul_dvd_mul_iff_right (by norm_num : 0 < 4)).mp this
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2k
  omega

/-- Local good residue at a single prime `q`: finds `a_q` coprime to `q` with bounded valuation of `n - j^k`. -/
lemma exists_local_good_residue (k n q : ℕ) (hk : 2 ≤ k) (hq : q.Prime) :
    ∃ a : ℕ, Nat.Coprime a q ∧
      (if (q - 1) ∣ k then
        ∀ j : ℕ, j ≡ a [MOD q ^ (smallPrimeExp k q + 1)] → j ^ k < n →
          (n - j ^ k).factorization q ≤ smallPrimeExp k q
      else
        ∀ j : ℕ, j ≡ a [MOD q] → j ^ k < n → (n - j ^ k).factorization q = 0) := by
  by_cases hq1k : (q - 1) ∣ k
  · simp only [hq1k, ↓reduceIte]
    -- Helper: if ¬ q^(e+1) ∣ (a2^k - a1^k) (with a1^k ≤ a2^k), one of a1, a2 satisfies ¬ q^(e+1) ∣ (n - a^k)
    have htwo : ∀ a1 a2 e : ℕ, Nat.Coprime a1 q → Nat.Coprime a2 q →
        a1 ≤ a2 → ¬ q ^ (e + 1) ∣ (a2 ^ k - a1 ^ k) →
        ∃ a : ℕ, Nat.Coprime a q ∧ ∀ j : ℕ, j ≡ a [MOD q ^ (e + 1)] → j ^ k < n →
          (n - j ^ k).factorization q ≤ e := by
      intro a1 a2 e hc1 hc2 h12 hndvd
      by_cases h1 : q ^ (e + 1) ∣ (n + q ^ (e + 1) - a1 ^ k % q ^ (e + 1))
      · -- Then a2 works!
        refine ⟨a2, hc2, fun j hj hjn => ?_⟩
        by_contra hgt
        push Not at hgt
        have hjdvd : q ^ (e + 1) ∣ n - j ^ k :=
          (hq.pow_dvd_iff_le_factorization (by omega)).mpr hgt
        have hja2 : j ^ k ≡ a2 ^ k [MOD q ^ (e + 1)] := hj.pow k
        have hn1 : n ≡ a1 ^ k [MOD q ^ (e + 1)] := by
          have hmod_le : a1 ^ k % q ^ (e + 1) < q ^ (e + 1) := Nat.mod_lt _ (pow_pos hq.pos _)
          obtain ⟨t, ht⟩ := h1
          have hEq : n + q ^ (e + 1) = q ^ (e + 1) * t + a1 ^ k % q ^ (e + 1) := by omega
          have h2 : (n + q ^ (e + 1)) % q ^ (e + 1) = (a1 ^ k % q ^ (e + 1)) % q ^ (e + 1) := by
            rw [hEq, Nat.mul_add_mod]
          rw [Nat.ModEq]
          simpa [Nat.mod_mod] using h2
        have hn2 : n ≡ a2 ^ k [MOD q ^ (e + 1)] := by
          have hnj : n ≡ j ^ k [MOD q ^ (e + 1)] := by
            obtain ⟨t, ht⟩ := hjdvd
            have : n = q ^ (e + 1) * t + j ^ k := by omega
            rw [Nat.ModEq, this, Nat.mul_add_mod]
          exact hnj.trans hja2
        have ha12 : a1 ^ k ≡ a2 ^ k [MOD q ^ (e + 1)] := hn1.symm.trans hn2
        have hpow_le : a1 ^ k ≤ a2 ^ k := Nat.pow_le_pow_left h12 k
        have hdvd12 : q ^ (e + 1) ∣ a2 ^ k - a1 ^ k := by
          have hd : ((q ^ (e + 1) : ℕ) : ℤ) ∣ ((a2 ^ k : ℕ) : ℤ) - ((a1 ^ k : ℕ) : ℤ) :=
            Int.modEq_iff_dvd.mp (by rw [Int.ModEq]; exact_mod_cast ha12)
          exact_mod_cast (show ((q ^ (e + 1) : ℕ) : ℤ) ∣ (((a2 ^ k - a1 ^ k : ℕ) : ℤ)) by
            rw [Nat.cast_sub hpow_le]; exact hd)
        exact hndvd hdvd12
      · -- a1 works!
        refine ⟨a1, hc1, fun j hj hjn => ?_⟩
        by_contra hgt
        push Not at hgt
        have hjdvd : q ^ (e + 1) ∣ n - j ^ k :=
          (hq.pow_dvd_iff_le_factorization (by omega)).mpr hgt
        have hja1 : j ^ k ≡ a1 ^ k [MOD q ^ (e + 1)] := hj.pow k
        have hnj : n ≡ j ^ k [MOD q ^ (e + 1)] := by
          obtain ⟨t, ht⟩ := hjdvd
          have : n = q ^ (e + 1) * t + j ^ k := by omega
          rw [Nat.ModEq, this, Nat.mul_add_mod]
        have hn1 : n ≡ a1 ^ k [MOD q ^ (e + 1)] := hnj.trans hja1
        have hmod_le : a1 ^ k % q ^ (e + 1) < q ^ (e + 1) := Nat.mod_lt _ (pow_pos hq.pos _)
        have hmod_eq : (n + q ^ (e + 1) - a1 ^ k % q ^ (e + 1)) % q ^ (e + 1) = 0 := by
          have hnm : n % q ^ (e + 1) = a1 ^ k % q ^ (e + 1) := hn1
          have hdiv := Nat.div_add_mod n (q ^ (e + 1))
          have hrew : n + q ^ (e + 1) - a1 ^ k % q ^ (e + 1) = q ^ (e + 1) * (n / q ^ (e + 1) + 1) := by
            rw [Nat.mul_add, mul_one, ← hnm]; omega
          rw [hrew, Nat.mul_mod_right]
        exact h1 (Nat.dvd_of_mod_eq_zero hmod_eq)
    by_cases hq2 : q = 2
    · subst hq2
      by_cases hev : Even k
      · unfold smallPrimeExp
        simp only [↓reduceIte, hev]
        exact htwo 1 5 (k.factorization 2 + 2) (by decide) (by decide) (by omega)
          (by simpa [one_pow] using not_dvd_five_pow_sub_one (by omega : 1 ≤ k))
      · unfold smallPrimeExp
        simp only [↓reduceIte, hev]
        have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        have h3k : ¬ 2 ^ (1 + 1) ∣ (3 ^ k - 1 ^ k) := by
          rw [one_pow]
          obtain ⟨m, rfl⟩ := hodd
          have hmod4 : 3 ^ (2 * m + 1) % 4 = 3 := by
            rw [pow_succ, pow_mul, show 3 ^ 2 = 9 by norm_num]
            rw [Nat.mul_mod, Nat.pow_mod]; norm_num
          have hge1 : 1 ≤ 3 ^ (2 * m + 1) := one_le_pow₀ (by norm_num)
          intro hdvd
          have h0 : (3 ^ (2 * m + 1) - 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdvd)
          set N := 3 ^ (2 * m + 1)
          omega
        exact htwo 1 3 1 (by decide) (by decide) (by omega) h3k
    · have hq3 : 3 ≤ q := by have := hq.two_le; omega
      unfold smallPrimeExp
      simp only [hq2, ↓reduceIte]
      have hcop2 : Nat.Coprime (1 + q) q := by
        rw [Nat.coprime_add_self_left]; exact Nat.coprime_one_left q
      exact htwo 1 (1 + q) (k.factorization q + 1) (Nat.coprime_one_left q) hcop2 (by omega)
        (by simpa [one_pow] using not_dvd_one_add_prime_pow (by omega : 1 ≤ k) hq hq3)
  · simp only [hq1k, ↓reduceIte]
    -- Since `(q - 1) ∤ k`, `rho k n q ≤ gcd k (q - 1) < q - 1`, so some coprime `a ∈ [1, q-1]` has `a^k % q ≠ n % q`
    have hlt : rho k n q < q - 1 := by
      have hle := rho_prime_le_gcd (k := k) (n := n) hq
      have hne : Nat.gcd k (q - 1) ≠ q - 1 := fun h => hq1k (h ▸ Nat.gcd_dvd_left k (q - 1))
      have hle2 : Nat.gcd k (q - 1) ≤ q - 1 := Nat.gcd_le_right k (by have := hq.two_le; omega)
      omega
    have hcop_card : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q - 1 := by
      simp_rw [Nat.coprime_comm]
      rw [← Nat.totient_eq_card_coprime, Nat.totient_prime hq]
    have hex : ∃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), a ∉ rootsMod k n q := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.range q).filter (fun a => Nat.Coprime a q) ⊆ rootsMod k n q := hall
      have := Finset.card_le_card hsub
      unfold rho at hlt
      omega
    obtain ⟨a, ha1, ha2⟩ := hex
    obtain ⟨har, hacop⟩ := mem_filter.mp ha1
    have hneq : a ^ k % q ≠ n % q := fun hm => ha2 (mem_filter.mpr ⟨har, hacop, hm⟩)
    refine ⟨a, hacop, fun j hj hjn => ?_⟩
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hnj : n % q = j ^ k % q := by
      obtain ⟨t, ht⟩ := hdvd
      have : n = q * t + j ^ k := by omega
      rw [this, Nat.mul_add_mod]
    have hja : j ^ k % q = a ^ k % q := hj.pow k
    exact hneq (hja.symm.trans hnj.symm)

/-- Combine local good residues via CRT across all primes `q ≤ q0`. -/
theorem exists_good_residue (k q0 n : ℕ) (hk : 2 ≤ k) (hq0 : k + 1 ≤ q0) :
    ∃ a0 : ℕ, Nat.Coprime a0 (smallMod k q0) ∧
      ∀ j : ℕ, j % smallMod k q0 = a0 % smallMod k q0 → j ^ k < n →
        (∑ q ∈ (n - j ^ k).primeFactors.filter (fun q => q ≤ q0),
          (n - j ^ k).factorization q) ≤ smallLoss k := by
  classical
  -- General finite CRT over any set `S` of primes
  let modOf (q : ℕ) : ℕ := if (q - 1) ∣ k then q ^ (smallPrimeExp k q + 1) else q
  have hmod_pos : ∀ q, q.Prime → 0 < modOf q := fun q hq => by
    dsimp only [modOf]; split_ifs
    · exact pow_pos hq.pos _
    · exact hq.pos
  have hmod_cop : ∀ q1 q2, q1.Prime → q2.Prime → q1 ≠ q2 → Nat.Coprime (modOf q1) (modOf q2) := by
    intro q1 q2 h1 h2 hne
    have hc : Nat.Coprime q1 q2 := (Nat.coprime_primes h1 h2).mpr hne
    dsimp only [modOf]
    split_ifs
    · exact (hc.pow_left _).pow_right _
    · exact hc.pow_left _
    · exact hc.pow_right _
    · exact hc
  have hcrt : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      ∃ a : ℕ, Nat.Coprime a (∏ q ∈ S, modOf q) ∧
        ∀ q ∈ S, ∀ j : ℕ, j ≡ a [MOD ∏ r ∈ S, modOf r] → j ^ k < n →
          (n - j ^ k).factorization q ≤ (if (q - 1) ∣ k then smallPrimeExp k q else 0) := by
    intro S hSpr
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0, by simp, fun q hq => absurd hq (notMem_empty q)⟩
    | insert q T hqT ih =>
      have hqp : q.Prime := hSpr q (mem_insert_self q T)
      have hTpr : ∀ r ∈ T, r.Prime := fun r hr => hSpr r (mem_insert_of_mem hr)
      obtain ⟨aT, hcT, hTspec⟩ := ih hTpr
      obtain ⟨aq, hcq, hqspec⟩ := exists_local_good_residue k n q hk hqp
      have hcop_mod : Nat.Coprime (modOf q) (∏ r ∈ T, modOf r) :=
        Nat.Coprime.prod_right fun r hr => hmod_cop q r hqp (hTpr r hr) (fun h => hqT (h ▸ hr))
      have hcq_mod : Nat.Coprime aq (modOf q) := by
        dsimp only [modOf]; split_ifs
        · exact hcq.pow_right _
        · exact hcq
      let crt := Nat.chineseRemainder hcop_mod aq aT
      refine ⟨crt.val, ?_, ?_⟩
      · rw [Finset.prod_insert hqT]
        have hc1 : Nat.Coprime crt.val (modOf q) := by
          have : crt.val % modOf q = aq % modOf q := crt.property.1
          rw [← coprime_mod_left_iff, this, coprime_mod_left_iff]; exact hcq_mod
        have hc2 : Nat.Coprime crt.val (∏ r ∈ T, modOf r) := by
          have : crt.val % (∏ r ∈ T, modOf r) = aT % (∏ r ∈ T, modOf r) := crt.property.2
          rw [← coprime_mod_left_iff, this, coprime_mod_left_iff]; exact hcT
        exact hc1.mul_right hc2
      · intro r hr j hj hjn
        rw [Finset.prod_insert hqT] at hj
        rcases mem_insert.mp hr with rfl | hrT
        · have hjq : j ≡ aq [MOD modOf r] :=
            (hj.of_dvd (dvd_mul_right _ _)).trans crt.property.1
          by_cases hdiv : (r - 1) ∣ k
          · simp only [hdiv, ↓reduceIte] at hqspec ⊢
            exact hqspec j (by simpa only [modOf, hdiv, ↓reduceIte] using hjq) hjn
          · simp only [hdiv, ↓reduceIte] at hqspec ⊢
            exact le_of_eq (hqspec j (by simpa only [modOf, hdiv, ↓reduceIte] using hjq) hjn)
        · have hjT : j ≡ aT [MOD ∏ r ∈ T, modOf r] :=
            (hj.of_dvd (dvd_mul_left _ _)).trans crt.property.2
          exact hTspec r hrT j hjT hjn
  obtain ⟨a0, hcop, hspec⟩ := hcrt ((Finset.Icc 2 q0).filter Nat.Prime) (fun q hq => (mem_filter.mp hq).2)
  refine ⟨a0, hcop, fun j hj hjn => ?_⟩
  have hsub1 : (n - j ^ k).primeFactors.filter (fun q => q ≤ q0) ⊆
      (Finset.Icc 2 q0).filter Nat.Prime := by
    intro q hq
    obtain ⟨hqpf, hqq0⟩ := mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqp.two_le, hqq0⟩, hqp⟩
  calc
    ∑ q ∈ (n - j ^ k).primeFactors.filter (fun q => q ≤ q0), (n - j ^ k).factorization q
        ≤ ∑ q ∈ (Finset.Icc 2 q0).filter Nat.Prime, (n - j ^ k).factorization q :=
          Finset.sum_le_sum_of_subset hsub1
    _ ≤ ∑ q ∈ (Finset.Icc 2 q0).filter Nat.Prime,
          (if (q - 1) ∣ k then smallPrimeExp k q else 0) :=
          Finset.sum_le_sum fun q hq => hspec q hq j hj hjn
    _ = ∑ q ∈ ((Finset.Icc 2 q0).filter Nat.Prime).filter (fun q => (q - 1) ∣ k),
          smallPrimeExp k q := (Finset.sum_filter _ _).symm
    _ = smallLoss k := by
          unfold smallLoss
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext q
          simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨⟨h2, _⟩, hqp⟩, hdvd⟩
            have hle : q - 1 ≤ k := Nat.le_of_dvd (by omega) hdvd
            exact ⟨⟨h2, by omega⟩, hqp, hdvd⟩
          · rintro ⟨⟨h2, hk1⟩, hqp, hdvd⟩
            exact ⟨⟨⟨h2, by omega⟩, hqp⟩, hdvd⟩

/-! ### Part C: Divisor-function identity for `gcd k (q - 1)` and GRH Mertens in APs -/

/-- Exact identity `Nat.gcd k m = ∑ d ∈ k.divisors.filter (fun d => d ∣ m), Nat.totient d`. -/
lemma gcd_eq_sum_totient_divisors (k m : ℕ) (hk : 0 < k) :
    Nat.gcd k m = ∑ d ∈ k.divisors.filter (fun d => d ∣ m), Nat.totient d := by
  have h1 := Nat.sum_totient (Nat.gcd k m)
  rw [← h1]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · intro ⟨hdg, _⟩
    exact ⟨⟨hdg.trans (Nat.gcd_dvd_left k m), hk.ne'⟩, hdg.trans (Nat.gcd_dvd_right k m)⟩
  · intro ⟨⟨hdk, _⟩, hdm⟩
    exact ⟨Nat.dvd_gcd hdk hdm, (Nat.gcd_pos_of_pos_left m hk).ne'⟩

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

/-- General telescoping identity on `Ioc a b`: `∑ m ∈ Ioc a b, (f (m - 1) - f m) = f a - f b`. -/
lemma sum_Ioc_sub_pred {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ioc a b, (f (m - 1) - f m)) = f a - f b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hpart : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext m; simp only [mem_Ioc, mem_insert]; omega
      rw [hpart, Finset.sum_insert (by simp), ih hlt]
      simp only [Nat.add_sub_cancel]; ring
    · have heq : a = b + 1 := by omega
      subst heq; simp

/-- Elementary sum bound: for `1 ≤ a ≤ b`, `∑ m ∈ Ioc a b, (1 : ℝ) / (m * log m) ≤ log (log b / log a)` (for `a ≥ 2`). -/
lemma sum_inv_mul_log_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))) ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hpart : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext m; simp only [mem_Ioc, mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      rw [hpart, Finset.sum_insert hnot]
      have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 2 ≤ b by omega)
      have hb1R : (b : ℝ) + 1 = ((b + 1 : ℕ) : ℝ) := by push_cast; ring
      have hlog_a : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
      have hlog_b : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
      have hlog_b1 : 0 < Real.log ((b + 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
      -- Single step: `1 / ((b+1) * log (b+1)) ≤ log (log (b+1) / log b)`
      have hstep : (1 : ℝ) / (((b + 1 : ℕ) : ℝ) * Real.log ((b + 1 : ℕ) : ℝ)) ≤
          Real.log (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (b : ℝ)) := by
        have h1 : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          have hlin := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < ((b + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) < (b : ℝ)))
          have heq : 1 - (((b + 1 : ℕ) : ℝ) / (b : ℝ))⁻¹ = 1 / ((b + 1 : ℕ) : ℝ) := by
            rw [← hb1R]; field_simp [(by positivity : (b : ℝ) ≠ 0), (by positivity : (b : ℝ) + 1 ≠ 0)]; ring
          linarith
        have h2 : (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) / Real.log ((b + 1 : ℕ) : ℝ) ≤
            Real.log (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (b : ℝ)) := by
          have hlin := Real.one_sub_inv_le_log_of_pos (div_pos hlog_b1 hlog_b)
          have heq : 1 - (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (b : ℝ))⁻¹ =
              (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) / Real.log ((b + 1 : ℕ) : ℝ) := by
            field_simp [hlog_b.ne', hlog_b1.ne']
          linarith
        calc
          (1 : ℝ) / (((b + 1 : ℕ) : ℝ) * Real.log ((b + 1 : ℕ) : ℝ))
              = (1 / ((b + 1 : ℕ) : ℝ)) / Real.log ((b + 1 : ℕ) : ℝ) := by ring
          _ ≤ (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) / Real.log ((b + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right h1 hlog_b1.le
          _ ≤ Real.log (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (b : ℝ)) := h2
      have hlog_add : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          Real.log (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (b : ℝ)) =
          Real.log (Real.log ((b + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
        rw [← Real.log_mul (div_pos hlog_b hlog_a).ne' (div_pos hlog_b1 hlog_b).ne']
        congr 1; field_simp [hlog_a.ne', hlog_b.ne']
      linarith [ih hlt]
    · have heq : a = b + 1 := by omega
      subst heq
      simp

/-- Elementary sum bound: `∑ m ∈ Ioc a b, (1 : ℝ) / m ≤ Real.log (b / a)` for `1 ≤ a ≤ b`. -/
lemma sum_inv_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ)) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hpart : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext m; simp only [mem_Ioc, mem_insert]; omega
      rw [hpart, Finset.sum_insert (by simp)]
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
        have hlin := Real.one_sub_inv_le_log_of_pos (div_pos hb1_pos hb_pos)
        have heq : 1 - (((b + 1 : ℕ) : ℝ) / (b : ℝ))⁻¹ = 1 / ((b + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hb_pos.ne', (by linarith : (b : ℝ) + 1 ≠ 0)]; ring
        linarith
      have hlog_add : Real.log ((b : ℝ) / (a : ℝ)) + Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) =
          Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) := by
        rw [← Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hb1_pos hb_pos).ne']
        congr 1; field_simp [ha_pos.ne', hb_pos.ne']
      linarith [ih hlt]
    · have heq : a = b + 1 := by omega
      subst heq
      simp

/-- Elementary sum bound: `∑ m ∈ Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / a` for `1 ≤ a ≤ b`. -/
lemma sum_inv_sq_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  have htele : ∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Ioc a b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm2 : 2 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
    rw [hm1_eq]
    have : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
      field_simp [hm_pos.ne', (by linarith : (m : ℝ) - 1 ≠ 0)]; ring
    rw [this]
    refine div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) hm_pos) ?_
    nlinarith
  have hsum : ∑ m ∈ Finset.Ioc a b, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
      1 / (a : ℝ) - 1 / (b : ℝ) :=
    sum_Ioc_sub_pred hab (fun m => 1 / (m : ℝ))
  have hb_nn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  linarith

/-- Discrete Abel summation on `Ioc a b` for `f : ℕ → ℝ` and `c : ℕ → ℝ`. -/
lemma abel_sum_Ioc (a b : ℕ) (hab : a ≤ b) (c f : ℕ → ℝ) :
    (∑ m ∈ Finset.Ioc a b, c m * f m) =
      (∑ m ∈ Finset.Ioc a b, c m) * f b +
        ∑ m ∈ Finset.Ico a b, (∑ t ∈ Finset.Ioc a m, c t) * (f m - f (m + 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    by_cases hlt : a ≤ b
    · have hpart1 : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext m; simp only [mem_Ioc, mem_insert]; omega
      have hpart2 : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext m; simp only [mem_Ico, mem_insert]; omega
      rw [hpart1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          hpart2, Finset.sum_insert (by simp), ih hlt]
      ring
    · have heq : a = b + 1 := by omega
      subst heq; simp

/-- Elementary upper bound `(Real.log t)^2 / √t ≤ 20 * t ^ (-(1/4 : ℝ))` for `t ≥ 1`. -/
lemma log_sq_div_sqrt_le {t : ℝ} (ht : 1 ≤ t) :
    (Real.log t) ^ 2 / Real.sqrt t ≤ 64 * t ^ (-(1 / 4 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hlog : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (1 / 8 : ℝ))
    rw [Real.log_rpow ht0] at h1
    linarith
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hsq : (Real.log t) ^ 2 ≤ 64 * t ^ (1 / 4 : ℝ) := by
    calc
      (Real.log t) ^ 2 ≤ (8 * t ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = 64 * (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 64 * t ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hsqrt : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  rw [hsqrt]
  calc
    (Real.log t) ^ 2 / t ^ (1 / 2 : ℝ) ≤ (64 * t ^ (1 / 4 : ℝ)) / t ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hsq (Real.rpow_nonneg ht0.le _)
    _ = 64 * t ^ (-(1 / 4 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub ht0]; norm_num

/-- Tail sum `∑_{m ∈ Ioc a b} m ^ (-5/4) ≤ 5 * a ^ (-1/4)` for `1 ≤ a ≤ b`. -/
lemma sum_rpow_neg_five_fourths_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ m ∈ Finset.Ioc a b, ((m : ℝ) ^ (-(5 / 4 : ℝ)))) ≤ 5 * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hstep : ∀ m : ℕ, 2 ≤ m →
      ((m : ℝ) ^ (-(5 / 4 : ℝ))) ≤ 4 * (((m - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (m : ℝ) ^ (-(1 / 4 : ℝ))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m)
    -- Use `(m - 1)^(-1/4) - m^(-1/4) = m^(-1/4) * ((1 - 1/m)^(-1/4) - 1)`
    -- and `(1 - x)^(-1/4) ≥ 1 + x/4` (since `(1 + x/4)^4 * (1 - x) ≤ 1` for `0 ≤ x ≤ 1/2`!)
    have hx : 1 / (m : ℝ) ≤ 1 / 2 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    have hx0 : 0 < 1 / (m : ℝ) := by positivity
    set x := 1 / (m : ℝ)
    have hpoly : (1 + x / 4) ^ (4 : ℕ) * (1 - x) ≤ 1 := by
      -- (1 + x/4)^4 (1 - x) = 1 - x^2 * (...)
      have heq : 1 - (1 + x / 4) ^ (4 : ℕ) * (1 - x) =
          x ^ 2 * (5 / 8 + 5 / 16 * x + 15 / 256 * x ^ 2 + 1 / 256 * x ^ 3) := by ring
      have hnn : 0 ≤ x ^ 2 * (5 / 8 + 5 / 16 * x + 15 / 256 * x ^ 2 + 1 / 256 * x ^ 3) := by positivity
      linarith
    have h1mx_pos : 0 < 1 - x := by linarith
    have hpow4' : (1 + x / 4) ^ (4 : ℕ) ≤ (1 - x)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1mx_pos]
      exact hpoly
    have hroot : 1 + x / 4 ≤ (1 - x) ^ (-(1 / 4 : ℝ)) := by
      have h1 : (1 + x / 4) = ((1 + x / 4) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h2 : (1 - x) ^ (-(1 / 4 : ℝ)) = ((1 - x)⁻¹) ^ (1 / 4 : ℝ) := by
        rw [Real.inv_rpow h1mx_pos.le, ← Real.rpow_neg h1mx_pos.le]
      rw [h1, h2]
      exact Real.rpow_le_rpow (by positivity) hpow4' (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hm_pos.le (-(1 / 4 : ℝ)))
    have hmerge : (m : ℝ) ^ (-(1 / 4 : ℝ)) * (1 - x) ^ (-(1 / 4 : ℝ)) =
        ((m - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.mul_rpow hm_pos.le h1mx_pos.le, hm1_eq]
      congr 1; dsimp only [x]; field_simp [hm_pos.ne']
    have hmerge2 : (m : ℝ) ^ (-(1 / 4 : ℝ)) * (x / 4) = (1 / 4 : ℝ) * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
      dsimp only [x]
      have hinv : (1 / (m : ℝ)) = (m : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      calc
        (m : ℝ) ^ (-(1 / 4 : ℝ)) * (1 / (m : ℝ) / 4)
            = (1 / 4 : ℝ) * ((m : ℝ) ^ (-(1 / 4 : ℝ)) * (m : ℝ) ^ (-1 : ℝ)) := by rw [hinv]; ring
        _ = (1 / 4 : ℝ) * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [← Real.rpow_add hm_pos]; norm_num
    rw [hmerge, mul_add, mul_one, hmerge2] at hmul
    linarith
  have htele : ∑ m ∈ Finset.Ioc a b, ((m : ℝ) ^ (-(5 / 4 : ℝ))) ≤
      ∑ m ∈ Finset.Ioc a b, 4 * (((m - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (m : ℝ) ^ (-(1 / 4 : ℝ))) :=
    Finset.sum_le_sum fun m hm => hstep m (by have := (mem_Ioc.mp hm).1; omega)
  have hsum : ∑ m ∈ Finset.Ioc a b, 4 * (((m - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (m : ℝ) ^ (-(1 / 4 : ℝ))) =
      4 * ((a : ℝ) ^ (-(1 / 4 : ℝ)) - (b : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [← Finset.mul_sum, sum_Ioc_sub_pred hab (fun m => (m : ℝ) ^ (-(1 / 4 : ℝ)))]
  have ha_nn : 0 ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg a) _
  have hb_nn : 0 ≤ (b : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg b) _
  linarith

/-- GRH Mertens upper bound in a single progression `p ≡ 1 (mod d)` with arbitrary nonincreasing
weight `w : ℕ → ℝ` (`0 ≤ w m ≤ 1 / (m * log m)` and `w m - w (m + 1) ≤ 2 / (m^2 * log m)`). -/
lemma mertens_ap_weighted_upper (hGrh : GrhProgHyp) (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℕ) (w : ℕ → ℝ), 3 ≤ a → a ≤ b →
      (∀ m ∈ Finset.Ico a (b + 1), 0 ≤ w m ∧ w m ≤ 1 / ((m : ℝ) * Real.log (m : ℝ))) →
      (∀ m ∈ Finset.Ico a b, w (m + 1) ≤ w m ∧ w m - w (m + 1) ≤ 2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ))) →
      (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
        w p * Real.log (p : ℝ)) ≤
        (1 / (Nat.totient d : ℝ)) * (∑ m ∈ Finset.Ioc a b, w m) +
          K * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hprog⟩ := hGrh
  -- Bound `(log (2 d m))^2 ≤ 2 * (log (2 d))^2 + 2 * (log m)^2 ≤ C_d * (log m)^2` for `m ≥ 3`
  let Cd : ℝ := 2 * (Real.log (2 * (d : ℝ))) ^ 2 + 2
  have hCd_pos : 0 < Cd := by dsimp only [Cd]; positivity
  -- Use `c m := (if m % d = 1 % d then Λ(m) else 0) - 1 / φ(d)`
  refine ⟨C * Cd * (2 * 64 + 4 * 64 * 5) + 1, by positivity, fun a b w ha hab hw hwd => ?_⟩
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hcop : Nat.Coprime 1 d := Nat.coprime_one_left d
  -- Prefix sum bound `|∑_{t ∈ Ioc a m} c t| ≤ 2 * C * Cd * √m * (log m)^2` for all `a ≤ m ≤ b`
  let c (m : ℕ) : ℝ :=
    (if m % d = 1 % d then ArithmeticFunction.vonMangoldt m else 0) - 1 / (Nat.totient d : ℝ)
  have hprefix : ∀ m : ℕ, a ≤ m → m ≤ b →
      |∑ t ∈ Finset.Ioc a m, c t| ≤ 2 * C * Cd * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
    intro m ham hmb
    have hm3 : 3 ≤ m := by omega
    have hsplit : ∑ t ∈ Finset.Ioc a m, c t =
        ((∑ t ∈ (Finset.range (m + 1)).filter (fun t => t % d = 1 % d), ArithmeticFunction.vonMangoldt t) -
          (m : ℝ) / (Nat.totient d : ℝ)) -
        ((∑ t ∈ (Finset.range (a + 1)).filter (fun t => t % d = 1 % d), ArithmeticFunction.vonMangoldt t) -
          (a : ℝ) / (Nat.totient d : ℝ)) := by
      have h1 : ∀ N : ℕ, ∑ t ∈ Finset.Ioc 0 N, (if t % d = 1 % d then ArithmeticFunction.vonMangoldt t else 0) =
          ∑ t ∈ (Finset.range (N + 1)).filter (fun t => t % d = 1 % d), ArithmeticFunction.vonMangoldt t := by
        intro N
        rw [Finset.sum_filter]
        have hpart : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
          ext t; simp only [mem_range, mem_insert, mem_Ioc]; omega
        rw [hpart, Finset.sum_insert (by simp)]
        simp [ArithmeticFunction.map_zero]
      have hIoc : Finset.Ioc 0 m = Finset.Ioc 0 a ∪ Finset.Ioc a m := by
        ext t; simp only [mem_Ioc, mem_union]; omega
      have hdj : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a m) := by
        rw [Finset.disjoint_left]; intro t h1 h2; simp only [mem_Ioc] at h1 h2; omega
      have hsum_lam : ∑ t ∈ Finset.Ioc a m, (if t % d = 1 % d then ArithmeticFunction.vonMangoldt t else 0) =
          (∑ t ∈ (Finset.range (m + 1)).filter (fun t => t % d = 1 % d), ArithmeticFunction.vonMangoldt t) -
          (∑ t ∈ (Finset.range (a + 1)).filter (fun t => t % d = 1 % d), ArithmeticFunction.vonMangoldt t) := by
        have := Finset.sum_union hdj (f := fun t => if t % d = 1 % d then ArithmeticFunction.vonMangoldt t else 0)
        rw [← hIoc, h1 m, h1 a] at this
        linarith
      have hsum_const : ∑ _t ∈ Finset.Ioc a m, (1 / (Nat.totient d : ℝ)) =
          ((m : ℝ) - (a : ℝ)) / (Nat.totient d : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub ham]; ring
      dsimp only [c]
      rw [Finset.sum_sub_distrib, hsum_lam, hsum_const]
      ring
    rw [hsplit]
    have hm_err := hprog d 1 m hd hcop (by omega)
    have ha_err := hprog d 1 a hd hcop (by omega)
    have hlog_bd : ∀ N : ℕ, 3 ≤ N →
        (Real.log (2 * (d : ℝ) * (N : ℝ))) ^ 2 ≤ Cd * (Real.log (N : ℝ)) ^ 2 := by
      intro N hN
      have hN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have he : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le exp_one_lt_three h3
        exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr he)
      have hmul : Real.log (2 * (d : ℝ) * (N : ℝ)) = Real.log (2 * (d : ℝ)) + Real.log (N : ℝ) :=
        Real.log_mul (by positivity) (by positivity)
      rw [hmul]
      have hsq : (Real.log (2 * (d : ℝ)) + Real.log (N : ℝ)) ^ 2 ≤
          2 * (Real.log (2 * (d : ℝ))) ^ 2 + 2 * (Real.log (N : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log (2 * (d : ℝ)) - Real.log (N : ℝ))]
      have h1le : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      dsimp only [Cd]
      nlinarith [sq_nonneg (Real.log (2 * (d : ℝ)))]
    have hm_bd : C * Real.sqrt (m : ℝ) * (Real.log (2 * (d : ℝ) * (m : ℝ))) ^ 2 ≤
        C * Cd * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hlog_bd m hm3) (by positivity : 0 ≤ C * Real.sqrt (m : ℝ))
      linarith
    have ha_bd : C * Real.sqrt (a : ℝ) * (Real.log (2 * (d : ℝ) * (a : ℝ))) ^ 2 ≤
        C * Cd * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := by
      have h1 : C * Real.sqrt (a : ℝ) * (Real.log (2 * (d : ℝ) * (a : ℝ))) ^ 2 ≤
          C * Cd * Real.sqrt (a : ℝ) * (Real.log (a : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hlog_bd a ha) (by positivity : 0 ≤ C * Real.sqrt (a : ℝ))
        linarith
      have hsqrt_le : Real.sqrt (a : ℝ) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast ham)
      have hlog_le : Real.log (a : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast ham)
      have hlog_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by linarith)
      have h2 : Real.sqrt (a : ℝ) * (Real.log (a : ℝ)) ^ 2 ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 :=
        mul_le_mul hsqrt_le (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity) (Real.sqrt_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * Cd)
      linarith
    have htri := abs_sub ((∑ t ∈ (Finset.range (m + 1)).filter (fun t => t % d = 1 % d),
        ArithmeticFunction.vonMangoldt t) - (m : ℝ) / (Nat.totient d : ℝ))
      ((∑ t ∈ (Finset.range (a + 1)).filter (fun t => t % d = 1 % d),
        ArithmeticFunction.vonMangoldt t) - (a : ℝ) / (Nat.totient d : ℝ))
    linarith
  -- Step 1: Bound prime sum by von Mangoldt sum on `Ioc a b`
  have hpr_le_lam : (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
      w p * Real.log (p : ℝ)) ≤
      ∑ m ∈ Finset.Ioc a b, (if m % d = 1 % d then ArithmeticFunction.vonMangoldt m else 0) * w m := by
    have hsub : (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d) ⊆ Finset.Ioc a b :=
      Finset.filter_subset _ _
    calc
      ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d), w p * Real.log (p : ℝ)
          = ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
              (if p % d = 1 % d then ArithmeticFunction.vonMangoldt p else 0) * w p := by
            refine Finset.sum_congr rfl fun p hp => ?_
            obtain ⟨_, hpr, hmod⟩ := mem_filter.mp hp
            simp only [hmod, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hpr, mul_comm]
      _ ≤ ∑ m ∈ Finset.Ioc a b, (if m % d = 1 % d then ArithmeticFunction.vonMangoldt m else 0) * w m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
            have hwm : 0 ≤ w m := (hw m (mem_Ico.mpr ⟨by have := (mem_Ioc.mp hm).1; omega,
              by have := (mem_Ioc.mp hm).2; omega⟩)).1
            refine mul_nonneg ?_ hwm
            split_ifs
            · exact ArithmeticFunction.vonMangoldt_nonneg
            · exact le_rfl
  -- Step 2: Apply discrete Abel summation to `∑ c m * w m`
  have habel := abel_sum_Ioc a b hab c w
  have hdiff_eq : (∑ m ∈ Finset.Ioc a b, (if m % d = 1 % d then ArithmeticFunction.vonMangoldt m else 0) * w m) -
      (1 / (Nat.totient d : ℝ)) * (∑ m ∈ Finset.Ioc a b, w m) =
      ∑ m ∈ Finset.Ioc a b, c m * w m := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by dsimp only [c]; ring
  -- Bound the two Abel terms
  have hterm1 : (∑ m ∈ Finset.Ioc a b, c m) * w b ≤ 2 * C * Cd * 64 * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hwb := hw b (mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩)
    have hpre := (abs_le.mp (hprefix b hab le_rfl)).2
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
    have hlogb_ge1 : 1 ≤ Real.log (b : ℝ) := by
      have h3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 3 ≤ b by omega)
      exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le exp_one_lt_three h3))
    have hab_rpow : (b : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hab) (by norm_num)
    have h1 : (∑ m ∈ Finset.Ioc a b, c m) * w b ≤
        (2 * C * Cd * Real.sqrt (b : ℝ) * (Real.log (b : ℝ)) ^ 2) * (1 / ((b : ℝ) * Real.log (b : ℝ))) := by
      by_cases hpos : 0 ≤ ∑ m ∈ Finset.Ioc a b, c m
      · exact mul_le_mul hpre hwb.2 hwb.1 (by positivity)
      · have hneg : (∑ m ∈ Finset.Ioc a b, c m) * w b ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hwb.1
        exact hneg.trans (by positivity)
    have h2 : (2 * C * Cd * Real.sqrt (b : ℝ) * (Real.log (b : ℝ)) ^ 2) * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
        2 * C * Cd * ((Real.log (b : ℝ)) ^ 2 / Real.sqrt (b : ℝ)) := by
      have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg b)
      have hdiv : Real.sqrt (b : ℝ) / (b : ℝ) = 1 / Real.sqrt (b : ℝ) := by
        have hsne : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hsne, (by positivity : (b : ℝ) ≠ 0)]
        exact Real.sq_sqrt (Nat.cast_nonneg b)
      have hlog_inv : 1 / Real.log (b : ℝ) ≤ 1 := (div_le_one hlogb_pos).mpr hlogb_ge1
      calc
        (2 * C * Cd * Real.sqrt (b : ℝ) * (Real.log (b : ℝ)) ^ 2) * (1 / ((b : ℝ) * Real.log (b : ℝ)))
            = (2 * C * Cd * ((Real.log (b : ℝ)) ^ 2 * (Real.sqrt (b : ℝ) / (b : ℝ)))) * (1 / Real.log (b : ℝ)) := by ring
        _ ≤ (2 * C * Cd * ((Real.log (b : ℝ)) ^ 2 * (Real.sqrt (b : ℝ) / (b : ℝ)))) * 1 :=
              mul_le_mul_of_nonneg_left hlog_inv (by positivity)
        _ = 2 * C * Cd * ((Real.log (b : ℝ)) ^ 2 / Real.sqrt (b : ℝ)) := by rw [hdiv]; ring
    have h3 := (log_sq_div_sqrt_le hb1).trans (mul_le_mul_of_nonneg_left hab_rpow (by norm_num))
    calc
      (∑ m ∈ Finset.Ioc a b, c m) * w b
          ≤ 2 * C * Cd * ((Real.log (b : ℝ)) ^ 2 / Real.sqrt (b : ℝ)) := h1.trans h2
      _ ≤ 2 * C * Cd * (64 * (a : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * C * Cd * 64 * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  have hterm2 : ∑ m ∈ Finset.Ico a b, (∑ t ∈ Finset.Ioc a m, c t) * (w m - w (m + 1)) ≤
      2 * C * Cd * 2 * 64 * 5 * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hsum_le : ∑ m ∈ Finset.Ico a b, (∑ t ∈ Finset.Ioc a m, c t) * (w m - w (m + 1)) ≤
        ∑ m ∈ Finset.Ioc a b, 2 * C * Cd * 2 * 64 * ((m : ℝ) ^ (-(5 / 4 : ℝ))) := by
      -- Term m = a has empty Ioc a a so contributes 0!
      have hIco_split : ∑ m ∈ Finset.Ico a b, (∑ t ∈ Finset.Ioc a m, c t) * (w m - w (m + 1)) =
          ∑ m ∈ (Finset.Ico a b).filter (fun m => a < m), (∑ t ∈ Finset.Ioc a m, c t) * (w m - w (m + 1)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m hm => ?_
        by_cases hgt : a < m
        · simp only [hgt, ↓reduceIte]
        · have heq : m = a := by have := (mem_Ico.mp hm).1; omega
          subst heq; simp
      rw [hIco_split]
      have hsub : (Finset.Ico a b).filter (fun m => a < m) ⊆ Finset.Ioc a b := by
        intro m hm
        obtain ⟨hIco, hgt⟩ := mem_filter.mp hm
        exact mem_Ioc.mpr ⟨hgt, (mem_Ico.mp hIco).2.le⟩
      refine (Finset.sum_le_sum fun m hm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity)
      obtain ⟨hIco, hgt⟩ := mem_filter.mp hm
      have hmb : m < b := (mem_Ico.mp hIco).2
      have hpre := (abs_le.mp (hprefix m hgt.le hmb.le)).2
      have hdw := hwd m hIco
      have hdw_nn : 0 ≤ w m - w (m + 1) := by linarith [hdw.1]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hlogm_ge1 : 1 ≤ Real.log (m : ℝ) := by
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
        exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le exp_one_lt_three h3))
      have h1 : (∑ t ∈ Finset.Ioc a m, c t) * (w m - w (m + 1)) ≤
          (2 * C * Cd * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2) *
            (2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ))) := by
        by_cases hpos : 0 ≤ ∑ t ∈ Finset.Ioc a m, c t
        · exact mul_le_mul hpre hdw.2 hdw_nn (by positivity)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) hdw_nn).trans (by positivity)
      have h2 : (2 * C * Cd * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2) *
          (2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ))) ≤
          2 * C * Cd * 2 * ((Real.log (m : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (m : ℝ)) := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
        have hdiv : Real.sqrt (m : ℝ) / (m : ℝ) ^ 2 = (1 / Real.sqrt (m : ℝ)) * (1 / (m : ℝ)) := by
          have hsne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
          field_simp [hsne, hm_pos.ne']; linarith
        have hlog_inv : 1 / Real.log (m : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hlogm_ge1
        calc
          (2 * C * Cd * Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2) *
              (2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)))
              = (2 * C * Cd * 2 * ((Real.log (m : ℝ)) ^ 2 * (Real.sqrt (m : ℝ) / (m : ℝ) ^ 2))) *
                  (1 / Real.log (m : ℝ)) := by ring
          _ ≤ (2 * C * Cd * 2 * ((Real.log (m : ℝ)) ^ 2 * (Real.sqrt (m : ℝ) / (m : ℝ) ^ 2))) * 1 :=
                mul_le_mul_of_nonneg_left hlog_inv (by positivity)
          _ = 2 * C * Cd * 2 * ((Real.log (m : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (m : ℝ)) := by
                rw [hdiv]; ring
      have h3 : ((Real.log (m : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (m : ℝ)) ≤
          64 * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
        have hl := log_sq_div_sqrt_le hm1
        have hinv : 1 / (m : ℝ) = (m : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
        calc
          ((Real.log (m : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (m : ℝ))
              ≤ (64 * (m : ℝ) ^ (-(1 / 4 : ℝ))) * (m : ℝ) ^ (-1 : ℝ) := by
                rw [← hinv]; exact mul_le_mul_of_nonneg_right hl (by positivity)
          _ = 64 * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
                rw [mul_assoc, ← Real.rpow_add hm_pos]; norm_num
      calc
        (∑ t ∈ Finset.Ioc a m, c t) * (w m - w (m + 1))
            ≤ 2 * C * Cd * 2 * ((Real.log (m : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) * (1 / (m : ℝ)) := h1.trans h2
        _ ≤ 2 * C * Cd * 2 * (64 * (m : ℝ) ^ (-(5 / 4 : ℝ))) := by
              rw [mul_assoc (2 * C * Cd * 2)]
              exact mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * C * Cd * 2 * 64 * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by ring
    calc
      ∑ m ∈ Finset.Ico a b, (∑ t ∈ Finset.Ioc a m, c t) * (w m - w (m + 1))
          ≤ ∑ m ∈ Finset.Ioc a b, 2 * C * Cd * 2 * 64 * (m : ℝ) ^ (-(5 / 4 : ℝ)) := hsum_le
      _ = 2 * C * Cd * 2 * 64 * ∑ m ∈ Finset.Ioc a b, (m : ℝ) ^ (-(5 / 4 : ℝ)) :=
            (Finset.mul_sum ..).symm
      _ ≤ 2 * C * Cd * 2 * 64 * (5 * (a : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_rpow_neg_five_fourths_le (by omega) hab) (by positivity)
      _ = 2 * C * Cd * 2 * 64 * 5 * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  have ha_rpow_nn : 0 ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg a) _
  linarith

/-- Unweighted GRH Mertens bound for `∑_{p ∈ Ioc a b, p ≡ 1 (mod d)} 1 / (p - 1)`. -/
lemma mertens_ap_inv_sub_one_upper (hGrh : GrhProgHyp) (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d), (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (1 / (Nat.totient d : ℝ)) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          K * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K0, hK0, hmert⟩ := mertens_ap_weighted_upper hGrh d hd
  refine ⟨K0 + 2, by linarith, fun a b ha hab => ?_⟩
  let w (m : ℕ) : ℝ := 1 / ((m : ℝ) * Real.log (m : ℝ))
  have hw : ∀ m ∈ Finset.Ico a (b + 1), 0 ≤ w m ∧ w m ≤ 1 / ((m : ℝ) * Real.log (m : ℝ)) := by
    intro m hm
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by have := (mem_Ico.mp hm).1; omega)
    have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    exact ⟨by dsimp only [w]; positivity, le_rfl⟩
  have hwd : ∀ m ∈ Finset.Ico a b, w (m + 1) ≤ w m ∧ w m - w (m + 1) ≤ 2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
    intro m hm
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by have := (mem_Ico.mp hm).1; omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlogm1 : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
    have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogm hlogm1
    have hprod_le : (m : ℝ) * Real.log (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul (by exact_mod_cast Nat.le_succ m) hlogm1 hlogm.le hm1_pos.le
    constructor
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_le
    · dsimp only [w]
      have hlog_diff : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
        have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
          push_cast; field_simp [hm_pos.ne']; ring
        linarith
      have hlog_ge1 : 1 ≤ Real.log (m : ℝ) :=
        le_of_lt ((Real.lt_log_iff_exp_lt hm_pos).mpr (lt_of_lt_of_le exp_one_lt_three hm3))
      have hnum2 : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ) ≤
          2 * Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm_diff : (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlog_diff hm_pos.le
          rwa [mul_one_div_cancel hm_pos.ne'] at this
        set L1 := Real.log ((m + 1 : ℕ) : ℝ)
        set L0 := Real.log (m : ℝ)
        have hcast : ((m + 1 : ℕ) : ℝ) * L1 - (m : ℝ) * L0 = L1 + (m : ℝ) * (L1 - L0) := by
          push_cast; ring
        linarith
      have heq : 1 / ((m : ℝ) * Real.log (m : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) =
          (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ)) /
            (((m : ℝ) * Real.log (m : ℝ)) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) := by
        field_simp [hm_pos.ne', hm1_pos.ne', hlogm.ne', hlogm1_pos.ne']
      rw [heq]
      calc
        (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ)) /
            (((m : ℝ) * Real.log (m : ℝ)) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)))
            ≤ (2 * Real.log ((m + 1 : ℕ) : ℝ)) /
                (((m : ℝ) * Real.log (m : ℝ)) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) :=
              div_le_div_of_nonneg_right hnum2 (by positivity)
        _ = 2 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) := by
              field_simp [hm_pos.ne', hm1_pos.ne', hlogm.ne', hlogm1_pos.ne']
        _ ≤ 2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
              refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
              have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
              have := mul_le_mul_of_nonneg_left hle hm_pos.le
              have := mul_le_mul_of_nonneg_right this hlogm.le
              linarith [sq (m : ℝ)]
  have hbase := hmert a b w ha hab hw hwd
  -- Compare `1 / (p - 1)` with `1 / p = w p * log p`, diff is `1 / (p * (p - 1)) ≤ 2 / p^2`
  have hdiff_p : (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d), (1 : ℝ) / ((p : ℝ) - 1)) -
      (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d), w p * Real.log (p : ℝ)) ≤
      2 * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
        (1 : ℝ) / ((p : ℝ) - 1) - w p * Real.log (p : ℝ) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 3 ≤ p by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega)
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
      have hwp : w p * Real.log (p : ℝ) = 1 / (p : ℝ) := by
        dsimp only [w]; field_simp [(by linarith : (p : ℝ) ≠ 0), hlogp.ne']
      rw [hwp]
      have hsub : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
        field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) ≠ 0)]; ring
      rw [hsub]
      have : 2 * (1 / (p : ℝ) ^ 2) = 2 / (p : ℝ) ^ 2 := by ring
      rw [this, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
      nlinarith
    have h1 := (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
    rw [← Finset.mul_sum] at h1
    have h2 := sum_inv_sq_le (by omega : 1 ≤ a) hab
    have h3 : (1 : ℝ) / (a : ℝ) ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    linarith
  have hsum_w : (∑ m ∈ Finset.Ioc a b, w m) ≤ Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) :=
    sum_inv_mul_log_le (by omega) hab
  have htot_nn : 0 ≤ 1 / (Nat.totient d : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_w htot_nn
  linarith

/-- Weighted GRH Mertens bound for `∑_{p ∈ Ioc a b, p ≡ 1 (mod d)} (1 - log p / L) / (p - 1)`
where `log b ≤ L`. -/
lemma mertens_ap_richert_upper (hGrh : GrhProgHyp) (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℕ) (L : ℝ), 3 ≤ a → a ≤ b → Real.log (b : ℝ) ≤ L → 0 < L →
      (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
        (1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1))) ≤
        (1 / (Nat.totient d : ℝ)) *
          (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
            (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
          K * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨K0, hK0, hmert⟩ := mertens_ap_weighted_upper hGrh d hd
  -- Also need lower bound on `∑_{m ∈ Ioc a b} 1 / m ≥ log(b / a) - 1 / a`!
  refine ⟨K0 + 3, by linarith, fun a b L ha hab hbL hL => ?_⟩
  let w (m : ℕ) : ℝ := (1 - Real.log (m : ℝ) / L) / ((m : ℝ) * Real.log (m : ℝ))
  have hw : ∀ m ∈ Finset.Ico a (b + 1), 0 ≤ w m ∧ w m ≤ 1 / ((m : ℝ) * Real.log (m : ℝ)) := by
    intro m hm
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by have := (mem_Ico.mp hm).1; omega)
    have hmb : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show m ≤ b by have := (mem_Ico.mp hm).2; omega)
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlogmb : Real.log (m : ℝ) ≤ L := (Real.log_le_log (by linarith) hmb).trans hbL
    have hnum_nn : 0 ≤ 1 - Real.log (m : ℝ) / L := by
      have : Real.log (m : ℝ) / L ≤ 1 := (div_le_one hL).mpr hlogmb
      linarith
    have hnum_le : 1 - Real.log (m : ℝ) / L ≤ 1 := by
      have : 0 ≤ Real.log (m : ℝ) / L := div_nonneg hlogm.le hL.le
      linarith
    exact ⟨div_nonneg hnum_nn (by positivity), div_le_div_of_nonneg_right hnum_le (by positivity)⟩
  have hwd : ∀ m ∈ Finset.Ico a b, w (m + 1) ≤ w m ∧ w m - w (m + 1) ≤ 2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
    intro m hm
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by have := (mem_Ico.mp hm).1; omega)
    have hm1b : ((m + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show m + 1 ≤ b by have := (mem_Ico.mp hm).2; omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlogm1 : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
    have hlogm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogm hlogm1
    have hlogm1L : Real.log ((m + 1 : ℕ) : ℝ) ≤ L := (Real.log_le_log hm1_pos hm1b).trans hbL
    have hf1 : 0 ≤ 1 - Real.log ((m + 1 : ℕ) : ℝ) / L := by
      have := (div_le_one hL).mpr hlogm1L; linarith
    have hf2 : 1 - Real.log ((m + 1 : ℕ) : ℝ) / L ≤ 1 - Real.log (m : ℝ) / L := by
      have := div_le_div_of_nonneg_right hlogm1 hL.le; linarith
    have hprod_le : (m : ℝ) * Real.log (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul (by exact_mod_cast Nat.le_succ m) hlogm1 hlogm.le hm1_pos.le
    constructor
    · dsimp only [w]
      exact (div_le_div_of_nonneg_right hf2 (by positivity)).trans
        (div_le_div_of_nonneg_left (by linarith) (by positivity) hprod_le)
    · -- Write w m = 1 / (m * log m) - 1 / (m * L)!
      have hwm_eq : w m = 1 / ((m : ℝ) * Real.log (m : ℝ)) - 1 / ((m : ℝ) * L) := by
        dsimp only [w]; field_simp [hm_pos.ne', hlogm.ne', hL.ne']
      have hwm1_eq : w (m + 1) = 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) * L) := by
        dsimp only [w]; field_simp [hm1_pos.ne', hlogm1_pos.ne', hL.ne']
      rw [hwm_eq, hwm1_eq]
      have h2pos : 0 ≤ 1 / ((m : ℝ) * L) - 1 / (((m + 1 : ℕ) : ℝ) * L) := by
        have hle : (m : ℝ) * L ≤ ((m + 1 : ℕ) : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hL.le
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hle
        linarith
      -- Bound `1/(m log m) - 1/((m+1) log(m+1)) ≤ 2 / (m^2 log m)` as before
      have hlog_diff : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
        have h2 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
          push_cast; field_simp [hm_pos.ne']; ring
        linarith
      have hlog_ge1 : 1 ≤ Real.log (m : ℝ) :=
        le_of_lt ((Real.lt_log_iff_exp_lt hm_pos).mpr (lt_of_lt_of_le exp_one_lt_three hm3))
      have hm_diff : (m : ℝ) * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_diff hm_pos.le
        rwa [mul_one_div_cancel hm_pos.ne'] at this
      have hnum2 : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ) ≤
          2 * Real.log ((m + 1 : ℕ) : ℝ) := by
        set L1 := Real.log ((m + 1 : ℕ) : ℝ)
        set L0 := Real.log (m : ℝ)
        have hcast : ((m + 1 : ℕ) : ℝ) * L1 - (m : ℝ) * L0 = L1 + (m : ℝ) * (L1 - L0) := by
          push_cast; ring
        linarith
      have heq : 1 / ((m : ℝ) * Real.log (m : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) =
          (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ)) /
            (((m : ℝ) * Real.log (m : ℝ)) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) := by
        field_simp [hm_pos.ne', hm1_pos.ne', hlogm.ne', hlogm1_pos.ne']
      have hbd1 : 1 / ((m : ℝ) * Real.log (m : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
          2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
        rw [heq]
        calc
          (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ)) /
              (((m : ℝ) * Real.log (m : ℝ)) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)))
              ≤ (2 * Real.log ((m + 1 : ℕ) : ℝ)) /
                  (((m : ℝ) * Real.log (m : ℝ)) * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) :=
                div_le_div_of_nonneg_right hnum2 (by positivity)
          _ = 2 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log (m : ℝ)) := by
                field_simp [hm_pos.ne', hm1_pos.ne', hlogm.ne', hlogm1_pos.ne']
          _ ≤ 2 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)) := by
                refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
                have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
                have := mul_le_mul_of_nonneg_left hle hm_pos.le
                have := mul_le_mul_of_nonneg_right this hlogm.le
                linarith [sq (m : ℝ)]
      linarith
  have hbase := hmert a b w ha hab hw hwd
  -- Bound `∑_{m ∈ Ioc a b} w m = ∑ 1/(m log m) - (1/L) ∑ 1/m`
  have hsum_w_eq : ∑ m ∈ Finset.Ioc a b, w m =
      (∑ m ∈ Finset.Ioc a b, 1 / ((m : ℝ) * Real.log (m : ℝ))) -
        (1 / L) * ∑ m ∈ Finset.Ioc a b, 1 / (m : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by have := (mem_Ioc.mp hm).1; omega)
    have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    dsimp only [w]
    field_simp [(by linarith : (m : ℝ) ≠ 0), hlogm.ne', hL.ne']
  -- Lower bound `∑_{m ∈ Ioc a b} 1 / m ≥ log (b / a) - 1 / a`
  have hsum_inv_ge : Real.log ((b : ℝ) / (a : ℝ)) - 1 / (a : ℝ) ≤ ∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) := by
    have h1 : ∀ m ∈ Finset.Ioc a b, Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤ 1 / ((m - 1 : ℕ) : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := by have := (mem_Ioc.mp hm).1; omega
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m); push_cast at this; linarith
      have hlin := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (m : ℝ)) hm1_pos)
      have heq : (m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 = 1 / ((m - 1 : ℕ) : ℝ) := by
        rw [hm_eq]; field_simp [hm1_pos.ne']; ring
      linarith
    have hlog_tele : ∑ m ∈ Finset.Ioc a b, Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) =
        Real.log ((b : ℝ) / (a : ℝ)) := by
      have hcongr : ∑ m ∈ Finset.Ioc a b, Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) =
          -(∑ m ∈ Finset.Ioc a b, (Real.log (((m - 1 : ℕ) : ℝ)) - Real.log (m : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm2 : 2 ≤ m := by have := (mem_Ioc.mp hm).1; omega
        rw [Real.log_div (by exact_mod_cast (show m ≠ 0 by omega)) (by exact_mod_cast (show m - 1 ≠ 0 by omega))]
        ring
      rw [hcongr, sum_Ioc_sub_pred hab (fun m => Real.log (m : ℝ)),
          Real.log_div (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show a ≠ 0 by omega))]
      ring
    have hshift_exact : (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) -
        (∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ)) = 1 / (a : ℝ) - 1 / (b : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact sum_Ioc_sub_pred hab (fun m => 1 / (m : ℝ))
    have hsum1 := Finset.sum_le_sum h1
    rw [hlog_tele] at hsum1
    have hb_nn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  have hlog_div : Real.log ((b : ℝ) / (a : ℝ)) = Real.log (b : ℝ) - Real.log (a : ℝ) :=
    Real.log_div (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show a ≠ 0 by omega))
  have hsum_w_le : ∑ m ∈ Finset.Ioc a b, w m ≤
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
        (Real.log (b : ℝ) - Real.log (a : ℝ)) / L + 1 / ((a : ℝ) * L) := by
    rw [hsum_w_eq]
    have h1 := sum_inv_mul_log_le (by omega) hab
    have h2 : (1 / L) * (Real.log (b : ℝ) - Real.log (a : ℝ) - 1 / (a : ℝ)) ≤
        (1 / L) * ∑ m ∈ Finset.Ioc a b, (1 : ℝ) / (m : ℝ) := by
      rw [← hlog_div]
      exact mul_le_mul_of_nonneg_left hsum_inv_ge (by positivity)
    have h3 : (1 / L) * (Real.log (b : ℝ) - Real.log (a : ℝ) - 1 / (a : ℝ)) =
        (Real.log (b : ℝ) - Real.log (a : ℝ)) / L - 1 / ((a : ℝ) * L) := by ring
    linarith
  -- Compare `1 / (p - 1)` vs `1 / p`
  have hdiff_p : (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
      (1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1))) -
      (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d), w p * Real.log (p : ℝ)) ≤
      2 * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
        (1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1)) - w p * Real.log (p : ℝ) ≤
          2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 3 ≤ p by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega)
      have hpb : (p : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
      have hlogpL : Real.log (p : ℝ) ≤ L := (Real.log_le_log (by linarith) hpb).trans hbL
      have hfac0 : 0 ≤ 1 - Real.log (p : ℝ) / L := by
        have := (div_le_one hL).mpr hlogpL; linarith
      have hfac1 : 1 - Real.log (p : ℝ) / L ≤ 1 := by
        have : 0 ≤ Real.log (p : ℝ) / L := div_nonneg hlogp.le hL.le; linarith
      have hwp : w p * Real.log (p : ℝ) = (1 - Real.log (p : ℝ) / L) * (1 / (p : ℝ)) := by
        dsimp only [w]; field_simp [(by linarith : (p : ℝ) ≠ 0), hlogp.ne']
      rw [hwp, ← mul_sub]
      have hsub : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
        field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) ≠ 0)]; ring
      rw [hsub]
      have hden_pos : 0 < ((p : ℝ) - 1) * (p : ℝ) := mul_pos (by linarith) (by linarith)
      have h2 : 1 / (((p : ℝ) - 1) * (p : ℝ)) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
        have : 2 * (1 / (p : ℝ) ^ 2) = 2 / (p : ℝ) ^ 2 := by ring
        rw [this, div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
      calc
        (1 - Real.log (p : ℝ) / L) * (1 / (((p : ℝ) - 1) * (p : ℝ)))
            ≤ 1 * (1 / (((p : ℝ) - 1) * (p : ℝ))) := mul_le_mul_of_nonneg_right hfac1 (div_nonneg (by norm_num) hden_pos.le)
        _ = 1 / (((p : ℝ) - 1) * (p : ℝ)) := one_mul _
        _ ≤ 2 * (1 / (p : ℝ) ^ 2) := h2
    have h1 := (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
    rw [← Finset.mul_sum] at h1
    have h2 := sum_inv_sq_le (by omega : 1 ≤ a) hab
    have h3 : (1 : ℝ) / (a : ℝ) ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    linarith
  -- Also `1 / (φ(d) * a * L) ≤ a^(-1/4)` since `φ(d) ≥ 1`, `L ≥ log 3 > 1`
  have h1aL : (1 / (Nat.totient d : ℝ)) * (1 / ((a : ℝ) * L)) ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hphi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hL1 : (1 : ℝ) ≤ L := by
      have h3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 3 ≤ b by omega)
      have hlogb : 1 < Real.log (b : ℝ) :=
        (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le exp_one_lt_three h3)
      linarith
    have hden : (a : ℝ) ≤ (Nat.totient d : ℝ) * ((a : ℝ) * L) := by
      have : (1 : ℝ) ≤ (Nat.totient d : ℝ) * L := by nlinarith
      nlinarith
    have h1 : (1 / (Nat.totient d : ℝ)) * (1 / ((a : ℝ) * L)) ≤ 1 / (a : ℝ) := by
      rw [one_div_mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have h2 : (1 : ℝ) / (a : ℝ) ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
    exact h1.trans h2
  have hmul := mul_le_mul_of_nonneg_left hsum_w_le (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient d : ℝ))
  linarith

/-- Combined Mertens bound for `g(p) = rho k n p / (p - 1)` summed over `p ∈ Ioc a b`! -/
theorem mertens_rho_upper (hGrh : GrhProgHyp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n a b : ℕ), 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
        (k.divisors.card : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          K * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hex : ∀ d ∈ k.divisors, ∃ Kd : ℝ, 0 < Kd ∧ ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d), (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (1 / (Nat.totient d : ℝ)) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          Kd * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact mertens_ap_inv_sub_one_upper hGrh d hd1
  choose Kd hKd_pos hKd_spec using hex
  let Ksum : ℝ := ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) * Kd d.val d.property
  have hKsum_pos : 0 < Ksum + 1 := by
    have : 0 ≤ Ksum := Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (hKd_pos d.val d.property).le
    linarith
  refine ⟨Ksum + 1, hKsum_pos, fun n a b ha hab => ?_⟩
  -- Bound `rho k n p ≤ gcd k (p - 1) = ∑_{d ∣ k, d ∣ (p - 1)} φ(d)`
  have hstep1 : (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        ((∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) / ((p : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hqp : p.Prime := (mem_filter.mp hp).2
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    refine div_le_div_of_nonneg_right ?_ hp1.le
    have hle := rho_prime_le_gcd (k := k) (n := n) hqp
    rw [gcd_eq_sum_totient_divisors k (p - 1) (by omega)] at hle
    exact_mod_cast hle
  -- Swap sums over p and d ∈ k.divisors
  have hswap : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        ((∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) / ((p : ℝ) - 1)) =
      ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
        ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d.val = 1 % d.val), (1 : ℝ) / ((p : ℝ) - 1) := by
    have hrew1 : ∀ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) / ((p : ℝ) - 1) =
          ∑ d ∈ k.divisors.attach, if p % d.val = 1 % d.val then (Nat.totient d.val : ℝ) * (1 / ((p : ℝ) - 1)) else 0 := by
      intro p hp
      have hp2 : 2 ≤ p := (mem_filter.mp hp).2.two_le
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_attach k.divisors]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hiff : d.val ∣ (p - 1) ↔ p % d.val = 1 % d.val := by
        constructor
        · rintro ⟨t, ht⟩
          have hp_eq : p = d.val * t + 1 := by omega
          rw [hp_eq, Nat.mul_add_mod]
        · intro hmod
          have h1 : (1 : ℤ) ≡ (p : ℤ) [ZMOD (d.val : ℤ)] := by
            rw [Int.ModEq]; exact_mod_cast hmod.symm
          have hd : (d.val : ℤ) ∣ (p : ℤ) - 1 := Int.modEq_iff_dvd.mp h1
          exact_mod_cast (show (d.val : ℤ) ∣ ((p - 1 : ℕ) : ℤ) by
            rw [Nat.cast_sub (by omega : 1 ≤ p)]; exact hd)
      by_cases h : p % d.val = 1 % d.val
      · simp only [hiff.mpr h, h, ↓reduceIte]; ring
      · simp only [show ¬ d.val ∣ (p - 1) from fun hd => h (hiff.mp hd), h, ↓reduceIte]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [mem_filter]; tauto
  have hsum_le : ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
        ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d.val = 1 % d.val), (1 : ℝ) / ((p : ℝ) - 1) ≤
      (k.divisors.card : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
        Ksum * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
            ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d.val = 1 % d.val), (1 : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
              ((1 / (Nat.totient d.val : ℝ)) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
                Kd d.val d.property * (a : ℝ) ^ (-(1 / 4 : ℝ))) :=
            Finset.sum_le_sum fun d _ =>
              mul_le_mul_of_nonneg_left (hKd_spec d.val d.property a b ha hab) (Nat.cast_nonneg _)
      _ = ∑ d ∈ k.divisors.attach, (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
              (Nat.totient d.val : ℝ) * Kd d.val d.property * (a : ℝ) ^ (-(1 / 4 : ℝ))) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have hphi_pos : (0 : ℝ) < (Nat.totient d.val : ℝ) := by
              exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors d.property)
            field_simp [hphi_pos.ne']
      _ = (k.divisors.card : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
            Ksum * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
                ← Finset.sum_mul]
  have ha_nn : 0 ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg a) _
  linarith

/-- Combined Richert-weighted GRH Mertens bound for `g(p) = rho k n p / (p - 1)` on `Ioc a b`! -/
theorem mertens_rho_richert_upper (hGrh : GrhProgHyp) (k : ℕ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n a b : ℕ) (L : ℝ), 3 ≤ a → a ≤ b → Real.log (b : ℝ) ≤ L → 0 < L →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / L) * ((rho k n p : ℝ) / ((p : ℝ) - 1))) ≤
        (k.divisors.card : ℝ) *
          (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
            (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
          K * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hex : ∀ d ∈ k.divisors, ∃ Kd : ℝ, 0 < Kd ∧ ∀ (a b : ℕ) (L : ℝ),
      3 ≤ a → a ≤ b → Real.log (b : ℝ) ≤ L → 0 < L →
      (∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d = 1 % d),
        (1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1))) ≤
        (1 / (Nat.totient d : ℝ)) *
          (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
            (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
          Kd * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro d hd
    exact mertens_ap_richert_upper hGrh d (Nat.pos_of_mem_divisors hd)
  choose Kd hKd_pos hKd_spec using hex
  let Ksum : ℝ := ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) * Kd d.val d.property
  have hKsum_pos : 0 < Ksum + 1 := by
    have : 0 ≤ Ksum := Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (hKd_pos d.val d.property).le
    linarith
  refine ⟨Ksum + 1, hKsum_pos, fun n a b L ha hab hbL hL => ?_⟩
  have hstep1 : (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / L) * ((rho k n p : ℝ) / ((p : ℝ) - 1))) ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / L) *
          ((∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) / ((p : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hqp : p.Prime := (mem_filter.mp hp).2
    have hpb : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hlogp : Real.log (p : ℝ) ≤ L := (Real.log_le_log (by exact_mod_cast hqp.pos) hpb).trans hbL
    have hwt : 0 ≤ 1 - Real.log (p : ℝ) / L := by have := (div_le_one hL).mpr hlogp; linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hp1.le) hwt
    have hle := rho_prime_le_gcd (k := k) (n := n) hqp
    rw [gcd_eq_sum_totient_divisors k (p - 1) (by omega)] at hle
    exact_mod_cast hle
  have hswap : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / L) *
          ((∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) / ((p : ℝ) - 1)) =
      ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
        ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d.val = 1 % d.val),
          (1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1)) := by
    have hrew1 : ∀ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / L) *
          ((∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) / ((p : ℝ) - 1)) =
          ∑ d ∈ k.divisors.attach, if p % d.val = 1 % d.val then
            (Nat.totient d.val : ℝ) * ((1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1))) else 0 := by
      intro p hp
      have hp2 : 2 ≤ p := (mem_filter.mp hp).2.two_le
      have hmul_pull : (1 - Real.log (p : ℝ) / L) *
          ((∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) / ((p : ℝ) - 1)) =
          (∑ d ∈ k.divisors.filter (fun d => d ∣ (p - 1)), (Nat.totient d : ℝ)) *
            ((1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1))) := by ring
      rw [hmul_pull, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_attach k.divisors]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hiff : d.val ∣ (p - 1) ↔ p % d.val = 1 % d.val := by
        constructor
        · rintro ⟨t, ht⟩
          have hp_eq : p = d.val * t + 1 := by omega
          rw [hp_eq, Nat.mul_add_mod]
        · intro hmod
          have h1 : (1 : ℤ) ≡ (p : ℤ) [ZMOD (d.val : ℤ)] := by
            rw [Int.ModEq]; exact_mod_cast hmod.symm
          have hd : (d.val : ℤ) ∣ (p : ℤ) - 1 := Int.modEq_iff_dvd.mp h1
          exact_mod_cast (show (d.val : ℤ) ∣ ((p - 1 : ℕ) : ℤ) by
            rw [Nat.cast_sub (by omega : 1 ≤ p)]; exact hd)
      by_cases h : p % d.val = 1 % d.val
      · simp only [hiff.mpr h, h, ↓reduceIte]
      · simp only [show ¬ d.val ∣ (p - 1) from fun hd => h (hiff.mp hd), h, ↓reduceIte]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [mem_filter]; tauto
  have hsum_le : ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
        ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d.val = 1 % d.val),
          (1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1)) ≤
      (k.divisors.card : ℝ) *
        (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
          (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
        Ksum * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc
      ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
            ∑ p ∈ (Finset.Ioc a b).filter (fun p => p.Prime ∧ p % d.val = 1 % d.val),
              (1 - Real.log (p : ℝ) / L) * (1 / ((p : ℝ) - 1))
          ≤ ∑ d ∈ k.divisors.attach, (Nat.totient d.val : ℝ) *
              ((1 / (Nat.totient d.val : ℝ)) *
                (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
                  (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
                Kd d.val d.property * (a : ℝ) ^ (-(1 / 4 : ℝ))) :=
            Finset.sum_le_sum fun d _ =>
              mul_le_mul_of_nonneg_left (hKd_spec d.val d.property a b L ha hab hbL hL) (Nat.cast_nonneg _)
      _ = ∑ d ∈ k.divisors.attach, ((Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
              (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
              (Nat.totient d.val : ℝ) * Kd d.val d.property * (a : ℝ) ^ (-(1 / 4 : ℝ))) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have hphi_pos : (0 : ℝ) < (Nat.totient d.val : ℝ) := by
              exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors d.property)
            field_simp [hphi_pos.ne']
      _ = (k.divisors.card : ℝ) * (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
              (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
            Ksum * (a : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
                ← Finset.sum_mul]
  have ha_nn : 0 ≤ (a : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg a) _
  linarith

end R32JT
