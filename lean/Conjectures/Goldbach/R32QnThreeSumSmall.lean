import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

namespace R32QnThreeSumAux

private lemma neg_natCast_eq {n a : ℕ} (ha : a ≤ n) :
    ((n - a : ℕ) : ZMod n) = -(a : ZMod n) := by
  have hadd : ((n - a : ℕ) : ZMod n) + ((a : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel ha, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left hadd

private lemma isUnit_of_not_dvd_prime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) [NeZero (p ^ k)]
    (a : ℕ) (hnd : ¬ p ∣ a) : IsUnit (a : ZMod (p ^ k)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right k

private lemma exists_two_units_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) [NeZero (p ^ k)]
    (c : ZMod (p ^ k)) (heven : 2 ∣ p ^ k → 2 ∣ c.val) :
    ∃ y z : ZMod (p ^ k), IsUnit y ∧ IsUnit z ∧ y + z = c := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    have hce : 2 ∣ c.val := heven h2dvd
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    refine ⟨1, c - 1, isUnit_one, ?_, by ring⟩
    rw [← ZMod.natCast_zmod_val (c - 1)]
    apply isUnit_of_not_dvd_prime Nat.prime_two hk
    have h1 : ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k)) = -1 := by simpa using neg_natCast_eq hpos
    have hval : (c - 1).val = (c.val + (2 ^ k - 1)) % 2 ^ k := by
      rw [sub_eq_add_neg, ← h1, ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    have hmod2 : ((c.val + (2 ^ k - 1)) % 2 ^ k) % 2 = (c.val + (2 ^ k - 1)) % 2 :=
      Nat.mod_mod_of_dvd _ h2dvd
    intro hdiv
    have h0 : ((c.val + (2 ^ k - 1)) % 2 ^ k) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    rw [hmod2] at h0
    rcases hce with ⟨r, hr⟩
    rcases h2dvd with ⟨s, hs⟩
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hc1 : p ∣ (c.val + (p ^ k - 1))
    · refine ⟨2, c - 2, ?_, ?_, by ring⟩
      · exact_mod_cast isUnit_of_not_dvd_prime hp hk 2 (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
      · have hpos : 2 ≤ p ^ k := by
          have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
          omega
        have hsub : c - 2 = ((c.val + (p ^ k - 2) : ℕ) : ZMod (p ^ k)) := by
          push_cast
          rw [ZMod.natCast_zmod_val, Nat.cast_sub hpos, ZMod.natCast_self]
          ring
        rw [hsub]
        apply isUnit_of_not_dvd_prime hp hk
        intro hc2
        have hdiff : p ∣ 1 := by
          have h1 : c.val + (p ^ k - 1) = (c.val + (p ^ k - 2)) + 1 := by omega
          rw [h1] at hc1
          exact (Nat.dvd_add_right hc2).mp hc1
        exact hp.not_dvd_one hdiff
    · refine ⟨1, c - 1, isUnit_one, ?_, by ring⟩
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hsub : c - 1 = ((c.val + (p ^ k - 1) : ℕ) : ZMod (p ^ k)) := by
        push_cast
        rw [ZMod.natCast_zmod_val, Nat.cast_sub hpos, ZMod.natCast_self]
        ring
      rw [hsub]
      exact isUnit_of_not_dvd_prime hp hk _ hc1

private lemma exists_two_units_sum : ∀ (n : ℕ) [NeZero n] (c : ZMod n),
    (2 ∣ n → 2 ∣ c.val) → ∃ y z : ZMod n, IsUnit y ∧ IsUnit z ∧ y + z = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnz c heven
    have hn_pos : 0 < n := NeZero.pos n
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨1, 1, isUnit_one, isUnit_one, Subsingleton.elim _ _⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      let k := n.factorization p
      have hk : 1 ≤ k := by
        have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hn_pos.ne'⟩
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem))
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      let m := n / p ^ k
      have hm_mul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hcop : Nat.Coprime (p ^ k) m := by
        have := Nat.coprime_ordCompl hp hn_pos.ne'
        exact this.pow_left k
      haveI : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
      by_cases hm1 : m = 1
      · have hneq : n = p ^ k := by rw [← hm_mul, hm1, mul_one]
        let e0 : ZMod n ≃+* ZMod (p ^ k) := ZMod.ringEquivCongr hneq
        have he0c : e0 c = (c.val : ZMod (p ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val c]
          exact map_natCast e0 c.val
        have hev' : 2 ∣ p ^ k → 2 ∣ (e0 c).val := by
          intro h2pk
          have h2c : 2 ∣ c.val := heven (hneq ▸ h2pk)
          rw [he0c, ZMod.val_natCast]
          exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mod_of_dvd _ h2pk]; exact Nat.mod_eq_zero_of_dvd h2c)
        obtain ⟨y₁, z₁, hy₁, hz₁, hsum₁⟩ := exists_two_units_prime_pow hp hk (e0 c) hev'
        refine ⟨e0.symm y₁, e0.symm z₁, hy₁.map e0.symm.toMonoidHom, hz₁.map e0.symm.toMonoidHom, ?_⟩
        rw [← map_add, hsum₁, e0.symm_apply_apply]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm_mul; omega)
        have hpk_gt1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
        have hm_lt : m < n := by
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
            _ = n := hm_mul
        have hpk_lt : p ^ k < n := by
          have hm_gt1 : 1 < m := by omega
          calc p ^ k = p ^ k * 1 := (mul_one _).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_left hm_gt1 (by omega)
            _ = n := hm_mul
        haveI : NeZero m := ⟨hm_pos.ne'⟩
        let e : ZMod n ≃+* ZMod (p ^ k) × ZMod m :=
          (ZMod.ringEquivCongr hm_mul.symm).trans (ZMod.chineseRemainder hcop)
        have hproj1 : (e c).1 = (c.val : ZMod (p ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val c]
          exact map_natCast ((RingHom.fst (ZMod (p ^ k)) (ZMod m)).comp e.toRingHom) c.val
        have hproj2 : (e c).2 = (c.val : ZMod m) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val c]
          exact map_natCast ((RingHom.snd (ZMod (p ^ k)) (ZMod m)).comp e.toRingHom) c.val
        have he1 : 2 ∣ p ^ k → 2 ∣ (e c).1.val := by
          intro h2pk
          have h2n : 2 ∣ n := h2pk.trans hpk_dvd
          have h2c : 2 ∣ c.val := heven h2n
          rw [hproj1, ZMod.val_natCast]
          exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mod_of_dvd _ h2pk]; exact Nat.mod_eq_zero_of_dvd h2c)
        have he2 : 2 ∣ m → 2 ∣ (e c).2.val := by
          intro h2m
          have h2n : 2 ∣ n := h2m.trans ⟨p ^ k, by rw [mul_comm, hm_mul]⟩
          have h2c : 2 ∣ c.val := heven h2n
          rw [hproj2, ZMod.val_natCast]
          exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mod_of_dvd _ h2m]; exact Nat.mod_eq_zero_of_dvd h2c)
        obtain ⟨y₁, z₁, hy₁, hz₁, hsum₁⟩ := ih (p ^ k) hpk_lt (e c).1 he1
        obtain ⟨y₂, z₂, hy₂, hz₂, hsum₂⟩ := ih m hm_lt (e c).2 he2
        refine ⟨e.symm (y₁, y₂), e.symm (z₁, z₂), ?_, ?_, ?_⟩
        · exact (Prod.isUnit_iff.mpr ⟨hy₁, hy₂⟩).map e.symm.toMonoidHom
        · exact (Prod.isUnit_iff.mpr ⟨hz₁, hz₂⟩).map e.symm.toMonoidHom
        · rw [← map_add]
          have hpair : (y₁, y₂) + (z₁, z₂) = e c := Prod.ext hsum₁ hsum₂
          rw [hpair, e.symm_apply_apply]

lemma qn_three_sum_all (n : ℕ) [NeZero n] (hn : 2 ≤ n) (c : ZMod n) :
    ∃ x y z : ZMod n,
      (IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x) ∧
      (IsUnit y ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = y) ∧
      (IsUnit z ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = z) ∧
      x + y + z = c := by
  by_cases h2n : 2 ∣ n
  · by_cases h2c : 2 ∣ c.val
    · have hsub : 2 ∣ (c - 2).val := by
        have h2 : ((n - 2 : ℕ) : ZMod n) = -2 := by simpa using neg_natCast_eq hn
        have hval : (c - 2).val = (c.val + (n - 2)) % n := by
          rw [sub_eq_add_neg, ← h2, ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
        rw [hval]
        have hmod : ((c.val + (n - 2)) % n) % 2 = (c.val + (n - 2)) % 2 := Nat.mod_mod_of_dvd _ h2n
        rcases h2c with ⟨a, ha⟩; rcases h2n with ⟨b, hb⟩
        exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; omega)
      obtain ⟨y, z, hy, hz, hsum⟩ := exists_two_units_sum n (c - 2) (fun _ => hsub)
      refine ⟨2, y, z, Or.inr ⟨2, Nat.prime_two, h2n, rfl⟩, Or.inl hy, Or.inl hz, ?_⟩
      rw [add_assoc, hsum]
      ring
    · have hsub : 2 ∣ (c - 1).val := by
        have h1 : ((n - 1 : ℕ) : ZMod n) = -1 := by simpa using neg_natCast_eq (show 1 ≤ n by omega)
        have hval : (c - 1).val = (c.val + (n - 1)) % n := by
          rw [sub_eq_add_neg, ← h1, ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
        rw [hval]
        have hmod : ((c.val + (n - 1)) % n) % 2 = (c.val + (n - 1)) % 2 := Nat.mod_mod_of_dvd _ h2n
        rcases h2n with ⟨b, hb⟩
        have hodd : c.val % 2 = 1 := by omega
        exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; omega)
      obtain ⟨y, z, hy, hz, hsum⟩ := exists_two_units_sum n (c - 1) (fun _ => hsub)
      refine ⟨1, y, z, Or.inl isUnit_one, Or.inl hy, Or.inl hz, ?_⟩
      rw [add_assoc, hsum]
      ring
  · obtain ⟨y, z, hy, hz, hsum⟩ := exists_two_units_sum n (c - 1) (fun h => absurd h h2n)
    refine ⟨1, y, z, Or.inl isUnit_one, Or.inl hy, Or.inl hz, ?_⟩
    rw [add_assoc, hsum]
    ring

end R32QnThreeSumAux

theorem Conjectures.Goldbach.R32QnThreeSumSmall : (by
    classical
    have Q : (n : ℕ) → ZMod n → Prop := fun n x =>
      IsUnit x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : ZMod n) = x
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → n ≤ 100 → ∀ c : ZMod n,
      ∃ x y z : ZMod n, Q n x ∧ Q n y ∧ Q n z ∧ x + y + z = c) := by
  classical
  intro Q n _ hn _ c
  exact R32QnThreeSumAux.qn_three_sum_all n hn c
