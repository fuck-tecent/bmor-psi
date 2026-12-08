import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units

private lemma unit_sum_prime_pow_odd {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (c : ZMod (p ^ k)) :
    ∃ a b : ZMod (p ^ k), IsUnit a ∧ IsUnit b ∧ a + b = c := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hc : IsUnit c
  · have hcop2 : Nat.Coprime 2 (p ^ k) := by
      refine Nat.Coprime.pow_right k ?_
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
      intro h2p
      rcases (Nat.dvd_prime hp).mp h2p with h21 | rfl
      · norm_num at h21
      · exact absurd hodd (by decide)
    have hu2 : IsUnit (2 : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr hcop2
    let u2 := hu2.unit
    refine ⟨c * (u2⁻¹ : (ZMod (p ^ k))ˣ), c * (u2⁻¹ : (ZMod (p ^ k))ˣ),
      hc.mul u2⁻¹.isUnit, hc.mul u2⁻¹.isUnit, ?_⟩
    calc
      c * (u2⁻¹ : (ZMod (p ^ k))ˣ) + c * (u2⁻¹ : (ZMod (p ^ k))ˣ)
          = c * ((2 : ZMod (p ^ k)) * (u2⁻¹ : (ZMod (p ^ k))ˣ)) := by ring
      _ = c * ((u2 : ZMod (p ^ k)) * (u2⁻¹ : (ZMod (p ^ k))ˣ)) := by
          rw [IsUnit.unit_spec hu2]
      _ = c := by simp
  · have hndvd : ¬ p ∣ c.val + 1 := by
      have hncop : ¬ Nat.Coprime c.val (p ^ k) := by
        intro hcop
        apply hc
        simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime c.val (p ^ k)).mpr hcop
      have hncop1 : ¬ Nat.Coprime p c.val := fun h => hncop (h.symm.pow_right k)
      have hdvd : p ∣ c.val := by
        rw [Nat.Prime.coprime_iff_not_dvd hp] at hncop1
        simpa using hncop1
      intro h1
      have h2 := Nat.dvd_sub h1 hdvd
      rw [Nat.add_sub_cancel_left] at h2
      exact hp.ne_one (Nat.dvd_one.mp h2)
    have hcop1 : Nat.Coprime (c.val + 1) (p ^ k) :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm.pow_right k
    have hu1 : IsUnit (c + 1) := by
      have h := (ZMod.isUnit_iff_coprime (c.val + 1) (p ^ k)).mpr hcop1
      simpa [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using h
    refine ⟨c + 1, -1, hu1, isUnit_one.neg, by ring⟩

private lemma unit_sum_odd_aux :
    ∀ n : ℕ, n ≠ 0 → Odd n → ∀ c : ZMod n,
      ∃ a b : ZMod n, IsUnit a ∧ IsUnit b ∧ a + b = c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hodd c
    rcases eq_or_ne n 1 with rfl | hn1
    · refine ⟨1, 1, isUnit_one, isUnit_one, Subsingleton.elim _ c⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_odd : Odd p := Odd.of_dvd_nat hodd hpdvd
      let q := ordProj[p] n
      let m := ordCompl[p] n
      have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hq_pos : 0 < q := Nat.ordProj_pos n p
      have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
      have hpdvd_q : p ∣ q := Nat.dvd_ordProj_of_dvd hn0 hp hpdvd
      have h1lt_q : 1 < q := lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hq_pos hpdvd_q)
      have hm_lt : m < n := by
        calc
          m = 1 * m := (one_mul m).symm
          _ < q * m := Nat.mul_lt_mul_of_pos_right h1lt_q hm_pos
          _ = n := hqm
      have hm_odd : Odd m := Odd.of_dvd_nat hodd (Nat.ordCompl_dvd n p)
      have hcop_qm : Nat.Coprime q m :=
        (Nat.coprime_ordCompl hp hn0).pow_left (n.factorization p)
      have hqm_fn : ∀ n' : ℕ, n' = q * m → ∀ c' : ZMod n',
          ∃ a b : ZMod n', IsUnit a ∧ IsUnit b ∧ a + b = c' := by
        rintro _ rfl c'
        have : NeZero q := ⟨hq_pos.ne'⟩
        have : NeZero m := ⟨hm_pos.ne'⟩
        let e := ZMod.chineseRemainder hcop_qm
        obtain ⟨aq, bq, haq, hbq, habq⟩ := unit_sum_prime_pow_odd hp hp_odd (e c').1
        obtain ⟨am, bm, ham, hbm, habm⟩ := ih m hm_lt hm_pos.ne' hm_odd (e c').2
        refine ⟨e.symm (aq, am), e.symm (bq, bm), ?_, ?_, ?_⟩
        · exact (Prod.isUnit_iff.mpr ⟨haq, ham⟩).map e.symm.toMonoidHom
        · exact (Prod.isUnit_iff.mpr ⟨hbq, hbm⟩).map e.symm.toMonoidHom
        · rw [← map_add]
          have hpair : (aq, am) + (bq, bm) = e c' := by
            ext <;> simp [habq, habm]
          rw [hpair, e.symm_apply_apply]
      exact hqm_fn n hqm.symm c

theorem Conjectures.Goldbach.R20ZmodUnitSumOddComplete : (by
    classical
    exact ∀ (n : ℕ) [NeZero n], Odd n → ∀ c : ZMod n,
      ∃ a b : ZMod n, IsUnit a ∧ IsUnit b ∧ a + b = c) := by
  intro n _ hodd c
  exact unit_sum_odd_aux n (NeZero.ne n) hodd c
