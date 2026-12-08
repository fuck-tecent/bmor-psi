import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.NAry
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.R20ZmodUnitSumOddComplete

private lemma zmod_isUnit_odd_of_even {n : ℕ} [NeZero n] (hn : Even n) {a : ZMod n}
    (ha : IsUnit a) : Odd a.val := by
  have hcop : Nat.Coprime a.val n := (ZMod.isUnit_iff_coprime a.val n).mp (by simpa [ZMod.natCast_zmod_val] using ha)
  by_contra hnot
  have hev : Even a.val := Nat.not_odd_iff_even.mp hnot
  have h2a : 2 ∣ a.val := even_iff_two_dvd.mp hev
  have h2n : 2 ∣ n := even_iff_two_dvd.mp hn
  have h2g : 2 ∣ Nat.gcd a.val n := Nat.dvd_gcd h2a h2n
  rw [hcop] at h2g
  omega

private lemma zmod_unit_sum_even_aux {n : ℕ} [NeZero n] (hn : Even n) {c : ZMod n}
    (hc : Even c.val) : ∃ a b : ZMod n, IsUnit a ∧ IsUnit b ∧ a + b = c := by
  have hn0 : n ≠ 0 := NeZero.ne n
  let k := n.factorization 2
  let q := ordProj[2] n
  let m := ordCompl[2] n
  have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hq_pos : 0 < q := Nat.ordProj_pos n 2
  have hm_pos : 0 < m := Nat.ordCompl_pos 2 hn0
  have h2_prime : Nat.Prime 2 := by decide
  have h2_dvd_n : 2 ∣ n := even_iff_two_dvd.mp hn
  have hk_pos : 1 ≤ k := (h2_prime.pow_dvd_iff_le_factorization hn0).1 (by simpa using h2_dvd_n)
  have hm_odd : Odd m := by
    have hndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl h2_prime hn0
    exact Nat.not_even_iff_odd.mp (fun he => hndvd (even_iff_two_dvd.mp he))
  have hcop : Nat.Coprime q m := (Nat.coprime_ordCompl h2_prime hn0).pow_left k
  have : NeZero q := ⟨hq_pos.ne'⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  let e := ZMod.chineseRemainder hcop
  have hqm_fn : ∀ n' : ℕ, n' = q * m → ∀ c' : ZMod n', Even c'.val →
      ∃ a b : ZMod n', IsUnit a ∧ IsUnit b ∧ a + b = c' := by
    rintro _ rfl c' hc'
    let e' := ZMod.chineseRemainder hcop
    let cq := (e' c').1
    let cm := (e' c').2
    obtain ⟨am, bm, ham, hbm, habm⟩ := Conjectures.Goldbach.R20ZmodUnitSumOddComplete m hm_odd cm
    have h2q : 2 ∣ q := by
      change 2 ∣ 2 ^ k
      exact dvd_pow_self 2 (by omega)
    have hcq_even : Even cq.val := by
      have hcval : (c'.val : ZMod q) = cq := by
        simpa [cq, e', ZMod.chineseRemainder] using
          congrArg (ZMod.castHom (dvd_mul_right q m) (ZMod q)) (ZMod.natCast_zmod_val c')
      have hc_mod : cq.val = c'.val % q := by
        rw [← hcval, ZMod.val_natCast]
      rw [hc_mod]
      exact even_iff_two_dvd.mpr ((Nat.dvd_mod_iff h2q).mpr (even_iff_two_dvd.mp hc'))
    have hcq1_odd : Odd ((cq - 1).val) := by
      rcases hcq_even with ⟨t, ht⟩
      have hq2 : 2 ≤ q := Nat.le_of_dvd hq_pos h2q
      haveI : Fact (1 < q) := ⟨by omega⟩
      have hval1 : (1 : ZMod q).val = 1 := ZMod.val_one q
      have hc_val_lt : cq.val < q := ZMod.val_lt cq
      rcases eq_or_ne cq.val 0 with h0 | hne0
      · have hcq0 : cq = 0 := by
          rw [← ZMod.natCast_zmod_val cq, h0, Nat.cast_zero]
        have hneg1 : (-1 : ZMod q).val = q - 1 := by
          have hqsucc : q = (q - 1).succ := by omega
          conv_lhs => rw [hqsucc]
          rw [ZMod.val_neg_one (q - 1)]
        rw [hcq0, zero_sub, hneg1]
        have hq_even : Even q := even_iff_two_dvd.mpr h2q
        rcases hq_even with ⟨u, hu⟩
        refine ⟨u - 1, ?_⟩
        omega
      · have hsub : (cq - 1).val = cq.val - 1 := by
          rw [ZMod.val_sub (by rw [hval1]; omega), hval1]
        rw [hsub]
        refine ⟨t - 1, ?_⟩
        omega
    have hcop_aq : Nat.Coprime (cq - 1).val q := by
      refine Nat.Coprime.pow_right k ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd h2_prime]
      intro hd
      exact absurd (even_iff_two_dvd.mpr hd) (Nat.not_even_iff_odd.mpr hcq1_odd)
    have haq : IsUnit (cq - 1) := by
      have h := (ZMod.isUnit_iff_coprime (cq - 1).val q).mpr hcop_aq
      simpa [ZMod.natCast_zmod_val] using h
    refine ⟨e'.symm (cq - 1, am), e'.symm (1, bm), ?_, ?_, ?_⟩
    · exact (Prod.isUnit_iff.mpr ⟨haq, ham⟩).map e'.symm.toMonoidHom
    · exact (Prod.isUnit_iff.mpr ⟨isUnit_one, hbm⟩).map e'.symm.toMonoidHom
    · rw [← map_add]
      have hpair : (cq - 1, am) + (1, bm) = e' c' := by
        ext <;> simp [cq, cm, habm]
      rw [hpair, e'.symm_apply_apply]
  exact hqm_fn n hqm.symm c hc

theorem Conjectures.Goldbach.R20ZmodUnitSumCard : (by
    classical
    exact ∀ (n : ℕ) [NeZero n],
      (Finset.image₂ (· + ·)
        (Finset.univ.filter (fun a : ZMod n => IsUnit a))
        (Finset.univ.filter (fun a : ZMod n => IsUnit a))).card =
      if Odd n then n else n / 2) := by
  classical
  intro n _
  let U : Finset (ZMod n) := Finset.univ.filter (fun a : ZMod n => IsUnit a)
  change (Finset.image₂ (· + ·) U U).card = if Odd n then n else n / 2
  by_cases hodd : Odd n
  · rw [if_pos hodd]
    have huniv : Finset.image₂ (· + ·) U U = Finset.univ := by
      ext c
      simp only [Finset.mem_image₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, U]
      obtain ⟨a, b, ha, hb, hab⟩ := Conjectures.Goldbach.R20ZmodUnitSumOddComplete n hodd c
      exact ⟨a, ha, b, hb, hab⟩
    rw [huniv, Finset.card_univ, ZMod.card]
  · rw [if_neg hodd]
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
    let E : Finset (ZMod n) := Finset.univ.filter (fun c : ZMod n => Even c.val)
    have himg_eq : Finset.image₂ (· + ·) U U = E := by
      ext c
      simp only [Finset.mem_image₂, Finset.mem_filter, Finset.mem_univ, true_and, U, E]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        have hao := zmod_isUnit_odd_of_even heven ha
        have hbo := zmod_isUnit_odd_of_even heven hb
        have hsum_even : Even (a.val + b.val) := Odd.add_odd hao hbo
        rw [ZMod.val_add]
        exact even_iff_two_dvd.mpr ((Nat.dvd_mod_iff h2n).mpr (even_iff_two_dvd.mp hsum_even))
      · intro hc
        obtain ⟨a, b, ha, hb, hab⟩ := zmod_unit_sum_even_aux heven hc
        exact ⟨a, ha, b, hb, hab⟩
    rw [himg_eq]
    have hbij : E = (Finset.range (n / 2)).image (fun i : ℕ => (2 * i : ZMod n)) := by
      ext c
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨t, ht⟩
        have hc_lt : c.val < n := ZMod.val_lt c
        refine ⟨t, by omega, ?_⟩
        have h2t : 2 * t = c.val := by omega
        calc (2 : ZMod n) * (t : ZMod n) = ((2 * t : ℕ) : ZMod n) := by push_cast; ring
          _ = (c.val : ZMod n) := by rw [h2t]
          _ = c := ZMod.natCast_zmod_val c
      · rintro ⟨i, hi, rfl⟩
        have hi2 : 2 * i < n := by omega
        have hval : ((2 * i : ℕ) : ZMod n).val = 2 * i := ZMod.val_natCast_of_lt hi2
        rw [Nat.cast_mul, Nat.cast_ofNat] at hval
        rw [hval]
        exact ⟨i, by omega⟩
    rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hi2 : 2 * i < n := by omega
    have hj2 : 2 * j < n := by omega
    have h1 : ((2 * i : ℕ) : ZMod n).val = ((2 * j : ℕ) : ZMod n).val := by
      congr 1
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hij
    rw [ZMod.val_natCast_of_lt hi2, ZMod.val_natCast_of_lt hj2] at h1
    omega
