import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.ExploreRoughGoldbachThreeWayAccountingIdentity : (letI := Classical.propDecidable;
∀ (N : ℕ) (B A : ℝ) (a : ℕ → ℝ),
  8 ≤ N → 2 ≤ B → B ≤ A → A ≤ B ^ 2 → A ^ 2 ≤ (N : ℝ) → A ^ 3 ≤ 2 * (N : ℝ) →
  let I_rough : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter
    (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ));
  let I_t2 : Finset ℕ := I_rough.filter (fun n : ℕ =>
    ¬ Nat.Prime n ∧ ∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ)) / A);
  let P₁ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
    (fun p₁ : ℕ => Nat.Prime p₁ ∧ B ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < A);
  let P₂ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
    (fun p₂ : ℕ => Nat.Prime p₂ ∧ (2 * (N : ℝ)) / A < (p₂ : ℝ));
  (∑ p ∈ (Finset.Icc N (2 * N - 2)).filter Nat.Prime, a p) =
    (∑ n ∈ I_rough, a n) -
    (∑ n ∈ I_t2, a n) -
    (∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂.filter (fun p₂ : ℕ => N ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 2 * N - 2),
      a (p₁ * p₂))) := by
  letI := Classical.propDecidable
  intro N B A a hN hB hBA hAB hA2N hA3N
  have hA0 : 0 < A := by linarith
  have hA1 : 1 < A := by linarith
  have hN0 : 0 < N :=
    lt_of_lt_of_le (Nat.zero_lt_succ 7) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast hN0
  have h2Npos : 0 < 2 * (N : ℝ) := by positivity
  set C : ℝ := 2 * (N : ℝ) / A with hC
  have hCA : C * A = 2 * (N : ℝ) := by
    rw [hC]
    exact div_mul_cancel₀ _ hA0.ne'
  have hCpos : 0 < C := by positivity
  have hC_ge : A ^ 2 ≤ C := by
    have h : A ^ 2 * A ≤ C * A := by
      rw [hCA]
      exact hA3N
    nlinarith
  have hA_le_N : A ≤ (N : ℝ) := by
    have h : A ≤ A ^ 2 := by nlinarith
    linarith
  have hB_le_N : B ≤ (N : ℝ) := by linarith
  set Q : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter Nat.Prime with hQ
  set R : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter
    (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ)) with hR
  let W : ℕ → Prop := fun n =>
    ∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ C
  set T : Finset ℕ := R.filter (fun n : ℕ => ¬ Nat.Prime n ∧ W n) with hT
  set P1 : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
    (fun p1 : ℕ => Nat.Prime p1 ∧ B ≤ (p1 : ℝ) ∧ (p1 : ℝ) < A) with hP1
  set P2 : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
    (fun p2 : ℕ => Nat.Prime p2 ∧ C < (p2 : ℝ)) with hP2
  set D : Finset (ℕ × ℕ) := (P1 ×ˢ P2).filter
    (fun q : ℕ × ℕ => N ≤ q.1 * q.2 ∧ q.1 * q.2 ≤ 2 * N - 2) with hD
  set U : Finset ℕ := D.image (fun q : ℕ × ℕ => q.1 * q.2) with hU

  have hQ_prime : ∀ n ∈ Q, Nat.Prime n := by
    intro n hn
    rw [hQ, Finset.mem_filter] at hn
    exact hn.2

  have hQ_sub_R : Q ⊆ R := by
    intro p hp
    have hpQ := hp
    rw [hQ, Finset.mem_filter, Finset.mem_Icc] at hpQ
    obtain ⟨⟨hpN, hpU⟩, hpP⟩ := hpQ
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hpN, hpU⟩, ?_⟩
    intro r hrp hrd
    have hr_eq : r = p := by
      rcases hpP.eq_one_or_self_of_dvd r hrd with h1 | h2
      · exact absurd h1 (Nat.Prime.ne_one hrp)
      · exact h2
    rw [hr_eq]
    have hpN' : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpN
    linarith

  have hdiv_cases : ∀ p1 p2 d : ℕ, Nat.Prime p1 → Nat.Prime p2 → d ∣ p1 * p2 →
      d = 1 ∨ d = p1 ∨ d = p2 ∨ d = p1 * p2 := by
    intro p1 p2 d hp1 hp2 hd
    by_cases hdp1 : p1 ∣ d
    · obtain ⟨e, rfl⟩ := hdp1
      obtain ⟨k, hk⟩ := hd
      have hassoc : p1 * e * k = p1 * (e * k) := by ring
      have hk' : p1 * p2 = p1 * (e * k) := hk.trans hassoc
      have hcancel : p2 = e * k := Nat.mul_left_cancel hp1.pos hk'
      have hediv : e ∣ p2 := ⟨k, hcancel⟩
      rcases Nat.dvd_prime hp2 |>.mp hediv with he1 | hep2
      · exact Or.inr (Or.inl (by rw [he1, mul_one]))
      · exact Or.inr (Or.inr (Or.inr (by rw [hep2])))
    · have hcop : Nat.Coprime d p1 :=
        (hp1.coprime_iff_not_dvd.mpr hdp1).symm
      have hd2 : d ∣ p2 := hcop.dvd_of_dvd_mul_left hd
      rcases Nat.dvd_prime hp2 |>.mp hd2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))

  have hU_noW : ∀ n ∈ U, ¬ W n := by
    intro n hnU
    obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hnU
    have hqD' := Finset.mem_filter.mp hqD
    have hqprod := Finset.mem_product.mp hqD'.1
    have hp1mem := hqprod.1
    have hp2mem := hqprod.2
    simp only [hP1, Finset.mem_filter, Finset.mem_Icc] at hp1mem
    simp only [hP2, Finset.mem_filter, Finset.mem_Icc] at hp2mem
    obtain ⟨⟨_, _⟩, hp1P, hp1B, hp1A⟩ := hp1mem
    obtain ⟨⟨_, _⟩, hp2P, hp2C⟩ := hp2mem
    intro hWn
    rcases hWn with ⟨d, hdmem, hdA, hdC⟩
    have hdvd : d ∣ q.1 * q.2 := (Nat.mem_divisors.mp hdmem).1
    rcases hdiv_cases q.1 q.2 d hp1P hp2P hdvd with rfl | rfl | rfl | rfl
    · exact (not_le.mpr hA1) hdA
    · exact (not_le.mpr hp1A) hdA
    · exact (not_le.mpr hp2C) hdC
    · have hdC' : (q.1 : ℝ) * (q.2 : ℝ) ≤ C := by exact_mod_cast hdC
      have hple : (q.2 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) := by
        have h2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hp1P.two_le
        nlinarith
      have hCn : C < (q.1 : ℝ) * (q.2 : ℝ) := by linarith
      exact (not_le.mpr hCn) hdC'

  have hU_notprime : ∀ n ∈ U, ¬ Nat.Prime n := by
    intro n hnU
    obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.mp hnU
    have hqD' := Finset.mem_filter.mp hqD
    have hqprod := Finset.mem_product.mp hqD'.1
    have hp1mem := hqprod.1
    have hp2mem := hqprod.2
    simp only [hP1, Finset.mem_filter, Finset.mem_Icc] at hp1mem
    simp only [hP2, Finset.mem_filter, Finset.mem_Icc] at hp2mem
    obtain ⟨_, hp1P, _, _⟩ := hp1mem
    obtain ⟨_, hp2P, _⟩ := hp2mem
    intro hpr
    have hdvd : q.1 ∣ q.1 * q.2 := dvd_mul_right q.1 q.2
    rcases hpr.eq_one_or_self_of_dvd q.1 hdvd with h1 | h1
    · exact hp1P.ne_one h1
    · have heq : q.1 * q.2 = q.1 := h1.symm
      have hp2one : q.2 = 1 := by
        have : q.1 * q.2 = q.1 * 1 := by simpa using heq
        exact Nat.mul_left_cancel hp1P.pos this
      exact hp2P.ne_one hp2one

  have hU_sub_R : U ⊆ R := by
    intro n hnU
    obtain ⟨q, hqD, hqn⟩ := Finset.mem_image.mp hnU
    have hqD' := Finset.mem_filter.mp hqD
    have hqprod := Finset.mem_product.mp hqD'.1
    have hp1mem := hqprod.1
    have hp2mem := hqprod.2
    simp only [hP1, Finset.mem_filter, Finset.mem_Icc] at hp1mem
    simp only [hP2, Finset.mem_filter, Finset.mem_Icc] at hp2mem
    obtain ⟨⟨hp1_2, hp1_hi⟩, hp1P, hp1B, hp1A⟩ := hp1mem
    obtain ⟨⟨hp2_2, hp2_hi⟩, hp2P, hp2C⟩ := hp2mem
    have hprodN : N ≤ q.1 * q.2 := hqD'.2.1
    have hprodU : q.1 * q.2 ≤ 2 * N - 2 := hqD'.2.2
    have hnN : N ≤ n := by rw [← hqn]; exact hprodN
    have hnU : n ≤ 2 * N - 2 := by rw [← hqn]; exact hprodU
    have hrough : ∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ) := by
      intro r hrp hrd
      have hrd' : r ∣ q.1 * q.2 := by rwa [← hqn] at hrd
      rcases hrp.dvd_mul.mp hrd' with hr | hr
      · have req : r = q.1 := by
          rcases hp1P.eq_one_or_self_of_dvd r hr with rfl | rfl
          · exact absurd rfl (Nat.Prime.ne_one hrp)
          · rfl
        rw [req]
        exact hp1B
      · have req : r = q.2 := by
          rcases hp2P.eq_one_or_self_of_dvd r hr with rfl | rfl
          · exact absurd rfl (Nat.Prime.ne_one hrp)
          · rfl
        rw [req]
        have hBp2 : B ≤ (q.2 : ℝ) := by
          have h1 : B ≤ A := hBA
          have h2 : A ≤ A ^ 2 := by nlinarith
          linarith
        exact hBp2
    rw [hR, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hnN, hnU⟩, hrough⟩

  have hR_sub : R ⊆ Q ∪ T ∪ U := by
    intro n hnR
    have hnR' := hnR
    rw [hR, Finset.mem_filter] at hnR'
    obtain ⟨hnI, hnrough⟩ := hnR'
    obtain ⟨hnN, hnU⟩ := Finset.mem_Icc.mp hnI
    have h8n : 8 ≤ n := le_trans hN hnN
    have hnpos : 0 < n :=
      lt_of_lt_of_le (Nat.zero_lt_succ 7) h8n
    by_cases hnp : Nat.Prime n
    · rw [Finset.mem_union, Finset.mem_union]
      left; left
      rw [hQ, Finset.mem_filter]
      exact ⟨hnI, hnp⟩
    · by_cases hWn : W n
      · rw [Finset.mem_union, Finset.mem_union]
        left; right
        rw [hT, Finset.mem_filter]
        exact ⟨hnR, hnp, hWn⟩
      · rw [Finset.mem_union, Finset.mem_union]
        right
        let D0 : Finset ℕ := (Nat.divisors n).filter (fun d : ℕ => A ≤ (d : ℝ))
        have hndiv : n ∈ Nat.divisors n :=
          Nat.mem_divisors.mpr ⟨dvd_rfl, hnpos.ne'⟩
        have hD0ne : D0.Nonempty := by
          have hNnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
          have hAnR : A ≤ (n : ℝ) := le_trans hA_le_N hNnR
          refine ⟨n, Finset.mem_filter.mpr ⟨hndiv, hAnR⟩⟩
        let d := D0.min' hD0ne
        have hdD : d ∈ D0 := Finset.min'_mem D0 hD0ne
        have hdmem : d ∈ Nat.divisors n := (Finset.mem_filter.mp hdD).1
        have hddiv : d ∣ n := (Nat.mem_divisors.mp hdmem).1
        have hdA : A ≤ (d : ℝ) := (Finset.mem_filter.mp hdD).2
        have hdmin : ∀ e ∈ D0, d ≤ e := fun e he => Finset.min'_le D0 e he
        have hdnC : C < (d : ℝ) := by
          by_contra h
          have h' : (d : ℝ) ≤ C := by linarith
          exact hWn ⟨d, hdmem, hdA, h'⟩
        have hdprime : Nat.Prime d := by
          by_contra hdnp
          have hd2 : 2 ≤ d := by
            have h : (2 : ℝ) ≤ (d : ℝ) := by linarith
            exact_mod_cast h
          let r := Nat.minFac d
          have hdgt1 : 1 < d := lt_of_lt_of_le Nat.one_lt_two hd2
          have hdne1 : d ≠ 1 := Nat.ne_of_gt hdgt1
          have hrp : Nat.Prime r := Nat.minFac_prime hdne1
          have hrd : r ∣ d := Nat.minFac_dvd d
          let e := d / r
          have hdeq : d = r * e := (Nat.mul_div_cancel' hrd).symm
          have hediv : e ∣ d := ⟨r, by rw [hdeq]; ring⟩
          have hepos : 0 < e := by
            by_contra h
            have he0 : e = 0 := Nat.eq_zero_of_not_pos h
            have hd0 : d = 0 := by rw [hdeq, he0, mul_zero]
            rw [hd0] at hd2
            exact Nat.not_succ_le_zero 1 hd2
          have he2 : 2 ≤ e := by
            by_contra h
            have he_lt2 : e < 2 := Nat.lt_of_not_ge h
            have he_le1 : e ≤ 1 := Nat.le_of_lt_succ he_lt2
            have he1 : e = 1 :=
              Nat.le_antisymm he_le1 (Nat.succ_le_of_lt hepos)
            have hdreq : d = r := by rw [hdeq, he1, mul_one]
            exact hdnp (hdreq ▸ hrp)
          have hre : r ≤ e := Nat.minFac_le_of_dvd he2 hediv
          have hA2d : (A : ℝ) ^ 2 < (d : ℝ) :=
            lt_of_le_of_lt hC_ge hdnC
          have hdeqR : (d : ℝ) = (r : ℝ) * (e : ℝ) := by
            exact_mod_cast hdeq
          have hreR : (r : ℝ) ≤ (e : ℝ) := by exact_mod_cast hre
          have hde2 : (d : ℝ) ≤ (e : ℝ) ^ 2 := by
            rw [hdeqR]
            nlinarith
          have hAe : A < (e : ℝ) := by nlinarith
          have hedivn : e ∣ n := hediv.trans hddiv
          have heD : e ∈ D0 := by
            refine Finset.mem_filter.mpr ⟨?_, by linarith⟩
            exact Nat.mem_divisors.mpr ⟨hedivn, hnpos.ne'⟩
          have hde_min : d ≤ e := hdmin e heD
          have he_lt_d : e < d := by
            have hr2 : 2 ≤ r := hrp.two_le
            have h1 : 2 * e ≤ r * e := Nat.mul_le_mul_right e hr2
            have h2 : e < 2 * e := by
              rw [two_mul]
              exact Nat.lt_add_of_pos_right hepos
            rw [hdeq]
            exact lt_of_lt_of_le h2 h1
          exact Nat.not_le_of_gt he_lt_d hde_min
        let m := n / d
        have hdm : d * m = n := Nat.mul_div_cancel' hddiv
        have hmdiv : m ∣ n := ⟨d, hdm.symm.trans (mul_comm d m)⟩
        have hmpos : 0 < m := by
          by_contra h
          have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
          rw [hm0, mul_zero] at hdm
          exact hnpos.ne' hdm.symm
        have h2Npos_nat : 0 < 2 * N := Nat.mul_pos Nat.zero_lt_two hN0
        have hsub2N : 2 * N - 2 < 2 * N :=
          Nat.sub_lt h2Npos_nat Nat.zero_lt_two
        have hn2N_nat : n < 2 * N := lt_of_le_of_lt hnU hsub2N
        have hmA : (m : ℝ) < A := by
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
          have hCm : C * (m : ℝ) < (d : ℝ) * (m : ℝ) :=
            mul_lt_mul_of_pos_right hdnC hmR
          have hdmR : (d : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hdm
          have hn2N : (n : ℝ) < 2 * (N : ℝ) := by
            exact_mod_cast hn2N_nat
          have hCm2N : C * (m : ℝ) < 2 * (N : ℝ) := by linarith
          have hCmCA : C * (m : ℝ) < C * A := by
            rw [hCA]
            exact hCm2N
          nlinarith [hCpos]
        have hm2 : 2 ≤ m := by
          by_contra h
          have hm_lt2 : m < 2 := Nat.lt_of_not_ge h
          have hm_le1 : m ≤ 1 := Nat.le_of_lt_succ hm_lt2
          have hm1 : m = 1 := Nat.le_antisymm hm_le1 (Nat.succ_le_of_lt hmpos)
          have hnd : n = d := by
            rw [← hdm, hm1, mul_one]
          exact hnp (hnd ▸ hdprime)
        have hmprime : Nat.Prime m := by
          by_contra hmnp
          have hmgt1 : 1 < m := lt_of_lt_of_le Nat.one_lt_two hm2
          have hmne1 : m ≠ 1 := Nat.ne_of_gt hmgt1
          let r := Nat.minFac m
          have hrp : Nat.Prime r := Nat.minFac_prime hmne1
          have hrd : r ∣ m := Nat.minFac_dvd m
          let k := m / r
          have hmeq : m = r * k := (Nat.mul_div_cancel' hrd).symm
          have hkpos : 0 < k := by
            by_contra h
            have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
            have hm0 : m = 0 := by rw [hmeq, hk0, mul_zero]
            exact hmpos.ne' hm0
          have hk2 : 2 ≤ k := by
            by_contra hk
            have hk_lt2 : k < 2 := Nat.lt_of_not_ge hk
            have hk_le1 : k ≤ 1 := Nat.le_of_lt_succ hk_lt2
            have hk1 : k = 1 := Nat.le_antisymm hk_le1 (Nat.succ_le_of_lt hkpos)
            apply hmnp
            rw [hmeq, hk1, mul_one]
            exact hrp
          have hkgt1 : 1 < k := lt_of_lt_of_le Nat.one_lt_two hk2
          have hkne1 : k ≠ 1 := Nat.ne_of_gt hkgt1
          let s := Nat.minFac k
          have hsp : Nat.Prime s := Nat.minFac_prime hkne1
          have hsd : s ∣ k := Nat.minFac_dvd k
          have hsm : s ∣ m := by
            exact dvd_trans hsd ⟨r, by rw [hmeq]; ring⟩
          have hsn : s ∣ n := hsm.trans hmdiv
          have hBs : B ≤ (s : ℝ) := hnrough s hsp hsn
          have hBr : B ≤ (r : ℝ) := hnrough r hrp (hrd.trans hmdiv)
          have hsk : s ≤ k := Nat.minFac_le hkpos
          have hBk : B ≤ (k : ℝ) := by
            have hskR : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
            linarith
          have hmB2 : B ^ 2 ≤ (m : ℝ) := by
            have hmeqR : (m : ℝ) = (r : ℝ) * (k : ℝ) := by
              exact_mod_cast hmeq
            rw [hmeqR]
            nlinarith
          have hm_lt_B2 : (m : ℝ) < B ^ 2 := by
            have h1 : (m : ℝ) < A := hmA
            linarith [hAB]
          linarith
        have hBm : B ≤ (m : ℝ) := hnrough m hmprime hmdiv
        have hm_le_n : m ≤ n := by
          have h : m ≤ d * m := Nat.le_mul_of_pos_left m hdprime.pos
          rwa [hdm] at h
        have hm2N : m ≤ 2 * N :=
          (le_trans hm_le_n hnU).trans (Nat.sub_le (2 * N) 2)
        have hd_le_n : d ≤ n := by
          have h : d ≤ d * m := Nat.le_mul_of_pos_right d hmpos
          rwa [hdm] at h
        have hd2N : d ≤ 2 * N :=
          (le_trans hd_le_n hnU).trans (Nat.sub_le (2 * N) 2)
        have hmP1 : m ∈ P1 := by
          rw [hP1, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hmprime.two_le, hm2N⟩, hmprime, hBm, hmA⟩
        have hdP2 : d ∈ P2 := by
          rw [hP2, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hdprime.two_le, hd2N⟩, hdprime, hdnC⟩
        have hpairD : (m, d) ∈ D := by
          rw [hD, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hmP1, hdP2⟩, ?_, ?_⟩
          · have hprod : m * d = n := by rw [mul_comm]; exact hdm
            rw [hprod]
            exact hnN
          · have hprod : m * d = n := by rw [mul_comm]; exact hdm
            rw [hprod]
            exact hnU
        have hnUimg : n ∈ U := by
          rw [hU]
          exact Finset.mem_image.mpr ⟨(m, d), hpairD, by
            rw [mul_comm]
            exact hdm⟩
        exact hnUimg

  have h_sub_all : Q ∪ T ∪ U ⊆ R := by
    apply Finset.union_subset
    · apply Finset.union_subset
      · exact hQ_sub_R
      · intro n hn
        rw [hT, Finset.mem_filter] at hn
        exact hn.1
    · exact hU_sub_R
  have hReq : R = Q ∪ T ∪ U :=
    Finset.Subset.antisymm hR_sub h_sub_all

  have hQT_disj : Disjoint Q T := by
    rw [Finset.disjoint_left]
    intro n hnQ hnT
    have hp : Nat.Prime n := hQ_prime n hnQ
    rw [hT, Finset.mem_filter] at hnT
    exact hnT.2.1 hp
  have hQU_disj : Disjoint Q U := by
    rw [Finset.disjoint_left]
    intro n hnQ hnU
    exact hU_notprime n hnU (hQ_prime n hnQ)
  have hTU_disj : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro n hnT hnU
    rw [hT, Finset.mem_filter] at hnT
    exact hU_noW n hnU hnT.2.2
  have hQTU_disj : Disjoint (Q ∪ T) U :=
    Finset.disjoint_union_left.mpr ⟨hQU_disj, hTU_disj⟩

  have hsumR : ∑ n ∈ R, a n =
      (∑ n ∈ Q, a n) + (∑ n ∈ T, a n) + (∑ n ∈ U, a n) := by
    rw [hReq, Finset.sum_union hQTU_disj, Finset.sum_union hQT_disj]

  have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) D := by
    rintro ⟨p1, p2⟩ hq ⟨q1, q2⟩ hr heq
    have hq' := Finset.mem_filter.mp hq
    have hr' := Finset.mem_filter.mp hr
    have hqp := Finset.mem_product.mp hq'.1
    have hrp := Finset.mem_product.mp hr'.1
    simp only [hP1, Finset.mem_filter, Finset.mem_Icc] at hqp
    simp only [hP2, Finset.mem_filter, Finset.mem_Icc] at hqp
    simp only [hP1, Finset.mem_filter, Finset.mem_Icc] at hrp
    simp only [hP2, Finset.mem_filter, Finset.mem_Icc] at hrp
    have hp1P : Nat.Prime p1 := hqp.1.2.1
    have hp2P : Nat.Prime p2 := hqp.2.2.1
    have hq1P : Nat.Prime q1 := hrp.1.2.1
    have hq2P : Nat.Prime q2 := hrp.2.2.1
    have hp1A : (p1 : ℝ) < A := hqp.1.2.2.2
    have hq2C : C < (q2 : ℝ) := hrp.2.2.2
    have hAC : A ≤ C := by
      have h : A ≤ A ^ 2 := by nlinarith
      linarith
    have hp1_lt_q2 : p1 < q2 := by
      have hR : (p1 : ℝ) < (q2 : ℝ) := by linarith
      exact_mod_cast hR
    have heq' : p1 * p2 = q1 * q2 := by simpa using heq
    have hdvd : p1 ∣ q1 * q2 := by
      rw [← heq']
      exact dvd_mul_right p1 p2
    rcases hp1P.dvd_mul.mp hdvd with h | h
    · have hp1q1 : p1 = q1 := by
        rcases hq1P.eq_one_or_self_of_dvd p1 h with h1 | h2
        · exact absurd h1 (Nat.Prime.ne_one hp1P)
        · exact h2
      subst hp1q1
      have hp2q2 : p2 = q2 := Nat.mul_left_cancel hp1P.pos heq'
      subst hp2q2
      rfl
    · have hp1q2 : p1 = q2 := by
        rcases hq2P.eq_one_or_self_of_dvd p1 h with h1 | h2
        · exact absurd h1 (Nat.Prime.ne_one hp1P)
        · exact h2
      exact absurd hp1q2 (ne_of_lt hp1_lt_q2)

  have hUsum : ∑ n ∈ U, a n = ∑ q ∈ D, a (q.1 * q.2) := by
    rw [hU, Finset.sum_image hinj]

  have hDsum : ∑ q ∈ D, a (q.1 * q.2) =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2.filter
        (fun p2 : ℕ => N ≤ p1 * p2 ∧ p1 * p2 ≤ 2 * N - 2), a (p1 * p2) := by
    calc
      ∑ q ∈ D, a (q.1 * q.2)
          = ∑ q ∈ (P1 ×ˢ P2).filter
              (fun q : ℕ × ℕ => N ≤ q.1 * q.2 ∧ q.1 * q.2 ≤ 2 * N - 2),
              a (q.1 * q.2) := by rw [hD]
      _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2,
            if N ≤ p1 * p2 ∧ p1 * p2 ≤ 2 * N - 2 then a (p1 * p2) else 0 := by
          rw [Finset.sum_filter, Finset.sum_product]
      _ = ∑ p1 ∈ P1, ∑ p2 ∈ P2.filter
            (fun p2 : ℕ => N ≤ p1 * p2 ∧ p1 * p2 ≤ 2 * N - 2), a (p1 * p2) := by
          apply Finset.sum_congr rfl
          intro p1 _
          rw [← Finset.sum_filter]

  have hUeq : ∑ n ∈ U, a n =
      ∑ p1 ∈ P1, ∑ p2 ∈ P2.filter
        (fun p2 : ℕ => N ≤ p1 * p2 ∧ p1 * p2 ≤ 2 * N - 2), a (p1 * p2) :=
    hUsum.trans hDsum

  have hfinal : (∑ p ∈ Q, a p) =
      (∑ n ∈ R, a n) - (∑ n ∈ T, a n) -
        ∑ p1 ∈ P1, ∑ p2 ∈ P2.filter
          (fun p2 : ℕ => N ≤ p1 * p2 ∧ p1 * p2 ≤ 2 * N - 2), a (p1 * p2) := by
    linarith [hsumR, hUeq]
  exact hfinal
