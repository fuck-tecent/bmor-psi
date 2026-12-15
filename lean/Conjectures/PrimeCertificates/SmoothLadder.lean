import Mathlib

namespace SmoothLadderAux

open Finset

private theorem exists_smooth_divisor (B K T : ℕ) (hB : 1 ≤ B) (hK : 2 ≤ K) (hBT : B ≤ T)
    (hsmooth : ∀ l : ℕ, Nat.Prime l → l ∣ T → l ≤ K) :
    ∃ M : ℕ, M ∣ T ∧ B ≤ M ∧ M < B * K := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hlt : T < B * K
    · exact ⟨T, dvd_rfl, hBT, hlt⟩
    · have hge : B * K ≤ T := Nat.le_of_not_lt hlt
      have hT2 : 2 ≤ T := by nlinarith
      have hTne1 : T ≠ 1 := by omega
      have hq : T.minFac.Prime := Nat.minFac_prime hTne1
      have hqdvd : T.minFac ∣ T := Nat.minFac_dvd T
      have hqle : T.minFac ≤ K := hsmooth T.minFac hq hqdvd
      have hqpos : 0 < T.minFac := hq.pos
      have hT'lt : T / T.minFac < T := Nat.div_lt_self (by omega) hq.one_lt
      have hBT' : B ≤ T / T.minFac := by
        have h1 : B * T.minFac ≤ B * K := Nat.mul_le_mul_left B hqle
        have h2 : B * T.minFac ≤ T := h1.trans hge
        exact (Nat.le_div_iff_mul_le hqpos).mpr h2
      have hsmooth' : ∀ l : ℕ, Nat.Prime l → l ∣ T / T.minFac → l ≤ K := by
        intro l hl hd
        exact hsmooth l hl (hd.trans (Nat.div_dvd_of_dvd hqdvd))
      obtain ⟨M, hMdvd, hBM, hMlt⟩ := ih (T / T.minFac) hT'lt hBT' hsmooth'
      exact ⟨M, hMdvd.trans (Nat.div_dvd_of_dvd hqdvd), hBM, hMlt⟩

private theorem coprime_of_mul_squarefree {M F : ℕ} (hsq : Squarefree (M * F)) :
    Nat.Coprime M F := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hg : (Nat.gcd M F).minFac.Prime := Nat.minFac_prime hne
  have hgdvd : (Nat.gcd M F).minFac ∣ Nat.gcd M F := Nat.minFac_dvd _
  have hM : (Nat.gcd M F).minFac ∣ M := hgdvd.trans (Nat.gcd_dvd_left M F)
  have hF : (Nat.gcd M F).minFac ∣ F := hgdvd.trans (Nat.gcd_dvd_right M F)
  have hsq' := hsq (Nat.gcd M F).minFac (mul_dvd_mul hM hF)
  exact hg.ne_one (Nat.isUnit_iff.mp hsq')

private theorem prime_mem_of_dvd_prod_primes {P : Finset ℕ} {q : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : q.Prime) (hd : q ∣ ∏ p ∈ P, p) :
    q ∈ P := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact absurd (Nat.dvd_one.mp hd) hq.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqs
    · have hap : a.Prime := hp a (Finset.mem_insert_self a s)
      have heq : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).mp hqa
      rw [heq]
      exact Finset.mem_insert_self a s
    · exact Finset.mem_insert_of_mem (ih (fun p hp' => hp p (Finset.mem_insert_of_mem hp')) hqs)

private theorem prod_prime_dvd_of_dvd {P : Finset ℕ} {m : ℕ}
    (hp : ∀ q ∈ P, Nat.Prime q) (hd : ∀ q ∈ P, q ∣ m) :
    (∏ q ∈ P, q) ∣ m := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hp a (Finset.mem_insert_self a s)
    have had : a ∣ m := hd a (Finset.mem_insert_self a s)
    have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hsd : (∏ q ∈ s, q) ∣ m := ih hsp (fun q hq => hd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      rw [hap.coprime_iff_not_dvd]
      intro hda
      exact ha (prime_mem_of_dvd_prod_primes hsp hap hda)
    exact hcop.mul_dvd_of_dvd_of_dvd had hsd

private theorem prod_primeFactors_eq_of_squarefree {T : ℕ} (hT : T ≠ 0) (hsq : Squarefree T) :
    ∏ q ∈ T.primeFactors, q = T := by
  induction T using Nat.strong_induction_on with
  | ind T ih =>
    by_cases hT1 : T = 1
    · subst hT1
      simp
    · have hq : T.minFac.Prime := Nat.minFac_prime hT1
      have hqdvd : T.minFac ∣ T := Nat.minFac_dvd T
      set q := T.minFac
      set T' := T / q
      have hmul : q * T' = T := Nat.mul_div_cancel' hqdvd
      have hT'0 : T' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        exact hT hmul.symm
      have hT'lt : T' < T := Nat.div_lt_self (Nat.pos_of_ne_zero hT) hq.one_lt
      have hsq' : Squarefree T' := hsq.squarefree_of_dvd ⟨q, by rw [mul_comm, hmul]⟩
      have hqnot : ¬ q ∣ T' := by
        intro hqT'
        have hq2 : q * q ∣ T := by
          rw [← hmul]
          exact mul_dvd_mul_left q hqT'
        exact hq.ne_one (Nat.isUnit_iff.mp (hsq q hq2))
      have hpf : T.primeFactors = insert q T'.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hp, hpT, _⟩
          rw [← hmul] at hpT
          rcases hp.dvd_mul.mp hpT with hpq | hpT'
          · left
            exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
          · right
            exact ⟨hp, hpT', hT'0⟩
        · rintro (rfl | ⟨hp, hpT', _⟩)
          · exact ⟨hq, hqdvd, hT⟩
          · exact ⟨hp, hpT'.trans ⟨q, by rw [mul_comm, hmul]⟩, hT⟩
      have hqnotmem : q ∉ T'.primeFactors := by
        rw [Nat.mem_primeFactors]
        rintro ⟨_, hqT', _⟩
        exact hqnot hqT'
      rw [hpf, Finset.prod_insert hqnotmem, ih T' hT'lt hT'0 hsq', hmul]

private theorem odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rw [Nat.odd_iff] at hb ⊢
  by_contra hne
  have h2a : 2 ∣ a := by omega
  have h2b : 2 ∣ b := h2a.trans hab
  omega

private theorem order_pow_div_eq {r n M T : ℕ} [Fact r.Prime]
    (hrn : ¬ r ∣ n) (hT : T ∣ r - 1) (hoddT : Odd T) (hT4 : 4 ≤ T)
    (hMT : M ∣ T) (hMpos : 0 < M)
    (hgood : ∀ q : ℕ, q.Prime → q ∣ M → ¬ q ∣ (r - 1) / orderOf (n : ZMod r)) :
    ∀ j : ℕ, let x := (n : ZMod r) ^ ((r - 1) / M)
             (x ^ j = 1 ∨ x ^ j = -1) ↔ M ∣ j := by
  have hrp : r.Prime := Fact.out
  have hr5 : 5 ≤ r := by
    have h1 : T ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hrp.one_lt) hT
    omega
  have ha0 : (n : ZMod r) ≠ 0 := by
    intro h0
    exact hrn ((ZMod.natCast_eq_zero_iff n r).mp h0)
  have hfermat : (n : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hd_dvd : orderOf (n : ZMod r) ∣ r - 1 := orderOf_dvd_iff_pow_eq_one.mpr hfermat
  have hd_pos : 0 < orderOf (n : ZMod r) := by
    have hfin : IsOfFinOrder (n : ZMod r) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨r - 1, by omega, hfermat⟩
    exact hfin.orderOf_pos
  have hMr : M ∣ r - 1 := hMT.trans hT
  set x := (n : ZMod r) ^ ((r - 1) / M)
  have hxM : x ^ M = 1 := by
    dsimp only [x]
    rw [← pow_mul, Nat.div_mul_cancel hMr]
    exact hfermat
  set ox := orderOf x
  have hord_dvd : ox ∣ M := orderOf_dvd_iff_pow_eq_one.mpr hxM
  have hord_eq : ox = M := by
    by_contra hne
    have hle : ox ≤ M := Nat.le_of_dvd hMpos hord_dvd
    have hlt : ox < M := lt_of_le_of_ne hle hne
    set k := M / ox
    have hk_mul : ox * k = M := Nat.mul_div_cancel' hord_dvd
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k ≤ 1 := by omega
      have : M ≤ ox := by
        calc M = ox * k := hk_mul.symm
          _ ≤ ox * 1 := Nat.mul_le_mul_left _ hk1
          _ = ox := mul_one _
      omega
    set q := k.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqk : q ∣ k := Nat.minFac_dvd k
    have hqM : q ∣ M := hqk.trans ⟨ox, by rw [mul_comm, hk_mul]⟩
    have hord_dvd_Mq : ox ∣ M / q := by
      obtain ⟨t, ht⟩ := hqk
      refine ⟨t, ?_⟩
      have h1 : q * (ox * t) = M := by
        calc q * (ox * t) = ox * (q * t) := by ring
          _ = ox * k := by rw [← ht]
          _ = M := hk_mul
      exact (Nat.eq_div_of_mul_eq_right hq.pos.ne' h1).symm
    have hxMq : x ^ (M / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_Mq
    have hexp : (r - 1) / M * (M / q) = (r - 1) / q := by
      have hmul : ((r - 1) / M * (M / q)) * q = r - 1 := by
        calc ((r - 1) / M * (M / q)) * q
            = (r - 1) / M * (M / q * q) := by ring
          _ = (r - 1) / M * M := by rw [Nat.div_mul_cancel hqM]
          _ = r - 1 := Nat.div_mul_cancel hMr
      exact Nat.eq_div_of_mul_eq_left hq.pos.ne' hmul
    have hpowq : (n : ZMod r) ^ ((r - 1) / q) = 1 := by
      rw [← hexp, pow_mul]
      exact hxMq
    have hd_dvd_rq : orderOf (n : ZMod r) ∣ (r - 1) / q :=
      orderOf_dvd_iff_pow_eq_one.mpr hpowq
    have hqr : q ∣ r - 1 := hqM.trans hMr
    have hqd_dvd_r : orderOf (n : ZMod r) * q ∣ r - 1 := by
      obtain ⟨s, hs⟩ := hd_dvd_rq
      refine ⟨s, ?_⟩
      have h1 : (r - 1) / q * q = r - 1 := Nat.div_mul_cancel hqr
      rw [hs] at h1
      linarith
    have hq_dvd_rd : q ∣ (r - 1) / orderOf (n : ZMod r) := by
      obtain ⟨s, hs⟩ := hqd_dvd_r
      refine ⟨s, ?_⟩
      have h1 : orderOf (n : ZMod r) * (q * s) = r - 1 := by linarith
      exact (Nat.eq_div_of_mul_eq_right hd_pos.ne' h1).symm
    exact hgood q hq hqM hq_dvd_rd
  intro j
  dsimp only
  change (x ^ j = 1 ∨ x ^ j = -1) ↔ M ∣ j
  constructor
  · rintro (h1 | hm1)
    · rw [← hord_eq]
      exact orderOf_dvd_iff_pow_eq_one.mpr h1
    · have hoddM : Odd M := odd_of_dvd_odd hoddT hMT
      have hneg1 : (-1 : ZMod r) ^ M = -1 := hoddM.neg_one_pow
      have hpow : (-1 : ZMod r) ^ M = 1 := by
        rw [← hm1, ← pow_mul, mul_comm, pow_mul, hxM, one_pow]
      rw [hneg1] at hpow
      have h20 : (2 : ZMod r) = 0 := by
        have hsub : (1 : ZMod r) - (-1 : ZMod r) = 0 := by rw [hpow, sub_self]
        linear_combination hsub
      have hr2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)
      have hle2 : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
      omega
  · intro hMj
    left
    rw [← hord_eq] at hMj
    exact orderOf_dvd_iff_pow_eq_one.mp hMj

end SmoothLadderAux

theorem Conjectures.PrimeCertificates.SmoothLadder : (by
  classical
  exact
    ∀ (n b w D G K L : ℕ) (S : Finset ℕ),
      2 ≤ n → n < 2 ^ b → 1 ≤ w → 2 ≤ D → 1 ≤ G → 2 ≤ K → 1 ≤ L →
      (∀ r ∈ S, Nat.Prime r ∧ 2 ^ w ≤ r ∧
        ∃ T : ℕ, T ∣ r - 1 ∧ Odd T ∧ Squarefree T ∧
          D * K * G ≤ T ∧ (r - 1) / T ≤ L ∧
          ∀ l : ℕ, Nat.Prime l → l ∣ T → l ≤ K) →
      b * (2 + L * D * (L * D - 1)) ≤ 2 * w * S.card →
      ∃ r ∈ S, ¬ r ∣ n ∧ ∃ M F : ℕ,
        D ≤ M ∧ M < D * K ∧ G ≤ F ∧ F < G * K ∧
        M * F ∣ r - 1 ∧ Odd (M * F) ∧ Squarefree (M * F) ∧ Nat.Coprime M F ∧
        (∀ l : ℕ, Nat.Prime l → l ∣ M * F → l ≤ K) ∧
        ∀ j : ℕ, let x := (n : ZMod r) ^ ((r - 1) / M)
                 (x ^ j = 1 ∨ x ^ j = -1) ↔ M ∣ j) := by
  classical
  intro n b w D G K L S hn hnb hw hD hG hK hL hS hcard
  by_contra hno
  push Not at hno
  have hLD2 : 2 ≤ L * D := by nlinarith
  let f : ℕ → ℕ := fun r => if r ∣ n then 0 else orderOf (n : ZMod r)
  have hf_map : ∀ r ∈ S, f r ∈ Finset.range (L * D) := by
    intro r hrS
    rw [Finset.mem_range]
    by_cases hrn : r ∣ n
    · simp only [f, hrn, ↓reduceIte]
      omega
    · simp only [f, hrn, ↓reduceIte]
      obtain ⟨hrp, _, T, hTdvd, hoddT, hsqT, hTDKG, hrTL, hsmoothT⟩ := hS r hrS
      have : Fact r.Prime := ⟨hrp⟩
      have hT4 : 4 ≤ T := by
        calc 4 = 2 * 2 * 1 := by norm_num
          _ ≤ D * K * G := Nat.mul_le_mul (Nat.mul_le_mul hD hK) hG
          _ ≤ T := hTDKG
      have hT0 : T ≠ 0 := by omega
      set d := orderOf (n : ZMod r)
      have ha0 : (n : ZMod r) ≠ 0 := by
        intro h0
        exact hrn ((ZMod.natCast_eq_zero_iff n r).mp h0)
      have hfermat : (n : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
      have hd_dvd : d ∣ r - 1 := orderOf_dvd_iff_pow_eq_one.mpr hfermat
      have hd_pos : 0 < d := by
        have hfin : IsOfFinOrder (n : ZMod r) :=
          isOfFinOrder_iff_pow_eq_one.mpr ⟨r - 1, Nat.sub_pos_of_lt hrp.one_lt, hfermat⟩
        exact hfin.orderOf_pos
      let Pgood := T.primeFactors.filter (fun q => ¬ q ∣ (r - 1) / d)
      let Pbad := T.primeFactors.filter (fun q => q ∣ (r - 1) / d)
      let Tgood := ∏ q ∈ Pgood, q
      let Tbad := ∏ q ∈ Pbad, q
      have hTsplit : Tbad * Tgood = T := by
        calc Tbad * Tgood = ∏ q ∈ T.primeFactors, q :=
              Finset.prod_filter_mul_prod_filter_not T.primeFactors (fun q => q ∣ (r - 1) / d) id
          _ = T := SmoothLadderAux.prod_primeFactors_eq_of_squarefree hT0 hsqT
      have hTgood_dvd : Tgood ∣ T := ⟨Tbad, by rw [mul_comm, hTsplit]⟩
      have hTgood_lt : Tgood < D := by
        by_contra hge
        have hDle : D ≤ Tgood := Nat.le_of_not_lt hge
        have hsmooth_good : ∀ l : ℕ, Nat.Prime l → l ∣ Tgood → l ≤ K := fun l hl hd =>
          hsmoothT l hl (hd.trans hTgood_dvd)
        obtain ⟨M, hMTg, hDM, hMDK⟩ :=
          SmoothLadderAux.exists_smooth_divisor D K Tgood (by omega) hK hDle hsmooth_good
        have hMT : M ∣ T := hMTg.trans hTgood_dvd
        have hMpos : 0 < M := by omega
        have hGTM : G ≤ T / M := by
          have h1 : M * G < D * K * G := Nat.mul_lt_mul_of_pos_right hMDK (by omega)
          have h2 : M * G ≤ T := le_of_lt (lt_of_lt_of_le h1 hTDKG)
          exact (Nat.le_div_iff_mul_le hMpos).mpr (by rwa [mul_comm])
        have hsmooth_TM : ∀ l : ℕ, Nat.Prime l → l ∣ T / M → l ≤ K := fun l hl hd =>
          hsmoothT l hl (hd.trans (Nat.div_dvd_of_dvd hMT))
        obtain ⟨F, hFTM, hGF, hFGK⟩ :=
          SmoothLadderAux.exists_smooth_divisor G K (T / M) hG hK hGTM hsmooth_TM
        have hMFT : M * F ∣ T := by
          have h1 := mul_dvd_mul_left M hFTM
          rwa [Nat.mul_div_cancel' hMT] at h1
        have hMFr : M * F ∣ r - 1 := hMFT.trans hTdvd
        have hoddMF : Odd (M * F) := SmoothLadderAux.odd_of_dvd_odd hoddT hMFT
        have hsqMF : Squarefree (M * F) := hsqT.squarefree_of_dvd hMFT
        have hcopMF : Nat.Coprime M F := SmoothLadderAux.coprime_of_mul_squarefree hsqMF
        have hsmoothMF : ∀ l : ℕ, Nat.Prime l → l ∣ M * F → l ≤ K := fun l hl hd =>
          hsmoothT l hl (hd.trans hMFT)
        have hgoodM : ∀ q : ℕ, q.Prime → q ∣ M → ¬ q ∣ (r - 1) / d := by
          intro q hqp hqM
          have hqTg : q ∣ Tgood := hqM.trans hMTg
          have hqmem : q ∈ Pgood :=
            SmoothLadderAux.prime_mem_of_dvd_prod_primes
              (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp))
              hqp hqTg
          exact (Finset.mem_filter.mp hqmem).2
        have hord := SmoothLadderAux.order_pow_div_eq hrn hTdvd hoddT hT4 hMT hMpos hgoodM
        obtain ⟨j, hj⟩ := hno r hrS hrn M F hDM hMDK hGF hFGK hMFr hoddMF hsqMF hcopMF hsmoothMF
        exact hj (hord j)
      have hTbad_dvd : Tbad ∣ (r - 1) / d := by
        refine SmoothLadderAux.prod_prime_dvd_of_dvd ?_ ?_
        · intro q hq
          exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)
        · intro q hq
          exact (Finset.mem_filter.mp hq).2
      have hTbad_pos : 0 < Tbad := by
        by_contra h0
        have h0' : Tbad = 0 := by omega
        rw [h0', zero_mul] at hTsplit
        exact hT0 hTsplit.symm
      have hdTbad : d * Tbad ∣ r - 1 := by
        have h1 := mul_dvd_mul_left d hTbad_dvd
        rwa [Nat.mul_div_cancel' hd_dvd] at h1
      have hr1_eq : r - 1 = ((r - 1) / T * Tgood) * Tbad := by
        calc r - 1 = (r - 1) / T * T := (Nat.div_mul_cancel hTdvd).symm
          _ = (r - 1) / T * (Tbad * Tgood) := by rw [hTsplit]
          _ = ((r - 1) / T * Tgood) * Tbad := by ring
      have hd_dvd_bound : d ∣ (r - 1) / T * Tgood := by
        rw [hr1_eq] at hdTbad
        exact (mul_dvd_mul_iff_right (by omega : Tbad ≠ 0)).mp hdTbad
      have hTgood_pos : 0 < Tgood := by
        by_contra h0
        have h0' : Tgood = 0 := by omega
        rw [h0', mul_zero] at hTsplit
        exact hT0 hTsplit.symm
      have hrT_pos : 0 < (r - 1) / T := by
        have h1 : T ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hrp.one_lt) hTdvd
        exact Nat.div_pos h1 (by omega)
      have hd_le : d ≤ (r - 1) / T * Tgood :=
        Nat.le_of_dvd (Nat.mul_pos hrT_pos hTgood_pos) hd_dvd_bound
      have hd_le2 : d ≤ L * (D - 1) := by
        calc d ≤ (r - 1) / T * Tgood := hd_le
          _ ≤ L * (D - 1) := Nat.mul_le_mul hrTL (by omega)
      have hLD_lt : L * (D - 1) < L * D := by
        have h1 : L * (D - 1) + L = L * D := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        omega
      omega
  have hprod_ge : 2 ^ (w * S.card) ≤ ∏ r ∈ S, r := by
    calc 2 ^ (w * S.card) = (2 ^ w) ^ S.card := by rw [pow_mul]
      _ = ∏ _r ∈ S, (2 ^ w) := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ S, r := Finset.prod_le_prod' (fun r hr => (hS r hr).2.1)
  have hfiber : ∏ d ∈ Finset.range (L * D), ∏ r ∈ S with f r = d, r = ∏ r ∈ S, r :=
    Finset.prod_fiberwise_of_maps_to hf_map id
  have hbound0 : ∏ r ∈ S with f r = 0, r < 2 ^ b := by
    have hdvd : (∏ r ∈ S with f r = 0, r) ∣ n := by
      refine SmoothLadderAux.prod_prime_dvd_of_dvd ?_ ?_
      · intro r hr
        exact (hS r (Finset.mem_of_mem_filter r hr)).1
      · intro r hr
        have hf0 : f r = 0 := (Finset.mem_filter.mp hr).2
        by_contra hrn
        simp only [f, hrn, ↓reduceIte] at hf0
        have hrp : r.Prime := (hS r (Finset.mem_of_mem_filter r hr)).1
        have : Fact r.Prime := ⟨hrp⟩
        have ha0 : (n : ZMod r) ≠ 0 := fun h0 => hrn ((ZMod.natCast_eq_zero_iff n r).mp h0)
        have hfermat : (n : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
        have hfin : IsOfFinOrder (n : ZMod r) :=
          isOfFinOrder_iff_pow_eq_one.mpr ⟨r - 1, Nat.sub_pos_of_lt hrp.one_lt, hfermat⟩
        exact hfin.orderOf_pos.ne' hf0
    exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) hnb
  have hbound_pos : ∀ d ∈ Finset.Ico 1 (L * D),
      ∏ r ∈ S with f r = d, r ≤ 2 ^ (b * d) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hnd_pos : 0 < n ^ d - 1 := by
      have h1 : 2 ^ 1 ≤ n ^ d := (Nat.pow_le_pow_left hn d).trans' (Nat.pow_le_pow_right (by omega) hd1)
      omega
    have hdvd : (∏ r ∈ S with f r = d, r) ∣ n ^ d - 1 := by
      refine SmoothLadderAux.prod_prime_dvd_of_dvd ?_ ?_
      · intro r hr
        exact (hS r (Finset.mem_of_mem_filter r hr)).1
      · intro r hr
        have hfd : f r = d := (Finset.mem_filter.mp hr).2
        have hrn : ¬ r ∣ n := by
          intro hrn
          simp only [f, hrn, ↓reduceIte] at hfd
          omega
        simp only [f, hrn, ↓reduceIte] at hfd
        have hpow1 : (n : ZMod r) ^ d = 1 := by
          rw [← hfd]
          exact pow_orderOf_eq_one (n : ZMod r)
        have hcast : ((n ^ d - 1 : ℕ) : ZMod r) = 0 := by
          have h1 : 1 ≤ n ^ d := by omega
          rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, hpow1, sub_self]
        exact (ZMod.natCast_eq_zero_iff (n ^ d - 1) r).mp hcast
    calc ∏ r ∈ S with f r = d, r ≤ n ^ d - 1 := Nat.le_of_dvd hnd_pos hdvd
      _ ≤ n ^ d := Nat.sub_le _ _
      _ ≤ (2 ^ b) ^ d := Nat.pow_le_pow_left (le_of_lt hnb) d
      _ = 2 ^ (b * d) := by rw [pow_mul]
  have hrange_split : Finset.range (L * D) = insert 0 (Finset.Ico 1 (L * D)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 (L * D) := by simp
  have hprod_lt : ∏ r ∈ S, r < 2 ^ (b + ∑ d ∈ Finset.Ico 1 (L * D), b * d) := by
    rw [← hfiber, hrange_split, Finset.prod_insert h0not, pow_add, ← Finset.prod_pow_eq_pow_sum]
    have hrest_pos : 0 < ∏ d ∈ Finset.Ico 1 (L * D), 2 ^ (b * d) :=
      Finset.prod_pos fun d _ => by positivity
    have hrest_le : ∏ d ∈ Finset.Ico 1 (L * D), ∏ r ∈ S with f r = d, r ≤
        ∏ d ∈ Finset.Ico 1 (L * D), 2 ^ (b * d) :=
      Finset.prod_le_prod' hbound_pos
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest_le)
      (Nat.mul_lt_mul_of_pos_right hbound0 hrest_pos)
  have hsum_eq : 2 * (b + ∑ d ∈ Finset.Ico 1 (L * D), b * d) = b * (2 + L * D * (L * D - 1)) := by
    have hsum1 : ∑ d ∈ Finset.Ico 1 (L * D), b * d = b * ∑ d ∈ Finset.range (L * D), d := by
      rw [← Finset.mul_sum, hrange_split, Finset.sum_insert h0not, zero_add]
    have hsum2 : (∑ d ∈ Finset.range (L * D), d) * 2 = L * D * (L * D - 1) :=
      Finset.sum_range_id_mul_two (L * D)
    rw [hsum1]
    calc 2 * (b + b * ∑ d ∈ Finset.range (L * D), d)
        = b * (2 + (∑ d ∈ Finset.range (L * D), d) * 2) := by ring
      _ = b * (2 + L * D * (L * D - 1)) := by rw [hsum2]
  have hexp_le : b + ∑ d ∈ Finset.Ico 1 (L * D), b * d ≤ w * S.card := by
    have h1 : 2 * (b + ∑ d ∈ Finset.Ico 1 (L * D), b * d) ≤ 2 * (w * S.card) := by
      rw [hsum_eq, ← mul_assoc]
      exact hcard
    omega
  have hpow_le : 2 ^ (b + ∑ d ∈ Finset.Ico 1 (L * D), b * d) ≤ 2 ^ (w * S.card) :=
    Nat.pow_le_pow_right (by omega) hexp_le
  omega
