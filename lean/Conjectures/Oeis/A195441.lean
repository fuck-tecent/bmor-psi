import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace Oe195

-- OEIS A195441，Kellner 猜想。用一项系数的分母排除候选，不需要完整的分母乘积公式。
noncomputable def den (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm fun k => (((n.choose k : ℚ) * bernoulli (n - k)).den)

private theorem digit_coprime {p b c : ℕ} (hp : p.Prime) (hb : b < p)
    (hc : c ≤ b) : ¬ p ∣ b.choose c := by
  intro h
  have hd : p ∣ b.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  exact hb.not_ge ((hp.dvd_factorial).mp hd)

-- 从 n 的 p 进制数位中选 d 个单位，逐位不超过原数，故 Lucas 定理排除二项式系数含 p。
private theorem take_digits {p n d : ℕ} (hp : p.Prime)
    (hd : 0 < d) (hs : d < (Nat.digits p n).sum) :
    ∃ j, 0 < j ∧ j < n ∧ (∃ t, j = d + (p - 1) * t) ∧
      (p = 2 → d = 1 → j = 1 ∨ Even j) ∧ ¬p ∣ n.choose j := by
  have : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by
      intro h
      rw [h] at hs
      simp at hs)
    rw [Nat.digits_def' hp.one_lt hn, List.sum_cons] at hs
    have hb := Nat.mod_lt n hp.pos
    have he := Nat.mod_add_div n p
    by_cases h : d ≤ n % p
    · have hdp := h.trans_lt hb
      have hdn : d < n := by
        rcases Nat.eq_zero_or_pos (n / p) with hq | hq
        · rw [hq, Nat.digits_zero, List.sum_nil, Nat.add_zero] at hs
          exact hs.trans_le (Nat.mod_le _ _)
        · have : 0 < p * (n / p) := Nat.mul_pos hp.pos hq
          omega
      refine ⟨d, hd, hdn, ⟨0, by simp⟩, fun _ e => Or.inl e, ?_⟩
      have hm : n.choose d ≡ (n % p).choose (d % p) *
          (n / p).choose (d / p) [MOD p] := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      rw [Nat.mod_eq_of_lt hdp, Nat.div_eq_of_lt hdp, Nat.choose_zero_right, mul_one] at hm
      exact fun hv => digit_coprime hp hb h ((hm.dvd_iff (dvd_refl p)).mp hv)
    · obtain ⟨j, hj, hjq, ⟨t, ht⟩, _, hnd⟩ :=
        ih (n / p) (Nat.div_lt_self hn hp.one_lt) (d := d - n % p)
          (by omega) (by omega)
      refine ⟨n % p + p * j, by have := Nat.mul_pos hp.pos hj; omega, ?_, ?_, ?_, ?_⟩
      · have := Nat.mul_lt_mul_of_pos_left hjq hp.pos
        omega
      · refine ⟨t + j, ?_⟩
        have hmul : p * j = (p - 1) * j + j := by
          rw [← Nat.succ_mul, show (p - 1).succ = p by have := hp.pos; omega]
        rw [Nat.mul_add]
        omega
      · intro hp2 hd1
        have hb0 : n % p = 0 := by omega
        right
        rw [hb0, zero_add, hp2]
        exact ⟨j, two_mul j⟩
      · have hm : n.choose (n % p + p * j) ≡
            (n % p).choose ((n % p + p * j) % p) *
            (n / p).choose ((n % p + p * j) / p) [MOD p] :=
          Choose.choose_modEq_choose_mod_mul_choose_div_nat
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.choose_self, one_mul,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hb, zero_add] at hm
        exact fun hv => hnd ((hm.dvd_iff (dvd_refl p)).mp hv)

private theorem bernoulli_dvd_of_taken {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hd : p - 1 ∣ j) (hh : p = 2 → j = 1 ∨ Even j) : p ∣ (bernoulli j).den := by
  have : Fact p.Prime := ⟨hp⟩
  have hv : Even j ∨ (j = 1 ∧ p = 2) := by
    by_cases hp2 : p = 2
    · rcases hh hp2 with he | he
      · exact Or.inr ⟨he, hp2⟩
      · exact Or.inl he
    · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
      exact Or.inl (even_iff_two_dvd.mpr (dvd_trans (show 2 ∣ p - 1 from ⟨k, by omega⟩) hd))
  rcases hv with hv | ⟨rfl, rfl⟩
  case inr =>
    rw [bernoulli_one]
    decide +kernel
  obtain ⟨k, rfl⟩ := hv
  rw [← two_mul] at hd hj ⊢
  exact Bernoulli.dvd_den_bernoulli (by omega) hd

theorem obstruction {n p : ℕ} (he : den n = UniqueFactorizationMonoid.radical (n + 1))
    (hp : p.Prime) (hs : p ≤ (Nat.digits p n).sum) : p ∣ n + 1 := by
  obtain ⟨j, hj, hjn, ⟨t, ht⟩, hj2, hnd⟩ :=
    take_digits hp (n := n) (d := p - 1) (by have := hp.one_lt; omega) (by have := hp.one_lt; omega)
  have hdj : p - 1 ∣ j := by rw [ht]; exact dvd_add (dvd_refl _) (dvd_mul_right _ _)
  have hd := bernoulli_dvd_of_taken hp hj hdj (fun e => hj2 e (by omega))
  have hc : (n.choose j : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hjn.le
  have hdm := Rat.mul_den_dvd (n.choose j : ℚ)⁻¹ ((n.choose j : ℚ) * bernoulli j)
  rw [inv_mul_cancel_left₀ hc, Rat.inv_natCast_den_of_pos (Nat.choose_pos hjn.le)] at hdm
  have ht' := (hp.dvd_mul.mp (hd.trans hdm)).resolve_left hnd
  suffices p ∣ den n by
    rw [he] at this
    exact this.trans UniqueFactorizationMonoid.radical_dvd_self
  unfold den
  have hx := Finset.dvd_lcm (f := fun k => ((n.choose k : ℚ) * bernoulli (n - k)).den)
    (Finset.mem_Icc.mpr (show 1 ≤ n - j ∧ n - j ≤ n by omega))
  rw [Nat.sub_sub_self hjn.le, Nat.choose_symm hjn.le] at hx
  exact ht'.trans hx

-- 只保留 Bernoulli 数模整数的部分。乘以整数后，分母仍与原来相同。
private def frac (m : ℕ) : ℚ :=
  if m = 1 then -1 / 2
  else if m % 2 = 0 then
    -(∑ p ∈ Finset.range (m + 2) with p.Prime ∧ (p - 1) ∣ m, (1 : ℚ) / p)
  else 0

private theorem frac_repr (m : ℕ) : ∃ z : ℤ, bernoulli m = frac m + z := by
  by_cases ho : m = 1
  · subst m
    exact ⟨0, by simp [frac, bernoulli_one]⟩
  unfold frac
  rw [ite_eq_right ho]
  by_cases he : m % 2 = 0
  · rw [ite_eq_left he]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero he
    subst m
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    exact ⟨z, by rw [hz, add_comm _ (bernoulli _ + _), add_assoc, add_neg_cancel, add_zero]⟩
  · rw [ite_eq_right he, bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr (by omega)) (by omega)]
    exact ⟨0, by simp⟩

private def eval_den (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm fun k =>
    (((n.factorial / (k.factorial * (n-k).factorial) : ℕ) : ℚ) * frac (n - k)).den

private theorem den_evaluates (n : ℕ) : den n = eval_den n := by
  unfold den eval_den
  refine Finset.lcm_congr rfl ?_
  intro k hk
  obtain ⟨z, hz⟩ := frac_repr (n-k)
  have he (c : ℕ) : (c : ℚ) * (z : ℚ) = ((↑c * z : ℤ) : ℚ) := by simp
  rw [Nat.choose_eq_factorial_div_factorial (Finset.mem_Icc.mp hk).2,
    hz, mul_add, he, Rat.add_intCast_den]

set_option maxHeartbeats 5000000 in
theorem small_exact (n : ℕ) (hn : n ∈ ({1,2,3,4,5,8,9,11,27,29,35,59} : Finset ℕ)) :
    den n = UniqueFactorizationMonoid.radical (n+1) ↔
      n ∈ ({3,5,8,9,11,27,29,35,59} : Finset ℕ) := by
  rw [den_evaluates, Nat.radical_eq_prod_primeFactors]
  have hall : ∀ m ∈ ({1,2,3,4,5,8,9,11,27,29,35,59} : Finset ℕ),
      eval_den m = (∏ p ∈ (m+1).primeFactors, p) ↔
        m ∈ ({3,5,8,9,11,27,29,35,59} : Finset ℕ) := by
    decide +kernel
  exact hall n hn

end Oe195

namespace Oe195

-- 素数对引理取自 Sai Smaran S B 对 Kellner 猜想的论文，以下证明直接消去两个商。
private theorem fSqueeze {n p : ℕ} (hp : p.Prime) (hlt : n.sqrt < p)
    (hs : (Nat.digits p n).sum < p) :
    p * (n / p) ≤ n ∧ n + n / p + 1 ≤ p * (n / p) + p := by
  have hq : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp hlt)
  have hsum : (Nat.digits p n).sum = n % p + n / p := by
    by_cases hn : n = 0
    · subst n
      simp only [Nat.digits_zero, List.sum_nil, Nat.zero_mod, Nat.zero_div, Nat.zero_add]
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.sum_cons]
    by_cases hz : n / p = 0
    · rw [hz, Nat.digits_zero, List.sum_nil]
    rw [Nat.digits_of_lt p _ hz hq, List.sum_singleton]
  have h := Nat.div_add_mod n p
  omega

private theorem fIncompatible {p u n : ℕ}
    (hp : p.Prime) (hr : (p + u + 2).Prime)
    (hx : n.sqrt < p)
    (hedge : (u + 2) * (p + u + 2) ≤ (u + 3) * (n / p) + (u + 2))
    (hs : (Nat.digits p n).sum < p)
    (ht : (Nat.digits (p + u + 2) n).sum < p + u + 2) : False := by
  obtain ⟨h₁, h₂⟩ := fSqueeze hp hx hs
  obtain ⟨h₃, h₄⟩ := fSqueeze hr (by omega) ht
  have hq : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp hx)
  by_cases hz : n / (p + u + 2) + (u + 2) ≤ n / p
  · have hi := Nat.mul_le_mul_right (p + u + 1) hz
    have hj := Nat.mul_le_mul_left u hq.le
    linarith only [hi, hj, hq, h₁, h₄, Nat.zero_le (u*u), Nat.zero_le u]
  · have hi := Nat.mul_le_mul_left (p + u + 2) (show
        n / p + 1 ≤ n / (p + u + 2) + (u + 2) by omega)
    linarith only [hi, hedge, h₂, h₃]

private def fNoDiv (p : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => !(Nat.beq (Nat.mod p (i+2)) 0) && fNoDiv p i

private theorem fNoDiv_ok {p i : ℕ} (h : fNoDiv p i = true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ i+1 → ¬ m ∣ p := by
  induction i with
  | zero => intros; omega
  | succ i ih =>
    rw [fNoDiv, Bool.and_eq_true] at h
    intro m hm hle hd
    by_cases e : m = i+2
    · subst m
      have he : Nat.beq (Nat.mod p (i+2)) 0 = true :=
        Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hd)
      rw [he] at h
      exact Bool.false_ne_true h.1
    exact ih h.2 m hm (by omega) hd

private def fPrime (p : ℕ) : Bool :=
  Nat.ble 2 p && fNoDiv p (p.sqrt - 1)

private theorem fPrime_ok {p : ℕ} (h : fPrime p = true) : p.Prime := by
  rw [fPrime, Bool.and_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨Nat.ble_eq.mp h.1, ?_⟩
  intro m hm hs
  exact fNoDiv_ok h.2 m hm (by omega)

private def fEdge (a p r : ℕ) : Bool :=
  fPrime p && fPrime r && Nat.ble (p+2) r &&
    Nat.ble ((r-p)*r) ((r-p+1)*(a*a/p)+(r-p))

private theorem fEdge_ok {a p r n : ℕ}
    (hd : ∀ l : ℕ, l.Prime → l ≤ (Nat.digits l n).sum → l ∣ n + 1)
    (ha : a ≤ n.sqrt) (hx : n.sqrt < p) (he : fEdge a p r = true) :
    ∃ l : ℕ, p ≤ l ∧ l ≤ r ∧ l.Prime ∧ l ∣ n + 1 := by
  simp only [fEdge, Bool.and_eq_true, Nat.ble_eq] at he
  obtain ⟨⟨⟨hp, hr⟩, hpr⟩, hineq⟩ := he
  by_cases hs : p ≤ (Nat.digits p n).sum
  · exact ⟨p, le_rfl, by omega, fPrime_ok hp, hd p (fPrime_ok hp) hs⟩
  by_cases ht : r ≤ (Nat.digits r n).sum
  · exact ⟨r, by omega, le_rfl, fPrime_ok hr, hd r (fPrime_ok hr) ht⟩
  exfalso
  obtain ⟨u, hu⟩ : ∃ u, r = p + u + 2 := ⟨r - p - 2, by omega⟩
  subst r
  rw [show p + u + 2 - p = u + 2 by omega] at hineq
  have hq := Nat.div_le_div_right (c := p) (Nat.le_sqrt.mp ha)
  exact fIncompatible (fPrime_ok hp) (fPrime_ok hr) hx
    (hineq.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (u+3) hq) _))
    (lt_of_not_ge hs) (lt_of_not_ge ht)

-- 每行四个递增的素数，第一项是本行覆盖的平方根区间的开右端点。
-- 每对都迫使至少一个素数整除 n + 1，两对的素因子之积将大于 n + 1。
private def fSweep : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | a, [] => Nat.ble (2^25) a
  | a, (p, r, s, t) :: rest =>
    fEdge a p r && fEdge a s t && Nat.ble (r+1) s && fSweep p rest

private theorem fSweep_ok {n : ℕ} (hx : n.sqrt < 2^25)
    (hd : ∀ l : ℕ, l.Prime → l ≤ (Nat.digits l n).sum → l ∣ n + 1)
    (rows : List (ℕ × ℕ × ℕ × ℕ)) {a : ℕ} (ha : a ≤ n.sqrt)
    (h : fSweep a rows = true) : False := by
  induction rows generalizing a with
  | nil =>
    rw [fSweep, Nat.ble_eq] at h
    exact (hx.not_ge (h.trans ha))
  | cons row rest ih =>
    rcases row with ⟨p,r,s,t⟩
    rw [fSweep, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨he, hf⟩, hrs⟩, htail⟩ := h
    by_cases hxp : p ≤ n.sqrt
    · exact ih hxp htail
    obtain ⟨l, hl, hlr, hpl, hdl⟩ := fEdge_ok hd ha (by omega) he
    obtain ⟨k, hk, _, hpk, hdk⟩ := fEdge_ok hd ha (by omega) hf
    have hc : l.Coprime k := hpl.coprime_iff_not_dvd.mpr fun hdiv =>
      (show l ≠ k by omega) ((Nat.prime_dvd_prime_iff_eq hpl hpk).mp hdiv)
    have hprod := Nat.le_of_dvd (Nat.succ_pos n) (hc.mul_dvd_of_dvd_of_dvd hdl hdk)
    have hlo : n + 1 ≤ l * l :=
      (Nat.succ_le_succ_sqrt n).trans (Nat.mul_le_mul (by omega) (by omega))
    exact (Nat.mul_lt_mul_of_pos_left (show l < k by omega) hpl.pos).not_ge (hprod.trans hlo)

private def fRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(151,157,179,181),
   (163,167,179,181),
   (191,193,197,199),
   (197,199,227,229),
   (227,229,239,241),
   (239,241,269,271),
   (269,271,281,283),
   (281,283,311,313),
   (283,293,311,313),
   (307,311,313,317),
   (313,317,347,349),
   (331,337,347,349),
   (347,349,353,359),
   (379,383,419,421),
   (431,433,461,463),
   (463,467,521,523),
   (499,503,521,523),
   (569,571,599,601),
   (641,643,659,661),
   (661,673,677,683),
   (683,691,809,811),
   (821,823,827,829),
   (883,887,907,911),
   (1049,1051,1061,1063),
   (1229,1231,1277,1279),
   (1481,1483,1487,1489),
   (1721,1723,1787,1789),
   (2081,2083,2087,2089),
   (2339,2341,2381,2383),
   (2789,2791,2801,2803),
   (3371,3373,3389,3391),
   (4091,4093,4127,4129),
   (4967,4969,5009,5011),
   (5867,5869,5879,5881),
   (6959,6961,7127,7129),
   (8387,8389,8429,8431),
   (10139,10141,10271,10273),
   (12251,12253,12377,12379),
   (14627,14629,14867,14869),
   (17837,17839,17909,17911),
   (21737,21739,21839,21841),
   (26249,26251,26261,26263),
   (32117,32119,32141,32143),
   (39227,39229,39239,39241),
   (47777,47779,47807,47809),
   (58439,58441,58451,58453),
   (71471,71473,71549,71551),
   (87251,87253,87509,87511),
   (106781,106783,106859,106861),
   (130631,130633,130649,130651),
   (159869,159871,159977,159979),
   (195731,195733,195737,195739),
   (239429,239431,239711,239713),
   (293147,293149,293177,293179),
   (358901,358903,358907,358909),
   (439007,439009,439427,439429),
   (536999,537001,537401,537403),
   (657581,657583,657659,657661),
   (805109,805111,805331,805333),
   (985979,985981,985991,985993),
   (1207307,1207309,1207439,1207441),
   (1478207,1478209,1478591,1478593),
   (1810241,1810243,1810421,1810423),
   (2216759,2216761,2216999,2217001),
   (2714627,2714629,2714729,2714731),
   (3324611,3324613,3324701,3324703),
   (4071701,4071703,4071761,4071763),
   (4986677,4986679,4986767,4986769),
   (6107291,6107293,6107327,6107329),
   (7479629,7479631,7479839,7479841),
   (9160241,9160243,9160379,9160381),
   (11218661,11218663,11218811,11218813),
   (13739447,13739449,13739681,13739683),
   (16825871,16825873,16826681,16826683),
   (20606879,20606881,20606897,20606899),
   (25238009,25238011,25238039,25238041),
   (30909887,30909889,30910037,30910039),
   (37855877,37855879,37856471,37856473)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem fRows_ok : fSweep 147 fRows = true := by decide +kernel

-- 只需数位和的下界。分段计算九个素数的低位，筛至十二个候选值。
private def fSum (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, n => Nat.mod n p + fSum p i (Nat.div n p)

private theorem fSum_le {p : ℕ} (hp : p.Prime) (i n : ℕ) :
    fSum p i n ≤ (Nat.digits p n).sum := by
  induction i generalizing n with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [fSum]
    refine (Nat.add_le_add_left (ih _) _).trans ?_
    by_cases e : n = 0
    · subst n
      change 0 % p + (Nat.digits p (0 / p)).sum ≤ _
      rw [Nat.zero_mod, Nat.zero_div, Nat.zero_add]
    rw [Nat.digits_eq_cons_digits_div hp.one_lt e, List.sum_cons]
    exact le_rfl

private def fHit (p i n : ℕ) : Bool :=
  !(Nat.beq (Nat.mod (n+1) p) 0) && Nat.ble p (fSum p i n)

private def fSieve (n : ℕ) : Bool :=
  fHit 2 15 n || fHit 3 10 n || fHit 5 7 n || fHit 7 6 n ||
  fHit 11 5 n || fHit 13 4 n || fHit 17 4 n || fHit 19 4 n || fHit 23 4 n ||
  decide (n ∈ ({1,2,3,4,5,8,9,11,27,29,35,59} : Finset ℕ))

private theorem fSieve_ok {n : ℕ}
    (hd : ∀ p : ℕ, p.Prime → p ≤ (Nat.digits p n).sum → p ∣ n + 1)
    (h : fSieve n = true) :
    n ∈ ({1,2,3,4,5,8,9,11,27,29,35,59} : Finset ℕ) := by
  have noHit (p i : ℕ) (hp : p.Prime) (hh : fHit p i n = true) : False := by
    rw [fHit, Bool.and_eq_true, Nat.ble_eq] at hh
    have he : Nat.beq (Nat.mod (n+1) p) 0 = true :=
      Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp (hd p hp (hh.2.trans (fSum_le hp i n))))
    rw [he] at hh
    exact Bool.false_ne_true hh.1
  simp only [fSieve, Bool.or_eq_true, or_assoc, decide_eq_true_eq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h
  all_goals first | exact h | exact (noHit _ _ (by decide) h).elim

private def fRange (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => f (a+i) && fRange f a i

private theorem fRange_ok {f : ℕ → Bool} {a i n : ℕ} (h : fRange f a i = true)
    (ha : a ≤ n) (hi : n < a+i) : f n = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [fRange, Bool.and_eq_true] at h
    by_cases e : n = a+i
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem fSmall : fRange (fun k => fRange fSieve (1+k*256) 256) 0 85 = true := by
  decide +kernel

theorem finite (n : ℕ) (hn : 1 ≤ n) (hx : Nat.sqrt n < 2^25)
    (hd : ∀ p : ℕ, p.Prime → p ≤ (Nat.digits p n).sum → p ∣ n + 1) :
    n ∈ ({1,2,3,4,5,8,9,11,27,29,35,59} : Finset ℕ) := by
  by_cases h : 147 ≤ n.sqrt
  · exact (fSweep_ok hx hd fRows h fRows_ok).elim
  have hn' := Nat.sqrt_lt.mp (lt_of_not_ge h)
  have hc := fRange_ok (n := (n-1)/256) fSmall (Nat.zero_le _) (by omega)
  exact fSieve_ok hd (fRange_ok hc (by omega) (by omega))

end Oe195

namespace Oe195

private theorem upper_aux {p r a b z : ℕ} (hpr : p + 2 ≤ r) (hb : b + 2 ≤ p)
    (hmod : z + b < r) (hlo : a * p ≤ z + r * b) : p + a < r + b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpr
  by_contra! h
  have hq := Nat.mul_le_mul_right p (show d + 2 + b ≤ a by omega)
  nlinarith only [hq, hmod, hlo, Nat.mul_le_mul_left (d + 1) hb, Nat.zero_le d]

-- 对 x = floor(sqrt n) 右侧不整除 n + 1 的素数，p + floor(n / p) 严格递增。
private theorem upper_step {n x p r : ℕ} (hx : x = Nat.sqrt n) (hx2 : 2 ≤ x)
    (hd : ∀ q : ℕ, q.Prime → q ≤ (Nat.digits q n).sum → q ∣ n + 1)
    (hp : p.Prime) (hr : r.Prime) (hxp : x < p) (hpr : p < r)
    (hnd : ¬r ∣ n + 1) : p + n / p < r + n / r := by
  have hgap : p + 2 ≤ r := by
    rcases hp.eq_two_or_odd with h|h <;> rcases hr.eq_two_or_odd with g|g <;> omega
  have hxlo := (Nat.eq_sqrt.mp hx).1
  have hxhi : n ≤ x * x + x + x := hx.symm ▸ Nat.sqrt_le_add n
  have hv : n / r < x := by
    apply (Nat.div_lt_iff_lt_mul hr.pos).2
    nlinarith only [hxhi, Nat.mul_le_mul_left x (show x + 3 ≤ r by omega), hx2]
  have hsum : (Nat.digits r n).sum < r := lt_of_not_ge (fun h => hnd (hd r hr h))
  have hpos : 0 < n := by nlinarith
  have hsumq : (Nat.digits r (n / r)).sum = n / r := by
    by_cases hz : n / r = 0
    · rw [hz, Nat.digits_zero, List.sum_nil]
    · rw [Nat.digits_of_lt r _ hz (by omega), List.sum_singleton]
  rw [Nat.digits_of_two_le_of_pos hr.two_le hpos, List.sum_cons, hsumq] at hsum
  apply upper_aux hgap (by omega) hsum
  rw [Nat.mod_add_div]
  exact Nat.div_mul_le_self _ _

private theorem upper_values {n x p : ℕ} (hx : x = Nat.sqrt n) (hx2 : 2 ≤ x)
    (hxp : x < p) {H : ℝ} (hpy : (p : ℝ) ≤ x + H) :
    2 * x ≤ p + n / p ∧ p + n / p - 2 * x ≤ ⌊H ^ 2 / x + 2⌋₊ := by
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hp0 : 0 < p := by omega
  have hxp' : (x : ℝ) ≤ p := by exact_mod_cast hxp.le
  have hn1 : (x : ℝ) * x ≤ n := by exact_mod_cast (Nat.eq_sqrt.mp hx).1
  have hn2 : (n : ℝ) ≤ x * (x : ℝ) + x + x := by
    exact_mod_cast (show n ≤ x * x + x + x from hx.symm ▸ Nat.sqrt_le_add n)
  have hlo : 2 * x ≤ p + n / p := by
    by_contra! h
    have hc : (p : ℝ) + (↑(n / p) : ℝ) + 1 ≤ 2 * x := by
      exact_mod_cast (show p + n / p + 1 ≤ 2 * x from h)
    have ht : (n : ℝ) < ((↑(n / p) : ℝ) + 1) * p := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self (n / p))
    nlinarith only [hn1, ht, sq_nonneg ((p : ℝ) - x),
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg p)]
  refine ⟨hlo, Nat.le_floor ?_⟩
  have hmn : (↑(n / p) : ℝ) * p ≤ n := by exact_mod_cast Nat.div_mul_le_self n p
  have hmul := mul_le_mul_of_nonneg_left hxp'
    (Nat.cast_nonneg (α := ℝ) (p + n / p - 2 * x))
  rw [Nat.cast_sub hlo, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hmul ⊢
  rw [← sub_le_iff_le_add, le_div_iff₀ hx0]
  have hsq : ((p : ℝ) - x) ^ 2 ≤ H ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hxp') (by linarith only [hpy]) 2
  nlinarith only [hmn, hn2, hmul, hsq]

-- 上述整数值落在长度不超过 H² / x + 2 的区间内，另有至多一个素数整除 n + 1。
theorem count_upper (n x : ℕ) (hx : x = Nat.sqrt n) (hx2 : 2 ≤ x)
    (hd : ∀ p : ℕ, p.Prime → p ≤ (Nat.digits p n).sum → p ∣ n + 1)
    (H : ℝ) (hH : 0 ≤ H) :
    (Nat.primeCounting ⌊(x : ℝ) + H⌋₊ : ℝ) - (Nat.primeCounting x : ℝ) ≤ H ^ 2 / x + 4 := by
  let y := ⌊(x : ℝ) + H⌋₊
  let P := Nat.primesLE y \ Nat.primesLE x
  let D := P.filter fun p => p ∣ n + 1
  let G := P.filter fun p => ¬p ∣ n + 1
  let B := ⌊H ^ 2 / x + 2⌋₊
  have hxy : x ≤ y := Nat.le_floor (by linarith)
  have hspec : ∀ p ∈ P, x < p ∧ p.Prime ∧ (p : ℝ) ≤ x + H := by
    intro p h
    rcases Finset.mem_sdiff.mp h with ⟨hy, hnx⟩
    rcases Nat.mem_primesLE.mp hy with ⟨hpy, hp⟩
    have hxp : x < p := lt_of_not_ge fun h => hnx (Nat.mem_primesLE.mpr ⟨h, hp⟩)
    exact ⟨hxp, hp, (Nat.cast_le.mpr hpy).trans (Nat.floor_le (by positivity))⟩
  have hD : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp r hr
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpd⟩
    rcases Finset.mem_filter.mp hr with ⟨hrP, hrd⟩
    rcases hspec p hpP with ⟨hxp, hpp, -⟩
    rcases hspec r hrP with ⟨hxr, hrp, -⟩
    by_contra hne
    have hdv := ((Nat.coprime_primes hpp hrp).mpr hne).mul_dvd_of_dvd_of_dvd hpd hrd
    have hu := Nat.le_of_dvd (Nat.succ_pos n) hdv
    have hlt : (x + 1) * (x + 1) < p * r := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact Nat.mul_lt_mul_of_le_of_lt hxp (by omega) (by omega)
      · rw [mul_comm p r]
        exact Nat.mul_lt_mul_of_le_of_lt hxr (by omega) (by omega)
    exact (not_lt_of_ge (Nat.succ_le_of_lt (Nat.eq_sqrt.mp hx).2)) (hlt.trans_le hu)
  have hG : G.card ≤ B + 1 := by
    rw [← Finset.card_range (B + 1)]
    apply Finset.card_le_card_of_injOn (fun p => p + n / p - 2 * x)
    · intro p hp
      rcases hspec p (Finset.mem_filter.mp hp).1 with ⟨hxp, -, hpy⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (upper_values hx hx2 hxp hpy).2)
    · intro p hp r hr he
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpd⟩
      rcases Finset.mem_filter.mp hr with ⟨hrP, hrd⟩
      rcases hspec p hpP with ⟨hxp, hpp, hpy⟩
      rcases hspec r hrP with ⟨hxr, hrp, hry⟩
      have h1 := (upper_values hx hx2 hxp hpy).1
      have h2 := (upper_values hx hx2 hxr hry).1
      change p + n / p - 2 * x = r + n / r - 2 * x at he
      rcases lt_trichotomy p r with h|h|h
      · have := upper_step hx hx2 hd hpp hrp hxp h hrd
        omega
      · exact h
      · have := upper_step hx hx2 hd hrp hpp hxr h hpd
        omega
  have hadd : D.card + G.card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P) (fun p => p ∣ n + 1)
  have hP : P.card = Nat.primeCounting y - Nat.primeCounting x := by
    unfold P
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hxy),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hc : Nat.primeCounting y ≤ Nat.primeCounting x + B + 2 := by omega
  have hc' : (Nat.primeCounting y : ℝ) ≤ Nat.primeCounting x + (B : ℝ) + 2 :=
    by exact_mod_cast hc
  have hb : (B : ℝ) ≤ H ^ 2 / x + 2 := Nat.floor_le (by positivity)
  change (Nat.primeCounting y : ℝ) - (Nat.primeCounting x : ℝ) ≤ _
  linarith only [hc', hb]

end Oe195

namespace Oe195

theorem psi_interval (x : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    Chebyshev.theta ((x : ℝ) + H) - Chebyshev.theta x ≤
      ((Nat.primeCounting ⌊(x : ℝ) + H⌋₊ : ℝ) - (Nat.primeCounting x : ℝ)) *
        Real.log ((x : ℝ) + H) := by
  have hxy : x ≤ ⌊(x : ℝ) + H⌋₊ := Nat.le_floor (le_add_of_nonneg_right hH)
  have hsub := Nat.primesLE_mono hxy
  rw [Chebyshev.theta_eq_sum_primesLE ((x : ℝ) + H),
    Chebyshev.theta_eq_sum_primesLE_log x, ← Finset.sum_sdiff_eq_sub hsub]
  refine (Finset.sum_le_card_nsmul _ _ (Real.log ((x : ℝ) + H)) ?_).trans_eq ?_
  · intro p hp
    obtain ⟨hpy, hpp⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact Real.log_le_log (Nat.cast_pos.mpr hpp.pos)
      ((Nat.cast_le.mpr hpy).trans (Nat.floor_le (add_nonneg (Nat.cast_nonneg x) hH)))
  · rw [nsmul_eq_mul, Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      Nat.cast_sub (Nat.monotone_primeCounting hxy)]

end Oe195

namespace Oe195

open Real

set_option maxHeartbeats 600000 in
private theorem log_window {x : ℝ} (hx : (2:ℝ)^25 ≤ x) :
    17 ≤ log x ∧ (log x)^3 ≤ (21/20) * √x ∧ (log x)^2 ≤ x/1000 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hbase : 17 < log ((2:ℝ)^25) ∧ log ((2:ℝ)^25) < 18 := by
    rw [Real.log_pow]
    norm_num
    constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hl := hbase.1.le.trans (Real.log_le_log (by norm_num) hx)
  have hl0 : 0 ≤ log x := by linarith only [hl]
  have hratio : 1 ≤ x / (2:ℝ)^25 := (one_le_div (by norm_num)).2 hx
  let u := (x / (2:ℝ)^25) ^ (1/6 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hratio (by norm_num)
  have hlu : log u = (1/6 : ℝ) * (log x - log ((2:ℝ)^25)) := by
    unfold u
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity)]
  have hlog : log x ≤ 18 * u := by
    have hu0 : 0 < u := by linarith only [hu]
    rw [show (1/6 : ℝ) * (log x - log ((2:ℝ)^25)) = (log x - log ((2:ℝ)^25))/6 by ring] at hlu
    have hd := Real.log_le_sub_one_of_pos hu0
    rw [hlu, div_le_iff₀ (by norm_num)] at hd
    exact (sub_le_iff_le_add.mp hd).trans (by linarith only [hbase.2, hu])
  have hu3 : u^3 = √x / √((2:ℝ)^25) := by
    unfold u
    rw [← Real.rpow_mul_natCast (by positivity), show (1/6 : ℝ) * ((3:ℕ) : ℝ) = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_div hx0.le]
  have h5700 : 5700 ≤ √((2:ℝ)^25) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h3 : (log x)^3 ≤ (21/20) * √x := by
    calc
      _ ≤ (18 * u)^3 := pow_le_pow_left₀ hl0 hlog 3
      _ = 18^3 * (√x / √((2:ℝ)^25)) := by rw [mul_pow, hu3]
      _ ≤ 18^3 * (√x / 5700) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) h5700)
          (by norm_num)
      _ ≤ _ := by linarith only [Real.sqrt_nonneg x]
  refine ⟨hl, h3, ?_⟩
  have hr := h5700.trans (Real.sqrt_le_sqrt hx)
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (log x)), h3,
    mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg x), Real.sq_sqrt hx0.le,
    Real.sqrt_nonneg x]

-- 取 H = x / (2 log x)。两端的 Schoenfeld 误差与素数幂修正之和小于剩余的间隔。
set_option maxHeartbeats 800000 in
private theorem count_separation {x H : ℝ} (hx : (2:ℝ)^25 ≤ x)
    (hH : H = x / (2 * log x)) :
    (H^2 / x + 4) * log (x+H) < H - 2 * √(x+H) * log (x+H) -
      (√(x+H) * log (x+H)^2 + √x * log x^2) / (8 * Real.pi) := by
  obtain ⟨hl, hc, hs⟩ := log_window hx
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hl0 : 0 < log x := by linarith only [hl]
  have hH0 : 0 < H := hH.symm ▸ div_pos hx0 (by positivity)
  have he : H * (2 * log x) = x := (eq_div_iff (by positivity)).mp hH
  have hlen : x + H ≤ (29 / 28) * x := by
    linarith only [he, hH0, mul_le_mul_of_nonneg_left hl hH0.le]
  have hsr : √(x+H) ≤ (1.02:ℝ) * √x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx0.le]
    linarith only [hlen, hx0]
  have hly : 0 < log (x+H) :=
    Real.log_pos (by linarith only [hx, hH0])
  have hly' : log (x+H) ≤ (1.01:ℝ) * log x := by
    have h := Real.log_le_log (by positivity) hlen
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    linarith only [h, hl, Real.log_le_sub_one_of_pos (show (0:ℝ) < 29/28 by norm_num)]
  have hup : H^2 / x * (log x)^2 = x/4 := by
    rw [div_mul_eq_mul_div, div_eq_iff hx0.ne']
    linarith only [congrArg (fun z : ℝ => z^2) he]
  have hb : (H^2 / x + 4) * log (x+H) * log x ≤ 26/100*x := by
    have h := mul_le_mul_of_nonneg_left hly' (show 0 ≤ H^2 / x + 4 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h hl0.le, hs, hup, hx0]
  have hpp : 2 * √(x+H) * log (x+H) * log x ≤ 13/100*x := by
    have h₁ := mul_le_mul hsr hly' hly.le (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hl0.le
    have h₃ : (log x)^2 ≤ √x/16 := by
      linarith only [hc, mul_le_mul_of_nonneg_right hl (sq_nonneg (log x)), Real.sqrt_nonneg x]
    linarith only [h₂, mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg x), Real.sq_sqrt hx0.le, hx0]
  have herr : (√(x+H) * log (x+H)^2 + √x * log x^2) / (8 * Real.pi) * log x
      ≤ 1/10*x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h₁ := mul_le_mul hsr (pow_le_pow_left₀ hly.le hly' 2) (sq_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hl0.le
    have h₃ := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg x)
    linarith only [h₂, h₃, Real.sq_sqrt hx0.le, hx0,
      mul_lt_mul_of_pos_right Real.pi_gt_three hx0]
  apply lt_of_mul_lt_mul_right _ hl0.le
  rw [sub_mul, sub_mul]
  linarith only [hb, herr, hpp, he, hx0]

set_option maxHeartbeats 700000 in
theorem count_lower
    (hψ : ∀ z : ℝ, (73.2:ℝ) ≤ z →
      |Chebyshev.psi z - z| ≤ √z * log z ^ 2 / (8 * Real.pi))
    (x : ℕ) (hx : 2^25 ≤ x) :
    ∃ H : ℝ, 0 ≤ H ∧ H^2 / x + 4 <
      (Nat.primeCounting ⌊(x : ℝ) + H⌋₊ : ℝ) - (Nat.primeCounting x : ℝ) := by
  have hx' : (2:ℝ)^25 ≤ x := by exact_mod_cast hx
  have hx73 : (73.2:ℝ) ≤ x := by linarith only [hx']
  have hlog := Real.log_pos (show (1:ℝ) < x by linarith only [hx73])
  let H : ℝ := (x:ℝ) / (2 * log x)
  have hH : 0 ≤ H := by unfold H; positivity
  have hy : 1 < (x:ℝ) + H := by linarith only [hx73,hH]
  refine ⟨H,hH,lt_of_mul_lt_mul_right ?_ (Real.log_pos hy).le⟩
  refine (count_separation hx' (H := H) rfl).trans_le
    (le_trans ?_ (psi_interval x H hH))
  have ha := (abs_le.mp (hψ x hx73)).2
  have hb := (abs_le.mp (hψ (x+H) (by linarith only [hx73,hH]))).1
  rw [add_div]
  linarith only [ha, hb, Chebyshev.theta_le_psi x, Chebyshev.psi_sub_theta_le hy.le]

end Oe195

namespace Oe195

open Real

theorem characterize
    (hψ : ∀ z : ℝ, (73.2:ℝ) ≤ z →
      |Chebyshev.psi z - z| ≤ √z * log z ^ 2 / (8 * Real.pi))
    (n : ℕ) :
    (1 ≤ n ∧ den (n - 1 + 1) = UniqueFactorizationMonoid.radical (n + 1)) ↔
      n ∈ ({3,5,8,9,11,27,29,35,59} : Finset ℕ) := by
  constructor
  · rintro ⟨hn, he⟩
    rw [Nat.sub_add_cancel hn] at he
    have hd : ∀ p : ℕ, p.Prime → p ≤ (Nat.digits p n).sum → p ∣ n + 1 :=
      fun _ hp hs => obstruction he hp hs
    rcases lt_or_ge n.sqrt (2^25) with h | h
    · exact (small_exact n (finite n hn h hd)).mp he
    obtain ⟨H,hH,hM⟩ := count_lower hψ n.sqrt h
    exact (not_lt_of_ge (count_upper n n.sqrt rfl (by omega) hd H hH) hM).elim
  · intro h
    have hsmall : 1 ≤ n ∧ n ∈ ({1,2,3,4,5,8,9,11,27,29,35,59} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    rw [Nat.sub_add_cancel hsmall.1]
    exact ⟨hsmall.1, (small_exact n hsmall.2).mpr h⟩

end Oe195

theorem Conjectures.Oeis.A195441 : (open scoped Classical in
letI := Classical.propDecidable;
let a (n : ℕ) : ℕ := let N := n + 1
(Finset.Icc 1 N).lcm fun k => (((N.choose k : ℚ) * bernoulli (N - k)).den)
{n : ℕ | 1 ≤ n ∧ a (n - 1) = UniqueFactorizationMonoid.radical (n + 1)} =
    ({3, 5, 8, 9, 11, 27, 29, 35, 59} : Finset ℕ)) := by
  have hζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs h1
    rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1)]
    exact LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr h1)
  have hψ : ∀ z : ℝ, (73.2:ℝ) ≤ z →
      |Chebyshev.psi z - z| ≤ Real.sqrt z * Real.log z ^ 2 / (8 * Real.pi) := by
    intro z hz
    have he : Finset.Ioc 0 ⌊z⌋₊ = Finset.Icc 1 ⌊z⌋₊ := by
      ext i
      rw [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [Chebyshev.psi, he]
    exact Conjectures.Goldbach.RhSchoenfeldPsi hζ z hz
  apply Set.ext
  intro n
  rw [Set.mem_ofPred_eq, Finset.mem_coe]
  have hn := Oe195.characterize hψ n
  unfold Oe195.den at hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  exact hn
