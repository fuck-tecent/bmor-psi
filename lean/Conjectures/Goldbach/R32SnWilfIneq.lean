import Mathlib

open Finset

private def sg (p : ℕ) := AddSubmonoid.closure {q : ℕ | q.Prime ∧ p ≤ q}
private noncomputable def frob (p : ℕ) := sSup {x : ℕ | x ∉ sg p}
private def irre (p x : ℕ) := x ∈ sg p ∧ x ≠ 0 ∧
  ¬ ∃ a b : ℕ, a ∈ sg p ∧ b ∈ sg p ∧ a ≠ 0 ∧ b ≠ 0 ∧ a+b=x
private noncomputable def embN (p f : ℕ) := by
  classical exact ((range (f+p+1)).filter (irre p)).card
private noncomputable def goodN (p f : ℕ) := by
  classical exact ((range (f+1)).filter (fun x => x ∈ sg p)).card
private def primesWin (p : ℕ) := (Icc p (3*p-6)).filter Nat.Prime

private lemma gen_mem {p q : ℕ} (hq : q.Prime) (h : p ≤ q) : q ∈ sg p :=
  AddSubmonoid.subset_closure ⟨hq,h⟩

private lemma gaps_bdd {p : ℕ} (hp : p.Prime) : BddAbove {x : ℕ | x ∉ sg p} := by
  obtain ⟨q,hqbig,hq⟩ := Nat.exists_infinite_primes (p+1)
  have hc := (Nat.coprime_primes hp hq).mpr (by omega)
  have hf := frobeniusNumber_pair hc hp.one_lt hq.one_lt
  have incl : AddSubmonoid.closure ({p,q} : Set ℕ) ≤ sg p := by
    apply AddSubmonoid.closure_mono
    intro a ha
    rcases Set.mem_insert_iff.mp ha with ha | ha
    · subst a; exact ⟨hp,le_rfl⟩
    · have ha := Set.mem_singleton_iff.mp ha
      subst a; exact ⟨hq,by omega⟩
  exact ⟨_, fun x hx => hf.2 (fun h => hx (incl h))⟩

private lemma structural {p x : ℕ} (hx : x ∈ sg p) :
    x=0 ∨ (p ≤ x ∧ (x.Prime ∨ 2*p ≤ x) ∧
      (x.Prime ∨ Even x ∨ 3*p ≤ x ∨ p ≤ 2)) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem a ha => exact Or.inr ⟨ha.2,Or.inl ha.1,Or.inl ha.1⟩
  | zero => simp
  | add a b _ _ ih jh =>
    rcases ih with rfl | ⟨ha,ha',_⟩
    · simpa using jh
    rcases jh with rfl | ⟨hb,hb',_⟩
    · simp_all
    refine Or.inr ⟨by omega,Or.inr (by omega),?_⟩
    by_cases h2 : p ≤ 2
    · tauto
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> try omega
    exact Or.inr (Or.inl ((ha'.odd_of_ne_two (by omega)).add_odd (hb'.odd_of_ne_two (by omega))))

private lemma prime_atom {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : p ≤ q)
    (hr : q < 2*p ∨ (2 < p ∧ q < 3*p)) : irre p q := by
  refine ⟨gen_mem hq hl,hq.ne_zero,?_⟩
  rintro ⟨a,b,ha,hb,ha0,hb0,rfl⟩
  obtain ⟨hal,ha',_⟩ := (structural ha).resolve_left ha0
  obtain ⟨hbl,hb',_⟩ := (structural hb).resolve_left hb0
  rcases hr with hr | ⟨h2,hr⟩
  · omega
  have hpa := ha'.resolve_right (by omega)
  have hpb := hb'.resolve_right (by omega)
  have h := (hpa.odd_of_ne_two (by omega)).add_odd (hpb.odd_of_ne_two (by omega))
  obtain ⟨u,hu⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := h
  omega

private lemma frob_ge {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : 3*p-6 ≤ frob p := by
  apply le_csSup (gaps_bdd hp)
  intro hx
  have hd : 3 ∣ 3*p-6 := ⟨p-2,by omega⟩
  have ho := hp.odd_of_ne_two (by omega)
  rcases structural hx with hh | ⟨_,_,h | h | h | h⟩
  · omega
  · have := (Nat.dvd_prime h).mp hd; omega
  · obtain ⟨i,hi⟩ := ho
    obtain ⟨j,hj⟩ := h
    omega
  · omega
  · omega
private lemma enough_primes (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : 5*p ≤ (primesWin p).card^2) :
    frob p+1 ≤ embN p (frob p) * goodN p (frob p) := by
  classical
  let f := frob p
  let m := 3*p-6
  let j := (f-m)/(2*p)
  have hm : m ≤ f := frob_ge hp hp5
  have hj : j*(2*p) ≤ f-m := Nat.div_mul_le_self _ _
  have hj' : f-m < (j+1)*(2*p) := by
    simpa [j,Nat.mul_comm] using (Nat.lt_mul_div_succ (f-m) (by omega : 0 < 2*p))
  have he : (primesWin p).card ≤ embN p f := by
    apply card_le_card
    intro q hq
    obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
    obtain ⟨hl,hr⟩ := mem_Icc.mp hq1
    exact mem_filter.mpr ⟨mem_range.mpr (by change m ≤ f at hm; dsimp [m] at hm; omega),
      prime_atom hp hq2 hl (Or.inr ⟨by omega,by omega⟩)⟩
  have hg : (primesWin p).card * (j+1) ≤ goodN p f := by
    let d := primesWin p ×ˢ range (j+1)
    let val (x : ℕ × ℕ) := x.1 + x.2*(2*p)
    have incl : Set.MapsTo val (d : Set (ℕ × ℕ))
        (((range (f+1)).filter (fun x => x ∈ sg p)) : Set ℕ) := by
      rintro ⟨q,i⟩ h
      obtain ⟨hq,hi⟩ := mem_product.mp h
      obtain ⟨hqr,hqp⟩ := mem_filter.mp hq
      obtain ⟨hql,hqu⟩ := mem_Icc.mp hqr
      have hij : i ≤ j := by have := mem_range.mp hi; omega
      have him := Nat.mul_le_mul_right (2*p) hij
      change q ≤ m at hqu
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by change q + i*(2*p) < f+1; omega),
        (sg p).add_mem (gen_mem hqp hql) (by
          simpa [nsmul_eq_mul,two_mul] using (sg p).nsmul_mem ((sg p).add_mem (gen_mem hp le_rfl) (gen_mem hp le_rfl)) i)⟩
    have inj : Set.InjOn val (d : Set (ℕ × ℕ)) := by
      rintro ⟨q,i⟩ hqi ⟨r,k⟩ hrk heq
      obtain ⟨hq,_⟩ := mem_product.mp hqi
      obtain ⟨hr,_⟩ := mem_product.mp hrk
      obtain ⟨hql,hqu⟩ := mem_Icc.mp (mem_filter.mp hq).1
      obtain ⟨hrl,hru⟩ := mem_Icc.mp (mem_filter.mp hr).1
      change q+i*(2*p)=r+k*(2*p) at heq
      have hi : i=k := by
        rcases lt_trichotomy i k with h|h|h
        · have hh := Nat.mul_le_mul_right (2*p) (show i+1 ≤ k by omega)
          rw [Nat.add_mul,one_mul] at hh
          omega
        · exact h
        · have hh := Nat.mul_le_mul_right (2*p) (show k+1 ≤ i by omega)
          rw [Nat.add_mul,one_mul] at hh
          omega
      subst k
      have : q=r := by omega
      simp [this]
    have h := card_le_card_of_injOn val incl inj
    simpa [d,goodN] using h
  have hmul := Nat.mul_le_mul he hg
  have hbudget := Nat.mul_le_mul_right (j+1) hc
  change f+1 ≤ embN p f * goodN p f
  refine le_trans ?_ hmul
  dsimp [m] at hm hj'
  rw [Nat.add_mul] at hj'
  have hz : f+1 ≤ 5*p + j*(2*p) := by omega
  calc
    f+1 ≤ 5*p + j*(2*p) := hz
    _ ≤ 5*p*(j+1) := by nlinarith [Nat.zero_le (p*j)]
    _ ≤ _ := hbudget
    _ = _ := by ring
private lemma log_bound {x : ℝ} (hx : 65536 ≤ x) : Real.log (4*x) ≤ Real.sqrt x / 16 := by
  have hb : Real.exp 2 ≤ (262144:ℝ) := by
    apply (Real.le_log_iff_exp_le (by norm_num)).1
    rw [show (262144:ℝ) = 2^18 by norm_num, Real.log_pow]
    norm_num1
    linarith [Real.log_two_gt_d9]
  have hc : 262144 ≤ 4*x := by linarith
  have h := Real.log_div_sqrt_antitoneOn (show Real.exp 2 ≤ (262144:ℝ) from hb)
    (show Real.exp 2 ≤ 4*x from hb.trans hc) hc
  change Real.log (4*x) / Real.sqrt (4*x) ≤ Real.log 262144 / Real.sqrt 262144 at h
  rw [show Real.sqrt (262144:ℝ) = 512 by norm_num, show (262144:ℝ) = 2^18 by norm_num, Real.log_pow,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt (4:ℝ) = 2 by norm_num] at h
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have h' : Real.log (4*x)/(2*Real.sqrt x) ≤ 1/32 := h.trans (by linarith [Real.log_two_lt_d9])
  have := (div_le_iff₀ (by positivity)).mp h'
  linarith

private lemma big_primes (p : ℕ) (hp : 65536 ≤ p) : 5*p ≤ (primesWin p).card^2 := by
  let m := 3*p-6
  have hm : m + 6 = 3*p := by dsimp [m]; omega
  have hmr : (m:ℝ)+6=3*(p:ℝ) := by exact_mod_cast hm
  have hpr : 65536 ≤ (p:ℝ) := by exact_mod_cast hp
  have hs := log_bound hpr
  have h1 := Chebyshev.theta_ge m
  have h2 := Chebyshev.theta_le_log4_mul_x (x := (p:ℝ)) (by positivity)
  rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow] at h2
  norm_num1 at h2
  have hsplit : Chebyshev.theta m ≤ Chebyshev.theta p + (primesWin p).card*Real.log m := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
    have hsub : Nat.primesLE m ⊆ Nat.primesLE p ∪ primesWin p := by
      intro q hq
      obtain ⟨hq',hq''⟩ := Nat.mem_primesLE.mp hq
      by_cases hqp : q ≤ p
      · exact mem_union_left _ (Nat.mem_primesLE.mpr (by aesop))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by assumption⟩)
    calc
      _ ≤ ∑ q ∈ Nat.primesLE p ∪ primesWin p, Real.log q := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro q hq _
        have hq' : q.Prime := by
          rcases mem_union.mp hq with h | h
          · have := Nat.mem_primesLE.mp h; tauto
          · exact (mem_filter.mp h).2
        exact Real.log_nonneg (by exact_mod_cast hq'.one_le)
      _ ≤ _ := by
        have hh := Finset.sum_union_inter (s₁ := Nat.primesLE p) (s₂ := primesWin p) (f := fun q : ℕ => Real.log q)
        have hn : 0 ≤ ∑ q ∈ Nat.primesLE p ∩ primesWin p, Real.log q := by
          apply sum_nonneg
          intro q hq
          have hq' : q.Prime := (mem_filter.mp (mem_inter.mp hq).2).2
          exact Real.log_nonneg (by exact_mod_cast hq'.one_le)
        apply le_trans (show (∑ q ∈ Nat.primesLE p ∪ primesWin p, Real.log q) ≤
          (∑ q ∈ Nat.primesLE p, Real.log q) + ∑ q ∈ primesWin p, Real.log q by linarith)
        apply add_le_add_right
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro q hq
        have h := mem_filter.mp hq
        apply Real.log_le_log (by exact_mod_cast h.2.pos)
        exact_mod_cast (mem_Icc.mp h.1).2
  have hmpos : 0 < (m:ℝ) := by linarith
  have hlog : Real.log m ≤ Real.sqrt p/16 := (Real.log_le_log hmpos (by linarith)).trans hs
  have hlog' : Real.log (m+1) ≤ Real.sqrt p/16 := (Real.log_le_log (by positivity) (by linarith)).trans hs
  have hsq := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have hsm := Real.sq_sqrt hmpos.le
  have sn := Real.sqrt_nonneg (p:ℝ)
  have sm := Real.sqrt_nonneg (m:ℝ)
  have hmroot : Real.sqrt m ≤ 2*Real.sqrt p := by nlinarith
  have hcost := mul_le_mul hmroot hlog (Real.log_nonneg (by linarith : 1 ≤ (m:ℝ))) (by positivity)
  have hmain : (p-6:ℝ)* (3/5:ℝ) ≤ (p-6:ℝ)*Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by linarith)
  by_contra! hh
  have hc : ((primesWin p).card:ℝ)^2 < 5*(p:ℝ) := by exact_mod_cast hh
  have hc' : ((primesWin p).card:ℝ) ≤ 3*Real.sqrt p := by nlinarith
  have hlast := mul_le_mul hc' hlog (Real.log_nonneg (by linarith : 1 ≤ (m:ℝ))) (by positivity)
  have hre : Real.sqrt p ≤ (p:ℝ) := by nlinarith [sq_nonneg (Real.sqrt p - 1)]
  have hprod := congrArg (fun z : ℝ => z * Real.log 2) hmr
  change ((m:ℝ)+6)* Real.log 2 = (3*(p:ℝ))*Real.log 2 at hprod
  nlinarith only [h1,h2,hsplit,hlog',hcost,hmain,hlast,hsq,hprod,hre,hpr]
private def primeTrial (q : ℕ) : Bool :=
  decide (2 ≤ q) && ((List.range (q.sqrt+1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ q)))

private lemma primeTrial_sound {q : ℕ} (h : primeTrial q) : q.Prime := by
  simp only [primeTrial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro d hd hle
  exact (h.2 d (List.mem_range.mpr (by omega))).resolve_left (by omega)

private def cert (lo hi : ℕ) (xs : List ℕ) : Bool :=
  decide (5*hi ≤ xs.length^2 ∧ xs.IsChain (· < ·)) &&
    xs.all (fun q => decide (hi ≤ q ∧ q ≤ 3*lo-6) && primeTrial q)

private lemma cert_sound {lo hi p : ℕ} {xs : List ℕ} (hc : cert lo hi xs)
    (hl : lo ≤ p) (hu : p ≤ hi) : 5*p ≤ (primesWin p).card^2 := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have hh : xs.toFinset ⊆ primesWin p := by
    intro q hq
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hc.2 q (List.mem_toFinset.mp hq)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,primeTrial_sound h₃⟩
  have h := card_le_card hh
  rw [List.toFinset_card_of_nodup (List.isChain_iff_pairwise.mp hc.1.2 |>.imp (fun hab => ne_of_lt hab))] at h
  exact (Nat.mul_le_mul_left 5 hu).trans (hc.1.1.trans (Nat.pow_le_pow_left h 2))

private def witnesses0 : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

set_option maxRecDepth 8192 in
private lemma cert_0 : cert 29 29 witnesses0 = true := by decide +kernel

private def witnesses1 : List ℕ := [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

set_option maxRecDepth 8192 in
private lemma cert_1 : cert 30 31 witnesses1 = true := by decide +kernel

private def witnesses2 : List ℕ := [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

set_option maxRecDepth 8192 in
private lemma cert_2 : cert 32 33 witnesses2 = true := by decide +kernel

private def witnesses4 : List ℕ := [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

set_option maxRecDepth 8192 in
private lemma cert_4 : cert 35 37 witnesses4 = true := by decide +kernel

private def witnesses5 : List ℕ := [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

set_option maxRecDepth 8192 in
private lemma cert_5 : cert 38 43 witnesses5 = true := by decide +kernel

private def witnesses6 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

set_option maxRecDepth 8192 in
private lemma cert_6 : cert 44 47 witnesses6 = true := by decide +kernel

private def witnesses7 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

set_option maxRecDepth 8192 in
private lemma cert_7 : cert 48 57 witnesses7 = true := by decide +kernel

private def witnesses8 : List ℕ := [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

set_option maxRecDepth 8192 in
private lemma cert_8 : cert 58 72 witnesses8 = true := by decide +kernel

private def witnesses9 : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

set_option maxRecDepth 8192 in
private lemma cert_9 : cert 73 97 witnesses9 = true := by decide +kernel

private def witnesses10 : List ℕ := [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

set_option maxRecDepth 8192 in
private lemma cert_10 : cert 98 145 witnesses10 = true := by decide +kernel

private def witnesses11 : List ℕ := [229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]

set_option maxRecDepth 8192 in
private lemma cert_11 : cert 146 229 witnesses11 = true := by decide +kernel

private def witnesses12 : List ℕ := [409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683]

set_option maxRecDepth 8192 in
private lemma cert_12 : cert 230 405 witnesses12 = true := by decide +kernel

private def witnesses13 : List ℕ := [769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201]

set_option maxRecDepth 8192 in
private lemma cert_13 : cert 406 768 witnesses13 = true := by decide +kernel

private def witnesses14 : List ℕ := [1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]

set_option maxRecDepth 8192 in
private lemma cert_14 : cert 769 1607 witnesses14 = true := by decide +kernel

private def witnesses15 : List ℕ := [3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817]

set_option maxRecDepth 8192 in
private lemma cert_15 : cert 1608 3677 witnesses15 = true := by decide +kernel

private def witnesses16 : List ℕ := [9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027]

set_option maxRecDepth 8192 in
private lemma cert_16 : cert 3678 9049 witnesses16 = true := by decide +kernel

private def witnesses17 : List ℕ := [23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143]

set_option maxRecDepth 8192 in
private lemma cert_17 : cert 9050 23667 witnesses17 = true := by decide +kernel

private def witnesses18 : List ℕ := [64627, 64633, 64661, 64663, 64667, 64679, 64693, 64709, 64717, 64747, 64763, 64781, 64783, 64793, 64811, 64817, 64849, 64853, 64871, 64877, 64879, 64891, 64901, 64919, 64921, 64927, 64937, 64951, 64969, 64997, 65003, 65011, 65027, 65029, 65033, 65053, 65063, 65071, 65089, 65099, 65101, 65111, 65119, 65123, 65129, 65141, 65147, 65167, 65171, 65173, 65179, 65183, 65203, 65213, 65239, 65257, 65267, 65269, 65287, 65293, 65309, 65323, 65327, 65353, 65357, 65371, 65381, 65393, 65407, 65413, 65419, 65423, 65437, 65447, 65449, 65479, 65497, 65519, 65521, 65537, 65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651, 65657, 65677, 65687, 65699, 65701, 65707, 65713, 65717, 65719, 65729, 65731, 65761, 65777, 65789, 65809, 65827, 65831, 65837, 65839, 65843, 65851, 65867, 65881, 65899, 65921, 65927, 65929, 65951, 65957, 65963, 65981, 65983, 65993, 66029, 66037, 66041, 66047, 66067, 66071, 66083, 66089, 66103, 66107, 66109, 66137, 66161, 66169, 66173, 66179, 66191, 66221, 66239, 66271, 66293, 66301, 66337, 66343, 66347, 66359, 66361, 66373, 66377, 66383, 66403, 66413, 66431, 66449, 66457, 66463, 66467, 66491, 66499, 66509, 66523, 66529, 66533, 66541, 66553, 66569, 66571, 66587, 66593, 66601, 66617, 66629, 66643, 66653, 66683, 66697, 66701, 66713, 66721, 66733, 66739, 66749, 66751, 66763, 66791, 66797, 66809, 66821, 66841, 66851, 66853, 66863, 66877, 66883, 66889, 66919, 66923, 66931, 66943, 66947, 66949, 66959, 66973, 66977, 67003, 67021, 67033, 67043, 67049, 67057, 67061, 67073, 67079, 67103, 67121, 67129, 67139, 67141, 67153, 67157, 67169, 67181, 67187, 67189, 67211, 67213, 67217, 67219, 67231, 67247, 67261, 67271, 67273, 67289, 67307, 67339, 67343, 67349, 67369, 67391, 67399, 67409, 67411, 67421, 67427, 67429, 67433, 67447, 67453, 67477, 67481, 67489, 67493, 67499, 67511, 67523, 67531, 67537, 67547, 67559, 67567, 67577, 67579, 67589, 67601, 67607, 67619, 67631, 67651, 67679, 67699, 67709, 67723, 67733, 67741, 67751, 67757, 67759, 67763, 67777, 67783, 67789, 67801, 67807, 67819, 67829, 67843, 67853, 67867, 67883, 67891, 67901, 67927, 67931, 67933, 67939, 67943, 67957, 67961, 67967, 67979, 67987, 67993, 68023, 68041, 68053, 68059, 68071, 68087, 68099, 68111, 68113, 68141, 68147, 68161, 68171, 68207, 68209, 68213, 68219, 68227, 68239, 68261, 68279, 68281, 68311, 68329, 68351, 68371, 68389, 68399, 68437, 68443, 68447, 68449, 68473, 68477, 68483, 68489, 68491, 68501, 68507, 68521, 68531, 68539, 68543, 68567, 68581, 68597, 68611, 68633, 68639, 68659, 68669, 68683, 68687, 68699, 68711, 68713, 68729, 68737, 68743, 68749, 68767, 68771, 68777, 68791, 68813, 68819, 68821, 68863, 68879, 68881, 68891, 68897, 68899, 68903, 68909, 68917, 68927, 68947, 68963, 68993, 69001, 69011, 69019, 69029, 69031, 69061, 69067, 69073, 69109, 69119, 69127, 69143, 69149, 69151, 69163, 69191, 69193, 69197, 69203, 69221, 69233, 69239, 69247, 69257, 69259, 69263, 69313, 69317, 69337, 69341, 69371, 69379, 69383, 69389, 69401, 69403, 69427, 69431, 69439, 69457, 69463, 69467, 69473, 69481, 69491, 69493, 69497, 69499, 69539, 69557, 69593, 69623, 69653, 69661, 69677, 69691, 69697, 69709, 69737, 69739, 69761, 69763, 69767, 69779, 69809, 69821, 69827, 69829, 69833, 69847, 69857, 69859, 69877, 69899, 69911, 69929, 69931, 69941, 69959, 69991, 69997, 70001, 70003, 70009, 70019, 70039, 70051, 70061, 70067, 70079, 70099, 70111, 70117, 70121, 70123, 70139, 70141, 70157, 70163, 70177, 70181, 70183, 70199, 70201, 70207, 70223, 70229, 70237, 70241, 70249, 70271, 70289, 70297, 70309, 70313, 70321, 70327, 70351, 70373, 70379, 70381, 70393, 70423, 70429, 70439, 70451, 70457, 70459, 70481, 70487, 70489, 70501, 70507, 70529, 70537, 70549, 70571, 70573, 70583, 70589, 70607, 70619, 70621, 70627, 70639, 70657, 70663, 70667, 70687, 70709, 70717, 70729, 70753, 70769, 70783, 70793, 70823, 70841, 70843, 70849, 70853, 70867, 70877, 70879, 70891, 70901, 70913, 70919, 70921, 70937, 70949, 70951, 70957, 70969, 70979, 70981, 70991, 70997]

set_option maxRecDepth 8192 in
private lemma cert_18 : cert 23668 64627 witnesses18 = true := by decide +kernel

private def witnesses19 : List ℕ := [65537, 65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651, 65657, 65677, 65687, 65699, 65701, 65707, 65713, 65717, 65719, 65729, 65731, 65761, 65777, 65789, 65809, 65827, 65831, 65837, 65839, 65843, 65851, 65867, 65881, 65899, 65921, 65927, 65929, 65951, 65957, 65963, 65981, 65983, 65993, 66029, 66037, 66041, 66047, 66067, 66071, 66083, 66089, 66103, 66107, 66109, 66137, 66161, 66169, 66173, 66179, 66191, 66221, 66239, 66271, 66293, 66301, 66337, 66343, 66347, 66359, 66361, 66373, 66377, 66383, 66403, 66413, 66431, 66449, 66457, 66463, 66467, 66491, 66499, 66509, 66523, 66529, 66533, 66541, 66553, 66569, 66571, 66587, 66593, 66601, 66617, 66629, 66643, 66653, 66683, 66697, 66701, 66713, 66721, 66733, 66739, 66749, 66751, 66763, 66791, 66797, 66809, 66821, 66841, 66851, 66853, 66863, 66877, 66883, 66889, 66919, 66923, 66931, 66943, 66947, 66949, 66959, 66973, 66977, 67003, 67021, 67033, 67043, 67049, 67057, 67061, 67073, 67079, 67103, 67121, 67129, 67139, 67141, 67153, 67157, 67169, 67181, 67187, 67189, 67211, 67213, 67217, 67219, 67231, 67247, 67261, 67271, 67273, 67289, 67307, 67339, 67343, 67349, 67369, 67391, 67399, 67409, 67411, 67421, 67427, 67429, 67433, 67447, 67453, 67477, 67481, 67489, 67493, 67499, 67511, 67523, 67531, 67537, 67547, 67559, 67567, 67577, 67579, 67589, 67601, 67607, 67619, 67631, 67651, 67679, 67699, 67709, 67723, 67733, 67741, 67751, 67757, 67759, 67763, 67777, 67783, 67789, 67801, 67807, 67819, 67829, 67843, 67853, 67867, 67883, 67891, 67901, 67927, 67931, 67933, 67939, 67943, 67957, 67961, 67967, 67979, 67987, 67993, 68023, 68041, 68053, 68059, 68071, 68087, 68099, 68111, 68113, 68141, 68147, 68161, 68171, 68207, 68209, 68213, 68219, 68227, 68239, 68261, 68279, 68281, 68311, 68329, 68351, 68371, 68389, 68399, 68437, 68443, 68447, 68449, 68473, 68477, 68483, 68489, 68491, 68501, 68507, 68521, 68531, 68539, 68543, 68567, 68581, 68597, 68611, 68633, 68639, 68659, 68669, 68683, 68687, 68699, 68711, 68713, 68729, 68737, 68743, 68749, 68767, 68771, 68777, 68791, 68813, 68819, 68821, 68863, 68879, 68881, 68891, 68897, 68899, 68903, 68909, 68917, 68927, 68947, 68963, 68993, 69001, 69011, 69019, 69029, 69031, 69061, 69067, 69073, 69109, 69119, 69127, 69143, 69149, 69151, 69163, 69191, 69193, 69197, 69203, 69221, 69233, 69239, 69247, 69257, 69259, 69263, 69313, 69317, 69337, 69341, 69371, 69379, 69383, 69389, 69401, 69403, 69427, 69431, 69439, 69457, 69463, 69467, 69473, 69481, 69491, 69493, 69497, 69499, 69539, 69557, 69593, 69623, 69653, 69661, 69677, 69691, 69697, 69709, 69737, 69739, 69761, 69763, 69767, 69779, 69809, 69821, 69827, 69829, 69833, 69847, 69857, 69859, 69877, 69899, 69911, 69929, 69931, 69941, 69959, 69991, 69997, 70001, 70003, 70009, 70019, 70039, 70051, 70061, 70067, 70079, 70099, 70111, 70117, 70121, 70123, 70139, 70141, 70157, 70163, 70177, 70181, 70183, 70199, 70201, 70207, 70223, 70229, 70237, 70241, 70249, 70271, 70289, 70297, 70309, 70313, 70321, 70327, 70351, 70373, 70379, 70381, 70393, 70423, 70429, 70439, 70451, 70457, 70459, 70481, 70487, 70489, 70501, 70507, 70529, 70537, 70549, 70571, 70573, 70583, 70589, 70607, 70619, 70621, 70627, 70639, 70657, 70663, 70667, 70687, 70709, 70717, 70729, 70753, 70769, 70783, 70793, 70823, 70841, 70843, 70849, 70853, 70867, 70877, 70879, 70891, 70901, 70913, 70919, 70921, 70937, 70949, 70951, 70957, 70969, 70979, 70981, 70991, 70997, 70999, 71011, 71023, 71039, 71059, 71069, 71081, 71089, 71119, 71129, 71143, 71147, 71153, 71161, 71167, 71171, 71191, 71209, 71233, 71237, 71249, 71257, 71261, 71263, 71287, 71293, 71317, 71327, 71329, 71333, 71339, 71341, 71347, 71353, 71359, 71363, 71387, 71389, 71399, 71411, 71413, 71419, 71429, 71437, 71443, 71453, 71471, 71473, 71479, 71483, 71503, 71527, 71537, 71549, 71551, 71563, 71569, 71593, 71597, 71633, 71647, 71663, 71671, 71693, 71699, 71707, 71711, 71713, 71719, 71741, 71761, 71777, 71789, 71807, 71809, 71821, 71837, 71843, 71849, 71861, 71867, 71879, 71881]

set_option maxRecDepth 8192 in
private lemma cert_19 : cert 64628 65535 witnesses19 = true := by decide +kernel

private lemma finite_primes (p : ℕ) (hp : p.Prime) (hl : 29 ≤ p) (hu : p < 65536) : 5*p ≤ (primesWin p).card^2 := by
  by_cases h0 : p ≤ 29
  · exact cert_sound cert_0 (by omega) h0
  by_cases h1 : p ≤ 31
  · exact cert_sound cert_1 (by omega) h1
  by_cases h2 : p ≤ 33
  · exact cert_sound cert_2 (by omega) h2
  by_cases h3 : p ≤ 34
  · interval_cases p <;> norm_num at hp
  by_cases h4 : p ≤ 37
  · exact cert_sound cert_4 (by omega) h4
  by_cases h5 : p ≤ 43
  · exact cert_sound cert_5 (by omega) h5
  by_cases h6 : p ≤ 47
  · exact cert_sound cert_6 (by omega) h6
  by_cases h7 : p ≤ 57
  · exact cert_sound cert_7 (by omega) h7
  by_cases h8 : p ≤ 72
  · exact cert_sound cert_8 (by omega) h8
  by_cases h9 : p ≤ 97
  · exact cert_sound cert_9 (by omega) h9
  by_cases h10 : p ≤ 145
  · exact cert_sound cert_10 (by omega) h10
  by_cases h11 : p ≤ 229
  · exact cert_sound cert_11 (by omega) h11
  by_cases h12 : p ≤ 405
  · exact cert_sound cert_12 (by omega) h12
  by_cases h13 : p ≤ 768
  · exact cert_sound cert_13 (by omega) h13
  by_cases h14 : p ≤ 1607
  · exact cert_sound cert_14 (by omega) h14
  by_cases h15 : p ≤ 3677
  · exact cert_sound cert_15 (by omega) h15
  by_cases h16 : p ≤ 9049
  · exact cert_sound cert_16 (by omega) h16
  by_cases h17 : p ≤ 23667
  · exact cert_sound cert_17 (by omega) h17
  by_cases h18 : p ≤ 64627
  · exact cert_sound cert_18 (by omega) h18
  by_cases h19 : p ≤ 65535
  · exact cert_sound cert_19 (by omega) h19
  omega

private lemma sum_generators (p : ℕ) (l : List ℕ) (h : ∀ q ∈ l, q.Prime ∧ p ≤ q) : l.sum ∈ sg p := by
  induction l with
  | nil => exact (sg p).zero_mem
  | cons a l ih =>
    have ha := h a (by simp)
    exact (sg p).add_mem (gen_mem ha.1 ha.2) (ih (by intro q hq; exact h q (by simp [hq])))

private def covered (w : List (List ℕ)) := (w.map List.sum).toFinset
private def easyAtoms (p lo : ℕ) := (Icc p (lo+p)).filter
  (fun q => q.Prime ∧ (q < 2*p ∨ (2 < p ∧ q < 3*p)))

private def smallCert (p lo top : ℕ) (w : List (List ℕ)) : Bool :=
  (w.all (fun l => l.all (fun q => decide (q.Prime ∧ p ≤ q)))) &&
    decide (Ioc top (top+p) ⊆ covered w ∧
      top+1 ≤ (easyAtoms p lo).card * ((covered w).filter (· ≤ lo)).card)

private lemma small_cert_bound (p lo top : ℕ) (w : List (List ℕ)) (hp : p.Prime)
    (hl : lo ≤ frob p) (hc : smallCert p lo top w) :
    frob p+1 ≤ embN p (frob p) * goodN p (frob p) := by
  classical
  simp only [smallCert,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have hmem {x : ℕ} (hx : x ∈ covered w) : x ∈ sg p := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact sum_generators p l (hc.1 _ hl)
  have hall (x : ℕ) (hx : top < x) : x ∈ sg p := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hv : x ≤ top+p
      · exact hmem (hc.2.1 (mem_Ioc.mpr ⟨hx,hv⟩))
      · have h := (sg p).add_mem (ih (x-p) (by have := hp.pos; omega) (by omega)) (gen_mem hp le_rfl)
        rwa [Nat.sub_add_cancel (by omega)] at h
  have ht : frob p ≤ top := by
    apply csSup_le'
    intro x hx
    by_contra! h
    exact hx (hall x h)
  have he : (easyAtoms p lo).card ≤ embN p (frob p) := by
    apply card_le_card; intro q hq
    obtain ⟨hr,hp',hq'⟩ := mem_filter.mp hq
    obtain ⟨hl',hu'⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),prime_atom hp hp' hl' hq'⟩
  have hg : ((covered w).filter (· ≤ lo)).card ≤ goodN p (frob p) := by
    apply card_le_card; intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hmem hx⟩
  exact (Nat.add_le_add_right ht 1).trans (hc.2.2.trans (Nat.mul_le_mul he hg))

private lemma frob_two : 1 ≤ frob 2 := by
  apply le_csSup (gaps_bdd Nat.prime_two)
  intro h
  rcases structural h with h | ⟨h,_⟩ <;> omega

private lemma frob_three : 4 ≤ frob 3 := by
  apply le_csSup (gaps_bdd Nat.prime_three)
  intro h
  rcases structural h with h | ⟨_,h | h,_⟩ <;> norm_num at *

private def smallData_2 : List (List ℕ) := [[], [2], [3]]
private lemma smallResult_2 : frob 2+1 ≤ embN 2 (frob 2)*goodN 2 (frob 2) := by
  apply small_cert_bound 2 1 1 smallData_2 (by decide)
  · exact frob_two
  · decide +kernel

private def smallData_3 : List (List ℕ) := [[], [3], [5], [3, 3], [7]]
private lemma smallResult_3 : frob 3+1 ≤ embN 3 (frob 3)*goodN 3 (frob 3) := by
  apply small_cert_bound 3 4 4 smallData_3 (by decide)
  · exact frob_three
  · decide +kernel

private def smallData_5 : List (List ℕ) := [[], [5], [7], [5, 5], [11], [5, 7], [13], [7, 7]]
private lemma smallResult_5 : frob 5+1 ≤ embN 5 (frob 5)*goodN 5 (frob 5) := by
  apply small_cert_bound 5 9 9 smallData_5 (by decide)
  · exact frob_ge (p := 5) (by decide) (by decide)
  · decide +kernel

private def smallData_7 : List (List ℕ) := [[], [7], [11], [13], [7, 7], [17], [7, 11], [19], [7, 13], [7, 7, 7], [11, 11], [23]]
private lemma smallResult_7 : frob 7+1 ≤ embN 7 (frob 7)*goodN 7 (frob 7) := by
  apply small_cert_bound 7 15 16 smallData_7 (by decide)
  · exact frob_ge (p := 7) (by decide) (by decide)
  · decide +kernel

private def smallData_11 : List (List ℕ) := [[], [11], [13], [17], [19], [11, 11], [23], [11, 13], [13, 13], [11, 17], [29], [11, 19], [31], [13, 19], [11, 11, 11], [11, 23], [11, 11, 13], [13, 23], [11, 13, 13], [19, 19]]
private lemma smallResult_11 : frob 11+1 ≤ embN 11 (frob 11)*goodN 11 (frob 11) := by
  apply small_cert_bound 11 27 27 smallData_11 (by decide)
  · exact frob_ge (p := 11) (by decide) (by decide)
  · decide +kernel

private def smallData_13 : List (List ℕ) := [[], [13], [17], [19], [23], [13, 13], [29], [13, 17], [31], [13, 19], [13, 23], [37], [19, 19], [13, 13, 13], [17, 23], [41], [13, 29], [13, 13, 17], [13, 31], [13, 13, 19], [17, 29], [13, 17, 17], [17, 31]]
private lemma smallResult_13 : frob 13+1 ≤ embN 13 (frob 13)*goodN 13 (frob 13) := by
  apply small_cert_bound 13 33 35 smallData_13 (by decide)
  · exact frob_ge (p := 13) (by decide) (by decide)
  · decide +kernel

private def smallData_17 : List (List ℕ) := [[], [17], [19], [23], [29], [31], [17, 17], [17, 19], [37], [19, 19], [17, 23], [41], [19, 23], [43], [19, 31], [17, 17, 17], [23, 29], [17, 17, 19], [17, 37], [17, 19, 19], [19, 37], [17, 17, 23], [17, 41], [17, 19, 23], [17, 43], [19, 19, 23], [19, 43], [17, 17, 29], [17, 47], [17, 17, 31], [19, 47]]
private lemma smallResult_17 : frob 17+1 ≤ embN 17 (frob 17)*goodN 17 (frob 17) := by
  apply small_cert_bound 17 45 49 smallData_17 (by decide)
  · exact frob_ge (p := 17) (by decide) (by decide)
  · decide +kernel

private def smallData_19 : List (List ℕ) := [[], [19], [23], [29], [31], [37], [19, 19], [41], [19, 23], [43], [23, 23], [47], [19, 29], [19, 31], [23, 41], [19, 23, 23], [19, 47], [19, 19, 29], [31, 37], [19, 19, 31], [23, 47], [19, 23, 29], [19, 53], [19, 23, 31], [31, 43], [19, 19, 37], [19, 19, 19, 19], [19, 29, 29], [19, 59], [19, 19, 41], [19, 19, 19, 23], [19, 19, 43], [23, 59]]
private lemma smallResult_19 : frob 19+1 ≤ embN 19 (frob 19)*goodN 19 (frob 19) := by
  apply small_cert_bound 19 51 63 smallData_19 (by decide)
  · exact frob_ge (p := 19) (by decide) (by decide)
  · decide +kernel

private def smallData_23 : List (List ℕ) := [[], [23], [29], [31], [37], [41], [43], [23, 23], [47], [23, 29], [53], [23, 31], [29, 29], [59], [23, 37], [61], [31, 31], [23, 43], [67], [31, 37], [23, 23, 23], [23, 47], [71], [29, 43], [73], [31, 43], [23, 23, 29], [23, 53], [23, 23, 31], [31, 47], [79], [37, 43], [23, 29, 29], [23, 59], [23, 23, 37], [23, 61], [23, 31, 31], [43, 43], [23, 23, 41], [29, 59]]
private lemma smallResult_23 : frob 23+1 ≤ embN 23 (frob 23)*goodN 23 (frob 23) := by
  apply small_cert_bound 23 63 65 smallData_23 (by decide)
  · exact frob_ge (p := 23) (by decide) (by decide)
  · decide +kernel

private lemma small_result (p : ℕ) (hp : p.Prime) (h : p < 29) :
    frob p+1 ≤ embN p (frob p)*goodN p (frob p) := by
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact smallResult_2
  · exact smallResult_3
  · norm_num at hp
  · exact smallResult_5
  · norm_num at hp
  · exact smallResult_7
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact smallResult_11
  · norm_num at hp
  · exact smallResult_13
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact smallResult_17
  · norm_num at hp
  · exact smallResult_19
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact smallResult_23
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
private lemma from_good (p : ℕ) (h : frob p+1 ≤ embN p (frob p)*goodN p (frob p)) :
    by
      classical
      exact embN p (frob p) * ((range (frob p+1)).filter (fun x => x ∉ sg p)).card ≤
        (embN p (frob p)-1)*(frob p+1) := by
  classical
  let e := embN p (frob p)
  let bad := ((range (frob p+1)).filter (fun x => x ∉ sg p)).card
  have hb : goodN p (frob p) + bad = frob p+1 := by
    simpa only [goodN,bad,Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := range (frob p+1)) (fun x => x ∈ sg p))
  change frob p+1 ≤ e*goodN p (frob p) at h
  change e*bad ≤ (e-1)*(frob p+1)
  have he : 1 ≤ e := by
    by_contra! hc
    rw [show e=0 by omega,zero_mul] at h
    omega
  have hsum := congrArg (fun z => e*z) hb
  have he' := congrArg (fun z => z*(frob p+1)) (Nat.sub_add_cancel he)
  change e*(goodN p (frob p)+bad) = e*(frob p+1) at hsum
  change (e-1+1)*(frob p+1) = e*(frob p+1) at he'
  rw [mul_add] at hsum
  rw [add_mul,one_mul] at he'
  omega

theorem Conjectures.Goldbach.R32SnWilfIneq : (by
    classical
    have pn : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
    have Sn : ℕ → AddSubmonoid ℕ := fun n =>
      AddSubmonoid.closure {q : ℕ | q.Prime ∧ pn n ≤ q}
    have f : ℕ → ℕ := fun n => sSup {m : ℕ | m ∉ (Sn n : Set ℕ)}
    have atom : ℕ → ℕ → Prop := fun n m => m ∈ (Sn n : Set ℕ) ∧ m ≠ 0 ∧
      ¬ ∃ a b : ℕ, a ∈ (Sn n : Set ℕ) ∧ b ∈ (Sn n : Set ℕ) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = m
    have u : ℕ → ℕ := fun n => sSup {m : ℕ | atom n m}
    have genus : ℕ → ℕ := fun n =>
      ((Finset.range (f n + 1)).filter (fun m : ℕ => m ∉ (Sn n : Set ℕ))).card
    have emb : ℕ → ℕ := fun n =>
      ((Finset.range (f n + pn n + 1)).filter (fun m : ℕ => atom n m)).card
    exact ∀ n : ℕ, 1 ≤ n → emb n * genus n ≤ (emb n - 1) * (f n + 1)) := by
  classical
  dsimp only
  intro n hn
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  apply from_good p
  by_cases hl : p < 29
  · exact small_result p hp hl
  · apply enough_primes p hp (by omega)
    by_cases hu : p < 65536
    · exact finite_primes p hp (by omega) hu
    · exact big_primes p (by omega)
