import Mathlib
open Finset
private def sig (n : ℕ) := ∑ d ∈ n.divisors, d
private def prim (n : ℕ) : Prop := 2*n ≤ sig n ∧ ∀ d ∈ n.properDivisors, sig d < 2*d
private def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
private def powP (n p : ℕ) := p^(n.factorization p+1)
private def loss (n p : ℕ) : ℚ := 1 / (powP n p:ℚ)
private def alt (n p q : ℕ) : ℚ := if q = p then (p:ℚ) / powP n p else loss n q
private def mass (n : ℕ) (x : ℕ → ℚ) := (rad n:ℚ) * ∏ p ∈ n.primeFactors, (1 - x p)
private def cutB (n : ℕ) : ℚ := 2 * (rad n).totient


private lemma radpos (n : ℕ) : 0 < rad n := by
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma pow_lt (n p : ℕ) (hp : p ∈ n.primeFactors) : p < powP n p := by
  obtain ⟨h,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have he := h.factorization_pos_of_dvd hn hd
  exact (pow_one p).symm.trans_lt (pow_lt_pow_right₀ h.one_lt (by omega : 1 < n.factorization p+1))

private lemma loss_bd (n p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ loss n p ∧ loss n p ≤ 1 := by
  have h : (1:ℚ) ≤ powP n p := by exact_mod_cast (show 1 ≤ powP n p from (Nat.zero_le p).trans_lt (pow_lt n p hp))
  unfold loss
  exact ⟨by positivity, (div_le_one (by linarith : 0 < (powP n p:ℚ))).mpr h⟩

private lemma alt_bd (n p : ℕ) (hp : p ∈ n.primeFactors) :
    ∀ q ∈ n.primeFactors, 0 ≤ alt n p q ∧ alt n p q ≤ 1 := by
  intro q hq
  by_cases he : q = p
  · subst q
    have h : (p:ℚ) < powP n p := by exact_mod_cast pow_lt n p hp
    rw [alt,ite_eq_left rfl]
    exact ⟨by positivity, (div_le_one (by linarith : 0 < (powP n p:ℚ))).mpr h.le⟩
  · rw [alt,ite_eq_right he]
    exact loss_bd n q hq



private lemma massFactorZ (d p : ℕ) (hp : 0 < p) :
    (p:ℚ) * (1 - loss d p) * (p:ℚ)^d.factorization p =
      ((p-1:ℕ):ℚ) * ∑ i ∈ Finset.range (d.factorization p + 1), (p:ℚ)^i := by
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Nat.cast_sub (show 1 ≤ p from hp), Nat.cast_one, mul_geom_sum, loss, powP,
    Nat.cast_pow, mul_right_comm (p:ℚ), ← pow_succ', mul_sub, mul_one,
    mul_one_div_cancel (pow_ne_zero _ hpq)]

private lemma massPhiZ (n : ℕ) :
    (rad n).totient = ∏ p ∈ n.primeFactors, (p-1) := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  unfold rad
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod_primeFactors,
    Nat.div_self hpos, one_mul]

private lemma mass_identity (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    mass n (loss d) * (d:ℚ) = ((rad n).totient:ℚ) * sig d := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hd hn.ne'
  have hzero (p : ℕ) (hp : p ∉ d.primeFactors) : d.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp (show p ∉ d.factorization.support from hp)
  have hpow : d = ∏ p ∈ n.primeFactors, p ^ d.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization hd0).trans (Finset.prod_subset hsub ?_)
    intro p _ hp
    rw [hzero p hp, pow_zero]
  have hsig : sig d = ∏ p ∈ n.primeFactors,
      ∑ i ∈ Finset.range (d.factorization p + 1), p^i := by
    unfold sig
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hd0]
    simp only [mul_one]
    refine Finset.prod_subset hsub ?_
    intro p _ hp
    simp [hzero p hp]
  have hdc := congrArg (fun m : ℕ => (m:ℚ)) hpow
  change (d:ℚ) = ((∏ p ∈ n.primeFactors, p ^ d.factorization p : ℕ):ℚ) at hdc
  rw [mass, hdc, massPhiZ, hsig]
  simp only [rad, Nat.cast_prod, Nat.cast_pow, Nat.cast_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => massFactorZ d p (Nat.pos_of_mem_primeFactors hp)



private def Hyp7 (R d : ℕ) : Prop := 0 < d ∧ rad d ∣ R ∧ 2*d ≤ sig d
private def Cand7 (R d : ℕ) : Prop := 2 ≤ d ∧ rad d = R ∧ 2*d ≤ sig d
private def Factors7 (l : List (ℕ × ℕ)) : ℕ := (l.map (fun x => x.1^x.2)).prod
private def Geom7 (l : List (ℕ × ℕ)) : ℕ :=
  (l.map (fun x => (x.1^(x.2+1)-1)/(x.1-1))).prod
private def Num7 (l : List (ℕ × ℕ)) : ℕ := (l.map (fun x => x.1^x.2-1)).prod
private def Leads7 (s : List ℕ) (d : ℕ) : Prop := ∃ a ∈ s, a ∣ d


private lemma c7 {α : Type} {P : α → Prop} {a : α} {l : List α}
    (h : P a) (t : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  simpa only [List.forall_mem_cons] using And.intro h t

private lemma e7 {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

private lemma root7 (R B : ℕ) (I : Finset ℕ) (h : ∀ p ∈ I, Nat.Prime p)
    (hr : ∏ p ∈ I, p = R) (hb : 2 * (∏ p ∈ I, (p-1)) = B) :
    Squarefree R ∧ B = 2*R.totient := by
  subst R
  have he := Nat.primeFactors_prod h
  have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ I, p)
  rw [he] at hs
  refine ⟨hs, ?_⟩
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, he, hb]

private lemma class7 (R : ℕ) (s : List ℕ) (hg : ∀ a ∈ s, Cand7 R a)
    (ha : ∀ a ∈ s, ∀ b ∈ s, a ∣ b → a = b)
    (hc : ∀ d : ℕ, Hyp7 R d → Leads7 s d) (n : ℕ) :
    2 ≤ n ∧ prim n ∧ rad n = R ↔ n ∈ s := by
  constructor
  · rintro ⟨hn,⟨hs,ht⟩,he⟩
    obtain ⟨a,hma,had⟩ := hc n ⟨by omega,he.dvd,hs⟩
    obtain ⟨_,_,hga⟩ := hg a hma
    have hle := Nat.le_of_dvd (show 0 < n by omega) had
    rcases hle.eq_or_lt with heq | hlt
    · exact heq ▸ hma
    exact False.elim ((not_lt.mpr hga) (ht a (Nat.mem_properDivisors.mpr ⟨had,hlt⟩)))
  · intro hn
    obtain ⟨hn2,he,hg'⟩ := hg n hn
    refine ⟨hn2,⟨hg',?_⟩,he⟩
    intro d hd
    obtain ⟨hdn,hdlt⟩ := Nat.mem_properDivisors.mp hd
    have hn0 : n ≠ 0 := by omega
    have hd0 := Nat.pos_of_dvd_of_pos hdn (show 0 < n by omega)
    have hrad : rad d ∣ R := by
      rw [← he]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdn hn0)
    by_contra! h
    obtain ⟨a,hma,had⟩ := hc d ⟨hd0,hrad,h⟩
    rw [ha a hma n hn (had.trans hdn)] at had
    exact (not_lt.mpr (Nat.le_of_dvd hd0 had)) hdlt

private lemma factors7_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    Factors7 (x :: l) = x.1^x.2 * Factors7 l := by
  simp only [Factors7, List.map_cons, List.prod_cons]

private lemma coprime7_cons (x : ℕ × ℕ) (l : List (ℕ × ℕ))
    (hnd : ((x :: l).map Prod.fst).Nodup)
    (hp : ∀ y ∈ x :: l, Nat.Prime y.1) :
    Nat.Coprime (x.1^x.2) (Factors7 l) := by
  rw [List.map_cons, List.nodup_cons] at hnd
  unfold Factors7
  refine Nat.coprime_list_prod_right_iff.mpr ?_
  intro t ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  refine Nat.coprime_pow_primes x.2 y.2 (hp x List.mem_cons_self)
    (hp y (List.mem_cons_of_mem x hy)) ?_
  exact fun h => hnd.1 (List.mem_map.mpr ⟨y, hy, h.symm⟩)

private lemma shape7 (l : List (ℕ × ℕ)) (hnd : (l.map Prod.fst).Nodup)
    (hp : ∀ x ∈ l, Nat.Prime x.1) (he : ∀ x ∈ l, 0 < x.2) :
    rad (Factors7 l) = (l.map Prod.fst).prod ∧ sig (Factors7 l) = Geom7 l := by
  induction l with
  | nil => simp [Factors7, rad, sig, Geom7]
  | cons x l ih =>
    have hc := coprime7_cons x l hnd hp
    have hx := hp x List.mem_cons_self
    have hx0 := he x List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hr, hs⟩ := ih hnd.2
      (fun y hy => hp y (List.mem_cons_of_mem x hy))
      (fun y hy => he y (List.mem_cons_of_mem x hy))
    have hrx : rad (x.1^x.2 * Factors7 l) = x.1 * rad (Factors7 l) := by
      unfold rad
      rw [hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors,
        Nat.primeFactors_prime_pow hx0.ne' hx, Finset.prod_singleton]
    have hsx : sig (x.1^x.2 * Factors7 l) =
        ((x.1^(x.2+1)-1)/(x.1-1)) * sig (Factors7 l) := by
      unfold sig
      rw [hc.sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply (x.1^x.2),
        ArithmeticFunction.sigma_one_apply_prime_pow hx, Nat.geomSum_eq hx.two_le]
    rw [factors7_cons, hrx, hsx, hr, hs]
    simp [Geom7]

private lemma cand7 (R d : ℕ) (l : List (ℕ × ℕ)) (hnd : (l.map Prod.fst).Nodup)
    (hp : ∀ x ∈ l, Nat.Prime x.1) (he : ∀ x ∈ l, 0 < x.2)
    (hr : (l.map Prod.fst).prod = R) (hd : Factors7 l = d) (hn : 2 ≤ d)
    (hs : 2*d ≤ Geom7 l) : Cand7 R d := by
  obtain ⟨hr', hs'⟩ := shape7 l hnd hp he
  rw [hd, hr] at hr'
  rw [hd] at hs'
  exact ⟨hn, hr', hs.trans_eq hs'.symm⟩

private lemma dvd7 (d : ℕ) (l : List (ℕ × ℕ)) (hnd : (l.map Prod.fst).Nodup)
    (hp : ∀ x ∈ l, Nat.Prime x.1) (hv : ∀ x ∈ l, x.1^x.2 ∣ d) : Factors7 l ∣ d := by
  induction l with
  | nil => simp [Factors7]
  | cons x l ih =>
    have hc := coprime7_cons x l hnd hp
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [factors7_cons]
    refine hc.mul_dvd_of_dvd_of_dvd (hv x List.mem_cons_self) (ih hnd.2 ?_ ?_)
    · exact fun y hy => hp y (List.mem_cons_of_mem x hy)
    · exact fun y hy => hv y (List.mem_cons_of_mem x hy)



private lemma loss7_nonneg (d p : ℕ) (hp : Nat.Prime p) : 0 ≤ 1 - loss d p := by
  have hw : 1 ≤ powP d p := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hwq : (1:ℚ) ≤ powP d p := by exact_mod_cast hw
  exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hwq)).mpr hwq)

private lemma deny7_factor (d p k : ℕ) (hd : 0 < d) (hp : Nat.Prime p)
    (hf : ¬ p^k ∣ d) :
    (1 - loss d p) * ((p^k:ℕ):ℚ) ≤ ((p^k-1:ℕ):ℚ) := by
  have he : d.factorization p + 1 ≤ k :=
    Nat.succ_le_of_lt (lt_of_not_ge (fun h => hf ((hp.pow_dvd_iff_le_factorization hd.ne').mpr h)))
  have hw : powP d p ≤ p^k := pow_le_pow_right₀ hp.one_lt.le he
  have hwq : (powP d p:ℚ) ≤ ((p^k:ℕ):ℚ) := by exact_mod_cast hw
  have hz : 0 < powP d p := pow_pos hp.pos _
  have hzq : (0:ℚ) < powP d p := by exact_mod_cast hz
  rw [Nat.cast_sub (show 1 ≤ p^k from hz.trans_le hw), Nat.cast_one, sub_mul, one_mul]
  apply sub_le_sub_left
  rw [loss, one_div, inv_mul_eq_div]
  exact (one_le_div hzq).mpr hwq

private lemma deny7_prod (d : ℕ) (hd : 0 < d) (l : List (ℕ × ℕ))
    (hnd : (l.map Prod.fst).Nodup) (hf : ∀ x ∈ l, ¬ x.1^x.2 ∣ d)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (hm : ∀ x ∈ l, x.1 ∈ S) :
    (∏ p ∈ S, (1 - loss d p)) * (Factors7 l:ℚ) ≤ (Num7 l:ℚ) := by
  induction l generalizing S with
  | nil =>
    simp only [Factors7, Num7, List.map_nil, List.prod_nil, Nat.cast_one, mul_one]
    refine Finset.prod_le_one₀ (fun p h => loss7_nonneg d p (hs p h)) ?_
    intro p _
    exact sub_le_self _ (by unfold loss; positivity)
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hx := hm x (List.mem_cons_self ..)
    have hm' : ∀ y ∈ l, y.1 ∈ S.erase x.1 := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, hm y (List.mem_cons_of_mem _ hy)⟩
      exact fun h => hnd.1 (List.mem_map.mpr ⟨y, hy, h⟩)
    have ht := ih hnd.2 (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (S.erase x.1) (fun p h => hs p (Finset.mem_of_mem_erase h)) hm'
    have hfac := deny7_factor d x.1 x.2 hd (hs _ hx) (hf x (List.mem_cons_self ..))
    have he : Factors7 (x :: l) = x.1^x.2 * Factors7 l := rfl
    have en : Num7 (x :: l) = (x.1^x.2-1) * Num7 l := rfl
    rw [he, en, Nat.cast_mul, Nat.cast_mul,
      ← Finset.mul_prod_erase S (fun p => 1 - loss d p) hx, mul_mul_mul_comm]
    exact (mul_le_mul_of_nonneg_left ht
      (mul_nonneg (loss7_nonneg d x.1 (hs _ hx)) (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))

private lemma deny7 (R B d : ℕ) (hR : Squarefree R) (hb : B = 2*R.totient)
    (hd : Hyp7 R d) (l : List (ℕ × ℕ)) (hnd : (l.map Prod.fst).Nodup)
    (hp : ∀ x ∈ l, Nat.Prime x.1) (hv : ∀ x ∈ l, x.1 ∣ R)
    (hf : ∀ x ∈ l, ¬ x.1^x.2 ∣ d) (hc : R * Num7 l < B * Factors7 l) : False := by
  obtain ⟨hd0, hr, hs⟩ := hd
  have hi : d.primeFactors ⊆ R.primeFactors := by
    have h := Nat.primeFactors_mono hr hR.ne_zero
    rwa [rad, Nat.primeFactors_prod_primeFactors] at h
  have he : (d*R).primeFactors = R.primeFactors := by
    rw [Nat.primeFactors_mul hd0.ne' hR.ne_zero, Finset.union_eq_right.mpr hi]
  have hr' : rad (d*R) = R := by
    rw [rad, he, Nat.prod_primeFactors_of_squarefree hR]
  have hdq : (0:ℚ) < d := by exact_mod_cast hd0
  have hs' : (2:ℚ)*d ≤ sig d := by exact_mod_cast hs
  have hlow : (B:ℚ) ≤ (R:ℚ) * ∏ p ∈ R.primeFactors, (1 - loss d p) := by
    have hz := mass_identity (d*R) d (Nat.mul_pos hd0 (Nat.pos_of_ne_zero hR.ne_zero))
      (dvd_mul_right d R)
    rw [mass, he, hr'] at hz
    apply le_of_mul_le_mul_right _ hdq
    rw [hz, hb, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2:ℚ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _)
  have hu := deny7_prod d hd0 l hnd hf R.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun x hx => Nat.mem_primeFactors.mpr ⟨hp x hx, hv x hx, hR.ne_zero⟩)
  have hc' : (R:ℚ) * Num7 l < (B:ℚ) * Factors7 l := by exact_mod_cast hc
  apply hc'.not_ge
  refine (mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)


set_option maxHeartbeats 2000000 in
private lemma prime7a : Nat.Prime 104499937 := by
  refine lucas_primality 104499937 5 ?_ ?_
  · change (5 : ZMod 104499937) ^ (104499936 : ℕ) = 1
    reduce_mod_char
  intro q hq hd
  change q ∣ 2^5 * (3^3 * (79 * 1531)) at hd
  simp only [hq.dvd_mul] at hd
  have he : q = 2 ∨ q = 3 ∨ q = 79 ∨ q = 1531 :=
    hd.imp (Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two) fun hh =>
      hh.imp (Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_three) fun hk =>
        hk.imp (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 79)).mp
          (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1531)).mp
  rcases he with rfl | rfl | rfl | rfl
  · change (5 : ZMod 104499937) ^ (52249968 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (5 : ZMod 104499937) ^ (34833312 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (5 : ZMod 104499937) ^ (1322784 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (5 : ZMod 104499937) ^ (68256 : ℕ) ≠ 1
    reduce_mod_char <;> decide

set_option maxHeartbeats 3000000 in
private lemma prime7b : Nat.Prime 418600093 := by
  refine lucas_primality 418600093 2 ?_ ?_
  · change (2 : ZMod 418600093) ^ (418600092 : ℕ) = 1
    reduce_mod_char
  intro q hq hd
  change q ∣ 2^2 * (3 * (23 * (37 * (179 * 229)))) at hd
  simp only [hq.dvd_mul] at hd
  have he : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 37 ∨ q = 179 ∨ q = 229 :=
    hd.imp (Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two) fun hj =>
      hj.imp (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp fun hk =>
        hk.imp (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp fun hl =>
          hl.imp (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp fun hm =>
            hm.imp (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 179)).mp
              (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 229)).mp
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · change (2 : ZMod 418600093) ^ (209300046 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (2 : ZMod 418600093) ^ (139533364 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (2 : ZMod 418600093) ^ (18200004 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (2 : ZMod 418600093) ^ (11313516 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (2 : ZMod 418600093) ^ (2338548 : ℕ) ≠ 1
    reduce_mod_char <;> decide
  · change (2 : ZMod 418600093) ^ (1827948 : ℕ) ≠ 1
    reduce_mod_char <;> decide

private lemma prime7c : Nat.Prime 117163 := by norm_num

private lemma prime7d : Nat.Prime 148727 := by norm_num


private lemma smp3 : Nat.Prime 3 := by norm_num
private lemma smp5 : Nat.Prime 5 := by norm_num
private lemma smp17 : Nat.Prime 17 := by norm_num
private lemma smp257 : Nat.Prime 257 := by norm_num
private lemma smp353 : Nat.Prime 353 := by norm_num
private lemma smp929 : Nat.Prime 929 := by norm_num

private lemma hit7 (d : ℕ) (s : List ℕ) (l : List (ℕ × ℕ)) (hnd : (l.map Prod.fst).Nodup)
    (hp : ∀ x ∈ l, Nat.Prime x.1) (hv : ∀ x ∈ l, x.1^x.2 ∣ d)
    (hm : Factors7 l ∈ s) : Leads7 s d :=
  ⟨_,hm,dvd7 d l hnd hp hv⟩

private def cands6 : List ℕ := [15013273154426889617638044900640499966477107500587244707238717500209808349609375,
    586333374197372556090442084897914299190785782030434450544736619492360591888427734375,
    3721465127397413353604089173229266064190401278733065239289154562756173610687255859375,
    2126880363543809362498723027590737495250923562583193000192151645863056182861328125,
    76944356244928789543820452906422441155071762062388609876029744006388512132167816162109375,
    2586764886164878923928420962784916025841701979546034340638543909525120258331298828125,
    46166613746957273726292271743853464693043057237433165925617846403833107279300689697265625,
    79775829089324866013952502492286810236958089049199699065292694169754708766937255859375,
    1970187420386865893084517797591964386924330088741034538447199474400327205657958984375,
    1552058931698927354357052577670949615505021187727620604383126345715072154998779296875,
    931235359019356412614231546602569769303012712636572362629875807429043292999267578125,
    156966486739654730669393723929101779956346394607272764147100677773032564749622344970703125,
    17941801250439600216367527797876177555238044930131294186668940556466234111785888671875,
    3166200220665811802888387258448737215630243222964346032941577745258747196197509765625]

private lemma ok6_0 : Cand7 1141967133868035 15013273154426889617638044900640499966477107500587244707238717500209808349609375 :=
  cand7 _ _ [(3,31),(5,21),(17,12),(257,6),(117163,2),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_1 : Cand7 1141967133868035 586333374197372556090442084897914299190785782030434450544736619492360591888427734375 :=
  cand7 _ _ [(3,30),(5,21),(17,12),(257,6),(117163,3),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_2 : Cand7 1141967133868035 3721465127397413353604089173229266064190401278733065239289154562756173610687255859375 :=
  cand7 _ _ [(3,30),(5,22),(17,12),(257,6),(117163,2),(148727,3)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_3 : Cand7 1141967133868035 2126880363543809362498723027590737495250923562583193000192151645863056182861328125 :=
  cand7 _ _ [(3,30),(5,23),(17,13),(257,6),(117163,2),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_4 : Cand7 1141967133868035 76944356244928789543820452906422441155071762062388609876029744006388512132167816162109375 :=
  cand7 _ _ [(3,31),(5,22),(17,11),(257,6),(117163,3),(148727,3)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_5 : Cand7 1141967133868035 2586764886164878923928420962784916025841701979546034340638543909525120258331298828125 :=
  cand7 _ _ [(3,31),(5,23),(17,11),(257,6),(117163,3),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_6 : Cand7 1141967133868035 46166613746957273726292271743853464693043057237433165925617846403833107279300689697265625 :=
  cand7 _ _ [(3,32),(5,21),(17,11),(257,6),(117163,3),(148727,3)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_7 : Cand7 1141967133868035 79775829089324866013952502492286810236958089049199699065292694169754708766937255859375 :=
  cand7 _ _ [(3,32),(5,21),(17,11),(257,7),(117163,3),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_8 : Cand7 1141967133868035 1970187420386865893084517797591964386924330088741034538447199474400327205657958984375 :=
  cand7 _ _ [(3,32),(5,22),(17,11),(257,6),(117163,2),(148727,3)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_9 : Cand7 1141967133868035 1552058931698927354357052577670949615505021187727620604383126345715072154998779296875 :=
  cand7 _ _ [(3,32),(5,22),(17,11),(257,6),(117163,3),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_10 : Cand7 1141967133868035 931235359019356412614231546602569769303012712636572362629875807429043292999267578125 :=
  cand7 _ _ [(3,33),(5,21),(17,11),(257,6),(117163,3),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_11 : Cand7 1141967133868035 156966486739654730669393723929101779956346394607272764147100677773032564749622344970703125 :=
  cand7 _ _ [(3,32),(5,20),(17,12),(257,6),(117163,3),(148727,3)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_12 : Cand7 1141967133868035 17941801250439600216367527797876177555238044930131294186668940556466234111785888671875 :=
  cand7 _ _ [(3,32),(5,20),(17,13),(257,6),(117163,3),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok6_13 : Cand7 1141967133868035 3166200220665811802888387258448737215630243222964346032941577745258747196197509765625 :=
  cand7 _ _ [(3,33),(5,20),(17,12),(257,6),(117163,3),(148727,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 2400000 in
private lemma cover6 (d : ℕ) (hd : Hyp7 1141967133868035 d) : Leads7 cands6 d := by
  have hh : ∀ p ∈ ({3,5,17,257,117163,148727} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact smp3
    · exact smp5
    · exact smp17
    · exact smp257
    · exact prime7c
    · exact prime7d
  obtain ⟨hR,hb⟩ := root7 1141967133868035 1141967133868032 {3,5,17,257,117163,148727} hh (by decide) (by decide)
  have m0 : 3^30 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(3,30)] (by decide) (c7 smp3 e7) (by decide) (c7 hn e7) (by decide)
  have m1 : 5^20 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(5,20)] (by decide) (c7 smp5 e7) (by decide) (c7 hn e7) (by decide)
  have m2 : 17^11 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(17,11)] (by decide) (c7 smp17 e7) (by decide) (c7 hn e7) (by decide)
  have m3 : 257^6 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(257,6)] (by decide) (c7 smp257 e7) (by decide) (c7 hn e7) (by decide)
  have m4 : 117163^2 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(117163,2)] (by decide) (c7 prime7c e7) (by decide) (c7 hn e7) (by decide)
  have m5 : 148727^2 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(148727,2)] (by decide) (c7 prime7d e7) (by decide) (c7 hn e7) (by decide)
  by_cases v0 : 5^21 ∣ d
  · by_cases v1 : 3^31 ∣ d
    · by_cases v2 : 17^12 ∣ d
      · exact hit7 d cands6 [(3,31),(5,21),(17,12),(257,6),(117163,2),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v1 (c7 v0 (c7 v2 (c7 m3 (c7 m4 (c7 m5 e7)))))) (by decide)
      · by_cases v3 : 3^32 ∣ d
        · by_cases v4 : 5^22 ∣ d
          · by_cases v5 : 117163^3 ∣ d
            · exact hit7 d cands6 [(3,32),(5,22),(17,11),(257,6),(117163,3),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v3 (c7 v4 (c7 m2 (c7 m3 (c7 v5 (c7 m5 e7)))))) (by decide)
            · by_cases v6 : 148727^3 ∣ d
              · exact hit7 d cands6 [(3,32),(5,22),(17,11),(257,6),(117163,2),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v3 (c7 v4 (c7 m2 (c7 m3 (c7 m4 (c7 v6 e7)))))) (by decide)
              · exact False.elim (deny7 _ _ d hR hb hd [(17,12),(117163,3),(148727,3)] (by decide) (c7 smp17 (c7 prime7c (c7 prime7d e7))) (by decide) (c7 v2 (c7 v5 (c7 v6 e7))) (by decide))
          · by_cases v5 : 117163^3 ∣ d
            · by_cases v6 : 3^33 ∣ d
              · exact hit7 d cands6 [(3,33),(5,21),(17,11),(257,6),(117163,3),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v6 (c7 v0 (c7 m2 (c7 m3 (c7 v5 (c7 m5 e7)))))) (by decide)
              · by_cases v7 : 257^7 ∣ d
                · exact hit7 d cands6 [(3,32),(5,21),(17,11),(257,7),(117163,3),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v3 (c7 v0 (c7 m2 (c7 v7 (c7 v5 (c7 m5 e7)))))) (by decide)
                · by_cases v8 : 148727^3 ∣ d
                  · exact hit7 d cands6 [(3,32),(5,21),(17,11),(257,6),(117163,3),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v3 (c7 v0 (c7 m2 (c7 m3 (c7 v5 (c7 v8 e7)))))) (by decide)
                  · exact False.elim (deny7 _ _ d hR hb hd [(3,33),(5,22),(17,12),(257,7),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7d e7))))) (by decide) (c7 v6 (c7 v4 (c7 v2 (c7 v7 (c7 v8 e7))))) (by decide))
            · exact False.elim (deny7 _ _ d hR hb hd [(5,22),(17,12),(117163,3)] (by decide) (c7 smp5 (c7 smp17 (c7 prime7c e7))) (by decide) (c7 v4 (c7 v2 (c7 v5 e7))) (by decide))
        · by_cases v4 : 5^22 ∣ d
          · by_cases v5 : 117163^3 ∣ d
            · by_cases v6 : 5^23 ∣ d
              · exact hit7 d cands6 [(3,31),(5,23),(17,11),(257,6),(117163,3),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v1 (c7 v6 (c7 m2 (c7 m3 (c7 v5 (c7 m5 e7)))))) (by decide)
              · by_cases v7 : 148727^3 ∣ d
                · exact hit7 d cands6 [(3,31),(5,22),(17,11),(257,6),(117163,3),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v1 (c7 v4 (c7 m2 (c7 m3 (c7 v5 (c7 v7 e7)))))) (by decide)
                · exact False.elim (deny7 _ _ d hR hb hd [(3,32),(5,23),(17,12),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 prime7d e7)))) (by decide) (c7 v3 (c7 v6 (c7 v2 (c7 v7 e7)))) (by decide))
            · exact False.elim (deny7 _ _ d hR hb hd [(3,32),(17,12),(117163,3)] (by decide) (c7 smp3 (c7 smp17 (c7 prime7c e7))) (by decide) (c7 v3 (c7 v2 (c7 v5 e7))) (by decide))
          · exact False.elim (deny7 _ _ d hR hb hd [(3,32),(5,22),(17,12)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 e7))) (by decide) (c7 v3 (c7 v4 (c7 v2 e7))) (by decide))
    · by_cases v2 : 17^12 ∣ d
      · by_cases v3 : 117163^3 ∣ d
        · exact hit7 d cands6 [(3,30),(5,21),(17,12),(257,6),(117163,3),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 m0 (c7 v0 (c7 v2 (c7 m3 (c7 v3 (c7 m5 e7)))))) (by decide)
        · by_cases v4 : 5^22 ∣ d
          · by_cases v5 : 148727^3 ∣ d
            · exact hit7 d cands6 [(3,30),(5,22),(17,12),(257,6),(117163,2),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 m0 (c7 v4 (c7 v2 (c7 m3 (c7 m4 (c7 v5 e7)))))) (by decide)
            · by_cases v6 : 5^23 ∣ d
              · by_cases v7 : 17^13 ∣ d
                · exact hit7 d cands6 [(3,30),(5,23),(17,13),(257,6),(117163,2),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 m0 (c7 v6 (c7 v7 (c7 m3 (c7 m4 (c7 m5 e7)))))) (by decide)
                · exact False.elim (deny7 _ _ d hR hb hd [(3,31),(17,13),(117163,3),(148727,3)] (by decide) (c7 smp3 (c7 smp17 (c7 prime7c (c7 prime7d e7)))) (by decide) (c7 v1 (c7 v7 (c7 v3 (c7 v5 e7)))) (by decide))
              · exact False.elim (deny7 _ _ d hR hb hd [(3,31),(5,23),(117163,3),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 prime7c (c7 prime7d e7)))) (by decide) (c7 v1 (c7 v6 (c7 v3 (c7 v5 e7)))) (by decide))
          · exact False.elim (deny7 _ _ d hR hb hd [(3,31),(5,22),(117163,3)] (by decide) (c7 smp3 (c7 smp5 (c7 prime7c e7))) (by decide) (c7 v1 (c7 v4 (c7 v3 e7))) (by decide))
      · exact False.elim (deny7 _ _ d hR hb hd [(3,31),(17,12)] (by decide) (c7 smp3 (c7 smp17 e7)) (by decide) (c7 v1 (c7 v2 e7)) (by decide))
  · by_cases v1 : 3^32 ∣ d
    · by_cases v2 : 17^12 ∣ d
      · by_cases v3 : 117163^3 ∣ d
        · by_cases v4 : 3^33 ∣ d
          · exact hit7 d cands6 [(3,33),(5,20),(17,12),(257,6),(117163,3),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v4 (c7 m1 (c7 v2 (c7 m3 (c7 v3 (c7 m5 e7)))))) (by decide)
          · by_cases v5 : 17^13 ∣ d
            · exact hit7 d cands6 [(3,32),(5,20),(17,13),(257,6),(117163,3),(148727,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v1 (c7 m1 (c7 v5 (c7 m3 (c7 v3 (c7 m5 e7)))))) (by decide)
            · by_cases v6 : 148727^3 ∣ d
              · exact hit7 d cands6 [(3,32),(5,20),(17,12),(257,6),(117163,3),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp257 (c7 prime7c (c7 prime7d e7)))))) (c7 v1 (c7 m1 (c7 v2 (c7 m3 (c7 v3 (c7 v6 e7)))))) (by decide)
              · exact False.elim (deny7 _ _ d hR hb hd [(3,33),(5,21),(17,13),(148727,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 prime7d e7)))) (by decide) (c7 v4 (c7 v0 (c7 v5 (c7 v6 e7)))) (by decide))
        · exact False.elim (deny7 _ _ d hR hb hd [(5,21),(117163,3)] (by decide) (c7 smp5 (c7 prime7c e7)) (by decide) (c7 v0 (c7 v3 e7)) (by decide))
      · exact False.elim (deny7 _ _ d hR hb hd [(5,21),(17,12)] (by decide) (c7 smp5 (c7 smp17 e7)) (by decide) (c7 v0 (c7 v2 e7)) (by decide))
    · exact False.elim (deny7 _ _ d hR hb hd [(3,32),(5,21)] (by decide) (c7 smp3 (c7 smp5 e7)) (by decide) (c7 v1 (c7 v0 e7)) (by decide))

set_option maxHeartbeats 1200000 in
private lemma equiv6 (n : ℕ) : 2 ≤ n ∧ prim n ∧ rad n = 1141967133868035 ↔ n ∈ cands6 :=
  class7 _ cands6
    (c7 ok6_0 (c7 ok6_1 (c7 ok6_2 (c7 ok6_3 (c7 ok6_4 (c7 ok6_5 (c7 ok6_6 (c7 ok6_7 (c7 ok6_8 (c7 ok6_9 (c7 ok6_10 (c7 ok6_11 (c7 ok6_12 (c7 ok6_13 e7))))))))))))))
    (by decide) cover6 n

private def cands7 : List ℕ := [2829687208580499442421860129558146889684187131348836698008672897951126189507257761684824545788130918762513871244462374336838708134028391796164214611053466796875,
    40279961383067865804830096399019406972177623724627160894551235302099348919620940607117031336109023304977278476093241929363567824544529259998035344572854228317737579345703125,
    1974178881121179107640397992443387228215769123020043762047072316481534887304122872027065652592657268150272919027869959387335827584840235450857962132431566715240478515625,
    1664799307714860505291527709556709753430863428943565590661769221627912574826769983124571774438683690538612327582158696901506773285520037173409946262836456298828125,
    80174470909780817535286037004147495207718635388217039776912398775281908702705636581070028797330376031604559685259767272877096730464137767557986080646514892578125,
    23580726738170828686848834412984557414034892761240305816738940816259384912560481347373537881567757656354282260370519786140322567783569931634701788425445556640625]

private lemma ok7_0 : Cand7 3658018932844533311864835 2829687208580499442421860129558146889684187131348836698008672897951126189507257761684824545788130918762513871244462374336838708134028391796164214611053466796875 :=
  cand7 _ _ [(3,51),(5,34),(17,19),(353,9),(929,8),(104499937,3),(418600093,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok7_1 : Cand7 3658018932844533311864835 40279961383067865804830096399019406972177623724627160894551235302099348919620940607117031336109023304977278476093241929363567824544529259998035344572854228317737579345703125 :=
  cand7 _ _ [(3,50),(5,34),(17,21),(353,10),(929,8),(104499937,3),(418600093,3)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok7_2 : Cand7 3658018932844533311864835 1974178881121179107640397992443387228215769123020043762047072316481534887304122872027065652592657268150272919027869959387335827584840235450857962132431566715240478515625 :=
  cand7 _ _ [(3,50),(5,35),(17,19),(353,9),(929,8),(104499937,3),(418600093,3)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok7_3 : Cand7 3658018932844533311864835 1664799307714860505291527709556709753430863428943565590661769221627912574826769983124571774438683690538612327582158696901506773285520037173409946262836456298828125 :=
  cand7 _ _ [(3,50),(5,35),(17,19),(353,10),(929,8),(104499937,3),(418600093,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok7_4 : Cand7 3658018932844533311864835 80174470909780817535286037004147495207718635388217039776912398775281908702705636581070028797330376031604559685259767272877096730464137767557986080646514892578125 :=
  cand7 _ _ [(3,50),(5,35),(17,20),(353,9),(929,8),(104499937,3),(418600093,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma ok7_5 : Cand7 3658018932844533311864835 23580726738170828686848834412984557414034892761240305816738940816259384912560481347373537881567757656354282260370519786140322567783569931634701788425445556640625 :=
  cand7 _ _ [(3,50),(5,36),(17,19),(353,9),(929,8),(104499937,3),(418600093,2)] (by decide)
    (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 2400000 in
private lemma cover7 (d : ℕ) (hd : Hyp7 3658018932844533311864835 d) : Leads7 cands7 d := by
  have hh : ∀ p ∈ ({3,5,17,353,929,104499937,418600093} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact smp3
    · exact smp5
    · exact smp17
    · exact smp353
    · exact smp929
    · exact prime7a
    · exact prime7b
  obtain ⟨hR,hb⟩ := root7 3658018932844533311864835 3658018932844533311864832 {3,5,17,353,929,104499937,418600093} hh (by decide) (by decide)
  have m0 : 3^50 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(3,50)] (by decide) (c7 smp3 e7) (by decide) (c7 hn e7) (by decide)
  have m1 : 5^34 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(5,34)] (by decide) (c7 smp5 e7) (by decide) (c7 hn e7) (by decide)
  have m2 : 17^19 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(17,19)] (by decide) (c7 smp17 e7) (by decide) (c7 hn e7) (by decide)
  have m3 : 353^9 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(353,9)] (by decide) (c7 smp353 e7) (by decide) (c7 hn e7) (by decide)
  have m4 : 929^8 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(929,8)] (by decide) (c7 smp929 e7) (by decide) (c7 hn e7) (by decide)
  have m5 : 104499937^3 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(104499937,3)] (by decide) (c7 prime7a e7) (by decide) (c7 hn e7) (by decide)
  have m6 : 418600093^2 ∣ d := by
    by_contra hn
    exact deny7 _ _ d hR hb hd [(418600093,2)] (by decide) (c7 prime7b e7) (by decide) (c7 hn e7) (by decide)
  by_cases v0 : 3^51 ∣ d
  · exact hit7 d cands7 [(3,51),(5,34),(17,19),(353,9),(929,8),(104499937,3),(418600093,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (c7 v0 (c7 m1 (c7 m2 (c7 m3 (c7 m4 (c7 m5 (c7 m6 e7))))))) (by decide)
  · by_cases v1 : 5^35 ∣ d
    · by_cases v2 : 5^36 ∣ d
      · exact hit7 d cands7 [(3,50),(5,36),(17,19),(353,9),(929,8),(104499937,3),(418600093,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (c7 m0 (c7 v2 (c7 m2 (c7 m3 (c7 m4 (c7 m5 (c7 m6 e7))))))) (by decide)
      · by_cases v3 : 17^20 ∣ d
        · exact hit7 d cands7 [(3,50),(5,35),(17,20),(353,9),(929,8),(104499937,3),(418600093,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (c7 m0 (c7 v1 (c7 v3 (c7 m3 (c7 m4 (c7 m5 (c7 m6 e7))))))) (by decide)
        · by_cases v4 : 353^10 ∣ d
          · exact hit7 d cands7 [(3,50),(5,35),(17,19),(353,10),(929,8),(104499937,3),(418600093,2)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (c7 m0 (c7 v1 (c7 m2 (c7 v4 (c7 m4 (c7 m5 (c7 m6 e7))))))) (by decide)
          · by_cases v5 : 418600093^3 ∣ d
            · exact hit7 d cands7 [(3,50),(5,35),(17,19),(353,9),(929,8),(104499937,3),(418600093,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (c7 m0 (c7 v1 (c7 m2 (c7 m3 (c7 m4 (c7 m5 (c7 v5 e7))))))) (by decide)
            · exact False.elim (deny7 _ _ d hR hb hd [(3,51),(5,36),(17,20),(353,10),(418600093,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 prime7b e7))))) (by decide) (c7 v0 (c7 v2 (c7 v3 (c7 v4 (c7 v5 e7))))) (by decide))
    · by_cases v2 : 17^21 ∣ d
      · by_cases v3 : 353^10 ∣ d
        · by_cases v4 : 418600093^3 ∣ d
          · exact hit7 d cands7 [(3,50),(5,34),(17,21),(353,10),(929,8),(104499937,3),(418600093,3)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 (c7 smp353 (c7 smp929 (c7 prime7a (c7 prime7b e7))))))) (c7 m0 (c7 m1 (c7 v2 (c7 v3 (c7 m4 (c7 m5 (c7 v4 e7))))))) (by decide)
          · exact False.elim (deny7 _ _ d hR hb hd [(3,51),(5,35),(418600093,3)] (by decide) (c7 smp3 (c7 smp5 (c7 prime7b e7))) (by decide) (c7 v0 (c7 v1 (c7 v4 e7))) (by decide))
        · exact False.elim (deny7 _ _ d hR hb hd [(3,51),(5,35),(353,10)] (by decide) (c7 smp3 (c7 smp5 (c7 smp353 e7))) (by decide) (c7 v0 (c7 v1 (c7 v3 e7))) (by decide))
      · exact False.elim (deny7 _ _ d hR hb hd [(3,51),(5,35),(17,21)] (by decide) (c7 smp3 (c7 smp5 (c7 smp17 e7))) (by decide) (c7 v0 (c7 v1 (c7 v2 e7))) (by decide))

set_option maxHeartbeats 1200000 in
private lemma equiv7 (n : ℕ) : 2 ≤ n ∧ prim n ∧ rad n = 3658018932844533311864835 ↔ n ∈ cands7 :=
  class7 _ cands7
    (c7 ok7_0 (c7 ok7_1 (c7 ok7_2 (c7 ok7_3 (c7 ok7_4 (c7 ok7_5 e7))))))
    (by decide) cover7 n



theorem Conjectures.OddPerfect.ZelinskyZ07 : (open scoped Classical in
let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
({n : ℕ | 2 ≤ n ∧ prim n ∧ rad n = 1141967133868035} =
  {15013273154426889617638044900640499966477107500587244707238717500209808349609375,
    586333374197372556090442084897914299190785782030434450544736619492360591888427734375,
    3721465127397413353604089173229266064190401278733065239289154562756173610687255859375,
    2126880363543809362498723027590737495250923562583193000192151645863056182861328125,
    76944356244928789543820452906422441155071762062388609876029744006388512132167816162109375,
    2586764886164878923928420962784916025841701979546034340638543909525120258331298828125,
    46166613746957273726292271743853464693043057237433165925617846403833107279300689697265625,
    79775829089324866013952502492286810236958089049199699065292694169754708766937255859375,
    1970187420386865893084517797591964386924330088741034538447199474400327205657958984375,
    1552058931698927354357052577670949615505021187727620604383126345715072154998779296875,
    931235359019356412614231546602569769303012712636572362629875807429043292999267578125,
    156966486739654730669393723929101779956346394607272764147100677773032564749622344970703125,
    17941801250439600216367527797876177555238044930131294186668940556466234111785888671875,
    3166200220665811802888387258448737215630243222964346032941577745258747196197509765625}) ∧
 ({n : ℕ | 2 ≤ n ∧ prim n ∧ rad n = 3658018932844533311864835} =
  {2829687208580499442421860129558146889684187131348836698008672897951126189507257761684824545788130918762513871244462374336838708134028391796164214611053466796875,
    40279961383067865804830096399019406972177623724627160894551235302099348919620940607117031336109023304977278476093241929363567824544529259998035344572854228317737579345703125,
    1974178881121179107640397992443387228215769123020043762047072316481534887304122872027065652592657268150272919027869959387335827584840235450857962132431566715240478515625,
    1664799307714860505291527709556709753430863428943565590661769221627912574826769983124571774438683690538612327582158696901506773285520037173409946262836456298828125,
    80174470909780817535286037004147495207718635388217039776912398775281908702705636581070028797330376031604559685259767272877096730464137767557986080646514892578125,
    23580726738170828686848834412984557414034892761240305816738940816259384912560481347373537881567757656354282260370519786140322567783569931634701788425445556640625})) := by
  intro σ pr r
  constructor
  · apply Set.ext
    intro n
    change 2 ≤ n ∧ prim n ∧ rad n = 1141967133868035 ↔ _
    simpa only [cands6, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] using equiv6 n
  · apply Set.ext
    intro n
    change 2 ≤ n ∧ prim n ∧ rad n = 3658018932844533311864835 ↔ _
    simpa only [cands7, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] using equiv7 n
