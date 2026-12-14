import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes

namespace AlpogeAquilaHingeAux

open Finset

/-! ## Section 4: 2-dimensional Selberg Lambda^2 upper bound sieve -/

def nu (M d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, if p ∣ M then 1 else 2

noncomputable def gfun (M d : ℕ) : ℝ :=
  (nu M d : ℝ) / (d : ℝ)

noncomputable def hfun (M d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors,
    (if p ∣ M then (1 : ℝ) else 2) / ((p : ℝ) - if p ∣ M then 1 else 2)

noncomputable def hstar (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors,
    (if p = 2 then (1 : ℝ) else 2 / ((p : ℝ) - 2))

private lemma nu_one (M : ℕ) : nu M 1 = 1 := by simp [nu]

private lemma nu_prime (M p : ℕ) (hp : Nat.Prime p) :
    nu M p = if p ∣ M then 1 else 2 := by
  simp [nu, hp.primeFactors]

private lemma nu_mul_of_coprime {M a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    nu M (a * b) = nu M a * nu M b := by
  unfold nu
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma nu_pos (M d : ℕ) : 0 < nu M d := by
  unfold nu
  refine Finset.prod_pos fun p _ => ?_
  split_ifs <;> omega

private lemma nu_le_self {M d : ℕ} (_hM : Even M) (hd : Squarefree d) :
    nu M d ≤ d := by
  calc
    nu M d = ∏ p ∈ d.primeFactors, if p ∣ M then 1 else 2 := rfl
    _ ≤ ∏ p ∈ d.primeFactors, p := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      split_ifs with h
      · exact hpr.pos
      · exact hpr.two_le
    _ = d := Nat.prod_primeFactors_of_squarefree hd

private lemma gfun_one (M : ℕ) : gfun M 1 = 1 := by simp [gfun, nu_one]

private lemma hfun_one (M : ℕ) : hfun M 1 = 1 := by simp [hfun]

private lemma gfun_pos {M d : ℕ} (hd : d ≠ 0) : 0 < gfun M d :=
  div_pos (by exact_mod_cast nu_pos M d) (by exact_mod_cast Nat.pos_of_ne_zero hd)

private lemma hfun_pos {M d : ℕ} (hM : Even M) : 0 < hfun M d := by
  unfold hfun
  refine Finset.prod_pos fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  split_ifs with h
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    exact div_pos zero_lt_one (by linarith)
  · have hne2 : p ≠ 2 := fun h2 => h (h2 ▸ even_iff_two_dvd.mp hM)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by have := hpr.two_le; omega
      exact_mod_cast this
    exact div_pos (by norm_num) (by linarith)

private lemma gfun_mul_of_coprime {M a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    gfun M (a * b) = gfun M a * gfun M b := by
  unfold gfun
  rw [nu_mul_of_coprime ha hb hcop, Nat.cast_mul, Nat.cast_mul]
  ring

private lemma hfun_mul_of_coprime {M a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    hfun M (a * b) = hfun M a * hfun M b := by
  unfold hfun
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff, ne_eq,
    Nat.gcd_eq_zero_iff, ha, hb, and_self, not_false_eq_true, and_true]
  tauto

private lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, hlcm0, not_false_eq_true,
    ha, hb, and_true]
  constructor
  · rintro ⟨hp, hd⟩
    have hmul : p ∣ a * b := hd.trans (by rw [← Nat.gcd_mul_lcm a b]; exact dvd_mul_left _ _)
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact Or.inl ⟨hp, h1⟩
    · exact Or.inr ⟨hp, h2⟩
  · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
    · exact ⟨hp, h1.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, h2.trans (Nat.dvd_lcm_right a b)⟩

private lemma gfun_lcm_eq {M a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gfun M (Nat.lcm a b) = gfun M a * gfun M b * (1 / gfun M (Nat.gcd a b)) := by
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hgcd0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  have hnu : nu M (Nat.lcm a b) * nu M (Nat.gcd a b) = nu M a * nu M b := by
    unfold nu
    rw [primeFactors_lcm ha hb, primeFactors_gcd ha hb]
    exact Finset.prod_union_inter
  have hmul : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  have hnuR : (nu M (Nat.lcm a b) : ℝ) * (nu M (Nat.gcd a b) : ℝ) = (nu M a : ℝ) * (nu M b : ℝ) := by
    exact_mod_cast hnu
  have hmulR : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast hmul
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hlR : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast hlcm0
  have hgR : (Nat.gcd a b : ℝ) ≠ 0 := by exact_mod_cast hgcd0
  have hngR : (nu M (Nat.gcd a b) : ℝ) ≠ 0 := by exact_mod_cast (nu_pos M (Nat.gcd a b)).ne'
  unfold gfun
  field_simp
  linear_combination (a : ℝ) * (b : ℝ) * hnuR - (nu M a : ℝ) * (nu M b : ℝ) * hmulR

private lemma sum_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) (F : ℕ → ℝ) :
    ∑ m ∈ d.divisors, F m = ∑ A ∈ d.primeFactors.powerset, F (∏ p ∈ A, p) := by
  classical
  symm
  refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ ?_
  · intro A hA
    have hsub := Finset.mem_powerset.mp hA
    have hpr : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    exact Nat.mem_divisors.mpr ⟨prod_primes_dvd_of_all_dvd A hpr
      (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp)), hd.ne_zero⟩
  · intro A hA B hB hEq
    have hprA : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
    have hprB : ∀ p ∈ B, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hB hp)
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod (hprA p hp) B (hEq ▸ Finset.dvd_prod_of_mem _ hp)
      exact ((Nat.prime_dvd_prime_iff_eq (hprA p hp) (hprB q hq)).mp hpq) ▸ hq
    · intro hp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod (hprB p hp) A (hEq.symm ▸ Finset.dvd_prod_of_mem _ hp)
      exact ((Nat.prime_dvd_prime_iff_eq (hprB p hp) (hprA q hq)).mp hpq) ▸ hq
  · intro m hm
    have hmd := (Nat.mem_divisors.mp hm).1
    have hmsq : Squarefree m := hd.squarefree_of_dvd hmd
    exact ⟨m.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hmd hd.ne_zero),
      Nat.prod_primeFactors_of_squarefree hmsq⟩
  · intro _ _; rfl

private lemma primeFactors_prod_primes (A : Finset ℕ) (hpr : ∀ p ∈ A, Nat.Prime p) :
    (∏ p ∈ A, p).primeFactors = A := by
  have hne : ∏ p ∈ A, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hpr p hp).ne_zero
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hne]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp A hd
    exact ((Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hpq) ▸ hq
  · intro hp
    exact ⟨hpr p hp, Finset.dvd_prod_of_mem _ hp⟩

lemma one_div_gfun_eq_sum_inv_hfun {M d : ℕ} (_hM : Even M) (hd : Squarefree d) :
    1 / gfun M d = ∑ m ∈ d.divisors, 1 / hfun M m := by
  classical
  rw [sum_divisors_of_squarefree hd]
  have hprod_eq : 1 / gfun M d = ∏ p ∈ d.primeFactors,
      (1 + ((p : ℝ) - if p ∣ M then 1 else 2) / (if p ∣ M then (1 : ℝ) else 2)) := by
    unfold gfun nu
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
    rw [one_div_div, hd_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    split_ifs <;> ring
  rw [hprod_eq, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hpr : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
  unfold hfun
  rw [primeFactors_prod_primes A hpr, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => by rw [inv_div]

private lemma hfun_div_gfun_eq_sum_hfun {M d : ℕ} (hM : Even M) (hd : Squarefree d) :
    hfun M d / gfun M d = ∑ e ∈ d.divisors, hfun M e := by
  classical
  rw [sum_divisors_of_squarefree hd]
  have hprod_eq : hfun M d / gfun M d = ∏ p ∈ d.primeFactors,
      (1 + (if p ∣ M then (1 : ℝ) else 2) / ((p : ℝ) - if p ∣ M then 1 else 2)) := by
    unfold hfun gfun nu
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
    rw [hd_prod, Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    split_ifs with h
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    · have hne2 : p ≠ 2 := fun h2 => h (h2 ▸ even_iff_two_dvd.mp hM)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have : 3 ≤ p := by have := hpr.two_le; omega
        exact_mod_cast this
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp
      ring
  rw [hprod_eq, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hpr : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
  unfold hfun
  rw [primeFactors_prod_primes A hpr]

/-! ### CRT root count and congruence counting error -/

private def rootSet (N r d : ℕ) [NeZero d] : Finset (ZMod d) :=
  Finset.univ.filter (fun x : ZMod d => x * ((N : ZMod d) - (r : ZMod d) * x) = 0)

private lemma card_rootSet_prime {N r p : ℕ} (hcop : Nat.Coprime r N) (hp : Nat.Prime p)
    [NeZero p] :
    (rootSet N r p).card = if p ∣ N * r then 1 else 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases hdiv : p ∣ N * r
  · rw [ite_eq_left_iff.mpr (fun h => absurd hdiv h)]
    have hroot : rootSet N r p = {0} := by
      ext x
      simp only [rootSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hp.dvd_mul.mp hdiv with hN | hr
      · have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hN
        have hr0 : (r : ZMod p) ≠ 0 := by
          intro h
          have hrd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h
          exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrd hN)
        rw [hN0, zero_sub]
        constructor
        · intro hx
          rcases mul_eq_zero.mp hx with hx0 | h2
          · exact hx0
          · have : (r : ZMod p) * x = 0 := neg_eq_zero.mp h2
            exact (mul_eq_zero.mp this).resolve_left hr0
        · rintro rfl; simp
      · have hr0 : (r : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff r p).mpr hr
        have hN0 : (N : ZMod p) ≠ 0 := by
          intro h
          have hNd : p ∣ N := (ZMod.natCast_eq_zero_iff N p).mp h
          exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hr hNd)
        rw [hr0, zero_mul, sub_zero]
        constructor
        · intro hx
          exact (mul_eq_zero.mp hx).resolve_right hN0
        · rintro rfl; simp
    rw [hroot, Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hdiv)]
    have hN0 : (N : ZMod p) ≠ 0 := fun h => hdiv (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff N p).mp h) r)
    have hr0 : (r : ZMod p) ≠ 0 := fun h => hdiv (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff r p).mp h) N)
    let x1 : ZMod p := (N : ZMod p) * (r : ZMod p)⁻¹
    have hx1_ne : x1 ≠ 0 := mul_ne_zero hN0 (inv_ne_zero hr0)
    have hroot : rootSet N r p = {0, x1} := by
      ext x
      simp only [rootSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        rcases mul_eq_zero.mp hx with hx0 | h2
        · exact Or.inl hx0
        · right
          have heq : (r : ZMod p) * x = (N : ZMod p) := (sub_eq_zero.mp h2).symm
          calc x = (r : ZMod p)⁻¹ * ((r : ZMod p) * x) := by rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
            _ = (r : ZMod p)⁻¹ * (N : ZMod p) := by rw [heq]
            _ = x1 := mul_comm _ _
      · rintro (rfl | rfl)
        · simp
        · simp only [x1]
          rw [mul_comm (N : ZMod p) (r : ZMod p)⁻¹, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul,
            sub_self, mul_zero]
    rw [hroot, Finset.card_pair hx1_ne.symm]

private lemma card_rootSet_mul {N r a b : ℕ} [NeZero a] [NeZero b] [NeZero (a * b)]
    (hcop : Nat.Coprime a b) :
    (rootSet N r (a * b)).card = (rootSet N r a).card * (rootSet N r b).card := by
  classical
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    have hx0 : x * ((N : ZMod (a * b)) - (r : ZMod (a * b)) * x) = 0 := (Finset.mem_filter.mp hx).2
    have he0 := congrArg e hx0
    rw [map_mul, map_sub, map_mul, map_natCast, map_natCast, map_zero] at he0
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · exact congrArg Prod.fst he0
    · exact congrArg Prod.snd he0
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
    refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
    apply e.injective
    rw [map_mul, map_sub, map_mul, map_natCast, map_natCast, map_zero, e.apply_symm_apply]
    exact Prod.ext (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2

private lemma card_rootSet_eq_of_eq {N r a b : ℕ} (h : a = b) [NeZero a] [NeZero b] :
    (rootSet N r a).card = (rootSet N r b).card := by
  subst h; rfl

private lemma card_rootSet_prod_primes {N r : ℕ} (hcop : Nat.Coprime r N) (S : Finset ℕ)
    (hpr : ∀ p ∈ S, Nat.Prime p) :
    ∀ d, d = ∏ p ∈ S, p → [NeZero d] → (rootSet N r d).card = nu (N * r) d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d hd _
    simp only [Finset.prod_empty] at hd
    subst hd
    have h1 : rootSet N r 1 = Finset.univ := by
      ext x; simp [rootSet, Subsingleton.elim x 0]
    rw [h1, Finset.card_univ, ZMod.card, nu_one]
  | insert a t hat ih =>
    intro d hd _
    have ha_pr := hpr a (Finset.mem_insert_self a t)
    have ht_pr : ∀ p ∈ t, Nat.Prime p := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have ht0 : ∏ p ∈ t, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (ht_pr p hp).ne_zero
    have : NeZero a := ⟨ha_pr.ne_zero⟩
    have : NeZero (∏ p ∈ t, p) := ⟨ht0⟩
    have : NeZero (a * ∏ p ∈ t, p) := ⟨mul_ne_zero ha_pr.ne_zero ht0⟩
    have hcop_at : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes ha_pr (ht_pr q hq)).mpr (fun heq => hat (heq ▸ hq))
    have hdeq : d = a * ∏ p ∈ t, p := by rw [hd, Finset.prod_insert hat]
    rw [card_rootSet_eq_of_eq hdeq, hdeq, card_rootSet_mul hcop_at,
      nu_mul_of_coprime ha_pr.ne_zero ht0 hcop_at, card_rootSet_prime hcop ha_pr,
      nu_prime (N * r) a ha_pr, ih ht_pr _ rfl]

private lemma card_rootSet_eq_nu {N r d : ℕ} (hcop : Nat.Coprime r N) (hd : Squarefree d) [NeZero d] :
    (rootSet N r d).card = nu (N * r) d :=
  card_rootSet_prod_primes hcop d.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) d (Nat.prod_primeFactors_of_squarefree hd).symm

private lemma card_Icc_mod_sub_le (X d : ℕ) (hd : 0 < d) [NeZero d] (a : ZMod d) :
    |(((Finset.Icc 1 X).filter (fun q : ℕ => (q : ZMod d) = a)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  classical
  let r : ℕ := a.val
  have hr_lt : r < d := ZMod.val_lt a
  have hiff : ∀ q : ℕ, (q : ZMod d) = a ↔ q % d = r := by
    intro q
    constructor
    · intro h
      have h1 : (q : ZMod d).val = a.val := congrArg ZMod.val h
      rwa [ZMod.val_natCast] at h1
    · intro h
      calc (q : ZMod d) = ((q % d : ℕ) : ZMod d) := (ZMod.natCast_mod q d).symm
        _ = (a.val : ZMod d) := by rw [h]
        _ = a := ZMod.natCast_zmod_val a
  have hfilt : (Finset.Icc 1 X).filter (fun q : ℕ => (q : ZMod d) = a) =
      (Finset.Icc 1 X).filter (fun q : ℕ => q % d = r) :=
    Finset.filter_congr fun q _ => hiff q
  rw [hfilt]
  set k : ℕ := X / d
  set m : ℕ := X % d
  have hX : X = k * d + m := by dsimp [k, m]; have := Nat.div_add_mod X d; nlinarith
  have hm_lt : m < d := Nat.mod_lt X hd
  let S := (Finset.Icc 1 X).filter (fun q : ℕ => q % d = r)
  have hlow : k ≤ S.card := by
    let f : ℕ → ℕ := fun t => if r = 0 then (t + 1) * d else t * d + r
    have hmaps : ∀ t ∈ Finset.range k, f t ∈ S := by
      intro t ht
      have htk : t < k := Finset.mem_range.mp ht
      dsimp only [f, S]
      split_ifs with hr0
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, by simp [hr0]⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩,
          Nat.mul_add_mod_of_lt hr_lt⟩
    have hinj : Set.InjOn f (↑(Finset.range k) : Set ℕ) := by
      intro t1 _ t2 _ heq
      dsimp only [f] at heq
      split_ifs at heq with hr0
      · have : t1 + 1 = t2 + 1 := Nat.eq_of_mul_eq_mul_right hd heq
        omega
      · have : t1 * d = t2 * d := by omega
        exact Nat.eq_of_mul_eq_mul_right hd this
    calc k = (Finset.range k).card := (Finset.card_range k).symm
      _ ≤ S.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hup : S.card ≤ k + 1 := by
    let g : ℕ → ℕ := fun q => if r = 0 then q / d - 1 else q / d
    have hmaps : ∀ q ∈ S, g q ∈ Finset.range (k + 1) := by
      intro q hq
      obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqX⟩ := Finset.mem_Icc.mp hI
      rw [Finset.mem_range]
      dsimp only [g]
      have hdiv_le : q / d ≤ k := Nat.div_le_div_right hqX
      split_ifs with hr0
      · exact Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hdiv_le)
      · exact Nat.lt_succ_of_le hdiv_le
    have hinj : Set.InjOn g (↑S : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      obtain ⟨hI1, hmod1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hI2, hmod2⟩ := Finset.mem_filter.mp hq2
      have h1 : d * (q1 / d) + r = q1 := by rw [← hmod1]; exact Nat.div_add_mod q1 d
      have h2 : d * (q2 / d) + r = q2 := by rw [← hmod2]; exact Nat.div_add_mod q2 d
      dsimp only [g] at heq
      split_ifs at heq with hr0
      · have hpos1 : 1 ≤ q1 / d := by
          have hq1_ge : 1 ≤ q1 := (Finset.mem_Icc.mp hI1).1
          rcases Nat.eq_zero_or_pos (q1 / d) with h0 | hpos
          · rw [h0, mul_zero, hr0, add_zero] at h1; omega
          · exact hpos
        have hpos2 : 1 ≤ q2 / d := by
          have hq2_ge : 1 ≤ q2 := (Finset.mem_Icc.mp hI2).1
          rcases Nat.eq_zero_or_pos (q2 / d) with h0 | hpos
          · rw [h0, mul_zero, hr0, add_zero] at h2; omega
          · exact hpos
        have hdeq : q1 / d = q2 / d := by omega
        rw [← h1, ← h2, hdeq]
      · rw [← h1, ← h2, heq]
    calc S.card ≤ (Finset.range (k + 1)).card := Finset.card_le_card_of_injOn g hmaps hinj
      _ = k + 1 := Finset.card_range (k + 1)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hXdiv_lo : (k : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hdpos]
    have : k * d ≤ X := by omega
    exact_mod_cast this
  have hXdiv_hi : (X : ℝ) / (d : ℝ) < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hdpos]
    have : X < (k + 1) * d := by nlinarith
    exact_mod_cast this
  have hlowR : (k : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlow
  have hupR : (S.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hup
  rw [abs_le]
  constructor <;> linarith

private lemma card_Icc_div_poly_sub_le {N r X d : ℕ}
    (hN : Even N) (hcop : Nat.Coprime r N) (hd : Squarefree d) :
    |(((Finset.Icc 1 X).filter (fun q : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))).card : ℝ) -
        gfun (N * r) d * (X : ℝ)| ≤ (d : ℝ) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have : NeZero d := ⟨hd.ne_zero⟩
  let A := (Finset.Icc 1 X).filter (fun q : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))
  have hmem_iff : ∀ q : ℕ, (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)) ↔
      (q : ZMod d) ∈ rootSet N r d := by
    intro q
    simp only [rootSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  have hmaps : ∀ q ∈ A, (q : ZMod d) ∈ rootSet N r d := fun q hq =>
    (hmem_iff q).mp (Finset.mem_filter.mp hq).2
  have hcardA : A.card = ∑ a ∈ rootSet N r d, ((Finset.Icc 1 X).filter (fun q : ℕ => (q : ZMod d) = a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext q
    simp only [A, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hI, _⟩, hqa⟩
      exact ⟨hI, hqa⟩
    · rintro ⟨hI, hqa⟩
      exact ⟨⟨hI, (hmem_iff q).mpr (hqa.symm ▸ ha)⟩, hqa⟩
  have hg_eq : gfun (N * r) d * (X : ℝ) = ∑ _a ∈ rootSet N r d, (X : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_rootSet_eq_nu hcop hd]
    unfold gfun
    ring
  rw [hcardA, Nat.cast_sum, hg_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ a ∈ rootSet N r d, ((((Finset.Icc 1 X).filter (fun q : ℕ => (q : ZMod d) = a)).card : ℝ) - (X : ℝ) / (d : ℝ))|
        ≤ ∑ a ∈ rootSet N r d, |(((Finset.Icc 1 X).filter (fun q : ℕ => (q : ZMod d) = a)).card : ℝ) - (X : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ rootSet N r d, (1 : ℝ) := Finset.sum_le_sum fun a _ => card_Icc_mod_sub_le X d hd_pos a
    _ = ((rootSet N r d).card : ℝ) := by simp
    _ = (nu (N * r) d : ℝ) := by rw [card_rootSet_eq_nu hcop hd]
    _ ≤ (d : ℝ) := by exact_mod_cast nu_le_self (hN.mul_right r) hd

/-! ### Selberg weights, quadratic form, and denominator lower bound -/

noncomputable def Gfun (M D : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 D).filter Squarefree, hfun M m

noncomputable def Gstar (D : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 D).filter Squarefree, hstar m

private lemma one_le_Gfun {M D : ℕ} (hM : Even M) (hD : 1 ≤ D) : 1 ≤ Gfun M D := by
  unfold Gfun
  have h1mem : 1 ∈ (Finset.Icc 1 D).filter Squarefree :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hD⟩, squarefree_one⟩
  calc (1 : ℝ) = hfun M 1 := (hfun_one M).symm
    _ ≤ ∑ m ∈ (Finset.Icc 1 D).filter Squarefree, hfun M m :=
      Finset.single_le_sum (fun m _ => (hfun_pos hM).le) h1mem

noncomputable def selbergLam (M D d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) / (Gfun M D * gfun M d) *
    ∑ m ∈ ((Finset.Icc 1 D).filter Squarefree).filter (fun m => d ∣ m), hfun M m

private lemma selbergLam_one {M D : ℕ} (hM : Even M) (hD : 1 ≤ D) :
    selbergLam M D 1 = 1 := by
  unfold selbergLam
  have hGpos : 0 < Gfun M D := lt_of_lt_of_le zero_lt_one (one_le_Gfun hM hD)
  have hfilt : ((Finset.Icc 1 D).filter Squarefree).filter (fun m => 1 ∣ m) =
      (Finset.Icc 1 D).filter Squarefree := by
    ext m; simp
  rw [hfilt, gfun_one, mul_one]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one]
  change 1 / Gfun M D * Gfun M D = 1
  field_simp

private lemma abs_selbergLam_le_one {M D d : ℕ} (hM : Even M) (hD : 1 ≤ D)
    (hd : d ∈ (Finset.Icc 1 D).filter Squarefree) :
    |selbergLam M D d| ≤ 1 := by
  classical
  have hdsq : Squarefree d := (Finset.mem_filter.mp hd).2
  have hd0 : d ≠ 0 := hdsq.ne_zero
  have hGpos : 0 < Gfun M D := lt_of_lt_of_le zero_lt_one (one_le_Gfun hM hD)
  have hgpos : 0 < gfun M d := gfun_pos hd0
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    have h1 := squarefree_and_moebius_prod_primes d.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree hdsq] at h1
    rw [h1.2, abs_pow, abs_neg, abs_one, one_pow]
  let SqfD := (Finset.Icc 1 D).filter Squarefree
  let Kd := SqfD.filter (fun k => k ≤ D / d ∧ Nat.Coprime k d)
  have hsum_dvd : ∑ m ∈ SqfD.filter (fun m => d ∣ m), hfun M m =
      hfun M d * ∑ k ∈ Kd, hfun M k := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkS, hkle, hkcop⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkI, hksq⟩ := Finset.mem_filter.mp hkS
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hdk_le : d * k ≤ D := by
        have := Nat.mul_le_mul_left d hkle
        exact this.trans (Nat.mul_div_le D d)
      have hdk_sq : Squarefree (d * k) := (Nat.squarefree_mul hkcop.symm).mpr ⟨hdsq, hksq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdk_le⟩, hdk_sq⟩,
        dvd_mul_right d k⟩
    · intro k1 _ k2 _ heq
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) heq
    · intro m hm
      obtain ⟨hmS, hdm⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmI, hmsq⟩ := Finset.mem_filter.mp hmS
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      have hmD : m ≤ D := (Finset.mem_Icc.mp hmI).2
      let k := m / d
      have hdk : d * k = m := Nat.mul_div_cancel' hdm
      have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (Nat.pos_of_ne_zero hd0)
      have hkle : k ≤ D / d := Nat.div_le_div_right hmD
      have hksq : Squarefree k := hmsq.squarefree_of_dvd ⟨d, by rw [mul_comm, hdk]⟩
      have hkcop : Nat.Coprime k d := by
        have h1 : Squarefree (k * d) := by rwa [mul_comm, hdk]
        exact (Nat.squarefree_mul_iff.mp h1).1
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkle.trans (Nat.div_le_self D d)⟩, hksq⟩,
        hkle, hkcop⟩, hdk⟩
    · intro k hk
      obtain ⟨hkS, _, hkcop⟩ := Finset.mem_filter.mp hk
      have hk0 : k ≠ 0 := (Finset.mem_filter.mp hkS).2.ne_zero
      exact (hfun_mul_of_coprime hd0 hk0 hkcop.symm).symm
  have hprod_le : (hfun M d / gfun M d) * ∑ k ∈ Kd, hfun M k ≤ Gfun M D := by
    rw [hfun_div_gfun_eq_sum_hfun hM hdsq, Finset.sum_mul]
    have hmul_sum : ∑ e ∈ d.divisors, hfun M e * ∑ k ∈ Kd, hfun M k =
        ∑ ek ∈ d.divisors ×ˢ Kd, hfun M (ek.1 * ek.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hed : e ∣ d := (Nat.mem_divisors.mp he).1
      have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hd0 hed
      have hk0 : k ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.ne_zero
      have hcop_ek : Nat.Coprime e k := ((Finset.mem_filter.mp hk).2.2.coprime_dvd_right hed).symm
      exact (hfun_mul_of_coprime he0 hk0 hcop_ek).symm
    rw [hmul_sum]
    let mulMap : ℕ × ℕ → ℕ := fun ek => ek.1 * ek.2
    have hmaps : ∀ ek ∈ d.divisors ×ˢ Kd, mulMap ek ∈ SqfD := by
      intro ek hek
      obtain ⟨he, hk⟩ := Finset.mem_product.mp hek
      obtain ⟨hkS, hkle, hkcop⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkI, hksq⟩ := Finset.mem_filter.mp hkS
      have hed : ek.1 ∣ d := (Nat.mem_divisors.mp he).1
      have he1 : 1 ≤ ek.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd0 hed)
      have he_le_d : ek.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hed
      have hk1 : 1 ≤ ek.2 := (Finset.mem_Icc.mp hkI).1
      have hek_le : ek.1 * ek.2 ≤ D := by
        calc ek.1 * ek.2 ≤ d * (D / d) := Nat.mul_le_mul he_le_d hkle
          _ ≤ D := Nat.mul_div_le D d
      have hesq : Squarefree ek.1 := hdsq.squarefree_of_dvd hed
      have hcop_ek : Nat.Coprime ek.1 ek.2 := (hkcop.coprime_dvd_right hed).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [mulMap]; nlinarith, hek_le⟩,
        (Nat.squarefree_mul hcop_ek).mpr ⟨hesq, hksq⟩⟩
    have hinj : Set.InjOn mulMap (↑(d.divisors ×ˢ Kd) : Set (ℕ × ℕ)) := by
      intro x hx y hy heq
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      have hx1d : x.1 ∣ d := (Nat.mem_divisors.mp hx1).1
      have hy1d : y.1 ∣ d := (Nat.mem_divisors.mp hy1).1
      have hxcop : Nat.Coprime x.2 d := (Finset.mem_filter.mp hx2).2.2
      have hycop : Nat.Coprime y.2 d := (Finset.mem_filter.mp hy2).2.2
      have hgcdx : Nat.gcd (x.1 * x.2) d = x.1 := by
        rw [hxcop.gcd_mul_right_cancel, Nat.gcd_eq_left hx1d]
      have hgcdy : Nat.gcd (y.1 * y.2) d = y.1 := by
        rw [hycop.gcd_mul_right_cancel, Nat.gcd_eq_left hy1d]
      have h1 : x.1 = y.1 := by rw [← hgcdx, ← hgcdy]; exact congrArg (fun t => Nat.gcd t d) heq
      have hx1pos : 0 < x.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd0 hx1d)
      have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1pos (by simpa [mulMap, h1] using heq)
      exact Prod.ext h1 h2
    calc
      ∑ ek ∈ d.divisors ×ˢ Kd, hfun M (ek.1 * ek.2)
          = ∑ m ∈ (d.divisors ×ˢ Kd).image mulMap, hfun M m := (Finset.sum_image hinj).symm
      _ ≤ ∑ m ∈ SqfD, hfun M m := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => (hfun_pos hM).le)
            intro m hm
            obtain ⟨ek, hek, rfl⟩ := Finset.mem_image.mp hm
            exact hmaps ek hek
  unfold selbergLam
  rw [abs_mul, abs_div, hmu, abs_of_pos (mul_pos hGpos hgpos),
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => (hfun_pos hM).le), hsum_dvd]
  have hrew : 1 / (Gfun M D * gfun M d) * (hfun M d * ∑ k ∈ Kd, hfun M k) =
      ((hfun M d / gfun M d) * ∑ k ∈ Kd, hfun M k) / Gfun M D := by ring
  rw [hrew, div_le_one hGpos]
  exact hprod_le

private lemma moebius_sum_between {m k : ℕ} (hk : Squarefree k) (hmk : m ∣ k) :
    ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
      if m = k then (ArithmeticFunction.moebius m : ℝ) else 0 := by
  classical
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hk.ne_zero hmk
  let q := k / m
  have hmq : m * q = k := Nat.mul_div_cancel' hmk
  have hcop : Nat.Coprime m q := (Nat.squarefree_mul_iff.mp (hmq.symm ▸ hk)).1
  have hsum : ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
      (ArithmeticFunction.moebius m : ℝ) * ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℝ) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun e _ => m * e) ?_ ?_ ?_ ?_
    · intro e he
      have heq : e ∣ q := (Nat.mem_divisors.mp he).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmq ▸ mul_dvd_mul_left m heq, hk.ne_zero⟩,
        dvd_mul_right m e⟩
    · intro e1 _ e2 _ heq
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) heq
    · intro d hd
      obtain ⟨hdv, hmd⟩ := Finset.mem_filter.mp hd
      have hdk : d ∣ k := (Nat.mem_divisors.mp hdv).1
      refine ⟨d / m, Nat.mem_divisors.mpr ⟨?_, ne_zero_of_dvd_ne_zero hk.ne_zero ⟨m, by rw [mul_comm, hmq]⟩⟩,
        Nat.mul_div_cancel' hmd⟩
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hm0)).mp (by rw [Nat.mul_div_cancel' hmd, hmq]; exact hdk)
    · intro e he
      have heq : e ∣ q := (Nat.mem_divisors.mp he).1
      have hcop_me : Nat.Coprime m e := hcop.coprime_dvd_right heq
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_me, Int.cast_mul]
  rw [hsum]
  have hq_mob : ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℝ) = if q = 1 then 1 else 0 := by
    have hZ : ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) = if q = 1 then 1 else 0 := by
      have h1 := ArithmeticFunction.moebius_mul_coe_zeta
      have h2 := congrArg (fun f => f q) h1
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
        Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a *
          ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b))] at h2
      have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero hk.ne_zero ⟨m, by rw [mul_comm, hmq]⟩
      have hconv : ∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (q / d)) =
          ∑ d ∈ q.divisors, ArithmeticFunction.moebius d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
        have hqd0 : q / d ≠ 0 := by
          have : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdq)
            (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hq0 hdq))
          omega
        simp [ArithmeticFunction.zeta_apply, hqd0]
      rw [hconv] at h2
      exact h2
    have hR : (∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℝ)) =
        ((∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℤ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hR, hZ]
    split_ifs <;> simp
  rw [hq_mob]
  have hiff : q = 1 ↔ m = k := by
    constructor
    · intro h; rw [h, mul_one] at hmq; exact hmq
    · intro h; subst h; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) (by rw [hmq, mul_one])
  by_cases hmk_eq : m = k
  · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hmk_eq) h),
      ite_eq_left_iff.mpr (fun h => absurd hmk_eq h), mul_one]
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hmk_eq),
      ite_eq_right_iff.mpr (fun h => absurd h hmk_eq), mul_zero]

private lemma selberg_quad_form_eq {M D : ℕ} (hM : Even M) (hD : 1 ≤ D) :
    ∑ d1 ∈ (Finset.Icc 1 D).filter Squarefree,
      ∑ d2 ∈ (Finset.Icc 1 D).filter Squarefree,
        selbergLam M D d1 * selbergLam M D d2 * gfun M (Nat.lcm d1 d2) =
      1 / Gfun M D := by
  classical
  let SqfD := (Finset.Icc 1 D).filter Squarefree
  have hGpos : 0 < Gfun M D := lt_of_lt_of_le zero_lt_one (one_le_Gfun hM hD)
  -- Step 1: diagonalize the quadratic form
  have hdiag : ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, selbergLam M D d1 * selbergLam M D d2 * gfun M (Nat.lcm d1 d2) =
      ∑ m ∈ SqfD, (1 / hfun M m) * (∑ d ∈ SqfD.filter (fun d => m ∣ d), selbergLam M D d * gfun M d) ^ 2 := by
    have hstep1 : ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, selbergLam M D d1 * selbergLam M D d2 * gfun M (Nat.lcm d1 d2) =
        ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, ∑ m ∈ SqfD,
          if m ∣ d1 ∧ m ∣ d2 then (1 / hfun M m) * (selbergLam M D d1 * gfun M d1) * (selbergLam M D d2 * gfun M d2) else 0 := by
      refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
      have hd1sq : Squarefree d1 := (Finset.mem_filter.mp hd1).2
      have hd2sq : Squarefree d2 := (Finset.mem_filter.mp hd2).2
      have hgcd_sq : Squarefree (Nat.gcd d1 d2) := hd1sq.squarefree_of_dvd (Nat.gcd_dvd_left d1 d2)
      rw [gfun_lcm_eq hd1sq.ne_zero hd2sq.ne_zero, one_div_gfun_eq_sum_inv_hfun hM hgcd_sq,
        Finset.mul_sum]
      have hsub_div : (Nat.gcd d1 d2).divisors ⊆ SqfD := by
        intro m hm
        have hmg : m ∣ Nat.gcd d1 d2 := (Nat.mem_divisors.mp hm).1
        have hmd1 : m ∣ d1 := hmg.trans (Nat.gcd_dvd_left d1 d2)
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd1sq.ne_zero hmd1)
        have hmD : m ≤ D := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd1sq.ne_zero) hmd1).trans
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmD⟩, hd1sq.squarefree_of_dvd hmd1⟩
      rw [← Finset.sum_filter]
      have hfilt_eq : SqfD.filter (fun m => m ∣ d1 ∧ m ∣ d2) = (Nat.gcd d1 d2).divisors := by
        ext m
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨⟨h1, h2⟩, hgcd_sq.ne_zero⟩
        · intro hm
          exact ⟨hsub_div (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr hm.1, hm.2⟩), hm.1.1, hm.1.2⟩
      rw [hfilt_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hstep1]
    -- Swap sums so m is outermost
    trans ∑ m ∈ SqfD, ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD,
        if m ∣ d1 ∧ m ∣ d2 then (1 / hfun M m) * (selbergLam M D d1 * gfun M d1) * (selbergLam M D d2 * gfun M d2) else 0
    · trans ∑ d1 ∈ SqfD, ∑ m ∈ SqfD, ∑ d2 ∈ SqfD,
          if m ∣ d1 ∧ m ∣ d2 then (1 / hfun M m) * (selbergLam M D d1 * gfun M d1) * (selbergLam M D d2 * gfun M d2) else 0
      · refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hsq : (∑ d ∈ SqfD.filter (fun d => m ∣ d), selbergLam M D d * gfun M d) ^ 2 =
          ∑ d1 ∈ SqfD.filter (fun d => m ∣ d), ∑ d2 ∈ SqfD.filter (fun d => m ∣ d),
            (selbergLam M D d1 * gfun M d1) * (selbergLam M D d2 * gfun M d2) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d1 _ => Finset.mul_sum _ _ _
      rw [hsq, Finset.mul_sum]
      trans ∑ d1 ∈ SqfD.filter (fun d => m ∣ d), ∑ d2 ∈ SqfD.filter (fun d => m ∣ d),
          (1 / hfun M m) * (selbergLam M D d1 * gfun M d1) * (selbergLam M D d2 * gfun M d2)
      · symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        by_cases hm1 : m ∣ d1
        · rw [ite_eq_left_iff.mpr (fun h => absurd hm1 h), Finset.sum_filter]
          refine Finset.sum_congr rfl fun d2 _ => by simp [hm1]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hm1)]
          symm
          refine Finset.sum_eq_zero fun d2 _ => by simp [hm1]
      · refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d2 _ => by ring
  -- Step 2: evaluate inner sum by Moebius inversion
  have hinner : ∀ m ∈ SqfD,
      ∑ d ∈ SqfD.filter (fun d => m ∣ d), selbergLam M D d * gfun M d =
        (ArithmeticFunction.moebius m : ℝ) * hfun M m / Gfun M D := by
    intro m hm
    have h1 : ∑ d ∈ SqfD.filter (fun d => m ∣ d), selbergLam M D d * gfun M d =
        (1 / Gfun M D) * ∑ d ∈ SqfD.filter (fun d => m ∣ d),
          ∑ k ∈ SqfD.filter (fun k => d ∣ k), (ArithmeticFunction.moebius d : ℝ) * hfun M k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.ne_zero
      have hgne : gfun M d ≠ 0 := (gfun_pos hd0).ne'
      unfold selbergLam
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by field_simp
    rw [h1]
    have hswap : ∑ d ∈ SqfD.filter (fun d => m ∣ d),
          ∑ k ∈ SqfD.filter (fun k => d ∣ k), (ArithmeticFunction.moebius d : ℝ) * hfun M k =
        ∑ k ∈ SqfD.filter (fun k => m ∣ k),
          hfun M k * ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) := by
      have hleft : ∑ d ∈ SqfD.filter (fun d => m ∣ d),
            ∑ k ∈ SqfD.filter (fun k => d ∣ k), (ArithmeticFunction.moebius d : ℝ) * hfun M k =
          ∑ d ∈ SqfD, ∑ k ∈ SqfD,
            if m ∣ d ∧ d ∣ k then (ArithmeticFunction.moebius d : ℝ) * hfun M k else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hmd : m ∣ d
        · rw [ite_eq_left_iff.mpr (fun h => absurd hmd h), Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => by simp [hmd]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hmd)]
          symm
          refine Finset.sum_eq_zero fun k _ => by simp [hmd]
      rw [hleft, Finset.sum_comm]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hmk : m ∣ k
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmk h)]
        have hksq : Squarefree k := (Finset.mem_filter.mp hk).2
        have hkD : k ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        have hfilt_d : SqfD.filter (fun d => m ∣ d ∧ d ∣ k) = k.divisors.filter (fun d => m ∣ d) := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨_, hmd, hdk⟩
            exact ⟨⟨hdk, hksq.ne_zero⟩, hmd⟩
          · rintro ⟨⟨hdk, _⟩, hmd⟩
            have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hksq.ne_zero hdk)
            have hdD : d ≤ D := (Nat.le_of_dvd (Nat.pos_of_ne_zero hksq.ne_zero) hdk).trans hkD
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdD⟩, hksq.squarefree_of_dvd hdk⟩, hmd, hdk⟩
        rw [Finset.mul_sum, ← hfilt_d, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hmk)]
        symm
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ (m ∣ d ∧ d ∣ k) := fun ⟨h1, h2⟩ => hmk (h1.trans h2)
        simp [hnot]
    rw [hswap]
    have hcollapse : ∑ k ∈ SqfD.filter (fun k => m ∣ k),
          hfun M k * ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
        (ArithmeticFunction.moebius m : ℝ) * hfun M m := by
      have hterm : ∀ k ∈ SqfD.filter (fun k => m ∣ k),
          hfun M k * ∑ d ∈ k.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
          if m = k then hfun M m * (ArithmeticFunction.moebius m : ℝ) else 0 := by
        intro k hk
        have hksq : Squarefree k := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hmk : m ∣ k := (Finset.mem_filter.mp hk).2
        rw [moebius_sum_between hksq hmk]
        split_ifs with h
        · subst h; rfl
        · ring
      rw [Finset.sum_congr rfl hterm]
      have hmem : m ∈ SqfD.filter (fun k => m ∣ k) := Finset.mem_filter.mpr ⟨hm, dvd_rfl⟩
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h => absurd hmem h)]
      ring
    rw [hcollapse]
    ring
  rw [hdiag]
  have hsum_final : ∑ m ∈ SqfD, (1 / hfun M m) * (∑ d ∈ SqfD.filter (fun d => m ∣ d), selbergLam M D d * gfun M d) ^ 2 =
      ∑ m ∈ SqfD, hfun M m / (Gfun M D) ^ 2 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hinner m hm]
    have hmsq : Squarefree m := (Finset.mem_filter.mp hm).2
    have hmu_sq : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
      have h1 := squarefree_and_moebius_prod_primes m.primeFactors
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [Nat.prod_primeFactors_of_squarefree hmsq] at h1
      rw [h1.2, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have hne : hfun M m ≠ 0 := (hfun_pos hM).ne'
    field_simp
    rw [hmu_sq]
  rw [hsum_final, ← Finset.sum_div]
  change Gfun M D / (Gfun M D) ^ 2 = 1 / Gfun M D
  rw [sq, div_mul_eq_div_div, div_self hGpos.ne']

private lemma sum_union_eq_prod {α : Type*} [DecidableEq α] (A : Finset α) (u v : α → ℝ) :
    ∑ p ∈ (A.powerset ×ˢ A.powerset).filter (fun p => p.1 ∪ p.2 = A),
      (∏ x ∈ p.1, u x) * (∏ x ∈ p.2, v x) =
      ∏ x ∈ A, (u x + v x + u x * v x) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have h1 : ((∅ : Finset α).powerset ×ˢ (∅ : Finset α).powerset).filter (fun p => p.1 ∪ p.2 = ∅) =
        {(∅, ∅)} := by
      ext ⟨a, b⟩; simp
    rw [h1]; simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, ← ih]
    let S := (t.powerset ×ˢ t.powerset).filter (fun p => p.1 ∪ p.2 = t)
    let T := ((insert a t).powerset ×ˢ (insert a t).powerset).filter (fun p => p.1 ∪ p.2 = insert a t)
    let f1 : Finset α × Finset α → Finset α × Finset α := fun p => (insert a p.1, p.2)
    let f2 : Finset α × Finset α → Finset α × Finset α := fun p => (p.1, insert a p.2)
    let f3 : Finset α × Finset α → Finset α × Finset α := fun p => (insert a p.1, insert a p.2)
    have hT : T = S.image f1 ∪ (S.image f2 ∪ S.image f3) := by
      ext ⟨c, s⟩
      simp only [T, S, f1, f2, f3, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hc, hs⟩, hun⟩
        have hmem : a ∈ c ∪ s := hun ▸ Finset.mem_insert_self a t
        have hc' : c.erase a ⊆ t := fun x hx => by
          have := hc (Finset.mem_of_mem_erase hx); rcases Finset.mem_insert.mp this with rfl | h
          · exact absurd (Finset.mem_erase.mp hx).1 (by simp)
          · exact h
        have hs' : s.erase a ⊆ t := fun x hx => by
          have := hs (Finset.mem_of_mem_erase hx); rcases Finset.mem_insert.mp this with rfl | h
          · exact absurd (Finset.mem_erase.mp hx).1 (by simp)
          · exact h
        have hun' : c.erase a ∪ s.erase a = t := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (⟨hx, hxc⟩ | ⟨hx, hxs⟩)
            · exact (Finset.mem_insert.mp (hun ▸ Finset.mem_union_left _ hxc)).resolve_left hx
            · exact (Finset.mem_insert.mp (hun ▸ Finset.mem_union_right _ hxs)).resolve_left hx
          · intro hxt
            have hxne : x ≠ a := fun h => hat (h ▸ hxt)
            rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_insert_of_mem hxt) with h | h
            · exact Or.inl ⟨hxne, h⟩
            · exact Or.inr ⟨hxne, h⟩
        by_cases hac : a ∈ c <;> by_cases has : a ∈ s
        · exact Or.inr (Or.inr ⟨(c.erase a, s.erase a), ⟨⟨hc', hs'⟩, hun'⟩,
            Finset.insert_erase hac, Finset.insert_erase has⟩)
        · exact Or.inl ⟨(c.erase a, s), ⟨⟨hc', fun x hx => hs' (Finset.mem_erase.mpr ⟨fun h => has (h ▸ hx), hx⟩)⟩,
            by simpa [Finset.erase_eq_of_notMem has] using hun'⟩, Finset.insert_erase hac, rfl⟩
        · exact Or.inr (Or.inl ⟨(c, s.erase a), ⟨⟨fun x hx => hc' (Finset.mem_erase.mpr ⟨fun h => hac (h ▸ hx), hx⟩), hs'⟩,
            by simpa [Finset.erase_eq_of_notMem hac] using hun'⟩, rfl, Finset.insert_erase has⟩)
        · exfalso; rcases Finset.mem_union.mp hmem with h | h <;> contradiction
      · rintro (⟨⟨c0, s0⟩, ⟨⟨hc0, hs0⟩, hun0⟩, rfl, rfl⟩ |
          ⟨⟨c0, s0⟩, ⟨⟨hc0, hs0⟩, hun0⟩, rfl, rfl⟩ |
          ⟨⟨c0, s0⟩, ⟨⟨hc0, hs0⟩, hun0⟩, rfl, rfl⟩)
        · refine ⟨⟨Finset.insert_subset_insert a hc0, hs0.trans (Finset.subset_insert a t)⟩, ?_⟩
          rw [Finset.insert_union, hun0]
        · refine ⟨⟨hc0.trans (Finset.subset_insert a t), Finset.insert_subset_insert a hs0⟩, ?_⟩
          rw [Finset.union_insert, hun0]
        · refine ⟨⟨Finset.insert_subset_insert a hc0, Finset.insert_subset_insert a hs0⟩, ?_⟩
          rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem, hun0]
    have hd1 : Disjoint (S.image f1) (S.image f2 ∪ S.image f3) := by
      rw [Finset.disjoint_left]; intro ⟨c, s⟩ h1 h2
      obtain ⟨⟨c0, s0⟩, hS0, hEq1⟩ := Finset.mem_image.mp h1
      have hEqs : s0 = s := congrArg Prod.snd hEq1
      have hna : a ∉ s := fun h =>
        hat ((Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hS0).1).2) (hEqs ▸ h))
      rcases Finset.mem_union.mp h2 with h | h
      · obtain ⟨⟨_, s1⟩, _, hEq⟩ := Finset.mem_image.mp h
        have hs' : insert a s1 = s := congrArg Prod.snd hEq
        exact hna (hs' ▸ Finset.mem_insert_self a s1)
      · obtain ⟨⟨_, s1⟩, _, hEq⟩ := Finset.mem_image.mp h
        have hs' : insert a s1 = s := congrArg Prod.snd hEq
        exact hna (hs' ▸ Finset.mem_insert_self a s1)
    have hd2 : Disjoint (S.image f2) (S.image f3) := by
      rw [Finset.disjoint_left]; intro ⟨c, s⟩ h1 h2
      obtain ⟨⟨c0, s0⟩, hS0, hEq1⟩ := Finset.mem_image.mp h1
      have hEqc : c0 = c := congrArg Prod.fst hEq1
      have hna : a ∉ c := fun h =>
        hat ((Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hS0).1).1) (hEqc ▸ h))
      obtain ⟨⟨c1, _⟩, _, hEq⟩ := Finset.mem_image.mp h2
      have hc' : insert a c1 = c := congrArg Prod.fst hEq
      exact hna (hc' ▸ Finset.mem_insert_self a c1)
    have hinj1 : Set.InjOn f1 (↑S : Set _) := fun p hp q hq h => by
      have ha1 : a ∉ p.1 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 hm)
      have ha2 : a ∉ q.1 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1 hm)
      have h1 : insert a p.1 = insert a q.1 := congrArg Prod.fst h
      have h2 : p.2 = q.2 := by simpa [f1] using congrArg Prod.snd h
      exact Prod.ext (by simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using congrArg (fun x => x.erase a) h1) h2
    have hinj2 : Set.InjOn f2 (↑S : Set _) := fun p hp q hq h => by
      have ha1 : a ∉ p.2 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 hm)
      have ha2 : a ∉ q.2 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2 hm)
      have h1 : p.1 = q.1 := by simpa [f2] using congrArg Prod.fst h
      have h2 : insert a p.2 = insert a q.2 := congrArg Prod.snd h
      exact Prod.ext h1 (by simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using congrArg (fun x => x.erase a) h2)
    have hinj3 : Set.InjOn f3 (↑S : Set _) := fun p hp q hq h => by
      have ha1 : a ∉ p.1 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 hm)
      have ha2 : a ∉ q.1 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1 hm)
      have hb1 : a ∉ p.2 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 hm)
      have hb2 : a ∉ q.2 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2 hm)
      have h1 : insert a p.1 = insert a q.1 := congrArg Prod.fst h
      have h2 : insert a p.2 = insert a q.2 := congrArg Prod.snd h
      exact Prod.ext (by simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using congrArg (fun x => x.erase a) h1)
        (by simpa [Finset.erase_insert hb1, Finset.erase_insert hb2] using congrArg (fun x => x.erase a) h2)
    change ∑ p ∈ T, _ = _
    rw [hT, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_image hinj1,
      Finset.sum_image hinj2, Finset.sum_image hinj3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have ha1 : a ∉ p.1 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1 hm)
    have hb1 : a ∉ p.2 := fun hm => hat (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 hm)
    simp only [f1, f2, f3, Finset.prod_insert ha1, Finset.prod_insert hb1]
    ring

private lemma Gstar_le_oddEuler_mul_Gfun {M D : ℕ} (hM : Even M) (hM0 : M ≠ 0) :
    Gstar D ≤ oddEuler M * Gfun M D := by
  classical
  let PM := M.primeFactors.filter (fun p => 2 < p)
  let SqfD := (Finset.Icc 1 D).filter Squarefree
  have hodd : oddEuler M = ∑ c ∈ PM.powerset, ∏ p ∈ c, (1 : ℝ) / ((p : ℝ) - 2) := by
    unfold oddEuler
    have h1 : ∏ p ∈ PM, ((p : ℝ) - 1) / ((p : ℝ) - 2) = ∏ p ∈ PM, (1 + (1 : ℝ) / ((p : ℝ) - 2)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have hne : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp; ring
    rw [h1, Finset.prod_one_add]
  rw [hodd, Gfun, Finset.sum_mul]
  have hrhs : ∑ c ∈ PM.powerset, (∏ p ∈ c, (1 : ℝ) / ((p : ℝ) - 2)) * ∑ m ∈ SqfD, hfun M m =
      ∑ cm ∈ PM.powerset ×ˢ SqfD, (∏ p ∈ cm.1, (1 : ℝ) / ((p : ℝ) - 2)) * hfun M cm.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
  rw [hrhs]
  let φ : Finset ℕ × ℕ → ℕ := fun cm => Nat.lcm (∏ p ∈ cm.1, p) cm.2
  have hfiber : ∀ k ∈ SqfD, hstar k ≤
      ∑ cm ∈ (PM.powerset ×ˢ SqfD).filter (fun cm => φ cm = k),
        (∏ p ∈ cm.1, (1 : ℝ) / ((p : ℝ) - 2)) * hfun M cm.2 := by
    intro k hk
    have hksq : Squarefree k := (Finset.mem_filter.mp hk).2
    have hkD : k ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    let A := k.primeFactors ∩ PM
    let B := k.primeFactors \ PM
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : A ∪ B = k.primeFactors := by
      ext p; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hprk : ∀ p ∈ k.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    let Pairs := (A.powerset ×ˢ A.powerset).filter (fun p => p.1 ∪ p.2 = A)
    let emb : Finset ℕ × Finset ℕ → Finset ℕ × ℕ := fun p => (p.1, ∏ q ∈ B ∪ p.2, q)
    have hmaps : ∀ p ∈ Pairs, emb p ∈ (PM.powerset ×ˢ SqfD).filter (fun cm => φ cm = k) := by
      intro ⟨c, s⟩ hcs
      obtain ⟨hpr_cs, hun_cs⟩ := Finset.mem_filter.mp hcs
      obtain ⟨hcA, hsA⟩ := Finset.mem_product.mp hpr_cs
      have hcPM : c ⊆ PM := (Finset.mem_powerset.mp hcA).trans Finset.inter_subset_right
      have hBs_sub : B ∪ s ⊆ k.primeFactors := by
        intro q hq; rcases Finset.mem_union.mp hq with h | h
        · exact (Finset.mem_sdiff.mp h).1
        · exact (Finset.mem_inter.mp (Finset.mem_powerset.mp hsA h)).1
      have hprBs : ∀ q ∈ B ∪ s, Nat.Prime q := fun q hq => hprk q (hBs_sub hq)
      have hprC : ∀ q ∈ c, Nat.Prime q := fun q hq => hprk q (Finset.mem_inter.mp (Finset.mem_powerset.mp hcA hq)).1
      have hm_dvd : (∏ q ∈ B ∪ s, q) ∣ k :=
        prod_primes_dvd_of_all_dvd _ hprBs (fun q hq => Nat.dvd_of_mem_primeFactors (hBs_sub hq))
      have hm_sq : Squarefree (∏ q ∈ B ∪ s, q) := (squarefree_and_moebius_prod_primes _ hprBs).1
      have hm_mem : ∏ q ∈ B ∪ s, q ∈ SqfD := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hm_sq.ne_zero, (Nat.le_of_dvd (Nat.pos_of_ne_zero hksq.ne_zero) hm_dvd).trans hkD⟩, hm_sq⟩
      have hlcm_sq : Squarefree (Nat.lcm (∏ q ∈ c, q) (∏ q ∈ B ∪ s, q)) := by
        have hlc_dvd : Nat.lcm (∏ q ∈ c, q) (∏ q ∈ B ∪ s, q) ∣ k :=
          Nat.lcm_dvd (prod_primes_dvd_of_all_dvd _ hprC fun q hq =>
            Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp (Finset.mem_powerset.mp hcA hq)).1) hm_dvd
        exact hksq.squarefree_of_dvd hlc_dvd
      have hpf_eq : (Nat.lcm (∏ q ∈ c, q) (∏ q ∈ B ∪ s, q)).primeFactors = k.primeFactors := by
        rw [primeFactors_lcm (Finset.prod_ne_zero_iff.mpr fun q hq => (hprC q hq).ne_zero) hm_sq.ne_zero,
          primeFactors_prod_primes _ hprC, primeFactors_prod_primes _ hprBs]
        calc c ∪ (B ∪ s) = (c ∪ s) ∪ B := by ext x; simp only [Finset.mem_union]; tauto
          _ = A ∪ B := by rw [hun_cs]
          _ = k.primeFactors := hunion
      have hlcm_eq : Nat.lcm (∏ q ∈ c, q) (∏ q ∈ B ∪ s, q) = k := by
        rw [← Nat.prod_primeFactors_of_squarefree hlcm_sq, hpf_eq, Nat.prod_primeFactors_of_squarefree hksq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hcPM, hm_mem⟩, hlcm_eq⟩
    have hinj : Set.InjOn emb (↑Pairs : Set _) := by
      intro ⟨c1, s1⟩ h1 ⟨c2, s2⟩ h2 hEq
      have hc : c1 = c2 := congrArg Prod.fst hEq
      have hm : ∏ q ∈ B ∪ s1, q = ∏ q ∈ B ∪ s2, q := congrArg Prod.snd hEq
      have hs1A : s1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      have hs2A : s2 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
      have hpr1 : ∀ q ∈ B ∪ s1, Nat.Prime q := fun q hq => by
        rcases Finset.mem_union.mp hq with h | h
        · exact hprk q (Finset.mem_sdiff.mp h).1
        · exact hprk q (Finset.mem_inter.mp (hs1A h)).1
      have hpr2 : ∀ q ∈ B ∪ s2, Nat.Prime q := fun q hq => by
        rcases Finset.mem_union.mp hq with h | h
        · exact hprk q (Finset.mem_sdiff.mp h).1
        · exact hprk q (Finset.mem_inter.mp (hs2A h)).1
      have hun_eq : B ∪ s1 = B ∪ s2 := by
        rw [← primeFactors_prod_primes _ hpr1, ← primeFactors_prod_primes _ hpr2, hm]
      have hs_eq : s1 = s2 := by
        ext q
        constructor
        · intro hq
          have hqB : q ∉ B := Finset.disjoint_left.mp hdisj (hs1A hq)
          exact (Finset.mem_union.mp (hun_eq ▸ Finset.mem_union_right B hq)).resolve_left hqB
        · intro hq
          have hqB : q ∉ B := Finset.disjoint_left.mp hdisj (hs2A hq)
          exact (Finset.mem_union.mp (hun_eq.symm ▸ Finset.mem_union_right B hq)).resolve_left hqB
      exact Prod.ext hc hs_eq
    have hsum_emb : ∑ p ∈ Pairs, (∏ q ∈ p.1, (1 : ℝ) / ((q : ℝ) - 2)) * hfun M (∏ q ∈ B ∪ p.2, q) = hstar k := by
      have hterm : ∀ p ∈ Pairs,
          (∏ q ∈ p.1, (1 : ℝ) / ((q : ℝ) - 2)) * hfun M (∏ q ∈ B ∪ p.2, q) =
          (∏ q ∈ B, if q = 2 then (1 : ℝ) else 2 / ((q : ℝ) - 2)) *
            ((∏ q ∈ p.1, (1 : ℝ) / ((q : ℝ) - 2)) * (∏ q ∈ p.2, (1 : ℝ) / ((q : ℝ) - 1))) := by
        intro ⟨c, s⟩ hcs
        have hsA : s ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hcs).1).2
        have hprBs : ∀ q ∈ B ∪ s, Nat.Prime q := fun q hq => by
          rcases Finset.mem_union.mp hq with h | h
          · exact hprk q (Finset.mem_sdiff.mp h).1
          · exact hprk q (Finset.mem_inter.mp (hsA h)).1
        have hdisj_Bs : Disjoint B s := Finset.disjoint_left.mpr fun q hqB hqs =>
          Finset.disjoint_left.mp hdisj (hsA hqs) hqB
        unfold hfun
        rw [primeFactors_prod_primes _ hprBs, Finset.prod_union hdisj_Bs]
        have hB_eq : ∏ q ∈ B, (if q ∣ M then (1 : ℝ) else 2) / ((q : ℝ) - if q ∣ M then 1 else 2) =
            ∏ q ∈ B, if q = 2 then (1 : ℝ) else 2 / ((q : ℝ) - 2) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqk : q ∈ k.primeFactors := (Finset.mem_sdiff.mp hq).1
          have hqPM : q ∉ PM := (Finset.mem_sdiff.mp hq).2
          have hqpr := hprk q hqk
          by_cases hq2 : q = 2
          · subst hq2
            have h2M : 2 ∣ M := even_iff_two_dvd.mp hM
            simp [h2M]; norm_num
          · have hqgt2 : 2 < q := by have := hqpr.two_le; omega
            have hqnd : ¬ q ∣ M := fun hd => hqPM (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqpr, hd, hM0⟩, hqgt2⟩)
            simp [hq2, hqnd]
        have hs_eq : ∏ q ∈ s, (if q ∣ M then (1 : ℝ) else 2) / ((q : ℝ) - if q ∣ M then 1 else 2) =
            ∏ q ∈ s, (1 : ℝ) / ((q : ℝ) - 1) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_inter.mp (hsA hq)).2).1
          simp [hqM]
        rw [hB_eq, hs_eq]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_union_eq_prod]
      have hA_eq : ∏ q ∈ A, ((1 : ℝ) / ((q : ℝ) - 2) + 1 / ((q : ℝ) - 1) +
            1 / ((q : ℝ) - 2) * (1 / ((q : ℝ) - 1))) =
          ∏ q ∈ A, if q = 2 then (1 : ℝ) else 2 / ((q : ℝ) - 2) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqgt2 : 2 < q := (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2
        have hqne2 : q ≠ 2 := by omega
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqgt2
        have hne1 : (q : ℝ) - 1 ≠ 0 := by linarith
        have hne2 : (q : ℝ) - 2 ≠ 0 := by linarith
        rw [ite_eq_right_iff.mpr (fun h => absurd h hqne2)]
        field_simp; ring
      rw [hA_eq, mul_comm, ← Finset.prod_union hdisj, hunion]
      rfl
    rw [← hsum_emb]
    have himg_sum : ∑ cm ∈ Pairs.image emb, (∏ q ∈ cm.1, (1 : ℝ) / ((q : ℝ) - 2)) * hfun M cm.2 =
        ∑ p ∈ Pairs, (∏ q ∈ p.1, (1 : ℝ) / ((q : ℝ) - 2)) * hfun M (∏ q ∈ B ∪ p.2, q) :=
      Finset.sum_image hinj
    rw [← himg_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun cm hcm _ => ?_)
    · intro cm hcm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcm; exact hmaps p hp
    · refine mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (hfun_pos hM).le
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hpPM := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hcm).1).1 hp
        exact_mod_cast (Finset.mem_filter.mp hpPM).2
      exact div_nonneg zero_le_one (by linarith)
  have hfib_sum : ∑ k ∈ SqfD, ∑ cm ∈ (PM.powerset ×ˢ SqfD).filter (fun cm => φ cm = k),
        (∏ p ∈ cm.1, (1 : ℝ) / ((p : ℝ) - 2)) * hfun M cm.2 =
      ∑ cm ∈ (PM.powerset ×ˢ SqfD).filter (fun cm => φ cm ∈ SqfD),
        (∏ p ∈ cm.1, (1 : ℝ) / ((p : ℝ) - 2)) * hfun M cm.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ h => (Finset.mem_filter.mp h).2)]
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1; ext cm; simp only [Finset.mem_filter]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ hk⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  calc
    Gstar D = ∑ k ∈ SqfD, hstar k := rfl
    _ ≤ ∑ k ∈ SqfD, ∑ cm ∈ (PM.powerset ×ˢ SqfD).filter (fun cm => φ cm = k),
          (∏ p ∈ cm.1, (1 : ℝ) / ((p : ℝ) - 2)) * hfun M cm.2 := Finset.sum_le_sum hfiber
    _ = ∑ cm ∈ (PM.powerset ×ˢ SqfD).filter (fun cm => φ cm ∈ SqfD),
          (∏ p ∈ cm.1, (1 : ℝ) / ((p : ℝ) - 2)) * hfun M cm.2 := hfib_sum
    _ ≤ ∑ cm ∈ PM.powerset ×ˢ SqfD,
          (∏ p ∈ cm.1, (1 : ℝ) / ((p : ℝ) - 2)) * hfun M cm.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun cm hcm _ => ?_
        refine mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (hfun_pos hM).le
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hcm).1 hp)).2
        exact div_nonneg zero_le_one (by linarith)

private lemma sum_e_add_one_div_pow_le {p : ℕ} (hp : Nat.Prime p) (D : ℕ) :
    ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e ≤ (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hid : ((p : ℝ) - 1) ^ 2 * ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e =
      (2 * (p : ℝ) - 1) - (((D : ℝ) + 2) * (p : ℝ) - ((D : ℝ) + 1)) / (p : ℝ) ^ D := by
    induction D with
    | zero => simp
    | succ d ih =>
      rw [show Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), mul_add, ih]
      push_cast
      rw [pow_succ]
      field_simp
      ring
  have htail_nn : 0 ≤ (((D : ℝ) + 2) * (p : ℝ) - ((D : ℝ) + 1)) / (p : ℝ) ^ D := by
    refine div_nonneg ?_ (by positivity)
    nlinarith
  have hmul : ((p : ℝ) - 1) ^ 2 * ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e ≤ 2 * (p : ℝ) - 1 := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma sum_div_le_three_mul_Gstar (D : ℕ) :
    ∑ n ∈ Finset.Icc 1 D, (n.divisors.card : ℝ) / (n : ℝ) ≤ 3 * Gstar D := by
  classical
  let SqfD := (Finset.Icc 1 D).filter Squarefree
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hmaps : ∀ n ∈ Finset.Icc 1 D, rad n ∈ SqfD := by
    intro n hn
    obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hn
    have hpr : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hsq := (squarefree_and_moebius_prod_primes n.primeFactors hpr).1
    have hdvd : rad n ∣ n := prod_primes_dvd_of_all_dvd _ hpr (fun p hp => Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero,
      (Nat.le_of_dvd (by omega) hdvd).trans hnD⟩, hsq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Gstar, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hksq : Squarefree k := (Finset.mem_filter.mp hk).2
  let P := k.primeFactors
  have hprP : ∀ p ∈ P, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  let E := Fintype.piFinset (fun _ : ↥P => Finset.Icc 1 D)
  let toExp : ℕ → (↥P → ℕ) := fun n p => n.factorization p.1
  have hmapsE : ∀ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k), toExp n ∈ E := by
    intro n hn
    obtain ⟨hnI, hrad⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hnD : n ≤ D := (Finset.mem_Icc.mp hnI).2
    have hpf_eq : n.primeFactors = P := by
      have hprn : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
      rw [← primeFactors_prod_primes n.primeFactors hprn]
      exact congrArg Nat.primeFactors hrad
    rw [Fintype.mem_piFinset]
    intro ⟨p, hp⟩
    have hpn : p ∈ n.primeFactors := hpf_eq.symm ▸ hp
    have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hpn))
    have hpow_le : p ^ n.factorization p ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have hle_pow : n.factorization p ≤ p ^ n.factorization p :=
      le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (hprP p hp).two_le _)
    exact Finset.mem_Icc.mpr ⟨hpos, (hle_pow.trans hpow_le).trans hnD⟩
  have hinjE : Set.InjOn toExp (↑((Finset.Icc 1 D).filter (fun n => rad n = k)) : Set ℕ) := by
    intro n1 hn1 n2 hn2 hEq
    have h10 : n1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1; omega
    have h20 : n2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).1; omega
    have hpf1 : n1.primeFactors = P := by
      rw [← primeFactors_prod_primes n1.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
      exact congrArg Nat.primeFactors (Finset.mem_filter.mp hn1).2
    have hpf2 : n2.primeFactors = P := by
      rw [← primeFactors_prod_primes n2.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
      exact congrArg Nat.primeFactors (Finset.mem_filter.mp hn2).2
    have hfac_eq : n1.factorization = n2.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun hEq ⟨p, hp⟩
      · have h1z : n1.factorization p = 0 := by
          by_contra hne; exact hp (hpf1 ▸ Nat.mem_primeFactors_of_ne_zero h10 |>.mpr
            ⟨(Nat.mem_primeFactors.mp (Nat.support_factorization n1 ▸ Finsupp.mem_support_iff.mpr hne)).1,
             (Nat.mem_primeFactors.mp (Nat.support_factorization n1 ▸ Finsupp.mem_support_iff.mpr hne)).2.1⟩)
        have h2z : n2.factorization p = 0 := by
          by_contra hne; exact hp (hpf2 ▸ Nat.mem_primeFactors_of_ne_zero h20 |>.mpr
            ⟨(Nat.mem_primeFactors.mp (Nat.support_factorization n2 ▸ Finsupp.mem_support_iff.mpr hne)).1,
             (Nat.mem_primeFactors.mp (Nat.support_factorization n2 ▸ Finsupp.mem_support_iff.mpr hne)).2.1⟩)
        rw [h1z, h2z]
    exact Nat.eq_of_factorization_eq h10 h20 (fun p => congrArg (fun f => f p) hfac_eq)
  have hterm_eq : ∀ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k),
      (n.divisors.card : ℝ) / (n : ℝ) =
      ∏ p : ↥P, ((toExp n p : ℝ) + 1) / (p.1 : ℝ) ^ (toExp n p) := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hpf : n.primeFactors = P := by
      rw [← primeFactors_prod_primes n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
      exact congrArg Nat.primeFactors (Finset.mem_filter.mp hn).2
    have hcard : (n.divisors.card : ℝ) = ∏ p ∈ P, ((n.factorization p : ℝ) + 1) := by
      rw [← hpf, Nat.card_divisors hn0, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
    have hn_prod : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (n.factorization p) := by
      rw [← hpf]; exact_mod_cast (Nat.prod_factorization_pow_eq_self hn0).symm
    rw [hcard, hn_prod, ← Finset.prod_div_distrib, ← Finset.prod_attach P]
    rfl
  have hsum_le_prod : ∑ n ∈ (Finset.Icc 1 D).filter (fun n => rad n = k), (n.divisors.card : ℝ) / (n : ℝ) ≤
      ∏ p ∈ P, ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e := by
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image (f := fun e : ↥P → ℕ =>
      ∏ p : ↥P, ((e p : ℝ) + 1) / (p.1 : ℝ) ^ (e p)) hinjE]
    calc
      ∑ e ∈ ((Finset.Icc 1 D).filter (fun n => rad n = k)).image toExp,
            ∏ p : ↥P, ((e p : ℝ) + 1) / (p.1 : ℝ) ^ (e p)
          ≤ ∑ e ∈ E, ∏ p : ↥P, ((e p : ℝ) + 1) / (p.1 : ℝ) ^ (e p) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => Finset.prod_nonneg fun p _ => by positivity)
            intro e he; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he; exact hmapsE n hn
      _ = ∏ p : ↥P, ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p.1 : ℝ) ^ e :=
            (Finset.prod_univ_sum (t := fun _ : ↥P => Finset.Icc 1 D)
              (f := fun (p : ↥P) (e : ℕ) => ((e : ℝ) + 1) / (p.1 : ℝ) ^ e)).symm
      _ = ∏ p ∈ P, ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e := by
            rw [← Finset.prod_attach P (fun p => ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e)]
            rfl
  have hprod_le : ∏ p ∈ P, ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e ≤ 3 * hstar k := by
    have h1 : ∏ p ∈ P, ∑ e ∈ Finset.Icc 1 D, ((e : ℝ) + 1) / (p : ℝ) ^ e ≤
        ∏ p ∈ P, (if p = 2 then (3 : ℝ) else 1) * (if p = 2 then (1 : ℝ) else 2 / ((p : ℝ) - 2)) := by
      refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
      have hpr := hprP p hp
      have hsum_bd := sum_e_add_one_div_pow_le hpr D
      by_cases hp2 : p = 2
      · subst hp2; norm_num at hsum_bd ⊢; exact hsum_bd
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hp2), ite_eq_right_iff.mpr (fun h => absurd h hp2), one_mul]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpr.two_le; exact_mod_cast (show 3 ≤ p by omega)
        refine hsum_bd.trans ?_
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
    rw [Finset.prod_mul_distrib] at h1
    have h3le : ∏ p ∈ P, (if p = 2 then (3 : ℝ) else 1) ≤ 3 := by
      by_cases h2 : 2 ∈ P
      · rw [← Finset.mul_prod_erase P _ h2, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        have hrest : ∏ p ∈ P.erase 2, (if p = 2 then (3 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun p hp => ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hp).1)
        rw [hrest, mul_one]
      · have hrest : ∏ p ∈ P, (if p = 2 then (3 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun p hp => ite_eq_right_iff.mpr (fun h => absurd (h ▸ hp) h2)
        rw [hrest]; norm_num
    have hstar_nn : 0 ≤ hstar k := Finset.prod_nonneg fun p hp => by
      by_cases h2 : p = 2
      · simp [h2]
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := (hprP p hp).two_le; exact_mod_cast (show 3 ≤ p by omega)
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2)]
        exact div_nonneg (by norm_num) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right h3le hstar_nn)
  exact hsum_le_prod.trans hprod_le

private lemma quarter_log_sq_le_sum_div (D : ℕ) (hD : 1 ≤ D) :
    (Real.log (D : ℝ)) ^ 2 / 4 ≤ ∑ n ∈ Finset.Icc 1 D, (n.divisors.card : ℝ) / (n : ℝ) := by
  classical
  have hharm_all : ∀ k : ℕ, Real.log ((k : ℝ) + 1) ≤ ∑ a ∈ Finset.Icc 1 k, (1 : ℝ) / (a : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ t ih =>
      rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hstep := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (t : ℝ) + 2) ht1)
      rw [Real.log_div (by positivity) ht1.ne'] at hstep
      have hdiv : ((t : ℝ) + 2) / ((t : ℝ) + 1) - 1 = 1 / ((t : ℝ) + 1) := by field_simp; ring
      push_cast at hstep ⊢
      rw [show (t : ℝ) + 1 + 1 = (t : ℝ) + 2 by ring]
      linarith
  set m : ℕ := Nat.sqrt D
  have hharm := hharm_all m
  have hlogD : Real.log (D : ℝ) / 2 ≤ Real.log ((m : ℝ) + 1) := by
    have hlt : D < (m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt D
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hltR : (D : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hlt.le
    have h1 := Real.log_le_log hDpos hltR
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hsq : (Real.log (D : ℝ)) ^ 2 / 4 ≤ (∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    have hnn : 0 ≤ Real.log (D : ℝ) / 2 := div_nonneg (Real.log_nonneg (by exact_mod_cast hD)) (by norm_num)
    have h1 := pow_le_pow_left₀ hnn (hlogD.trans hharm) 2
    linarith
  have hpair_le : (∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 D, (n.divisors.card : ℝ) / (n : ℝ) := by
    rw [sq, Finset.sum_mul]
    have hprod : ∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / (a : ℝ) * ∑ b ∈ Finset.Icc 1 m, (1 : ℝ) / (b : ℝ) =
        ∑ ab ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    rw [hprod]
    let T := (Finset.Icc 1 D).sigma (fun n => n.divisors)
    let emb : ℕ × ℕ → Σ _ : ℕ, ℕ := fun ab => ⟨ab.1 * ab.2, ab.1⟩
    have hmaps : ∀ ab ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, emb ab ∈ T := by
      intro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.mp hb
      have hab_le : a * b ≤ D := (Nat.mul_le_mul ham hbm).trans (Nat.sqrt_le D)
      have hab_pos : 1 ≤ a * b := Nat.mul_pos ha1 hb1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hab_pos, hab_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right a b, (Nat.pos_of_ne_zero (by positivity)).ne'⟩⟩
    have hinj : Set.InjOn emb (↑(Finset.Icc 1 m ×ˢ Finset.Icc 1 m) : Set (ℕ × ℕ)) := by
      intro x hx y hy hEq
      have h1 : x.1 = y.1 := congrArg Sigma.snd hEq
      have h2 : x.1 * x.2 = y.1 * y.2 := congrArg Sigma.fst hEq
      have hx1 : 0 < x.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hx).1).1
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hx1 (by rw [h1] at h2 ⊢; exact h2))
    have hsumT : ∑ x ∈ T, (1 : ℝ) / (x.1 : ℝ) = ∑ n ∈ Finset.Icc 1 D, (n.divisors.card : ℝ) / (n : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← hsumT, ← Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ => (1 : ℝ) / (x.1 : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro x hx; obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hx; exact hmaps ab hab
  exact hsq.trans hpair_le

private lemma Gfun_ge_log_sq_div {M D : ℕ} (hM : Even M) (hM0 : M ≠ 0) (hD : 1 ≤ D) :
    (Real.log (D : ℝ)) ^ 2 / (12 * oddEuler M) ≤ Gfun M D := by
  have h1 := quarter_log_sq_le_sum_div D hD
  have h2 := sum_div_le_three_mul_Gstar D
  have h3 := Gstar_le_oddEuler_mul_Gfun hM hM0 (D := D)
  have hoe : 0 < oddEuler M := oddEuler_pos M
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma selberg_two_form_upper {N r X D : ℕ} (hN : Even N) (hN0 : N ≠ 0) (hr0 : r ≠ 0)
    (hcop : Nat.Coprime r N) (hD : 2 ≤ D) :
    (((Finset.Icc 1 X).filter (fun q : ℕ =>
      ∀ p ≤ D, Nat.Prime p → ¬ ((p : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))))).card : ℝ) ≤
      12 * oddEuler (N * r) * (X : ℝ) / (Real.log (D : ℝ)) ^ 2 + (D : ℝ) ^ 4 := by
  classical
  let M := N * r
  have hMe : Even M := hN.mul_right r
  have hM0 : M ≠ 0 := mul_ne_zero hN0 hr0
  let SqfD := (Finset.Icc 1 D).filter Squarefree
  let S := (Finset.Icc 1 X).filter (fun q : ℕ =>
    ∀ p ≤ D, Nat.Prime p → ¬ ((p : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))))
  have hq_one : ∀ q ∈ S,
      (∑ d ∈ SqfD.filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))),
        selbergLam M D d) ^ 2 = 1 := by
    intro q hq
    have hfilt : SqfD.filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))) = {1} := by
      ext d
      simp only [SqfD, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨hd1, hdD⟩, _⟩, hdvd⟩
        by_contra hne1
        have hp_pr : Nat.Prime d.minFac := Nat.minFac_prime hne1
        have hp_le : d.minFac ≤ D := (Nat.minFac_le (by omega)).trans hdD
        have hp_dvd : (d.minFac : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)) :=
          (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd d)).trans hdvd
        exact (Finset.mem_filter.mp hq).2 d.minFac hp_le hp_pr hp_dvd
      · rintro rfl
        exact ⟨⟨⟨le_rfl, by omega⟩, squarefree_one⟩, one_dvd _⟩
    rw [hfilt, Finset.sum_singleton, selbergLam_one hMe (by omega), one_pow]
  have hstep1 : (S.card : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 X, (∑ d ∈ SqfD.filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))),
        selbergLam M D d) ^ 2 := by
    have h1 : (S.card : ℝ) = ∑ q ∈ S, (∑ d ∈ SqfD.filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))),
        selbergLam M D d) ^ 2 := by
      rw [Finset.sum_congr rfl hq_one]; simp
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ q ∈ Finset.Icc 1 X,
        (∑ d ∈ SqfD.filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))), selbergLam M D d) ^ 2 =
      ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, selbergLam M D d1 * selbergLam M D d2 *
        (((Finset.Icc 1 X).filter (fun q : ℕ => ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))).card : ℝ) := by
    have hsq : ∀ q ∈ Finset.Icc 1 X,
        (∑ d ∈ SqfD.filter (fun d : ℕ => (d : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))), selbergLam M D d) ^ 2 =
        ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD,
          if ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ))
          then selbergLam M D d1 * selbergLam M D d2 else 0 := by
      intro q _
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      have hlcm_iff : ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)) ↔
          (d1 : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)) ∧
          (d2 : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)) := by
        rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
      by_cases h1 : (d1 : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)) <;>
        by_cases h2 : (d2 : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)) <;>
        simp [hlcm_iff, h1, h2]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit : ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, selbergLam M D d1 * selbergLam M D d2 *
        (((Finset.Icc 1 X).filter (fun q : ℕ => ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))).card : ℝ) =
      (X : ℝ) * (∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, selbergLam M D d1 * selbergLam M D d2 * gfun M (Nat.lcm d1 d2)) +
      ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, selbergLam M D d1 * selbergLam M D d2 *
        ((((Finset.Icc 1 X).filter (fun q : ℕ => ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))).card : ℝ) -
          gfun M (Nat.lcm d1 d2) * (X : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d2 _ => by ring
  have herr : ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, selbergLam M D d1 * selbergLam M D d2 *
        ((((Finset.Icc 1 X).filter (fun q : ℕ => ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))).card : ℝ) -
          gfun M (Nat.lcm d1 d2) * (X : ℝ)) ≤ (D : ℝ) ^ 4 := by
    have hterm : ∀ d1 ∈ SqfD, ∀ d2 ∈ SqfD,
        selbergLam M D d1 * selbergLam M D d2 *
          ((((Finset.Icc 1 X).filter (fun q : ℕ => ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))).card : ℝ) -
            gfun M (Nat.lcm d1 d2) * (X : ℝ)) ≤ (D : ℝ) ^ 2 := by
      intro d1 hd1 d2 hd2
      have hlam1 := abs_selbergLam_le_one hMe (by omega) hd1
      have hlam2 := abs_selbergLam_le_one hMe (by omega) hd2
      have hlcm_sq : Squarefree (Nat.lcm d1 d2) := by
        have hd1sq := (Finset.mem_filter.mp hd1).2
        have hd2sq := (Finset.mem_filter.mp hd2).2
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        rw [← sq] at hp2
        have h1 : p ^ 2 ∣ d1 ∨ p ^ 2 ∣ d2 := by
          have hfac := Nat.factorization_lcm hd1sq.ne_zero hd2sq.ne_zero
          have hge2 : 2 ≤ (Nat.lcm d1 d2).factorization p :=
            (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hd1sq.ne_zero hd2sq.ne_zero)).mp hp2
          rw [hfac, Finsupp.sup_apply] at hge2
          rcases le_max_iff.mp hge2 with h | h
          · exact Or.inl ((hp.pow_dvd_iff_le_factorization hd1sq.ne_zero).mpr h)
          · exact Or.inr ((hp.pow_dvd_iff_le_factorization hd2sq.ne_zero).mpr h)
        rcases h1 with h | h
        · rw [sq] at h; exact Nat.squarefree_iff_prime_squarefree.mp hd1sq p hp h
        · rw [sq] at h; exact Nat.squarefree_iff_prime_squarefree.mp hd2sq p hp h
      have hbd := card_Icc_div_poly_sub_le hN hcop hlcm_sq (X := X)
      have hlcm_le : (Nat.lcm d1 d2 : ℝ) ≤ (D : ℝ) ^ 2 := by
        have hd1D : d1 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
        have hd2D : d2 ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).2
        have h1 : Nat.lcm d1 d2 ≤ d1 * d2 := Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero (Finset.mem_filter.mp hd1).2.ne_zero)
          (Nat.pos_of_ne_zero (Finset.mem_filter.mp hd2).2.ne_zero)) (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
        exact_mod_cast (h1.trans (Nat.mul_le_mul hd1D hd2D)).trans (by rw [sq])
      have habs_le : |selbergLam M D d1 * selbergLam M D d2 *
            ((((Finset.Icc 1 X).filter (fun q : ℕ => ((Nat.lcm d1 d2 : ℕ) : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (r : ℤ) * (q : ℤ)))).card : ℝ) -
              gfun M (Nat.lcm d1 d2) * (X : ℝ))| ≤ (Nat.lcm d1 d2 : ℝ) := by
        rw [abs_mul, abs_mul]
        calc |selbergLam M D d1| * |selbergLam M D d2| * |_|
            ≤ 1 * 1 * (Nat.lcm d1 d2 : ℝ) := by gcongr
          _ = (Nat.lcm d1 d2 : ℝ) := by ring
      exact (le_abs_self _).trans (habs_le.trans hlcm_le)
    have hcard_sqf : (SqfD.card : ℝ) ≤ (D : ℝ) := by
      have : SqfD.card ≤ D := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      exact_mod_cast this
    calc
      ∑ d1 ∈ SqfD, ∑ d2 ∈ SqfD, _ ≤ ∑ _d1 ∈ SqfD, ∑ _d2 ∈ SqfD, (D : ℝ) ^ 2 :=
        Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm d1 hd1 d2 hd2
      _ = (SqfD.card : ℝ) * ((SqfD.card : ℝ) * (D : ℝ) ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * ((D : ℝ) * (D : ℝ) ^ 2) := by gcongr
      _ = (D : ℝ) ^ 4 := by ring
  have hmain : (X : ℝ) * (1 / Gfun M D) ≤ 12 * oddEuler M * (X : ℝ) / (Real.log (D : ℝ)) ^ 2 := by
    have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
    have hG_ge := Gfun_ge_log_sq_div hMe hM0 (by omega : 1 ≤ D)
    have hG_pos : 0 < Gfun M D := lt_of_lt_of_le zero_lt_one (one_le_Gfun hMe (by omega))
    have hinv : 1 / Gfun M D ≤ 12 * oddEuler M / (Real.log (D : ℝ)) ^ 2 := by
      have hoe : 0 < oddEuler M := oddEuler_pos M
      rw [div_le_div_iff₀ hG_pos (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 12 * oddEuler M)).mp hG_ge
      linarith
    calc (X : ℝ) * (1 / Gfun M D) ≤ (X : ℝ) * (12 * oddEuler M / (Real.log (D : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg X)
      _ = 12 * oddEuler M * (X : ℝ) / (Real.log (D : ℝ)) ^ 2 := by ring
  rw [hexpand, hsplit, selberg_quad_form_eq hMe (by omega)] at hstep1
  linarith

end AlpogeAquilaHingeAux
