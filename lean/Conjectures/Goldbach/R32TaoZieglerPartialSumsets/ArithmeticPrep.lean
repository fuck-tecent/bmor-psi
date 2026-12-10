import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace TZPS

/-!
Elementary squarefree arithmetic, primorials, inverse-square totient tails,
harmonic squarefree asymptotics via exact Dirichlet convolution, and 1D weight bounds
for the multi-scale Maynard-Tao sieve.
-/

/-- Exact type of `Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re`. -/
abbrev GrhProgHyp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
      (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

/-! ### Primorials and squarefree arithmetic -/

def primorial (D : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, p

lemma primorial_pos (D : ℕ) : 0 < primorial D := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (mem_filter.mp hp).2.pos

lemma prime_dvd_finset_prod_iff {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) :
    p ∣ ∏ a ∈ s, f a ↔ ∃ a ∈ s, p ∣ f a := by
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp [mem_insert]

lemma prod_le_prod_nonneg {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (mem_insert_self a s)
    have hfs : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => hf x (mem_insert_of_mem hx)
    have hih := ih (fun x hx => hf x (mem_insert_of_mem hx)) (fun x hx => hfg x (mem_insert_of_mem hx))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

lemma prod_le_one_nonneg {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    (∏ a ∈ s, f a) ≤ 1 := by
  have := prod_le_prod_nonneg hf0 hf1
  simpa only [Finset.prod_const_one] using this

lemma prime_dvd_primorial_iff {p D : ℕ} (hp : p.Prime) :
    p ∣ primorial D ↔ p ≤ D := by
  unfold primorial
  rw [prime_dvd_finset_prod_iff hp]
  constructor
  · rintro ⟨q, hq, hpd⟩
    have hqI := mem_Icc.mp (mem_filter.mp hq).1
    have hqp := (mem_filter.mp hq).2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpd
    omega
  · intro hpD
    exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpD⟩, hp⟩, dvd_rfl⟩

lemma coprime_primorial_iff {n D : ℕ} :
    Nat.Coprime n (primorial D) ↔ ∀ p : ℕ, p.Prime → p ∣ n → D < p := by
  constructor
  · intro hcop p hp hpn
    by_contra hle
    push Not at hle
    have hpd : p ∣ primorial D := (prime_dvd_primorial_iff hp).mpr hle
    have hdvd : p ∣ Nat.gcd n (primorial D) := Nat.dvd_gcd hpn hpd
    rw [hcop.gcd_eq_one] at hdvd
    exact hp.not_dvd_one hdvd
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have h1 : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have h2 : p ∣ primorial D := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hgt : D < p := h p hp h1
    have hle : p ≤ D := (prime_dvd_primorial_iff hp).mp h2
    omega

lemma squarefree_of_dvd {d n : ℕ} (hn : Squarefree n) (hd : d ∣ n) : Squarefree d :=
  hn.squarefree_of_dvd hd

lemma coprime_div_of_squarefree {d n : ℕ} (hn : Squarefree n) (hd : d ∣ n) :
    Nat.Coprime d (n / d) := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  rw [← hmul] at hn
  exact (Nat.squarefree_mul_iff.mp hn).1

lemma totient_eq_prod_primeFactors {n : ℕ} (hn : Squarefree n) (hn0 : n ≠ 0) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  have h1 := Nat.totient_eq_mul_prod_factors n
  have hrad : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hn
  have hdiv : ∀ p ∈ n.primeFactors, p ∣ n := fun p hp => Nat.dvd_of_mem_primeFactors hp
  -- Use induction on primeFactors via `Squarefree`
  clear h1 hdiv
  induction hn_card : n.primeFactors.card generalizing n with
  | zero =>
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hn_card
    rw [hpf, Finset.prod_empty] at hrad
    subst hrad
    simp
  | succ k ih =>
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    set m := n / p
    have hm_mul : p * m = n := Nat.mul_div_cancel' hpd
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm_mul; exact hn0 hm_mul.symm
    have hcop : Nat.Coprime p m := coprime_div_of_squarefree hn hpd
    have hm_sq : Squarefree m := squarefree_of_dvd hn ⟨p, by rw [mul_comm]; exact hm_mul.symm⟩
    have hpf_eq : n.primeFactors = insert p m.primeFactors := by
      rw [← hm_mul, Nat.primeFactors_mul hpp.ne_zero hm0, hpp.primeFactors, singleton_union]
    have hp_not_m : p ∉ m.primeFactors := by
      intro hmem
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
      exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
    have hcard_m : m.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_m] at hn_card
      omega
    rw [hpf_eq, Finset.prod_insert hp_not_m, ← hm_mul, Nat.totient_mul hcop, Nat.totient_prime hpp,
        ih hm_sq hm0 (Nat.prod_primeFactors_of_squarefree hm_sq) hcard_m]

lemma totient_lcm_mul_gcd {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    (Nat.lcm d e).totient * (Nat.gcd d e).totient = d.totient * e.totient := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have he0 : e ≠ 0 := he.ne_zero
  have hgcd_sq : Squarefree (Nat.gcd d e) := squarefree_of_dvd hd (Nat.gcd_dvd_left d e)
  have hlcm_sq : Squarefree (Nat.lcm d e) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp_dvd : p * p ∣ d ∨ p * p ∣ e := by
      -- Since `p` is prime, `v_p(lcm d e) = max (v_p d) (v_p e)`
      have h2 : 2 ≤ (Nat.lcm d e).factorization p := by
        have hlcm0 : Nat.lcm d e ≠ 0 := Nat.lcm_ne_zero hd0 he0
        have := (hp.pow_dvd_iff_le_factorization hlcm0).mp (show p ^ 2 ∣ Nat.lcm d e by rwa [sq])
        exact this
      rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply] at h2
      rcases le_max_iff.mp h2 with h2d | h2e
      · left; simpa only [sq] using (hp.pow_dvd_iff_le_factorization hd0).mpr h2d
      · right; simpa only [sq] using (hp.pow_dvd_iff_le_factorization he0).mpr h2e
    rcases hp_dvd with h | h
    · exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp) h
    · exact (Nat.squarefree_iff_prime_squarefree.mp he p hp) h
  have hlcm0 : Nat.lcm d e ≠ 0 := Nat.lcm_ne_zero hd0 he0
  have hgcd0 : Nat.gcd d e ≠ 0 := Nat.gcd_ne_zero_left hd0
  rw [totient_eq_prod_primeFactors hlcm_sq hlcm0, totient_eq_prod_primeFactors hgcd_sq hgcd0,
      totient_eq_prod_primeFactors hd hd0, totient_eq_prod_primeFactors he he0]
  have hun : (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, mem_union]
    constructor
    · rintro ⟨hp, hpl, _⟩
      have hpm : p ∣ d * e := dvd_trans hpl (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
      rcases hp.dvd_mul.mp hpm with hpd | hpe
      · exact Or.inl ⟨hp, hpd, hd0⟩
      · exact Or.inr ⟨hp, hpe, he0⟩
    · rintro (⟨hp, hpd, _⟩ | ⟨hp, hpe, _⟩)
      · exact ⟨hp, dvd_trans hpd (Nat.dvd_lcm_left d e), hlcm0⟩
      · exact ⟨hp, dvd_trans hpe (Nat.dvd_lcm_right d e), hlcm0⟩
  have hin : (Nat.gcd d e).primeFactors = d.primeFactors ∩ e.primeFactors :=
    Nat.primeFactors_gcd hd0 he0
  rw [hun, hin]
  exact Finset.prod_union_inter

lemma moebius_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ArithmeticFunction.moebius (a * b) =
      ArithmeticFunction.moebius a * ArithmeticFunction.moebius b :=
  ArithmeticFunction.IsMultiplicative.map_mul_of_coprime ArithmeticFunction.isMultiplicative_moebius h

lemma moebius_sq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
  have h := ArithmeticFunction.moebius_apply_of_squarefree hn
  rw [h]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma moebius_eq_zero_of_not_squarefree {n : ℕ} (hn : ¬ Squarefree n) :
    ArithmeticFunction.moebius n = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn

lemma sum_divisors_moebius_div_totient {m : ℕ} (hm : Squarefree m) :
    (∑ c ∈ m.divisors, (ArithmeticFunction.moebius c : ℝ) * (c : ℝ) / (c.totient : ℝ)) =
      (ArithmeticFunction.moebius m : ℝ) / (m.totient : ℝ) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  induction hcard : m.primeFactors.card generalizing m with
  | zero =>
    have hpf : m.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hm1 : m = 1 := by
      have := Nat.prod_primeFactors_of_squarefree hm
      rw [hpf, Finset.prod_empty] at this
      exact this.symm
    subst hm1; simp
  | succ k ih =>
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    set r := m / p
    have hmul : p * r = m := Nat.mul_div_cancel' hpd
    have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hm0 hmul.symm
    have hcop : Nat.Coprime p r := coprime_div_of_squarefree hm hpd
    have hr_sq : Squarefree r := squarefree_of_dvd hm ⟨p, by rw [mul_comm]; exact hmul.symm⟩
    have hp_not_r : p ∉ r.primeFactors := by
      intro hmem
      exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
    have hcard_r : r.primeFactors.card = k := by
      have hpf_eq : m.primeFactors = insert p r.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul hpp.ne_zero hr0, hpp.primeFactors, singleton_union]
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_r] at hcard
      omega
    have hdiv_eq : m.divisors = r.divisors ∪ r.divisors.image (fun c => p * c) := by
      rw [← hmul]
      ext x
      simp only [Nat.mem_divisors, mem_union, mem_image]
      constructor
      · rintro ⟨hx, _⟩
        by_cases hpx : p ∣ x
        · right
          obtain ⟨c, rfl⟩ := hpx
          exact ⟨c, ⟨(Nat.mul_dvd_mul_iff_left hpp.pos).mp hx, hr0⟩, rfl⟩
        · left
          exact ⟨(hpp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hx, hr0⟩
      · rintro (⟨hx, _⟩ | ⟨c, ⟨hc, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hx p, mul_ne_zero hpp.ne_zero hr0⟩
        · exact ⟨Nat.mul_dvd_mul_left p hc, mul_ne_zero hpp.ne_zero hr0⟩
    have hdisj : Disjoint r.divisors (r.divisors.image (fun c => p * c)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨c, _, rfl⟩ := mem_image.mp hx2
      have hpr : p ∣ r := dvd_trans (dvd_mul_right p c) (Nat.dvd_of_mem_divisors hx1)
      exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpr)
    rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpp.pos h)]
    have hterm : ∀ c ∈ r.divisors,
        (ArithmeticFunction.moebius (p * c) : ℝ) * ((p * c : ℕ) : ℝ) / ((p * c).totient : ℝ) =
        (-(p : ℝ) / ((p : ℝ) - 1)) * ((ArithmeticFunction.moebius c : ℝ) * (c : ℝ) / (c.totient : ℝ)) := by
      intro c hc
      have hcr : c ∣ r := Nat.dvd_of_mem_divisors hc
      have hpc : Nat.Coprime p c := hcop.coprime_dvd_right hcr
      rw [moebius_mul_coprime hpc, ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_mul hpc,
          Nat.totient_prime hpp]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hc_ne : (c.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hc)).ne'
      push_cast
      rw [hp1]
      field_simp [hp1_ne, hc_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← one_add_mul, ih hr_sq hr0 hcard_r]
    rw [← hmul, moebius_mul_coprime hcop, ArithmeticFunction.moebius_apply_prime hpp,
        Nat.totient_mul hcop, Nat.totient_prime hpp]
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      linarith
    have htr_ne : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr0)).ne'
    push_cast
    rw [hp1]
    field_simp [hp1_ne, htr_ne]
    ring

lemma sum_divisors_moebius_mul_div_totient {r g : ℕ} (hr : Squarefree r) (hgr : g ∣ r) :
    (∑ d ∈ r.divisors.filter (fun d => g ∣ d),
      (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) / (d.totient : ℝ)) =
      (ArithmeticFunction.moebius r : ℝ) * (g : ℝ) / (r.totient : ℝ) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  set m := r / g
  have hmul : g * m = r := Nat.mul_div_cancel' hgr
  have hg0 : g ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact hr0 hmul.symm
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hr0 hmul.symm
  have hcop : Nat.Coprime g m := coprime_div_of_squarefree hr hgr
  have hm_sq : Squarefree m := squarefree_of_dvd hr ⟨g, by rw [mul_comm]; exact hmul.symm⟩
  have hset : r.divisors.filter (fun d => g ∣ d) = m.divisors.image (fun c => g * c) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hdr, _⟩, ⟨c, rfl⟩⟩
      refine ⟨c, ⟨?_, hm0⟩, rfl⟩
      rw [← hmul] at hdr
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hg0)).mp hdr
    · rintro ⟨c, ⟨hcm, _⟩, rfl⟩
      exact ⟨⟨by rw [← hmul]; exact Nat.mul_dvd_mul_left g hcm, hr0⟩, dvd_mul_right g c⟩
  rw [hset, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) h)]
  have hterm : ∀ c ∈ m.divisors,
      (ArithmeticFunction.moebius (g * c) : ℝ) * ((g * c : ℕ) : ℝ) / ((g * c).totient : ℝ) =
      ((ArithmeticFunction.moebius g : ℝ) * (g : ℝ) / (g.totient : ℝ)) *
        ((ArithmeticFunction.moebius c : ℝ) * (c : ℝ) / (c.totient : ℝ)) := by
    intro c hc
    have hgc : Nat.Coprime g c := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)
    rw [moebius_mul_coprime hgc, Nat.totient_mul hgc]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_divisors_moebius_div_totient hm_sq]
  rw [← hmul, moebius_mul_coprime hcop, Nat.totient_mul hcop]
  push_cast
  ring

/-! ### Modified totient `totient2` for `S_2` diagonalization -/

def totient2 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p - 2)

lemma totient2_one : totient2 1 = 1 := by simp [totient2]

lemma totient2_prime {p : ℕ} (hp : p.Prime) : totient2 p = p - 2 := by
  simp [totient2, hp.primeFactors]

lemma totient2_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    totient2 (a * b) = totient2 a * totient2 b := by
  unfold totient2
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hpp := Nat.prime_of_mem_primeFactors hpa
  exact hpp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))

lemma totient2_pos {m : ℕ} (hodd : ∀ p ∈ m.primeFactors, 3 ≤ p) : 0 < totient2 m := by
  unfold totient2
  exact Finset.prod_pos fun p hp => by have := hodd p hp; omega

lemma sum_divisors_totient2 {m : ℕ} (hm : Squarefree m) (hodd : ∀ p ∈ m.primeFactors, 3 ≤ p) :
    (∑ g ∈ m.divisors, totient2 g) = m.totient := by
  have hm0 : m ≠ 0 := hm.ne_zero
  induction hcard : m.primeFactors.card generalizing m with
  | zero =>
    have hpf : m.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hm1 : m = 1 := by
      have := Nat.prod_primeFactors_of_squarefree hm
      rw [hpf, Finset.prod_empty] at this
      exact this.symm
    subst hm1; simp [totient2]
  | succ k ih =>
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := hodd p hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    set r := m / p
    have hmul : p * r = m := Nat.mul_div_cancel' hpd
    have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hm0 hmul.symm
    have hcop : Nat.Coprime p r := coprime_div_of_squarefree hm hpd
    have hr_sq : Squarefree r := squarefree_of_dvd hm ⟨p, by rw [mul_comm]; exact hmul.symm⟩
    have hp_not_r : p ∉ r.primeFactors := by
      intro hmem
      exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
    have hpf_eq : m.primeFactors = insert p r.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hpp.ne_zero hr0, hpp.primeFactors, singleton_union]
    have hcard_r : r.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_r] at hcard
      omega
    have hodd_r : ∀ q ∈ r.primeFactors, 3 ≤ q := fun q hq => hodd q (hpf_eq ▸ mem_insert_of_mem hq)
    have hdiv_eq : m.divisors = r.divisors ∪ r.divisors.image (fun c => p * c) := by
      rw [← hmul]
      ext x
      simp only [Nat.mem_divisors, mem_union, mem_image]
      constructor
      · rintro ⟨hx, _⟩
        by_cases hpx : p ∣ x
        · right; obtain ⟨c, rfl⟩ := hpx
          exact ⟨c, ⟨(Nat.mul_dvd_mul_iff_left hpp.pos).mp hx, hr0⟩, rfl⟩
        · left; exact ⟨(hpp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hx, hr0⟩
      · rintro (⟨hx, _⟩ | ⟨c, ⟨hc, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hx p, mul_ne_zero hpp.ne_zero hr0⟩
        · exact ⟨Nat.mul_dvd_mul_left p hc, mul_ne_zero hpp.ne_zero hr0⟩
    have hdisj : Disjoint r.divisors (r.divisors.image (fun c => p * c)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨c, _, rfl⟩ := mem_image.mp hx2
      exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans (dvd_mul_right p c) (Nat.dvd_of_mem_divisors hx1)))
    rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpp.pos h)]
    have hterm : ∀ c ∈ r.divisors, totient2 (p * c) = (p - 2) * totient2 c := by
      intro c hc
      have hc0 : c ≠ 0 := (Nat.pos_of_mem_divisors hc).ne'
      have hpc : Nat.Coprime p c := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)
      rw [totient2_mul_coprime hpc hpp.ne_zero hc0, totient2_prime hpp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih hr_sq hodd_r hr0 hcard_r]
    rw [← hmul, Nat.totient_mul hcop, Nat.totient_prime hpp]
    have : 1 + (p - 2) = p - 1 := by omega
    calc
      r.totient + (p - 2) * r.totient = (1 + (p - 2)) * r.totient := by ring
      _ = (p - 1) * r.totient := by rw [this]

/-! ### Inverse-square totient tails -/

lemma sum_inv_sq_tail_le (D N : ℕ) (hD : 4 ≤ D) :
    (∑ m ∈ Finset.Icc D N, (1 : ℝ) / (m : ℝ) ^ 2) ≤ 2 / (D : ℝ) := by
  have hterm : ∀ m ∈ Finset.Icc D N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    have hm2 : 2 ≤ m := by have := (mem_Icc.mp hm).1; omega
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (m : ℝ) := by linarith
    have heq : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [heq]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos h2 h1) ?_
    nlinarith only [hmR]
  have h1 := Finset.sum_le_sum hterm
  have htel : (∑ m ∈ Finset.Icc D N, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))) ≤ 1 / ((D : ℝ) - 1) := by
    by_cases hDN : D ≤ N
    · have hrec : ∀ k : ℕ, (∑ m ∈ Finset.Icc D (D + k), (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))) =
          1 / ((D : ℝ) - 1) - 1 / ((D + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have heq : Finset.Icc D (D + (k + 1)) = insert (D + k + 1) (Finset.Icc D (D + k)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          have hnm : D + k + 1 ∉ Finset.Icc D (D + k) := by simp only [mem_Icc]; omega
          rw [heq, Finset.sum_insert hnm, ih]
          push_cast; ring
      have hNk : N = D + (N - D) := by omega
      rw [hNk, hrec (N - D)]
      have : (0 : ℝ) ≤ 1 / ((D + (N - D) : ℕ) : ℝ) := by positivity
      linarith
    · have hemp : Finset.Icc D N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by linarith
      positivity
  have h2 : 1 / ((D : ℝ) - 1) ≤ 2 / (D : ℝ) := by
    have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  exact (h1.trans htel).trans h2

lemma sum_inv_prime_sub_one_sq_le (D N : ℕ) (hD : 4 ≤ D) :
    (∑ p ∈ (Finset.Ioc D N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 2 / (D : ℝ) := by
  have hsub : ((Finset.Ioc D N).filter Nat.Prime).image (fun p => p - 1) ⊆ Finset.Icc D N := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    have hI := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p => p - 1) ↑((Finset.Ioc D N).filter Nat.Prime) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (mem_Ioc.mp (mem_filter.mp (Finset.mem_coe.mp hp1)).1).1
    have h2 := (mem_Ioc.mp (mem_filter.mp (Finset.mem_coe.mp hp2)).1).1
    dsimp only at heq; omega
  have h1 : (∑ p ∈ (Finset.Ioc D N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) =
      ∑ m ∈ ((Finset.Ioc D N).filter Nat.Prime).image (fun p : ℕ => p - 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (mem_filter.mp hp).2.one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [h1]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_inv_sq_tail_le D N hD)

lemma prod_one_sub_ge_one_sub_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    1 - ∑ a ∈ s, f a ≤ ∏ a ∈ s, (1 - f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (mem_insert_self a s)
    have hfa1 : f a ≤ 1 := hf1 a (mem_insert_self a s)
    have hih := ih (fun x hx => hf0 x (mem_insert_of_mem hx)) (fun x hx => hf1 x (mem_insert_of_mem hx))
    have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf0 x (mem_insert_of_mem hx)
    nlinarith only [hfa0, hfa1, hih, hsum_nn]

lemma mul_totient2_div_sq_bounds {m D : ℕ} (hm : Squarefree m) (hD : 4 ≤ D)
    (hcop : Nat.Coprime m (primorial D)) :
    1 - 2 / (D : ℝ) ≤ (m : ℝ) * (totient2 m : ℝ) / (m.totient : ℝ) ^ 2 ∧
    (m : ℝ) * (totient2 m : ℝ) / (m.totient : ℝ) ^ 2 ≤ 1 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hrad : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
  have htot : m.totient = ∏ p ∈ m.primeFactors, (p - 1) := totient_eq_prod_primeFactors hm hm0
  have heq : (m : ℝ) * (totient2 m : ℝ) / (m.totient : ℝ) ^ 2 =
      ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    calc
      (m : ℝ) * (totient2 m : ℝ) / (m.totient : ℝ) ^ 2
          = ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) * ((∏ p ∈ m.primeFactors, (p - 2) : ℕ) : ℝ) /
              ((∏ p ∈ m.primeFactors, (p - 1) : ℕ) : ℝ) ^ 2 := by rw [hrad, htot]; rfl
      _ = ∏ p ∈ m.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
        push_cast
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
        have hp2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hpp.two_le, Nat.cast_ofNat]
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith
        rw [hp1, hp2]
        field_simp [hne]
        ring
  rw [heq]
  constructor
  · have hsub : m.primeFactors ⊆ (Finset.Ioc D m).filter Nat.Prime := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨coprime_primorial_iff.mp hcop p hpp hpd, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpd⟩, hpp⟩
    have hle1 : ∀ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp2]
      rw [div_le_one hpos]; nlinarith only [hp2]
    have h1 := prod_one_sub_ge_one_sub_sum m.primeFactors (fun p => (1 : ℝ) / ((p : ℝ) - 1) ^ 2)
      (fun _ _ => by positivity) hle1
    have h2 : (∑ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 2 / (D : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (sum_inv_prime_sub_one_sq_le D m hD)
    linarith only [h1, h2]
  · refine prod_le_one_nonneg (fun p hp => ?_) (fun p _ => sub_le_self _ (by positivity))
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp2]
    have : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one hpos]; nlinarith only [hp2]
    linarith

/-- Product expansion over powerset of primes: `∑ s ∈ P.powerset, f(∏ p ∈ s, p) = ∏ p ∈ P, (1 + f p)`
for multiplicative `f`. -/
lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α] (P : Finset α) (f : α → ℝ) :
    ∏ p ∈ P, (1 + f p) = ∑ s ∈ P.powerset, ∏ p ∈ s, f p := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    rw [Finset.prod_insert ha, Finset.powerset_insert, Finset.sum_union, ih,
        Finset.sum_image, one_add_mul]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
      rw [Finset.prod_insert has]
    · intro s1 hs1 s2 hs2 heq
      have h1 : a ∉ s1 := fun h => ha (Finset.mem_powerset.mp hs1 h)
      have h2 : a ∉ s2 := fun h => ha (Finset.mem_powerset.mp hs2 h)
      have := congrArg (fun t => t.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨t, _, rfl⟩ := mem_image.mp hs2
      exact ha (Finset.mem_powerset.mp hs1 (mem_insert_self a t))

lemma sum_inv_totient_sq_le (D N : ℕ) (hD : 4 ≤ D) :
    (∑ s ∈ (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D)),
      (1 : ℝ) / (s.totient : ℝ) ^ 2) ≤ Real.exp (2 / (D : ℝ)) := by
  set P := (Finset.Ioc D N).filter Nat.Prime
  set S := (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D))
  have hinj : ∀ s ∈ S, s.primeFactors ∈ P.powerset := by
    intro s hs
    obtain ⟨hI, hsq, hcop⟩ := mem_filter.mp hs
    rw [Finset.mem_powerset]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨coprime_primorial_iff.mp hcop p hpp hpd,
      (Nat.le_of_dvd (by have := (mem_Icc.mp hI).1; omega) hpd).trans (mem_Icc.mp hI).2⟩, hpp⟩
  have hpf_inj : Set.InjOn Nat.primeFactors (S : Set ℕ) := by
    intro a ha b hb heq
    have ha_sq := (mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb_sq := (mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, heq]
  have h1 : (∑ s ∈ S, (1 : ℝ) / (s.totient : ℝ) ^ 2) =
      ∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [Finset.sum_image hpf_inj]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨hI, hsq, _⟩ := mem_filter.mp hs
    have hs0 : s ≠ 0 := by have := (mem_Icc.mp hI).1; omega
    rw [totient_eq_prod_primeFactors hsq hs0]
    push_cast
    rw [← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.cast_sub hpp.one_le, Nat.cast_one, one_div]
  have hsub : S.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht; obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; exact hinj s hs
  have h2 : (∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, ((1 : ℝ) / ((p : ℝ) - 1) ^ 2)) ≤
      ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [prod_one_add_eq_sum_powerset]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have h3 : (∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [Real.exp_sum]
    exact prod_le_prod_nonneg (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) - 1) ^ 2)]
  exact (h1 ▸ h2).trans (h3.trans (Real.exp_le_exp.mpr (sum_inv_prime_sub_one_sq_le D N hD)))

lemma sum_inv_totient_sq_gt1_le (D N : ℕ) (hD : 4 ≤ D) :
    (∑ s ∈ (Finset.Icc 2 N).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D)),
      (1 : ℝ) / (s.totient : ℝ) ^ 2) ≤ 4 / (D : ℝ) := by
  have hsplit : (Finset.Icc 1 N).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D)) =
      if 1 ≤ N then insert 1 ((Finset.Icc 2 N).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D)))
      else ∅ := by
    split_ifs with hN
    · ext s; simp only [mem_filter, mem_Icc, mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hsq, hcop⟩
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · left; rfl
        · right; exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hsq, hcop⟩)
        · exact ⟨⟨le_rfl, hN⟩, squarefree_one, Nat.coprime_one_left _⟩
        · exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
    · ext s; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
  by_cases hN : 1 ≤ N
  · have h1 := sum_inv_totient_sq_le D N hD
    rw [hsplit] at h1
    simp only [hN, ↓reduceIte] at h1
    rw [Finset.sum_insert (by simp only [mem_filter, mem_Icc]; omega)] at h1
    simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one] at h1
    have hexp : Real.exp (2 / (D : ℝ)) ≤ 1 + 4 / (D : ℝ) := by
      have hx_nn : (0 : ℝ) ≤ 2 / (D : ℝ) := by positivity
      have hx_le : 2 / (D : ℝ) ≤ 1 / 2 := by
        have hDR : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hinv : Real.exp (2 / (D : ℝ)) ≤ 1 / (1 - 2 / (D : ℝ)) := by
        have hpos : 0 < 1 - 2 / (D : ℝ) := by linarith
        rw [le_div_iff₀ hpos]
        have := Real.add_one_le_exp (-(2 / (D : ℝ)))
        have hm := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 / (D : ℝ))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
        linarith
      have hrat : 1 / (1 - 2 / (D : ℝ)) ≤ 1 + 4 / (D : ℝ) := by
        have hpos : 0 < 1 - 2 / (D : ℝ) := by linarith
        rw [div_le_iff₀ hpos]
        have h4 : (4 : ℝ) / (D : ℝ) = 2 * (2 / (D : ℝ)) := by ring
        nlinarith only [hx_nn, hx_le, h4]
      exact hinv.trans hrat
    linarith only [h1, hexp]
  · have hemp : (Finset.Icc 2 N).filter (fun s => Squarefree s ∧ Nat.Coprime s (primorial D)) = ∅ := by
      ext s; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

/-! ### Exact Dirichlet convolution for `sqfHarmonic W u` -/


end TZPS
