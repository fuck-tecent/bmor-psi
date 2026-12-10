import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Mathlib

namespace Conjectures.Goldbach.Miech1968

open scoped BigOperators
open Complex Finset ArithmeticFunction
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux

noncomputable section

/-! ### Elementary quadratic character and Ramanujan-quadratic sums -/

def quadChar (p n : ℕ) : ℤ :=
  (((Finset.range p).filter (fun x => HMod.hMod (x ^ 2) p = HMod.hMod n p)).card : ℤ) - 1

def psi (q n : ℕ) : ℤ :=
  ∏ p ∈ q.primeFactors, quadChar p n

noncomputable def ramanujanSum (q : ℕ) (k : ℤ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
    e (((a : ℤ) * k : ℤ) / (q : ℝ))

noncomputable def quadArithSum (q n : ℕ) : ℂ :=
  ∑ x ∈ Finset.range q, ramanujanSum q ((x : ℤ) ^ 2 - (n : ℤ))

noncomputable def singTerm (q n : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) * (psi q n : ℝ)

noncomputable def singSeries (Q n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, singTerm q n

def prodPrimes (y : ℕ) : Finset ℕ :=
  (Finset.Icc 3 y).filter Nat.Prime

noncomputable def singProd (y n : ℕ) : ℝ :=
  ∏ p ∈ prodPrimes y, (1 - (quadChar p n : ℝ) / ((p : ℝ) - 1))

lemma coprime_hmod_iff (a q : ℕ) : Nat.Coprime (HMod.hMod a q) q ↔ Nat.Coprime a q := by
  have h := Nat.coprime_add_mul_right_left (m := HMod.hMod a q) (n := q) (k := a / q)
  have hdiv : HMod.hMod a q + q * (a / q) = a := Nat.mod_add_div a q
  rw [mul_comm q (a / q)] at hdiv
  rw [hdiv] at h
  exact h.symm

lemma coprime_of_modEq {a b q : ℕ} (h : a ≡ b [MOD q]) :
    Nat.Coprime a q ↔ Nat.Coprime b q := by
  rw [← coprime_hmod_iff a q, ← coprime_hmod_iff b q]
  exact h ▸ Iff.rfl

lemma quadChar_mod (p n : ℕ) : quadChar p (HMod.hMod n p) = quadChar p n := by
  simp [quadChar, Nat.mod_mod]

lemma quadChar_add_mul (p n k : ℕ) : quadChar p (n + k * p) = quadChar p n := by
  simp [quadChar, Nat.add_mul_mod_self_right]

lemma quadChar_two (n : ℕ) : quadChar 2 n = 0 := by
  unfold quadChar
  have hmod : HMod.hMod n 2 = 0 ∨ HMod.hMod n 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]
    have hf : (Finset.range 2).filter (fun x => HMod.hMod (x ^ 2) 2 = 0) = {0} := by decide
    rw [hf]; simp
  · rw [h1]
    have hf : (Finset.range 2).filter (fun x => HMod.hMod (x ^ 2) 2 = 1) = {1} := by decide
    rw [hf]; simp

lemma quadChar_abs_le_one {p : ℕ} (hp : Nat.Prime p) (n : ℕ) : |quadChar p n| ≤ 1 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  let F : Finset ℕ := (Finset.range p).filter (fun x => (x : ZMod p) ^ 2 = (n : ZMod p))
  have hcard : ((Finset.range p).filter (fun x => HMod.hMod (x ^ 2) p = HMod.hMod n p)).card ≤ 2 := by
    have hsub : (Finset.range p).filter (fun x => HMod.hMod (x ^ 2) p = HMod.hMod n p) ⊆ F := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have h1 : ((x ^ 2 : ℕ) : ZMod p) = (n : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' (x ^ 2) n p).mpr hx.2
      simpa [Nat.cast_pow] using h1
    refine (Finset.card_le_card hsub).trans ?_
    let S : Finset (ZMod p) := Finset.univ.filter (fun z : ZMod p => z ^ 2 = (n : ZMod p))
    have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (F : Set ℕ) := by
      intro x hx y hy heq
      have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp heq
      rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hmod
      exact hmod
    have hcard_le : F.card ≤ S.card := by
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    refine hcard_le.trans ?_
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have ha2 : a ^ 2 = (n : ZMod p) := (Finset.mem_filter.mp ha).2
      have hsub2 : S ⊆ {a, -a} := by
        intro z hz
        have hz2 : z ^ 2 = a ^ 2 := (Finset.mem_filter.mp hz).2.trans ha2.symm
        have hfac : (z - a) * (z + a) = 0 := by ring_nf; rw [hz2]; ring
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have : z = a := sub_eq_zero.mp h1; simp [this]
        · have : z = -a := eq_neg_of_add_eq_zero_left h2; simp [this]
      exact (Finset.card_le_card hsub2).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  unfold quadChar
  rw [abs_le]
  omega

lemma sum_quadChar_range {p : ℕ} (hp : 0 < p) :
    ∑ n ∈ Finset.range p, quadChar p n = 0 := by
  unfold quadChar
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hcount : ∑ n ∈ Finset.range p,
      ((Finset.range p).filter (fun x => HMod.hMod (x ^ 2) p = HMod.hMod n p)).card = p := by
    have h1 : ∀ n ∈ Finset.range p,
        ((Finset.range p).filter (fun x => HMod.hMod (x ^ 2) p = HMod.hMod n p)).card =
        ∑ x ∈ Finset.range p, if HMod.hMod (x ^ 2) p = n then 1 else 0 := by
      intro n hn
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hn), Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ x ∈ Finset.range p,
        (∑ n ∈ Finset.range p, if HMod.hMod (x ^ 2) p = n then 1 else 0) = 1 := by
      intro x _
      rw [Finset.sum_eq_single (HMod.hMod (x ^ 2) p)]
      · simp
      · intro n _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ hp)) hnot
    rw [Finset.sum_congr rfl h2]
    simp
  have hcast : (∑ n ∈ Finset.range p,
      (((Finset.range p).filter (fun x => HMod.hMod (x ^ 2) p = HMod.hMod n p)).card : ℤ)) = (p : ℤ) := by
    exact_mod_cast hcount
  linarith

lemma psi_one (n : ℕ) : psi 1 n = 1 := by
  simp [psi]

lemma psi_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) : psi p n = quadChar p n := by
  simp [psi, hp.primeFactors]

lemma psi_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) (n : ℕ) :
    psi (a * b) n = psi a n * psi b n := by
  unfold psi
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]

lemma psi_even {q : ℕ} (hq : q ≠ 0) (heven : 2 ∣ q) (n : ℕ) : psi q n = 0 := by
  unfold psi
  have hmem : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hq⟩
  exact Finset.prod_eq_zero hmem (quadChar_two n)

lemma psi_abs_le_one (q n : ℕ) : |psi q n| ≤ 1 := by
  unfold psi
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, |quadChar p n| ≤ 1) → |∏ p ∈ S, quadChar p n| ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p S hpS ih =>
      intro h
      rw [Finset.prod_insert hpS, abs_mul]
      have h1 := h p (Finset.mem_insert_self p S)
      have h2 := ih fun r hr => h r (Finset.mem_insert_of_mem hr)
      nlinarith [abs_nonneg (quadChar p n), abs_nonneg (∏ r ∈ S, quadChar r n)]
  exact hgen q.primeFactors fun p hp => quadChar_abs_le_one (Nat.prime_of_mem_primeFactors hp) n

lemma psi_abs_le_one_real (q n : ℕ) : |(psi q n : ℝ)| ≤ 1 := by
  have h := psi_abs_le_one q n
  exact_mod_cast h

lemma psi_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    psi (∏ p ∈ S, p) n = ∏ p ∈ S, quadChar p n := by
  unfold psi
  rw [primeFactors_prod_primes hS]

/-! ### Exact evaluation of `quadArithSum` for squarefree moduli -/

lemma ramanujanSum_mod (q : ℕ) {k₁ k₂ : ℤ} (hmod : (q : ℤ) ∣ (k₁ - k₂)) :
    ramanujanSum q k₁ = ramanujanSum q k₂ := by
  by_cases hq0 : q = 0
  · subst hq0; simp [ramanujanSum]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  obtain ⟨t, ht⟩ := hmod
  unfold ramanujanSum
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdiff : ((a : ℤ) * k₁ : ℤ) / (q : ℝ) = ((a : ℤ) * k₂ : ℤ) / (q : ℝ) + ((a : ℤ) * t : ℤ) := by
    have hk1 : k₁ = k₂ + (q : ℤ) * t := by linarith
    rw [hk1]
    push_cast
    field_simp [hqR]
  rw [hdiff, e_add, e_int, mul_one]

lemma card_coprime_Icc_eq (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun a _ => HMod.hMod a q) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt a (by omega)), ?_⟩
    rw [Nat.coprime_comm]
    exact (coprime_hmod_iff a q).mpr ha.2
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
    by_cases haq : a = q
    · subst haq
      rw [Nat.mod_self] at hab
      have hq1 : a = 1 := by simpa [Nat.Coprime] using ha.2
      omega
    · by_cases hbq : b = q
      · subst hbq
        rw [Nat.mod_self] at hab
        have hq1 : b = 1 := by simpa [Nat.Coprime] using hb.2
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
        exact hab
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    by_cases hb0 : b = 0
    · subst hb0
      have hq1 : q = 1 := by simpa [Nat.Coprime] using hb.2
      refine ⟨1, ?_, by simp [hq1]⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, by simp [hq1]⟩
    · refine ⟨b, ?_, Nat.mod_eq_of_lt hb.1⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hb.2.symm⟩

lemma norm_ramanujanSum_le (q : ℕ) (k : ℤ) : ‖ramanujanSum q k‖ ≤ (Nat.totient q : ℝ) := by
  unfold ramanujanSum
  calc ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          e (((a : ℤ) * k : ℤ) / (q : ℝ))‖
      ≤ ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖e (((a : ℤ) * k : ℤ) / (q : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), (1 : ℝ) :=
        Finset.sum_congr rfl fun a _ => norm_e _
    _ = (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) := by simp
    _ ≤ (Nat.totient q : ℝ) := by
        by_cases hq : q = 0
        · subst hq; simp
        · rw [card_coprime_Icc_eq q (by omega)]

lemma ramanujanSum_prime {p : ℕ} (hp : Nat.Prime p) (k : ℤ) :
    ramanujanSum p k = if (p : ℤ) ∣ k then ((p : ℂ) - 1) else -1 := by
  have hp_pos : 0 < p := hp.pos
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfilt : (Finset.Icc 1 p).filter (fun a => Nat.Coprime a p) = Finset.Ico 1 p := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hcop⟩
      refine ⟨h1, ?_⟩
      by_contra hge
      have haq : a = p := by omega
      subst haq
      have h1' : a = 1 := by simpa [Nat.Coprime] using hcop
      exact hp.ne_one h1'
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by omega⟩, ?_⟩
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt h1 h2
  unfold ramanujanSum
  rw [hfilt]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have hterm : ∀ a ∈ Finset.Ico 1 p, e (((a : ℤ) * ((p : ℤ) * t) : ℤ) / (p : ℝ)) = 1 := by
      intro a _
      have heq : (((a : ℤ) * ((p : ℤ) * t) : ℤ) : ℝ) / (p : ℝ) = (((a : ℤ) * t : ℤ) : ℝ) := by
        push_cast; field_simp [hpR]
      rw [heq, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  · set ζ : ℂ := e ((k : ℝ) / (p : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, e] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hre : (k : ℝ) / (p : ℝ) = (m : ℝ) := by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero
        have hmul : (((k : ℝ) / (p : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) =
            (m : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
          convert hm using 1 <;> push_cast <;> ring
        have hc := mul_right_cancel₀ (mul_ne_zero h2pi hI) hmul
        exact_mod_cast hc
      have hkp : (k : ℝ) = (p : ℝ) * (m : ℝ) := by
        have := (div_eq_iff hpR).mp hre
        linarith
      have hkz : k = (p : ℤ) * m := by exact_mod_cast hkp
      exact hdvd ⟨m, hkz⟩
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ, e]
      rw [← Complex.exp_nat_mul]
      have heq : (p : ℂ) * (((2 * Real.pi * ((k : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        push_cast
        field_simp [hpC]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ a ∈ Finset.range p, ζ ^ a = 0 := by
      have h := geom_sum_mul ζ p
      rw [hζp, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne)
    have hsplit : ∑ a ∈ Finset.range p, ζ ^ a = 1 + ∑ a ∈ Finset.Ico 1 p, ζ ^ a := by
      have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp_pos
      rw [← Finset.add_sum_erase _ _ h0, pow_zero]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    have hpow : ∀ a ∈ Finset.Ico 1 p, e (((a : ℤ) * k : ℤ) / (p : ℝ)) = ζ ^ a := by
      intro a _
      dsimp only [ζ, e]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    rw [Finset.sum_congr rfl hpow]
    linear_combination hgeom - hsplit

lemma quadArithSum_prime {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    quadArithSum p n = (p : ℂ) * (quadChar p n : ℂ) := by
  unfold quadArithSum
  have hterm : ∀ x ∈ Finset.range p,
      ramanujanSum p ((x : ℤ) ^ 2 - (n : ℤ)) =
      if HMod.hMod (x ^ 2) p = HMod.hMod n p then ((p : ℂ) - 1) else -1 := by
    intro x _
    rw [ramanujanSum_prime hp]
    have hiff : ((p : ℤ) ∣ ((x : ℤ) ^ 2 - (n : ℤ))) ↔ HMod.hMod (x ^ 2) p = HMod.hMod n p := by
      constructor
      · intro h
        obtain ⟨t, ht⟩ := h
        have hm : ((x ^ 2 : ℕ) : ℤ) ≡ (n : ℕ) [ZMOD p] := Int.modEq_iff_dvd.mpr ⟨-t, by push_cast; linarith⟩
        exact Int.natCast_modEq_iff.mp hm
      · intro h
        have hnat : x ^ 2 ≡ n [MOD p] := h
        have hm : ((x ^ 2 : ℕ) : ℤ) ≡ (n : ℕ) [ZMOD p] := Int.natCast_modEq_iff.mpr hnat
        obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hm
        exact ⟨-t, by push_cast at ht; linarith⟩
    by_cases h : HMod.hMod (x ^ 2) p = HMod.hMod n p
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hd => h (hiff.mp hd)), if_neg h]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ x ∈ Finset.range p, (if HMod.hMod (x ^ 2) p = HMod.hMod n p then ((p : ℂ) - 1) else -1) =
      (∑ x ∈ Finset.range p, if HMod.hMod (x ^ 2) p = HMod.hMod n p then (p : ℂ) else 0) - (p : ℂ) := by
    have hsub : ∀ x ∈ Finset.range p,
        (if HMod.hMod (x ^ 2) p = HMod.hMod n p then ((p : ℂ) - 1) else -1) =
        (if HMod.hMod (x ^ 2) p = HMod.hMod n p then (p : ℂ) else 0) - 1 := by
      intro x _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold quadChar
  push_cast
  ring

lemma ramanujanSum_mul_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) (k : ℤ) :
    ramanujanSum (a * b) k = ramanujanSum a k * ramanujanSum b k := by
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero (a * b) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hIcc_eq_range : ∀ q : ℕ, 1 ≤ q →
      ∀ F : ℕ → ℂ, (∀ x y : ℕ, HMod.hMod x q = HMod.hMod y q → F x = F y) →
      ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q), F r =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), F r := by
    intro q hq F hF
    refine Finset.sum_bij (fun r _ => HMod.hMod r q) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt r (by omega)), (coprime_hmod_iff r q).mpr hr.2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      by_cases h1 : r₁ = q
      · subst h1; rw [Nat.mod_self] at heq
        have hq1 : r₁ = 1 := by simpa [Nat.Coprime] using hr₁.2
        omega
      · by_cases h2 : r₂ = q
        · subst h2; rw [Nat.mod_self] at heq
          have hq1 : r₂ = 1 := by simpa [Nat.Coprime] using hr₂.2
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
          exact heq
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        have hq1 : q = 1 := by simpa [Nat.Coprime] using hr.2
        refine ⟨1, ?_, by simp [hq1]⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, by omega⟩, by simp [hq1]⟩
      · refine ⟨r, ?_, Nat.mod_eq_of_lt hr.1⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hr.2⟩
    · intro r _
      exact (hF (HMod.hMod r q) r (Nat.mod_mod r q)).symm
  have hper : ∀ q : ℕ, 1 ≤ q → ∀ x y : ℕ, HMod.hMod x q = HMod.hMod y q →
      e (((x : ℤ) * k : ℤ) / (q : ℝ)) = e (((y : ℤ) * k : ℤ) / (q : ℝ)) := by
    intro q hq x y hxy
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdvd : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
      have hm : ((x : ℤ) ≡ (y : ℤ) [ZMOD q]) := Int.natCast_modEq_iff.mpr hxy
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hm
      exact ⟨-t, by linarith⟩
    obtain ⟨t, ht⟩ := hdvd
    have heq : (((x : ℤ) * k : ℤ) : ℝ) / (q : ℝ) = (((y : ℤ) * k : ℤ) : ℝ) / (q : ℝ) + ((t * k : ℤ) : ℝ) := by
      have hx : (x : ℤ) = (y : ℤ) + (q : ℤ) * t := by linarith
      rw [hx]; push_cast; field_simp [hqR]
    rw [heq, e_add, e_int, mul_one]
  unfold ramanujanSum
  rw [hIcc_eq_range (a * b) (Nat.mul_pos ha hb) _ (hper (a * b) (Nat.mul_pos ha hb)),
    hIcc_eq_range a ha _ (hper a ha), hIcc_eq_range b hb _ (hper b hb)]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hba_mul : (b : ZMod a)⁻¹ * (b : ZMod a) = 1 :=
    ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime b a).mpr hcop.symm)
  have hab_mul : (a : ZMod b)⁻¹ * (a : ZMod b) = 1 :=
    ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime a b).mpr hcop)
  refine (Finset.sum_bij (fun p _ => HMod.hMod (p.1 * b + p.2 * a) (a * b)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)), ?_⟩
    rw [coprime_hmod_iff]
    refine Nat.Coprime.mul_right ?_ ?_
    · have hmod : p.1 * b + p.2 * a ≡ p.1 * b [MOD a] := Nat.add_mul_mod_self_right _ _ _
      exact (coprime_of_modEq hmod).mpr (hp.1.2.mul_left hcop.symm)
    · have hmod : p.1 * b + p.2 * a ≡ p.2 * a [MOD b] := by
        change HMod.hMod (p.1 * b + p.2 * a) b = HMod.hMod (p.2 * a) b
        rw [add_comm, Nat.add_mul_mod_self_right]
      exact (coprime_of_modEq hmod).mpr (hp.2.2.mul_left hcop)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    have hmod_ab : p₁.1 * b + p₁.2 * a ≡ p₂.1 * b + p₂.2 * a [MOD a * b] := heq
    have hmod_a : p₁.1 * b ≡ p₂.1 * b [MOD a] := by
      have h1 := hmod_ab.of_dvd (dvd_mul_right a b)
      have h2 : p₁.1 * b + p₁.2 * a ≡ p₁.1 * b [MOD a] := Nat.add_mul_mod_self_right _ _ _
      have h3 : p₂.1 * b + p₂.2 * a ≡ p₂.1 * b [MOD a] := Nat.add_mul_mod_self_right _ _ _
      exact h2.symm.trans (h1.trans h3)
    have hmod_b : p₁.2 * a ≡ p₂.2 * a [MOD b] := by
      have h1 := hmod_ab.of_dvd (dvd_mul_left b a)
      have h2 : p₁.1 * b + p₁.2 * a ≡ p₁.2 * a [MOD b] := by
        change HMod.hMod (p₁.1 * b + p₁.2 * a) b = HMod.hMod (p₁.2 * a) b
        rw [add_comm, Nat.add_mul_mod_self_right]
      have h3 : p₂.1 * b + p₂.2 * a ≡ p₂.2 * a [MOD b] := by
        change HMod.hMod (p₂.1 * b + p₂.2 * a) b = HMod.hMod (p₂.2 * a) b
        rw [add_comm, Nat.add_mul_mod_self_right]
      exact h2.symm.trans (h1.trans h3)
    have hp1_eq : p₁.1 = p₂.1 := by
      have hz : (p₁.1 : ZMod a) * (b : ZMod a) = (p₂.1 : ZMod a) * (b : ZMod a) := by
        simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ a).mpr hmod_a
      have hz' : (p₁.1 : ZMod a) = (p₂.1 : ZMod a) := by
        calc (p₁.1 : ZMod a) = (p₁.1 : ZMod a) * (b : ZMod a) * (b : ZMod a)⁻¹ := by
              rw [mul_assoc, mul_comm (b : ZMod a), hba_mul, mul_one]
          _ = (p₂.1 : ZMod a) * (b : ZMod a) * (b : ZMod a)⁻¹ := by rw [hz]
          _ = (p₂.1 : ZMod a) := by rw [mul_assoc, mul_comm (b : ZMod a), hba_mul, mul_one]
      have hm := (ZMod.natCast_eq_natCast_iff' p₁.1 p₂.1 a).mp hz'
      rwa [Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] at hm
    have hp2_eq : p₁.2 = p₂.2 := by
      have hz : (p₁.2 : ZMod b) * (a : ZMod b) = (p₂.2 : ZMod b) * (a : ZMod b) := by
        simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ b).mpr hmod_b
      have hz' : (p₁.2 : ZMod b) = (p₂.2 : ZMod b) := by
        calc (p₁.2 : ZMod b) = (p₁.2 : ZMod b) * (a : ZMod b) * (a : ZMod b)⁻¹ := by
              rw [mul_assoc, mul_comm (a : ZMod b), hab_mul, mul_one]
          _ = (p₂.2 : ZMod b) * (a : ZMod b) * (a : ZMod b)⁻¹ := by rw [hz]
          _ = (p₂.2 : ZMod b) := by rw [mul_assoc, mul_comm (a : ZMod b), hab_mul, mul_one]
      have hm := (ZMod.natCast_eq_natCast_iff' p₁.2 p₂.2 b).mp hz'
      rwa [Nat.mod_eq_of_lt hp₁.2.1, Nat.mod_eq_of_lt hp₂.2.1] at hm
    exact Prod.ext hp1_eq hp2_eq
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    let x1 : ZMod a := (r : ZMod a) * ((b : ZMod a)⁻¹)
    let x2 : ZMod b := (r : ZMod b) * ((a : ZMod b)⁻¹)
    refine ⟨(x1.val, x2.val), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      have hr_a : Nat.Coprime r a := (Nat.coprime_mul_iff_right.mp hr.2).1
      have hr_b : Nat.Coprime r b := (Nat.coprime_mul_iff_right.mp hr.2).2
      have hx1_cop : Nat.Coprime x1.val a := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        have hu : IsUnit ((b : ZMod a)⁻¹) := ⟨⟨(b : ZMod a)⁻¹, (b : ZMod a), hba_mul, by rwa [mul_comm]⟩, rfl⟩
        exact ((ZMod.isUnit_iff_coprime r a).mpr hr_a).mul hu
      have hx2_cop : Nat.Coprime x2.val b := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        have hu : IsUnit ((a : ZMod b)⁻¹) := ⟨⟨(a : ZMod b)⁻¹, (a : ZMod b), hab_mul, by rwa [mul_comm]⟩, rfl⟩
        exact ((ZMod.isUnit_iff_coprime r b).mpr hr_b).mul hu
      exact ⟨⟨Finset.mem_range.mpr x1.val_lt, hx1_cop⟩, ⟨Finset.mem_range.mpr x2.val_lt, hx2_cop⟩⟩
    · have hmod_a : x1.val * b + x2.val * a ≡ r [MOD a] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
        dsimp only [x1]
        rw [mul_assoc, hba_mul, mul_one]
      have hmod_b : x1.val * b + x2.val * a ≡ r [MOD b] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add]
        dsimp only [x2]
        rw [mul_assoc, hab_mul, mul_one]
      have hmod_ab : x1.val * b + x2.val * a ≡ r [MOD a * b] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_a, hmod_b⟩
      change HMod.hMod (x1.val * b + x2.val * a) (a * b) = HMod.hMod r (a * b) at hmod_ab
      rw [hmod_ab, Nat.mod_eq_of_lt hr.1]
  · intro p _
    rw [hper (a * b) (Nat.mul_pos ha hb) (HMod.hMod (p.1 * b + p.2 * a) (a * b)) (p.1 * b + p.2 * a) (Nat.mod_mod _ _)]
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← e_add]
    congr 1
    push_cast
    field_simp [haR, hbR]

lemma quadArithSum_mul_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) (n : ℕ) :
    quadArithSum (a * b) n = quadArithSum a n * quadArithSum b n := by
  unfold quadArithSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun x _ => (HMod.hMod x a, HMod.hMod x b)) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x ha),
      Finset.mem_range.mpr (Nat.mod_lt x hb)⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_range] at hx₁ hx₂
    have h1 : x₁ ≡ x₂ [MOD a] := congrArg Prod.fst heq
    have h2 : x₁ ≡ x₂ [MOD b] := congrArg Prod.snd heq
    have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    change HMod.hMod x₁ (a * b) = HMod.hMod x₂ (a * b) at h12
    rwa [Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at h12
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    let z := Nat.chineseRemainder hcop p.1 p.2
    refine ⟨HMod.hMod z.val (a * b), Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)), ?_⟩
    have hm1 : HMod.hMod (HMod.hMod z.val (a * b)) a = p.1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right a b)]
      have h1 : z.val ≡ p.1 [MOD a] := z.property.1
      change HMod.hMod z.val a = HMod.hMod p.1 a at h1
      rwa [Nat.mod_eq_of_lt hp.1] at h1
    have hm2 : HMod.hMod (HMod.hMod z.val (a * b)) b = p.2 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
      have h2 : z.val ≡ p.2 [MOD b] := z.property.2
      change HMod.hMod z.val b = HMod.hMod p.2 b at h2
      rwa [Nat.mod_eq_of_lt hp.2] at h2
    exact Prod.ext hm1 hm2
  · intro x _
    rw [ramanujanSum_mul_coprime ha hb hcop]
    have ha_dvd : (a : ℤ) ∣ (((x : ℤ) ^ 2 - (n : ℤ)) - (((HMod.hMod x a : ℕ) : ℤ) ^ 2 - (n : ℤ))) := by
      have hm : (x : ℤ) ≡ (HMod.hMod x a : ℤ) [ZMOD a] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq x a).symm
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (hm.pow 2)
      exact ⟨-t, by linarith⟩
    have hb_dvd : (b : ℤ) ∣ (((x : ℤ) ^ 2 - (n : ℤ)) - (((HMod.hMod x b : ℕ) : ℤ) ^ 2 - (n : ℤ))) := by
      have hm : (x : ℤ) ≡ (HMod.hMod x b : ℤ) [ZMOD b] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq x b).symm
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (hm.pow 2)
      exact ⟨-t, by linarith⟩
    rw [ramanujanSum_mod a ha_dvd, ramanujanSum_mod b hb_dvd]

lemma quadArithSum_one (n : ℕ) : quadArithSum 1 n = 1 := by
  simp only [quadArithSum, ramanujanSum, Finset.range_one, Finset.sum_singleton,
    Finset.Icc_self, Nat.coprime_one_right_eq_true, Finset.filter_true, Nat.cast_one,
    Int.cast_one, one_mul, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub, div_one]
  simpa using e_int (-(n : ℤ))

lemma quadArithSum_squarefree {q : ℕ} (hq : 1 ≤ q) (hsq : Squarefree q) (n : ℕ) :
    quadArithSum q n = (q : ℂ) * (psi q n : ℂ) := by
  have hfac : q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      quadArithSum (∏ p ∈ S, p) n = ((∏ p ∈ S, p : ℕ) : ℂ) * (psi (∏ p ∈ S, p) n : ℂ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [quadArithSum_one, psi_one]
    | @insert p S hpS ih =>
      intro hpr
      have hp : Nat.Prime p := hpr p (Finset.mem_insert_self p S)
      have hS : ∀ r ∈ S, Nat.Prime r := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
      have hS_pos : 1 ≤ ∏ r ∈ S, r := Finset.one_le_prod' fun r hr => (hS r hr).one_le
      have hcop : Nat.Coprime p (∏ r ∈ S, r) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        obtain ⟨r, hr, hpr'⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
        have := (Nat.prime_dvd_prime_iff_eq hp (hS r hr)).mp hpr'
        subst this; exact hpS hr
      rw [Finset.prod_insert hpS, quadArithSum_mul_coprime hp.one_le hS_pos hcop,
        quadArithSum_prime hp, ih hS, psi_mul_coprime hp.ne_zero (by omega) hcop, psi_prime hp]
      push_cast; ring
  conv_lhs => rw [hfac]
  conv_rhs => rw [hfac]
  exact hgen q.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

lemma moebius_div_totient_mul_quadArithSum (q n : ℕ) (hq : 1 ≤ q) :
    ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
      (quadArithSum q n / (q : ℂ)) = (singTerm q n : ℂ) := by
  by_cases hsq : Squarefree q
  · rw [quadArithSum_squarefree hq hsq n]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel_left₀ _ hqC]
    unfold singTerm
    push_cast; ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    unfold singTerm
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-! ### Periodicity and orthogonality of `psi` for distinct squarefree moduli -/

lemma sum_psi_prod_eq_zero {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hsq₁ : Squarefree q₁) (hsq₂ : Squarefree q₂) (hne : q₁ ≠ q₂) :
    ∑ n ∈ Finset.range (Nat.lcm q₁ q₂), psi q₁ n * psi q₂ n = 0 := by
  let S := q₁.primeFactors ∪ q₂.primeFactors
  have hS_pr : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Nat.prime_of_mem_primeFactors h1
    · exact Nat.prime_of_mem_primeFactors h2
  have hL_eq : Nat.lcm q₁ q₂ = ∏ p ∈ S, p := by
    have h1 : q₁ = ∏ p ∈ q₁.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq₁).symm
    have h2 : q₂ = ∏ p ∈ q₂.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq₂).symm
    have hdvd1 : q₁ ∣ ∏ p ∈ S, p := by
      rw [h1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    have hdvd2 : q₂ ∣ ∏ p ∈ S, p := by
      rw [h2]
      exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right
    have hL_dvd : Nat.lcm q₁ q₂ ∣ ∏ p ∈ S, p := Nat.lcm_dvd hdvd1 hdvd2
    have hprod_dvd : ∏ p ∈ S, p ∣ Nat.lcm q₁ q₂ := by
      have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → (∀ p ∈ T, p ∣ Nat.lcm q₁ q₂) →
          ∏ p ∈ T, p ∣ Nat.lcm q₁ q₂ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ _; simp
        | @insert p T hpT ih =>
          intro hTpr hTdvd
          rw [Finset.prod_insert hpT]
          have hp := hTpr p (Finset.mem_insert_self p T)
          have hT' := fun r hr => hTpr r (Finset.mem_insert_of_mem hr)
          have hcop : Nat.Coprime p (∏ r ∈ T, r) := by
            rw [hp.coprime_iff_not_dvd]
            intro hd
            obtain ⟨r, hr, hpr⟩ := (prime_dvd_finset_prod_iff hp).mp hd
            have := (Nat.prime_dvd_prime_iff_eq hp (hT' r hr)).mp hpr
            subst this; exact hpT hr
          exact hcop.mul_dvd_of_dvd_of_dvd (hTdvd p (Finset.mem_insert_self p T))
            (ih hT' fun r hr => hTdvd r (Finset.mem_insert_of_mem hr))
      refine hgen S hS_pr fun p hp => ?_
      rcases Finset.mem_union.mp hp with h | h
      · exact (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_left q₁ q₂)
      · exact (Nat.dvd_of_mem_primeFactors h).trans (Nat.dvd_lcm_right q₁ q₂)
    exact Nat.dvd_antisymm hL_dvd hprod_dvd
  let g : ℕ → ℕ → ℤ := fun p n =>
    (if p ∈ q₁.primeFactors then quadChar p n else 1) *
    (if p ∈ q₂.primeFactors then quadChar p n else 1)
  have hprod_eq : ∀ n : ℕ, psi q₁ n * psi q₂ n = ∏ p ∈ S, g p n := by
    intro n
    dsimp only [g]
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold psi
      rw [← Finset.prod_filter]
      congr 1
      ext p; simp only [S, Finset.mem_filter, Finset.mem_union]; tauto
    · unfold psi
      rw [← Finset.prod_filter]
      congr 1
      ext p; simp only [S, Finset.mem_filter, Finset.mem_union]; tauto
  have hmod_g : ∀ p ∈ S, ∀ n : ℕ, g p (HMod.hMod n p) = g p n := by
    intro p _ n
    dsimp only [g]
    simp [quadChar_mod]
  have hcrt_sum : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      (∀ p ∈ T, ∀ n : ℕ, g p (HMod.hMod n p) = g p n) →
      ∑ n ∈ Finset.range (∏ p ∈ T, p), ∏ p ∈ T, g p n =
      ∏ p ∈ T, ∑ x ∈ Finset.range p, g p x := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert p T hpT ih =>
      intro hTpr hTmod
      have hp := hTpr p (Finset.mem_insert_self p T)
      have hT' := fun r hr => hTpr r (Finset.mem_insert_of_mem hr)
      have hP_pos : 1 ≤ ∏ r ∈ T, r := Finset.one_le_prod' fun r hr => (hT' r hr).one_le
      have hcop : Nat.Coprime p (∏ r ∈ T, r) := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        obtain ⟨r, hr, hpr⟩ := (prime_dvd_finset_prod_iff hp).mp hd
        have := (Nat.prime_dvd_prime_iff_eq hp (hT' r hr)).mp hpr
        subst this; exact hpT hr
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
      rw [← ih hT' (fun r hr => hTmod r (Finset.mem_insert_of_mem hr))]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun n _ => (HMod.hMod n p, HMod.hMod n (∏ r ∈ T, r))) ?_ ?_ ?_ ?_
      · intro n _
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hp.pos),
          Finset.mem_range.mpr (Nat.mod_lt n hP_pos)⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        rw [Finset.mem_range] at hn₁ hn₂
        have h1 : n₁ ≡ n₂ [MOD p] := congrArg Prod.fst heq
        have h2 : n₁ ≡ n₂ [MOD ∏ r ∈ T, r] := congrArg Prod.snd heq
        have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        change HMod.hMod n₁ (p * ∏ r ∈ T, r) = HMod.hMod n₂ (p * ∏ r ∈ T, r) at h12
        rwa [Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] at h12
      · intro ab hab
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
        let z := Nat.chineseRemainder hcop ab.1 ab.2
        refine ⟨HMod.hMod z.val (p * ∏ r ∈ T, r),
          Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hP_pos)), ?_⟩
        have hm1 : HMod.hMod (HMod.hMod z.val (p * ∏ r ∈ T, r)) p = ab.1 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p _)]
          have h1 : z.val ≡ ab.1 [MOD p] := z.property.1
          change HMod.hMod z.val p = HMod.hMod ab.1 p at h1
          rwa [Nat.mod_eq_of_lt hab.1] at h1
        have hm2 : HMod.hMod (HMod.hMod z.val (p * ∏ r ∈ T, r)) (∏ r ∈ T, r) = ab.2 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ p)]
          have h2 : z.val ≡ ab.2 [MOD ∏ r ∈ T, r] := z.property.2
          change HMod.hMod z.val (∏ r ∈ T, r) = HMod.hMod ab.2 (∏ r ∈ T, r) at h2
          rwa [Nat.mod_eq_of_lt hab.2] at h2
        exact Prod.ext hm1 hm2
      · intro n _
        rw [Finset.prod_insert hpT]
        congr 1
        · exact (hTmod p (Finset.mem_insert_self p T) n).symm
        · refine Finset.prod_congr rfl fun r hr => ?_
          have hrdvd : r ∣ ∏ t ∈ T, t := Finset.dvd_prod_of_mem _ hr
          have hmod_r : HMod.hMod (HMod.hMod n (∏ t ∈ T, t)) r = HMod.hMod n r :=
            Nat.mod_mod_of_dvd n hrdvd
          rw [← hTmod r (Finset.mem_insert_of_mem hr) (HMod.hMod n (∏ t ∈ T, t)), hmod_r,
            hTmod r (Finset.mem_insert_of_mem hr) n]
  rw [Finset.sum_congr rfl (fun n _ => hprod_eq n), hL_eq, hcrt_sum S hS_pr hmod_g]
  have hex : ∃ p ∈ S, (p ∈ q₁.primeFactors ∧ p ∉ q₂.primeFactors) ∨
      (p ∉ q₁.primeFactors ∧ p ∈ q₂.primeFactors) := by
    by_contra hall
    push Not at hall
    have hpf : q₁.primeFactors = q₂.primeFactors := by
      ext p
      constructor
      · intro h1
        exact (hall p (Finset.mem_union_left _ h1)).1 h1
      · intro h2
        by_contra h1
        exact (hall p (Finset.mem_union_right _ h2)).2 h1 h2
    have h1 := Nat.prod_primeFactors_of_squarefree hsq₁
    have h2 := Nat.prod_primeFactors_of_squarefree hsq₂
    rw [hpf] at h1
    exact hne (h1.symm.trans h2)
  obtain ⟨p₀, hp₀S, hp₀_xor⟩ := hex
  refine Finset.prod_eq_zero hp₀S ?_
  have hp₀_pos : 0 < p₀ := (hS_pr p₀ hp₀S).pos
  rcases hp₀_xor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hg : ∀ x, g p₀ x = quadChar p₀ x := fun x => by dsimp only [g]; rw [if_pos h1, if_neg h2, mul_one]
    simp_rw [hg]
    exact sum_quadChar_range hp₀_pos
  · have hg : ∀ x, g p₀ x = quadChar p₀ x := fun x => by dsimp only [g]; rw [if_neg h1, if_pos h2, one_mul]
    simp_rw [hg]
    exact sum_quadChar_range hp₀_pos

lemma abs_sum_Icc_psi_prod_le {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hsq₁ : Squarefree q₁) (hsq₂ : Squarefree q₂) (hne : q₁ ≠ q₂) (N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₂ n : ℝ))| ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
  let L : ℕ := Nat.lcm q₁ q₂
  have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
  have hL_le : L ≤ q₁ * q₂ :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd (dvd_mul_right q₁ q₂) (dvd_mul_left q₂ q₁))
  have hper : ∀ n : ℕ, psi q₁ (n + L) * psi q₂ (n + L) = psi q₁ n * psi q₂ n := by
    intro n
    have h1 : psi q₁ (n + L) = psi q₁ n := by
      unfold psi
      refine Finset.prod_congr rfl fun p hp => ?_
      have hdvd : p ∣ L := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_lcm_left q₁ q₂)
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, mul_comm, quadChar_add_mul]
    have h2 : psi q₂ (n + L) = psi q₂ n := by
      unfold psi
      refine Finset.prod_congr rfl fun p hp => ?_
      have hdvd : p ∣ L := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_lcm_right q₁ q₂)
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, mul_comm, quadChar_add_mul]
    rw [h1, h2]
  have hblock : ∀ a : ℕ, ∑ n ∈ Finset.Ico a (a + L), psi q₁ n * psi q₂ n = 0 := by
    intro a
    have h0 := sum_psi_prod_eq_zero hq₁ hq₂ hsq₁ hsq₂ hne
    have hshift : ∀ a : ℕ, ∑ n ∈ Finset.Ico a (a + L), psi q₁ n * psi q₂ n =
        ∑ n ∈ Finset.range L, psi q₁ n * psi q₂ n := by
      intro a
      induction a with
      | zero => simp [Nat.Ico_zero_eq_range]
      | succ k ih =>
        have h1 : Finset.Ico k (k + 1 + L) = insert k (Finset.Ico (k + 1) (k + 1 + L)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have h2 : Finset.Ico k (k + 1 + L) = insert (k + L) (Finset.Ico k (k + L)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hm1 : k ∉ Finset.Ico (k + 1) (k + 1 + L) := by simp
        have hm2 : k + L ∉ Finset.Ico k (k + L) := by simp
        have hs1 := congrArg (Finset.sum · (fun n => psi q₁ n * psi q₂ n)) h1
        have hs2 := congrArg (Finset.sum · (fun n => psi q₁ n * psi q₂ n)) h2
        rw [Finset.sum_insert hm1] at hs1
        rw [Finset.sum_insert hm2] at hs2
        have heq := hs1.symm.trans hs2
        rw [hper k] at heq
        linarith
    rw [hshift a, h0]
  have hIcc_bound : ∀ M : ℕ, |∑ n ∈ Finset.Icc 1 M, psi q₁ n * psi q₂ n| ≤ (L : ℤ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      by_cases hML : M ≤ L
      · calc |∑ n ∈ Finset.Icc 1 M, psi q₁ n * psi q₂ n|
            ≤ ∑ n ∈ Finset.Icc 1 M, |psi q₁ n * psi q₂ n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℤ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [abs_mul]
              have h1 := psi_abs_le_one q₁ n
              have h2 := psi_abs_le_one q₂ n
              nlinarith [abs_nonneg (psi q₁ n), abs_nonneg (psi q₂ n)]
          _ = (M : ℤ) := by simp
          _ ≤ (L : ℤ) := by exact_mod_cast hML
      · have hlt : M - L < M := by omega
        have hsplit : Finset.Icc 1 M = Finset.Icc 1 (M - L) ∪ Finset.Ico (M - L + 1) (M - L + 1 + L) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Icc 1 (M - L)) (Finset.Ico (M - L + 1) (M - L + 1 + L)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Icc] at hx1; rw [Finset.mem_Ico] at hx2; omega
        rw [hsplit, Finset.sum_union hdisj, hblock (M - L + 1), add_zero]
        exact ih (M - L) hlt
  have hZ : |(∑ n ∈ Finset.Icc 1 N, (psi q₁ n * psi q₂ n : ℤ))| ≤ (L : ℤ) := hIcc_bound N
  have hR : |(∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₂ n : ℝ))| ≤ (L : ℝ) := by
    have hcast : (∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₂ n : ℝ)) =
        ((∑ n ∈ Finset.Icc 1 N, psi q₁ n * psi q₂ n : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, ← Int.cast_abs]
    exact_mod_cast hZ
  exact hR.trans (by exact_mod_cast hL_le)

/-! ### Totient fourth-power lower bound and singular series mean-square estimates -/

lemma pow_three_le_sixteen_mul_totient_pow_four (q : ℕ) (hq : 1 ≤ q) :
    q ^ 3 ≤ 16 * (Nat.totient q) ^ 4 := by
  have hq0 : q ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hq0
  have htot := Nat.totient_eq_prod_factorization hq0
  have hkey : (q.factorization.prod (fun p e => p ^ e)) ^ 3 ≤
      16 * (q.factorization.prod (fun p e => p ^ (e - 1) * (p - 1))) ^ 4 := by
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow, ← Finset.prod_pow]
    let S := q.factorization.support
    have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (by simpa [S] using hp)
    have hge5 : ∀ p ∈ S, 5 ≤ p →
        (p ^ q.factorization p) ^ 3 ≤ (p ^ (q.factorization p - 1) * (p - 1)) ^ 4 := by
      intro p hp hp5
      have he : 1 ≤ q.factorization p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
      have hsplit : q.factorization p = (q.factorization p - 1) + 1 := by omega
      have hp3_le : p ^ 3 ≤ (p - 1) ^ 4 := by
        have h1 : p - 1 + 1 = p := by omega
        set u := p - 1
        have hu : 4 ≤ u := by omega
        have hu2 : 16 ≤ u ^ 2 := by nlinarith
        have hu3 : 64 ≤ u ^ 3 := by nlinarith
        have hsub : (u + 1) ^ 3 ≤ u ^ 4 := by nlinarith
        simpa [h1] using hsub
      calc (p ^ q.factorization p) ^ 3
          = (p ^ (q.factorization p - 1) * p) ^ 3 := by rw [← pow_succ, ← hsplit]
        _ = (p ^ (q.factorization p - 1)) ^ 3 * p ^ 3 := mul_pow _ _ 3
        _ ≤ (p ^ (q.factorization p - 1)) ^ 4 * (p - 1) ^ 4 := by
            refine Nat.mul_le_mul ?_ hp3_le
            exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)
        _ = (p ^ (q.factorization p - 1) * (p - 1)) ^ 4 := (mul_pow _ _ 4).symm
    have h2_le : ∀ e : ℕ, 1 ≤ e → (2 ^ e) ^ 3 ≤ 8 * (2 ^ (e - 1) * (2 - 1)) ^ 4 := by
      intro e he
      have hsplit : e = (e - 1) + 1 := by omega
      calc (2 ^ e) ^ 3 = (2 ^ (e - 1) * 2) ^ 3 := by rw [← pow_succ, ← hsplit]
        _ = 8 * (2 ^ (e - 1)) ^ 3 := by ring
        _ ≤ 8 * (2 ^ (e - 1)) ^ 4 :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega))
        _ = 8 * (2 ^ (e - 1) * (2 - 1)) ^ 4 := by simp
    have h3_le : ∀ e : ℕ, 1 ≤ e → (3 ^ e) ^ 3 ≤ 2 * (3 ^ (e - 1) * (3 - 1)) ^ 4 := by
      intro e he
      have hsplit : e = (e - 1) + 1 := by omega
      calc (3 ^ e) ^ 3 = (3 ^ (e - 1) * 3) ^ 3 := by rw [← pow_succ, ← hsplit]
        _ = 27 * (3 ^ (e - 1)) ^ 3 := by ring
        _ ≤ 32 * (3 ^ (e - 1)) ^ 4 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega))
        _ = 2 * (3 ^ (e - 1) * (3 - 1)) ^ 4 := by ring
    let f : ℕ → ℕ := fun p => (p ^ q.factorization p) ^ 3
    let g : ℕ → ℕ := fun p => (p ^ (q.factorization p - 1) * (p - 1)) ^ 4
    let S' := (S.erase 2).erase 3
    have hS'_le : ∏ p ∈ S', f p ≤ ∏ p ∈ S', g p := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hpS : p ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
      have hpr := hprime p hpS
      have hp5 : 5 ≤ p := by
        have h2 := hpr.two_le
        by_contra hlt
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact hp2 rfl
        · exact hp3 rfl
        · exact absurd hpr (by decide)
      exact hge5 p hpS hp5
    change ∏ p ∈ S, f p ≤ 16 * ∏ p ∈ S, g p
    by_cases h2 : 2 ∈ S
    · by_cases h3 : 3 ∈ S
      · have h3' : 3 ∈ S.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3⟩
        have he2 : 1 ≤ q.factorization 2 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h2)
        have he3 : 1 ≤ q.factorization 3 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h3)
        rw [← Finset.mul_prod_erase S f h2, ← Finset.mul_prod_erase (S.erase 2) f h3',
          ← Finset.mul_prod_erase S g h2, ← Finset.mul_prod_erase (S.erase 2) g h3']
        calc f 2 * (f 3 * ∏ p ∈ S', f p)
            ≤ (8 * g 2) * ((2 * g 3) * ∏ p ∈ S', g p) :=
              Nat.mul_le_mul (h2_le _ he2) (Nat.mul_le_mul (h3_le _ he3) hS'_le)
          _ = 16 * (g 2 * (g 3 * ∏ p ∈ S', g p)) := by ring
      · have hS'_eq : S' = S.erase 2 := Finset.erase_eq_of_notMem (fun h => h3 (Finset.mem_erase.mp h).2)
        have he2 : 1 ≤ q.factorization 2 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h2)
        rw [← Finset.mul_prod_erase S f h2, ← Finset.mul_prod_erase S g h2, ← hS'_eq]
        calc f 2 * ∏ p ∈ S', f p ≤ (8 * g 2) * ∏ p ∈ S', g p := Nat.mul_le_mul (h2_le _ he2) hS'_le
          _ = 8 * (g 2 * ∏ p ∈ S', g p) := by ring
          _ ≤ 16 * (g 2 * ∏ p ∈ S', g p) := Nat.mul_le_mul_right _ (by omega)
    · by_cases h3 : 3 ∈ S
      · have hS2 : S.erase 2 = S := Finset.erase_eq_of_notMem h2
        have hS'_eq : S' = S.erase 3 := by dsimp only [S']; rw [hS2]
        have he3 : 1 ≤ q.factorization 3 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h3)
        rw [← Finset.mul_prod_erase S f h3, ← Finset.mul_prod_erase S g h3, ← hS'_eq]
        calc f 3 * ∏ p ∈ S', f p ≤ (2 * g 3) * ∏ p ∈ S', g p := Nat.mul_le_mul (h3_le _ he3) hS'_le
          _ = 2 * (g 3 * ∏ p ∈ S', g p) := by ring
          _ ≤ 16 * (g 3 * ∏ p ∈ S', g p) := Nat.mul_le_mul_right _ (by omega)
      · have hS'_eq : S' = S := by
          dsimp only [S']
          rw [Finset.erase_eq_of_notMem h2, Finset.erase_eq_of_notMem h3]
        rw [← hS'_eq]
        exact hS'_le.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  simpa [hfac, htot] using hkey

lemma inv_totient_sq_le (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) / ((Nat.totient q : ℝ) ^ 2) ≤ 4 / ((q : ℝ) ^ (3 / 2 : ℝ)) := by
  have hnat := pow_three_le_sixteen_mul_totient_pow_four q hq
  have hreal : (q : ℝ) ^ 3 ≤ 16 * (Nat.totient q : ℝ) ^ 4 := by exact_mod_cast hnat
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsq : ((q : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (q : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hqpos.le]
    norm_num
  have hle : (q : ℝ) ^ (3 / 2 : ℝ) ≤ 4 * (Nat.totient q : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((q : ℝ) ^ (3 / 2 : ℝ) - 4 * (Nat.totient q : ℝ) ^ 2),
      Real.rpow_pos_of_pos hqpos (3 / 2 : ℝ)]
  rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hqpos _)]
  linarith

lemma exp_neg_two_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t + (2 * t) ^ 2 / 2 ≤ Real.exp (2 * t) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h2 : 1 ≤ (1 - t) * Real.exp (2 * t) := by
    have hprod : 1 ≤ (1 - t) * (1 + 2 * t + (2 * t) ^ 2 / 2) := by
      have : (1 - t) * (1 + 2 * t + (2 * t) ^ 2 / 2) - 1 = t * (1 - 2 * t ^ 2) := by ring
      have hsq : 2 * t ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    exact hprod.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

lemma sum_inv_prime_sub_one_le (y : ℕ) (hy : 4 ≤ y) :
    ∑ p ∈ prodPrimes y, (1 : ℝ) / ((p : ℝ) - 1) ≤ 3 * Real.log (Real.log (y : ℝ)) + 9 := by
  have h1 : ∑ p ∈ prodPrimes y, (1 : ℝ) / ((p : ℝ) - 1) ≤
      ∑ p ∈ prodPrimes y, (3 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    have : (3 / 2 : ℝ) * (1 / (p : ℝ)) * ((p : ℝ) - 1) - 1 = ((p : ℝ) - 3) / (2 * (p : ℝ)) := by
      field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
    have hnn : 0 ≤ ((p : ℝ) - 3) / (2 * (p : ℝ)) := by positivity
    linarith
  have hsub : prodPrimes y ⊆ (Finset.Icc 2 y).filter Nat.Prime := by
    intro p hp
    rw [prodPrimes, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have h2 : ∑ p ∈ prodPrimes y, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (y : ℝ)) + 6 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_prime_inv_le y hy)
  rw [← Finset.mul_sum] at h1
  linarith

lemma singProd_ge (y n : ℕ) (hy : 4 ≤ y) :
    Real.exp (-19) / (Real.log (y : ℝ)) ^ 6 ≤ singProd y n := by
  have hy_pos : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  have h3_mem : 3 ∈ prodPrimes y := by
    rw [prodPrimes, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, Nat.prime_three⟩
  unfold singProd
  rw [← Finset.mul_prod_erase _ _ h3_mem]
  have h3_ge : (1 / 2 : ℝ) ≤ 1 - (quadChar 3 n : ℝ) / ((3 : ℝ) - 1) := by
    have hq : (quadChar 3 n : ℝ) ≤ 1 := by
      have := (abs_le.mp (quadChar_abs_le_one Nat.prime_three n)).2
      exact_mod_cast this
    linarith
  have hrest_ge : Real.exp (-2 * ∑ p ∈ (prodPrimes y).erase 3, (1 : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ (prodPrimes y).erase 3, (1 - (quadChar p n : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) fun p hp => ?_
    have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hp_mem := (Finset.mem_erase.mp hp).2
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1
    have hp5 : 5 ≤ p := by
      by_contra hlt
      have : p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl
      · exact hp_ne3 rfl
      · exact absurd hp_pr (by decide)
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have ht0 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    have ht1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hexp := exp_neg_two_le_one_sub ht0 ht1
    have hqc : (quadChar p n : ℝ) ≤ 1 := by
      have := (abs_le.mp (quadChar_abs_le_one hp_pr n)).2
      exact_mod_cast this
    have hdiv : (quadChar p n : ℝ) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_right hqc (by linarith)
    linarith
  have hsum_le : ∑ p ∈ (prodPrimes y).erase 3, (1 : ℝ) / ((p : ℝ) - 1) ≤
      3 * Real.log (Real.log (y : ℝ)) + 9 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 3 _)
      (fun p hp _ => ?_)).trans (sum_inv_prime_sub_one_le y hy)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact div_nonneg zero_le_one (by linarith)
  have h2_ge : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; exact h2e
  have hexp_eq : Real.exp (-19) / (Real.log (y : ℝ)) ^ 6 =
      Real.exp (-1) * Real.exp (-2 * (3 * Real.log (Real.log (y : ℝ)) + 9)) := by
    rw [← Real.exp_add]
    have hlog_pow : Real.exp (-6 * Real.log (Real.log (y : ℝ))) = ((Real.log (y : ℝ)) ^ 6)⁻¹ := by
      rw [show -6 * Real.log (Real.log (y : ℝ)) = -(((6 : ℕ) : ℝ) * Real.log (Real.log (y : ℝ))) by push_cast; ring,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hlog_pos 6)]
    rw [show -1 + -2 * (3 * Real.log (Real.log (y : ℝ)) + 9) =
        -19 + -6 * Real.log (Real.log (y : ℝ)) by ring, Real.exp_add, hlog_pow, div_eq_mul_inv]
  rw [hexp_eq]
  refine mul_le_mul (h2_ge.trans h3_ge) ?_ (Real.exp_pos _).le (by linarith)
  exact (Real.exp_le_exp.mpr (by linarith)).trans hrest_ge

lemma singProd_eq_sum_powerset (y n : ℕ) :
    singProd y n = ∑ S ∈ (prodPrimes y).powerset, singTerm (∏ p ∈ S, p) n := by
  unfold singProd
  have hrewrite : ∀ p ∈ prodPrimes y,
      (1 - (quadChar p n : ℝ) / ((p : ℝ) - 1)) =
      (1 : ℝ) + (-(quadChar p n : ℝ) / ((p : ℝ) - 1)) := fun p _ => by ring
  rw [Finset.prod_congr rfl hrewrite, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSpr : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
  have hmoeb := moebius_prod_primes hSpr
  have hpsi := psi_prod_primes hSpr n
  have htot : (Nat.totient (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
    have hnat : Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
      clear hS hmoeb hpsi
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S hpS ih =>
        have hp := hSpr p (Finset.mem_insert_self p S)
        have hS' := fun r hr => hSpr r (Finset.mem_insert_of_mem hr)
        have hcop : Nat.Coprime p (∏ r ∈ S, r) := by
          rw [hp.coprime_iff_not_dvd]
          intro hd
          obtain ⟨r, hr, hpr⟩ := (prime_dvd_finset_prod_iff hp).mp hd
          have := (Nat.prime_dvd_prime_iff_eq hp (hS' r hr)).mp hpr
          subst this; exact hpS hr
        rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.totient_mul hcop,
          Nat.totient_prime hp, ih hS']
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => Nat.cast_sub (hSpr p hp).one_le
  unfold singTerm
  rw [hmoeb, htot, hpsi]
  simp only [Int.cast_prod]
  rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => by ring

lemma singSeries_sub_singProd_split (Q y n : ℕ) :
    singSeries Q n - singProd y n =
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Odd q ∧ ∃ p ∈ q.primeFactors, y < p),
        singTerm q n) -
      (∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p),
        singTerm (∏ p ∈ S, p) n) := by
  let A_set := (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Odd q ∧ ∀ p ∈ q.primeFactors, p ≤ y)
  let T_set := (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Odd q ∧ ∃ p ∈ q.primeFactors, y < p)
  let B_set := (prodPrimes y).powerset.filter (fun S => ∏ p ∈ S, p ≤ Q)
  let U_set := (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p)
  have h1 : singSeries Q n = ∑ q ∈ A_set, singTerm q n + ∑ q ∈ T_set, singTerm q n := by
    have hdisj : Disjoint A_set T_set := by
      rw [Finset.disjoint_left]
      intro q hA hT
      obtain ⟨_, _, _, hall⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, _, _, ⟨p, hp, hgt⟩⟩ := Finset.mem_filter.mp hT
      have := hall p hp; omega
    rw [← Finset.sum_union hdisj]
    unfold singSeries
    symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro q hq hnot
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    by_cases hsq : Squarefree q
    · by_cases hodd : Odd q
      · exfalso
        by_cases hall : ∀ p ∈ q.primeFactors, p ≤ y
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hsq, hodd, hall⟩))
        · push Not at hall
          exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hsq, hodd, hall⟩))
      · have heven : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
        unfold singTerm
        rw [psi_even (by omega) heven n]
        simp
    · unfold singTerm
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  have h2 : singProd y n = ∑ S ∈ B_set, singTerm (∏ p ∈ S, p) n + ∑ S ∈ U_set, singTerm (∏ p ∈ S, p) n := by
    rw [singProd_eq_sum_powerset]
    have hdisj : Disjoint B_set U_set := by
      rw [Finset.disjoint_left]
      intro S hB hU
      have h1 := (Finset.mem_filter.mp hB).2
      have h2 := (Finset.mem_filter.mp hU).2
      omega
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [B_set, U_set, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hS
      by_cases hle : ∏ p ∈ S, p ≤ Q
      · exact Or.inl ⟨hS, hle⟩
      · exact Or.inr ⟨hS, by omega⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hAB : ∑ q ∈ A_set, singTerm q n = ∑ S ∈ B_set, singTerm (∏ p ∈ S, p) n := by
    symm
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hSpr : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hS.1 hp)).2
      have hSge3 : ∀ p ∈ S, 3 ≤ p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS.1 hp)).1).1
      have hSle : ∀ p ∈ S, p ≤ y := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS.1 hp)).1).2
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Finset.one_le_prod' fun p hp => (hSpr p hp).one_le, hS.2⟩,
        squarefree_prod_primes hSpr, ?_, ?_⟩
      · have hodd_pr : ∀ p ∈ S, Odd p := fun p hp =>
          (hSpr p hp).odd_of_ne_two (by have := hSge3 p hp; omega)
        clear hS hSpr hSge3 hSle
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hpS ih =>
          rw [Finset.prod_insert hpS]
          exact (hodd_pr p (Finset.mem_insert_self p S)).mul
            (ih fun r hr => hodd_pr r (Finset.mem_insert_of_mem hr))
      · intro p hp
        rw [primeFactors_prod_primes hSpr] at hp
        exact hSle p hp
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : ∀ p ∈ S₁, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 hp)).2
      have h2 : ∀ p ∈ S₂, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 hp)).2
      rw [← primeFactors_prod_primes h1, ← primeFactors_prod_primes h2, heq]
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc] at hq
      refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hq.2.1⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun p hp => ?_, by rw [Nat.prod_primeFactors_of_squarefree hq.2.1]; exact hq.1.2⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2; subst h2
        exact (Nat.not_even_iff_odd.mpr hq.2.2.1) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
      have hge3 : 3 ≤ p := by have := hpr.two_le; omega
      rw [prodPrimes, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hge3, hq.2.2.2 p hp⟩, hpr⟩
    · intro _ _; rfl
  linarith

lemma prod_rpow_of_nonneg {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (σ : ℝ) :
    (∏ i ∈ S, f i) ^ σ = ∏ i ∈ S, (f i) ^ σ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma rankin_tail_bound (Q y n : ℕ) (hQ : 1 ≤ Q) (hy : 4 ≤ y) :
    |∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p),
        singTerm (∏ p ∈ S, p) n| ≤
      (Q : ℝ) ^ (-(1 / Real.log (y : ℝ))) * Real.exp 27 * (Real.log (y : ℝ)) ^ 9 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hy4 : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by linarith)
  let σ : ℝ := 1 / Real.log (y : ℝ)
  have hσ_pos : 0 < σ := by positivity
  have hterm_le : ∀ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p),
      |singTerm (∏ p ∈ S, p) n| ≤
        (Q : ℝ) ^ (-σ) * ∏ p ∈ S, ((p : ℝ) ^ σ / ((p : ℝ) - 1)) := by
    intro S hS
    have hSp := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hgt : Q < ∏ p ∈ S, p := (Finset.mem_filter.mp hS).2
    have hSpr : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hSp hp)).2
    have hP_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSpr p hp).pos
    have htot : (Nat.totient (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      have hnat : Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
        clear hS hSp hgt hP_pos
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hpS ih =>
          have hp := hSpr p (Finset.mem_insert_self p S)
          have hS' := fun r hr => hSpr r (Finset.mem_insert_of_mem hr)
          have hcop : Nat.Coprime p (∏ r ∈ S, r) := by
            rw [hp.coprime_iff_not_dvd]
            intro hd
            obtain ⟨r, hr, hpr⟩ := (prime_dvd_finset_prod_iff hp).mp hd
            have := (Nat.prime_dvd_prime_iff_eq hp (hS' r hr)).mp hpr
            subst this; exact hpS hr
          rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.totient_mul hcop,
            Nat.totient_prime hp, ih hS']
      rw [hnat, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => Nat.cast_sub (hSpr p hp).one_le
    have hden_pos : (0 : ℝ) < (Nat.totient (∏ p ∈ S, p) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hP_pos
    have hsing_abs : |singTerm (∏ p ∈ S, p) n| ≤ 1 / (Nat.totient (∏ p ∈ S, p) : ℝ) := by
      unfold singTerm
      rw [abs_mul, abs_div, abs_of_pos hden_pos]
      have hm : |((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℤ) : ℝ)| ≤ 1 := by
        rw [moebius_prod_primes hSpr]; simp
      have hp := psi_abs_le_one_real (∏ p ∈ S, p) n
      calc |((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℤ) : ℝ)| / (Nat.totient (∏ p ∈ S, p) : ℝ) *
              |(psi (∏ p ∈ S, p) n : ℝ)|
          ≤ (1 / (Nat.totient (∏ p ∈ S, p) : ℝ)) * 1 :=
            mul_le_mul (div_le_div_of_nonneg_right hm hden_pos.le) hp (abs_nonneg _) (by positivity)
        _ = 1 / (Nat.totient (∏ p ∈ S, p) : ℝ) := mul_one _
    have hrank : (1 : ℝ) ≤ (Q : ℝ) ^ (-σ) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ := by
      rw [Real.rpow_neg hQpos.le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos hQpos σ)]
      exact Real.rpow_le_rpow hQpos.le (by exact_mod_cast hgt.le) hσ_pos.le
    have hrpow_prod : ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ = ∏ p ∈ S, (p : ℝ) ^ σ := by
      rw [Nat.cast_prod, prod_rpow_of_nonneg _ _ (fun p _ => Nat.cast_nonneg p)]
    calc |singTerm (∏ p ∈ S, p) n|
        ≤ 1 / (Nat.totient (∏ p ∈ S, p) : ℝ) := hsing_abs
      _ ≤ ((Q : ℝ) ^ (-σ) * ((∏ p ∈ S, p : ℕ) : ℝ) ^ σ) / (Nat.totient (∏ p ∈ S, p) : ℝ) :=
          div_le_div_of_nonneg_right hrank hden_pos.le
      _ = (Q : ℝ) ^ (-σ) * ((∏ p ∈ S, (p : ℝ) ^ σ) / (∏ p ∈ S, ((p : ℝ) - 1))) := by
          rw [hrpow_prod, htot, mul_div_assoc]
      _ = (Q : ℝ) ^ (-σ) * ∏ p ∈ S, ((p : ℝ) ^ σ / ((p : ℝ) - 1)) := by
          rw [← Finset.prod_div_distrib]
  have hsum_all : ∑ S ∈ (prodPrimes y).powerset, ∏ p ∈ S, ((p : ℝ) ^ σ / ((p : ℝ) - 1)) =
      ∏ p ∈ prodPrimes y, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
  have hprod_le : ∏ p ∈ prodPrimes y, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) ≤
      Real.exp 27 * (Real.log (y : ℝ)) ^ 9 := by
    have hfac : ∀ p ∈ prodPrimes y,
        1 + (p : ℝ) ^ σ / ((p : ℝ) - 1) ≤ Real.exp (3 * (1 / ((p : ℝ) - 1))) := by
      intro p hp
      have hp_lo : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hp_hi : (p : ℝ) ≤ (y : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hps : (p : ℝ) ^ σ ≤ 3 := by
        rw [Real.rpow_def_of_pos (by linarith)]
        have hlogp : Real.log (p : ℝ) ≤ Real.log (y : ℝ) := Real.log_le_log (by linarith) hp_hi
        have hmul : Real.log (p : ℝ) * σ ≤ 1 := by
          dsimp only [σ]
          rw [mul_one_div, div_le_one hlogy]
          exact hlogp
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        exact (Real.exp_le_exp.mpr hmul).trans he3
      have hle : (p : ℝ) ^ σ / ((p : ℝ) - 1) ≤ 3 * (1 / ((p : ℝ) - 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hps (by linarith)
      linarith [Real.add_one_le_exp ((p : ℝ) ^ σ / ((p : ℝ) - 1)),
        Real.exp_le_exp.mpr hle]
    calc ∏ p ∈ prodPrimes y, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1))
        ≤ ∏ p ∈ prodPrimes y, Real.exp (3 * (1 / ((p : ℝ) - 1))) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) hfac
      _ = Real.exp (3 * ∑ p ∈ prodPrimes y, (1 : ℝ) / ((p : ℝ) - 1)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (3 * (3 * Real.log (Real.log (y : ℝ)) + 9)) :=
          Real.exp_le_exp.mpr (by linarith [sum_inv_prime_sub_one_le y hy])
      _ = Real.exp 27 * (Real.log (y : ℝ)) ^ 9 := by
          rw [show 3 * (3 * Real.log (Real.log (y : ℝ)) + 9) =
              27 + ((9 : ℕ) : ℝ) * Real.log (Real.log (y : ℝ)) by push_cast; ring,
            Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hlogy 9)]
  calc |∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p), singTerm (∏ p ∈ S, p) n|
      ≤ ∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p), |singTerm (∏ p ∈ S, p) n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p),
          ((Q : ℝ) ^ (-σ) * ∏ p ∈ S, ((p : ℝ) ^ σ / ((p : ℝ) - 1))) := Finset.sum_le_sum hterm_le
    _ = (Q : ℝ) ^ (-σ) * ∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p),
          ∏ p ∈ S, ((p : ℝ) ^ σ / ((p : ℝ) - 1)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (Q : ℝ) ^ (-σ) * ∑ S ∈ (prodPrimes y).powerset,
          ∏ p ∈ S, ((p : ℝ) ^ σ / ((p : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hQpos.le _)
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ => ?_
        refine Finset.prod_nonneg fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).1).1
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
    _ = (Q : ℝ) ^ (-σ) * ∏ p ∈ prodPrimes y, (1 + (p : ℝ) ^ σ / ((p : ℝ) - 1)) := by rw [hsum_all]
    _ ≤ (Q : ℝ) ^ (-σ) * (Real.exp 27 * (Real.log (y : ℝ)) ^ 9) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hQpos.le _)
    _ = (Q : ℝ) ^ (-(1 / Real.log (y : ℝ))) * Real.exp 27 * (Real.log (y : ℝ)) ^ 9 := by ring

lemma rough_tail_L2_bound (N Q y : ℕ) (hy : 1 ≤ y) :
    let T := (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Odd q ∧ ∃ p ∈ q.primeFactors, y < p)
    ∑ n ∈ Finset.Icc 1 N, (∑ q ∈ T, singTerm q n) ^ 2 ≤
      8 * (N : ℝ) / Real.sqrt (y : ℝ) + (Q : ℝ) ^ 4 := by
  intro T
  have hexp : ∑ n ∈ Finset.Icc 1 N, (∑ q ∈ T, singTerm q n) ^ 2 =
      ∑ q₁ ∈ T, ∑ q₂ ∈ T,
        (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) *
        (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₂ n : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, (∑ q ∈ T, singTerm q n) ^ 2
        = ∑ n ∈ Finset.Icc 1 N, ∑ q₁ ∈ T, ∑ q₂ ∈ T, singTerm q₁ n * singTerm q₂ n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = ∑ q₁ ∈ T, ∑ q₂ ∈ T, ∑ n ∈ Finset.Icc 1 N, singTerm q₁ n * singTerm q₂ n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by unfold singTerm; ring
  rw [hexp]
  have hsplit : ∀ q₁ ∈ T,
      (∑ q₂ ∈ T,
        (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) *
        (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₂ n : ℝ)) ≤
      (N : ℝ) / ((Nat.totient q₁ : ℝ) ^ 2) +
      ∑ q₂ ∈ T.erase q₁, (q₁ : ℝ) * (q₂ : ℝ) := by
    intro q₁ hq₁
    rw [← Finset.add_sum_erase _ _ hq₁]
    have hq₁_mem := Finset.mem_filter.mp hq₁
    have hq₁_1 : 1 ≤ q₁ := (Finset.mem_Icc.mp hq₁_mem.1).1
    have hdiag :
        (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) *
        (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₁ n : ℝ) ≤
        (N : ℝ) / ((Nat.totient q₁ : ℝ) ^ 2) := by
      have hm : (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) ^ 2) = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hq₁_mem.2.1]
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hsum : ∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₁ n : ℝ) ≤ (N : ℝ) := by
        calc ∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₁ n : ℝ)
            ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              have h := psi_abs_le_one_real q₁ n
              nlinarith [abs_le.mp h]
          _ = (N : ℝ) := by simp
      have heq : (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) *
          (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) =
          1 / ((Nat.totient q₁ : ℝ) ^ 2) := by
        rw [div_mul_div_comm, ← sq, ← sq, hm]
      rw [heq, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hsum (sq_nonneg _)
    have hoff :
        ∑ q₂ ∈ T.erase q₁,
          (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) *
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₂ n : ℝ) ≤
        ∑ q₂ ∈ T.erase q₁, (q₁ : ℝ) * (q₂ : ℝ) := by
      refine Finset.sum_le_sum fun q₂ hq₂ => ?_
      have hne : q₁ ≠ q₂ := Ne.symm (Finset.mem_erase.mp hq₂).1
      have hq₂_mem := Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2
      have hq₂_1 : 1 ≤ q₂ := (Finset.mem_Icc.mp hq₂_mem.1).1
      have h1 : |(((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ))| ≤ 1 := by
        have hphi : (1 : ℝ) ≤ (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hphip : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by linarith
        rw [abs_div, abs_of_pos hphip, div_le_one hphip,
          ArithmeticFunction.moebius_apply_of_squarefree hq₁_mem.2.1]
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
        exact hphi
      have h2 : |(((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ))| ≤ 1 := by
        have hphi : (1 : ℝ) ≤ (Nat.totient q₂ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hphip : (0 : ℝ) < (Nat.totient q₂ : ℝ) := by linarith
        rw [abs_div, abs_of_pos hphip, div_le_one hphip,
          ArithmeticFunction.moebius_apply_of_squarefree hq₂_mem.2.1]
        push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
        exact hphi
      have h3 := abs_sum_Icc_psi_prod_le hq₁_1 hq₂_1 hq₁_mem.2.1 hq₂_mem.2.1 hne N
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      calc |((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)| *
            |((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)| *
            |∑ n ∈ Finset.Icc 1 N, (psi q₁ n : ℝ) * (psi q₂ n : ℝ)|
          ≤ (1 * 1) * ((q₁ : ℝ) * (q₂ : ℝ)) :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) (by norm_num)
        _ = (q₁ : ℝ) * (q₂ : ℝ) := by ring
    linarith
  calc ∑ q₁ ∈ T, ∑ q₂ ∈ T, _
      ≤ ∑ q₁ ∈ T, ((N : ℝ) / ((Nat.totient q₁ : ℝ) ^ 2) + ∑ q₂ ∈ T.erase q₁, (q₁ : ℝ) * (q₂ : ℝ)) :=
        Finset.sum_le_sum hsplit
    _ = (∑ q₁ ∈ T, (N : ℝ) / ((Nat.totient q₁ : ℝ) ^ 2)) +
          ∑ q₁ ∈ T, ∑ q₂ ∈ T.erase q₁, (q₁ : ℝ) * (q₂ : ℝ) := Finset.sum_add_distrib
    _ ≤ 8 * (N : ℝ) / Real.sqrt (y : ℝ) + (Q : ℝ) ^ 4 := by
        refine add_le_add ?_ ?_
        · have hTsub : T ⊆ Finset.Ioc y Q := by
            intro q hq
            obtain ⟨hIcc, _, _, ⟨p, hp, hgt⟩⟩ := Finset.mem_filter.mp hq
            rw [Finset.mem_Icc] at hIcc
            have hple : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
            exact Finset.mem_Ioc.mpr ⟨by omega, hIcc.2⟩
          calc ∑ q ∈ T, (N : ℝ) / ((Nat.totient q : ℝ) ^ 2)
              ≤ ∑ q ∈ T, (N : ℝ) * (4 / ((q : ℝ) ^ (3 / 2 : ℝ))) := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
                rw [div_eq_mul_one_div]
                exact mul_le_mul_of_nonneg_left (inv_totient_sq_le q hq1) (Nat.cast_nonneg N)
            _ ≤ ∑ q ∈ Finset.Ioc y Q, (N : ℝ) * (4 / ((q : ℝ) ^ (3 / 2 : ℝ))) :=
                Finset.sum_le_sum_of_subset_of_nonneg hTsub fun _ _ _ => by positivity
            _ = 4 * (N : ℝ) * ∑ q ∈ Finset.Ioc y Q, (1 : ℝ) / ((q : ℝ) ^ (3 / 2 : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => by ring
            _ ≤ 4 * (N : ℝ) * (2 / Real.sqrt (y : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_tail y hy Q) (by positivity)
            _ = 8 * (N : ℝ) / Real.sqrt (y : ℝ) := by ring
        · calc ∑ q₁ ∈ T, ∑ q₂ ∈ T.erase q₁, (q₁ : ℝ) * (q₂ : ℝ)
              ≤ ∑ q₁ ∈ T, ∑ q₂ ∈ T, (q₁ : ℝ) * (q₂ : ℝ) :=
                Finset.sum_le_sum fun q₁ _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q₁ T) fun _ _ _ => by positivity
            _ ≤ ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q, (Q : ℝ) * (Q : ℝ) := by
                have hsub : T ⊆ Finset.Icc 1 Q := Finset.filter_subset _ _
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => by positivity).trans ?_
                refine Finset.sum_le_sum fun q₁ hq₁ => ?_
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
                refine Finset.sum_le_sum fun q₂ hq₂ => ?_
                have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq₁).2
                have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq₂).2
                exact mul_le_mul h1 h2 (Nat.cast_nonneg q₂) (Nat.cast_nonneg Q)
            _ = (Q : ℝ) ^ 4 := by simp; ring

/-! ### Exponential beats polylog helper and exceptional count for `singSeries` -/

lemma pow_le_exp_sqrt_mul (B c : ℝ) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → x ^ B ≤ C * Real.exp (c * Real.sqrt x) := by
  let k : ℕ := Nat.ceil (2 * B) + 1
  have hk_ge : 2 * B ≤ (k : ℝ) := (Nat.le_ceil (2 * B)).trans (by dsimp [k]; push_cast; linarith)
  refine ⟨(1 / c) ^ k * (k.factorial : ℝ), by positivity, fun x hx => ?_⟩
  have h1 : (c * Real.sqrt x) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * Real.sqrt x) :=
    Real.pow_div_factorial_le_exp (c * Real.sqrt x) (by positivity) k
  have h2 : (Real.sqrt x) ^ k ≤ (1 / c) ^ k * (k.factorial : ℝ) * Real.exp (c * Real.sqrt x) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / c) ^ k)
    rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hc.ne', one_pow, one_mul] at hmul
    linarith
  have h3 : x ^ B ≤ (Real.sqrt x) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact h3.trans h2

lemma rpow_log_le_rpow_mul (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → (Real.log x) ^ B ≤ C * x ^ δ := by
  refine ⟨(B / δ) ^ B, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div hx0.le (by positivity : 0 < δ / B)
  have h' : Real.log x ≤ (B / δ) * x ^ (δ / B) := by
    have heq : x ^ (δ / B) / (δ / B) = (B / δ) * x ^ (δ / B) := by field_simp
    linarith
  have hpow := Real.rpow_le_rpow hlog0 h' hB.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le,
    div_mul_cancel₀ _ hB.ne'] at hpow
  exact hpow

theorem singSeries_small_count (A : ℝ) (hA : 0 < A) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ 100 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        let Q : ℕ := Nat.floor ((N : ℝ) ^ (1 / 16 : ℝ))
        (((Finset.Icc 1 N).filter (fun n =>
          singSeries Q n < Real.exp (-19) / (2 * (Real.log (N : ℝ)) ^ 3))).card : ℝ) ≤
          C * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := pow_le_exp_sqrt_mul (15 / 2 : ℝ) (1 / 32 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := pow_le_exp_sqrt_mul (A + 6) (1 / 2 : ℝ) (by positivity) (by norm_num)
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := rpow_log_le_rpow_mul (A + 6) (3 / 4 : ℝ) (by positivity) (by norm_num)
  let c0 : ℝ := Real.exp (-19) / 2
  have hc0_pos : 0 < c0 := by positivity
  let L_thr : ℝ := max 100 ((32 * Real.log (2 * Real.exp 28 * C₁ / c0 + 2)) ^ 2 + 100)
  let N₀ : ℕ := max (2 ^ 17) (Nat.ceil (Real.exp L_thr) + 1)
  have hN₀_ge : 100 ≤ N₀ := le_trans (by norm_num) (le_max_left _ _)
  let C_tot : ℝ := (4 / c0 ^ 2) * (16 * C₂ + C₃)
  refine ⟨C_tot, N₀, by positivity, hN₀_ge, fun N hN => ?_⟩
  dsimp only
  let Q : ℕ := Nat.floor ((N : ℝ) ^ (1 / 16 : ℝ))
  let L : ℝ := Real.log (N : ℝ)
  have hN_ge_exp : Real.exp L_thr ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (Real.exp L_thr) : ℝ) ≤ (N : ℝ) := by
      have : Nat.ceil (Real.exp L_thr) ≤ N := le_trans (by omega) ((le_max_right _ _).trans hN)
      exact_mod_cast this
    exact (Nat.le_ceil _).trans h1
  have hL_ge : L_thr ≤ L := by
    dsimp only [L]
    have h := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at h
  have hL_ge_100 : 100 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 2 ^ 17 ≤ N := (le_max_left _ _).trans hN
    exact_mod_cast (show 0 < N by omega)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 17 ≤ N := (le_max_left _ _).trans hN
    exact_mod_cast (show 2 ≤ N by omega)
  have hN16_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
    have hpow : (2 : ℝ) ^ (16 : ℝ) ≤ (N : ℝ) := by
      have : 2 ^ 17 ≤ N := (le_max_left _ _).trans hN
      norm_num
      exact_mod_cast (show (65536 : ℕ) ≤ N by omega)
    have h := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hQ_pos : 1 ≤ Q := by
    have : 2 ≤ Q := Nat.le_floor hN16_ge2
    omega
  have hQ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 16 : ℝ))
    linarith
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  let y : ℕ := Nat.floor (Real.exp (Real.sqrt L))
  have hsqrtL_ge10 : 10 ≤ Real.sqrt L := by
    have h10 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h10]; exact Real.sqrt_le_sqrt hL_ge_100
  have hexp_ge10 : 10 ≤ Real.exp (Real.sqrt L) := by
    linarith [Real.add_one_le_exp (Real.sqrt L)]
  have hy_ge4 : 4 ≤ y := by
    have : 10 ≤ y := Nat.le_floor hexp_ge10
    omega
  have hy_le_exp : (y : ℝ) ≤ Real.exp (Real.sqrt L) := Nat.floor_le (Real.exp_pos _).le
  have hy_ge_half : (1 / 2 : ℝ) * Real.exp (Real.sqrt L) ≤ (y : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (Real.sqrt L))
    linarith
  have hlogy_le : Real.log (y : ℝ) ≤ Real.sqrt L := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) hy_le_exp
    rwa [Real.log_exp] at h
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hc0_div_eq : c0 / L ^ 3 = Real.exp (-19) / (2 * L ^ 3) := by
    dsimp only [c0]; rw [div_div]
  have hprod_ge : ∀ n : ℕ, 2 * (c0 / L ^ 3) ≤ singProd y n := by
    intro n
    have h1 := singProd_ge y n hy_ge4
    have h2 : (Real.log (y : ℝ)) ^ 6 ≤ L ^ 3 := by
      calc (Real.log (y : ℝ)) ^ 6 ≤ (Real.sqrt L) ^ 6 := pow_le_pow_left₀ hlogy_pos.le hlogy_le 6
        _ = ((Real.sqrt L) ^ 2) ^ 3 := by ring
        _ = L ^ 3 := by rw [Real.sq_sqrt hL_pos.le]
    have h3 : Real.exp (-19) / L ^ 3 ≤ Real.exp (-19) / (Real.log (y : ℝ)) ^ 6 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos hlogy_pos 6) h2
    have h4 : 2 * (c0 / L ^ 3) = Real.exp (-19) / L ^ 3 := by dsimp only [c0]; ring
    linarith
  have hrank_le : ∀ n : ℕ,
      |∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p), singTerm (∏ p ∈ S, p) n| ≤
        c0 / (2 * L ^ 3) := by
    intro n
    have h1 := rankin_tail_bound Q y n hQ_pos hy_ge4
    have hQ_rpow : (Q : ℝ) ^ (-(1 / Real.log (y : ℝ))) ≤ Real.exp (1 - Real.sqrt L / 16) := by
      have hQlog : L / 16 - 1 ≤ Real.log (Q : ℝ) := by
        have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) := by positivity
        have h := Real.log_le_log hpos1 hQ_ge_half
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne',
          Real.log_rpow hN_pos] at h
        have hloghalf : -1 ≤ Real.log (1 / 2 : ℝ) := by
          rw [one_div, Real.log_inv]
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        dsimp only [L]
        linarith
      rw [Real.rpow_def_of_pos (by exact_mod_cast hQ_pos)]
      refine Real.exp_le_exp.mpr ?_
      have hinv : 1 / Real.sqrt L ≤ 1 / Real.log (y : ℝ) :=
        one_div_le_one_div_of_le hlogy_pos hlogy_le
      have hdiv_ge : Real.sqrt L / 16 - 1 ≤ Real.log (Q : ℝ) / Real.log (y : ℝ) := by
        have hpos_num : 0 ≤ L / 16 - 1 := by linarith
        have hstep1 : (L / 16 - 1) / Real.sqrt L ≤ Real.log (Q : ℝ) / Real.log (y : ℝ) := by
          have ha : (L / 16 - 1) * (1 / Real.sqrt L) ≤ (L / 16 - 1) * (1 / Real.log (y : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv hpos_num
          have hb : (L / 16 - 1) * (1 / Real.log (y : ℝ)) ≤ Real.log (Q : ℝ) * (1 / Real.log (y : ℝ)) :=
            mul_le_mul_of_nonneg_right hQlog (by positivity)
          calc (L / 16 - 1) / Real.sqrt L
              = (L / 16 - 1) * (1 / Real.sqrt L) := by ring
            _ ≤ Real.log (Q : ℝ) * (1 / Real.log (y : ℝ)) := ha.trans hb
            _ = Real.log (Q : ℝ) / Real.log (y : ℝ) := by ring
        have hL_div : L / Real.sqrt L = Real.sqrt L := by
          rw [div_eq_iff (by positivity : Real.sqrt L ≠ 0), Real.mul_self_sqrt hL_pos.le]
        have hstep2 : Real.sqrt L / 16 - 1 ≤ (L / 16 - 1) / Real.sqrt L := by
          have heq : (L / 16 - 1) / Real.sqrt L = Real.sqrt L / 16 - 1 / Real.sqrt L := by
            rw [sub_div, div_div, mul_comm 16, ← div_div, hL_div]
          rw [heq]
          have : 1 / Real.sqrt L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        exact hstep2.trans hstep1
      rw [mul_neg, mul_one_div]
      linarith
    have hlogy9 : (Real.log (y : ℝ)) ^ 9 * L ^ 3 ≤ L ^ (15 / 2 : ℝ) := by
      have h9 : (Real.log (y : ℝ)) ^ 9 ≤ L ^ (9 / 2 : ℝ) := by
        calc (Real.log (y : ℝ)) ^ 9 ≤ (Real.sqrt L) ^ 9 := pow_le_pow_left₀ hlogy_pos.le hlogy_le 9
          _ = L ^ (9 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (L ^ (1 / 2 : ℝ)), ← Real.rpow_mul hL_pos.le]
              norm_num
      have h3 : L ^ 3 = L ^ (3 : ℝ) := (Real.rpow_natCast L 3).symm
      calc (Real.log (y : ℝ)) ^ 9 * L ^ 3
          ≤ L ^ (9 / 2 : ℝ) * L ^ (3 : ℝ) := by
            rw [h3]; exact mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = L ^ (15 / 2 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    have hC1_use : L ^ (15 / 2 : ℝ) ≤ C₁ * Real.exp ((1 / 32 : ℝ) * Real.sqrt L) := hC₁ L (by linarith)
    have hL_big : 2 * Real.exp 28 * C₁ / c0 ≤ Real.exp (Real.sqrt L / 32) := by
      have hpos_log : 0 ≤ 32 * Real.log (2 * Real.exp 28 * C₁ / c0 + 2) := by
        have h1 : 1 ≤ 2 * Real.exp 28 * C₁ / c0 + 2 := by
          have : 0 < 2 * Real.exp 28 * C₁ / c0 := by positivity
          linarith
        have := Real.log_nonneg h1
        linarith
      have hsq_le : (32 * Real.log (2 * Real.exp 28 * C₁ / c0 + 2)) ^ 2 ≤ L := by
        have := (le_max_right _ _).trans hL_ge
        linarith
      have hgt : 32 * Real.log (2 * Real.exp 28 * C₁ / c0 + 2) ≤ Real.sqrt L := by
        rw [← Real.sqrt_sq hpos_log]
        exact Real.sqrt_le_sqrt hsq_le
      have hexp := Real.exp_le_exp.mpr (by linarith : Real.log (2 * Real.exp 28 * C₁ / c0 + 2) ≤ Real.sqrt L / 32)
      rw [Real.exp_log (by positivity)] at hexp
      linarith
    have hprod_le : (Q : ℝ) ^ (-(1 / Real.log (y : ℝ))) * Real.exp 27 * (Real.log (y : ℝ)) ^ 9 * (2 * L ^ 3) ≤ c0 := by
      calc (Q : ℝ) ^ (-(1 / Real.log (y : ℝ))) * Real.exp 27 * (Real.log (y : ℝ)) ^ 9 * (2 * L ^ 3)
          = 2 * ((Q : ℝ) ^ (-(1 / Real.log (y : ℝ))) * Real.exp 27 * ((Real.log (y : ℝ)) ^ 9 * L ^ 3)) := by ring
        _ ≤ 2 * (Real.exp (1 - Real.sqrt L / 16) * Real.exp 27 * (C₁ * Real.exp ((1 / 32 : ℝ) * Real.sqrt L))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_right hQ_rpow (Real.exp_pos _).le) (hlogy9.trans hC1_use)
                (by positivity) (by positivity)) (by norm_num)
        _ = (2 * Real.exp 28 * C₁) * Real.exp (-(Real.sqrt L / 32)) := by
            have he : Real.exp (1 - Real.sqrt L / 16) * Real.exp 27 * Real.exp ((1 / 32 : ℝ) * Real.sqrt L) =
                Real.exp 28 * Real.exp (-(Real.sqrt L / 32)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; ring
            calc 2 * (Real.exp (1 - Real.sqrt L / 16) * Real.exp 27 * (C₁ * Real.exp ((1 / 32 : ℝ) * Real.sqrt L)))
                = 2 * C₁ * (Real.exp (1 - Real.sqrt L / 16) * Real.exp 27 * Real.exp ((1 / 32 : ℝ) * Real.sqrt L)) := by ring
              _ = 2 * C₁ * (Real.exp 28 * Real.exp (-(Real.sqrt L / 32))) := by rw [he]
              _ = (2 * Real.exp 28 * C₁) * Real.exp (-(Real.sqrt L / 32)) := by ring
        _ ≤ c0 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            have hmul := mul_le_mul_of_nonneg_left hL_big hc0_pos.le
            rwa [mul_div_cancel₀ _ hc0_pos.ne'] at hmul
    exact h1.trans ((le_div_iff₀ (by positivity)).mpr hprod_le)
  let T := (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ Odd q ∧ ∃ p ∈ q.primeFactors, y < p)
  let bad := (Finset.Icc 1 N).filter (fun n => singSeries Q n < Real.exp (-19) / (2 * L ^ 3))
  have hbad_gt : ∀ n ∈ bad, c0 / (2 * L ^ 3) < |∑ q ∈ T, singTerm q n| := by
    intro n hn
    have hlt : singSeries Q n < c0 / L ^ 3 := by
      have := (Finset.mem_filter.mp hn).2
      linarith
    have hsplit : singSeries Q n - singProd y n =
        (∑ q ∈ T, singTerm q n) -
        (∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p), singTerm (∏ p ∈ S, p) n) :=
      singSeries_sub_singProd_split Q y n
    have hp := hprod_ge n
    have hr := hrank_le n
    have hr_hi : ∑ S ∈ (prodPrimes y).powerset.filter (fun S => Q < ∏ p ∈ S, p), singTerm (∏ p ∈ S, p) n ≤
        c0 / (2 * L ^ 3) := (abs_le.mp hr).2
    have hhalf : c0 / (2 * L ^ 3) = (c0 / L ^ 3) / 2 := by ring
    have hT_neg : ∑ q ∈ T, singTerm q n < -(c0 / (2 * L ^ 3)) := by linarith
    have habs : -(∑ q ∈ T, singTerm q n) ≤ |∑ q ∈ T, singTerm q n| := neg_le_abs _
    linarith
  have hmarkov : (bad.card : ℝ) * (c0 / (2 * L ^ 3)) ^ 2 ≤ 8 * (N : ℝ) / Real.sqrt (y : ℝ) + (Q : ℝ) ^ 4 := by
    calc (bad.card : ℝ) * (c0 / (2 * L ^ 3)) ^ 2
        = ∑ _n ∈ bad, (c0 / (2 * L ^ 3)) ^ 2 := by simp
      _ ≤ ∑ n ∈ bad, (∑ q ∈ T, singTerm q n) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [← sq_abs (∑ q ∈ T, singTerm q n)]
          exact pow_le_pow_left₀ (by positivity) (hbad_gt n hn).le 2
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (∑ q ∈ T, singTerm q n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ 8 * (N : ℝ) / Real.sqrt (y : ℝ) + (Q : ℝ) ^ 4 := rough_tail_L2_bound N Q y (by omega)
  have hterm1 : 8 * (N : ℝ) / Real.sqrt (y : ℝ) ≤ 16 * C₂ * (N : ℝ) / L ^ (A + 6) := by
    have hsqrt_y : Real.exp (Real.sqrt L / 2) / 2 ≤ Real.sqrt (y : ℝ) := by
      have h1 : Real.sqrt ((1 / 2 : ℝ) * Real.exp (Real.sqrt L)) ≤ Real.sqrt (y : ℝ) :=
        Real.sqrt_le_sqrt hy_ge_half
      have h2 : Real.exp (Real.sqrt L / 2) / 2 ≤ Real.sqrt ((1 / 2 : ℝ) * Real.exp (Real.sqrt L)) := by
        rw [Real.sqrt_mul (by norm_num), ← Real.exp_half (Real.sqrt L)]
        have hsqrt_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
          calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
        have : Real.exp (Real.sqrt L / 2) * (1 / 2 : ℝ) ≤ Real.exp (Real.sqrt L / 2) * Real.sqrt (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_half (Real.exp_pos _).le
        linarith
      exact h2.trans h1
    have hC2_use : L ^ (A + 6) ≤ C₂ * Real.exp ((1 / 2 : ℝ) * Real.sqrt L) := hC₂ L (by linarith)
    have hinv_le : 8 / Real.sqrt (y : ℝ) ≤ 16 * C₂ / L ^ (A + 6) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < y by omega)))
        (Real.rpow_pos_of_pos hL_pos _)]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_y (by positivity : 0 ≤ 16 * C₂)
      have heq : 16 * C₂ * (Real.exp (Real.sqrt L / 2) / 2) = 8 * (C₂ * Real.exp ((1 / 2 : ℝ) * Real.sqrt L)) := by
        have : Real.sqrt L / 2 = (1 / 2 : ℝ) * Real.sqrt L := by ring
        rw [this]; ring
      linarith
    calc 8 * (N : ℝ) / Real.sqrt (y : ℝ)
        = (N : ℝ) * (8 / Real.sqrt (y : ℝ)) := by ring
      _ ≤ (N : ℝ) * (16 * C₂ / L ^ (A + 6)) := mul_le_mul_of_nonneg_left hinv_le hN_pos.le
      _ = 16 * C₂ * (N : ℝ) / L ^ (A + 6) := by ring
  have hterm2 : (Q : ℝ) ^ 4 ≤ C₃ * (N : ℝ) / L ^ (A + 6) := by
    have hQ4 : (Q : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc (Q : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 4
        _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]; norm_num
    have hC3_use : L ^ (A + 6) ≤ C₃ * (N : ℝ) ^ (3 / 4 : ℝ) := hC₃ (N : ℝ) hN_ge2
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
    calc (Q : ℝ) ^ 4 * L ^ (A + 6)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (C₃ * (N : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul hQ4 hC3_use (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hN_pos.le _)
      _ = C₃ * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = C₃ * (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hcomb : (bad.card : ℝ) * (c0 / (2 * L ^ 3)) ^ 2 ≤ (16 * C₂ + C₃) * (N : ℝ) / L ^ (A + 6) := by
    have : (16 * C₂ + C₃) * (N : ℝ) / L ^ (A + 6) =
        16 * C₂ * (N : ℝ) / L ^ (A + 6) + C₃ * (N : ℝ) / L ^ (A + 6) := by ring
    linarith
  have hL6 : L ^ (A + 6) = L ^ A * (L ^ 3) ^ 2 := by
    rw [Real.rpow_add hL_pos, Real.rpow_ofNat]
    ring
  have hc0L_pos : 0 < (c0 / (2 * L ^ 3)) ^ 2 := by positivity
  calc (bad.card : ℝ)
      ≤ ((16 * C₂ + C₃) * (N : ℝ) / L ^ (A + 6)) / (c0 / (2 * L ^ 3)) ^ 2 :=
        (le_div_iff₀ hc0L_pos).mpr hcomb
    _ = C_tot * (N : ℝ) / L ^ A := by
        dsimp only [C_tot]
        rw [hL6]
        have hLA : L ^ A ≠ 0 := (Real.rpow_pos_of_pos hL_pos A).ne'
        have hL3 : L ^ 3 ≠ 0 := (pow_pos hL_pos 3).ne'
        field_simp [hc0_pos.ne', hLA, hL3]
        ring

end

end Conjectures.Goldbach.Miech1968
