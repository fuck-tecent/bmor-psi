import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs

open Finset BigOperators

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Multiplicative weights `omega2` and `hSelb` -/

/-- Two-dimensional Selberg sieve density function `ω(d) = ∏_{p | d} (2 - 1/p)`. -/
def omega2 (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (2 - 1 / (p : ℝ))

/-- Companion function `h(d) = ∏_{p | d} (2p - 1) / (p - 1)^2` for Selberg's `Λ²` sieve. -/
def hSelb (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2)

/-- Support of Selberg weights `ρ_r`: squarefree `r ∈ [1, R]` dividing `primorial z`. -/
def selbSupport (R z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun m => Squarefree m ∧ m ∣ primorial z)

/-- Normalization sum `G(R, z) = ∑_{m ≤ R, m | P(z)} h(m)`. -/
def G_selb (R z : ℕ) : ℝ :=
  ∑ m ∈ selbSupport R z, hSelb m

/-- Optimal Selberg weights `ρ_r`. -/
def rho (R z r : ℕ) : ℝ :=
  if r ∈ selbSupport R z then
    ((ArithmeticFunction.moebius r : ℝ) / G_selb R z) *
      (((r : ℝ) / omega2 r) * hSelb r) *
      ∑ k ∈ (Finset.Icc 1 (R / r)).filter
        (fun k => Squarefree k ∧ Nat.Coprime k r ∧ k ∣ primorial z), hSelb k
  else 0

/-- Selberg `Λ²` upper-bound sieve weights `λ_d = ∑_{[d₁, d₂] = d} ρ_{d₁} ρ_{d₂}`. -/
def lamSelb (R z d : ℕ) : ℝ :=
  ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
    if Nat.lcm d₁ d₂ = d then rho R z d₁ * rho R z d₂ else 0

lemma omega2_one : omega2 1 = 1 := by simp [omega2]

lemma hSelb_one : hSelb 1 = 1 := by simp [hSelb]

lemma omega2_prime {p : ℕ} (hp : p.Prime) : omega2 p = 2 - 1 / (p : ℝ) := by
  simp [omega2, hp.primeFactors]

lemma hSelb_prime {p : ℕ} (hp : p.Prime) :
    hSelb p = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
  simp [hSelb, hp.primeFactors]

lemma omega2_pos (d : ℕ) : 0 < omega2 d := by
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

lemma hSelb_pos (d : ℕ) : 0 < hSelb d := by
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hnum : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  exact div_pos hnum hden

lemma omega2_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.Coprime a b) :
    omega2 (a * b) = omega2 a * omega2 b := by
  unfold omega2
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  exact Nat.Coprime.disjoint_primeFactors h

lemma hSelb_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.Coprime a b) :
    hSelb (a * b) = hSelb a * hSelb b := by
  unfold hSelb
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  exact Nat.Coprime.disjoint_primeFactors h

lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, hlcm, not_false_eq_true, and_true,
    ha, hb]
  constructor
  · rintro ⟨hp, hpd⟩
    have hmul : p ∣ a * b := dvd_trans hpd (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    rcases hp.dvd_mul.mp hmul with hpa | hpb
    · exact Or.inl ⟨hp, hpa⟩
    · exact Or.inr ⟨hp, hpb⟩
  · rintro (⟨hp, hpa⟩ | ⟨hp, hpb⟩)
    · exact ⟨hp, dvd_trans hpa (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans hpb (Nat.dvd_lcm_right a b)⟩

lemma omega2_lcm_mul_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    omega2 (Nat.lcm a b) * omega2 (Nat.gcd a b) = omega2 a * omega2 b := by
  unfold omega2
  rw [primeFactors_lcm ha hb, Nat.primeFactors_gcd ha hb]
  exact Finset.prod_union_inter

lemma sum_divisors_moebius_real {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have hZ : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
    have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
        (1 : ArithmeticFunction ℤ) n := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
    rw [← h1]
    have h2 : ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta x.2 : ℤ) =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b =>
        ArithmeticFunction.moebius a * (ArithmeticFunction.zeta b : ℤ))]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdiv : n / d ≠ 0 := by
        have hd0 : d ≠ 0 := (Nat.mem_divisors.mp hd).1 |> fun h => by
          intro h0; rw [h0, zero_dvd_iff] at h; omega
        have hdle : d ≤ n := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
        exact (Nat.div_pos hdle (Nat.pos_of_ne_zero hd0)).ne'
      simp [ArithmeticFunction.zeta_apply, hdiv]
    exact h2.symm
  have hR : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hR, hZ]
  split_ifs <;> simp

/-! ### 2. Multiplicative divisor sums on squarefree integers -/

private lemma divisors_mul_prime_of_coprime {q m : ℕ} (hq : q.Prime) (hm : m ≠ 0)
    (hcop : Nat.Coprime q m) :
    (q * m).divisors = m.divisors ∪ m.divisors.image (q * ·) ∧
      Disjoint m.divisors (m.divisors.image (q * ·)) := by
  have hqm : q * m ≠ 0 := mul_ne_zero hq.ne_zero hm
  constructor
  · ext a
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq, hqm, not_false_eq_true,
      and_true, hm]
    constructor
    · intro ha
      by_cases hqa : q ∣ a
      · rcases hqa with ⟨b, rfl⟩
        exact Or.inr ⟨b, (mul_dvd_mul_iff_left hq.ne_zero).mp ha, rfl⟩
      · have hca : Nat.Coprime q a := (hq.coprime_iff_not_dvd).mpr hqa
        exact Or.inl (hca.symm.dvd_of_dvd_mul_left ha)
    · rintro (ham | ⟨b, hbm, rfl⟩)
      · exact dvd_trans ham (dvd_mul_left m q)
      · exact mul_dvd_mul_left q hbm
  · rw [Finset.disjoint_left]
    intro a ham him
    rcases Finset.mem_image.mp him with ⟨b, _, rfl⟩
    have hqb : q ∣ m := dvd_trans (dvd_mul_right q b) (Nat.mem_divisors.mp ham).1
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqb)

lemma sum_divisors_mul_of_squarefree {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → f (a * b) = f a * f b)
    {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, f a = ∏ p ∈ d.primeFactors, (1 + f p) := by
  have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ a ∈ (∏ p ∈ S, p).divisors, f a = ∏ p ∈ S, (1 + f p) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [h1]
    | @insert q s hqs ih =>
      intro hS
      have hq : q.Prime := hS q (Finset.mem_insert_self q s)
      have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      set m := ∏ p ∈ s, p
      have hm : m ≠ 0 := (Finset.prod_pos fun p hp => (hs p hp).pos).ne'
      have hcop : Nat.Coprime q m :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hq (hs p hp)).mpr (fun heq => hqs (heq ▸ hp))
      rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
      obtain ⟨hdiv, hdisj⟩ := divisors_mul_prime_of_coprime hq hm hcop
      rw [hdiv, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ hxy =>
        mul_left_cancel₀ hq.ne_zero hxy)]
      have hterm : ∑ b ∈ m.divisors, f (q * b) = f q * ∑ b ∈ m.divisors, f b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb0 : b ≠ 0 := (Nat.pos_of_mem_divisors hb).ne'
        have hcb : Nat.Coprime q b := hcop.coprime_dvd_right (Nat.mem_divisors.mp hb).1
        exact hmul q b hq.ne_zero hb0 hcb
      rw [hterm, ← one_add_mul, ih hs]
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  have hres := haux d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rwa [hprod] at hres

lemma card_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.divisors.card = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors hd.ne_zero]
  have hfact : ∀ p ∈ d.primeFactors, d.factorization p + 1 = 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ d.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hd.ne_zero
      (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : d.factorization p ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsq : p ^ 2 ∣ d := dvd_trans (pow_dvd_pow p hgt) (Nat.ordProj_dvd d p)
      have hsq' : p * p ∣ d := by simpa [sq] using hsq
      exact hpp.ne_one (Nat.isUnit_iff.mp (hd p hsq'))
    omega
  rw [Finset.prod_congr rfl hfact, Finset.prod_const]

lemma coprime_div_of_squarefree {d a : ℕ} (hd : Squarefree d) (had : a ∣ d) :
    Nat.Coprime a (d / a) := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpda : p ∣ d / a := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hsq : p * p ∣ d := by
    have : p * p ∣ a * (d / a) := mul_dvd_mul hpa hpda
    rwa [Nat.mul_div_cancel' had] at this
  exact hp.ne_one (Nat.isUnit_iff.mp (hd p hsq))

lemma div_omega2_mul_hSelb_eq_sum_divisors {d : ℕ} (hd : Squarefree d) :
    ((d : ℝ) / omega2 d) * hSelb d = ∑ a ∈ d.divisors, hSelb a := by
  rw [sum_divisors_mul_of_squarefree hSelb_one (fun a b ha hb h => hSelb_mul_of_coprime ha hb h) hd]
  have hprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [hprod, omega2, hSelb, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [hSelb_prime hpp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2p1 : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
  have hsub : 2 - 1 / (p : ℝ) = (2 * (p : ℝ) - 1) / (p : ℝ) := by field_simp [hp0]
  rw [hsub, div_div_eq_mul_div, ← mul_div_mul_comm]
  have h1 : (p : ℝ) * (p : ℝ) * (2 * (p : ℝ) - 1) / ((2 * (p : ℝ) - 1) * ((p : ℝ) - 1) ^ 2) =
      (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
    rw [div_eq_div_iff (mul_ne_zero h2p1 (pow_ne_zero 2 hp1)) (pow_ne_zero 2 hp1)]
    ring
  rw [h1, eq_comm, add_div' _ _ _ (pow_ne_zero 2 hp1)]
  congr 1; ring

lemma div_omega2_eq_sum_divisors_inv_hSelb {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / omega2 d = ∑ m ∈ d.divisors, (hSelb m)⁻¹ := by
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
      (hSelb (a * b))⁻¹ = (hSelb a)⁻¹ * (hSelb b)⁻¹ := fun a b ha hb h => by
    rw [hSelb_mul_of_coprime ha hb h, mul_inv]
  rw [sum_divisors_mul_of_squarefree (by simp [hSelb_one]) hmul hd]
  have hprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [hprod, omega2, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [hSelb_prime hpp]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2p1 : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
  have hsub : 2 - 1 / (p : ℝ) = (2 * (p : ℝ) - 1) / (p : ℝ) := by field_simp [hp0]
  rw [hsub, div_div_eq_mul_div, inv_div, add_div' _ _ _ h2p1]
  congr 1; ring

lemma sum_moebius_div_tau_eq_omega2 {d : ℕ} (hd : Squarefree d) :
    ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) =
      omega2 d := by
  have hswap :
      ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) =
      ∑ a ∈ d.divisors, ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) *
        ((d / a).divisors.card : ℝ) := by
    have hlhs :
        ∑ v ∈ d.divisors, ∑ a ∈ (d / v).divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) =
        ∑ v ∈ d.divisors, ∑ a ∈ d.divisors,
          if a * v ∣ d then (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, ne_eq, hd.ne_zero, not_false_eq_true,
        and_true]
      have hvd : v ∣ d := (Nat.mem_divisors.mp hv).1
      have hv0 : v ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at hvd; exact hd.ne_zero hvd
      have hdv0 : d / v ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hvd)
        (Nat.pos_of_ne_zero hv0)).ne'
      simp only [hdv0, not_false_eq_true, and_true]
      constructor
      · intro hadv
        have hav : a * v ∣ d := by
          have : a * v ∣ (d / v) * v := mul_dvd_mul_right hadv v
          rwa [Nat.div_mul_cancel hvd] at this
        exact ⟨dvd_trans (dvd_mul_right a v) hav, hav⟩
      · rintro ⟨_, hav⟩
        have : a * v ∣ (d / v) * v := by rwa [Nat.div_mul_cancel hvd]
        exact (mul_dvd_mul_iff_right hv0).mp this
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have had : a ∣ d := (Nat.mem_divisors.mp ha).1
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at had; exact hd.ne_zero had
    have hda0 : d / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) had)
      (Nat.pos_of_ne_zero ha0)).ne'
    have hset : d.divisors.filter (fun v => a * v ∣ d) = (d / a).divisors := by
      ext v
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hd.ne_zero, not_false_eq_true,
        and_true, hda0]
      constructor
      · rintro ⟨_, hav⟩
        have : a * v ∣ a * (d / a) := by rwa [Nat.mul_div_cancel' had]
        exact (mul_dvd_mul_iff_left ha0).mp this
      · intro hvda
        have hav : a * v ∣ d := by
          have : a * v ∣ a * (d / a) := mul_dvd_mul_left a hvda
          rwa [Nat.mul_div_cancel' had] at this
        exact ⟨dvd_trans (dvd_mul_left v a) hav, hav⟩
    rw [hset]
  rw [hswap]
  let f : ℕ → ℝ := fun a =>
    (ArithmeticFunction.moebius a : ℝ) / ((a : ℝ) * (a.divisors.card : ℝ))
  have hf1 : f 1 = 1 := by simp [f]
  have hfmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b ha hb hcop
    simp only [f]
    have hmob : ArithmeticFunction.moebius (a * b) =
        ArithmeticFunction.moebius a * ArithmeticFunction.moebius b :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    have hcard : (a * b).divisors.card = a.divisors.card * b.divisors.card := by
      have := hcop.card_divisors_mul
      exact this
    rw [hmob, hcard]
    push_cast
    ring
  have hfactor : ∀ a ∈ d.divisors,
      ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ)) * ((d / a).divisors.card : ℝ) =
        (d.divisors.card : ℝ) * f a := by
    intro a ha
    have had : a ∣ d := (Nat.mem_divisors.mp ha).1
    have hcop : Nat.Coprime a (d / a) := coprime_div_of_squarefree hd had
    have hcard : d.divisors.card = a.divisors.card * (d / a).divisors.card := by
      conv_lhs => rw [← Nat.mul_div_cancel' had]
      exact hcop.card_divisors_mul
    have ha_card_pos : (0 : ℝ) < (a.divisors.card : ℝ) := by
      have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at had; exact hd.ne_zero had
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr ha0⟩)
    simp only [f]
    rw [hcard, Nat.cast_mul]
    field_simp [ha_card_pos.ne']
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum,
    sum_divisors_mul_of_squarefree hf1 hfmul hd, card_divisors_of_squarefree hd]
  have h2prod : ((2 ^ d.primeFactors.card : ℕ) : ℝ) = ∏ _p ∈ d.primeFactors, (2 : ℝ) := by
    rw [Finset.prod_const]; push_cast; rfl
  rw [h2prod, ← Finset.prod_mul_distrib, omega2]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpcard : p.divisors.card = 2 := by
    rw [hpp.divisors, Finset.card_pair hpp.ne_one.symm]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  simp only [f, ArithmeticFunction.moebius_apply_prime hpp, hpcard]
  push_cast
  field_simp [hp0]
  ring

/-! ### 3. Exact Selberg `Λ²` properties -/

lemma G_selb_ge_one {R z : ℕ} (hR : 1 ≤ R) : 1 ≤ G_selb R z := by
  unfold G_selb
  have h1 : 1 ∈ selbSupport R z := by
    simp [selbSupport, hR]
  calc (1 : ℝ) = hSelb 1 := hSelb_one.symm
    _ ≤ ∑ m ∈ selbSupport R z, hSelb m :=
      Finset.single_le_sum (fun m _ => (hSelb_pos m).le) h1

lemma G_selb_pos {R z : ℕ} (hR : 1 ≤ R) : 0 < G_selb R z :=
  lt_of_lt_of_le zero_lt_one (G_selb_ge_one hR)

lemma rho_one {R z : ℕ} (hR : 1 ≤ R) : rho R z 1 = 1 := by
  have h1 : 1 ∈ selbSupport R z := by simp [selbSupport, hR]
  have hGpos : (0 : ℝ) < G_selb R z := G_selb_pos hR
  simp only [rho, h1, ↓reduceIte]
  have hset : (Finset.Icc 1 (R / 1)).filter
      (fun k => Squarefree k ∧ Nat.Coprime k 1 ∧ k ∣ primorial z) = selbSupport R z := by
    ext k
    simp [selbSupport]
  rw [hset]
  change ((ArithmeticFunction.moebius 1 : ℝ) / G_selb R z) *
      (((1 : ℝ) / omega2 1) * hSelb 1) * G_selb R z = 1
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, omega2_one, hSelb_one]
  field_simp [hGpos.ne']

lemma lamSelb_support {R z d : ℕ} (h : lamSelb R z d ≠ 0) :
    1 ≤ d ∧ d ≤ R ^ 2 ∧ Squarefree d ∧ d ∣ primorial z := by
  unfold lamSelb at h
  have hex : ∃ d₁ ∈ d.divisors, ∃ d₂ ∈ d.divisors,
      Nat.lcm d₁ d₂ = d ∧ rho R z d₁ * rho R z d₂ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply h
    refine Finset.sum_eq_zero fun d₁ hd₁ => Finset.sum_eq_zero fun d₂ hd₂ => ?_
    split_ifs with hlcm
    · exact hno d₁ hd₁ d₂ hd₂ hlcm
    · rfl
  rcases hex with ⟨d₁, _, d₂, _, hlcm, hne⟩
  have h1 : rho R z d₁ ≠ 0 := left_ne_zero_of_mul hne
  have h2 : rho R z d₂ ≠ 0 := right_ne_zero_of_mul hne
  have hm1 : d₁ ∈ selbSupport R z := by
    by_contra hnot; exact h1 (by simp [rho, hnot])
  have hm2 : d₂ ∈ selbSupport R z := by
    by_contra hnot; exact h2 (by simp [rho, hnot])
  simp only [selbSupport, Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
  have hdP : d ∣ primorial z := hlcm ▸ Nat.lcm_dvd hm1.2.2 hm2.2.2
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdP (primorial_pos z)
  have hd_sqf : Squarefree d := (primorial_squarefree z).squarefree_of_dvd hdP
  have hd_le : d ≤ R ^ 2 := by
    have hmul_le : Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
      Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
        (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
    calc d = Nat.lcm d₁ d₂ := hlcm.symm
      _ ≤ d₁ * d₂ := hmul_le
      _ ≤ R * R := Nat.mul_le_mul hm1.1.2 hm2.1.2
      _ = R ^ 2 := by ring
  exact ⟨hd_pos, hd_le, hd_sqf, hdP⟩

lemma sum_divisors_lamSelb_eq_sq {R z m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, lamSelb R z d = (∑ r ∈ m.divisors, rho R z r) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans (∑ d ∈ m.divisors, ∑ d₁ ∈ m.divisors, ∑ d₂ ∈ m.divisors,
      if Nat.lcm d₁ d₂ = d then rho R z d₁ * rho R z d₂ else 0)
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hsub : d.divisors ⊆ m.divisors := fun x hx =>
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hx).1 hdm, hm0⟩
    unfold lamSelb
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_subset hsub]
      intro d₂ _ hd₂
      split_ifs with hlcm
      · exfalso
        exact hd₂ (Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right d₁ d₂,
          by intro h0; rw [h0, zero_dvd_iff] at hdm; exact hm0 hdm⟩)
      · rfl
    · intro d₁ _ hd₁
      refine Finset.sum_eq_zero fun d₂ _ => ?_
      split_ifs with hlcm
      · exfalso
        exact hd₁ (Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left d₁ d₂,
          by intro h0; rw [h0, zero_dvd_iff] at hdm; exact hm0 hdm⟩)
      · rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hlcm_mem : Nat.lcm d₁ d₂ ∈ m.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.mem_divisors.mp hd₁).1 (Nat.mem_divisors.mp hd₂).1,
        hm0⟩
    simp [Finset.sum_ite_eq, hlcm_mem]

lemma lamSelb_upper_sieve {R z m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) :
    (if Nat.Coprime m (primorial z) then (1 : ℝ) else 0) ≤
      ∑ d ∈ m.divisors, lamSelb R z d := by
  rw [sum_divisors_lamSelb_eq_sq hm]
  split_ifs with hcop
  · have hsum : ∑ r ∈ m.divisors, rho R z r = rho R z 1 := by
      refine Finset.sum_eq_single 1 ?_ ?_
      · intro r hrm hr1
        have hnot : r ∉ selbSupport R z := by
          intro hmem
          have hrP : r ∣ primorial z := (Finset.mem_filter.mp hmem).2.2
          have hrm' : r ∣ m := (Nat.mem_divisors.mp hrm).1
          have hr_gcd : r ∣ Nat.gcd m (primorial z) := Nat.dvd_gcd hrm' hrP
          rw [hcop.gcd_eq_one] at hr_gcd
          exact hr1 (Nat.eq_one_of_dvd_one hr_gcd)
        simp [rho, hnot]
      · intro h1; exfalso; exact h1 (Nat.one_mem_divisors.mpr (by omega))
    rw [hsum, rho_one hR]
    norm_num
  · exact sq_nonneg _

lemma abs_rho_le_one {R z r : ℕ} (hR : 1 ≤ R) : |rho R z r| ≤ 1 := by
  unfold rho
  split_ifs with hr
  · have hr' := Finset.mem_filter.mp hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr'.1).1
    have hr_sqf : Squarefree r := hr'.2.1
    have hrP : r ∣ primorial z := hr'.2.2
    have hGpos : 0 < G_selb R z := G_selb_pos hR
    set K := (Finset.Icc 1 (R / r)).filter
      (fun k => Squarefree k ∧ Nat.Coprime k r ∧ k ∣ primorial z)
    have hmob : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hr_sqf]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hsum_pos : 0 ≤ ∑ k ∈ K, hSelb k := Finset.sum_nonneg fun k _ => (hSelb_pos k).le
    have hfac_eq : ((r : ℝ) / omega2 r) * hSelb r = ∑ a ∈ r.divisors, hSelb a :=
      div_omega2_mul_hSelb_eq_sum_divisors hr_sqf
    have hfac_pos : 0 ≤ ((r : ℝ) / omega2 r) * hSelb r := by
      have : 0 < omega2 r := omega2_pos r
      have : 0 < hSelb r := hSelb_pos r
      positivity
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hGpos, abs_of_nonneg hfac_pos,
      abs_of_nonneg hsum_pos, hfac_eq]
    have hsubsum : (∑ a ∈ r.divisors, hSelb a) * (∑ k ∈ K, hSelb k) ≤ G_selb R z := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hprod_eq : ∑ p ∈ r.divisors ×ˢ K, hSelb p.1 * hSelb p.2 =
          ∑ p ∈ r.divisors ×ˢ K, hSelb (p.1 * p.2) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨ha, hk⟩ := Finset.mem_product.mp hp
        have had : p.1 ∣ r := (Nat.mem_divisors.mp ha).1
        have ha0 : p.1 ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at had; omega
        have hk' := Finset.mem_filter.mp hk
        have hk0 : p.2 ≠ 0 := by have := (Finset.mem_Icc.mp hk'.1).1; omega
        have hcop : Nat.Coprime p.1 p.2 := (hk'.2.2.1.coprime_dvd_right had).symm
        exact (hSelb_mul_of_coprime ha0 hk0 hcop).symm
      rw [hprod_eq]
      unfold G_selb
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
          ((r.divisors ×ˢ K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨ha₁, hk₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
        obtain ⟨ha₂, hk₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
        have hd₁ : p₁.1 ∣ r := (Nat.mem_divisors.mp ha₁).1
        have hd₂ : p₂.1 ∣ r := (Nat.mem_divisors.mp ha₂).1
        have hc₁ : Nat.Coprime p₁.2 r := (Finset.mem_filter.mp hk₁).2.2.1
        have hc₂ : Nat.Coprime p₂.2 r := (Finset.mem_filter.mp hk₂).2.2.1
        have hg₁ : Nat.gcd (p₁.1 * p₁.2) r = p₁.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 hc₁, Nat.gcd_eq_left hd₁]
        have hg₂ : Nat.gcd (p₂.1 * p₂.2) r = p₂.1 := by
          rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 hc₂, Nat.gcd_eq_left hd₂]
        dsimp only at heq
        have hf1 : p₁.1 = p₂.1 := by rw [← hg₁, heq, hg₂]
        have ha₁0 : p₁.1 ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at hd₁; omega
        have hf2 : p₁.2 = p₂.2 := mul_left_cancel₀ ha₁0 (by simpa [hf1] using heq)
        exact Prod.ext hf1 hf2
      have himg_sub : (r.divisors ×ˢ K).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ selbSupport R z := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨⟨a, k⟩, hmem, rfl⟩
        obtain ⟨ha, hk⟩ := Finset.mem_product.mp hmem
        have had : a ∣ r := (Nat.mem_divisors.mp ha).1
        have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos had (by omega)
        have har : a ≤ r := Nat.le_of_dvd (by omega) had
        have hk' := Finset.mem_filter.mp hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk'.1).1
        have hkr : k ≤ R / r := (Finset.mem_Icc.mp hk'.1).2
        have hak_le : a * k ≤ R :=
          calc a * k ≤ r * (R / r) := Nat.mul_le_mul har hkr
            _ ≤ R := Nat.mul_div_le R r
        have hcop : Nat.Coprime a k := (hk'.2.2.1.coprime_dvd_right had).symm
        have hsqf : Squarefree (a * k) :=
          (Nat.squarefree_mul hcop).mpr ⟨hr_sqf.squarefree_of_dvd had, hk'.2.1⟩
        have hdP : a * k ∣ primorial z :=
          hcop.mul_dvd_of_dvd_of_dvd (dvd_trans had hrP) hk'.2.2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hk1, hak_le⟩, hsqf, hdP⟩
      calc ∑ p ∈ r.divisors ×ˢ K, hSelb (p.1 * p.2)
          = ∑ m ∈ (r.divisors ×ˢ K).image (fun p : ℕ × ℕ => p.1 * p.2), hSelb m :=
            (Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)).symm
        _ ≤ ∑ m ∈ selbSupport R z, hSelb m :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun m _ _ => (hSelb_pos m).le)
    have hfac_nn : 0 ≤ ∑ a ∈ r.divisors, hSelb a := Finset.sum_nonneg fun a _ => (hSelb_pos a).le
    calc (|(ArithmeticFunction.moebius r : ℝ)| / G_selb R z) *
            (∑ a ∈ r.divisors, hSelb a) * (∑ k ∈ K, hSelb k)
        ≤ (1 / G_selb R z) * (∑ a ∈ r.divisors, hSelb a) * (∑ k ∈ K, hSelb k) := by
          gcongr
      _ = ((∑ a ∈ r.divisors, hSelb a) * (∑ k ∈ K, hSelb k)) / G_selb R z := by ring
      _ ≤ G_selb R z / G_selb R z := div_le_div_of_nonneg_right hsubsum hGpos.le
      _ = 1 := div_self hGpos.ne'
  · simp

lemma count_lcm_pairs_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, (if Nat.lcm d₁ d₂ = d then (1 : ℝ) else 0) =
      (3 : ℝ) ^ d.primeFactors.card := by
  have hinner : ∀ d₁ ∈ d.divisors,
      ∑ d₂ ∈ d.divisors, (if Nat.lcm d₁ d₂ = d then (1 : ℝ) else 0) =
        (d₁.divisors.card : ℝ) := by
    intro d₁ hd₁
    have hd₁d : d₁ ∣ d := (Nat.mem_divisors.mp hd₁).1
    have hd₁0 : d₁ ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at hd₁d; exact hd.ne_zero hd₁d
    have hcop : Nat.Coprime d₁ (d / d₁) := coprime_div_of_squarefree hd hd₁d
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hbij : d.divisors.filter (fun d₂ => Nat.lcm d₁ d₂ = d) =
        d₁.divisors.image (fun e => (d / d₁) * e) := by
      ext d₂
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, ne_eq, hd.ne_zero,
        not_false_eq_true, and_true, hd₁0]
      constructor
      · rintro ⟨hd₂d, hlcm⟩
        have hdd₁_dvd : d / d₁ ∣ d₂ := by
          have hdd : d / d₁ ∣ Nat.lcm d₁ d₂ := by rw [hlcm]; exact Nat.div_dvd_of_dvd hd₁d
          have hmul : d / d₁ ∣ d₁ * d₂ :=
            dvd_trans hdd (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
          exact hcop.symm.dvd_of_dvd_mul_left hmul
        rcases hdd₁_dvd with ⟨e, rfl⟩
        refine ⟨e, ?_, rfl⟩
        have hq0 : d / d₁ ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hd₁d)
            (Nat.pos_of_ne_zero hd₁0)).ne'
        have : (d / d₁) * e ∣ (d / d₁) * d₁ := by rwa [Nat.div_mul_cancel hd₁d]
        exact (mul_dvd_mul_iff_left hq0).mp this
      · rintro ⟨e, hed₁, rfl⟩
        have hd₂d : (d / d₁) * e ∣ d := by
          have : (d / d₁) * e ∣ (d / d₁) * d₁ := mul_dvd_mul_left (d / d₁) hed₁
          rwa [Nat.div_mul_cancel hd₁d] at this
        refine ⟨hd₂d, Nat.dvd_antisymm (Nat.lcm_dvd hd₁d hd₂d) ?_⟩
        have h1 : d₁ ∣ Nat.lcm d₁ ((d / d₁) * e) := Nat.dvd_lcm_left _ _
        have h2 : d / d₁ ∣ Nat.lcm d₁ ((d / d₁) * e) :=
          dvd_trans (dvd_mul_right (d / d₁) e) (Nat.dvd_lcm_right _ _)
        have := hcop.mul_dvd_of_dvd_of_dvd h1 h2
        rwa [Nat.mul_div_cancel' hd₁d] at this
    rw [hbij, Finset.card_image_of_injective]
    have hq0 : d / d₁ ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hd₁d)
        (Nat.pos_of_ne_zero hd₁0)).ne'
    exact mul_right_injective₀ hq0
  rw [Finset.sum_congr rfl hinner]
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b →
      ((a * b).divisors.card : ℝ) = (a.divisors.card : ℝ) * (b.divisors.card : ℝ) := by
    intro a b _ _ hcop
    exact_mod_cast hcop.card_divisors_mul
  rw [sum_divisors_mul_of_squarefree (by simp) hmul hd]
  have hterm : ∀ p ∈ d.primeFactors, (1 : ℝ) + (p.divisors.card : ℝ) = 3 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [hpp.divisors, Finset.card_pair hpp.ne_one.symm]
    norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

lemma abs_lamSelb_le {R z d : ℕ} (hR : 1 ≤ R) :
    |lamSelb R z d| ≤ (3 : ℝ) ^ d.primeFactors.card := by
  by_cases h0 : lamSelb R z d = 0
  · rw [h0, abs_zero]; positivity
  · have hsqf : Squarefree d := (lamSelb_support h0).2.2.1
    unfold lamSelb
    calc |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
            if Nat.lcm d₁ d₂ = d then rho R z d₁ * rho R z d₂ else 0|
        ≤ ∑ d₁ ∈ d.divisors, |∑ d₂ ∈ d.divisors,
            if Nat.lcm d₁ d₂ = d then rho R z d₁ * rho R z d₂ else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
            |if Nat.lcm d₁ d₂ = d then rho R z d₁ * rho R z d₂ else 0| :=
          Finset.sum_le_sum fun d₁ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, (if Nat.lcm d₁ d₂ = d then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
          split_ifs
          · rw [abs_mul]
            calc |rho R z d₁| * |rho R z d₂| ≤ 1 * 1 :=
                  mul_le_mul (abs_rho_le_one hR) (abs_rho_le_one hR) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · simp
      _ = (3 : ℝ) ^ d.primeFactors.card := count_lcm_pairs_of_squarefree hsqf

lemma abs_lamSelb_le_tau_sq {R z d : ℕ} (hR : 1 ≤ R) :
    |lamSelb R z d| ≤ (d.divisors.card : ℝ) ^ 2 := by
  by_cases h0 : lamSelb R z d = 0
  · rw [h0, abs_zero]; positivity
  · have hsqf : Squarefree d := (lamSelb_support h0).2.2.1
    calc |lamSelb R z d| ≤ (3 : ℝ) ^ d.primeFactors.card := abs_lamSelb_le hR
      _ ≤ (4 : ℝ) ^ d.primeFactors.card := by gcongr; norm_num
      _ = ((2 : ℝ) ^ d.primeFactors.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ = (d.divisors.card : ℝ) ^ 2 := by rw [card_divisors_of_squarefree hsqf]; push_cast; rfl

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

lemma abs_lamSelb_le_sq {R z d : ℕ} (hR : 1 ≤ R) :
    |lamSelb R z d| ≤ (d : ℝ) ^ 2 := by
  by_cases h0 : lamSelb R z d = 0
  · rw [h0, abs_zero]; positivity
  · have hsqf : Squarefree d := (lamSelb_support h0).2.2.1
    calc |lamSelb R z d| ≤ (3 : ℝ) ^ d.primeFactors.card := abs_lamSelb_le hR
      _ = ∏ _p ∈ d.primeFactors, (3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) ^ 2 := by
          refine finset_prod_le_prod_nonneg _ _ _ (fun _ _ => by positivity) fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          nlinarith
      _ = (∏ p ∈ d.primeFactors, (p : ℝ)) ^ 2 :=
          Finset.prod_pow (s := d.primeFactors) (n := 2) (f := fun p => (p : ℝ))
      _ = (d : ℝ) ^ 2 := by
          have : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqf]
          rw [this]

private lemma selb_inner_diag {R z m : ℕ} (hR : 1 ≤ R) (hm : m ∈ selbSupport R z) :
    ∑ d ∈ (selbSupport R z).filter (fun d => m ∣ d), (omega2 d / (d : ℝ)) * rho R z d =
      ((ArithmeticFunction.moebius m : ℝ) / G_selb R z) * hSelb m := by
  have hGpos : 0 < G_selb R z := G_selb_pos hR
  have hstep1 : ∀ d ∈ (selbSupport R z).filter (fun d => m ∣ d),
      (omega2 d / (d : ℝ)) * rho R z d =
        ((ArithmeticFunction.moebius d : ℝ) / G_selb R z) *
          ∑ n ∈ (selbSupport R z).filter (fun n => d ∣ n), hSelb n := by
    intro d hd
    have hdS : d ∈ selbSupport R z := (Finset.mem_filter.mp hd).1
    have hd' := Finset.mem_filter.mp hdS
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd'.1).1
    have hd0 : d ≠ 0 := by omega
    have hd_sqf : Squarefree d := hd'.2.1
    have hdP : d ∣ primorial z := hd'.2.2
    simp only [rho, hdS, ↓reduceIte]
    have hcancel : (omega2 d / (d : ℝ)) * (((ArithmeticFunction.moebius d : ℝ) / G_selb R z) *
        (((d : ℝ) / omega2 d) * hSelb d)) =
        ((ArithmeticFunction.moebius d : ℝ) / G_selb R z) * hSelb d := by
      have hω : omega2 d ≠ 0 := (omega2_pos d).ne'
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      field_simp [hω, hdR, hGpos.ne']
    rw [← mul_assoc, hcancel, mul_assoc]
    congr 1
    set K := (Finset.Icc 1 (R / d)).filter
      (fun k => Squarefree k ∧ Nat.Coprime k d ∧ k ∣ primorial z)
    rw [Finset.mul_sum]
    have hmul_eq : ∑ k ∈ K, hSelb d * hSelb k = ∑ k ∈ K, hSelb (d * k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_filter.mp hk
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk'.1).1; omega
      exact (hSelb_mul_of_coprime hd0 hk0 hk'.2.2.1.symm).symm
    rw [hmul_eq]
    have hbij : K.image (d * ·) = (selbSupport R z).filter (fun n => d ∣ n) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, selbSupport, Finset.mem_Icc, K]
      constructor
      · rintro ⟨k, ⟨⟨hk1, hkr⟩, hksqf, hkcop, hkP⟩, rfl⟩
        refine ⟨⟨⟨Nat.mul_pos hd1 hk1, (Nat.mul_le_mul_left d hkr).trans (Nat.mul_div_le R d)⟩,
          (Nat.squarefree_mul hkcop.symm).mpr ⟨hd_sqf, hksqf⟩,
          hkcop.symm.mul_dvd_of_dvd_of_dvd hdP hkP⟩, dvd_mul_right d k⟩
      · rintro ⟨⟨⟨hn1, hnR⟩, hnsqf, hnP⟩, hdn⟩
        refine ⟨n / d, ?_, Nat.mul_div_cancel' hdn⟩
        have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega)
        have hndR : n / d ≤ R / d := Nat.div_le_div_right hnR
        have hnd_sqf : Squarefree (n / d) := hnsqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hdn)
        have hnd_cop : Nat.Coprime (n / d) d := (coprime_div_of_squarefree hnsqf hdn).symm
        have hndP : n / d ∣ primorial z := dvd_trans (Nat.div_dvd_of_dvd hdn) hnP
        exact ⟨⟨hnd1, hndR⟩, hnd_sqf, hnd_cop, hndP⟩
    rw [← hbij, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hd0 hxy)]
  rw [Finset.sum_congr rfl hstep1]
  simp_rw [Finset.mul_sum]
  have hswap :
      ∑ d ∈ (selbSupport R z).filter (fun d => m ∣ d),
        ∑ n ∈ (selbSupport R z).filter (fun n => d ∣ n),
          ((ArithmeticFunction.moebius d : ℝ) / G_selb R z) * hSelb n =
      ∑ n ∈ (selbSupport R z).filter (fun n => m ∣ n),
        (hSelb n / G_selb R z) *
          ∑ d ∈ n.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) := by
    have hlhs :
        ∑ d ∈ (selbSupport R z).filter (fun d => m ∣ d),
          ∑ n ∈ (selbSupport R z).filter (fun n => d ∣ n),
            ((ArithmeticFunction.moebius d : ℝ) / G_selb R z) * hSelb n =
        ∑ d ∈ selbSupport R z, ∑ n ∈ selbSupport R z,
          if m ∣ d ∧ d ∣ n then ((ArithmeticFunction.moebius d : ℝ) / G_selb R z) * hSelb n else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hmd
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [hmd]
      · symm
        refine Finset.sum_eq_zero fun n _ => ?_
        simp [hmd]
    rw [hlhs, Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hnS => ?_
    split_ifs with hmn
    · have hn' := Finset.mem_filter.mp hnS
      have hnR : n ≤ R := (Finset.mem_Icc.mp hn'.1).2
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn'.1).1
      have hnsqf : Squarefree n := hn'.2.1
      have hnP : n ∣ primorial z := hn'.2.2
      have hset : (selbSupport R z).filter (fun d => m ∣ d ∧ d ∣ n) =
          n.divisors.filter (fun d => m ∣ d) := by
        ext d
        simp only [Finset.mem_filter, selbSupport, Finset.mem_Icc, Nat.mem_divisors, ne_eq,
          show n ≠ 0 by omega, not_false_eq_true, and_true]
        constructor
        · rintro ⟨_, hmd, hdn⟩; exact ⟨hdn, hmd⟩
        · rintro ⟨hdn, hmd⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hdR : d ≤ R := le_trans (Nat.le_of_dvd (by omega) hdn) hnR
          exact ⟨⟨⟨hd1, hdR⟩, hnsqf.squarefree_of_dvd hdn, dvd_trans hdn hnP⟩, hmd, hdn⟩
      rw [← Finset.sum_filter, hset, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    · refine Finset.sum_eq_zero fun d _ => ?_
      split_ifs with h
      · exact absurd (dvd_trans h.1 h.2) hmn
      · rfl
  rw [hswap]
  have heval : ∀ n ∈ (selbSupport R z).filter (fun n => m ∣ n),
      ∑ d ∈ n.divisors.filter (fun d => m ∣ d), (ArithmeticFunction.moebius d : ℝ) =
        if n = m then (ArithmeticFunction.moebius m : ℝ) else 0 := by
    intro n hn
    have hnS : n ∈ selbSupport R z := (Finset.mem_filter.mp hn).1
    have hmn : m ∣ n := (Finset.mem_filter.mp hn).2
    have hnsqf : Squarefree n := (Finset.mem_filter.mp hnS).2.1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hm0 : m ≠ 0 := by omega
    have hnm1 : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnsqf.ne_zero) hmn) (by omega)
    have hcop_nm : Nat.Coprime m (n / m) := coprime_div_of_squarefree hnsqf hmn
    have hbij : (n / m).divisors.image (m * ·) = n.divisors.filter (fun d => m ∣ d) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors, ne_eq,
        show n / m ≠ 0 by omega, hnsqf.ne_zero, not_false_eq_true, and_true]
      constructor
      · rintro ⟨e, he, rfl⟩
        have : m * e ∣ m * (n / m) := mul_dvd_mul_left m he
        rw [Nat.mul_div_cancel' hmn] at this
        exact ⟨this, dvd_mul_right m e⟩
      · rintro ⟨hdn, hmd⟩
        rcases hmd with ⟨e, rfl⟩
        refine ⟨e, ?_, rfl⟩
        have : m * e ∣ m * (n / m) := by rwa [Nat.mul_div_cancel' hmn]
        exact (mul_dvd_mul_iff_left hm0).mp this
    rw [← hbij, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hm0 hxy)]
    have hsplit : ∑ e ∈ (n / m).divisors, (ArithmeticFunction.moebius (m * e) : ℝ) =
        (ArithmeticFunction.moebius m : ℝ) *
          ∑ e ∈ (n / m).divisors, (ArithmeticFunction.moebius e : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hcop_e : Nat.Coprime m e := hcop_nm.coprime_dvd_right (Nat.mem_divisors.mp he).1
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_e]
      push_cast; rfl
    rw [hsplit, sum_divisors_moebius_real hnm1]
    have hiff : n / m = 1 ↔ n = m := by
      constructor
      · intro h1; rw [← Nat.mul_div_cancel' hmn, h1, mul_one]
      · rintro rfl; exact Nat.div_self (by omega)
    simp only [hiff]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun n hn => by rw [heval n hn]]
  have hm_mem : m ∈ (selbSupport R z).filter (fun n => m ∣ n) :=
    Finset.mem_filter.mpr ⟨hm, dvd_rfl⟩
  rw [Finset.sum_eq_single m]
  · simp; ring
  · intro n _ hnm; simp [hnm]
  · intro hnot; exfalso; exact hnot hm_mem

theorem selb_quad_form {R z : ℕ} (hR : 1 ≤ R) :
    ∑ d ∈ (Finset.Icc 1 (R ^ 2)).filter (fun d => d ∣ primorial z),
        lamSelb R z d * (omega2 d / (d : ℝ)) = 1 / G_selb R z := by
  set Dset := (Finset.Icc 1 (R ^ 2)).filter (fun d => d ∣ primorial z)
  set S := selbSupport R z
  have hGpos : 0 < G_selb R z := G_selb_pos hR
  have hexpand :
      ∑ d ∈ Dset, lamSelb R z d * (omega2 d / (d : ℝ)) =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        rho R z d₁ * rho R z d₂ * (omega2 (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) := by
    have h1 : ∑ d ∈ Dset, lamSelb R z d * (omega2 d / (d : ℝ)) =
        ∑ d ∈ Dset, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.lcm d₁ d₂ = d then rho R z d₁ * rho R z d₂ * (omega2 d / (d : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdP : d ∣ primorial z := (Finset.mem_filter.mp hd).2
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdP (primorial_pos z)).ne'
      unfold lamSelb
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      trans (∑ d₁ ∈ d.divisors ∩ S, ∑ d₂ ∈ d.divisors ∩ S,
          if Nat.lcm d₁ d₂ = d then rho R z d₁ * rho R z d₂ * (omega2 d / (d : ℝ)) else 0)
      · rw [Finset.sum_subset Finset.inter_subset_left]
        · refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_subset Finset.inter_subset_left]
          intro d₂ hd₂ hnot
          have hnotS : d₂ ∉ selbSupport R z := fun h => hnot (Finset.mem_inter.mpr ⟨hd₂, h⟩)
          simp [rho, hnotS]
        · intro d₁ hd₁ hnot
          have hnotS : d₁ ∉ selbSupport R z := fun h => hnot (Finset.mem_inter.mpr ⟨hd₁, h⟩)
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          simp [rho, hnotS]
      · rw [Finset.sum_subset Finset.inter_subset_right]
        · refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_subset Finset.inter_subset_right]
          intro d₂ hd₂ hnot
          split_ifs with hlcm
          · exfalso
            exact hnot (Finset.mem_inter.mpr ⟨Nat.mem_divisors.mpr
              ⟨hlcm ▸ Nat.dvd_lcm_right d₁ d₂, hd0⟩, hd₂⟩)
          · rfl
        · intro d₁ hd₁ hnot
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          split_ifs with hlcm
          · exfalso
            exact hnot (Finset.mem_inter.mpr ⟨Nat.mem_divisors.mpr
              ⟨hlcm ▸ Nat.dvd_lcm_left d₁ d₂, hd0⟩, hd₁⟩)
          · rfl
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd₁' := Finset.mem_filter.mp hd₁
    have hd₂' := Finset.mem_filter.mp hd₂
    have h1_le : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁'.1).1
    have h2_le : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂'.1).1
    have hlcm_D : Nat.lcm d₁ d₂ ∈ Dset := by
      have hdP : Nat.lcm d₁ d₂ ∣ primorial z := Nat.lcm_dvd hd₁'.2.2 hd₂'.2.2
      have hpos : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_dvd_of_pos hdP (primorial_pos z)
      have hle : Nat.lcm d₁ d₂ ≤ R ^ 2 := by
        calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
              Nat.le_of_dvd (Nat.mul_pos h1_le h2_le)
                (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
          _ ≤ R * R := Nat.mul_le_mul (Finset.mem_Icc.mp hd₁'.1).2 (Finset.mem_Icc.mp hd₂'.1).2
          _ = R ^ 2 := by ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hdP⟩
    rw [Finset.sum_eq_single (Nat.lcm d₁ d₂)]
    · simp
    · intro d _ hne; simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot hlcm_D
  rw [hexpand]
  have hdiag :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        rho R z d₁ * rho R z d₂ * (omega2 (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) =
      ∑ m ∈ S, (hSelb m)⁻¹ *
        (∑ d ∈ S.filter (fun d => m ∣ d), (omega2 d / (d : ℝ)) * rho R z d) ^ 2 := by
    have hterm : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        rho R z d₁ * rho R z d₂ * (omega2 (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ)) =
        ∑ m ∈ S, if m ∣ d₁ ∧ m ∣ d₂ then
          (hSelb m)⁻¹ * ((omega2 d₁ / (d₁ : ℝ)) * rho R z d₁) *
            ((omega2 d₂ / (d₂ : ℝ)) * rho R z d₂) else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁' := Finset.mem_filter.mp hd₁
      have hd₂' := Finset.mem_filter.mp hd₂
      have h10 : d₁ ≠ 0 := by have := (Finset.mem_Icc.mp hd₁'.1).1; omega
      have h20 : d₂ ≠ 0 := by have := (Finset.mem_Icc.mp hd₂'.1).1; omega
      have hgcd_sqf : Squarefree (Nat.gcd d₁ d₂) :=
        hd₁'.2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
      have hratio : omega2 (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ) =
          (omega2 d₁ / (d₁ : ℝ)) * (omega2 d₂ / (d₂ : ℝ)) *
            ((Nat.gcd d₁ d₂ : ℝ) / omega2 (Nat.gcd d₁ d₂)) := by
        have h1 := omega2_lcm_mul_gcd h10 h20
        have h2 : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
        have hlcm0 : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero h10 h20
        have hgω : omega2 (Nat.gcd d₁ d₂) ≠ 0 := (omega2_pos _).ne'
        have hd₁R : (d₁ : ℝ) ≠ 0 := by exact_mod_cast h10
        have hd₂R : (d₂ : ℝ) ≠ 0 := by exact_mod_cast h20
        field_simp [hlcm0, hgω, hd₁R, hd₂R]
        calc omega2 (Nat.lcm d₁ d₂) * (d₁ : ℝ) * (d₂ : ℝ) * omega2 (Nat.gcd d₁ d₂)
            = (omega2 (Nat.lcm d₁ d₂) * omega2 (Nat.gcd d₁ d₂)) * ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
          _ = (omega2 d₁ * omega2 d₂) * ((Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ)) := by rw [h1, h2]
          _ = (Nat.lcm d₁ d₂ : ℝ) * omega2 d₁ * omega2 d₂ * (Nat.gcd d₁ d₂ : ℝ) := by ring
      rw [hratio, div_omega2_eq_sum_divisors_inv_hSelb hgcd_sqf, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hset : S.filter (fun m => m ∣ d₁ ∧ m ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext m
        have hgcd0 : Nat.gcd d₁ d₂ ≠ 0 := Nat.gcd_ne_zero_left h10
        simp only [Finset.mem_filter, S, selbSupport, Finset.mem_Icc, Nat.mem_divisors, ne_eq,
          hgcd0, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro ⟨hm1, hm2⟩
          have hm_pos : 1 ≤ m := Nat.pos_of_dvd_of_pos hm1 (Nat.pos_of_ne_zero h10)
          have hm_le : m ≤ R := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h10) hm1)
            (Finset.mem_Icc.mp hd₁'.1).2
          exact ⟨⟨⟨hm_pos, hm_le⟩, hd₁'.2.1.squarefree_of_dvd hm1, dvd_trans hm1 hd₁'.2.2⟩,
            hm1, hm2⟩
      rw [hset]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hswap3 :
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ m ∈ S, (if m ∣ d₁ ∧ m ∣ d₂ then
          (hSelb m)⁻¹ * ((omega2 d₁ / (d₁ : ℝ)) * rho R z d₁) *
            ((omega2 d₂ / (d₂ : ℝ)) * rho R z d₂) else 0) =
        ∑ m ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S, (if m ∣ d₁ ∧ m ∣ d₂ then
          (hSelb m)⁻¹ * ((omega2 d₁ / (d₁ : ℝ)) * rho R z d₁) *
            ((omega2 d₂ / (d₂ : ℝ)) * rho R z d₂) else 0) := by
      have h1 : ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ m ∈ S, (if m ∣ d₁ ∧ m ∣ d₂ then
          (hSelb m)⁻¹ * ((omega2 d₁ / (d₁ : ℝ)) * rho R z d₁) *
            ((omega2 d₂ / (d₂ : ℝ)) * rho R z d₂) else 0) =
          ∑ d₁ ∈ S, ∑ m ∈ S, ∑ d₂ ∈ S, (if m ∣ d₁ ∧ m ∣ d₂ then
          (hSelb m)⁻¹ * ((omega2 d₁ / (d₁ : ℝ)) * rho R z d₁) *
            ((omega2 d₂ / (d₂ : ℝ)) * rho R z d₂) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1, Finset.sum_comm]
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            rho R z d₁ * rho R z d₂ * (omega2 (Nat.lcm d₁ d₂) / (Nat.lcm d₁ d₂ : ℝ))
        = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ m ∈ S, if m ∣ d₁ ∧ m ∣ d₂ then
            (hSelb m)⁻¹ * ((omega2 d₁ / (d₁ : ℝ)) * rho R z d₁) *
              ((omega2 d₂ / (d₂ : ℝ)) * rho R z d₂) else 0 :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
      _ = ∑ m ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S, if m ∣ d₁ ∧ m ∣ d₂ then
            (hSelb m)⁻¹ * ((omega2 d₁ / (d₁ : ℝ)) * rho R z d₁) *
              ((omega2 d₂ / (d₂ : ℝ)) * rho R z d₂) else 0 := hswap3
      _ = ∑ m ∈ S, (hSelb m)⁻¹ *
            (∑ d ∈ S.filter (fun d => m ∣ d), (omega2 d / (d : ℝ)) * rho R z d) ^ 2 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          split_ifs with hmd₁
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases hmd₂ : m ∣ d₂
            · simp only [hmd₁, hmd₂, and_self, ↓reduceIte]; ring
            · simp [hmd₁, hmd₂]
          · refine Finset.sum_eq_zero fun d₂ _ => ?_
            simp [hmd₁]
  rw [hdiag]
  have heval : ∀ m ∈ S,
      (hSelb m)⁻¹ * (∑ d ∈ S.filter (fun d => m ∣ d), (omega2 d / (d : ℝ)) * rho R z d) ^ 2 =
        hSelb m / (G_selb R z) ^ 2 := by
    intro m hm
    rw [selb_inner_diag hR hm]
    have hmsqf : Squarefree m := (Finset.mem_filter.mp hm).2.1
    have hmob_sq : (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hmsqf]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hh0 : hSelb m ≠ 0 := (hSelb_pos m).ne'
    have hG0 : G_selb R z ≠ 0 := hGpos.ne'
    field_simp [hh0, hG0]
    nlinarith [hmob_sq]
  rw [Finset.sum_congr rfl heval, ← Finset.sum_div]
  change G_selb R z / (G_selb R z) ^ 2 = 1 / G_selb R z
  field_simp [hGpos.ne']

/-! ### 4. Exact unconditional lower bound `G_selb ⌊√D₁⌋₊ z ≥ (1/8) * (log D₁)^2` -/

private lemma poly_geom_weighted_sum (x : ℝ) (M : ℕ) :
    (1 - x) ^ 2 * ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) * x ^ a =
      (2 * x - x ^ 2) - (((M + 2 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ) * x) * x ^ (M + 1) := by
  induction M with
  | zero =>
    simp
    ring
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    push_cast
    ring

private lemma sum_weighted_prime_pow_le_hSelb {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) / (p : ℝ) ^ a ≤ hSelb p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  set x : ℝ := 1 / (p : ℝ)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h1x : 0 < (1 - x) ^ 2 := by nlinarith
  have hrew : ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) / (p : ℝ) ^ a =
      ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) * x ^ a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [x, div_eq_mul_inv, inv_pow]
  rw [hrew, hSelb_prime hp]
  have hpos_rem : 0 ≤ (((M + 2 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ) * x) * x ^ (M + 1) := by
    refine mul_nonneg ?_ (by positivity)
    have hle : ((M + 1 : ℕ) : ℝ) * x ≤ ((M + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hx1.le (by positivity)
    push_cast at hle ⊢
    linarith
  have hmul_le : (1 - x) ^ 2 * ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) * x ^ a ≤ 2 * x - x ^ 2 := by
    rw [poly_geom_weighted_sum]
    linarith
  have hdiv : ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) * x ^ a ≤ (2 * x - x ^ 2) / (1 - x) ^ 2 :=
    (le_div_iff₀' h1x).mpr hmul_le
  refine hdiv.trans_eq ?_
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  simp only [x]
  field_simp [hp0, hp1]

private def radNat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

private lemma radNat_squarefree (n : ℕ) : Squarefree (radNat n) :=
  squarefree_prod_primes n.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)

private lemma radNat_dvd {n : ℕ} (hn : n ≠ 0) : radNat n ∣ n := by
  have hval : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  unfold radNat
  conv_rhs => rw [← hval]
  refine Finset.prod_dvd_prod_of_dvd (f := fun p : ℕ => p)
    (g := fun p : ℕ => p ^ (n.factorization p)) (s := n.primeFactors) fun p hp => ?_
  have hge1 : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
      (Nat.dvd_of_mem_primeFactors hp)
  exact dvd_pow_self p (by omega)

private lemma primeFactors_radNat (n : ℕ) : (radNat n).primeFactors = n.primeFactors := by
  have hsqf := radNat_squarefree n
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, hsqf.ne_zero, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hpd⟩
    have hex : ∃ q ∈ n.primeFactors, p ∣ q := by
      have haux : ∀ S : Finset ℕ, p ∣ (∏ q ∈ S, q) → ∃ q ∈ S, p ∣ q := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => intro h; exfalso; exact hp.not_dvd_one h
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat]
          intro h
          rcases hp.dvd_mul.mp h with ha | ht
          · exact ⟨a, Finset.mem_insert_self a t, ha⟩
          · rcases ih ht with ⟨q, hqt, hpq⟩
            exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩
      exact haux n.primeFactors hpd
    rcases hex with ⟨q, hq, hpq⟩
    have hqq := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqq).mp hpq
    rw [heq]; exact Nat.mem_primeFactors.mp hq
  · rintro ⟨hp, hpn, hn0⟩
    refine ⟨hp, ?_⟩
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)

private lemma sum_tau_div_le_sum_hSelb (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) / (n : ℝ)) ≤
      ∑ s ∈ (Finset.Icc 1 M).filter Squarefree, hSelb s := by
  have hmaps : ∀ n ∈ Finset.Icc 1 M, radNat n ∈ (Finset.Icc 1 M).filter Squarefree := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hsqf := radNat_squarefree n
    have hdvd := radNat_dvd hn0
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hsqf.ne_zero, le_trans (Nat.le_of_dvd (by omega) hdvd) hnM⟩, hsqf⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun s hs => ?_
  have hssqf : Squarefree s := (Finset.mem_filter.mp hs).2
  set F := (Finset.Icc 1 M).filter (fun n => radNat n = s)
  let Φ : ℕ → (s.primeFactors → ℕ) := fun n p => n.factorization p.1
  let B : Finset (s.primeFactors → ℕ) := Fintype.piFinset fun _ => Finset.Icc 1 M
  have hΦ_maps : ∀ n ∈ F, Φ n ∈ B := by
    intro n hn
    obtain ⟨hnIcc, hrad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hnIcc
    have hn0 : n ≠ 0 := by omega
    have hpf : n.primeFactors = s.primeFactors := by rw [← primeFactors_radNat n, hrad]
    rw [Fintype.mem_piFinset]
    intro p
    have hp_n : p.1 ∈ n.primeFactors := by rw [hpf]; exact p.2
    have hpp := Nat.prime_of_mem_primeFactors hp_n
    have hge1 : 1 ≤ n.factorization p.1 :=
      Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp_n)
    have hleM : n.factorization p.1 ≤ M := by
      have hpow : p.1 ^ (n.factorization p.1) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
      have h2le : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
      have h2p : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
        Nat.pow_le_pow_left hpp.two_le _
      omega
    exact Finset.mem_Icc.mpr ⟨hge1, hleM⟩
  have hΦ_inj : Set.InjOn Φ (F : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨h1Icc, hrad₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)
    obtain ⟨h2Icc, hrad₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)
    have h10 : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp h1Icc).1; omega
    have h20 : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp h2Icc).1; omega
    have hpf₁ : n₁.primeFactors = s.primeFactors := by rw [← primeFactors_radNat n₁, hrad₁]
    have hpf₂ : n₂.primeFactors = s.primeFactors := by rw [← primeFactors_radNat n₂, hrad₂]
    have hv1 : n₁ = ∏ p ∈ s.primeFactors, p ^ (n₁.factorization p) := by
      rw [← hpf₁]
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self h10).symm
    have hv2 : n₂ = ∏ p ∈ s.primeFactors, p ^ (n₂.factorization p) := by
      rw [← hpf₂]
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self h20).symm
    rw [hv1, hv2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hfp : n₁.factorization p = n₂.factorization p := congr_fun heq ⟨p, hp⟩
    rw [hfp]
  let g : (s.primeFactors → ℕ) → ℝ :=
    fun e => ∏ p : s.primeFactors, (((e p + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (e p))
  have hval : ∀ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ)) = g (Φ n) := by
    intro n hn
    obtain ⟨hnIcc, hrad⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnIcc).1; omega
    have hpf : n.primeFactors = s.primeFactors := by rw [← primeFactors_radNat n, hrad]
    have hcard : n.divisors.card = ∏ p ∈ s.primeFactors, (n.factorization p + 1) := by
      rw [Nat.card_divisors hn0, hpf]
    have hnval : n = ∏ p ∈ s.primeFactors, p ^ (n.factorization p) := by
      rw [← hpf]
      simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hn0).symm
    rw [hcard, Nat.cast_prod]
    conv_lhs => rhs; rw [hnval, Nat.cast_prod]
    rw [← Finset.prod_div_distrib]
    simp only [g, Φ]
    rw [← Finset.prod_coe_sort s.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    push_cast; rfl
  have hle_B : ∑ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ)) ≤ ∑ e ∈ B, g e := by
    rw [Finset.sum_congr rfl hval,
      ← Finset.sum_image (f := g) (fun x hx y hy hxy => hΦ_inj hx hy hxy)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => Finset.prod_nonneg fun p _ => by positivity)
    intro e he
    rcases Finset.mem_image.mp he with ⟨n, hn, rfl⟩
    exact hΦ_maps n hn
  have hB_prod : ∑ e ∈ B, g e =
      ∏ p ∈ s.primeFactors, ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) / (p : ℝ) ^ a := by
    have h1 := (Fintype.prod_sum (fun (p : s.primeFactors) (a : Finset.Icc 1 M) =>
      ((a.1 + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ a.1)).symm
    have h2 : ∑ e ∈ B, g e =
        ∑ e : (p : s.primeFactors) → Finset.Icc 1 M,
          ∏ p : s.primeFactors, (((e p).1 + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (e p).1 := by
      refine Finset.sum_bij (fun e he p => ⟨e p, (Fintype.mem_piFinset.mp he) p⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun e₁ _ e₂ _ h => funext fun p => congr_arg Subtype.val (congr_fun h p))
        (fun e _ => ⟨fun p => (e p).1, Fintype.mem_piFinset.mpr fun p => (e p).2, rfl⟩)
        (fun _ _ => rfl)
    rw [h2, h1, ← Finset.prod_coe_sort s.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact Finset.sum_coe_sort (Finset.Icc 1 M) (fun a => ((a + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ a)
  calc ∑ n ∈ F, ((n.divisors.card : ℝ) / (n : ℝ))
      ≤ ∑ e ∈ B, g e := hle_B
    _ = ∏ p ∈ s.primeFactors, ∑ a ∈ Finset.Icc 1 M, ((a + 1 : ℕ) : ℝ) / (p : ℝ) ^ a := hB_prod
    _ ≤ ∏ p ∈ s.primeFactors, hSelb p := by
        refine finset_prod_le_prod_nonneg _ _ _
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
        intro p hp
        exact sum_weighted_prime_pow_le_hSelb (Nat.prime_of_mem_primeFactors hp) M
    _ = hSelb s := by
        unfold hSelb
        refine Finset.prod_congr rfl fun p hp => hSelb_prime (Nat.prime_of_mem_primeFactors hp)

lemma harmonic_ge_log_add_const {K : ℕ} (hK : 1 ≤ K) :
    Real.log ((K + 1 : ℕ) : ℝ) + (1 - Real.log 2) ≤
      ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      have hdiv : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hkpos.ne']; ring
      rw [← Real.log_div (by positivity) hkpos.ne', hdiv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((k + 1 : ℕ) : ℝ) by positivity)]
    linarith

lemma harmonic_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at h1
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk1pos.ne']; ring
      linarith
    linarith

private lemma sum_log_div_ge_half_log_sq {M : ℕ} (hM : 1 ≤ M) :
    (1 / 2) * (Real.log (M : ℝ)) ^ 2 ≤
      ∑ a ∈ Finset.Icc 1 M, (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) := by
  let F : ℝ → ℝ := fun t => Real.log (M : ℝ) * Real.log t - (1 / 2) * (Real.log t) ^ 2
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hstep : ∀ a ∈ Finset.Icc 1 (M - 1),
      F ((a + 1 : ℕ) : ℝ) - F (a : ℝ) ≤ (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) := by
    intro a ha
    obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp ha
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have ha1leM : ((a + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show a + 1 ≤ M by omega)
    have hderiv : ∀ t ∈ Set.uIcc (a : ℝ) ((a + 1 : ℕ) : ℝ),
        HasDerivAt F ((Real.log (M : ℝ) - Real.log t) / t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by push_cast; linarith)] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun u => Real.log (M : ℝ) * Real.log u) (Real.log (M : ℝ) * t⁻¹) t :=
        (Real.hasDerivAt_log ht0).const_mul (Real.log (M : ℝ))
      have h2 : HasDerivAt (fun u => (1 / 2) * (Real.log u) ^ 2)
          ((1 / 2) * (2 * (Real.log t) ^ 1 * t⁻¹)) t :=
        ((Real.hasDerivAt_log ht0).pow 2).const_mul (1 / 2)
      convert h1.sub h2 using 1
      ring
    have hcont : ContinuousOn (fun t => (Real.log (M : ℝ) - Real.log t) / t)
        (Set.uIcc (a : ℝ) ((a + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le (by push_cast; linarith)]
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
      exact continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1])
    have hftc : ∫ t in (a : ℝ)..((a + 1 : ℕ) : ℝ), (Real.log (M : ℝ) - Real.log t) / t =
        F ((a + 1 : ℕ) : ℝ) - F (a : ℝ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [← hftc]
    have hle : ∫ t in (a : ℝ)..((a + 1 : ℕ) : ℝ), (Real.log (M : ℝ) - Real.log t) / t ≤
        ∫ _t in (a : ℝ)..((a + 1 : ℕ) : ℝ), (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) := by
      refine intervalIntegral.integral_mono_on (by push_cast; linarith) hcont.intervalIntegrable
        intervalIntegrable_const fun t ht => ?_
      have htpos : 0 < t := by linarith [ht.1]
      have hlog_ge : Real.log (a : ℝ) ≤ Real.log t := Real.log_le_log hapos ht.1
      have hlog_le : Real.log t ≤ Real.log (M : ℝ) := Real.log_le_log htpos (ht.2.trans ha1leM)
      have hnum_nn : 0 ≤ Real.log (M : ℝ) - Real.log t := by linarith
      calc (Real.log (M : ℝ) - Real.log t) / t
          ≤ (Real.log (M : ℝ) - Real.log t) / (a : ℝ) :=
            div_le_div_of_nonneg_left hnum_nn hapos ht.1
        _ ≤ (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hapos.le
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    push_cast; ring
  have htele : ∀ (g : ℕ → ℝ) (N : ℕ), 1 ≤ N →
      ∑ a ∈ Finset.Icc 1 (N - 1), (g (a + 1) - g a) = g N - g 1 := by
    intro g N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsub : k + 1 - 1 = k := by omega
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, hIcc, Finset.sum_insert (by simp; omega), ih]
      ring
  have hFM : F (M : ℝ) - F 1 = (1 / 2) * (Real.log (M : ℝ)) ^ 2 := by
    simp only [F, Real.log_one]; ring
  calc (1 / 2) * (Real.log (M : ℝ)) ^ 2 = F (M : ℝ) - F 1 := hFM.symm
    _ = ∑ a ∈ Finset.Icc 1 (M - 1), (F ((a + 1 : ℕ) : ℝ) - F (a : ℝ)) :=
        (htele (fun n => F (n : ℝ)) M hM).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 (M - 1), (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) :=
        Finset.sum_le_sum hstep
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
          simp only [Finset.mem_Icc] at ha ⊢; omega) fun a ha _ => ?_
        obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp ha
        have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
        have hle : Real.log (a : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log hapos (by exact_mod_cast haM)
        exact div_nonneg (by linarith) hapos.le

private lemma sum_tau_div_ge {M : ℕ} (hM : 1 ≤ M) :
    (1 / 2) * (Real.log (M : ℝ)) ^ 2 + (1 - Real.log 2) * Real.log ((M + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) / (n : ℝ)) := by
  have hrewrite :
      ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) / (n : ℝ)) =
      ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 / (b : ℝ)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) / (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ n.divisors, (1 / (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [h1]
    have h2 : ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ n.divisors, (1 / (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, if a ∣ n then (1 / (n : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq,
        show n ≠ 0 by omega, not_false_eq_true, and_true]
      constructor
      · intro han
        exact ⟨⟨Nat.pos_of_dvd_of_pos han (by omega), le_trans (Nat.le_of_dvd (by omega) han) hnM⟩, han⟩
      · exact fun h => h.2
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp ha
    have ha0 : a ≠ 0 := by omega
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hbij : (Finset.Icc 1 (M / a)).image (a * ·) = (Finset.Icc 1 M).filter (fun n => a ∣ n) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨b, ⟨hb1, hba⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos ha1 hb1, (Nat.mul_le_mul_left a hba).trans (Nat.mul_div_le M a)⟩,
          dvd_mul_right a b⟩
      · rintro ⟨⟨hn1, hnM⟩, han⟩
        refine ⟨n / a, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) han) (by omega),
          Nat.div_le_div_right hnM⟩, Nat.mul_div_cancel' han⟩
    rw [← hbij, Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ ha0 hxy)]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  rw [hrewrite]
  have hinner : ∀ a ∈ Finset.Icc 1 M,
      (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) + (1 - Real.log 2) * (1 / (a : ℝ)) ≤
        (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 / (b : ℝ)) := by
    intro a ha
    obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp ha
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hMa1 : 1 ≤ M / a := Nat.div_pos haM ha1
    have h1 := harmonic_ge_log_add_const hMa1
    have hlt : (M : ℝ) / (a : ℝ) ≤ ((M / a + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hapos]
      have : M < a * (M / a + 1) := Nat.lt_mul_div_succ M (by omega)
      have : (M : ℝ) < (a : ℝ) * ((M / a + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog_ge : Real.log (M : ℝ) - Real.log (a : ℝ) ≤ Real.log ((M / a + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by exact_mod_cast hM |> fun h => ne_of_gt h) hapos.ne']
      exact Real.log_le_log (div_pos (by exact_mod_cast hM) hapos) hlt
    have hsum_ge : Real.log (M : ℝ) - Real.log (a : ℝ) + (1 - Real.log 2) ≤
        ∑ b ∈ Finset.Icc 1 (M / a), (1 / (b : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 1 / (a : ℝ) by positivity)
    calc (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) + (1 - Real.log 2) * (1 / (a : ℝ))
        = (1 / (a : ℝ)) * (Real.log (M : ℝ) - Real.log (a : ℝ) + (1 - Real.log 2)) := by ring
      _ ≤ (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 / (b : ℝ)) := hmul
  have h1 : (1 / 2) * (Real.log (M : ℝ)) ^ 2 ≤
      ∑ a ∈ Finset.Icc 1 M, (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) :=
    sum_log_div_ge_half_log_sq hM
  have h2 : Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) := by
    have h3 := harmonic_ge_log_add_const hM
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hc_nn : 0 ≤ 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  calc (1 / 2) * (Real.log (M : ℝ)) ^ 2 + (1 - Real.log 2) * Real.log ((M + 1 : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 M, (Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) +
          (1 - Real.log 2) * ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) :=
        (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc_nn))
    _ = ∑ a ∈ Finset.Icc 1 M,
          ((Real.log (M : ℝ) - Real.log (a : ℝ)) / (a : ℝ) + (1 - Real.log 2) * (1 / (a : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (M / a), (1 / (b : ℝ)) :=
        Finset.sum_le_sum hinner

/-- Exact unconditional lower bound on Selberg's `G(⌊√D₁⌋, z)`:
    `G(⌊√D₁⌋, z) ≥ (1/8) * (log D₁)^2` for all `16 ≤ D₁ ≤ z^2`. -/
theorem G_selb_ge_one_eighth_log_sq {D₁ : ℝ} {z : ℕ}
    (hD₁ : 16 ≤ D₁) (hDz : D₁ ≤ (z : ℝ) ^ 2) :
    (1 / 8) * (Real.log D₁) ^ 2 ≤ G_selb ⌊Real.sqrt D₁⌋₊ z := by
  set R : ℕ := ⌊Real.sqrt D₁⌋₊
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt D₁ := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt hD₁
  have hR4 : 4 ≤ R := Nat.le_floor hsqrt4
  have hsqrt_le_z : Real.sqrt D₁ ≤ (z : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hDz
  have hRz : R ≤ z := Nat.floor_le_of_le hsqrt_le_z
  set M : ℕ := R - 1
  have hM3 : 3 ≤ M := by omega
  have hMltz : M < z := by omega
  have hMR : M ≤ R := by omega
  have hsub : (Finset.Icc 1 M).filter Squarefree ⊆ selbSupport R z := by
    intro s hs
    obtain ⟨hsIcc, hssqf⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs1, hsM⟩ := Finset.mem_Icc.mp hsIcc
    have hsP : s ∣ primorial z := by
      rw [← Nat.prod_primeFactors_of_squarefree hssqf]
      have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p < z) → (∏ p ∈ S, p) ∣ primorial z := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert q t hqt ih =>
          intro hSt
          rw [Finset.prod_insert hqt]
          have hq := hSt q (Finset.mem_insert_self q t)
          have ht : ∀ p ∈ t, p.Prime ∧ p < z := fun p hp => hSt p (Finset.mem_insert_of_mem hp)
          have hcop_qt : Nat.Coprime q (∏ p ∈ t, p) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes hq.1 (ht p hp).1).mpr (fun heq => hqt (heq ▸ hp))
          exact hcop_qt.mul_dvd_of_dvd_of_dvd ((prime_dvd_primorial_iff hq.1).mpr hq.2) (ih ht)
      refine hcop s.primeFactors fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hps : p ≤ s := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨hpp, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, le_trans hsM hMR⟩, hssqf, hsP⟩
  have hG_ge_M : ∑ s ∈ (Finset.Icc 1 M).filter Squarefree, hSelb s ≤ G_selb R z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => (hSelb_pos s).le)
  have hsqrt_lt : Real.sqrt D₁ < ((M + 2 : ℕ) : ℝ) := by
    have hlt : Real.sqrt D₁ < (R : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt D₁)
    have heq : (R : ℝ) + 1 = ((M + 2 : ℕ) : ℝ) := by
      have : R + 1 = M + 2 := by omega
      exact_mod_cast this
    linarith
  have hlogD : (1 / 8) * (Real.log D₁) ^ 2 = (1 / 2) * (Real.log (Real.sqrt D₁)) ^ 2 := by
    rw [Real.log_sqrt (by linarith)]
    ring
  rw [hlogD]
  have hlog_lt : Real.log (Real.sqrt D₁) ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hsqrt_lt.le
  have hlog_nn : 0 ≤ Real.log (Real.sqrt D₁) := Real.log_nonneg (by linarith)
  have htarget_le : (1 / 2) * (Real.log (Real.sqrt D₁)) ^ 2 ≤
      (1 / 2) * (Real.log ((M + 2 : ℕ) : ℝ)) ^ 2 := by
    nlinarith
  refine htarget_le.trans (le_trans ?_ hG_ge_M)
  by_cases hM7 : M < 7
  · -- Small case `3 ≤ M ≤ 6`: `{1, 2, 3} ⊆ (Icc 1 M).filter Squarefree`, sum `≥ 21/4 = 5.25`.
    have h123 : ({1, 2, 3} : Finset ℕ) ⊆ (Finset.Icc 1 M).filter Squarefree := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, squarefree_one⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two.squarefree⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_three.squarefree⟩
    have hsum123 : (21 / 4 : ℝ) ≤ ∑ s ∈ (Finset.Icc 1 M).filter Squarefree, hSelb s := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg h123 (fun s _ _ => (hSelb_pos s).le)
      have heval : ∑ s ∈ ({1, 2, 3} : Finset ℕ), hSelb s = 21 / 4 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          hSelb_one, hSelb_prime Nat.prime_two, hSelb_prime Nat.prime_three]
        norm_num
      linarith
    have hM2_le : ((M + 2 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (show M + 2 ≤ 8 by omega)
    have hlog8 : Real.log ((M + 2 : ℕ) : ℝ) ≤ 3 * Real.log 2 := by
      calc Real.log ((M + 2 : ℕ) : ℝ) ≤ Real.log (8 : ℝ) := Real.log_le_log (by positivity) hM2_le
        _ = Real.log ((2 : ℝ) ^ 3) := by norm_num
        _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlog_nn2 : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 2 by omega))
    have hlog2 := Real.log_two_lt_d9
    nlinarith
  · -- Large case `M ≥ 7`: use `∑ τ(n)/n ≥ (1/2) (log M)^2 + (1 - log 2) log (M + 1)`.
    push Not at hM7
    refine le_trans ?_ (le_trans (sum_tau_div_ge (by omega)) (sum_tau_div_le_sum_hSelb M))
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM7R : (7 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM7
    have hlog_diff : Real.log ((M + 2 : ℕ) : ℝ) - Real.log (M : ℝ) ≤ 2 / (M : ℝ) := by
      have hdiv : ((M + 2 : ℕ) : ℝ) / (M : ℝ) = 1 + 2 / (M : ℝ) := by
        push_cast; field_simp [hMpos.ne']
      rw [← Real.log_div (by positivity) hMpos.ne', hdiv]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / (M : ℝ) by positivity)]
    have hlog_sum : Real.log ((M + 2 : ℕ) : ℝ) + Real.log (M : ℝ) ≤
        2 * Real.log ((M + 1 : ℕ) : ℝ) := by
      rw [← Real.log_mul (by positivity) hMpos.ne',
        show (2 : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) = Real.log (((M + 1 : ℕ) : ℝ) ^ (2 : ℕ)) by
          rw [Real.log_pow]; norm_num]
      have hle : ((M + 2 : ℕ) : ℝ) * (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
        push_cast; nlinarith
      exact Real.log_le_log (by positivity) hle
    have hlog_M1_nn : 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 1 by omega))
    have hlog_diff_nn : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) - Real.log (M : ℝ) := by
      have : Real.log (M : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
        Real.log_le_log hMpos (by exact_mod_cast (show M ≤ M + 2 by omega))
      linarith
    have hlog_sum_nn : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) + Real.log (M : ℝ) := by
      have h1 : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 2 by omega))
      have h2 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
      linarith
    have hsq_diff : (1 / 2) * (Real.log ((M + 2 : ℕ) : ℝ)) ^ 2 - (1 / 2) * (Real.log (M : ℝ)) ^ 2 ≤
        (2 / (M : ℝ)) * Real.log ((M + 1 : ℕ) : ℝ) := by
      have hprod := mul_le_mul hlog_diff hlog_sum hlog_sum_nn (by positivity)
      linarith
    have hcoef : 2 / (M : ℝ) ≤ 1 - Real.log 2 := by
      have h1 : 2 / (M : ℝ) ≤ 2 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM7R
      linarith [Real.log_two_lt_d9]
    have hmul : (2 / (M : ℝ)) * Real.log ((M + 1 : ℕ) : ℝ) ≤
        (1 - Real.log 2) * Real.log ((M + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hlog_M1_nn
    linarith

end

end IwaniecLaborde
