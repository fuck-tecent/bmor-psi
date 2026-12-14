import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CountDefs

/-!
Adapted from the Goldbach-Proofs contributors' module
PortWangSieveSbbSameBandPairLowerPremise.BBFinal (original component HBFix),
revision 6e19901db9f24497b4ca988433f71cf64c686e4f, Apache-2.0.
Error for the auxiliary upper sieve. A nonzero coefficient determines
the two marked primes, since the remaining convolution has length at
most N^0.08501. This permits one application of the low-modulus estimate
to the entire correction. The one-factor extraction adapts the signed
indicator calculation of PortWangSieveS1BaseCountLowerPremise.Sieve,
Goldbach-Proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c (Apache-2.0).
-/

open Finset Filter WangSieve WangS4 Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI (rosserArithmeticWeight_support rosserArithmeticWeight_abs_le_one)
open Wang2.Pack (Weight Small Capped save clean mul_item)
open BB.Blocks
open scoped Classical
noncomputable section
namespace PM.Count
open BB.Count (revenue volume Price pool_price theta_low)

variable {k N p q u v m n : ℕ} {η : ℝ} {seed : Weight}

private lemma extract_mark {w : Weight} (h : (mark p * w) n ≠ 0) :
    ∃ m, p*m = n ∧ w m ≠ 0 ∧ (mark p * w) n = w m := by
  have hn := (Wang2.Pack.pos h).ne'
  obtain ⟨x,m,rfl,hx,hm⟩ := mul_item h
  rw [WangSieve.mark_apply] at hx
  obtain ⟨hxp,hp⟩ : x = p ∧ x ≠ 0 := by
    by_contra he
    exact hx (ite_eq_right he)
  subst p
  refine ⟨m,rfl,hm,?_⟩
  rw [ArithmeticFunction.mul_apply, sum_eq_single_of_mem (x,m)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hn⟩)]
  · simp [WangSieve.mark_apply,hp]
  rintro ⟨a,b⟩ hab hne
  have ha : a ≠ x := by
    rintro rfl
    exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
      (Nat.mem_divisorsAntidiagonal.mp hab).1))
  simp [WangSieve.mark_apply,ha]

private lemma extract_pair (h : fixPair η N seed p q n ≠ 0) :
    ∃ m, p*(q*m) = n ∧ (seed * repair η N) m ≠ 0 ∧
      fixPair η N seed p q n = (seed * repair η N) m := by
  have he : fixPair η N seed p q = mark p * (mark q * (seed * repair η N)) := by
    unfold fixPair
    ac_rfl
  rw [he] at h ⊢
  obtain ⟨a,ha,hq,h₁⟩ := extract_mark h
  obtain ⟨m,rfl,hm,h₂⟩ := extract_mark hq
  exact ⟨m,ha,hm,h₁.trans h₂⟩

private lemma tail_data (hN : 1 ≤ N) (hs : Seed η N seed)
    (hm : (seed * repair η N) m ≠ 0) :
    N.Coprime m ∧ (m:ℝ) ≤ (N:ℝ)^(0.08501:ℝ) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := mul_item hm
  have hu₁ : u ≤ smallLevel N := by
    by_contra h
    exact hu (hs.support _ fun he => h he.2)
  have hP : ∀ p ∈ band η 0.025 N, p.Prime ∧ Odd p :=
    fun _ hp => ⟨(band_mem.mp hp).1, (band_mem.mp hp).2.1⟩
  have hr := rosserArithmeticWeight_support _ _ true hP hv
  constructor
  · refine (prime_support_coprime (fun _ hp => (primeSet_mem.mp hp).2.2.1) hs.prime hu).mul_right ?_
    exact prime_support_coprime (w := repair η N) (S := band η 0.025 N)
      (fun _ hp => (band_mem.mp hp).2.2.1)
      (fun _ h => (rosserArithmeticWeight_support _ _ true hP h).2.2.2) hv
  · have hu' : (u:ℝ) ≤ (N:ℝ)^(1/100000:ℝ) :=
      (Nat.cast_le.mpr hu₁).trans (Nat.floor_le (by positivity))
    have hv' : (v:ℝ) ≤ (N:ℝ)^(0.085:ℝ) :=
      (Nat.cast_le.mpr hr.2.2.1.le).trans (Nat.floor_le (by positivity))
    rw [Nat.cast_mul,show (0.08501:ℝ) = 1/100000 + 0.085 by norm_num,
      Real.rpow_add (by positivity)]
    exact mul_le_mul hu' hv' (by positivity) (by positivity)

private lemma extract_unique {c : Cell} (hc : c.Valid) (hN : 1 < N) (hs : Seed η N seed)
    (hp : p ∈ c.left N) (hq : q ∈ c.right N)
    (hu : u ∈ c.left N) (hv : v ∈ c.right N)
    (hpq : p < q) (huv : u < v)
    (ha : fixPair η N seed p q n ≠ 0) (hb : fixPair η N seed u v n ≠ 0) :
    p = u ∧ q = v := by
  obtain ⟨r,hr,_,_⟩ := extract_pair ha
  obtain ⟨z,hz,hne,_⟩ := extract_pair hb
  have hz' := (tail_data hN.le hs hne).2
  have hz₀ := Wang2.Pack.pos hne
  have alt (l : ℕ) {a b : ℝ} (ha : 0.08501 < a) (hl : l ∈ marks N a b)
      (hd : l ∣ n) : l = u ∨ l = v := by
    have hpr := (mem_marks.mp hl).2.1
    rw [← hz] at hd
    rcases hpr.dvd_mul.mp hd with hu'|hrest
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (mem_marks.mp hu).2.1).mp hu')
    rcases hpr.dvd_mul.mp hrest with hv'|hd'
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hpr (mem_marks.mp hv).2.1).mp hv')
    have hlt : (z:ℝ) < l := hz'.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast hN : (1:ℝ) < N) ha).trans_le
        (mem_marks.mp hl).2.2.2.2.1)
    exact (hlt.not_ge (by exact_mod_cast Nat.le_of_dvd hz₀ hd')).elim
  have hlo : 0.08501 < c.s := lt_trans (by norm_num) hc.slo
  have hp' := alt p hlo hp (by rw [← hr]; exact dvd_mul_right _ _)
  have hq' := alt q (hlo.trans_le hc.st) hq (by rw [← hr]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  omega

private lemma fix_item {c : Cell} (hc : c.Valid) (hN : 1 < N) (hs : Seed η N seed) (hn : fixFull c η N seed n ≠ 0) :
    ∃ p q m : ℕ, p ∈ c.left N ∧ q ∈ c.right N ∧
      p*(q*m) = n ∧ (seed * repair η N) m ≠ 0 ∧
      fixFull c η N seed n = (seed * repair η N) m := by
  simp only [fixFull,arith_sum_apply] at hn ⊢
  obtain ⟨p,hp,hp'⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨q,hq,hpq⟩ := exists_ne_zero_of_sum_ne_zero hp'
  obtain ⟨m,hm,hne,he⟩ := extract_pair hpq
  obtain ⟨hq',hpq'⟩ := mem_filter.mp hq
  refine ⟨p,q,m,hp,hq',hm,hne,?_⟩
  rw [sum_eq_single_of_mem p hp]
  · rw [sum_eq_single_of_mem q hq]
    · exact he
    intro v hv hne'
    by_contra hv'
    exact hne' (extract_unique hc hN hs hp hq' hp (mem_filter.mp hv).1
      hpq' (mem_filter.mp hv).2 hpq hv').2.symm
  intro u hu hne'
  apply sum_eq_zero
  intro v hv
  by_contra hv'
  exact hne' (extract_unique hc hN hs hp hq' hu (mem_filter.mp hv).1
    hpq' (mem_filter.mp hv).2 hpq hv').1.symm

theorem fix_scope {c : Cell} (hc : c.Valid) [R6Large (2^k)] (h : Site k N) (hs : Seed η N seed) :
    Wang2.Pack.Unit N (fixFull c η N seed) ∧ Small 1 (fixFull c η N seed) ∧
      Capped (2^k) 0.49501 (fixFull c η N seed) := by
  have hN : 1 < N := by have := h.big; omega
  have hs₀ : Small 0 seed := fun d => by simpa using hs.bounded d
  have hr₀ : Small 0 (repair η N) := by
    intro d
    rw [pow_zero]
    exact rosserArithmeticWeight_abs_le_one _ _ _ _
  have ht : Small 1 (seed * repair η N) := hs₀.times hr₀
  have up {d : ℕ} {b : ℝ} (hb : 0 ≤ b) (hd : (d:ℝ) ≤ (N:ℝ)^b) :
      R6Up (2^k) d b :=
    ⟨by positivity,hd.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.high) hb)⟩
  have dim (d : ℕ) (hd : fixFull c η N seed d ≠ 0) :
      N.Coprime d ∧ |fixFull c η N seed d| ≤ (d.divisors.card:ℝ)^1 ∧ R6Up (2^k) d 0.49501 := by
    obtain ⟨p,q,m,hp,hq,rfl,hm,he⟩ := fix_item hc hN hs hd
    obtain ⟨_,hp,_,hp₁,_,hp₂⟩ := mem_marks.mp hp
    obtain ⟨_,hq,_,hq₁,_,hq₂⟩ := mem_marks.mp hq
    obtain ⟨hmu,hms⟩ := tail_data hN.le hs hm
    refine ⟨(hp.coprime_iff_not_dvd.mpr hp₁).symm.mul_right
      ((hq.coprime_iff_not_dvd.mpr hq₁).symm.mul_right hmu),?_,?_⟩
    · have hdiv : m ∣ p*(q*m) := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      have hc := card_le_card (Nat.divisors_subset_of_dvd (Wang2.Pack.pos hd).ne' hdiv)
      rw [he]
      exact (ht _).trans (by simpa only [pow_one] using (Nat.cast_le (α:=ℝ)).mpr hc)
    rw [Nat.cast_mul,Nat.cast_mul]
    exact ((up (by linarith only [hc.slo,hc.sS]) hp₂.le).times
      ((up (by linarith only [hc.slo,hc.st,hc.tT]) hq₂.le).times (up (by norm_num) hms))).raise
        (by linarith only [hc.shi,hc.thi])
  refine ⟨fun d hd => (dim d hd).1,?_,fun d hd => (dim d hd).2.2⟩
  intro d
  by_cases hd : fixFull c η N seed d = 0
  · rw [hd,abs_zero]; positivity
  exact (dim d hd).2.1

theorem fix_saving {c : Cell} (hc : c.Valid) (hgrh : DirichletGRH) (η : ℝ) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ seed : Weight, Seed η N seed →
      |revenue N (fixFull c η N seed) - volume N * Price k (fixFull c η N seed)| ≤ save (2^k) a := by
  filter_upwards [theta_low hgrh a,dyadic.eventually r6_large] with k he hh N hn seed hs
  have : R6Large (2^k) := hh
  obtain ⟨hu,hz,hc⟩ := fix_scope hc hn hs
  rw [← pool_price hn hu (fun d hd => (hc d hd).raise (by norm_num))]
  exact he N hn _ hu hz hc

end PM.Count
end
