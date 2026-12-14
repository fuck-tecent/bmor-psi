import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.CountSaving
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFixPrice
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.HBLow
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Point

/- CountVolume -/
section

/-!
Lower bound for the logarithmic prime volume in the shortened prime window
`(N / 100000, 999 * N / 1000]`. Adapted from
`Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CountVolume`
(Goldbach-Proofs `64cc7901a8629e7d3865e45143b165b6924d9e6c`, Apache-2.0),
where the logarithmic cost of primes dividing the target follows logtrusoul,
`PortWangSieveS1BaseCountLowerPremise/Prefixes.lean`, Goldbach-Proofs,
commit `535756d182695a46dcc52db63def774131db933d`, Apache-2.0.
-/

open Finset Filter Real Chebyshev
open scoped Topology
noncomputable section
namespace BB.Count

private lemma union_log (A B : Finset ℕ) :
    ∑ p ∈ A ∪ B, log p ≤ (∑ p ∈ A, log p) + ∑ p ∈ B, log p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => Real.log_natCast_nonneg p)

private lemma pool_cover {N : ℕ} (hN : 0 < N) :
    Nat.primesLE ⌊(999 : ℝ) * (N : ℝ) / 1000⌋₊ ⊆
      pool N ∪ Nat.primesLE ⌊(N : ℝ) / 100000⌋₊ ∪ N.primeFactors := by
  intro p hp
  obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases hd : p ∣ N
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hd, hN.ne'⟩)
  have hhi : 1000 * p ≤ 999 * N := by
    have h1 : (p : ℝ) ≤ (999 : ℝ) * (N : ℝ) / 1000 :=
      (Nat.le_floor_iff (by positivity)).mp hle
    have h2 : (p : ℝ) * 1000 ≤ (999 : ℝ) * (N : ℝ) :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mp h1
    exact_mod_cast (by linarith : (1000 : ℝ) * (p : ℝ) ≤ (999 : ℝ) * (N : ℝ))
  refine mem_union_left _ ?_
  by_cases hv : N < 100000 * p
  · exact mem_union_left _ (mem_pool.mpr ⟨⟨hv, hhi⟩, hpr, (hpr.coprime_iff_not_dvd.mpr hd).symm⟩)
  refine mem_union_right _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hpr⟩)
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact_mod_cast le_of_not_gt hv

private lemma volume_floor {N : ℕ} (hN : 0 < N) :
    theta ((999 : ℝ) * (N : ℝ) / 1000) ≤
      volume N + theta ((N : ℝ) / 100000) + log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have hdiv : ∑ p ∈ N.primeFactors, log p ≤ log N := by
    rw [← log_prod (fun p h => (hp p h).ne')]
    exact log_le_log (prod_pos hp)
      (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE]
  refine (sum_le_sum_of_subset_of_nonneg (pool_cover hN)
    (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
  exact (union_log _ _).trans (add_le_add (union_log _ _) hdiv)

theorem volume_lower {c : ℝ} (hc : c < 999/1000 - 1/100000) :
    ∀ᶠ N : ℕ in Filter.atTop, c * (N : ℝ) ≤ volume N := by
  have hc' : c < 1 * ((999 : ℝ) / 1000) - 1 / (100000 : ℝ) - 0 := by linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hb := tendsto_theta_div_atTop.comp
    ((hn.const_mul_atTop (by norm_num : (0 : ℝ) < 999)).atTop_div_const
      (by norm_num : (0 : ℝ) < 1000))
  have hf := tendsto_theta_div_atTop.comp
    (hn.atTop_div_const (by norm_num : (0 : ℝ) < 100000))
  have he := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hn
  have h := ((hb.mul_const ((999 : ℝ) / 1000)).sub (hf.div_const (100000 : ℝ))).sub he
  filter_upwards [h.eventually (eventually_gt_nhds hc'), eventually_gt_atTop (0 : ℕ)] with N hN hpos_nat
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hpos_nat
  change c < theta ((999 : ℝ) * (N : ℝ) / 1000) / ((999 : ℝ) * (N : ℝ) / 1000) * (999 / 1000) -
    theta ((N : ℝ) / 100000) / ((N : ℝ) / 100000) / 100000 - log N / N at hN
  have hhi : theta ((999 : ℝ) * (N : ℝ) / 1000) / ((999 : ℝ) * (N : ℝ) / 1000) * (999 / 1000) =
      theta ((999 : ℝ) * (N : ℝ) / 1000) / N := by field_simp
  have hlo : theta ((N : ℝ) / 100000) / ((N : ℝ) / 100000) / 100000 =
      theta ((N : ℝ) / 100000) / N := by field_simp
  rw [hhi, hlo, ← sub_div, ← sub_div, lt_div_iff₀ hpos] at hN
  linarith only [hN, volume_floor hpos_nat]

end BB.Count

end

end

/- CountPrice -/
section

/-! Accounting for the price of the correction and three distribution errors.
The logarithmic comparison is adapted from WeakChenLi2026S2SieveLower/
CentralCount.lean at goldbach-proofs 64cc7901a8629e7d3865e45143b165b6924d9e6c
(Apache-2.0), based on logtrusoul's RoughSemiprimeJointTenth/CentralCount.lean,
535756d182695a46dcc52db63def774131db933d (Apache-2.0). -/

open Filter WangSieve Dyadic2k.RI
open Wang2.Pack (Weight save)
namespace BB.Count

private lemma three_errors {k N : ℕ} (hN : 2 ≤ N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (ht : 120000 ≤ Real.log N) :
    3 * save (2^k) 4 ≤ 0.0001 * base N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp : 0 < Real.log N := by linarith
  have hs : Real.log N ≤ Real.log ((2^k:ℕ):ℝ) := Real.log_le_log hn (Nat.cast_le.mpr hu)
  have hb : ((2^k:ℕ):ℝ) ≤ 2*N := by exact_mod_cast hl
  have ha : 6 ≤ 0.0001 * sing N * Real.log N := by
    linarith only [mul_le_mul_of_nonneg_right (sing_lower universal_half N) hp.le,ht]
  have he : save (2^k) 2 ≤ 2*N / Real.log N ^ 2 :=
    div_le_div₀ (by positivity) hb (by positivity) (pow_le_pow_left₀ hp.le hs 2)
  have he' : save (2^k) 4 ≤ save (2^k) 2 := Blocks.save_mono (by linarith) (by decide)
  refine (mul_le_mul_of_nonneg_left (he'.trans he) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [base]
  field_simp
  linarith only [ha]

private lemma main_ratio :
    ∀ᶠ N : ℕ in atTop, densityLimit (9/100) * 0.2287 ≤ 0.2288 * densityRatio (9/100) N := by
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  exact ((densityRatio_tendsto (by norm_num : (0:ℝ) < 9/100) (by norm_num)).const_mul
    0.2288).eventually_const_le (by linarith)

private lemma fix_ratio : ∀ᶠ N : ℕ in atTop, densityRatio 0.03 N ≤ 100 := by
  apply (densityRatio_tendsto (by norm_num : (0:ℝ) < 0.03) (by norm_num)).eventually_le_const
  have h : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  unfold densityLimit
  rw [div_lt_iff₀ (by norm_num)]
  linarith

theorem price_total :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k → Even N →
      ∀ {η : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η (1/10^7) N a b →
        (228061287264107/1000000000000000:ℝ) * base N + 3 * save (2^k) 4 ≤
          volume N * Price k (full η k N b) -
            (volume N * Price k (fixFull η N b) - volume N * Price k (fixFull η N a)) := by
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv := volume_lower (by norm_num : (0.998:ℝ) < 999/1000 - 1/100000)
  filter_upwards [price_lower,price_fix,eventually_on_block main_ratio,
    eventually_on_block fix_ratio,eventually_on_block (ht.eventually_ge_atTop 120000),
    eventually_on_block hv] with k h₁ h₂ h₃ h₄ hlog hvol N hN hl hu _ η a b hη hs
  have hb := base_pos universal_half hN
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  have hmain : 0.2287 * base N ≤ (N:ℝ) * Price k (full η k N b) := by
    apply le_of_mul_le_mul_left _ hd
    have h₅ := mul_le_mul_of_nonneg_right (h₃ N hl) hb.le
    rw [mul_assoc 0.2288, densityRatio_eq hN] at h₅
    have h₆ := mul_le_mul_of_nonneg_left (h₁ N hN hl hu hη hs) (Nat.cast_nonneg N)
    linarith only [h₅,h₆]
  have hfix : (N:ℝ) * (Price k (fixFull η N b) - Price k (fixFull η N a)) ≤
      0.00003 * base N := by
    have h₅ := mul_le_mul_of_nonneg_right (h₄ N hl) hb.le
    rw [densityRatio_eq hN] at h₅
    have h₆ := mul_le_mul_of_nonneg_left
      (h₂ N hN hl hu hη (by norm_num) (by norm_num) hs) (Nat.cast_nonneg N)
    linarith only [h₅,h₆]
  let W := Price k (full η k N b) -
    (Price k (fixFull η N b) - Price k (fixFull η N a))
  have hW : 0.22867 * base N ≤ (N:ℝ) * W := by
    unfold W
    linarith only [hmain,hfix]
  have hW₀ : 0 < W := pos_of_mul_pos_right
    ((mul_pos (by norm_num : (0:ℝ) < 0.22867) hb).trans_le hW) (Nat.cast_nonneg _)
  rw [← mul_sub,← mul_sub]
  exact (show _ ≤ 0.998 * (N:ℝ) * W by
    linarith only [hW,hb,three_errors hN hl hu (hlog N hl)]).trans
      (mul_le_mul_of_nonneg_right (hvol N hl) hW₀.le)

end BB.Count

end

/- HBFix -/
section

/-!
Error for the auxiliary upper sieve. A nonzero coefficient determines
the two marked primes, since the remaining convolution has length at
most N^0.09501. This permits one application of the low-modulus estimate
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
namespace BB.Count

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
    N.Coprime m ∧ (m:ℝ) ≤ (N:ℝ)^(0.09501:ℝ) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := mul_item hm
  have hu₁ : u ≤ smallLevel N := by
    by_contra h
    exact hu (hs.support _ fun he => h he.2)
  have hP : ∀ p ∈ band η 0.03 N, p.Prime ∧ Odd p :=
    fun _ hp => ⟨(band_mem.mp hp).1, (band_mem.mp hp).2.1⟩
  have hr := rosserArithmeticWeight_support _ _ true hP hv
  constructor
  · refine (prime_support_coprime (fun _ hp => (primeSet_mem.mp hp).2.2.1) hs.prime hu).mul_right ?_
    exact prime_support_coprime (w := repair η N) (S := band η 0.03 N)
      (fun _ hp => (band_mem.mp hp).2.2.1)
      (fun _ h => (rosserArithmeticWeight_support _ _ true hP h).2.2.2) hv
  · have hu' : (u:ℝ) ≤ (N:ℝ)^(1/100000:ℝ) :=
      (Nat.cast_le.mpr hu₁).trans (Nat.floor_le (by positivity))
    have hv' : (v:ℝ) ≤ (N:ℝ)^(0.095:ℝ) :=
      (Nat.cast_le.mpr hr.2.2.1.le).trans (Nat.floor_le (by positivity))
    rw [Nat.cast_mul,show (0.09501:ℝ) = 1/100000 + 0.095 by norm_num,
      Real.rpow_add (by positivity)]
    exact mul_le_mul hu' hv' (by positivity) (by positivity)

private lemma extract_unique (hN : 1 < N) (hs : Seed η N seed)
    (hp : p ∈ marks N (31/200) (25/128)) (hq : q ∈ marks N (31/200) (25/128))
    (hu : u ∈ marks N (31/200) (25/128)) (hv : v ∈ marks N (31/200) (25/128))
    (hpq : p < q) (huv : u < v)
    (ha : fixPair η N seed p q n ≠ 0) (hb : fixPair η N seed u v n ≠ 0) :
    p = u ∧ q = v := by
  obtain ⟨r,hr,_,_⟩ := extract_pair ha
  obtain ⟨z,hz,hne,_⟩ := extract_pair hb
  have hz' := (tail_data hN.le hs hne).2
  have hz₀ := Wang2.Pack.pos hne
  have alt (l : ℕ) (hl : l ∈ marks N (31/200) (25/128)) (hd : l ∣ n) : l = u ∨ l = v := by
    have hpr := (mem_marks.mp hl).2.1
    rw [← hz] at hd
    rcases hpr.dvd_mul.mp hd with hu'|hrest
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (mem_marks.mp hu).2.1).mp hu')
    rcases hpr.dvd_mul.mp hrest with hv'|hd'
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hpr (mem_marks.mp hv).2.1).mp hv')
    have hlt : (z:ℝ) < l := hz'.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt
      (by exact_mod_cast hN : (1:ℝ) < N) (by norm_num : (0.09501:ℝ) < 31/200)).trans_le
        (mem_marks.mp hl).2.2.2.2.1)
    exact (hlt.not_ge (by exact_mod_cast Nat.le_of_dvd hz₀ hd')).elim
  have hp' := alt p hp (by rw [← hr]; exact dvd_mul_right _ _)
  have hq' := alt q hq (by rw [← hr]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  omega

private lemma fix_item (hN : 1 < N) (hs : Seed η N seed) (hn : fixFull η N seed n ≠ 0) :
    ∃ p q m : ℕ, p ∈ marks N (31/200) (25/128) ∧ q ∈ marks N (31/200) (25/128) ∧
      p*(q*m) = n ∧ (seed * repair η N) m ≠ 0 ∧
      fixFull η N seed n = (seed * repair η N) m := by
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
    exact hne' (extract_unique hN hs hp hq' hp (mem_filter.mp hv).1
      hpq' (mem_filter.mp hv).2 hpq hv').2.symm
  intro u hu hne'
  apply sum_eq_zero
  intro v hv
  by_contra hv'
  exact hne' (extract_unique hN hs hp hq' hu (mem_filter.mp hv).1
    hpq' (mem_filter.mp hv).2 hpq hv').1.symm

theorem fix_scope [R6Large (2^k)] (h : Site k N) (hs : Seed η N seed) :
    Wang2.Pack.Unit N (fixFull η N seed) ∧ Small 1 (fixFull η N seed) ∧
      Capped (2^k) 0.49501 (fixFull η N seed) := by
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
  have dim (d : ℕ) (hd : fixFull η N seed d ≠ 0) :
      N.Coprime d ∧ |fixFull η N seed d| ≤ (d.divisors.card:ℝ)^1 ∧ R6Up (2^k) d 0.49501 := by
    obtain ⟨p,q,m,hp,hq,rfl,hm,he⟩ := fix_item hN hs hd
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
    exact ((up (by norm_num) hp₂.le).times
      ((up (by norm_num) hq₂.le).times (up (by norm_num) hms))).raise (by norm_num)
  refine ⟨fun d hd => (dim d hd).1,?_,fun d hd => (dim d hd).2.2⟩
  intro d
  by_cases hd : fixFull η N seed d = 0
  · rw [hd,abs_zero]; positivity
  exact (dim d hd).2.1

theorem fix_saving (hgrh : DirichletGRH) (η : ℝ) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ seed : Weight, Seed η N seed →
      |revenue N (fixFull η N seed) - volume N * Price k (fixFull η N seed)| ≤ save (2^k) a := by
  filter_upwards [theta_low hgrh a,dyadic.eventually r6_large] with k he hh N hn seed hs
  have : R6Large (2^k) := hh
  obtain ⟨hu,hz,hc⟩ := fix_scope hn hs
  rw [← pool_price hn hu (fun d hd => (hc d hd).raise (by norm_num))]
  exact he N hn _ hu hz hc

end BB.Count
end

end

/- BBFinal -/
section

open Finset Goldbach.Dyadic2k.HighModulus
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

open Filter
open WangSieve
open BB.Blocks
namespace BB.Count
open private Wang2.Layer.tiny_seed_pair from Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates


theorem finish (hgrh : DirichletGRH) (hGood : BB.Move.GoodPay BB.Rates.Contract) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      (228061287264107 / 1000000000000000 : ℝ) - ε ≤ normalizedSieve N := by
  obtain ⟨η,hη,hη',hevent⟩ := Wang2.Layer.tiny_seed_pair (e := 1/10^7) (by norm_num)
  intro ε hε
  apply eventually_atTop.1
  apply eventually_of_block
  filter_upwards [normalized_lower,price_total,total_saving hgrh hGood hη hη'.le 4,
    fix_saving hgrh η 4,eventually_on_block hevent,eventually_on_block (eventually_ge_atTop 8)]
    with k hn hp ht hf hs hN N hl hu hE
  have h : Site k N := ⟨hE,hl,hu,hN N hl⟩
  have h2 : 2 ≤ N := (by decide : 2 ≤ 8).trans h.big
  obtain ⟨a,b,hb⟩ := hs N hl
  refine (sub_le_self _ hε.le).trans (hn N h2 hl hu hη'.le hb _ ?_)
  have hm := hp N h2 hl hu hE hη'.le hb
  have ht' := (abs_le.mp (ht N h b hb.upper)).1
  have ha' := (abs_le.mp (hf N h a hb.lower)).1
  have hb' := (abs_le.mp (hf N h b hb.upper)).2
  linarith only [hm,ht',ha',hb']

end BB.Count
end

end
