import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSigned
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealMass
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsOriginSieve024
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007

section PsCloseThinScope

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from WuClosePair.lean, Goldbach-Proofs contributors, tazocin,
179912877bbcea1146409ff2eb00f3fa9d2e7521. The two-element mark and its
support lemmas are retained without the Goldbach distribution argument.
Original adaptation by Tazocin with Codex assistance from Sieve and
Prefixes in PortWangSieveS1BaseCountLowerPremise, Goldbach-Proofs,
revision c6a5a42cd0b842eec733443a0beacaa839792dba, Apache-2.0.
-/
noncomputable section
namespace WuChen.Close
open Finset WangSieve Dyadic2k.RI
open scoped Classical

def pairs (_i : Fin 4) (s : Finset ℕ) : Prop := s.card = 2

def marker (Q : Finset ℕ) := marked pairs 0 Q

theorem marked_sets (Q : Finset ℕ) : badSets pairs 0 Q = Q.powersetCard 2 := by
  ext s
  rw [mem_badSets,mem_powersetCard,pairs]

theorem pair_hits {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    hits Q m * (hits Q m-1) = 2*divisorSum (marker Q) m := by
  have he : Q.filter (fun p => p ∣ m) = Q ∩ m.primeFactors := by
    ext p
    rw [mem_filter,mem_inter,Nat.mem_primeFactors]
    exact ⟨fun hp => ⟨hp.1,hQ _ hp.1,hp.2,hm⟩, fun hp => ⟨hp.1,hp.2.2.1⟩⟩
  rw [hits,he,divisorSum,marker,sum_marked hQ hm,marked_sets,card_powersetCard,
    Nat.cast_choose_two]
  ring

theorem pair_mass_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 ≤ phiWeight p) :
    (∑ s ∈ badSets pairs 0 Q, ∏ p ∈ s, phiWeight p) ≤ (∑ p ∈ Q, phiWeight p)^2 := by
  have he : ∀ s ∈ badSets pairs 0 Q, ∃ p q : ℕ, p ≠ q ∧ s = {p,q} :=
    fun s hs => card_eq_two.mp (mem_badSets.mp hs).2
  choose! p q hn hs using he
  calc
    _ ≤ ∑ t ∈ Q ×ˢ Q, phiWeight t.1 * phiWeight t.2 := by
      refine sum_le_sum_of_injOn (fun s => (p s,q s)) ?_ ?_ ?_ ?_
      · intro u hu v hv h
        obtain ⟨hp,hq⟩ := Prod.mk.inj h
        exact (hs _ hu).trans (by rw [hp,hq]; exact (hs _ hv).symm)
      · intro t ht
        obtain ⟨s,hmem,rfl⟩ := mem_image.mp ht
        have hh := (mem_badSets.mp hmem).1
        rw [hs s hmem] at hh
        exact mem_product.mpr ⟨hh (by simp),hh (by simp)⟩
      · intro s ht
        conv_lhs => rw [hs s ht]
        simp [hn s ht]
      intro t ht _
      exact mul_nonneg (hQ _ (mem_product.mp ht).1) (hQ _ (mem_product.mp ht).2)
    _ = _ := by
      rw [sum_product]
      simp_rw [← mul_sum]
      rw [← sum_mul,sq]

variable {l u η : ℝ} {N : ℕ} {w : ArithmeticFunction ℝ}

theorem pair_prime : HasPrimeSupport (band l u N) (marker (band l u N)) :=
  fun _ hr => (marked_nonzero (fun _ h => band_info h) hr).2.2.1

theorem disjoint (hN : 1 ≤ N) (hl : η ≤ l) :
    Disjoint (band l u N) (primeSet η N) :=
  (band_disjoint l u N).symm.mono_right (primeSet_mono hN hl)

theorem pair_coprime (hs : Seed η N w) {r : ℕ} (hr : (marker (band l u N)*w) r ≠ 0) :
    N.Coprime r := by
  have hc : ∀ p ∈ band l u N ∪ primeSet η N, ¬p ∣ N := by
    intro p hp
    exact (mem_union.mp hp).elim (fun h => (band_mem.mp h).2.2.1)
      (fun h => (primeSet_mem.mp h).2.2.1)
  exact prime_support_coprime hc (prime_support_mul (prime_support_le pair_prime subset_union_left)
    (prime_support_le hs.prime subset_union_right)) hr

end WuChen.Close
end

end PsCloseThinScope

section PsLowScope

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveS1BaseCountLowerPremise/UpperWeights.lean
(c6a5a42cd0b842eec733443a0beacaa839792dba) and
Pascadi2025TriplyWellFactorable5over8/Sieve024.lean
(yiffyi, 2c186563df257c6465cdc194c067fee8eccb94c5).
The shifted divisor sum here uses the positive residue 2*k and both
endpoints of the interval. The initial main term is bounded in absolute
value, including for signed weights.
-/
noncomputable section
open Finset Filter WangSieve Dyadic2k.RI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace PS
namespace Low

private def delta (k X q : ℕ) : ℝ :=
  (∑ n ∈ range (X+1) with n % q = (2*k) % q, vonMangoldt n) - (X:ℝ) / q.totient

private def diff (k N q : ℕ) : ℝ :=
  if (2*k).Coprime q ∧ 2 ≤ cut N ∧ cut N ≤ N then delta k N q - delta k (cut N) q else 0

private theorem uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N q : ℕ, 2 ≤ N → 0 < q → q ≤ N → Odd q → 1 ≤ Real.log N →
      |diff k N q| ≤ C * Real.sqrt N * (Real.log N)^2 := by
  obtain ⟨C,hC,hgrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨18*C,by positivity,?_⟩
  intro N q hN hq hqN _ _
  unfold diff
  split
  case isFalse =>
    rw [abs_zero]
    positivity
  rename_i hd
  obtain ⟨hu,hcut,hcut'⟩ := hd
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqN' : (q:ℝ) ≤ N := by exact_mod_cast hqN
  have hrow (X : ℕ) (hX : 2 ≤ X) (hXN : X ≤ N) :
      |delta k X q| ≤ C * Real.sqrt N * (3 * Real.log N)^2 := by
    have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
    have hXN' : (X:ℝ) ≤ N := by exact_mod_cast hXN
    have hl : Real.log (2 * (q:ℝ) * X) ≤ 3 * Real.log N := by
      rw [← show Real.log ((N:ℝ)^3) = 3 * Real.log N by rw [Real.log_pow]; norm_num]
      apply Real.log_le_log (by positivity)
      calc
        _ ≤ (N:ℝ)*N*N := by gcongr
        _ = _ := by ring
    have hl₀ : 0 ≤ Real.log (2 * (q:ℝ) * X) := Real.log_nonneg (by nlinarith)
    exact (hgrh q (2*k) X hq hu hX).trans (by gcongr)
  refine (abs_sub _ _).trans ((add_le_add (hrow N hN le_rfl)
    (hrow (cut N) hcut hcut')).trans_eq ?_)
  ring

private theorem expand_divisors {k n B : ℕ} {w : ArithmeticFunction ℝ}
    (hs : Supported B w) (hn : 2*k < n) :
    divisorSum w (n-2*k) = ∑ q ∈ oddModuli B with n % q = (2*k) % q, w q := by
  have hiff (q : ℕ) : q ∣ n-2*k ↔ n % q = (2*k) % q :=
    (Nat.modEq_iff_dvd' hn.le).symm.trans Nat.ModEq.comm
  apply sum_congr_of_eq_on_inter
  · intro q hq hnot
    apply hs q
    rintro ⟨ho,hb⟩
    exact hnot (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq,hb⟩,ho⟩,
      (hiff q).mp (Nat.dvd_of_mem_divisors hq)⟩)
  · intro q hq hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr
      ⟨(hiff q).mpr (mem_filter.mp hq).2, (Nat.sub_pos_of_lt hn).ne'⟩))
  · exact fun _ _ _ => rfl

private theorem expand {k N B : ℕ} {w : ArithmeticFunction ℝ}
    (hk : 1 ≤ k) (hl : 2*k ≤ cut N) (hu : cut N ≤ N) (hN : Special k N)
    (hs : Supported B w) (hc : ∀ q, w q ≠ 0 → N.Coprime q) :
    weighted k N w = ((N:ℝ) - cut N) * oddTotientMass B w +
      ∑ q ∈ oddModuli B, w q * diff k N q := by
  have hd : 2*k ∣ N := by obtain ⟨l,_,hl'⟩ := hN; exact ⟨l,hl'⟩
  have hI : dom N = Ico (cut N + 1) (N + 1) := by
    ext n
    simp only [dom,mem_Ioc,mem_Ico]
    omega
  calc
    _ = ∑ n ∈ dom N, ∑ q ∈ oddModuli B,
        w q * (if n % q = (2*k) % q then vonMangoldt n else 0) := by
      refine sum_congr rfl fun n hn => ?_
      rw [expand_divisors hs (hl.trans_lt (mem_Ioc.mp hn).1),mul_comm,sum_filter,sum_mul]
      refine sum_congr rfl fun q _ => ?_
      split <;> simp
    _ = _ := by
      rw [sum_comm,oddTotientMass,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq : w q = 0
      · simp [hq]
      have hcop := Nat.Coprime.of_dvd_left hd (hc q hq)
      have h₂ : 2 ≤ cut N := by omega
      rw [← mul_sum,hI,sum_Ico_eq_sub _ (by omega),diff,ite_eq_left ⟨hcop,h₂,hu⟩]
      simp only [delta,sum_filter]
      ring

private theorem abs_mass {N B : ℕ} {w : ArithmeticFunction ℝ} (hN : 1 ≤ (N:ℝ))
    (hb : (B:ℝ) ≤ (N:ℝ)^(0.4998:ℝ))
    (hw : ∀ q, |w q| ≤ (q.divisors.card:ℝ)) :
    |oddTotientMass B w| ≤ (1 + Real.log N)^4 := by
  have hBN : B ≤ N := Nat.cast_le (α:=ℝ) |>.mp
    (hb.trans ((Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (0.4998:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  have hs : oddModuli B ⊆ Ioc 0 N := by
    intro q hq
    obtain ⟨hp,hq'⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Ioc.mpr ⟨hp,hq'.trans hBN⟩
  have ht := sum_fouvryTau_div_totient_le_real 2 hN
  rw [Nat.floor_natCast] at ht
  unfold oddTotientMass
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ ht)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine sum_le_sum fun q _ => ?_
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),fouvryTau_two]
  exact div_le_div_of_nonneg_right (hw q) (by positivity)

private theorem pay {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (cut N:ℝ) * (1 + Real.log N)^4 + (N:ℝ) / (Real.log N)^2 ≤ ε * base N := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (4/ε),
    ht.eventually (Goldbach.Dyadic2k.HighModulus.abl_eventually_logPower_mul_le_rpow
      6 (C:=16) (by norm_num) (η:=1/100000) (by norm_num)),eventually_gt_atTop 0]
    with N hl hε hp hN
  change 1 ≤ Real.log N at hl
  change 4/ε ≤ Real.log N at hε
  change 16 * Real.log N ^ 6 ≤ (N:ℝ)^(1/100000:ℝ) at hp
  have h₀ : 0 < (N:ℝ) := by exact_mod_cast hN
  have hL := zero_lt_one.trans_le hl
  have hc : (cut N:ℝ) * (1 + Real.log N)^4 ≤ (N:ℝ) / (Real.log N)^2 := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    have hv : (1 + Real.log N)^4 * Real.log N ^ 2 ≤ (N:ℝ)^(1/100000:ℝ) := calc
      _ ≤ (2 * Real.log N)^4 * Real.log N ^ 2 := by gcongr; linarith only [hl]
      _ = 16 * Real.log N ^ 6 := by ring
      _ ≤ _ := hp
    have hu : (cut N:ℝ) ≤ (N:ℝ)^(99999/100000:ℝ) := Nat.floor_le (by positivity)
    refine (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add h₀]
    norm_num
  have hm : 2 ≤ ε * sing N * Real.log N := by
    have h₁ := (div_le_iff₀ he).mp hε
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sing_half N) he.le) hL.le
    linarith only [h₁,h₂]
  refine (add_le_add_left hc _).trans ?_
  rw [← two_mul,base,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hL]
  calc
    _ = 2 * ((N:ℝ) * Real.log N) := by ring
    _ ≤ ε * sing N * Real.log N * ((N:ℝ) * Real.log N) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

end Low

theorem low (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ B : ℕ, (B:ℝ) ≤ (N:ℝ)^(0.4998:ℝ) →
    ∀ w : ArithmeticFunction ℝ, Supported B w → (∀ q, w q ≠ 0 → N.Coprime q) →
    (∀ q, |w q| ≤ (q.divisors.card:ℝ)) →
    weighted k N w ≤ (N:ℝ) * oddTotientMass B w + ε * WangSieve.base N := by
  filter_upwards [Low.pay he,
    (floor_power_tendsto (by norm_num : (0:ℝ) < 99999/100000)).eventually_ge_atTop (2*k),
    eventually_ge_atTop 1,
    DistributionSieve.Prime.distributionBelowHalf 2 1 (σ:=0.4998) (by norm_num)
      (Low.uniform k)] with N hpay hcut hn hd hN B hb w hs hc hw
  have hr : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu : cut N ≤ N := by
    have hl : (cut N:ℝ) ≤ (N:ℝ)^(99999/100000:ℝ) := Nat.floor_le (by positivity)
    exact Nat.cast_le.mp (hl.trans
      ((Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (99999/100000:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)))
  have hmain : -(cut N:ℝ) * oddTotientMass B w ≤ (cut N:ℝ) * (1 + Real.log N)^4 := by
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (Low.abs_mass hr hb hw)) (by positivity)
  have herr : (∑ q ∈ oddModuli B, w q * Low.diff k N q) ≤ (N:ℝ) / Real.log N ^ 2 := by
    refine le_trans ?_ (hd (oddModuli B) w ?_ ?_)
    · exact sum_le_sum fun q _ => (le_abs_self _).trans_eq (abs_mul _ _)
    · intro q hq
      obtain ⟨hq,ho⟩ := mem_filter.mp hq
      exact ⟨ho,(Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hb⟩
    · exact fun q _ => (hw q).trans_eq (pow_one _).symm
  rw [Low.expand hk hcut hu hN hs hc]
  linarith only [hpay,hmain,herr]

end PS
end

end PsLowScope

section PsCloseScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from WuClosePair.lean by Goldbach-Proofs contributors, tazocin,
179912877bbcea1146409ff2eb00f3fa9d2e7521. That file adapts Sieve,
Prefixes, Combination and ArithmeticSums in PortWangSieveS1BaseCountLowerPremise,
Goldbach-Proofs, revision c6a5a42cd0b842eec733443a0beacaa839792dba.
Here we subtract a fixed even shift from the prime-power variable.
Both marks together with the seed use level at most 0.49971.
-/
noncomputable section
namespace PS
open Finset Filter WangSieve Dyadic2k.RI
open WuChen (hits)
open WuChen.Close (marker pair_hits pair_mass_le pair_prime pair_coprime)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped Classical Topology

namespace Close

variable {k N : ℕ} {l u η e : ℝ} {w aL : ArithmeticFunction ℝ}

private def cell (k N : ℕ) (l u : ℝ) :=
  ∑ m ∈ dom N, vonMangoldt m * sieveSetIndicator (primeSet h N) (m-2*k) *
    (hits (band l u N) (m-2*k)*(hits (band l u N) (m-2*k)-1))

private def markLevel (N : ℕ) := ⌊(N:ℝ)^a⌋₊ * ⌊(N:ℝ)^a⌋₊

private theorem pair_support (hN : 1 ≤ N) (hu : u ≤ a) {r : ℕ} (hr : marker (band l u N) r ≠ 0) :
    r ∈ ((band l u N).prod id).divisors ∧ Odd r ∧ r ≤ markLevel N := by
  obtain ⟨hd,ho,_⟩ := marked_nonzero (fun _ h => band_info h) hr
  refine ⟨hd,ho,?_⟩
  obtain ⟨s,hs,rfl⟩ := marked_support hr
  obtain ⟨hq,hc⟩ := mem_badSets.mp hs
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hi : ∀ v ∈ ({p,q} : Finset ℕ), v ≤ ⌊(N:ℝ)^a⌋₊ := by
    intro v hv
    refine Nat.le_floor ((band_mem.mp (hq hv)).2.2.2.2.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hu
  rw [prod_insert (by simpa using hpq),prod_singleton]
  exact Nat.mul_le_mul (hi p (by simp)) (hi q (by simp))

private theorem pair_mass (hN : 1 ≤ N) (hu : u ≤ a) :
    oddTotientMass (markLevel N) (marker (band l u N)) =
      ∑ s ∈ badSets WuChen.Close.pairs 0 (band l u N), ∏ p ∈ s, phiWeight p := by
  have hp : ∀ p ∈ band l u N, p.Prime := fun _ hh => (band_info hh).1
  rw [oddMass_on_sets hp _ (fun _ h => pair_support hN hu h),badSets,sum_filter]
  refine sum_congr rfl fun s hs => ?_
  rw [marker,marked_prod hp (mem_powerset.mp hs)]
  split <;> simp

/-- In the truncated interval the shifted argument is positive. The marked
primes lie outside the support of the seed, so the divisor sums factor. -/
private theorem cell_bound (hcut : 2*k ≤ cut N) (hN : 1 ≤ N) (hη : η ≤ h) (hl : h ≤ l)
    (hs : SeedPair η e N aL w) :
    cell k N l u ≤ 2 * weighted k N (marker (band l u N)*w) := by
  have hp : ∀ p ∈ band l u N, p.Prime := fun _ hh => (band_info hh).1
  unfold cell weighted
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm' : m-2*k ≠ 0 := Nat.sub_ne_zero_of_lt (hcut.trans_lt (mem_Ioc.mp hm).1)
  have hx : sieveSetIndicator (primeSet h N) (m-2*k) ≤ divisorSum w (m-2*k) := by
    refine le_trans ?_ (hs.pointwise _ hm').2
    unfold sieveSetIndicator
    split
    · rename_i hh
      rw [ite_eq_left (fun p hp => hh p (primeSet_mono hN hη hp))]
    split <;> norm_num
  have hn : 0 ≤ divisorSum (marker (band l u N)) (m-2*k) := by
    rw [divisorSum,marker,sum_marked hp hm']
    positivity
  rw [pair_hits hp hm',divisorSum_convolution_of_coprime
    (f := marker (band l u N)) (g := w)
    (fun _ _ => coprime_of_disjoint_prime_support (WuChen.Close.disjoint hN (hη.trans hl))
      pair_prime hs.upper.prime) hm']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx vonMangoldt_nonneg)
    (by positivity : 0 ≤ 2 * divisorSum (marker (band l u N)) (m-2*k))).trans_eq (by ring)

private theorem mark_budget (hN : 1 ≤ N) :
    ((markLevel N * smallLevel N : ℕ):ℝ) ≤ (N:ℝ) ^ (0.4998:ℝ) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ := zero_lt_one.trans_le hn
  have ht := Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^a)
  have hs := Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))
  unfold markLevel smallLevel
  rw [Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (mul_le_mul ht ht (by positivity) (by positivity)) hs
    (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [a])

private theorem mark_supported (hN : 1 ≤ N) (hu : u ≤ a) :
    Supported (markLevel N) (marker (band l u N)) := by
  intro r hr
  exact Classical.byContradiction fun h => hr (pair_support hN hu h).2

private def rate (η : ℝ) := Real.exp 1 * (|densityLimit η|+1)

private theorem rate_pos (η : ℝ) : 0 < rate η := by unfold rate; positivity

private theorem seed_density (hN : 1 < N) (hs : SeedPair η 1 N aL w)
    (hd : densityRatio η N ≤ densityLimit η + 1) :
    (N:ℝ) * oddTotientMass (smallLevel N) w ≤ rate η * base N := by
  have hb := base_pos universal_half hN
  refine (mul_le_mul_of_nonneg_left hs.massU (Nat.cast_nonneg N)).trans ?_
  calc
    _ = (Real.exp 1*densityRatio η N)*base N := by
      rw [mul_assoc (Real.exp 1),densityRatio_eq hN]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hd.trans (add_le_add (le_abs_self _) le_rfl)) (Real.exp_pos 1).le) hb.le

private theorem pair_density (hN : 1 < N) (hl : η ≤ l)
    (hu : u ≤ a) (hs : SeedPair η 1 N aL w) (hd : densityRatio η N ≤ densityLimit η + 1) :
    (N:ℝ) * oddTotientMass (markLevel N * smallLevel N) (marker (band l u N)*w) ≤
      rate η * (∑ p ∈ band l u N, phiWeight p)^2 * base N := by
  have hg (p) (hp : p ∈ band l u N) : 0 ≤ phiWeight p :=
    (phiWeight_bounds (band_gt hp).2).1
  have hn : 0 ≤ ∑ s ∈ badSets WuChen.Close.pairs 0 (band l u N), ∏ p ∈ s, phiWeight p :=
    sum_nonneg fun _ hs => prod_nonneg fun p hp => hg _ ((mem_badSets.mp hs).1 hp)
  have hb := base_pos universal_half hN
  rw [oddTotientMass_convolution (le_refl (markLevel N * smallLevel N)) (mark_supported hN.le hu)
    hs.upper.support (fun _ _ => coprime_of_disjoint_prime_support (WuChen.Close.disjoint hN.le hl)
      pair_prime hs.upper.prime),pair_mass hN.le hu,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (seed_density hN hs hd) hn).trans
    ((mul_le_mul_of_nonneg_right (pair_mass_le hg) (mul_nonneg (rate_pos η).le hb.le)).trans_eq
      (by ring))

private theorem pair_size (hs : Seed η N w) (r : ℕ) :
    |(marker (band l u N)*w) r| ≤ (r.divisors.card:ℝ)^1 := by
  refine convolution_abs_le_divisors_pow (J := 0) (K := 0) ?_ ?_ r
  · intro d
    rw [pow_zero]
    exact marked_bounded (fun _ hh => band_info hh) d
  · intro d
    rw [pow_zero]
    exact hs.bounded d

/-- The same seed and main-term constant apply to all mesh intervals. -/
private theorem uniform_cell (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Special k N →
      ∀ l u : ℝ, h ≤ l → u ≤ a →
        cell k N l u ≤ (C*(∑ p ∈ band l u N, phiWeight p)^2 + δ)*base N := by
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair (by norm_num : (0:ℝ) < 1)
  have hh : η ≤ h := by unfold h; linarith
  have hu : η ≤ 1 := by linarith
  refine ⟨2*rate η,mul_pos (by norm_num) (rate_pos η),?_⟩
  intro δ hδ
  filter_upwards [hseed,densityRatio_bounds hη hu (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop 1,
    (floor_power_tendsto (by norm_num : (0:ℝ) < 99999/100000)).eventually_ge_atTop (2*k),
    low k hk (half_pos hδ)] with N hs hd hn hcut hlow hspecial l u hl' hu'
  obtain ⟨aL,w,hpair⟩ := hs
  have hm := pair_density hn (hh.trans hl') hu' hpair hd.2
  let W := marker (band l u N)*w
  have hsupp : Supported (markLevel N * smallLevel N) W :=
    oddSupport_convolution le_rfl (mark_supported hn.le hu') hpair.upper.support
  have herr := hlow hspecial _ (mark_budget hn.le) W hsupp (fun _ ht => pair_coprime hpair.upper ht)
    (fun r => by simpa only [pow_one] using pair_size (l := l) (u := u) hpair.upper r)
  refine (cell_bound hcut hn.le hh hl' hpair).trans ?_
  exact (mul_le_mul_of_nonneg_left (herr.trans (add_le_add_left hm _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

open WuChen.Mesh

private theorem split (k n N : ℕ) :
    closePairs k n N = ∑ i ∈ cells n h a, cell k N (bot n i) (top n i) := by
  unfold closePairs cell
  simp_rw [mul_sum]
  rw [sum_comm]

private theorem size (n : ℕ) : ((cells n h a).card:ℝ)*step n ≤ 1 := by
  have hsub : cells n h a ⊆ Icc 1 (WuChen.Mesh.scale n) := filter_subset _ _
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hn : (cells n h a).card ≤ WuChen.Mesh.scale n := by omega
  exact ((top_strict n).monotone hn).trans_eq (top_scale n)

private theorem harmonics (n : ℕ) (hEdge : Edge n h) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ cells n h a,
      (∑ p ∈ band (bot n i) (top n i) N, phiWeight p) ≤ 2 * step n / h := by
  refine (eventually_all_finset _).mpr ?_
  intro i hi
  have hpos : 0 < h := by norm_num [h]
  have hb := bot_ge hEdge hi
  have ht := (mem_cells.mp hi).2.2.2
  have h₀ := hpos.trans_le hb
  have hw : wt n i < 2*step n/h := by
    refine (wt_le h₀).trans_lt ?_
    refine (div_le_div_of_nonneg_left (step_pos n).le hpos hb).trans_lt ?_
    exact div_lt_div_of_pos_right (by linarith only [step_pos n]) hpos
  have hu : a ≤ 1 := by norm_num [a]
  exact (WuChen.Ideal.band_tendsto h₀ (bot_lt n i).le (ht.trans hu)).eventually_le_const hw

private theorem mesh_small {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C*(2*step n/h)^2 + ε/2*step n ≤ ε*step n := by
  have ht : Tendsto (fun n => 4*C*step n/h^2) atTop (𝓝 0) := by
    simpa using (step_zero.const_mul (4*C)).div_const (h^2)
  filter_upwards [ht.eventually_le_const (half_pos hε)] with n hn
  rw [show C*(2*step n/h)^2 = 4*C*step n/h^2*step n by ring]
  linarith only [mul_le_mul_of_nonneg_right hn (step_pos n).le]

private theorem aggregate {k n N : ℕ} {ε : ℝ} (hN : 1 < N) (hε : 0 < ε)
    (hc : ∀ i ∈ cells n h a, cell k N (bot n i) (top n i) ≤ ε*step n*base N) :
    closePairs k n N ≤ ε * base N := by
  have hb := base_pos universal_half hN
  rw [split]
  refine (sum_le_sum hc).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (mul_pos hε hb).le (size n))
  ring

end Close

/-- First fix the mesh so its total quadratic mass is small, then take N
large enough for each of the finitely many prime sum estimates. -/
theorem close_small (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, Special k N →
      closePairs k (ix n) N ≤ ε * WangSieve.base N := by
  obtain ⟨C,hC,hcell⟩ := Close.uniform_cell k hk
  filter_upwards [ix_tendsto.eventually (Close.mesh_small (C := C) he)] with n hn
  have hs := WuChen.Mesh.step_pos (ix n)
  filter_upwards [Close.harmonics (ix n) (edge_h n),
    hcell (ε/2*WuChen.Mesh.step (ix n)) (by positivity),
    eventually_gt_atTop 1] with N ht hu hN hSpecial
  apply Close.aggregate hN he
  intro i hi
  have hx := WuChen.Mesh.bot_ge (edge_h n) hi
  have hy := (WuChen.Mesh.mem_cells.mp hi).2.2.2
  have hm := hu hSpecial _ _ hx hy
  have h0 : 0 ≤ ∑ p ∈ band (WuChen.Mesh.bot (ix n) i) (WuChen.Mesh.top (ix n) i) N, phiWeight p :=
    sum_nonneg fun _ hp => (phiWeight_bounds (band_gt hp).2).1
  have hb := pow_le_pow_left₀ h0 (ht i hi) 2
  exact hm.trans (mul_le_mul_of_nonneg_right
    ((add_le_add (mul_le_mul_of_nonneg_left hb hC.le) le_rfl).trans hn)
    (base_pos universal_half hN).le)

end PS
end

end PsCloseScope
