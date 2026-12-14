import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Packing

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K00. -/

namespace PrimeAP

def wheel (q : ℕ) := CutSound.LogShort.wheel * q

theorem base_dvd_wheel (q : ℕ) : CutSound.LogShort.wheel ∣ wheel q :=
  dvd_mul_right _ _

theorem modulus_dvd_wheel (q : ℕ) : q ∣ wheel q :=
  dvd_mul_left _ _

namespace Rank
open Finset CutSound.Density

abbrev numerator := CutSound.Rank.numerator
def denominator (q : ℕ) := 304250263527210 * (if q ∣ CutSound.LogShort.wheel then q.totient else q)
noncomputable def rho (q : ℕ) : ℝ := (numerator : ℝ)/denominator q
noncomputable def endpointError (q e : ℕ) : ℝ := (e : ℝ)/denominator q
def checked (q e : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (denominator q * f a 1000000000 ≤ numerator * 1000000000 + e ∧
      numerator * 1000000000 ≤ denominator q * f a 1000000000 + e)
theorem endpoint_of_rank {q w e : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : CutSound.Rank.RankCorrect q w f) (hw : w ∣ (wheel q)) (hW : (wheel q) ∣ w^5)
    (hd : 0 < denominator q) (ok : checked q e f = true) :
    CutSound.SharpLong.AtEndpoint q (wheel q) (rho q) 1000000000 (endpointError q e) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime (wheel q) ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right 5).coprime_dvd_right hW⟩
  have rank : count q (wheel q) a 1000000000 = f a 1000000000 := by
    have eqn : points q (wheel q) a 1000000000 = points q w a 1000000000 := by
      ext n
      simp only [points,mem_filter,hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (denominator q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator*1000000000 + (e : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ)*1000000000 ≤ (denominator q : ℝ)*(f a 1000000000 : ℝ) + (e : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < denominator q := by exact_mod_cast hd
  rw [rank,abs_le]
  unfold rho endpointError
  constructor <;> field_simp <;> linarith only [l,u]
end Rank

noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius
namespace Long
open CutSound.WheelCertificate
open CutSound.Long (mainTerm mults)

def divs (q B x : ℕ) := (Icc 1 (x/B)).filter (fun d => d.Coprime (wheel q))
def nonzeroDivs (q B x : ℕ) := (divs q B x).filter fun d => μ d ≠ 0

theorem coprime_mod {q n a : ℕ} (hc : a.Coprime q) (he : Nat.mod n q = a) : n.Coprime q := by
  show Nat.gcd n q = 1
  rw [Nat.gcd_comm, Nat.gcd_rec q n, show n % q = a from he]
  exact hc

theorem sum_eq {q a : ℕ} (hc : a.Coprime q) (B x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = a), long B n) =
      ∑ d ∈ divs q B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d*m : ℕ) := by
  rw [CutSound.Long.sum_eq q B a x hB]
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨h,hc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨h, hc.coprime_dvd_right (base_dvd_wheel q)⟩
  · intro d hd hn
    rw [show mults q B x d a = ∅ from ?_, sum_empty, mul_zero]
    apply eq_empty_of_forall_notMem
    intro m hm
    have hdq := (Nat.coprime_mul_iff_left.mp (coprime_mod hc (mem_filter.mp hm).2.2)).1
    have hl := mem_filter.mp hd
    exact hn (mem_filter.mpr ⟨hl.1, Nat.coprime_mul_iff_right.mpr ⟨hl.2,hdq⟩⟩)

end Long
end

def LongCert (q D : ℕ) : Prop :=
  q.Prime ∧ ∃ E E₀ : ℝ, 140 ≤ E ∧ 0 ≤ E₀ ∧ 21*E + 20*E₀ ≤ 20*(D:ℝ) ∧
    CutSound.Density.ErrorBound q (wheel q) (Rank.rho q) E ∧
    CutSound.SharpLong.AtEndpoint q (wheel q) (Rank.rho q) CutSound.Node.cap E₀

end PrimeAP
end

section
/-!
We average the logarithmic remainder in the Abel estimate over the allowed divisors.
For Y = x / cap in 500..11000, count the divisors from 1 to Y coprime to the
base wheel of wanyank, Task6e0f1bf5168b5b9e6f14218d, K00 (Apache-2.0).
A subset of primes provides a lower bound for the number of survivors
after excluding one modulus and the zeros of the Möbius function.

The three integer registers track the count, the sum of the integer parts
of 16 times the binary logarithm, and the number of selected primes.
Eight binary decisions suffice for every logarithm in this range.
-/

noncomputable section
namespace PrimeAP.LogMass
open Finset

private def bump (m k r : ℕ) := if 2^(k+r) ≤ m then k+r else k

private def bits (d : ℕ) :=
  if d ≤ 11001 then
    let m := d^16
    let k := bump m 0 128
    let k := bump m k 64
    let k := bump m k 32
    let k := bump m k 16
    let k := bump m k 8
    let k := bump m k 4
    let k := bump m k 2
    bump m k 1
  else (d^16).log2

private theorem bump_ok {m k : ℕ} (hm : m ≠ 0) (r : ℕ)
    (h : k ≤ m.log2 ∧ m.log2 < k+r+r) :
    bump m k r ≤ m.log2 ∧ m.log2 < bump m k r + r := by
  unfold bump
  simp only [← Nat.le_log2 hm]
  split <;> omega

private theorem bits_eq {d : ℕ} (hd : 0 < d) : bits d = (d^16).log2 := by
  unfold bits
  split
  · rename_i hb
    have hm : d^16 ≠ 0 := pow_ne_zero 16 hd.ne'
    have ht : (d^16).log2 < 256 := (Nat.log2_lt hm).2
      (lt_of_le_of_lt (Nat.pow_le_pow_left hb 16) (by decide +kernel))
    have h7 := bump_ok (k:=0) hm 128 ⟨Nat.zero_le _, ht⟩
    have h6 := bump_ok hm 64 h7
    have h5 := bump_ok hm 32 h6
    have h4 := bump_ok hm 16 h5
    have h3 := bump_ok hm 8 h4
    have h2 := bump_ok hm 4 h3
    have h1 := bump_ok hm 2 h2
    have h0 := bump_ok hm 1 h1
    exact le_antisymm h0.1 (Nat.le_of_lt_succ h0.2)
  · rfl

private def floor2 (n : ℕ) : ℕ :=
  if 8797 ≤ n then 43 else if 4399 ≤ n then 42 else if 2200 ≤ n then 41
  else if 1100 ≤ n then 40 else if 550 ≤ n then 39 else 38

/- Clear denominators after factoring out log 2 from both logarithmic bounds.
   Its lower estimate 693/1000 suffices for the extra linear term. -/
private def gate (n c b p : ℕ) : Bool :=
  n < 500 || 2695 * ((bits (n+1) + 1) * c) + 1520 * (n+1) ≤
    2695 * b + 2156 * floor2 n * (p-1)

private abbrev good (d : ℕ) : Prop :=
  1 < d ∧ d.Coprime (Nat.factorial (if d ≤ 105 then 41 else 105))

private def loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, n, c, b, p =>
    let d := n+1
    if d.Coprime CutSound.LogShort.wheel then
      let p' := if good d then p+1 else p
      gate d (c+1) (b+bits d) p' && loop k d (c+1) (b+bits d) p'
    else gate d c b p && loop k d c b p

private def candidates (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun d => d.Coprime CutSound.LogShort.wheel)

private def selected (n : ℕ) : Finset ℕ := (candidates n).filter good

private theorem good_prime {d : ℕ} (hd : d ≤ 11000) (h : good d) : d.Prime := by
  by_contra hnp
  have hd' := h.1
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < d) hnp
  have hsmall : d.minFac ≤ if d ≤ 105 then 41 else 105 := by
    split <;> by_contra! hm <;> nlinarith
  have hfac := Nat.dvd_factorial (Nat.minFac_pos d) hsmall
  exact (Nat.minFac_prime (by omega : d ≠ 1)).coprime_iff_not_dvd.mp
    (h.2.coprime_dvd_left (Nat.minFac_dvd d)) hfac

private theorem next_set (n : ℕ) :
    candidates (n+1) = if (n+1).Coprime CutSound.LogShort.wheel
      then insert (n+1) (candidates n) else candidates n := by
  split <;> rename_i h
  · ext d
    by_cases hd : d = n+1
    · subst d; simpa [candidates] using h
    · simp only [candidates, mem_insert, mem_filter, mem_Icc, hd, false_or]
      exact and_congr_left fun _ => by omega
  · ext d
    by_cases hd : d = n+1
    · subst d; simp [candidates, h]
    · simp only [candidates, mem_filter, mem_Icc]
      exact and_congr_left fun _ => by omega

private def testAt (n : ℕ) :=
  gate n (candidates n).card ((candidates n).sum bits) (selected n).card

private def fromAt (k n : ℕ) :=
  loop k n (candidates n).card ((candidates n).sum bits) (selected n).card

private theorem step {k n : ℕ} :
    fromAt (k+1) n = (testAt (n+1) && fromAt k (n+1)) := by
  have hn : n+1 ∉ candidates n := by simp [candidates]
  have hf : n+1 ∉ (candidates n).filter good := fun h => hn (mem_filter.mp h).1
  unfold fromAt testAt selected
  rw [loop, next_set n]
  by_cases hc : (n+1).Coprime CutSound.LogShort.wheel
  · simp only [ite_eq_left hc, card_insert_of_notMem hn, sum_insert hn,
        filter_insert, add_comm (bits _)]
    by_cases hg : good (n+1)
    · simp only [ite_eq_left hg, card_insert_of_notMem hf]
    · simp only [ite_eq_right hg]
  · simp only [hc, ite_false]

private theorem loop_sound {k n : ℕ} (h : fromAt k n = true) :
    ∀ y : ℕ, n < y → y ≤ n+k → testAt y = true := by
  induction k generalizing n with
  | zero => intro y hy hu; omega
  | succ k ih =>
    rw [step, Bool.and_eq_true] at h
    intro y hy hu
    by_cases e : y = n+1
    · exact e.symm ▸ h.1
    · exact ih h.2 y (by omega) (by omega)

open PrimeAP.Long
open CutSound.Node (cap)
open scoped ArithmeticFunction.Moebius

private theorem card_bound {q x : ℕ} (hq : q.Prime) (hu : x/cap ≤ 11000) :
    (selected (x/cap)).card - 1 ≤ (nonzeroDivs q cap x).card := by
  let s := selected (x/cap)
  have hs : s.erase q ⊆ nonzeroDivs q cap x := by
    intro d hd
    obtain ⟨hne,hs⟩ := mem_erase.mp hd
    obtain ⟨hc,hg⟩ := mem_filter.mp hs
    obtain ⟨hi,hw⟩ := mem_filter.mp hc
    have hp := good_prime ((mem_Icc.mp hi).2.trans hu) hg
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi, Nat.coprime_mul_iff_right.mpr
      ⟨hw, (Nat.coprime_primes hp hq).mpr hne⟩⟩, ?_⟩
    rw [ArithmeticFunction.moebius_apply_prime hp]
    norm_num
  refine le_trans ?_ (card_le_card hs)
  change s.card - 1 ≤ (s.erase q).card
  by_cases e : q ∈ s
  · exact (card_erase_of_mem e).ge
  · rw [erase_eq_of_notMem e]
    omega

private theorem checked : loop 11000 0 0 0 0 = true := by decide +kernel

private theorem numeric
    {q x : ℕ} (hq : q.Prime) (hl : 500 ≤ x/cap) (hu : x/cap ≤ 11000) :
    2695 * (((bits (x/cap+1):ℝ) + 1) * (candidates (x/cap)).card) +
      1520 * (((x/cap:ℕ):ℝ) + 1) ≤
      2695 * ((candidates (x/cap)).sum bits : ℕ) +
        2156 * (floor2 (x/cap):ℝ) * ((nonzeroDivs q cap x).card:ℝ) := by
  have h : fromAt 11000 0 = true := by
    have he : candidates 0 = ∅ := by ext d; simp [candidates]
    simpa only [fromAt, selected, he, filter_empty, card_empty, sum_empty] using checked
  have hc := loop_sound h (x/cap) (by omega) (by omega)
  unfold testAt gate at hc
  simp only [Bool.or_eq_true_iff, decide_eq_true_eq] at hc
  have hg := (hc.resolve_left (not_lt.mpr hl)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (2156 * floor2 (x/cap)) (card_bound hq hu)) _)
  exact_mod_cast hg

private theorem bit_lower {d : ℕ} (hd : 0 < d) :
    (bits d : ℝ)*Real.log 2 ≤ 16*Real.log d := by
  have h : (2 : ℝ)^bits d ≤ (d:ℝ)^16 := by
    rw [bits_eq hd, Nat.log2_eq_log_two]
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 16 hd.ne')
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

private theorem bit_upper {d : ℕ} (hd : 0 < d) :
    16*Real.log d ≤ ((bits d : ℝ)+1)*Real.log 2 := by
  have h : (d:ℝ)^16 < (2:ℝ)^(bits d+1) := by
    rw [bits_eq hd, Nat.log2_eq_log_two]
    exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) (d^16)
  have hlog := Real.log_le_log (by positivity) h.le
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

private theorem log_large {x : ℕ} (hx : 500*10^9 ≤ x) :
    (floor2 (x/cap):ℝ) * Real.log 2 ≤ Real.log x := by
  have h : 2^floor2 (x/cap) ≤ x := by
    unfold floor2 cap
    split_ifs <;> omega
  have hpow : (2:ℝ)^floor2 (x/cap) ≤ x := by exact_mod_cast h
  have l := Real.log_le_log (by positivity) hpow
  rwa [Real.log_pow] at l

private theorem log_upper {x d : ℕ} (hx : 0 < x) (hd : 0 < d) :
    Real.log (((x:ℝ)/d)/cap) ≤
    (((bits (x/cap+1):ℝ) + 1) - (bits d:ℝ)) * Real.log 2 / 16 := by
  have hcap : (0:ℝ) < cap := by norm_num [cap]
  have hdiv : (x:ℝ)/cap < ((x/cap+1:ℕ):ℝ) := by
    apply (div_lt_iff₀ hcap).2
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < cap)).1 (Nat.lt_succ_self (x/cap))
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlog := Real.log_le_log (div_pos hx' hcap) hdiv.le
  rw [div_right_comm, Real.log_div (div_pos hx' hcap).ne' hd'.ne']
  linarith only [hlog, bit_lower hd, bit_upper (Nat.succ_pos (x/cap))]

private theorem log_positive {x d : ℕ} (hd : d ∈ candidates (x/cap)) :
    0 ≤ Real.log (((x:ℝ)/d)/cap) := by
  have hcap : (0:ℝ) < cap := by norm_num [cap]
  obtain ⟨dp,hdc⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have hdp : (0:ℝ) < d := by exact_mod_cast dp
  apply Real.log_nonneg
  rw [div_right_comm, le_div_iff₀ hdp, one_mul, le_div_iff₀ hcap]
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < cap)).mp hdc

theorem bound_strong {q x : ℕ}
    (hq : q.Prime) (hx : 500*10^9 ≤ x) (hu : x ≤ 11000000000000) :
    (∑ d ∈ nonzeroDivs q cap x, Real.log (((x:ℝ)/d)/cap)) + (x:ℝ) * 171 / (7000*10^9) ≤
      ((nonzeroDivs q cap x).card : ℝ) * Real.log x / 20 := by
  have hs : nonzeroDivs q cap x ⊆ candidates (x/cap) := by
    intro d hd
    obtain ⟨hi,hc⟩ := mem_filter.mp (mem_filter.mp hd).1
    exact mem_filter.mpr ⟨hi, hc.coprime_dvd_right (base_dvd_wheel q)⟩
  rw [← le_sub_iff_add_le]
  calc
    _ ≤ ∑ d ∈ candidates (x/cap), Real.log (((x:ℝ)/d)/cap) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ hd _ => log_positive hd
    _ ≤ ∑ d ∈ candidates (x/cap),
        (((bits (x/cap+1):ℝ) + 1) - (bits d:ℝ)) * Real.log 2 / 16 := by
      exact sum_le_sum fun d hd => log_upper (by omega) (mem_Icc.mp (mem_filter.mp hd).1).1
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Finset.sum_mul, sum_sub_distrib, sum_const,
        nsmul_eq_mul, ← Nat.cast_sum]
      have hi := numeric (x:=x) hq (by unfold cap; omega) (by unfold cap; omega)
      have nz : 0 ≤ ((nonzeroDivs q cap x).card:ℝ) := Nat.cast_nonneg _
      have hl : 693/1000 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hy : 0 ≤ ((x/cap:ℕ):ℝ) + 1 := by positivity
      have hb : (x:ℝ) ≤ (((x/cap:ℕ):ℝ)+1)*10^9 := by
        exact_mod_cast (by unfold cap; omega : x ≤ (x/cap+1)*10^9)
      linarith only [mul_le_mul_of_nonneg_right hi hp, hb,
        mul_le_mul_of_nonneg_left hl hy, mul_le_mul_of_nonneg_left (log_large hx) nz]

theorem bound {q x : ℕ}
    (hq : q.Prime) (hx : 500*10^9 ≤ x) (hu : x ≤ 11000000000000) :
    ∑ d ∈ nonzeroDivs q cap x, Real.log (((x:ℝ)/d)/cap) ≤
      ((nonzeroDivs q cap x).card : ℝ) * Real.log x / 20 := by
  exact le_trans (le_add_of_nonneg_right (by positivity)) (bound_strong hq hx hu)

end PrimeAP.LogMass
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K00, K04 and K05.
For a unit class, both factors in the long sum are coprime to the modulus.
This permits the additional modulus factor in the sieve for the long sum. -/

noncomputable section
namespace PrimeAP

theorem LongCert.mono {q D D' : ℕ} (h : LongCert q D) (hd : D ≤ D') : LongCert q D' := by
  obtain ⟨hp, E, E₀, hE, he, hD, den, ep⟩ := h
  exact ⟨hp, E, E₀, hE, he, hD.trans (by gcongr), den, ep⟩

open Finset
open scoped ArithmeticFunction.Moebius

def margin (x : ℕ) : ℝ := (x:ℝ)*171/(50*10^9)

namespace SharpLong
open CutSound.WheelCertificate CutSound.Density
open CutSound.Long (mainTerm mults)
open CutSound.SharpLong (AtEndpoint inverse indicator count_indicator)
open CutSound.Node (cap)
open CutSound (mod_of_lt)
open PrimeAP.Long

theorem weight_opt {q w a : ℕ} {ρ E b u L E₀ : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (he : 0 ≤ E₀)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊,(L+Real.log k)*indicator q w a k) -
        ρ*(u*(L+Real.log u-1)-b*(L+Real.log b-1))| ≤ (E+E₀)*(L+Real.log u) + E*Real.log (u/b) := by
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L+Real.log u := by linarith only [hmu,hL]
  have h := CutSound.LogAbel.weighted (indicator q w a) hb hu lu (ρ:=ρ) (E:=E) (fun t ht => by
    rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw] at h
  obtain ⟨el,er⟩ := abs_le.mp h
  obtain ⟨bl,br⟩ := abs_le.mp (ep a ha hc)
  have budget : E*(L+Real.log u+Real.log (u/b))+E₀*(L+Real.log b) ≤ (E+E₀)*(L+Real.log u) + E*Real.log (u/b) := by
    nlinarith only [mul_le_mul_of_nonneg_left hmu he]
  exact abs_le.mpr ⟨by linarith only [el,mul_le_mul_of_nonneg_left br hL,budget],
    by linarith only [er,mul_le_mul_of_nonneg_left bl hL,budget]⟩

theorem row_opt {q B x d a : ℕ} {ρ E E₀ : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q (wheel q) ρ E) (hB : 0 < B)
    (ep : AtEndpoint q (wheel q) ρ B E₀) (he : 0 ≤ E₀)
    (hd : d ∈ divs q B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - ρ*mainTerm B x d| ≤
      (E+E₀)*Real.log x + E*Real.log (((x:ℝ)/d)/B) := by
  obtain ⟨hI,hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp,hdX⟩ := mem_Icc.mp hI
  have dp : (0:ℝ) < d := by exact_mod_cast hdp
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have bound : (B:ℝ) ≤ (x:ℝ)/d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B*d ≤ x)
  have dc := Nat.Coprime.of_dvd_right (modulus_dvd_wheel q) hcW
  obtain ⟨r,hr,hmod⟩ := inverse q d hq dc ⟨a,ha⟩ hc
  have congruence (m : ℕ) : (Nat.mod (d*m) q) = a ↔ (Nat.mod m q) = r.val := by
    have h : (d*m ≡ d*r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm,fun h => h.mul_left d⟩
    change (Nat.mod (d*m) q) = (Nat.mod (d*r.val) q) ↔ (Nat.mod m q) = (Nat.mod r.val q) at h
    simpa only [hmod,mod_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hw : 1 < wheel q := lt_of_lt_of_le (by decide : 1 < CutSound.LogShort.wheel)
    (Nat.le_of_dvd (Nat.mul_pos (by decide) hq) (base_dvd_wheel q))
  have h := weight_opt hw r.isLt hr den ep he bp bound (add_nonneg logd logB)
  have hx : (0:ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d:ℝ)+Real.log ((x:ℝ)/d) = Real.log (x:ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x:ℝ)/d⌋₊ = x/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [Nat.floor_natCast,floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z-ρ*mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul,Real.log_mul dp.ne' mp.ne']
  by_cases hres : Nat.mod m q = r.val
  · have hmq := coprime_mod hr hres
    have hw : m.Coprime (wheel q) ↔ m.Coprime CutSound.LogShort.wheel :=
      Nat.coprime_mul_iff_right.trans (and_iff_left hmq)
    simp [indicator, congruence m, hres, hw]
  · simp [indicator, congruence m, hres]

theorem total_opt {q x a : ℕ} {ρ E E₀ D : ℝ} (hq : q.Prime)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q (wheel q) ρ E)
    (hx : 500*10^9 ≤ x) (hE : 140 ≤ E) (ep : AtEndpoint q (wheel q) ρ cap E₀) (he : 0 ≤ E₀)
    (hD : 21*E+20*E₀ ≤ 20*D) (hu : x ≤ 11000000000000) :
    |(∑ n ∈ (range (x+1)).filter (fun n => (Nat.mod n q) = a), long cap n) -
      ρ * ∑ d ∈ divs q cap x, (μ d:ℝ) * mainTerm cap x d| ≤
      ((nonzeroDivs q cap x).card:ℝ) * (D*Real.log x) - margin x := by
  have hB : 0 < cap := by decide
  have hlogMass := LogMass.bound_strong hq hx hu
  rw [sum_eq hc cap x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ divs q cap x, |(μ d:ℝ) * (∑ m ∈ mults q cap x d a,Real.log (d*m:ℕ)) -
        ρ*((μ d:ℝ)*mainTerm cap x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs q cap x,
        (if μ d ≠ 0 then ((E+E₀)*Real.log x + E*Real.log (((x:ℝ)/d)/cap)) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row_opt hq.pos ha hc den hB ep he hd
        rw [ite_eq_left hz,show (μ d:ℝ) * (∑ m ∈ mults q cap x d a, Real.log (d*m:ℕ)) -
              ρ*((μ d:ℝ)*mainTerm cap x d) = (μ d:ℝ)*((∑ m ∈ mults q cap x d a,Real.log (d*m:ℕ)) -
                ρ*mainTerm cap x d) by ring, abs_mul]
        have one : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = ((nonzeroDivs q cap x).card:ℝ) * ((E+E₀)*Real.log x) +
        E * ∑ d ∈ nonzeroDivs q cap x, Real.log (((x:ℝ)/d)/cap) := by
      rw [← sum_filter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rfl
    _ ≤ _ := by
      have lpos : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
      have cpos : (0:ℝ) ≤ (nonzeroDivs q cap x).card := Nat.cast_nonneg _
      have hE₀ : 0 ≤ E := le_trans (by norm_num) hE
      unfold margin
      nlinarith only [mul_le_mul_of_nonneg_left hlogMass hE₀,
        mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg x : (0:ℝ) ≤ x),
        mul_le_mul_of_nonneg_right hD (mul_nonneg cpos lpos)]

end SharpLong

namespace Node
open CutSound.Boxes CutSound.Density CutSound.WheelCertificate CutSound.Refined
open CutSound.Long (mainTerm)
open CutSound.Node (cap F invBox logBox total shortBox one_le_log)
open CutSound (psi mod_of_lt)
open PrimeAP.Long

def center (q R B x J : ℕ) : Box :=
  let D := divs q B x
  let lx : Box := ⟨3*(J:ℤ) - 3*(R:ℤ), 3*(J:ℤ) + 1 - 3*(R:ℤ)⟩
  let lb := sub (logarithm (3*R) B) (point ((3*R : ℕ) : ℤ))
  sub (times x (posProd lx (invBox D)))
    (times ((B:ℤ)*F) (add (times (total D) lb) (logBox (3*R) D)))
def fac (q : ℕ) : ℕ := F * Rank.denominator q
def den (q R : ℕ) : ℕ := 840 * (3*R) * fac q
def box (q R M D c x J : ℕ) : Box :=
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let nz : ℤ := (nonzeroDivs q cap x).card
  let s := shortBox q R M c J
  let cc := center q R cap x J
  ⟨f*s.lo + 840*h*cc.lo - 840*f*nz*(D:ℤ)*(3*(J:ℤ)+1),
   f*s.hi + 840*h*cc.hi + 840*f*(nz*(D:ℤ)+13)*(3*(J:ℤ)+1)⟩
theorem regroup (q B x : ℕ) (bp : 0 < B) :
    ∑ d ∈ divs q B x, (μ d : ℝ) * mainTerm B x d =
      (x:ℝ)*(Real.log x-1)*(∑ d ∈ divs q B x, (μ d : ℝ)/d) -
      B*((∑ d ∈ divs q B x, (μ d : ℝ))*(Real.log B-1) +
        ∑ d ∈ divs q B x, (μ d : ℝ)*Real.log d) := by
  let D := divs q B x
  change ∑ d ∈ D, _ = _
  calc
    _ = ∑ d ∈ D, ((x:ℝ)*(Real.log x-1)*((μ d:ℝ)/d) -
        B*((μ d:ℝ)*(Real.log B-1)+(μ d:ℝ)*Real.log d)) := by
      apply sum_congr rfl
      intro d hd
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      rw [mainTerm,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr bp.ne')]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
theorem center_ok {q R B x J : ℕ} (hR : 0 < R) (bp : 0 < B) (xp : 4 ≤ x)
    (jl : (J : ℝ) ≤ (R : ℝ) * Real.log x) (jh : 3 * (R : ℝ) * Real.log x < 3 * (J : ℝ) + 1) :
    Contains (center q R B x J) ((F:ℝ) * (3 * (R:ℝ)) * ∑ d ∈ divs q B x, (μ d : ℝ) * mainTerm B x d) := by
  let D := divs q B x
  have positive (d : ℕ) (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have h3R : 0 < 3*R := by omega
  have invH : Contains (invBox D) ((F:ℝ)*∑ d ∈ D, (μ d : ℝ)/d) := by
    have z := sum_ok D (fun d hd => reciprocal_ok ((F:ℤ)*μ d) (positive d hd))
    rw [Finset.mul_sum]
    simpa only [invBox,Int.cast_mul,Int.cast_natCast,mul_div_assoc] using z
  have logH : Contains (logBox (3*R) D) (((3*R : ℕ):ℝ)*∑ d ∈ D, (μ d : ℝ)*Real.log d) := by
    have z := sum_ok D (fun d hd => times_ok (μ d) (log_ok h3R (positive d hd)))
    change Contains (logBox (3*R) D) _ at z
    rw [Finset.mul_sum]
    convert z using 1
    apply sum_congr rfl
    intro d _
    ring
  have lx : Contains (⟨3*(J:ℤ) - 3*(R:ℤ), 3*(J:ℤ) + 1 - 3*(R:ℤ)⟩ : Box)
      (3*(R:ℝ)*Real.log x - 3*(R:ℝ)) := by
    unfold Contains
    push_cast
    constructor <;> linarith
  have lb := sub_ok (log_ok h3R bp) (point_ok ((3*R : ℕ):ℤ))
  have ge := one_le_log xp
  have xx := mul_ok (h:=lx) (k:=invH) (by
    have hr : (0:ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith only [ge, hr])
  have z := sub_ok (times_ok (x:ℤ) xx)
    (times_ok ((B:ℤ)*F) (add_ok (times_ok (total D) lb) logH))
  change Contains (center q R B x J) _ at z
  rw [regroup q B x bp]
  convert z using 1
  unfold total D
  push_cast
  ring
theorem sharp_bounds {q x a : ℕ} {ρ E E₀ D : ℝ} (hq : q.Prime)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q (wheel q) ρ E)
    (hx : 500*10^9 ≤ x) (hE : 140 ≤ E) (ep : CutSound.SharpLong.AtEndpoint q (wheel q) ρ cap E₀) (he : 0 ≤ E₀)
    (hD : 21*E+20*E₀ ≤ 20*D) (hu : x ≤ 11000000000000) :
    (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod a q), short cap n) +
        ρ * (∑ d ∈ divs q cap x, (μ d:ℝ)*mainTerm cap x d) -
        ((nonzeroDivs q cap x).card:ℝ)*(D*Real.log x) ≤ psi q a x - margin x ∧
      psi q a x + margin x ≤ (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod a q), short cap n) +
        ρ * (∑ d ∈ divs q cap x, (μ d:ℝ)*mainTerm cap x d) +
        ((nonzeroDivs q cap x).card:ℝ)*(D*Real.log x) + 13*Real.log x := by
  have hm := full_mass_bounds cap q a x (by decide) (by omega)
    (hu.trans_lt (by decide)) (hu.trans_lt (by decide))
  have hmu := SharpLong.total_opt hq ha hc den hx hE ep he hD hu
  have heq : mass cap q a x =
      (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod a q), short cap n) +
      (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = a), long cap n) := by
    unfold mass
    rw [Finset.sum_add_distrib, mod_of_lt ha]
  change mass cap q a x ≤ psi q a x ∧ psi q a x ≤ mass cap q a x + 13 * Real.log x at hm
  rw [heq] at hm
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,le1],by linarith only [hm.2,le2]⟩
private theorem clear_den {f rd R₀ F₀ H ρ z d J L m S sl su cl cu v w : ℝ}
    (hR : 0 < R₀) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840*R₀*f) (rcenter : rd*ρ = 840*H*(F₀*R₀))
    (hlog : R₀*L ≤ J) (slo : sl ≤ (840*R₀)*S) (shi : (840*R₀)*S ≤ su)
    (clo : cl ≤ F₀*R₀*m) (chi : F₀*R₀*m ≤ cu)
    (vl : S + ρ*m - z*(d*L) ≤ v) (vu : w ≤ S + ρ*m + z*(d*L) + 13*L) :
    f*sl+840*H*cl-840*f*z*d*J ≤ rd*v ∧ rd*w ≤ f*su+840*H*cu+840*f*(z*d+13)*J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have sL := mul_le_mul_of_nonneg_left slo hf
  have sU := mul_le_mul_of_nonneg_left shi hf
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840*H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840*H by positivity)
  have cE : rd*(ρ*m) = 840*H*(F₀*R₀*m) := by rw [← mul_assoc,rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*z*d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*(z*d+13) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add,mul_sub,cE] at lv uv
  rw [rden] at lv uv ⊢
  constructor <;> linarith only [sL,sU,cL,cU,eL,eU,lv,uv]
theorem rho_pos_den {q : ℕ} (hq : 0 < q) : 0 < Rank.denominator q := by
  unfold Rank.denominator
  apply Nat.mul_pos (by norm_num)
  split
  · exact Nat.totient_pos.mpr hq
  · exact hq
theorem sound {q R M D a x J : ℕ} (hq : 0 < q) (hR : 0 < R) (ha : a < q) (hc : a.Coprime q)
    (L : LongCert q D) (xl : 500*10^9 ≤ x) (xu : x ≤ 11000000000000)
    (jl : (J : ℝ) ≤ (R : ℝ) * Real.log x) (jh : 3 * (R : ℝ) * Real.log x < 3 * (J : ℝ) + 1) :
    ((box q R M D a x J).lo:ℝ) ≤ (den q R:ℝ)*(psi q a x - margin x) ∧
    (den q R:ℝ)*(psi q a x + margin x) ≤ ((box q R M D a x J).hi:ℝ) := by
  obtain ⟨hpq, E, E₀, hE, he, hD, err, ep⟩ := L
  have hq0 := hq
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have h := sharp_bounds hpq ha hc err xl hE ep he hD xu
  have cc := center_ok (q := q) (B := cap) hR (by decide) (by omega) jl jh
  have ss := shortBox_ok (q := q) (M := M) (c := a) hR (by omega) jl jh
  unfold Contains at cc ss
  have rden : (den q R : ℝ) = 840*(3*(R:ℝ))*(fac q : ℝ) := by
    unfold den
    push_cast
    ring
  have hpos : (0 : ℝ) < Rank.denominator q := by exact_mod_cast rho_pos_den hq0
  have rc : (den q R : ℝ)*Rank.rho q = 840*(Rank.numerator : ℝ)*((F : ℝ)*(3*(R:ℝ))) := by
    rw [rden]
    unfold fac Rank.rho
    push_cast
    field_simp
  have upperLog : 3*(R:ℝ)*Real.log x ≤ 3*(J:ℝ)+1 := jh.le
  have bounds := clear_den (f := (fac q : ℝ)) (rd := (den q R : ℝ)) (R₀ := 3*(R:ℝ))
    (F₀ := (F:ℝ)) (H := (Rank.numerator:ℝ)) (ρ := Rank.rho q)
    (z := ((nonzeroDivs q cap x).card : ℝ)) (d := (D:ℝ)) (J := 3*(J:ℝ)+1) (L := Real.log x)
    (m := ∑ d ∈ divs q cap x, (μ d : ℝ)*mainTerm cap x d) (v := psi q a x - margin x) (w := psi q a x + margin x)
    (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc upperLog ss.1 ss.2 cc.1 cc.2 h.1 h.2
  simpa only [box, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using bounds

end Node

def CellBound (q a l u : ℕ) : Prop :=
  let budget := (l : ℝ) / (3361 * Real.log (u : ℝ))
  2 ≤ l ∧ (u : ℝ) / q.totient - budget ≤ CutSound.psi q a l ∧ CutSound.psi q a u ≤ (l : ℝ) / q.totient + budget

namespace Cells
private theorem bracket (g : ℕ → ℕ) (n k : ℕ) (hk : 0 < k)
    (hl : g 0 ≤ n) (hu : n ≤ g k) : ∃ i < k, g i ≤ n ∧ n ≤ g (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : g k ≤ n
    · exact ⟨k, Nat.lt_succ_self k, h, hu⟩
    · have hp : 0 < k := by
        by_contra! eqn
        have hk0 : k = 0 := by omega
        exact h (hk0 ▸ hl)
      obtain ⟨i,hi,h₁,h₂⟩ := ih hp (by omega)
      exact ⟨i, by omega, h₁, h₂⟩
theorem low_of_cells {q a n N : ℕ} {node : ℕ → ℕ} (hN : 0 < N)
    (h0 : node 0 ≤ n) (h1 : n ≤ node N)
    (cert : ∀ i < N, CellBound q a (node i) (node (i+1))) :
    |CutSound.psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log (n : ℝ)) := by
  obtain ⟨i,hi,lo,up⟩ := bracket node n N hN h0 h1
  obtain ⟨h₂,l,u⟩ := cert i hi
  exact CutSound.Cells.interpolate 3361 (by norm_num) q a _ n _ h₂ lo up l u

open PrimeAP.Node
open CutSound.Node (cellTest)
private theorem compare_bounds {h D r C l u lo hi v w : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo ≤ D*v) (wu : D*w ≤ hi)
    (t₁ : (u*D-h*lo)*C ≤ D*h*l*r) (t₂ : (h*hi-l*D)*C ≤ D*h*l*r) :
    u/h-(l*r)/C ≤ v ∧ w ≤ l/h+(l*r)/C := by
  have pos : 0 < h*C*D := by positivity
  have l₁ := mul_le_mul_of_nonneg_left vl (show 0 ≤ h*C by positivity)
  have l₂ := mul_le_mul_of_nonneg_left wu (show 0 ≤ h*C by positivity)
  have eq₁ : (u/h-(l*r)/C)*(h*C*D) = (u*C-l*r*h)*D := by field_simp
  have eq₂ : (l/h+(l*r)/C)*(h*C*D) = (l*C+l*r*h)*D := by field_simp
  constructor
  · apply (le_of_mul_le_mul_right · pos)
    rw [eq₁]
    linarith only [l₁,t₁]
  · apply (le_of_mul_le_mul_right · pos)
    rw [eq₂]
    linarith only [l₂,t₂]
private theorem budget_gain {l u : ℕ} (hu : 500*10^9 ≤ u) :
    (l:ℝ)/(3360*Real.log u) ≤ (l:ℝ)/(3361*Real.log u) + margin l := by
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hx : (2:ℝ)^38 ≤ u := by exact_mod_cast (by omega : 2^38 ≤ u)
  have h := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at h
  norm_num at h
  have hu' : 26 ≤ Real.log u := by linarith only [h, Real.log_two_gt_d9]
  have hp : 0 < Real.log u := by linarith only [hu']
  have hid : (l:ℝ)/(3360*Real.log u) =
      (l:ℝ)/(3361*Real.log u) + (l:ℝ)/(3360*3361*Real.log u) := by
    field_simp
    ring
  rw [hid]
  apply add_le_add le_rfl
  unfold margin
  apply (div_le_iff₀ (by positivity : 0 < 3360*3361*Real.log u)).mpr
  nlinarith only [hl, mul_le_mul_of_nonneg_left hu' hl]

theorem cell {q R M D a l u Jl Ju Jt : ℕ} (hq : 0 < q) (hR : 0 < R) (ha : a < q)
    (hc : a.Coprime q) (L : LongCert q D) (hl : 500*10^9 ≤ l) (hlu : l ≤ u) (hu : u ≤ 11000000000000)
    (jll : (Jl : ℝ) ≤ (R : ℝ) * Real.log l) (jlh : 3 * (R : ℝ) * Real.log l < 3 * (Jl : ℝ) + 1)
    (jul : (Ju : ℝ) ≤ (R : ℝ) * Real.log u) (juh : 3 * (R : ℝ) * Real.log u < 3 * (Ju : ℝ) + 1)
    (hJt : 3 * (R : ℝ) * Real.log u ≤ Jt)
    (ok : cellTest q.totient (den q R) (3*R) Jt l u
      (box q R M D a l Jl).lo (box q R M D a u Ju).hi = true) :
    CellBound q a l u := by
  have lp := sound (M := M) hq hR ha hc L hl (hlu.trans hu) jll jlh
  have up := sound (M := M) hq hR ha hc L (hl.trans hlu) hu jul juh
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le a) ha
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hd : 0 < den q R := by
    unfold den fac
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
      (Nat.mul_pos (by norm_num) (Node.rho_pos_den hq0))
  have dp : (0 : ℝ) < den q R := by exact_mod_cast hd
  have rp : (0 : ℝ) < R := by exact_mod_cast hR
  have logp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have jtp : (0 : ℝ) < Jt := by
    have : 0 < 3 * (R : ℝ) * Real.log u := mul_pos (mul_pos (by norm_num) rp) logp
    linarith
  have cp : (0 : ℝ) < 3360*(Jt : ℝ) := by linarith
  have budget : (l : ℝ)*(3*(R : ℝ))/(3360*(Jt : ℝ)) ≤ (l : ℝ)/(3360*Real.log u) := by
    apply (div_le_div_iff₀ cp (mul_pos (by norm_num) logp)).2
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith only [mul_le_mul_of_nonneg_left hJt hl0]
  unfold cellTest at ok
  have tt := of_decide_eq_true ok
  have lh : ((u : ℝ)*den q R-(q.totient : ℝ)*(box q R M D a l Jl).lo)*(3360*(Jt : ℝ)) ≤
      (den q R : ℝ)*q.totient*l*(3*(R : ℝ)) := by exact_mod_cast tt.1
  have uh : ((q.totient : ℝ)*(box q R M D a u Ju).hi-(l : ℝ)*den q R)*(3360*(Jt : ℝ)) ≤
      (den q R : ℝ)*q.totient*l*(3*(R : ℝ)) := by exact_mod_cast tt.2
  obtain ⟨h₁,h₂⟩ := compare_bounds hp dp cp lp.1 up.2 lh uh
  have gain := budget_gain (l := l) (hl.trans hlu)
  have hm : margin l ≤ margin u :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlu) (by norm_num)) (by norm_num)
  exact ⟨by omega, by linarith only [h₁, budget, gain], by linarith only [h₂, budget, gain, hm]⟩

end Cells

def LowCert (X q : ℕ) : Prop :=
  ∃ (node : ℕ → ℕ) (N : ℕ), node 0 ≤ 10^12 ∧ X ≤ node N ∧
    ∀ a < q, a.Coprime q → ∀ i < N, CellBound q a (node i) (node (i+1))

theorem Low14.main_of_cert {X q a x : ℕ} (c : LowCert X q) (ha : a < q)
    (hc : a.Coprime q) (hx : 10^12 ≤ x) (hxu : x ≤ X) (hX : 10^12 < X) :
    |CutSound.psi q a x - (x : ℝ) / q.totient| ≤ (x : ℝ) / (3361 * Real.log (x : ℝ)) := by
  obtain ⟨node, N, h0, hN, cells⟩ := c
  have hNp : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exact absurd (hN.trans h0) hX.not_ge
    · exact h
  exact Cells.low_of_cells hNp (h0.trans hx) (hxu.trans hN) (cells a ha hc)

namespace BridgeCells
structure Nodes (X R N : ℕ) (node J : ℕ → ℕ) : Prop where
  x0 : node 0 ≤ 10^12
  xN : X ≤ node N
  edge : ∀ i ≤ N, node i = ⌈Real.exp ((J i : ℝ) / R)⌉₊
  big : ∀ i ≤ N, 3 * R + 1 ≤ node i
  four : ∀ i < N, 500*10^9 ≤ node i
  mono : ∀ i < N, node i ≤ node (i + 1)
  top : ∀ i < N, node (i + 1) ≤ 11000000000000
open PrimeAP.Node
open CutSound.Node (cellTest)
theorem lowCert_of_cells {X : ℕ} {q R M D N : ℕ} (node J Jt : ℕ → ℕ) (hq : 0 < q) (hR : 0 < R)
    (L : LongCert q D) (nd : Nodes X R N node J) (hJt : ∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i)
    (ok : ∀ a < q, a.Coprime q → ∀ i < N, cellTest q.totient (den q R) (3*R) (Jt i) (node i) (node (i+1))
      (box q R M D a (node i) (J i)).lo (box q R M D a (node (i+1)) (J (i+1))).hi = true) :
    LowCert X q := by
  refine ⟨node, N, nd.x0, nd.xN, fun a ha hc i hi => ?_⟩
  have wl := CutSound.Cells.node_window hR (nd.edge i (by omega)) (nd.big i (by omega))
  have wu := CutSound.Cells.node_window hR (nd.edge (i + 1) (by omega)) (nd.big (i + 1) (by omega))
  have hJ : 3 * (R : ℝ) * Real.log (node (i + 1)) ≤ (Jt i : ℝ) := by
    have h1 : ((3 * J (i + 1) + 1 : ℕ) : ℝ) ≤ (Jt i : ℝ) := by exact_mod_cast hJt i hi
    push_cast at h1
    linarith [wu.2]
  exact Cells.cell hq hR ha hc L (nd.four i hi) (nd.mono i hi) (nd.top i hi) wl.1 wl.2 wu.1 wu.2 hJ
    (ok a ha hc i hi)

end BridgeCells

namespace PagesQ9
open CutSound.PagesQ9
def O1 (X : ℕ) (P : Plan) : Prop := BridgeCells.Nodes X P.R P.N (node P) (J P)
end PagesQ9

namespace PagesIfaceQ
open CutSound.PagesIfaceQ (O3box)
open CutSound.BridgeQ9 CutSound.PagesThr CutSound.PagesQ9
def kLoQ (q R D x J : ℕ) : ℤ :=
  840 * (Rank.numerator : ℤ) * (Node.center q R CutSound.Node.cap x J).lo -
    840 * (Node.fac q : ℤ) * ((Long.nonzeroDivs q CutSound.Node.cap x).card : ℤ) * (D : ℤ) * (3 * (J : ℤ) + 1)
def kHiQ (q R D x J : ℕ) : ℤ :=
  840 * (Rank.numerator : ℤ) * (Node.center q R CutSound.Node.cap x J).hi +
    840 * (Node.fac q : ℤ) * (((Long.nonzeroDivs q CutSound.Node.cap x).card : ℤ) * (D : ℤ) + 13) * (3 * (J : ℤ) + 1)
theorem box_loQ (q R M D a x J : ℕ) :
    (Node.box q R M D a x J).lo = (Node.fac q : ℤ) * (CutSound.Node.shortBox q R M a J).lo + kLoQ q R D x J := by
  simp only [Node.box, kLoQ]
  ring
theorem box_hiQ (q R M D a x J : ℕ) :
    (Node.box q R M D a x J).hi = (Node.fac q : ℤ) * (CutSound.Node.shortBox q R M a J).hi + kHiQ q R D x J := by
  simp only [Node.box, kHiQ]
  ring
def CellsOKq (X q R M D : ℕ) : Prop :=
  ∃ (node J Jt : ℕ → ℕ) (N : ℕ), BridgeCells.Nodes X R N node J ∧ (∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i) ∧
    ∀ a < q, a.Coprime q → ∀ i < N, CutSound.Node.cellTest (Nat.totient q) (Node.den q R) (3*R) (Jt i) (node i)
      (node (i+1)) (Node.box q R M D a (node i) (J i)).lo (Node.box q R M D a (node (i+1)) (J (i+1))).hi = true
theorem lowCertQ {X : ℕ} {q R M D : ℕ} (hq : 0 < q) (hR : 0 < R) (lc : LongCert q D)
    (h : CellsOKq X q R M D) : LowCert X q := by
  obtain ⟨node, J, Jt, N, nd, hJt, ok⟩ := h
  exact BridgeCells.lowCert_of_cells (M := M) node J Jt hq hR lc nd hJt ok
theorem cellsOK_of_partsQ {X : ℕ} {q R M D N : ℕ} (node J Jt : ℕ → ℕ) (tl th : ℕ → ℤ)
    (nd : BridgeCells.Nodes X R N node J) (hJt : ∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i)
    (hl : ∀ i < N, (node (i+1) : ℤ) * (Node.den q R : ℤ) * (3360 * (Jt i : ℤ)) ≤
      (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * (Node.fac q : ℤ) * tl i +
      (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * kLoQ q R D (node i) (J i) +
      (Node.den q R : ℤ) * (Nat.totient q : ℤ) * (node i : ℤ) * (3 * (R : ℤ)))
    (hh : ∀ i < N, (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * (Node.fac q : ℤ) * th i +
      (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * kHiQ q R D (node (i+1)) (J (i+1)) ≤
      (node i : ℤ) * (Node.den q R : ℤ) * (3360 * (Jt i : ℤ)) +
      (Node.den q R : ℤ) * (Nat.totient q : ℤ) * (node i : ℤ) * (3 * (R : ℤ)))
    (hcl : ∀ a < q, a.Coprime q → ∀ i < N,
      tl i ≤ (CutSound.Node.shortBox q R M a (J i)).lo ∧ (CutSound.Node.shortBox q R M a (J (i+1))).hi ≤ th i) :
    CellsOKq X q R M D := by
  refine ⟨node, J, Jt, N, nd, hJt, fun a ha hc i hi => ?_⟩
  have hs := hcl a ha hc i hi
  rw [box_loQ, box_hiQ]
  exact cellTest_of_thr (by positivity) (hl i hi) (hh i hi) hs.1 hs.2
def O2q (q : ℕ) (P : Plan) (D : ℕ) (tlW thW : ℕ → ℕ) : Prop :=
  (∀ i < P.N, (node P (i+1) : ℤ) * (Node.den q P.R : ℤ) * (3360 * (Jt P i : ℤ)) ≤
      (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * (Node.fac q : ℤ) * tlOf P tlW i +
      (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * kLoQ q P.R D (node P i) (J P i) +
      (Node.den q P.R : ℤ) * (Nat.totient q : ℤ) * (node P i : ℤ) * (3 * (P.R : ℤ))) ∧
  (∀ i < P.N, (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * (Node.fac q : ℤ) * thOf P thW i +
      (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * kHiQ q P.R D (node P (i+1)) (J P (i+1)) ≤
      (node P i : ℤ) * (Node.den q P.R : ℤ) * (3360 * (Jt P i : ℤ)) +
      (Node.den q P.R : ℤ) * (Nat.totient q : ℤ) * (node P i : ℤ) * (3 * (P.R : ℤ)))
theorem cellsOK_planQ {X : ℕ} (q : ℕ) (P : Plan) (M D : ℕ) (tlW thW : ℕ → ℕ) (h1 : PrimeAP.PagesQ9.O1 X P) (h2 : O2q q P D tlW thW)
    (h3 : O3box q P M tlW thW) : CellsOKq X q P.R M D :=
  cellsOK_of_partsQ (node P) (J P) (Jt P) (tlOf P tlW) (thOf P thW) h1
    (fun i _ => by unfold J Jt; omega) h2.1 h2.2 h3

end PagesIfaceQ

namespace BridgeP
open CutSound.BridgeP (LanesOKP)
def NodeSoundP (X : ℕ) (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (D : ℕ) : Prop :=
  CutSound.S1I.Cover p.R CutSound.Node.cap p.a0 p.n → ∀ d, LanesOKP p (p.outs o) d → PagesIfaceQ.CellsOKq X p.q p.R p.M D
def NodeSoundPB (X : ℕ) (nodes : Pilot.NodesPK.ParamsP → List (List ℕ) → Bool) (p : Pilot.NodesPK.ParamsP) (D : ℕ) :
    Prop :=
  ∀ outs d, CutSound.S1I.Cover p.R CutSound.Node.cap p.a0 p.n → LanesOKP p outs d → nodes p outs = true →
    PagesIfaceQ.CellsOKq X p.q p.R p.M D
theorem nodeSoundP_of {X : ℕ} {nodes : Pilot.NodesPK.ParamsP → List (List ℕ) → Bool} {p : Pilot.NodesPK.ParamsP}
    {o : List Pilot.Check95.WR} {D : ℕ} (hN : NodeSoundPB X nodes p D) (h : nodes p (p.outs o) = true) :
    NodeSoundP X p o D :=
  fun hc d hl => hN _ d hc hl h
theorem lowCert_of_nodeSoundP {X : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {D : ℕ}
    (hq : 0 < p.q) (hR : 0 < p.R) (lc : LongCert p.q D) (hN : NodeSoundP X p o D)
    (hc : CutSound.S1I.Cover p.R CutSound.Node.cap p.a0 p.n) {d : ℕ → ℕ → ℕ → ℕ → ℤ} (hl : LanesOKP p (p.outs o) d) :
    LowCert X p.q :=
  PagesIfaceQ.lowCertQ hq hR lc (hN hc d hl)

end BridgeP
end PrimeAP
end
end

section
/-!
# Certified residue class discrepancies

The wheel and counting arguments are adapted from wanyank's
Task0ad539d62a93ecfbfe274a9d.Analytic and Rank, and
Task6e0f1bf5168b5b9e6f14218d.K00 and K17, under Apache-2.0.

Track a signed displacement of the discrepancy for each residue class.
Each inclusion and exclusion step acts on these displacements by a
difference of permutations. Take their absolute values only at the end.
A separate small wheel gives the exact count at the right endpoint.
-/

namespace PrimeAP
open Finset CutSound CutSound.Density CutSound.Rank
open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Period

namespace Wheel

private theorem count_translate {q V a s : ℕ} (hq : 1 < q) (ha : a < q) (hc : a.Coprime q)
    (hqv : q.Coprime V) (hs : q*(s+1) ≡ a [MOD V]) (n : ℕ) :
    count q (q*V) a n + prefixCount V s = prefixCount V (s+CutSound.Rank.rank0 q a n) := by
  have hq0 : 0 < q := by omega
  have ap : 0 < a := by
    by_contra! h
    have e : a=0 := by omega
    subst a
    have : q=1 := by simpa using hc
    omega
  have rem (i : ℕ) : Nat.mod (q*i+a) q = a := (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
  have cop (i : ℕ) : (q*i+a).Coprime (q*V) ↔ (s+i+1).Coprime V := by
    have he : q*i+a ≡ q*(s+i+1) [MOD V] := by
      rw [show q*(s+i+1) = q*i + q*(s+1) by ring]
      exact hs.symm.add_left _
    have hq' : (q*i+a).Coprime q := by
      change Nat.gcd (q*i+a) q = 1
      have red : Nat.gcd (q*i+a) q = Nat.gcd (Nat.mod (q*i+a) q) q :=
        (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
      rw [red,rem]
      exact hc
    have hV : (q*i+a).Coprime V ↔ (q*(s+i+1)).Coprime V := by simp only [Nat.Coprime,he.gcd_eq]
    rw [Nat.coprime_mul_iff_right,and_iff_right hq',hV,Nat.coprime_mul_iff_left,and_iff_right hqv]
  let N := CutSound.Rank.rank0 q a n
  let T := (range N).filter fun i => (s+i+1).Coprime V
  have card : T.card = count q (q*V) a n := by
    change T.card = ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
    rw [Nat.floor_natCast]
    apply card_bij (fun i _ => q*i+a)
    · intro i hi
      obtain ⟨ri,ci⟩ := mem_filter.mp hi
      have h := mem_range.mp ri
      have le := (Nat.le_div_iff_mul_le hq0).mp (show i+1 ≤ (n+q-a)/q from h)
      rw [Nat.succ_mul,Nat.mul_comm i q] at le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(cop i).2 ci,rem i⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel he)
    · intro m hm
      obtain ⟨⟨_,le⟩,cm,rm⟩ := (by simpa only [mem_filter,mem_Icc] using hm :
        (1 ≤ m ∧ m ≤ n) ∧ m.Coprime (q*V) ∧ Nat.mod m q = a)
      have em : q*(m/q)+a=m := by
        have eqn : q*(m/q)+Nat.mod m q=m := Nat.div_add_mod m q
        rwa [rm] at eqn
      have hc' : (q*(m/q)+a).Coprime (q*V) := by rw [em]; exact cm
      refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ?_,(cop _).1 hc'⟩,em⟩
      change m/q+1 ≤ (n+q-a)/q
      apply (Nat.le_div_iff_mul_le hq0).2
      rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
      omega
  rw [← card,Nat.add_comm]
  simp only [prefixCount,total,sum_range_add,T,card_filter,flag,N]


private def Shift (q w : ℕ) (ρ Z F : ℝ) (O : ℕ → ℤ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ t : ℝ, 0 ≤ t →
    |Z * ((count q w a t:ℝ) - ρ*t) - (O a : ℝ)| ≤ F

private theorem scaled_bound {Q V p s N a C cs cu t A B : ℝ}
    (hQ : 0 < Q) (hV : 0 < V) (hp : 0 ≤ p) (hc : C+cs=cu)
    (hl : p*(s+N) ≤ V*cu+A) (hu : V*cu ≤ p*(s+N)+B)
    (ltime : Q*N-t ≤ Q-a) (utime : t-Q*N ≤ a) (eq : B=A+p) :
    |Q*V*(C-p/(Q*V)*t)-(Q*p*(s+1)-Q*V*cs-p*a)| ≤ Q*B := by
  rw [show Q*V*(C-p/(Q*V)*t)=Q*V*C-p*t by field_simp]
  have he := congrArg (fun x : ℝ => Q*V*x) hc
  rw [eq] at hu ⊢
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hQ.le,mul_le_mul_of_nonneg_left utime hp,he]
  · linarith only [mul_le_mul_of_nonneg_left hu hQ.le,mul_le_mul_of_nonneg_left ltime hp,he]

private theorem prefix_rank {V : ℕ} (ev : 2 ∣ V) {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect 2 V f) (n : ℕ) : prefixCount V n = f 1 n := by
  have hcnt := hf 1 (by decide) (by decide) n
  rw [← hcnt]
  let T := (range n).filter (fun i => (i+1).Coprime V)
  have ct : T.card = prefixCount V n := by simp only [T,card_filter,prefixCount,total,flag]
  rw [← ct]
  change T.card = ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card
  rw [Nat.floor_natCast]
  apply card_bij (fun i _ => i+1)
  · intro i hi
    obtain ⟨hi,cp⟩ := mem_filter.mp hi
    have il := mem_range.mp hi
    have odd : Odd (i+1) := Nat.coprime_two_right.mp (cp.coprime_dvd_right ev)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,cp,Nat.odd_iff.mp odd⟩
  · intro i _ j _ eqn
    omega
  · intro a ha
    obtain ⟨⟨lo,up⟩,cp,_⟩ := (by simpa only [mem_filter,mem_Icc] using ha :
      (1 ≤ a ∧ a ≤ n) ∧ a.Coprime V ∧ Nat.mod a 2 = 1)
    have eqn : a-1+1=a := by omega
    exact ⟨a-1,mem_filter.mpr ⟨mem_range.mpr (by omega),eqn ▸ cp⟩,eqn⟩


/- For odd W we need just half the lanes. With W = 2s+1, an odd
integer 2i+1 is congruent to 2(s+i+1) modulo W. Reflection gives
the value of the count at s exactly. -/
private theorem midpoint {W s : ℕ} (hw : 1 < W) (hs : s+s+1=W) :
    2 * prefixCount W s = prefixCount W W := by
  have hl : flag W (s+s) = 0 := by simp [flag,hs,Nat.Coprime,hw.ne']
  have hu : ∑ i ∈ range s, flag W (s+i) = ∑ i ∈ range s, flag W i := by
    rw [← sum_range_reflect (flag W)]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have he : s+i+1 = W-(s-1-i+1) := by omega
    simp only [flag,he,Nat.coprime_self_sub_left (show s-1-i+1 ≤ W by omega)]
  simp only [prefixCount,total]
  rw [show range W = range (s+s+1) by rw [hs]]
  rw [sum_range_succ,hl,add_zero,sum_range_add,hu,two_mul]

private theorem double_period {W ph A B s : ℕ} (hw : 1 < W) (hs : s+s+1=W)
    (bounds : Bounds W ph A B) : Bounds (2*W) ph (2*A+ph) (2*B) := by
  have hc : Nat.Coprime 2 W := Nat.coprime_two_left.mpr ⟨s,by omega⟩
  have he : 2*(s+1) ≡ 1 [MOD W] := by
    rw [show 2*(s+1)=W+1 by omega]
    simp [Nat.ModEq]
  have hmid := (midpoint hw hs).trans bounds.full
  have trans (n : ℕ) : prefixCount (2*W) n + prefixCount W s =
      prefixCount W (s + (n+1)/2) := by
    have hr : RankCorrect 2 (2*W) (fun a n => count 2 (2*W) a n) := by
      intro a ha h n
      rfl
    rw [prefix_rank (dvd_mul_right _ _) hr]
    have ht := count_translate (by decide) (by decide) (by decide) hc he n
    rw [CutSound.Rank.rank0, show n+2-1=n+1 by omega] at ht
    exact ht
  constructor
  · have hh := trans (2*W)
    rw [show (2*W+1)/2=W by omega, Nat.add_comm s W, prefix_period, bounds.full] at hh
    exact Nat.add_right_cancel hh
  · intro n
    have hh := congrArg (fun u : ℕ => 2*W*u) (trans n)
    have lo := bounds.lower (s+(n+1)/2)
    have hm := congrArg (fun u : ℕ => W*u) hmid
    have ht := congrArg (fun u : ℕ => ph*u) hs
    have hu := Nat.mul_le_mul_left ph (show n ≤ 2*((n+1)/2) by omega)
    linarith only [lo,hh,hm,ht,hu]
  · intro n
    have hh := congrArg (fun u : ℕ => 2*W*u) (trans n)
    have hi := bounds.upper (s+(n+1)/2)
    have hm := congrArg (fun u : ℕ => W*u) hmid
    have ht := congrArg (fun u : ℕ => ph*u) hs
    have hu := Nat.mul_le_mul_left ph (show 2*((n+1)/2) ≤ n+1 by omega)
    linarith only [hi,hh,hm,ht,hu]

def phase (V z a : ℕ) := Nat.mod (a*z+V-1) V


private def center (q V ph z table a : ℕ) : ℤ :=
  ((q*ph*(phase V z a+1) : ℕ) : ℤ) - ((q*V*Packing.lane 24 a table : ℕ) : ℤ) - (ph*a : ℕ)

private def originCheck (q V z table : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    let s := phase V z a
    decide (Nat.mod (q*(s+1)) V = Nat.mod a V ∧ f 1 s = Packing.lane 24 a table)

private theorem base_of_bounds {q V ph A B z table : ℕ} {f : ℕ → ℕ → ℕ}
    (hq : 1<q) (hv : 0<V) (hqv : q.Coprime V)
    (bounds : Bounds V ph A B) (hB : B=A+ph)
    (ev : 2 ∣ V) (hf : RankCorrect 2 V f) (ok : originCheck q V z table f = true) :
    Shift q (q*V) ((ph : ℝ)/((q : ℝ)*V)) ((q:ℝ)*V) ((q:ℝ)*B) (center q V ph z table) := by
  intro a ha hc t ht
  let s := phase V z a
  have check := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at check
  obtain ⟨comp,eqn⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp check).resolve_left (by simp [hc]))
  change q*(s+1) ≡ a [MOD V] at comp
  change f 1 s = Packing.lane 24 a table at eqn
  rw [center, ← eqn, ← prefix_rank ev hf]
  push_cast
  let n := ⌊t⌋₊
  let N := CutSound.Rank.rank0 q a n
  have qpos : 0<q := by omega
  have nlow : (n : ℝ) ≤ t := Nat.floor_le ht
  have nhigh : t ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one t).le
  have rm : Nat.mod (n+q-a) q < q := Nat.mod_lt _ qpos
  have eqn : q*N + Nat.mod (n+q-a) q = n+q-a := Nat.div_add_mod _ _
  have lN : q*N+a ≤ n+q := by omega
  have uN : n+1 ≤ q*N+a := by omega
  have same : count q (q*V) a t = count q (q*V) a n := by
    unfold count points
    rw [Nat.floor_natCast]
  have card := count_translate hq ha hc hqv comp n
  rw [← same] at card
  have cardR : (count q (q*V) a t : ℝ) + prefixCount V s = prefixCount V (s+N) := by exact_mod_cast card
  have lNr : (q : ℝ)*N+a ≤ (n : ℝ)+q := by exact_mod_cast lN
  have uNr : (n : ℝ)+1 ≤ (q : ℝ)*N+a := by exact_mod_cast uN
  have vR : (0 : ℝ)<V := by exact_mod_cast hv
  apply scaled_bound (s:=(s:ℝ)) (N:=(N:ℝ)) (a:=(a:ℝ)) (A:=(A:ℝ)) (B:=(B:ℝ))
    (by exact_mod_cast qpos) vR (Nat.cast_nonneg _) cardR
  · exact_mod_cast bounds.lower (s+N)
  · exact_mod_cast bounds.upper (s+N)
  · linarith only [lNr,nlow]
  · linarith only [uNr,nhigh]
  · exact_mod_cast hB

private def smallTable (ps : List ℕ) :=
  prefixW 15 ps.prod (sieve 15 ps.prod ps)

private def readTable (_V T n : ℕ) :=
  Packing.lane 15 n (T <<< 15)

private def tally (V T n : ℕ) :=
  n / V * readTable V T V + readTable V T (Nat.mod n V)

private theorem tally_eq {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (hv : 0 < ps.prod) (hs : ps.prod < 2^15 - 1) (n : ℕ) :
    tally ps.prod (smallTable ps) n = prefixCount ps.prod n := by
  let V := ps.prod
  have hd : ∀ p ∈ ps, p ∣ ps.prod := fun _ h => List.dvd_prod h
  have he : smallTable ps = packed 15 V (cumulative (flag V)) := by
    rw [smallTable, sieve_eq (by decide) ps hp hd, prefix_eq (by decide)]
    exact lt_of_le_of_lt (prefix_le _ _) hs
  have hfit (j : ℕ) (hj : j < V) : cumulative (flag V) j < 2 ^ 15 := by
    change prefixCount V (j+1) < _
    exact (prefix_le _ _).trans_lt (Nat.lt_of_le_of_lt hj (lt_of_lt_of_le hs (Nat.sub_le _ _)))
  have hr (m : ℕ) (hm : m ≤ V) : readTable V (smallTable ps) m = prefixCount V m := by
    cases m with
    | zero =>
      rw [readTable, Packing.lane, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq,
        mod_of_dvd (dvd_mul_left _ _)]
      simp [prefixCount, total]
    | succ k =>
      rw [readTable, Packing.lane, Nat.mul_succ, Nat.add_comm (15*k) 15, Nat.shiftRight_add,
        Nat.shiftLeft_shiftRight, he]
      exact Packing.lane_word 15 V _ hfit hm
  unfold tally
  change n / V * readTable V (smallTable ps) V + readTable V (smallTable ps) (n % V) = prefixCount V n
  rw [hr _ le_rfl, hr _ (Nat.mod_lt n hv).le, ← prefix_cycles, Nat.div_add_mod']

private def fastRank (q V z T a n : ℕ) :=
  let s := phase V z a
  tally V T (s + rank0 q a n) - readTable V T s

private theorem fastRank_sound {q z : ℕ} (hq : 1 < q) {ps : List ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hv : 0 < ps.prod) (hs : ps.prod < 2^15 - 1)
    (hqv : q.Coprime ps.prod)
    (hz : ∀ a : Fin q, Nat.mod (q * (phase ps.prod z a.val + 1)) ps.prod = Nat.mod a.val ps.prod) :
    RankCorrect q (q * ps.prod) (fastRank q ps.prod z (smallTable ps)) := by
  intro a ha hc n
  have he : readTable ps.prod (smallTable ps) (phase ps.prod z a) =
      tally ps.prod (smallTable ps) (phase ps.prod z a) := by
    have hm : phase ps.prod z a < ps.prod := Nat.mod_lt _ hv
    rw [tally, Nat.div_eq_of_lt hm, mod_of_lt hm, zero_mul, zero_add]
  rw [fastRank, he, tally_eq hp hv hs, tally_eq hp hv hs]
  exact Nat.eq_sub_of_add_eq (count_translate hq ha hc hqv (hz ⟨a,ha⟩) n)


private theorem rank_small {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p) (hv : 0 < ps.prod)
    (hs : ps.prod < 2^15 - 1) (ev : 2 ∣ ps.prod) :
    RankCorrect 2 ps.prod (fun _ => tally ps.prod (smallTable ps)) := by
  intro a ha hc n
  have he : a = 1 := by
    have := Nat.odd_iff.mp (Nat.coprime_two_right.mp hc)
    omega
  subst a
  change count 2 ps.prod 1 n = tally ps.prod (smallTable ps) n
  rw [tally_eq hp hv hs]
  have hr : RankCorrect 2 ps.prod (fun a n => count 2 ps.prod a n) := by
    intro a ha hc n
    rfl
  exact (prefix_rank ev hr n).symm

private theorem inverse_of_check {q p z : ℕ} (hq : 1 < q) (hz : Nat.mod (p*z) q = 1) :
    UnitInv q p z := by
  intro a hc
  have hu : p*z ≡ 1 [MOD q] := hz.trans (mod_of_lt hq).symm
  have ha : p * Nat.mod (a.val*z) q ≡ a.val [MOD q] := by
    calc
      _ ≡ p * (a.val*z) [MOD q] := (Nat.mod_modEq _ _).mul_left p
      _ = a.val * (p*z) := by ring
      _ ≡ a.val * 1 [MOD q] := hu.mul_left a.val
      _ = a.val := by ring
  have cop : (p * Nat.mod (a.val*z) q).Coprime q := by
    rw [Nat.Coprime,ha.gcd_eq]
    exact hc
  exact ⟨(Nat.coprime_mul_iff_left.mp cop).2,
    (show Nat.mod (p * Nat.mod (a.val*z) q) q = Nat.mod a.val q from ha).trans (mod_of_lt a.isLt)⟩

private abbrev Steps := List (ℕ × ℕ)

private def primes (L : Steps) := (L.map Prod.fst).prod
private def units (L : Steps) := (L.map (fun pair => pair.1 - 1)).prod

private def addSteps (q : ℕ) (f : ℕ → ℕ → ℕ) : Steps → ℕ → ℕ → ℕ
  | [] => f
  | (p,z) :: tail => step q p z (addSteps q f tail)

private def valid (q w : ℕ) : Steps → Bool
  | [] => true
  | (p,z) :: tail =>
    decide (p.Prime ∧ p.Coprime (w * primes tail) ∧ p.Coprime q ∧ 1 < q ∧ Nat.mod (p*z) q = 1) &&
    valid q w tail

private theorem rank_correct {q w : ℕ} {f : ℕ → ℕ → ℕ}
    (hq : 0 < q) (hf : RankCorrect q w f) {L : Steps} (ok : valid q w L = true) :
    RankCorrect q (w * primes L) (addSteps q f L) := by
  induction L with
  | nil => simpa [primes, addSteps]
  | cons v tail ih =>
    rcases v with ⟨p,z⟩
    rw [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hp,hw,hc,hq1,hz0⟩,ht⟩ := ok
    have hz := inverse_of_check hq1 hz0
    have h := extend hq hp hw hc hz (ih ht)
    rw [addSteps, show w * primes ((p,z) :: tail) = w * primes tail * p by
      change w * (p * primes tail) = _; ring]
    exact h


private def displacement (q : ℕ) (O : ℕ → ℤ) : Steps → ℕ → ℤ
  | [] => O
  | (_,z) :: tail => fun a => displacement q O tail a - displacement q O tail (Nat.mod (a*z) q)

private theorem lift_step {q w p z : ℕ} {ρ Z F : ℝ} {O : ℕ → ℤ} (hp : p.Prime)
    (hw : p.Coprime w) (hq : p.Coprime q) (hz : UnitInv q p z) (prev : Shift q w ρ Z F O) :
    Shift q (w*p) (ρ*(1-1/(p:ℝ))) Z (2*F) (fun a => O a - O (Nat.mod (a*z) q)) := by
  intro a ha hc t ht
  obtain ⟨hb,hab⟩ := hz ⟨a,ha⟩ hc
  let b := Nat.mod (a*z) q
  have bq : b < q := Nat.mod_lt _ (by omega)
  have lhs := abs_le.mp (prev a ha hc t ht)
  have rhs := abs_le.mp (prev b bq hb (t/p) (div_nonneg ht (Nat.cast_nonneg _)))
  have eq : (count q w a t:ℝ) = (count q (w*p) a t:ℝ) + (count q w b (t/p):ℝ) := by
    exact_mod_cast Density.split hp hw hq bq hab ht
  rw [eq] at lhs
  rw [show ρ*(1-1/(p:ℝ))*t = ρ*t-ρ*(t/p) by ring, Int.cast_sub]
  exact abs_le.mpr ⟨by linarith only [lhs.1,rhs.2], by linarith only [lhs.2,rhs.1]⟩

private theorem lift_correct {q w u : ℕ} {Z F : ℝ} {O : ℕ → ℤ}
    (hf : Shift q w ((u : ℝ) / w) Z F O) {L : Steps} (ok : valid q w L = true) :
    Shift q (w * primes L) (((u * units L : ℕ):ℝ) / (w * primes L : ℕ))
      Z ((2:ℝ)^L.length * F) (displacement q O L) := by
  induction L with
  | nil => simpa [primes, units, displacement]
  | cons v tail ih =>
    rcases v with ⟨p,z⟩
    rw [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hp,hw',hc,hq1,hz0⟩,ht⟩ := ok
    have hz := inverse_of_check hq1 hz0
    have h := lift_step hp hw' hc hz (ih ht)
    rw [displacement]
    rw [show w * primes ((p,z) :: tail) = w * primes tail * p by
      change w * (p * primes tail) = _; ring,
      show units ((p,z) :: tail) = (p - 1) * units tail by rfl, List.length_cons, pow_succ',
      mul_assoc (2 : ℝ)]
    convert h using 1
    push_cast [Nat.cast_sub hp.one_le]
    have := hp.pos
    field_simp

private def costCheck (q F e : ℕ) (O : ℕ → ℤ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (F + (O a).natAbs ≤ e)

private theorem finish {q w Z F e : ℕ} {ρ : ℝ} {O : ℕ → ℤ}
    (hs : Shift q w ρ Z F O) (hZ : 0 < Z) (hw : w ∣ wheel q) (hW : wheel q ∣ w^5)
    (ok : costCheck q F e O = true) :
    ErrorBound q (wheel q) ρ ((e:ℝ)/Z) := by
  intro a ha hc t ht
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have hh : (F:ℝ)+|(O a:ℝ)| ≤ e := by
    have hb : (F:ℤ) + ((O a).natAbs:ℤ) ≤ e := by exact_mod_cast bound
    rw [Int.natCast_natAbs] at hb
    exact_mod_cast hb
  have zz : (0:ℝ) < Z := by exact_mod_cast hZ
  have hcopy (n : ℕ) : n.Coprime (wheel q) ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right 5).coprime_dvd_right hW⟩
  have eqn : points q (wheel q) a t = points q w a t := by
    ext n
    simp only [points,mem_filter,hcopy]
  rw [count, eqn, ← count, le_div_iff₀ zz, mul_comm, ← abs_of_pos zz, ← abs_mul]
  have hi := abs_le.mp (hs a ha hc t ht)
  exact abs_le.mpr ⟨by linarith only [hi.1,hh,neg_le_abs (O a:ℝ)],
    by linarith only [hi.2,hh,le_abs_self (O a:ℝ)]⟩

private structure Plan where
  sides : Steps
  z : ℕ
  e : ℕ
  table : ℕ
  ext : Steps
  small : List ℕ
  shift : ℕ
  rem : Steps
  err : ℕ

private def check (q D V ph A B : ℕ) (p : Plan) : Bool :=
  let W := q*V*primes p.ext
  let den := PrimeAP.Rank.denominator q
  let small := p.small.prod
  let edge := q*small*primes p.rem
  let h := fastRank q small p.shift (smallTable p.small)
  decide (q.Prime ∧ 1 < q ∧ 0 < V ∧ q.Coprime V ∧
    V = small*primes p.sides ∧ 2 ∣ small ∧ 0 < den ∧ W ∣ wheel q ∧ wheel q ∣ W^5 ∧
    B = A + ph ∧ (ph * units p.ext) * den = numerator * W ∧
    140 * (q*V) ≤ p.e ∧
    21 * p.e * den + 20 * p.err * (q*V) ≤ 20 * D * (q*V) * den ∧
    (∀ r ∈ p.small, Nat.Prime r) ∧ 0 < small ∧ small < 2^15 - 1 ∧ q.Coprime small ∧
    (∀ a : Fin q, Nat.mod (q * (phase small p.shift a.val + 1)) small = Nat.mod a.val small) ∧
    edge ∣ wheel q ∧ wheel q ∣ edge^5) &&
  valid 2 small p.sides &&
  originCheck q V p.z p.table (addSteps 2 (fun _ => tally p.small.prod (smallTable p.small)) p.sides) &&
  valid q (q*V) p.ext &&
  costCheck q (2^p.ext.length * (q*B)) p.e (displacement q (center q V ph p.z p.table) p.ext) &&
  valid q (q*small) p.rem &&
  PrimeAP.Rank.checked q p.err (addSteps q h p.rem)

private theorem result_of_check {q D V ph A B : ℕ} (p : Plan)
    (bounds : Bounds V ph A B) (ok : check q D V ph A B p = true) : LongCert q D := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hprime,hq,hV,hqV,hs,he,hd,hw₁,hw₂,hB,hu,hlo,hD,hpr,hv,hb,hc,hz,ht₁,ht₂⟩,hside⟩,
    hor⟩,hext⟩,hcost⟩,hrem⟩,hend⟩ := ok
  have hr : RankCorrect 2 V (addSteps 2 (fun _ => tally p.small.prod (smallTable p.small)) p.sides) := by
    rw [hs]
    exact rank_correct (by decide) (rank_small hpr hv hb he) hside
  have heven : 2 ∣ V := hs.symm ▸ dvd_mul_of_dvd_left he _
  have hbase := base_of_bounds hq hV hqV bounds hB heven hr hor
  rw [← Nat.cast_mul] at hbase
  have hfull := lift_correct hbase hext
  have hwp : 0 < q*V*primes p.ext :=
    Nat.pos_of_dvd_of_pos hw₁ (Nat.mul_pos (by decide) (by omega))
  have eq : (((ph*units p.ext : ℕ) : ℝ) / (q*V*primes p.ext : ℕ)) = PrimeAP.Rank.rho q := by
    rw [PrimeAP.Rank.rho, div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hu
  rw [eq] at hfull
  have hinit := fastRank_sound hq hpr hv hb hc hz
  have hlast := rank_correct (by omega) hinit hrem
  refine ⟨hprime,(p.e : ℝ) / ((q*V : ℕ) : ℝ),
    (p.err : ℝ) / PrimeAP.Rank.denominator q, ?_, by positivity, ?_, ?_,
    PrimeAP.Rank.endpoint_of_rank hlast ht₁ ht₂ hd hend⟩
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hlo
  · have hh : (21:ℝ) * p.e * PrimeAP.Rank.denominator q +
        20 * p.err * ((q * V : ℕ):ℝ) ≤ 20 * D * ((q * V : ℕ):ℝ) * PrimeAP.Rank.denominator q := by
      exact_mod_cast hD
    have hp : (0 : ℝ) < q * (V:ℝ) := by positivity
    push_cast at hh ⊢
    field_simp
    linarith only [hh]
  · apply finish _ (by positivity) hw₁ hw₂ hcost
    push_cast at hfull ⊢
    exact hfull

end Wheel

open Wheel

set_option maxHeartbeats 0 in
private def period6296290 : { ps : List ℕ // test 3148145 1658880 21662395 23321275 ps = true } :=
  ⟨[5, 7, 11, 13, 17, 37], by decide +kernel⟩

private theorem profile6296290 : Bounds 6296290 1658880 44983670 46642550 :=
  double_period (W:=3148145) (ph:=1658880) (A:=21662395) (B:=23321275) (s:=1574072)
    (by decide) (by decide) (test_sound (ps:=[5, 7, 11, 13, 17, 37]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period6296290.property)

set_option maxHeartbeats 0 in
private def period2960958 : { ps : List ℕ // test 1480479 645120 8970066 9615186 ps = true } :=
  ⟨[3, 7, 11, 13, 17, 29], by decide +kernel⟩

private theorem profile2960958 : Bounds 2960958 645120 18585252 19230372 :=
  double_period (W:=1480479) (ph:=645120) (A:=8970066) (B:=9615186) (s:=740239)
    (by decide) (by decide) (test_sound (ps:=[3, 7, 11, 13, 17, 29]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period2960958.property)

set_option maxHeartbeats 0 in
private def period2114970 : { ps : List ℕ // test 1057485 430080 6248805 6678885 ps = true } :=
  ⟨[3, 5, 11, 13, 17, 29], by decide +kernel⟩

private theorem profile2114970 : Bounds 2114970 430080 12927690 13357770 :=
  double_period (W:=1057485) (ph:=430080) (A:=6248805) (B:=6678885) (s:=528742)
    (by decide) (by decide) (test_sound (ps:=[3, 5, 11, 13, 17, 29]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period2114970.property)

set_option maxHeartbeats 0 in
private def period1717170 : { ps : List ℕ // test 858585 331776 4839447 5171223 ps = true } :=
  ⟨[3, 5, 7, 13, 17, 37], by decide +kernel⟩

private theorem profile1717170 : Bounds 1717170 331776 10010670 10342446 :=
  double_period (W:=858585) (ph:=331776) (A:=4839447) (B:=5171223) (s:=429292)
    (by decide) (by decide) (test_sound (ps:=[3, 5, 7, 13, 17, 37]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period1717170.property)

set_option maxHeartbeats 0 in
private def period1452990 : { ps : List ℕ // test 726495 276480 4013010 4289490 ps = true } :=
  ⟨[3, 5, 7, 11, 17, 37], by decide +kernel⟩

private theorem profile1452990 : Bounds 1452990 276480 8302500 8578980 :=
  double_period (W:=726495) (ph:=276480) (A:=4013010) (B:=4289490) (s:=363247)
    (by decide) (by decide) (test_sound (ps:=[3, 5, 7, 11, 17, 37]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period1452990.property)

set_option maxHeartbeats 0 in
private def period690690 : { ps : List ℕ // test 345345 126720 1917795 2044515 ps = true } :=
  ⟨[3, 5, 7, 11, 13, 23], by decide +kernel⟩

private theorem profile690690 : Bounds 690690 126720 3962310 4089030 :=
  double_period (W:=345345) (ph:=126720) (A:=1917795) (B:=2044515) (s:=172672)
    (by decide) (by decide) (test_sound (ps:=[3, 5, 7, 11, 13, 23]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period690690.property)

set_option maxHeartbeats 0 in
private def period11741730 : { ps : List ℕ // test 5870865 2027520 52533690 54561210 ps = true } :=
  ⟨[3, 5, 7, 11, 13, 17, 23], by decide +kernel⟩

private theorem profile11741730 : Bounds 11741730 2027520 107094900 109122420 :=
  double_period (W:=5870865) (ph:=2027520) (A:=52533690) (B:=54561210) (s:=2935432)
    (by decide) (by decide) (test_sound (ps:=[3, 5, 7, 11, 13, 17, 23]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period11741730.property)

set_option maxHeartbeats 0 in
private def period9699690 : { ps : List ℕ // test 4849845 1658880 40336740 41995620 ps = true } :=
  ⟨[3, 5, 7, 11, 13, 17, 19], by decide +kernel⟩

private theorem profile9699690 : Bounds 9699690 1658880 82332360 83991240 :=
  double_period (W:=4849845) (ph:=1658880) (A:=40336740) (B:=41995620) (s:=2424922)
    (by decide) (by decide) (test_sound (ps:=[3, 5, 7, 11, 13, 17, 19]) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) period9699690.property)

set_option maxHeartbeats 0 in
private def row3 : { p : Plan // check 3 263 6296290 1658880 44983670 46642550 p = true } :=
  ⟨⟨[(17, 1), (37, 1)], 4197527, 4477684800,
    0x8700010e000000000,
    [(19, 1), (23, 2), (29, 2), (31, 1), (41, 2)], [2, 5, 7, 11, 13], 3337,
    [(17, 2), (19, 1), (23, 2), (29, 2), (31, 1), (37, 1), (41, 2)], 8032876807946760⟩, by decide +kernel⟩

theorem LongQ3.longCert : LongCert 3 263 :=
  result_of_check row3.val profile6296290 row3.property

set_option maxHeartbeats 0 in
private def row5 : { p : Plan // check 5 231 2960958 645120 18585252 19230372 p = true } :=
  ⟨⟨[(17, 1), (29, 1)], 1776575, 3076859520,
    0x3f00007e00001f80005e800000000,
    [(19, 4), (23, 2), (31, 1), (37, 3), (41, 1)], [2, 3, 7, 11, 13], 4805,
    [(17, 3), (19, 4), (23, 2), (29, 4), (31, 1), (37, 3), (41, 1)], 15334883132599800⟩, by decide +kernel⟩

theorem LongQ5.longCert : LongCert 5 231 :=
  result_of_check row5.val profile2960958 row5.property

set_option maxHeartbeats 0 in
private def row7 : { p : Plan // check 7 222 2114970 430080 12927690 13357770 p = true } :=
  ⟨⟨[(17, 1), (29, 1)], 1510693, 2992140480,
    0x1e00003c00005a00000f00002d00004b000000000,
    [(19, 3), (23, 4), (31, 5), (37, 4), (41, 6)], [2, 3, 5, 11, 13], 613,
    [(17, 5), (19, 3), (23, 4), (29, 1), (31, 5), (37, 4), (41, 6)], 17160384713763060⟩, by decide +kernel⟩

theorem LongQ7.longCert : LongCert 7 222 :=
  result_of_check row7.val profile2114970 row7.property

set_option maxHeartbeats 0 in
private def row11 : { p : Plan // check 11 216 1717170 331776 10010670 10342446 p = true } :=
  ⟨⟨[(17, 1), (37, 1)], 1248851, 3640540992,
    0x1617502c2e704245c0075d201d7440338bc049a2e00eba4024d1903ae8b000000,
    [(19, 7), (23, 1), (29, 8), (31, 5), (41, 7)], [2, 3, 5, 7, 13], 1241,
    [(17, 2), (19, 7), (23, 1), (29, 8), (31, 5), (37, 3), (41, 7)], 39674904214776600⟩, by decide +kernel⟩

theorem LongQ11.longCert : LongCert 11 216 :=
  result_of_check row11.val profile1717170 row11.property

set_option maxHeartbeats 0 in
private def row13 : { p : Plan // check 13 216 1452990 276480 8302500 8578980 p = true } :=
  ⟨⟨[(17, 1), (37, 1)], 223537, 3609539400,
    0x391d902ebb202458a019f6300f93b00531303e4ed033ec502989d01f276014c4e00a627000000,
    [(19, 11), (23, 4), (29, 9), (31, 8), (41, 7)], [2, 3, 5, 7, 11], 1777,
    [(17, 10), (19, 11), (23, 4), (29, 9), (31, 8), (37, 6), (41, 7)], 54034176951604080⟩, by decide +kernel⟩

theorem LongQ13.longCert : LongCert 13 216 :=
  result_of_check row13.val profile1452990 row13.property

set_option maxHeartbeats 0 in
private def row17 : { p : Plan // check 17 220 690690 126720 3962310 4089030 p = true } :=
  ⟨⟨[(23, 1)], 243773, 2296264080,
    0x1404e00919601d1e201232c00747601b4c201060e00575c0197a400e8f2003a3e017a8a00cbd4001d1e015d6a00aeb2000000,
    [(19, 9), (29, 10), (31, 11), (37, 6), (41, 5)], [2, 3, 5, 7, 11, 13], 3533,
    [(19, 9), (23, 3), (29, 10), (31, 11), (37, 6), (41, 5)], 70099930567497600⟩, by decide +kernel⟩

theorem LongQ17.longCert : LongCert 17 220 :=
  result_of_check row17.val profile690690 row17.property

set_option maxHeartbeats 0 in
private def row19 : { p : Plan // check 19 218 11741730 2027520 107094900 109122420 p = true } :=
  ⟨⟨[(17, 1), (23, 1)], 3089929, 39654650640,
    0x16cbc60ea7920683641d4f2d152af60d06bc04e28b1bae51138a170b65e90341af1a0d7511e94409c50a01a0d3186c9c10486e08243a000000,
    [(29, 2), (31, 8), (37, 18), (41, 13)], [2, 3, 5, 7, 11, 13], 26869,
    [(17, 9), (23, 5), (29, 2), (31, 8), (37, 18), (41, 13)], 166851514369150380⟩, by decide +kernel⟩

theorem LongQ19.longCert : LongCert 19 218 :=
  result_of_check row19.val profile11741730 row19.property

set_option maxHeartbeats 0 in
private def row23 : { p : Plan // check 23 163 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 1265177, 32063039430,
    0x1602c912b5910f68590c1b2008cde90580b202337a18364214e90b119bd50e4e9a0b016607b42b0466f50119be171c8613cf4e1082170d34e009e7a7069a6f034d37000000,
    [(29, 4), (31, 3), (37, 5), (41, 9)], [2, 3, 5, 7, 11, 13], 3917,
    [(17, 19), (19, 17), (29, 4), (31, 3), (37, 5), (41, 9)], 79227438473313900⟩, by decide +kernel⟩

theorem LongQ23.longCert : LongCert 23 163 :=
  result_of_check row23.val profile9699690 row23.property

set_option maxHeartbeats 0 in
private def row29 : { p : Plan // check 29 189 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 4682609, 44752950600,
    0xd17bb00df730df72e01bee60ed6a1029e570fb610037dcc109582045d3c1174f5053cb312546b061c251333db06fb9514134d07db0b14f2c408ba7e15d2340999f016b1a90a795f17911a0b58d218708d0c3845000000,
    [(23, 24), (31, 15), (37, 11), (41, 17)], [2, 3, 5, 7, 11, 13], 27959,
    [(17, 12), (19, 26), (23, 24), (31, 15), (37, 11), (41, 17)], 185715030707837400⟩, by decide +kernel⟩

theorem LongQ29.longCert : LongCert 29 189 :=
  result_of_check row29.val profile9699690 row29.property

set_option maxHeartbeats 0 in
private def row31 : { p : Plan // check 31 169 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 6883651, 42387131790,
    0x7594b0eb296160bdd0415280b6e7412c7bf00d108082a530f839d16dce604e6300c3f7c1398c701a21008fb5c1054a417adf005b7390d10841469d002731a09cc631125ad187ef80688410de18c153ad80344230a9d6a11f6b5000000,
    [(23, 27), (29, 15), (37, 26), (41, 28)], [2, 3, 5, 7, 11, 13], 6781,
    [(17, 11), (19, 18), (23, 27), (29, 15), (37, 26), (41, 28)], 188757533343109500⟩, by decide +kernel⟩

theorem LongQ31.longCert : LongCert 31 169 :=
  result_of_check row31.val profile9699690 row31.property

set_option maxHeartbeats 0 in
private def row37 : { p : Plan // check 37 172 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 3670153, 52050739680,
    0xfbc1d06283615e4530c506f02bc891278a608e4c018a0de0f0cf905791615352f0ba14b020d6611c98408359d17f1ba0e5dd704c9f314860d0af229015e46111a6307867c17429a0daeb5041ad113d6ea0a430700af22106b4006d75a1693770cff91036bad1327ca0993e3000000,
    [(23, 29), (29, 23), (31, 6), (41, 28)], [2, 3, 5, 7, 11, 13], 6493,
    [(17, 24), (19, 2), (23, 29), (29, 23), (31, 6), (41, 28)], 205187047573578840⟩, by decide +kernel⟩

theorem LongQ37.longCert : LongCert 37 172 :=
  result_of_check row37.val profile9699690 row37.property

set_option maxHeartbeats 0 in
private def row41 : { p : Plan // check 41 172 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 8516801, 58987829130,
    0x31640062c7c0942ba0c58f80f6f3912857a159bb218b1f4027838058e6f08a4b10bbaeb0ed12811e76a14fda61813eb01da2204f0620806a40b1ce10e331f11495c145f9e1775de013c1504525a0768960a7ed80d951510ab4f13c19116d7c8009e0c03b44e06ca8609e0c70cf708100d461323841639c0000000,
    [(23, 25), (29, 17), (31, 4), (37, 10)], [2, 3, 5, 7, 11, 13], 18311,
    [(17, 29), (19, 13), (23, 25), (29, 17), (31, 4), (37, 10)], 191800035978381600⟩, by decide +kernel⟩

theorem LongQ41.longCert : LongCert 41 172 :=
  result_of_check row41.val profile9699690 row41.property

set_option maxHeartbeats 0 in
private def row43 : { p : Plan // check 43 330 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 3609187, 122895212190,
    0xfe4d60679ad165e850cf35c038832136d070a01d90096b3107b8607106016f5350d8a09041ee31403b80a988e012d6311123b07a711178be80e20bf04b596149a6a0b2f4101c41811a8ef083dc518229d0eb772054c4815311d0bc5f7025acb123fa008d47a18b94d0f4e2705e2f915c7ce0c5ca402f17b12d653096b2a000000,
    [(23, 15), (29, 3), (31, 25), (37, 7), (41, 21)], [2, 3, 5, 7, 11, 13], 5587,
    [(17, 38), (19, 34), (23, 15), (29, 3), (31, 25), (37, 7), (41, 21)], 266949851069602470⟩, by decide +kernel⟩

theorem LongQ43.longCert : LongCert 43 330 :=
  result_of_check row43.val profile9699690 row43.property

set_option maxHeartbeats 0 in
private def row47 : { p : Plan // check 47 322 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 2682893, 130416094140,
    0x124fa70b4f52044efa169e9f0f9e51089df9019d9e13ed470cecf005ec99183c40113bec0a3b93033b3f158ae40e8a90078a380089db12d9870bd93004d8da17288510282b0927d502277b1477260d76d006767918c62511c5c80ac57003c51c1614c10f146d0814140113c01363670c63100562b917b26210b20709b1af02b1611501060e00ae070059000000,
    [(23, 45), (29, 13), (31, 44), (37, 14), (41, 39)], [2, 3, 5, 7, 11, 13], 10223,
    [(17, 36), (19, 5), (23, 45), (29, 13), (31, 44), (37, 14), (41, 39)], 305589634537558140⟩, by decide +kernel⟩

theorem LongQ47.longCert : LongCert 47 322 :=
  result_of_check row47.val profile9699690 row47.property

set_option maxHeartbeats 0 in
private def row53 : { p : Plan // check 53 329 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 9516677, 148773340920,
    0x7a4100f489016ecd01e90d02635102dd930357d803d21f044c5f04c6a40540e805bb2e06357206afb50729f607a439081e7f0898c4091306098d4a0a078b0a81ce0afc120b76540bf09c0c6adc0ce5240d5f640dd9ac0e53ee0ece320f48750fc2b6103cfa10b73c11318111abc712260a12a04b131a8e1394d2140f1814895c1503a1157de115f82816726d16ecaf1766f317e133185b7718d5bf000000,
    [(23, 30), (29, 11), (31, 12), (37, 43), (41, 22)], [2, 3, 5, 7, 11, 13], 27197,
    [(17, 25), (19, 14), (23, 30), (29, 11), (31, 12), (37, 43), (41, 22)], 393822210960449040⟩, by decide +kernel⟩

theorem LongQ53.longCert : LongCert 53 329 :=
  result_of_check row53.val profile9699690 row53.property

set_option maxHeartbeats 0 in
private def row59 : { p : Plan // check 59 344 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 3123629, 170176290360,
    0x11293a09027500dbaa1204df09de1a01b75012e0880ab9c40292fa13bc340b9568036ea61497de0c7114044a4c1573850d4cbe0525fb164f330e28690601a2172ad90f041206dd461806840fdfb807b8f318e22c10bb6408949c006dd411970d09704801497c1272ba0a4bee022527134e5e0b27970300cd142a050c034203dc7b1505b40cdeec04b82215e15a0dba980593cc16bd060e963c066f781798b00f71e6074b21187456104d8b0826c6000000,
    [(23, 18), (29, 57), (31, 40), (37, 8), (41, 36)], [2, 3, 5, 7, 11, 13], 509,
    [(17, 7), (19, 28), (23, 18), (29, 57), (31, 40), (37, 8), (41, 36)], 569983113542703630⟩, by decide +kernel⟩

theorem LongQ59.longCert : LongCert 59 344 :=
  result_of_check row59.val profile9699690 row59.property

set_option maxHeartbeats 0 in
private def row61 : { p : Plan // check 61 356 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 2544181, 185746103910,
    0x12ac540c08a60564ff181151116da20ac9f804264f16d29f102ef3098b4702e79a1593f10ef043084c9701a8ea1455410db193070de6006a3913168d0c72df05cf38187b8b11d7db0b3432049085173cdb10992b09f5870351d615fe2a0f5a7908b6d502132514bf7b0e1bce07782500d4751380c80cdd2106397318e5c712421a0b9e6d04fabf17a7161103690a5fbd03bc0f1668660fc4b909210d027d611529b10e860807e25e013eaf13eb010d475a06a3ac000000,
    [(23, 8), (29, 40), (31, 2), (37, 33), (41, 3)], [2, 3, 5, 7, 11, 13], 21661,
    [(17, 18), (19, 45), (23, 8), (29, 40), (31, 2), (37, 33), (41, 3)], 478099533957486210⟩, by decide +kernel⟩

theorem LongQ61.longCert : LongCert 61 356 :=
  result_of_check row61.val profile9699690 row61.property

set_option maxHeartbeats 0 in
private def row67 : { p : Plan // check 67 324 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 289543, 187138592880,
    0x188e9317cd23170bb4164a441588d514c7681405fa13448712831c11c1a911003c103ecf0f7d5e0ebbef0dfa830d39150c77a10bb6370af4c60a335a0971eb08b07a07ef0b072d9b066c2f05aabe04e94d0427e103667502a50301e3950122280060b618ef4a182dd8176c6b16aafd15e98b15281f1466b313a54212e3d11222651160f5109f860fde150f1ca60e5b3a0d99c90cd85f0c16eb0b557d0a941109d2a2091131084fc4078e5706cce4060b79054a0604889803c72b0305bc02444c0182dd00c16d000000,
    [(23, 35), (29, 37), (31, 13), (37, 29), (41, 18)], [2, 3, 5, 7, 11, 13], 19273,
    [(17, 4), (19, 60), (23, 35), (29, 37), (31, 13), (37, 29), (41, 18)], 424610997927745860⟩, by decide +kernel⟩

theorem LongQ67.longCert : LongCert 67 324 :=
  result_of_check row67.val profile9699690 row67.property

set_option maxHeartbeats 0 in
private def row71 : { p : Plan // check 71 331 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 2322461, 196201725540,
    0x1340750d30ea07215b0111cb1452400e42b608332502239b15640e0f54800944f20335681675db10664e0a56c30447341787ac11781d0b688f0559071899751289ea0c7a5f066ad1005b45139bb80d8c2b077ca2016d1014ad840e9dfa088e6d027edf15bf530fafc809a0380390ad16d12110c1930ab20604a27c17e2f011d35e0bc3d505b44818f4bb12e52f0cd5a106c61600b68b13f6f90de77107d7e301c8541508cc0ef93d08e9b202da25161a98100b0e09fb8003ebf2172c65111cdb0b0d4a04fdc0183e35122ea50c1f16060f8b000000,
    [(23, 34), (29, 49), (31, 55), (37, 48), (41, 26)], [2, 3, 5, 7, 11, 13], 10151,
    [(17, 46), (19, 15), (23, 34), (29, 49), (31, 55), (37, 48), (41, 26)], 673487713493003640⟩, by decide +kernel⟩

theorem LongQ71.longCert : LongCert 71 331 :=
  result_of_check row71.val profile9699690 row71.property

set_option maxHeartbeats 0 in
private def row73 : { p : Plan // check 73 323 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 1993087, 202906022430,
    0x141c7d0ee8ff09b57a0481fc189e7b136af30e37700903f403d07117ecef12b96d0d85e9085268031ee5173b631207e50cd46107a0e4026d601689de11565f0c22d806ef5901bbd415d85510a4d00b714c063dcd010a4f1526c90ff3490abfc7058c460058c31475420f41c30a0e3d04dabe18f73d13c3ba0e9039095cb70429371845b11312330ddeb408ab300377ab17942c1260a70d2d2807f9a102c62216e2a011af1c0c7b9f07481b02149d16311b10fd980bca17069693016311157f8f104c0c0b189005e50d00b18514ce040f9a860a6701053383000000,
    [(23, 54), (29, 68), (31, 33), (37, 2), (41, 57)], [2, 3, 5, 7, 11, 13], 11107,
    [(17, 43), (19, 50), (23, 54), (29, 68), (31, 33), (37, 2), (41, 57)], 478099533957486210⟩, by decide +kernel⟩

theorem LongQ73.longCert : LongCert 73 323 :=
  result_of_check row73.val profile9699690 row73.property

set_option maxHeartbeats 0 in
private def row79 : { p : Plan // check 79 336 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 5402359, 221903448750,
    0xb36e3166dc60854a9138b8d05727110a94d0290320dc71518fdfc0ae4df161bc20802a113398005206810574a023e2b0d751218abf40a92d615c9b907b09b12e77b04ce6410054601ec250d23091859eb0a40d01577b1075e94129579047c590fb33c019a210cd1071807e609eecc1525ab070c8f124371042a550f613401481a0c7ef917b5df099cc414d3a706ba8711f16c03d84f0f0f3000f6150c2cf71763db094aba14819c066885119f650386470ebd2a00a40c0bdaee1711d508f8b6142f98061680114d5f03343e0e6b210052040b88eb16bfce08a6b313dd8f05c47310fb5702e23a0e191d000000,
    [(23, 55), (29, 30), (31, 51), (37, 47), (41, 27)], [2, 3, 5, 7, 11, 13], 26989,
    [(17, 14), (19, 25), (23, 55), (29, 30), (31, 51), (37, 47), (41, 27)], 762877780618954770⟩, by decide +kernel⟩

theorem LongQ79.longCert : LongCert 79 336 :=
  result_of_check row79.val profile9699690 row79.property

set_option maxHeartbeats 0 in
private def row83 : { p : Plan // check 83 334 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 3973367, 237688466580,
    0xef18b0493141384a109262c1817bc0db943035acb124c5307eddf16df690c80f602228011140d06b59915a71e0b48ae00ea360fdbc4057d4b146eda0a10661901ed0ea37804450413368c08d81a17c9a60d6b2f030cbc11fe43079fd11691580c32e201d46f10c5f906678415590f0afa9a009c250f8daf052f3d1420c309c25118b3db0e556603f6f112e87c088a07177b910d1d1e02bea811b02f0751bd1643440be4d101865a1077e6061974150afc0aac88004e130f3f9a04e12613d2b509743c1865ca0e075203a8e2129a67083bf3172d800ccf0a0270971162210703ad15f5350b96bd0138441029d405cb5f14bcec0a5e75000000,
    [(23, 65), (29, 63), (31, 75), (37, 9), (41, 81)], [2, 3, 5, 7, 11, 13], 9407,
    [(17, 44), (19, 35), (23, 65), (29, 63), (31, 75), (37, 9), (41, 81)], 593714634097826010⟩, by decide +kernel⟩

theorem LongQ83.longCert : LongCert 83 334 :=
  result_of_check row83.val profile9699690 row83.property

set_option maxHeartbeats 0 in
private def row89 : { p : Plan // check 89 326 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 3487529, 251457759990,
    0x10361e071c3b1752570e3870051e901554ab0c3ac80320e71357010a3d1f01233c115959083f751875950f5baf0641cb1677e80d5e07044423147a3f0b605b024677127c970962b30048cd107eec076506179b270e8145056763159d7c0c83970369b7139fd10a85ee016c0a11a22908884618be600fa480068a9d16c0ba0da6d5048cf214c30e0ba92b028f4612c56309ab800091a010c7ba07add717e3f60eca1205b02f15e6490ccc6903b28413e89d0acebb01b4d911eafa08d1141907330fed4d06d3691709890defa504d5c1150bdd0bf1f902d818130e3509f45100da6b11108b07f6a7182cc40f12e105f8ff162f190d153803fb551431700b179001fda91233c50919e2000000,
    [(23, 31), (29, 43), (31, 23), (37, 77), (41, 76)], [2, 3, 5, 7, 11, 13], 4049,
    [(17, 21), (19, 75), (23, 31), (29, 43), (31, 23), (37, 77), (41, 76)], 540470837980564260⟩, by decide +kernel⟩

theorem LongQ89.longCert : LongCert 89 326 :=
  result_of_check row89.val profile9699690 row89.property

set_option maxHeartbeats 0 in
private def row97 : { p : Plan // check 97 333 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 4599853, 279254616240,
    0xd4f05014e030e9d05029c0a0feb0d03ea1111391505381612871806861913d51f07d4211523230922231671260a702a17bf2b0bbe32190d310d0c37010b380e5a3802593f0fa83d03a74110f64504f54712444a06434c13925107915114e05508df59162e5a0a2d5b177c5d0b7b6318ca650cc96700c8660e176a0216700f657303647510b37804b27812017b060081134f7f074e85149d88089c8815eb8b09ea8d1739900b389618879a0c869900859b0dd49d01d3a30f22a50321a61070a7046fab11beaf05bdaf130cb4070bb6145ab90859bb15a8bf09a7c316f6c10af5c81844c80c43c90042cf0d91ce0190d50edfd602deda102ddd042cdd117bdf057ae112c9e706c8e81417ea0816eb1565ef0964f316b3f60ab2fb1801fd0c00fb000000,
    [(23, 38), (29, 87), (31, 72), (37, 21), (41, 71)], [2, 3, 5, 7, 11, 13], 5263,
    [(17, 40), (19, 46), (23, 38), (29, 87), (31, 72), (37, 21), (41, 71)], 618722666058105840⟩, by decide +kernel⟩

theorem LongQ97.longCert : LongCert 97 333 :=
  result_of_check row97.val profile9699690 row97.property

set_option maxHeartbeats 0 in
private def row101 : { p : Plan // check 101 323 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 4129571, 283118715060,
    0xe893103c261124b8f0784c3160df10b472100804f0f09830442b312cbe1080512168e430bc7740100a10f89d104c301134c30088564170e940c47c30180f3100a2205435613cc820905b5178ee20cc815020143108a7605c3a4144cd4098606180f360d4865028196110ac70643f714cd280a0655188f860dc8b90301e6118b1706c447154d760a86a7190fd70e4906038238120b6807449815cdc80b06fa0040290ec95904028a128bb907c4e9164e1a0b874700c07a0f49ab0482d8130c0908453916ce6a0c079b0140ca0fc9fa05032c138c5c08c58a174ebd0c87eb01c11e104a4b05837e140caa0945de17cf0d0d083d02416c10ca9c0603d0148cff09c62f184f5f0d888c02c1bd114aee06841f150d4d0a467d18cfb10e08df03420f11cb3d070471158d9f0ac6cf000000,
    [(23, 22), (29, 7), (31, 88), (37, 71), (41, 69)], [2, 3, 5, 7, 11, 13], 15461,
    [(17, 6), (19, 16), (23, 22), (29, 7), (31, 88), (37, 71), (41, 69)], 584038136016003900⟩, by decide +kernel⟩

theorem LongQ101.longCert : LongCert 101 323 :=
  result_of_check row101.val profile9699690 row101.property

set_option maxHeartbeats 0 in
private def row103 : { p : Plan // check 103 325 9699690 1658880 82332360 83991240 p = true } :=
  ⟨⟨[(17, 1), (19, 1)], 376687, 284090495160,
    0x1854591758b2165d111561661465c0136a18126e701172cb1077240f7b7c0e7fd50d84300c888c0b8ce50a913c0995990899f5079e4d06a2a305a70104ab5903afb502b40d01b86200bcba1911151815731719c6161e2815227d1426d6132b2c122f881133e310383f0f3c930e40f00d454a0c499c0b4dfd0a52560956ad085b09075f5f0663bd056814046c6a0370c502752301797b007dd118d22f17d68516dadd15df3b14e39613e7ec12ec4311f0a110f4f70ff9530efdaa0e02030d06640c0ab60b0f100a136d0917c1081c1d0720780624d405292a042d830331d802363a013a8d003eeb18934617979e169bf315a04b14a4a713a8ff12ad5d11b1b310b60b0fba670ebec40dc31b0cc7740bcbd00ad02b09d48408d8dc07dd3506e19005e5e804ea4003ee9a02f2ef01f74e00fba7000000,
    [(23, 9), (29, 32), (31, 10), (37, 39), (41, 98)], [2, 3, 5, 7, 11, 13], 16327,
    [(17, 97), (19, 38), (23, 9), (29, 32), (31, 10), (37, 39), (41, 98)], 801881324701486260⟩, by decide +kernel⟩

theorem LongQ103.longCert : LongCert 103 325 :=
  result_of_check row103.val profile9699690 row103.property

end PrimeAP
end
