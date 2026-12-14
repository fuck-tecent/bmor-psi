import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedMass
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNumbers
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.FinishShape
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.RI.NarrowStripReduction
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

/-
Adapted from the Goldbach-Proofs contributors, Apache-2.0.
Sources at ef86c8cf0973cda7d79612cc4c2e2555dd69f720 are listed below.
The small conductor estimates here use CosetLograngeAp, as in
PrimeSquareMinusTwoUpperSieve. Local dispersion declarations are renamed.
-/


open TwinSwitch.Disp

section ReboundDispBulkDefs

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs
open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def bulkT (R S : ℕ) : Finset ℕ := (Icc (R*S) (4*(R*S))).filter Odd

def bulkSum (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
    ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then
      ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if t.Coprime u then
        β t * conj (β u) * g q t u i j else 0
    else 0

def jointZero (M q t u : ℕ) : ℂ :=
  ((M:ℂ) / ((q:ℂ)*t*u)) * bumpHat 0

def zero3bulk (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  bulkSum I β Q R S (fun q t u _ _ => jointZero M q t u)

def jointNZ (M H q t u i j : ℕ) : ℂ :=
  ((t:ℂ)*u)⁻¹ * ∑ h ∈ freqs H,
    (smoothPhase M 0 q i t u h / (q:ℂ)) *
      phaseInv (j*t) (i*u) (2*h*compDiv q i j)

def shortMarker (I : Finset ℕ) (n : ℕ) : ℂ := if n ∈ I then 1 else 0

structure BulkRange (I : Finset ℕ) (N Q R S : ℕ) : Prop where
  hsub : I ⊆ Icc N (2*N)
  hprime : ∀ i ∈ I, i.Prime
  hq : 3*Q < N
  ht : 4*(R*S) < N
  ht0 : 1 ≤ R*S

lemma BulkRange.coprime_q {I : Finset ℕ} {N Q R S i q : ℕ}
    (m : BulkRange I N Q R S) (hi : i ∈ I) (hq : q ∈ qWindow Q) : i.Coprime q := by
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
  exact (m.hprime i hi).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hq₁ ((lt_of_le_of_lt hq₂ m.hq).trans_le (mem_Icc.mp (m.hsub hi)).1))

lemma BulkRange.coprime_t {I : Finset ℕ} {N Q R S i t : ℕ}
    (m : BulkRange I N Q R S) (hi : i ∈ I) (ht : t ∈ Icc (R*S) (4*(R*S))) :
    i.Coprime t := by
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  exact (m.hprime i hi).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (m.ht0.trans ht₁)
      ((lt_of_le_of_lt ht₂ m.ht).trans_le (mem_Icc.mp (m.hsub hi)).1))

lemma BulkRange.coprime_pair {I : Finset ℕ} {N Q R S i j : ℕ}
    (m : BulkRange I N Q R S) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) : i.Coprime j :=
  (Nat.coprime_primes (m.hprime i hi) (m.hprime j hj)).mpr hne

lemma joint_poisson_split (M H q t u i j : ℕ) :
    ((M/((q*t*u:ℕ):ℝ) : ℝ) : ℂ) * ∑ h ∈ Icc (-(H:ℤ)) (H:ℤ),
      bumpHat ((h:ℝ)*M/((q*t*u:ℕ):ℝ)) * eC (-(h:ℝ)*0/((q*t*u:ℕ):ℝ)) *
      eC (2*(h:ℝ)/(((q*t*u:ℕ):ℝ)*i)) *
      eC (2*(h:ℝ)*compDiv q i j*WeakChen17693.rChen_zmodInvNat (i*u) (j*t)/((i:ℝ)*u)) =
      jointZero M q t u + M * jointNZ M H q t u i j := by
  have hzero : (0:ℤ) ∈ Icc (-(H:ℤ)) H := by simp
  rw [← add_sum_erase _ _ hzero, mul_add]
  unfold jointZero jointNZ freqs
  congr 1
  · simp [eC_zero]
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun h _ => ?_
    simp only [smoothPhase, phaseInv, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul,
      Nat.cast_mul, Int.cast_mul, Int.cast_ofNat]
    ring

end
end TwinSwitch.RChenDisp

end ReboundDispBulkDefs

section ReboundDispS2Defs

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Defs
open Finset SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

def dispLow (I : Finset ℕ) (L d m : ℕ) : ℂ :=
  if hd : d = 0 then 0
  else
    letI : NeZero d := ⟨hd⟩
    lowRow I L d m

def proj (I : Finset ℕ) (L q i : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    classPartial I (· ≤ L) (i : ZMod q)

lemma dispLow_eq (I : Finset ℕ) (L d m : ℕ) [NeZero d] :
    dispLow I L d m = lowRow I L d m := by
  rw [dispLow,dite_eq_right (NeZero.ne d)]

lemma proj_eq (I : Finset ℕ) (L q i : ℕ) [NeZero q] :
    proj I L q i = classPartial I (· ≤ L) (i : ZMod q) := by
  rw [proj,dite_eq_right (NeZero.ne q)]

def s2Coeff (I : Finset ℕ) (L q s i : ℕ) : ℂ :=
  ((q.totient : ℂ) / ((q*s).totient : ℂ)) * conj (proj I L q i)

def mixedTwo (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ m ∈ Icc 1 (3*M), bumpC ((m : ℝ)/M) *
      ((∑ r ∈ T, β r * countRow I (q*r) m) *
        conj (∑ s ∈ T, β s * dispLow I L (q*s) m))

def zeroTwo (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, β r * conj (β s) *
      ((M : ℂ) / (q*r) * bumpHat 0 * ((q.totient : ℂ) / ((q*s).totient : ℂ)) *
        ∑ i ∈ I, conj (proj I L q i))

def fixedZero2 (I T : Finset ℕ) (β : ℕ → ℂ) (Q M L : ℕ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
    ∑ r ∈ T, ∑ s ∈ T, if Nat.Coprime r s then
      β r * conj (β s) *
        ((M : ℂ) / (q*r*s) * bumpHat 0 * ∑ i ∈ I, conj (proj I L q i))
      else 0

end
end TwinSwitch.RChenDisp

end ReboundDispS2Defs

section ReboundDispS3

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS3
open Finset BigOperators SwitchSqrt
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def jointCount (N M : ℕ) (q r s i j : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 N).filter (fun m : ℕ =>
    (m*i) ≡ 2 [MOD q*r] ∧ (m*j) ≡ 2 [MOD q*s]), bumpC ((m : ℝ)/M)

lemma coprime_left_of_mul_modEq_two {m n q : ℕ} (hq : 0 < q) (hodd : Odd q)
    (h : m*n ≡ 2 [MOD q]) : Nat.Coprime m q := by
  let : NeZero q := ⟨hq.ne'⟩
  have h₂ : IsUnit ((2 : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_two_left.mpr hodd)
  have he : ((m*n : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul] at he
  exact (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left (he.symm ▸ h₂))

lemma short_congruence_of_joint {m q r s i j : ℕ} (hq : 0 < q) (hqodd : Odd q)
    (h₁ : m*i ≡ 2 [MOD q*r]) (h₂ : m*j ≡ 2 [MOD q*s]) : i ≡ j [MOD q] := by
  have h₁q := h₁.of_dvd (dvd_mul_right q r)
  have h₂q := h₂.of_dvd (dvd_mul_right q s)
  exact Nat.ModEq.cancel_left_of_coprime (coprime_left_of_mul_modEq_two hq hqodd h₁q).symm.gcd_eq_one
    (h₁q.trans h₂q.symm)

lemma jointCount_eq_zero_of_ne {N M q r s i j : ℕ} (hq : 0 < q) (hqodd : Odd q)
    (hij : ¬ i ≡ j [MOD q]) : jointCount N M q r s i j = 0 := by
  unfold jointCount
  rw [show (Icc 1 N).filter (fun m : ℕ => (m*i) ≡ 2 [MOD q*r] ∧ (m*j) ≡ 2 [MOD q*s]) = ∅ by
    apply Finset.filter_eq_empty_iff.mpr
    intro m _ hm
    exact hij (short_congruence_of_joint hq hqodd hm.1 hm.2), Finset.sum_empty]

lemma countRow_indicator (I : Finset ℕ) (d m : ℕ) :
    countRow I d m = ∑ n ∈ I, if m*n ≡ 2 [MOD d] then (1 : ℂ) else 0 := by
  unfold countRow
  exact card_eq_sum_indicators I _

lemma conj_countRow (I : Finset ℕ) (d m : ℕ) :
    (starRingEnd ℂ) (countRow I d m) = countRow I d m := by
  simp [countRow]

lemma jointCount_eq_product_count (I : Finset ℕ) (q r s N M : ℕ) :
    (∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) * countRow I (q*r) m * countRow I (q*s) m) =
      ∑ i ∈ I, ∑ j ∈ I, jointCount N M q r s i j := by
  classical
  simp only [countRow_indicator, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold jointCount
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h₁ : m*j ≡ 2 [MOD q*r] <;> by_cases h₂ : m*i ≡ 2 [MOD q*s] <;> simp [h₁,h₂]

lemma sum_s3_expand (I T : Finset ℕ) (β : ℕ → ℂ) (q N M : ℕ) :
    (∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) *
        ((∑ r ∈ T, β r * countRow I (q*r) m) *
          (starRingEnd ℂ) (∑ s ∈ T, β s * countRow I (q*s) m))) =
      ∑ r ∈ T, ∑ s ∈ T, (β r * (starRingEnd ℂ) (β s)) *
        ∑ i ∈ I, ∑ j ∈ I, jointCount N M q r s i j := by
  classical
  simp_rw [lin_comb_expand, conj_countRow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  calc _ = (β r * (starRingEnd ℂ) (β s)) *
      ∑ m ∈ Icc 1 N, bumpC ((m : ℝ)/M) * countRow I (q*r) m * countRow I (q*s) m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = _ := by rw [jointCount_eq_product_count]; simp only [Finset.mul_sum]

 
lemma totient_shared_factor {q r s : ℕ} (hq : 0 < q) (hrs : Nat.Coprime r s) :
    q.totient * (q*r*s).totient = (q*r).totient * (q*s).totient := by
  have hφ := Nat.totient_gcd_mul_totient_mul (q*r) (q*s)
  have hg : (q*r).gcd (q*s) = q := by rw [Nat.gcd_mul_left, hrs.gcd_eq_one, mul_one]
  have hm : (q*r)*(q*s) = q*(q*r*s) := by ring
  rw [hg, hm, Nat.totient_mul_of_dvd (show q ∣ q*r*s from ⟨r*s, by ring⟩)] at hφ
  apply Nat.eq_of_mul_eq_mul_left hq
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hφ

end
end TwinSwitch.RChenDisp

end ReboundDispS3

section ReboundDispScales

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales
open Filter

namespace TwinSwitch.RChenDisp

noncomputable def truncationOne (Y : ℝ) (M Q R S : ℕ) : ℕ :=
  ⌊Y * Q * ((R * S : ℕ) : ℝ) / M⌋₊

noncomputable def truncationTwo (Y : ℝ) (M Q R S : ℕ) : ℕ :=
  ⌊Y * Q * ((R * S : ℕ) : ℝ)^2 / M⌋₊

structure ScaleBounds (x margin Y : ℝ) (M N Q R S : ℕ) : Prop where
  eTwo : RChenETwo.Ranges x Y (x^(margin/8)) M N Q R S (truncationTwo Y M Q R S)
  q_lt : 3 * Q < N
  rs_lt : 4 * (R * S) < N
  hOne_lt : 4 * truncationOne Y M Q R S < N
  poissonOne : 12 * (Q : ℝ) * ((R * S : ℕ) : ℝ) /
    (((truncationOne Y M Q R S : ℝ) + 1) * M) ≤ 12 / Y
  poissonTwo : 48 * (Q : ℝ) * ((R * S : ℕ) : ℝ)^2 /
    (((truncationTwo Y M Q R S : ℝ) + 1) * M) ≤ 48 / Y
  eOne : (R : ℝ) * S * (N : ℝ)^(3/2 : ℝ) ≤ x^(1-1/20 : ℝ)
  saving : x^(1/10^10 : ℝ) * Real.sqrt (Y / x^(margin/8)) ≤ x^(-(margin/40))

private lemma power_budget {x a b C : ℝ} (hx : 1 ≤ x)
    (hlarge : 2000000 ≤ x^(1/10^9 : ℝ)) (hC : C < 2000000)
    (hab : a + 1/10^9 ≤ b) : C * x^a < x^b := by
  have hx0 := zero_lt_one.trans_le hx
  calc
    C * x^a < x^(1/10^9 : ℝ) * x^a :=
      mul_lt_mul_of_pos_right (hC.trans_le hlarge) (Real.rpow_pos_of_pos hx0 _)
    _ = x^(a + 1/10^9 : ℝ) := by rw [Real.rpow_add hx0, mul_comm]
    _ ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx hab

private lemma floor_ratio {Y M U C : ℝ} (hY : 0 < Y) (hM : 0 < M) (hC : 0 ≤ C) :
    C * U / (((⌊Y * U / M⌋₊ : ℕ) : ℝ) + 1) / M ≤ C / Y := by
  have hF : (0 : ℝ) < ((⌊Y * U / M⌋₊ : ℕ) : ℝ) + 1 := by positivity
  have h := (div_lt_iff₀ hM).mp (Nat.lt_floor_add_one (Y * U / M))
  rw [div_le_iff₀ hM, div_le_iff₀ hF, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ hY]
  calc
    C * U * Y = C * (Y * U) := by ring
    _ ≤ C * ((((⌊Y * U / M⌋₊ : ℕ) : ℝ) + 1) * M) := mul_le_mul_of_nonneg_left h.le hC
    _ = _ := by ring

theorem truncation_saving {x margin Y : ℝ} (hx : 1 ≤ x)
    (hmargin : (1/10^8 : ℝ) ≤ margin) (hY : Y ≤ x^(margin/100)) :
    x^(1/10^10 : ℝ) * Real.sqrt (Y / x^(margin/8)) ≤ x^(-(margin/40)) := by
  have hx0 := zero_lt_one.trans_le hx
  calc
    _ ≤ x^(1/10^10 : ℝ) * Real.sqrt (x^(margin/100) / x^(margin/8)) := by gcongr
    _ = x^(1/10^10+(margin/100-margin/8)*(1/2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0, ← Real.rpow_mul hx0.le,
        ← Real.rpow_add hx0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hmargin])

set_option maxHeartbeats 2500000 in
 
theorem scales_of_large {x margin t q r s Y : ℝ} {M N Q R S : ℕ}
    (hx : 1 ≤ x) (hlarge : 2000000 ≤ x^(1/10^9 : ℝ))
    (hmargin : (1/10^8 : ℝ) ≤ margin) (htl : 9/20 ≤ t) (htu : t ≤ 49/100)
    (shape : Sieve.AnalyticShape margin t q r s)
    (hm : 1 ≤ M) (hn : 1 ≤ N) (hq : 1 ≤ Q) (hr : 1 ≤ R) (hs : 1 ≤ S)
    (hNlo : x^t/2 ≤ (N : ℝ)) (hNhi : (N : ℝ) ≤ 2*x^t)
    (hNMlo : x/3 ≤ (N : ℝ)*M)
    (hQ : (Q : ℝ) ≤ 2*x^q) (hR : (R : ℝ) ≤ 2*x^r) (hS : (S : ℝ) ≤ 2*x^s)
    (hY : 1 ≤ Y) (hYhi : Y ≤ x^(margin/100)) :
    ScaleBounds x margin Y M N Q R S := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hm0 : 0 < (M : ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast hn
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hmargin0 : 0 < margin := by linarith
  have hshort := shape.short
  have hthird := shape.third
  have hspec8 := shape.firstSpectral
  have hspec5 := shape.secondSpectral
  have hrs_exp : r + s ≤ 1/2 - 3*t/5 := by
    linarith [shape.q_nonneg]
  let T : ℝ := ↑(R * S : ℕ)
  have hT : T ≤ 4*x^(r+s) := by
    calc
      T = (R : ℝ)*S := by exact Nat.cast_mul R S
      _ ≤ (2*x^r)*(2*x^s) := by gcongr
      _ = _ := by rw [Real.rpow_add hx0]; ring
  have hT2 : T^2 ≤ 16*x^(2*(r+s)) := by
    calc
      T^2 ≤ (4*x^(r+s))^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        ring_nf
  have hN2 : (N : ℝ)^2 ≤ 4*x^(2*t) := by
    calc
      (N : ℝ)^2 ≤ (2*x^t)^2 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        ring_nf
  have hYQ : Y*(Q : ℝ) ≤ 2*x^(margin/100+q) := by
    calc
      Y*(Q : ℝ) ≤ x^(margin/100)*(2*x^q) := by gcongr
      _ = _ := by rw [Real.rpow_add hx0]; ring
  have hXM : x ≤ 3*((N : ℝ)*M) := by linarith only [hNMlo]
  have hXM2 : x^2 ≤ 9*((N : ℝ)*M)^2 := by
    calc
      x^2 ≤ (3*((N : ℝ)*M))^2 := by gcongr
      _ = _ := by ring
  have hq_lt : 3*Q < N := by
    have h : 3*(Q : ℝ) < N := calc
      3*(Q : ℝ) ≤ 6*x^q := by linarith only [hQ]
      _ < x^t/2 := by
        have hb := power_budget hx hlarge (C := 12) (a := q) (b := t)
          (by norm_num) (by linarith)
        linarith only [hb]
      _ ≤ _ := hNlo
    exact_mod_cast h
  have hrs_lt : 4*(R*S) < N := by
    have h : 4*T < N := calc
      4*T ≤ 16*x^(r+s) := by linarith only [hT]
      _ < x^t/2 := by
        have hb := power_budget hx hlarge (C := 32) (a := r+s) (b := t)
          (by norm_num) (by linarith)
        linarith only [hb]
      _ ≤ _ := hNlo
    dsimp [T] at h
    exact_mod_cast h
  have hh1 : (truncationOne Y M Q R S : ℝ) ≤ Y*Q*T/M :=
    Nat.floor_le (by positivity)
  have hh2 : (truncationTwo Y M Q R S : ℝ) ≤ Y*Q*T^2/M :=
    Nat.floor_le (by positivity)
  have hh1_lt : 4*truncationOne Y M Q R S < N := by
    have hb : 12*(Y*Q)*T < x := calc
      12*(Y*Q)*T ≤ 12*(2*x^(margin/100+q))*(4*x^(r+s)) := by gcongr
      _ = 96*x^((margin/100+q)+(r+s)) := by
        rw [Real.rpow_add hx0 (margin/100+q) (r+s)]
        ring
      _ < x := by
        simpa only [Real.rpow_one] using
          power_budget hx hlarge (C := 96) (a := (margin/100+q)+(r+s)) (b := 1)
            (by norm_num) (by linarith only [hshort, hrs_exp, htu, hmargin0])
    have h : 4*(truncationOne Y M Q R S : ℝ) < N := calc
      4*(truncationOne Y M Q R S : ℝ) ≤ 4*(Y*Q*T/M) := by linarith only [hh1]
      _ < (N : ℝ) := by
        rw [← mul_div_assoc, div_lt_iff₀ hm0]
        linarith only [hb, hXM]
    exact_mod_cast h
  have hnlo : x^(3/10 : ℝ) ≤ N := by
    have hb := power_budget hx hlarge (C := 2) (a := 3/10) (b := t)
      (by norm_num) (by linarith)
    linarith only [hb, hNlo]
  have hNgt : 1 < N := by omega
  have hnhi : (N : ℝ) ≤ x := hNhi.trans (by
    simpa only [Real.rpow_one] using
      (power_budget hx hlarge (C := 2) (a := t) (b := 1)
        (by norm_num) (by linarith only [htu])).le)
  have htlo (hH : 1 ≤ truncationTwo Y M Q R S) : x^(16/1000 : ℝ) ≤ T^2/2 := by
    have hH' : (1 : ℝ) ≤ truncationTwo Y M Q R S := by exact_mod_cast hH
    have hM : (M : ℝ) ≤ Y*Q*T^2 := by
      simpa only [one_mul] using (le_div_iff₀ hm0).mp (hH'.trans hh2)
    have hb : x ≤ 12*x^(t+(margin/100+q))*T^2 := calc
      x ≤ 3*((N : ℝ)*M) := hXM
      _ ≤ 3*((N : ℝ)*(Y*Q*T^2)) := by gcongr
      _ ≤ 3*((2*x^t)*((2*x^(margin/100+q))*T^2)) := by gcongr
      _ = _ := by rw [Real.rpow_add hx0 t (margin/100+q)]; ring
    have hp : 24*x^((t+(margin/100+q))+16/1000) ≤ x := by
      simpa only [Real.rpow_one] using
        (power_budget hx hlarge (C := 24) (a := (t+(margin/100+q))+16/1000) (b := 1)
          (by norm_num) (by linarith only [hshort, htu, hmargin0])).le
    rw [Real.rpow_add hx0 (t+(margin/100+q)) (16/1000)] at hp
    have hprod : (12*x^(t+(margin/100+q)))*(2*x^(16/1000 : ℝ)) ≤
        (12*x^(t+(margin/100+q)))*T^2 := by
      calc
        _ = 24*(x^(t+(margin/100+q))*x^(16/1000 : ℝ)) := by ring
        _ ≤ x := hp
        _ ≤ _ := hb
    have h := (mul_le_mul_iff_of_pos_left (by positivity : 0 < 12*x^(t+(margin/100+q)))).mp hprod
    linarith only [h]
  have hthi : 16*T^2 ≤ x := calc
    16*T^2 ≤ 256*x^(2*(r+s)) := by linarith only [hT2]
    _ ≤ _ := by
      simpa only [Real.rpow_one] using
        (power_budget hx hlarge (C := 256) (a := 2*(r+s)) (b := 1)
          (by norm_num) (by linarith only [hrs_exp, htl])).le
  have hgap : 768*Y*N ≤ (M : ℝ) := by
    have hb : 2304*Y*(N : ℝ)^2 ≤ x := calc
      2304*Y*(N : ℝ)^2 ≤ 2304*x^(margin/100)*(4*x^(2*t)) := by gcongr
      _ = 9216*x^(margin/100+2*t) := by rw [Real.rpow_add hx0]; ring
      _ ≤ _ := by
        simpa only [Real.rpow_one] using
          (power_budget hx hlarge (C := 9216) (a := margin/100+2*t) (b := 1)
            (by norm_num) (by linarith only [hthird, hmargin, shape.s_nonneg])).le
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    calc
      _ = (2304*Y*(N : ℝ)^2)/3 := by ring
      _ ≤ x/3 := by linarith only [hb]
      _ ≤ (N : ℝ)*M := hNMlo
      _ = _ := by ring
  let Z : ℝ := x^(margin/8)
  have hZ : 0 < Z := Real.rpow_pos_of_pos hx0 _
  have hyz : Y ≤ Z := hYhi.trans
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have hnsz : (N : ℝ)*S*Z ≤ M := by
    have hb : 3*(N : ℝ)^2*S*Z ≤ x := calc
      3*(N : ℝ)^2*S*Z ≤ 3*(4*x^(2*t))*(2*x^s)*Z := by gcongr
      _ = 24*x^(2*t+s+margin/8) := by
        dsimp [Z]
        rw [Real.rpow_add hx0, Real.rpow_add hx0]
        ring
      _ ≤ _ := by
        simpa only [Real.rpow_one] using
          (power_budget hx hlarge (C := 24) (a := 2*t+s+margin/8) (b := 1)
            (by norm_num) (by linarith only [hthird, hmargin])).le
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    calc
      _ = (3*(N : ℝ)^2*S*Z)/3 := by ring
      _ ≤ x/3 := by linarith only [hb]
      _ ≤ (N : ℝ)*M := hNMlo
      _ = _ := by ring
  have h8 : (Q : ℝ)*(R : ℝ)^8*(S : ℝ)^7*Z^2 ≤ (M : ℝ)^2*N := by
    have hb : 9*((Q : ℝ)*(R : ℝ)^8*(S : ℝ)^7*Z^2)*(N : ℝ) ≤ x^2 := calc
      _ ≤ 9*((2*x^q)*(2*x^r)^8*(2*x^s)^7*Z^2)*(2*x^t) := by gcongr
      _ = 1179648*x^(q+8*r+7*s+margin/4+t) := by
        dsimp [Z]
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx0.le,
          ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        have hz : margin / 8 * 2 = margin / 4 := by ring
        rw [hz, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0,
          Real.rpow_add hx0]
        ring_nf
      _ ≤ _ := by
        rw [← Real.rpow_natCast x 2]
        exact (power_budget hx hlarge (by norm_num) (by linarith)).le
    apply (mul_le_mul_iff_of_pos_right hn0).mp
    calc
      _ = (9*((Q : ℝ)*(R : ℝ)^8*(S : ℝ)^7*Z^2)*(N : ℝ))/9 := by ring
      _ ≤ x^2/9 := by linarith only [hb]
      _ ≤ (9*((N : ℝ)*M)^2)/9 := by linarith only [hXM2]
      _ = _ := by ring
  have hSQ : Real.sqrt S ≤ 2*x^(s/2) := by
    rw [Real.sqrt_eq_rpow]
    calc
      (S : ℝ)^(1/2 : ℝ) ≤ (2*x^s)^(1/2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hS (by norm_num)
      _ = (2 : ℝ)^(1/2 : ℝ)*x^(s/2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1/2 : ℝ) ≤ 1)
  have h5 : (Q : ℝ)*(R : ℝ)^5*(S : ℝ)^4*Real.sqrt S*Z^2 ≤ (M : ℝ)^2 := by
    have hb : 9*((Q : ℝ)*(R : ℝ)^5*(S : ℝ)^4*Real.sqrt S*Z^2)*(N : ℝ)^2 ≤ x^2 := calc
      _ ≤ 9*((2*x^q)*(2*x^r)^5*(2*x^s)^4*(2*x^(s/2))*Z^2)*(4*x^(2*t)) := by gcongr
      _ = 73728*x^(q+5*r+4*s+s/2+margin/4+2*t) := by
        dsimp [Z]
        rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx0.le,
          ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_mul_natCast hx0.le]
        push_cast
        have hz : margin / 8 * 2 = margin / 4 := by ring
        rw [hz, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hx0,
          Real.rpow_add hx0, Real.rpow_add hx0]
        ring_nf
      _ ≤ _ := by
        rw [← Real.rpow_natCast x 2]
        exact (power_budget hx hlarge (by norm_num) (by linarith)).le
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (N : ℝ)^2)).mp
    calc
      _ = (9*((Q : ℝ)*(R : ℝ)^5*(S : ℝ)^4*Real.sqrt S*Z^2)*(N : ℝ)^2)/9 := by ring
      _ ≤ x^2/9 := by linarith only [hb]
      _ ≤ (9*((N : ℝ)*M)^2)/9 := by linarith only [hXM2]
      _ = _ := by ring
  have hE1 : (R : ℝ)*S*(N : ℝ)^(3/2 : ℝ) ≤ x^(1-1/20 : ℝ) := by
    have hN32 : (N : ℝ)^(3/2 : ℝ) ≤ 4*x^(3*t/2) := calc
      _ ≤ (2*x^t)^(3/2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNhi (by norm_num)
      _ = (2 : ℝ)^(3/2 : ℝ)*x^(3*t/2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3/2 : ℝ) ≤ (2 : ℕ))
        norm_num [Real.rpow_natCast] at hb
        exact hb
    rw [← Nat.cast_mul]
    calc
      T*(N : ℝ)^(3/2 : ℝ) ≤ (4*x^(r+s))*(4*x^(3*t/2)) := by gcongr
      _ = 16*x^(r+s+3*t/2) := by rw [Real.rpow_add hx0 (r+s) (3*t/2)]; ring
      _ ≤ _ := (power_budget hx hlarge (by norm_num) (by linarith)).le
  refine ⟨⟨hm, hNgt, hq, hr, hs, hY, hyz, hnlo, hnhi, by omega, htlo, hthi, hh2,
    hgap, hnsz, h8, h5⟩, hq_lt, hrs_lt, hh1_lt, ?_, ?_, hE1,
    truncation_saving hx hmargin hYhi⟩
  · have h := floor_ratio (U := (Q : ℝ)*T) (C := 12) hY0 hm0 (by norm_num)
    simpa only [truncationOne, T, mul_assoc, div_div] using h
  · have h := floor_ratio (U := (Q : ℝ)*T^2) (C := 48) hY0 hm0 (by norm_num)
    simpa only [truncationTwo, T, mul_assoc, div_div] using h

theorem scales (margin : ℝ) (hmargin : (1/10^8 : ℝ) ≤ margin) :
    ∀ᶠ X : ℕ in atTop, ∀ {t q r s Y : ℝ} {M N Q R S : ℕ},
      9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape margin t q r s →
      1 ≤ M → 1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      (X : ℝ)/3 ≤ (N : ℝ)*M → (N : ℝ)*M ≤ 3*(X : ℝ) →
      (Q : ℝ) ≤ 2*(X : ℝ)^q → (R : ℝ) ≤ 2*(X : ℝ)^r → (S : ℝ) ≤ 2*(X : ℝ)^s →
      1 ≤ Y → Y ≤ (X : ℝ)^(margin/100) → ScaleBounds (X : ℝ) margin Y M N Q R S := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/10^9)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hpow.eventually (eventually_ge_atTop (2000000 : ℝ))] with X hX hlarge
  intro t q r s Y M N Q R S htl htu shape hm hn hq hr hs hNlo hNhi hNMlo _ hQ hR hS hY hYhi
  exact scales_of_large (by exact_mod_cast hX) hlarge hmargin htl htu shape hm hn hq hr hs
    hNlo hNhi hNMlo hQ hR hS hY hYhi

theorem log_le_power (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ)^C ≤ (X : ℝ)^ε := by
  have h : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ C‖ ≤ 1 * ‖x ^ ε‖ :=
    (isLittleO_log_rpow_rpow_atTop C hε).def one_pos
  have h' : ∀ᶠ x : ℝ in atTop, Real.log x ^ C ≤ x ^ ε := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (0 : ℝ), h] with x hlog hx hb
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlog) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx _), one_mul] using hb
  exact tendsto_natCast_atTop_atTop.eventually h'

theorem log_truncation (C margin : ℝ) (hC : 0 ≤ C) (hmargin : 0 < margin) :
    ∀ᶠ X : ℕ in atTop,
      1 ≤ Real.log (X : ℝ)^C ∧ Real.log (X : ℝ)^C ≤ (X : ℝ)^(margin/100) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    log_le_power C (margin/100) (by positivity)] with X hX hhi
  exact ⟨Real.one_le_rpow hX hC, hhi⟩

theorem power_saving_log (δ A : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)^(-δ) ≤ Real.log (X : ℝ)^(-A) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), log_le_power A δ hδ] with X hX hb
  have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hX0 := zero_lt_one.trans hX'
  have hlog := Real.log_pos hX'
  rw [Real.rpow_neg hX0.le, Real.rpow_neg hlog.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hlog _) hb

theorem truncation_saving_log (margin A : ℝ) (hmargin : (1/10^8 : ℝ) ≤ margin) :
    ∀ᶠ X : ℕ in atTop, ∀ {Y : ℝ}, Y ≤ (X : ℝ)^(margin/100) →
      (X : ℝ)^(1/10^10 : ℝ) * Real.sqrt (Y / (X : ℝ)^(margin/8)) ≤
        Real.log (X : ℝ)^(-A) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    power_saving_log (margin/40) A (by linarith only [hmargin])] with X hX hsave
  intro Y hY
  exact (truncation_saving (by exact_mod_cast hX) hmargin hY).trans hsave

end TwinSwitch.RChenDisp

end ReboundDispScales

section ReboundDispLowAssemble

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispLowAssemble
open Filter Finset Dyadic2k.RI
open scoped Classical

namespace TwinSwitch.RChenDisp

private theorem divisors_card_mono {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.divisors.card ≤ n.divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd hn h)

private theorem norm_three_divisor_majorant (X D₁ D₂ D₃ B : ℕ)
    (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (f : ℕ → ℂ) (E : ℝ)
    (hX : 1 ≤ X) (hD : D₁*D₂*D₃ ≤ X) (hE : 0 ≤ E)
    (ha : ∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B)
    (hb : ∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B)
    (hf : ∀ d ∈ Icc 1 X, ‖f d‖ ≤ E/(d.totient : ℝ)) :
    ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      a u * b v w * f (u*v*w)‖ ≤
      E * (2 * (1 + Real.log (X : ℝ))^(2^(2*B+2)+1 : ℕ)) := by
  let T := oddModuli D₁ ×ˢ (oddModuli D₂ ×ˢ oddModuli D₃)
  let prod (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2
  have hmap (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : prod p ∈ Icc 1 X := by
    obtain ⟨hu, hvw⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    have hu' := mem_Icc.mp (mem_filter.mp hu).1
    have hv' := mem_Icc.mp (mem_filter.mp hv).1
    have hw' := mem_Icc.mp (mem_filter.mp hw).1
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hu'.1 hv'.1) hw'.1,
      (Nat.mul_le_mul (Nat.mul_le_mul hu'.2 hv'.2) hw'.2).trans hD⟩
  have hcard (d : ℕ) (hd : d ∈ Icc 1 X) :
      (T.filter (fun p => prod p = d)).card ≤ d.divisors.card^2 := by
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    rw [pow_two, ← card_product]
    apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
    · intro p hp
      have h := (mem_filter.mp hp).2
      change (p.1,p.2.1) ∈ d.divisors ×ˢ d.divisors
      simp only [mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨p.2.1*p.2.2, by rw [← h]; simp [prod, mul_assoc]⟩, hd0⟩,
        ⟨⟨p.1*p.2.2, by rw [← h]; simp [prod, mul_left_comm, mul_assoc]⟩, hd0⟩⟩
    · rintro ⟨u,v,w⟩ hp ⟨u',v',w'⟩ hp' h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have he : u*v*w = u*v*w' :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      have hpos : 0 < u*v := by
        have hdp : 0 < u*v*w := (mem_Icc.mp (hmap (u,v,w) (mem_filter.mp hp).1)).1
        exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hdp)
      have hw := Nat.eq_of_mul_eq_mul_left hpos he
      rw [hw]
  have hpt (p : ℕ × ℕ × ℕ) (hp : p ∈ T) :
      ‖a p.1 * b p.2.1 p.2.2 * f (prod p)‖ ≤
        E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient := by
    have hd := hmap p hp
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    have hu : p.1 ∣ prod p := ⟨p.2.1*p.2.2, by simp [prod, mul_assoc]⟩
    have hvw : p.2.1*p.2.2 ∣ prod p := ⟨p.1, by dsimp [prod]; ring⟩
    have ha' : ‖a p.1‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (ha _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hu) _)
    have hb' : ‖b p.2.1 p.2.2‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (hb _ _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hvw) _)
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((prod p).divisors.card : ℝ)^B * ((prod p).divisors.card : ℝ)^B *
          (E/(prod p).totient) := by gcongr; exact hf _ hd
      _ = _ := by rw [two_mul, pow_add]; ring
  have hprod :
      (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        a u * b v w * f (u*v*w)) = ∑ p ∈ T, a p.1*b p.2.1 p.2.2*f (prod p) := by
    simp only [T, prod, sum_product]
  rw [hprod]
  calc
    _ ≤ ∑ p ∈ T, E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = ∑ d ∈ Icc 1 X, ∑ _p ∈ T.filter (fun p => prod p = d),
        E*(d.divisors.card : ℝ)^(2*B)/d.totient := by
      rw [← sum_fiberwise_of_maps_to hmap]
      exact sum_congr rfl fun d _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ ∑ d ∈ Icc 1 X, E*((d.divisors.card : ℝ)^(2*B+2)/d.totient) := by
      apply sum_le_sum
      intro d hd
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((d.divisors.card : ℝ)^2) * (E*(d.divisors.card : ℝ)^(2*B)/d.totient) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd) (by positivity)
        _ = _ := by rw [pow_add]; ring
    _ = E * (∑ d ∈ Icc 1 X, (d.divisors.card : ℝ)^(2*B+2)/d.totient) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le _ _ hX) hE

private lemma long_ge_sqrt {X N U : ℕ} (hX : 1 ≤ X)
    (hh : 6 ≤ (X : ℝ)^(1/100 : ℝ))
    (hN : (N : ℝ) ≤ 2*(X : ℝ)^(49/100 : ℝ)) (hprod : X ≤ 3*(N*U)) :
    (X : ℝ)^(1/2 : ℝ) ≤ U := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : (X : ℝ) ≤ 6*((X : ℝ)^(49/100 : ℝ))*(U : ℝ) := calc
    _ ≤ 3*((N : ℝ)*U) := by exact_mod_cast hprod
    _ = (3*(N : ℝ))*(U : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hN]) (by positivity)
  have h2 : 6*(X : ℝ)^(49/100 : ℝ)*(X : ℝ)^(1/2 : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^(1/100 : ℝ)*(X : ℝ)^(49/100 : ℝ)*(X : ℝ)^(1/2 : ℝ) := by gcongr
    _ = (X : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
    _ = _ := Real.rpow_one _
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 6*(X : ℝ)^(49/100 : ℝ))).mp (h2.trans h1)

set_option maxHeartbeats 1400000 in
theorem norm_lowRect_three (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (N U V D₁ D₂ D₃ L : ℕ) (I : Finset ℕ),
        (N : ℝ) ≤ 2*(X : ℝ)^(49/100 : ℝ) →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        I ⊆ Ioc N (2*N) → D₁*D₂*D₃ ≤ X → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
            a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  let J : ℕ := 2^(2*B+2)+1
  let P : ℕ := A+J+2*C
  have hP : 0 < (P : ℝ) := by
    exact_mod_cast (show 0 < P by dsimp [P, J]; positivity)
  obtain ⟨K₀, U₀, hK₀, hU₀, hSW⟩ :=
    norm_lowRect_siegelWalfisz (P : ℝ) ((2*C+2 : ℕ) : ℝ) hP (by positivity)
  let K₁ : ℝ := K₀ * 2^P + 1
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  refine ⟨8*K₁*2^J, by positivity, ?_⟩
  have hxcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp hxcast).eventually
      (eventually_ge_atTop (6 : ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hxcast).eventually
      (eventually_ge_atTop (U₀ : ℝ)),
    (Real.tendsto_log_atTop.comp hxcast).eventually (eventually_ge_atTop (4 : ℝ)),
    log_le_power (P : ℝ) (1/2) (by norm_num)] with X hX hpow hUbase hlogbase hlogP
  intro N U V D₁ D₂ D₃ L I hN hprodLo hprodHi hUV hUV' hI hD hL a b ha hb
  change 4 ≤ Real.log (X : ℝ) at hlogbase
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hV2 : V ≤ 2*U := by omega
  have hsqrt := long_ge_sqrt hX hpow hN hprodLo
  have hUl : U₀ ≤ U := by exact_mod_cast hUbase.trans hsqrt
  have hVlo : (X : ℝ)^(1/2 : ℝ) ≤ V := hsqrt.trans (by exact_mod_cast hUV)
  have hlogUV : Real.log (X : ℝ) ≤ 2*Real.log (V : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hVlo
    rw [Real.log_rpow hx0] at h
    linarith only [h]
  have hlogV : 2 ≤ Real.log (V : ℝ) := by linarith only [hlogbase, hlogUV]
  have hlogX : 0 < Real.log (X : ℝ) := by linarith only [hlogbase]
  have hUsq : X ≤ U^2 := by
    have h : ((X : ℝ)^(1/2 : ℝ))^2 ≤ (U : ℝ)^2 := by gcongr
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num [Real.rpow_one] at h
    exact_mod_cast h
  have hDsize (d : ℕ) (hd : d ∈ Icc 1 X) : d < (U+1)^2 :=
    ((mem_Icc.mp hd).2.trans hUsq).trans_lt (by gcongr; omega)
  have hLsw : (L : ℝ) ≤ Real.log (V : ℝ) ^ ((2*C+2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ (Real.log (X : ℝ))^C := hL
      _ ≤ ((Real.log (V : ℝ))^2)^C := by
        gcongr
        nlinarith only [hlogUV, hlogV, mul_nonneg (sub_nonneg.mpr hlogV)
          (show 0 ≤ Real.log (V : ℝ) by linarith only [hlogV])]
      _ = (Real.log (V : ℝ))^(2*C) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hlogV]) (by omega)
  have hratio : K₀ * (V : ℝ) / (Real.log (V : ℝ))^(P : ℝ) + 1 ≤
      K₁ * (V : ℝ)/(Real.log (X : ℝ))^P := by
    have hden : 0 < (Real.log (V : ℝ))^P := by positivity
    have hXden : 0 < (Real.log (X : ℝ))^P := pow_pos hlogX _
    have hdp : (Real.log (X : ℝ))^P ≤ 2^P*(Real.log (V : ℝ))^P :=
      (pow_le_pow_left₀ hlogX.le hlogUV _).trans_eq (mul_pow _ _ _)
    have hA : K₀*(V : ℝ)/(Real.log (V : ℝ))^P ≤
        (K₀*2^P)*(V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [div_le_div_iff₀ hden hXden]
      calc
        _ ≤ (K₀*(V : ℝ))*(2^P*(Real.log (V : ℝ))^P) :=
          mul_le_mul_of_nonneg_left hdp (by positivity)
        _ = _ := by ring
    have hB' : (1 : ℝ) ≤ (V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [le_div_iff₀ hXden, one_mul]
      rw [Real.rpow_natCast] at hlogP
      exact hlogP.trans hVlo
    rw [Real.rpow_natCast]
    exact (add_le_add hA hB').trans_eq (by dsimp [K₁]; ring)
  let E : ℝ := (I.card : ℝ)*(L : ℝ)^2*(K₁*(V : ℝ)/(Real.log (X : ℝ))^P)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpt (d : ℕ) (hd : d ∈ Icc 1 X) :
      ‖lowRect I (Sieve.ordinary U V) d L‖ ≤ E/(d.totient : ℝ) := by
    let : NeZero d := ⟨Nat.ne_of_gt (mem_Icc.mp hd).1⟩
    refine (hSW I U V d L hUl hUV hV2 (hDsize d hd) hLsw).trans ?_
    dsimp [E]
    gcongr
  have hIcard : I.card ≤ N := by
    have h := card_le_card hI
    rw [Nat.card_Ioc] at h
    omega
  have hIV : (I.card : ℝ)*V ≤ 4*(X : ℝ) := by
    have hNum : I.card*V ≤ 4*X := calc
      _ ≤ N*(2*U) := Nat.mul_le_mul hIcard hV2
      _ = 2*(N*U) := by ring
      _ ≤ 2*(2*X) := Nat.mul_le_mul_left _ hprodHi
      _ = _ := by ring
    exact_mod_cast hNum
  have hL2 : (L : ℝ)^2 ≤ (Real.log (X : ℝ))^(2*C) := by
    rw [Nat.mul_comm 2 C, pow_mul]
    gcongr
  have hJ : (1+Real.log (X : ℝ))^J ≤ 2^J*(Real.log (X : ℝ))^J :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hlogbase] :
      1+Real.log (X : ℝ) ≤ 2*Real.log (X : ℝ)) _).trans_eq (mul_pow _ _ _)
  refine (norm_three_divisor_majorant X D₁ D₂ D₃ B a b _ E hX hD hE ha hb hpt).trans ?_
  change E * (2*(1+Real.log (X : ℝ))^J) ≤ _
  calc
    _ = 2*K₁*((I.card : ℝ)*V)*(L : ℝ)^2*(1+Real.log (X : ℝ))^J /
        (Real.log (X : ℝ))^P := by dsimp [E]; ring
    _ ≤ 2*K₁*(4*(X : ℝ))*(Real.log (X : ℝ))^(2*C)*(2^J*(Real.log (X : ℝ))^J) /
        (Real.log (X : ℝ))^P := by gcongr
    _ = _ := by
      dsimp [P]
      rw [pow_add, pow_add]
      field_simp
      ring

theorem shape_cutoff_product {X : ℕ} {margin t q r s : ℝ}
    (hX : 1 ≤ X) (ht : t ≤ 49/100) (hmargin : 0 ≤ margin)
    (shape : Sieve.AnalyticShape margin t q r s) :
    ⌊(X : ℝ)^q⌋₊ * ⌊(X : ℝ)^r⌋₊ * ⌊(X : ℝ)^s⌋₊ ≤ X := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hrs : r+s ≤ 1/2-3*t/5 :=
    by linarith only [shape.third, shape.secondSpectral, shape.q_nonneg, hmargin]
  have hexp : q+r+s ≤ 1 := by linarith only [hrs, shape.short, ht, hmargin]
  have h : ((⌊(X : ℝ)^q⌋₊ : ℕ) : ℝ) * ((⌊(X : ℝ)^r⌋₊ : ℕ) : ℝ) *
      ((⌊(X : ℝ)^s⌋₊ : ℕ) : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^q * (X : ℝ)^r * (X : ℝ)^s := by
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = (X : ℝ)^(q+r+s) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ (X : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
    _ = _ := Real.rpow_one _
  exact_mod_cast h

theorem norm_lowRect_shape (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ) (L : ℕ) {margin : ℝ},
        9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape margin t q r s → 0 ≤ margin →
        (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli ⌊(X : ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X : ℝ)^r⌋₊,
            ∑ w ∈ oddModuli ⌊(X : ℝ)^s⌋₊,
              a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  obtain ⟨K, hK, hbnd⟩ := norm_lowRect_three A B C
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbnd] with X hX hbnd
  intro t q r s N U V I L margin _ htu hshape hmargin _ hN hNUlo hNUhi hUV hUV'
    hI hL a b ha hb
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hN' := hN.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx htu) (by norm_num : (0 : ℝ) ≤ 2))
  have hI' : I ⊆ Ioc N (2*N) := fun p hp => mem_Ioc.mpr (hI p hp).2
  exact hbnd N U V _ _ _ L I hN' hNUlo hNUhi hUV hUV' hI'
    (shape_cutoff_product hX htu hmargin hshape) hL a b ha hb

end TwinSwitch.RChenDisp

end ReboundDispLowAssemble

section ReboundDispRectOuter

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispRectOuter
open Finset Filter Real Dyadic2k.RI
open scoped BigOperators

namespace TwinSwitch.RChenDisp

private theorem exponent_limits {t q r s : ℝ} (ht : 9/20 ≤ t) (ht' : t ≤ 49/100)
    (h : Sieve.AnalyticShape (Sieve.binSlack/2) t q r s) :
    q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 := by
  have hmargin : 0 ≤ Sieve.binSlack/2 := by unfold Sieve.binSlack; positivity
  have hq := h.q_nonneg
  have hr := h.r_nonneg
  have hs := h.s_nonneg
  have h₁ := h.short
  have h₂ := h.secondSpectral
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem floor_rpow_bound {X : ℕ} (hX : 1 ≤ (X:ℝ)) {a : ℝ} (ha : a ≤ 1) :
    (⌊(X:ℝ)^a⌋₊ : ℝ) ≤ X :=
  (Nat.floor_le (by positivity)).trans ((rpow_le_rpow_of_exponent_le hX ha).trans_eq (rpow_one _))

private theorem dyad_rpow_bound {D X : ℕ} {a : ℝ} {j : ℕ}
    (hX : 1 ≤ (X:ℝ)) (ha : 0 ≤ a) (hD : D = ⌊(X:ℝ)^a⌋₊)
    (hj : j ∈ dyadIndices D) :
    ((2^j : ℕ) : ℝ) ≤ 2*(X:ℝ)^a := by
  have hp : 1 ≤ (X:ℝ)^a := Real.one_le_rpow hX ha
  have hD₁ : 1 ≤ D := by rw [hD]; exact Nat.le_floor hp
  have hD₂ : (D:ℝ) ≤ (X:ℝ)^a := by rw [hD]; exact Nat.floor_le (by positivity)
  have h := dyad_scale_le hj
  rw [max_eq_right hD₁] at h
  exact ((show ((2^j:ℕ):ℝ) ≤ D by exact_mod_cast h).trans hD₂).trans (by linarith)

private theorem dyad_alpha_odd (D j : ℕ) (α : ℕ → ℂ) (n : ℕ) (hn : ¬Odd n) :
    dyadWeight D j α n = 0 :=
  ite_eq_right (fun h : dyadCut D j n => hn h.2.2)

private theorem dyad_beta_odd (D₂ D₃ j k : ℕ) (β : ℕ → ℕ → ℂ) (v w : ℕ)
    (hn : ¬Odd (v*w)) : dyadPairWeight D₂ D₃ j k β v w = 0 :=
  ite_eq_right (fun h : dyadCut D₂ j v ∧ dyadCut D₃ k w => hn (h.1.2.2.mul h.2.2.2))

private theorem dyad_beta_ne_zero (D₂ D₃ j k : ℕ) (β : ℕ → ℕ → ℂ) {v w : ℕ}
    (h : dyadPairWeight D₂ D₃ j k β v w ≠ 0) : β v w ≠ 0 := by
  intro hvw
  exact h (by simp [dyadPairWeight,hvw])

private theorem log_loss {X A : ℕ} {C : ℝ} (hX : 1 ≤ log (X:ℝ)) (hC : 0 ≤ C) :
    ((2 + (log 2)⁻¹) * log (X:ℝ))^3 * (C*X/(log (X:ℝ))^(A+4)) ≤
      ((2 + (log 2)⁻¹)^3*C)*X/(log (X:ℝ))^A := by
  have hL : 0 < log (X:ℝ) := by linarith
  rw [pow_add, mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (log (X:ℝ))^3 ≤ (log (X:ℝ))^4 :=
    pow_le_pow_right₀ hX (by norm_num)
  calc
    _ = ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A*(log (X:ℝ))^3 := by ring
    _ ≤ ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A*(log (X:ℝ))^4 :=
      mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A)
    _ = _ := by ring

private theorem high_global (h : DyadicHighDistribution) (u : ℝ) (hu : 0 < u) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ),
        9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape (Sieve.binSlack/2) t q r s →
        (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
        ∀ (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ),
          (∀ n, ‖α n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖β v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u ≤ (p : ℝ)) →
          ‖∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^r⌋₊,
              ∑ w ∈ oddModuli ⌊(X:ℝ)^s⌋₊,
                α u*β v w*highRect I (Sieve.ordinary U V) (u*v*w) (blockCutoff X (A+4) B)‖ ≤
            C*X/(log (X:ℝ))^A := by
  obtain ⟨C,hC,hev⟩ := h u hu (A+4) B
  let K : ℝ := 2 + (log 2)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K^3*C,by positivity,?_⟩
  have hlog : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, hlog.eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1:ℕ)] with X hbox hL hX
  intro t q r s N U V I ht ht' hshape hn hn' hNU hNU' hUV hUV' hI α β hα hβ hrough
  let D₁ : ℕ := ⌊(X:ℝ)^q⌋₊
  let D₂ : ℕ := ⌊(X:ℝ)^r⌋₊
  let D₃ : ℕ := ⌊(X:ℝ)^s⌋₊
  let L := blockCutoff X (A+4) B
  let E := fun u v w => highRect I (Sieve.ordinary U V) (u*v*w) L
  let err := C*X/(log (X:ℝ))^(A+4)
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hE : 0 ≤ err := by dsimp [err]; positivity
  obtain ⟨hq,hr,hs⟩ := exponent_limits ht ht' hshape
  have hsum : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u*β v w*E u v w‖ ≤ (dyadIndices D₁).card*(dyadIndices D₂).card*(dyadIndices D₃).card*err := by
    apply norm_sum_dyad_linked_le
    intro i hi j hj k hk
    have hb₁ := dyad_rpow_bound hX' hshape.q_nonneg (rfl : D₁ = _) hi
    have hb₂ := dyad_rpow_bound hX' hshape.r_nonneg (rfl : D₂ = _) hj
    have hb₃ := dyad_rpow_bound hX' hshape.s_nonneg (rfl : D₃ = _) hk
    apply hbox t q r s N U V (2^i) (2^j) (2^k) I
      ht ht' hshape hn hn' hNU hNU' hUV hUV' hI
      (dyad_scale_pos i) hb₁ (dyad_scale_pos j) hb₂ (dyad_scale_pos k) hb₃
    · exact fun n => (norm_dyadWeight_le D₁ i α n).trans (hα n)
    · exact dyad_alpha_odd D₁ i α
    · exact fun v w => (norm_dyadPairWeight_le D₂ D₃ j k β v w).trans (hβ v w)
    · exact dyad_beta_odd D₂ D₃ j k β
    · exact fun v w hb => hrough v w (dyad_beta_ne_zero D₂ D₃ j k β hb)
  have hcard (D : ℕ) (hD : (D:ℝ) ≤ X) : ((dyadIndices D).card : ℝ) ≤ K*log (X:ℝ) :=
    dyadIndices_card_le_log hX' hL (by linarith)
  have hD₁ := hcard D₁ (floor_rpow_bound hX' hq)
  have hD₂ := hcard D₂ (floor_rpow_bound hX' hr)
  have hD₃ := hcard D₃ (floor_rpow_bound hX' hs)
  refine hsum.trans ((?_ : _ ≤ (K*log (X:ℝ))^3*err).trans (log_loss hL hC.le))
  rw [pow_succ, pow_two]
  gcongr

private theorem sum_rect_combine {I J : Finset ℕ} {D₁ D₂ D₃ L : ℕ}
    (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (C₁ C₂ : ℝ)
    (hh : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      (α u : ℂ) * (β v w : ℂ) * highRect I J (u*v*w) L‖ ≤ C₁)
    (hl : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      (α u : ℂ) * (β v w : ℂ) * lowRect I J (u*v*w) L‖ ≤ C₂) :
    |∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u * β v w * discPrimeRect I J (u*v*w)| ≤ C₁+C₂ := by
  have hcoe : (↑(∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u * β v w * discPrimeRect I J (u*v*w)) : ℂ) =
      (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        (α u : ℂ) * (β v w : ℂ) * highRect I J (u*v*w) L) +
        (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        (α u : ℂ) * (β v w : ℂ) * lowRect I J (u*v*w) L) := by
    push_cast
    simp_rw [← Finset.sum_add_distrib, ← mul_add, highRect, sub_add_cancel]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcoe]
  exact (norm_add_le _ _).trans (add_le_add hh hl)

 
theorem rectangleDistribution_of_dyadic (h : DyadicHighDistribution) :
    Sieve.rChen_RectangleDistribution := by
  intro u hu A B
  obtain ⟨C₁,hC₁,h₁⟩ := high_global h u hu A B
  obtain ⟨C₂,hC₂,h₂⟩ := norm_lowRect_shape A B (blockCutoffPower (A+4) B)
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [h₁,h₂] with X hh hl
  intro t q r s N U V I ht ht' hshape hn hn' hNU hNU' hUV hUV' hI α β hα hrough hβ
  let a (n : ℕ) : ℂ := α n
  let b (v w : ℕ) : ℂ := β v w
  have ha (n : ℕ) : ‖a n‖ ≤ (n.divisors.card : ℝ)^B := by
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using hα n
  have hb (v w : ℕ) : ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B := by
    simpa only [b,Complex.norm_real,Real.norm_eq_abs] using hβ v w
  have hR (v w : ℕ) (hv : b v w ≠ 0) : ∀ p : ℕ, p.Prime → p ∣ v*w → (X:ℝ)^u ≤ (p:ℝ) :=
    hrough v w (fun hz => hv (by simp [b,hz]))
  have hL : (blockCutoff X (A+4) B : ℝ) ≤ (log (X:ℝ))^(blockCutoffPower (A+4) B) :=
    Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg X) _)
  have hmargin : 0 ≤ Sieve.binSlack/2 := by unfold Sieve.binSlack; positivity
  have hhigh := hh t q r s N U V I ht ht' hshape hn hn' hNU hNU' hUV hUV' hI a b ha hb hR
  have hlow := hl t q r s N U V I (blockCutoff X (A+4) B)
    ht ht' hshape hmargin hn hn' hNU hNU' hUV hUV' hI hL a b ha hb
  refine (sum_rect_combine α β _ _ hhigh hlow).trans_eq ?_
  rw [add_mul, add_div]

end TwinSwitch.RChenDisp

end ReboundDispRectOuter

section ReboundEOneBound

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.EOneBound
open Finset
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

def firstFrequencyLogFactor (Q N T L : ℕ) : ℝ :=
  (L : ℝ)^2 * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) *
    totientHarmonicBound (3*Q) * (1 + Real.log ((2*N : ℕ) : ℝ))

lemma card_firstFrequencyIndices (H : ℕ) : (firstFrequencyIndices H).card = 2 * H := by
  have hset : firstFrequencyIndices H = (Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
    ext h; simp [firstFrequencyIndices, and_comm]
  have hzero : (0 : ℤ) ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hset, card_erase_of_mem hzero, Int.card_Icc]
  omega

lemma reciprocalBound_le_two (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) (hnN : n ≤ 2*N) :
    reciprocalBound n ≤ 24 * Real.sqrt (N : ℝ) * (1 + Real.log ((2*N : ℕ) : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt hN1
  have hlog0 : 0 ≤ Real.log ((2*N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega))
  have hlog : Real.log (n : ℝ) ≤ Real.log ((2*N : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hnN)
  have hsqrt : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    calc _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt
          ((by exact_mod_cast hnN : (n : ℝ) ≤ ((2*N : ℕ) : ℝ)).trans
            (by push_cast; linarith))
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  unfold reciprocalBound
  calc
    _ ≤ 2 + 2 * (2 * Real.sqrt (N : ℝ)) * (1 + 2 * (Real.log ((2*N : ℕ) : ℝ) + 2)) := by
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (N : ℝ)) hlog0]

lemma s1_harmonic_modulus_bounds (T : ℕ) (U : Finset ℕ) (β : ℕ → ℂ)
    (B : ℝ) (hT : 1 ≤ T) (hU : U ⊆ Icc T (4*T)) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ U, ‖β t‖ ≤ B) :
    (∑ t ∈ U, ‖β t‖ / (t : ℝ)) ≤ 4 * B ∧
    (∑ t ∈ U, ‖β t‖ / (t.totient : ℝ)) ≤ 4 * B * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hlog0 : 0 ≤ Real.log ((4*T : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*T by omega))
  have hc : U.card ≤ 4*T := by
    refine (card_le_card hU).trans ?_
    rw [Nat.card_Icc]
    omega
  have hraw : (∑ t ∈ U, ‖β t‖ / (t : ℝ)) ≤ 4 * B := by
    calc
      _ ≤ ∑ _t ∈ U, B / (T : ℝ) := by
        apply sum_le_sum
        intro t ht
        have htt := (mem_Icc.mp (hU ht)).1
        exact (div_le_div_of_nonneg_right (hβ t ht) (Nat.cast_nonneg _)).trans
          (div_le_div_of_nonneg_left hB hT0 (by exact_mod_cast htt))
      _ = (U.card : ℝ) * (B / (T : ℝ)) := by simp
      _ ≤ ((4*T : ℕ) : ℝ) * (B / (T : ℝ)) := by gcongr
      _ = _ := by push_cast; field_simp
  refine ⟨hraw, ?_⟩
  have hPhi (t : ℕ) (ht : t ∈ U) :
      (t : ℝ) / t.totient ≤ 2 * Real.log ((4*T : ℕ) : ℝ) + 1 := by
    have ht0 : 0 < t := hT.trans (mem_Icc.mp (hU ht)).1
    refine (SwitchSqrt.div_totient_le_two_log_add_one t ht0).trans ?_
    linarith [Real.log_le_log (by exact_mod_cast ht0)
      (by exact_mod_cast (mem_Icc.mp (hU ht)).2 : (t : ℝ) ≤ ((4*T : ℕ) : ℝ))]
  calc
    _ ≤ ∑ t ∈ U, (‖β t‖ / (t : ℝ)) * (2 * Real.log ((4*T : ℕ) : ℝ) + 1) := by
      apply sum_le_sum
      intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hT.trans (mem_Icc.mp (hU ht)).1))
      calc
        _ = (‖β t‖ / (t : ℝ)) * ((t : ℝ) / t.totient) := by field_simp [ht0]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hPhi t ht) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hraw (by positivity)

set_option maxHeartbeats 1200000 in
 
theorem norm_firstFrequency_scaled_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x margin Y B M₀ : ℝ) (M N Q R S L : ℕ)
        (I U : Finset ℕ) (β : ℕ → ℂ),
        ScaleBounds x margin Y M N Q R S →
        1 ≤ Y → 1 ≤ M → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 0 ≤ B → |M₀| ≤ M →
        I ⊆ (Ioc N (2*N)).filter Nat.Prime → U ⊆ Icc (R*S) (4*(R*S)) →
        (∀ t ∈ U, ‖β t‖ ≤ B) →
        ‖firstFrequency I U β Q M (truncationOne Y M Q R S) L M₀‖ ≤
          ((N : ℝ)^2 / Q) *
            (C * B^2 * Y^2 * ((R*S : ℕ) : ℝ) * Real.sqrt (N : ℝ) / M *
              firstFrequencyLogFactor Q N (R*S) L) := by
  obtain ⟨C, hC, hSmooth⟩ := norm_firstFrequency_smooth_le
  refine ⟨3072*C, by positivity, ?_⟩
  intro x margin Y B M₀ M N Q R S L I U β hScale hY hM hQ hR hS hB hM₀ hI hU hβ
  let T := R*S
  let H := truncationOne Y M Q R S
  let K := 24 * Real.sqrt (N : ℝ) * (1 + Real.log ((2*N : ℕ) : ℝ))
  have hT : 1 ≤ T := Nat.mul_pos hR hS
  have hN : 1 ≤ N := by have := hScale.q_lt; omega
  have hK : 0 ≤ K := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega) : (1 : ℝ) ≤ ((2*N : ℕ) : ℝ))
    unfold K
    positivity
  have hI' : ∀ n ∈ I, n.Prime ∧ 3 * Q < n ∧ 2 < n ∧ 2 * H < n ∧ reciprocalBound n ≤ K := by
    intro n hn
    obtain ⟨hni, hnp⟩ := mem_filter.mp (hI hn)
    obtain ⟨hnL, hnU⟩ := mem_Ioc.mp hni
    have h1 := hScale.q_lt
    have h2 : 4 * H < N := hScale.hOne_lt
    exact ⟨hnp, h1.trans hnL, by omega, by omega, reciprocalBound_le_two N n hN (by omega) hnU⟩
  have hU' : ∀ r ∈ U, T ≤ r ∧ ∀ n ∈ I, r < n := by
    intro r hr
    refine ⟨(mem_Icc.mp (hU hr)).1, ?_⟩
    intro n hn
    exact ((mem_Icc.mp (hU hr)).2.trans_lt hScale.rs_lt).trans
      (mem_Ioc.mp (mem_filter.mp (hI hn)).1).1
  have hbound := hSmooth I U β Q T M H L M₀ K hQ hT hK hI' hU'
  have hCardI : I.card ≤ N := by
    have hh : I ⊆ Ioc N (2*N) := hI.trans (filter_subset _ _)
    refine (card_le_card hh).trans ?_
    rw [Nat.card_Ioc]
    omega
  have hF : ∑ f ∈ Icc 1 L, (f : ℝ) ≤ (L : ℝ)^2 := by
    calc
      _ ≤ ∑ _f ∈ Icc 1 L, (L : ℝ) := sum_le_sum (fun _ h => by exact_mod_cast (mem_Icc.mp h).2)
      _ = _ := by simp [Nat.card_Icc, pow_two]
  have hH : (H : ℝ) ≤ Y * Q * T / M := by unfold H truncationOne T; exact Nat.floor_le (by positivity)
  have hosc : firstFrequencyOscillation Q T M H M₀ ≤ 4*Y := by
    have hp0 : (0 : ℝ) < (Q : ℝ) * T := by positivity
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    unfold firstFrequencyOscillation
    calc
      _ ≤ 1 + (Y * Q * T / M) * ((M : ℝ) + (M : ℝ) + 1) / ((Q : ℝ) * T) := by
        gcongr
      _ = 1 + Y * ((M : ℝ) + M + 1) / M := by field_simp
      _ ≤ _ := by
        have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hR : ((M : ℝ) + M + 1) / M ≤ 3 := (div_le_iff₀ hM0).mpr (by linarith)
        have hYR := mul_le_mul_of_nonneg_left hR (show 0 ≤ Y by linarith)
        rw [← mul_div_assoc] at hYR
        linarith
  obtain ⟨hUr, hUs⟩ := s1_harmonic_modulus_bounds T U β B hT hU hB hβ
  have hHt : ((firstFrequencyIndices H).card : ℝ) ≤ 2 * (Y * Q * T / M) := by
    rw [card_firstFrequencyIndices, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hH (by norm_num)
  have hLog : 0 ≤ totientHarmonicBound (3*Q) := by
    unfold totientHarmonicBound
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3*Q by omega) : (1 : ℝ) ≤ ((3*Q : ℕ) : ℝ))
    positivity
  have hOsc0 : 0 ≤ firstFrequencyOscillation Q T M H M₀ := by
    unfold firstFrequencyOscillation
    positivity
  apply hbound.trans
  calc
    _ ≤ (L : ℝ)^2 * (N : ℝ)^2 * (4*B) * (4*B*(2*Real.log ((4*T : ℕ) : ℝ)+1)) *
        (2*(Y*Q*T/M)) * totientHarmonicBound (3*Q) * (C*(4*Y)/(Q : ℝ)^2) * K := by
      gcongr
    _ = _ := by
      unfold K firstFrequencyLogFactor
      change _ = ((N : ℝ)^2/Q) * ((3072*C)*B^2*Y^2*(T : ℝ)*Real.sqrt (N : ℝ)/M *
        ((L : ℝ)^2*(2*Real.log ((4*T : ℕ) : ℝ)+1)*totientHarmonicBound (3*Q)*
          (1+Real.log ((2*N : ℕ) : ℝ))))
      have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hQ)
      field_simp [hQ0]; ring

theorem scale_eOne_saving {x margin Y : ℝ} {M N Q R S : ℕ}
    (hx : 0 < x) (hN : 0 < N) (hM : 0 < M) (hNM : x/3 ≤ (N : ℝ)*M)
    (hScale : ScaleBounds x margin Y M N Q R S) :
    ((R*S : ℕ) : ℝ) * Real.sqrt (N : ℝ) / M ≤ 3 * x^(-(1/20) : ℝ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : (N : ℝ)^(3/2 : ℝ) = Real.sqrt (N : ℝ) * N := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (N : ℝ) ^ ((1/2 : ℝ) + 1) := by norm_num
      _ = (N : ℝ) ^ (1/2 : ℝ) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hNR _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ = ((R : ℝ)*S*(N : ℝ)^(3/2 : ℝ)) / ((N : ℝ)*M) := by
      rw [hpow, Nat.cast_mul]
      field_simp
    _ ≤ x^(1-1/20 : ℝ) / ((N : ℝ)*M) :=
      div_le_div_of_nonneg_right hScale.eOne (by positivity)
    _ ≤ x^(1-1/20 : ℝ) / (x/3) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by positivity) hNM
    _ = 3 * (x^(1-1/20 : ℝ) / x^(1 : ℝ)) := by rw [Real.rpow_one, div_div_eq_mul_div]; ring
    _ = _ := by rw [← Real.rpow_sub hx]; norm_num

end

end TwinSwitch.RChenDisp

end ReboundEOneBound

section ReboundDispZeroThree

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispZeroThree
section PartDispMainTerm

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.RChenDisp

noncomputable section

lemma sum_classCount_mul {q : ℕ} [NeZero q] (I : Finset ℕ) (F : ZMod q → ℂ) :
    (∑ b : ZMod q, classCount I b * F b) = ∑ i ∈ I, F (i : ZMod q) := by
  classical
  simp only [classCount, card_eq_sum_indicators, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (i : ZMod q)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

lemma classCount_conj {q : ℕ} (I : Finset ℕ) (b : ZMod q) :
    (starRingEnd ℂ) (classCount I b) = classCount I b := by
  simp [classCount]

lemma classCount_pair {q : ℕ} [NeZero q] (I : Finset ℕ) :
    (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classCount I b)) =
      ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0 := by
  rw [sum_classCount_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [classCount_conj, classCount, card_eq_sum_indicators I (fun n : ℕ => (n : ZMod q) = (i : ZMod q))]
  apply Finset.sum_congr rfl
  intro j _
  exact if_congr ((ZMod.natCast_eq_natCast_iff _ _ _).trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩) rfl rfl

lemma classMain_variance (I : Finset ℕ) {q : ℕ} [NeZero q] (L : ℕ)
    (hI : ∀ n ∈ I, Nat.Coprime n q) :
    (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) -
      2 * (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) +
      (∑ b : ZMod q, classCount I b * (starRingEnd ℂ) (classCount I b)) =
      ((∑ b : ZMod q, ‖classPartial I (L < ·) b‖ ^ 2 : ℝ) : ℂ) := by
  classical
  simp_rw [← classPartial_true I hI]
  have hnorm : ((∑ b : ZMod q, ‖classPartial I (L < ·) b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b : ZMod q, classPartial I (L < ·) b * (starRingEnd ℂ) (classPartial I (L < ·) b) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  have hAP : (∑ b : ZMod q,
      classPartial I (fun _ => True) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) =
      (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) := by
    simp only [classPartial_pair, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hc : χ.conductor ≤ L <;> simp [hc]
  have hPA : (∑ b : ZMod q,
      classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (fun _ => True) b)) =
      (∑ b : ZMod q, classPartial I (· ≤ L) b * (starRingEnd ℂ) (classPartial I (· ≤ L) b)) := by
    simp only [classPartial_pair, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hc : χ.conductor ≤ L <;> simp [hc]
  simp_rw [← classPartial_split I L]
  simp only [map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [hAP, hPA]
  ring

end
end TwinSwitch.RChenDisp

end PartDispMainTerm

section PartDispZeroThree

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.RChenDisp

noncomputable section

 
def mainFactor (β : ℕ → ℂ) (M R S q : ℕ) : ℂ :=
  ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
    if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0

 
def commonMain (β : ℕ → ℂ) (M Q R S : ℕ) (V : ℕ → ℂ) : ℂ :=
  ∑ q ∈ RChenETwo.qWindow Q, bumpC ((q : ℝ)/Q) * (mainFactor β M R S q * V q)

 
def zero3full (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) : ℂ :=
  commonMain β M Q R S (fun q => ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then 1 else 0)

lemma zero3bulk_eq_commonMain (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    zero3bulk I β M Q R S = commonMain β M Q R S
      (fun q => ∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then 1 else 0) := by
  classical
  unfold zero3bulk bulkSum commonMain
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i ≠ j ∧ i ≡ j [MOD q] <;> simp [h, mainFactor]

lemma sub_diagonal_count (I : Finset ℕ) (q : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD q] then (1 : ℂ) else 0) -
      (∑ i ∈ I, ∑ j ∈ I, if i ≠ j ∧ i ≡ j [MOD q] then (1 : ℂ) else 0) = (I.card : ℂ) := by
  classical
  simp only [← Finset.sum_sub_distrib]
  have hconst : (I.card : ℂ) = ∑ _i ∈ I, (1 : ℂ) := by simp
  rw [hconst]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [Nat.ModEq.refl]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp [hi]

lemma zero3_diagonal (I : Finset ℕ) (β : ℕ → ℂ) (M Q R S : ℕ) :
    zero3full I β M Q R S - zero3bulk I β M Q R S =
      commonMain β M Q R S (fun _ => (I.card : ℂ)) := by
  rw [zero3full, zero3bulk_eq_commonMain]
  unfold commonMain
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← mul_sub, ← mul_sub, sub_diagonal_count]

lemma commonMain_linear (β : ℕ → ℂ) (M Q R S : ℕ) (F G H : ℕ → ℂ) :
    commonMain β M Q R S F - 2 * commonMain β M Q R S G + commonMain β M Q R S H =
      commonMain β M Q R S (fun q => F q - 2 * G q + H q) := by
  unfold commonMain
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma norm_commonMain_bump_le (x : ℝ) : ‖bumpC x‖ ≤ 1 := by
  rw [bumpC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
  exact bumpFun_le_one _

lemma norm_mainFactor_le (β : ℕ → ℂ) {M Q R S q : ℕ} {B : ℝ}
    (hQ : 0 < Q) (hT : 0 < R*S) (hq : q ∈ RChenETwo.qWindow Q) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B) :
    ‖mainFactor β M R S q‖ ≤ 64 * B^2 * (M : ℝ) / Q := by
  classical
  let T := R*S
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hqlo : (Q : ℝ) ≤ 2*q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
  obtain ⟨c, hc1, hc2, hc⟩ := bumpHat_zero_real
  have hnorm0 : ‖bumpHat 0‖ ≤ 2 := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hc2
  have hcard : ((bulkT R S).card : ℝ) ≤ 4*T := by
    have hh : (bulkT R S).card ≤ 4*T := by
      apply (Finset.card_filter_le _ _).trans
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hh
  have hterm (t : ℕ) (ht : t ∈ bulkT R S) (u : ℕ) (hu : u ∈ bulkT R S) :
      ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ ≤
        4 * B^2 * (M : ℝ) / ((Q : ℝ)*T^2) := by
    by_cases hcop : t.Coprime u
    · have htT : (T : ℝ) ≤ t := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have huT : (T : ℝ) ≤ u := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
      have htpos : (0 : ℝ) < t := hTr.trans_le htT
      have hupos : (0 : ℝ) < u := hTr.trans_le huT
      simp only [ite_eq_left hcop, jointZero, norm_mul, Complex.norm_conj, norm_div, Complex.norm_natCast]
      calc _ ≤ B^2 * ((M : ℝ)/((q : ℝ)*t*u) * 2) := by
            apply mul_le_mul
            · rw [pow_two]; exact mul_le_mul (hβ t ht) (hβ u hu) (norm_nonneg _) hB
            · exact mul_le_mul_of_nonneg_left hnorm0 (by positivity)
            · positivity
            · positivity
        _ ≤ _ := by
          have hl : (Q : ℝ)*T^2 ≤ 2*((q : ℝ)*t*u) := by
            calc (Q : ℝ)*T^2 = (Q : ℝ)*(T*T) := by ring
              _ ≤ (2*(q : ℝ))*((t : ℝ)*u) := mul_le_mul hqlo
                (mul_le_mul htT huT hTr.le htpos.le) (by positivity) (by positivity)
              _ = _ := by ring
          rw [le_div_iff₀ (by positivity : 0 < (Q : ℝ)*T^2)]
          rw [show B^2 * ((M : ℝ)/((q : ℝ)*t*u) * 2) * ((Q : ℝ)*T^2) =
            (2*B^2*(M : ℝ)/((q : ℝ)*t*u))*((Q : ℝ)*T^2) by ring]
          apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq
          field_simp [hqpos.ne',htpos.ne',hupos.ne']
          ring
    · simp [hcop]
      positivity
  unfold mainFactor
  calc _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _t ∈ bulkT R S, ∑ _u ∈ bulkT R S, 4*B^2*(M : ℝ)/((Q : ℝ)*T^2) :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun u hu => hterm t ht u hu
    _ = ((bulkT R S).card : ℝ)^2 * (4*B^2*(M : ℝ)/((Q : ℝ)*T^2)) := by simp; ring
    _ ≤ (4*(T : ℝ))^2 * (4*B^2*(M : ℝ)/((Q : ℝ)*T^2)) := by gcongr
    _ = _ := by field_simp [hQr.ne',hTr.ne']; ring

lemma norm_commonMain_le (β : ℕ → ℂ) {M Q R S : ℕ} {B : ℝ} (V : ℕ → ℂ)
    (hQ : 0 < Q) (hT : 0 < R*S) (hB : 0 ≤ B)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B) :
    ‖commonMain β M Q R S V‖ ≤
      (64 * B^2 * (M : ℝ) / Q) * ∑ q ∈ RChenETwo.qWindow Q, ‖V q‖ := by
  unfold commonMain
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  simp only [norm_mul]
  have hleft := norm_mainFactor_le β hQ hT hq hB hβ (M := M)
  have hinner : ‖mainFactor β M R S q‖ * ‖V q‖ ≤
      (64*B^2*(M : ℝ)/Q)*‖V q‖ := mul_le_mul_of_nonneg_right hleft (norm_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (norm_commonMain_bump_le _)).trans hinner

end
end TwinSwitch.RChenDisp

end PartDispZeroThree

end ReboundDispZeroThree

section ReboundDispWeightedMain

-- Adapted from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispWeightedMain
open Finset BigOperators SwitchSqrt
open scoped ComplexConjugate Classical

namespace TwinSwitch.RChenDisp

noncomputable section

 
def secondaryMass (β : ℕ → ℂ) (R S : ℕ) : ℝ :=
  ∑ r ∈ bulkT R S, ‖β r‖ / (r : ℝ)

lemma norm_mainFactor_harmonic (β : ℕ → ℂ) {M Q R S q : ℕ}
    (hQ : 0 < Q) (hT : 0 < R*S) (hq : q ∈ RChenETwo.qWindow Q) :
    ‖mainFactor β M R S q‖ ≤ 4 * (M : ℝ) / Q * (secondaryMass β R S)^2 := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqlo : (Q : ℝ) ≤ 2*q := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
  obtain ⟨c,hc1,hc2,hc⟩ := bumpHat_zero_real
  have hc0 : 0 ≤ c := by linarith
  have hhat : ‖bumpHat 0‖ ≤ 2 := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc2
  have hm : 2*(M : ℝ)/q ≤ 4*(M : ℝ)/Q := by
    apply (div_le_div_iff₀ hqpos hQpos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hqlo (Nat.cast_nonneg M)]
  have htpos (t : ℕ) (ht : t ∈ bulkT R S) : (0 : ℝ) < t := by
    exact_mod_cast hT.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  unfold mainFactor
  calc _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        ‖if t.Coprime u then β t * conj (β u) * jointZero M q t u else 0‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        4*(M : ℝ)/Q * (‖β t‖/(t : ℝ) * (‖β u‖/(u : ℝ))) := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro u hu
      by_cases hh : t.Coprime u
      · simp only [ite_eq_left hh, jointZero, norm_mul, Complex.norm_conj, norm_div, Complex.norm_natCast]
        calc _ ≤ ‖β t‖ * ‖β u‖ * ((M : ℝ)/((q : ℝ)*t*u)*2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhat (by positivity)) (by positivity)
          _ = (2*(M : ℝ)/q) * (‖β t‖/(t : ℝ)*(‖β u‖/(u : ℝ))) := by
                field_simp [hqpos.ne',(htpos t ht).ne',(htpos u hu).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)
      · simp [hh]; positivity
    _ = _ := by
      unfold secondaryMass
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum]

lemma norm_commonMain_harmonic (β : ℕ → ℂ) {M Q R S : ℕ} (V : ℕ → ℂ)
    (hQ : 0 < Q) (hT : 0 < R*S) :
    ‖commonMain β M Q R S V‖ ≤ (4*(M : ℝ)/Q * (secondaryMass β R S)^2) *
      ∑ q ∈ RChenETwo.qWindow Q, ‖V q‖ := by
  unfold commonMain
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  simp only [norm_mul]
  have hh := mul_le_mul_of_nonneg_right (norm_mainFactor_harmonic β hQ hT hq (M := M)) (norm_nonneg (V q))
  exact (mul_le_of_le_one_left (by positivity) (norm_commonMain_bump_le _)).trans hh

lemma highVariance_nonneg (I : Finset ℕ) (L q : ℕ) : 0 ≤ highVariance I L q := by
  unfold highVariance
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma highVariance_zero (I : Finset ℕ) {L q : ℕ} (hL : q ≤ L) : highVariance I L q = 0 := by
  classical
  unfold highVariance
  split_ifs with hq
  · rfl
  · let : NeZero q := ⟨hq⟩
    apply Finset.sum_eq_zero
    intro b _
    have hh (χ : DirichletCharacter ℂ q) : ¬ L < χ.conductor := by
      exact not_lt.mpr ((Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level).trans hL)
    simp [classPartial, hh]

end
end TwinSwitch.RChenDisp

end ReboundDispWeightedMain
