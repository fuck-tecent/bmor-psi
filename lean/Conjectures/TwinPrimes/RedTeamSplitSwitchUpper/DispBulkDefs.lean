import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPoisson
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwoDefs

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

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
      eC (2*(h:ℝ)*compDiv q i j*WeakChen17693.zmodInvNat (i*u) (j*t)/((i:ℝ)*u)) =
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
end TwinSwitch.Disp
