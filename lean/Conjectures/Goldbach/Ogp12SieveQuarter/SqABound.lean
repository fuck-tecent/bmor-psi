import Conjectures.Goldbach.Ogp12SieveShift.SsPBound
import Conjectures.Goldbach.Ogp12SieveShift.SsAErrors
import Conjectures.Goldbach.Ogp12SieveQuarter.SqALift

/-!
SPDX-License-Identifier: Apache-2.0

The fixed-prime sieve from Ogp12SieveShift.SsPFixed with the restriction
on the Gaussian norm modulo eight. The extra residue condition reduces the
mass by a factor four. Omitting two from the sieve doubles the product.
-/

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter GaussianChen Ogp12ErdosTotal_aux SComp
open scoped Classical
noncomputable section

def SqARay : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ q m : ℕ,
    q.Prime → q ≠ 2 → Squarefree m → ¬q∣m → ¬2∣m → 8*q*m ≤ X → ∀ z : ℝ,
      |ssSelbergCount (sqPrimeB X q) (fun w => Real.log (gnorm w:ℝ)) (ssBad z 1) m -
        (gTheta X*((1-ssH0 q)*ssG 1 q)) * (∏ p ∈ m.primeFactors, ssRisk z 1 p)| ≤
        (3:ℝ)^(m.primeFactors.card+1)*(X:ℝ)^(1/2+ε)

namespace QComp

lemma adjust {q U : ℕ} (hq2 : q ≠ 2) (hu : 2 ≤ U) (X : ℕ) (z : ℝ) :
    (gTheta X*((1-ssH0 q)*ssG 1 q)) *
      (∏ p ∈ (U.primesLE.erase q).erase 2, (1-ssRisk z 1 p)) /
      (cut 1 z U * (∏ p ∈ U.primesLE, (1-1/(p:ℝ)))) =
        mainQ X q U 1 z / 2 := by
  have hm : 2 ∈ U.primesLE.erase q :=
    mem_erase.mpr ⟨Ne.symm hq2,Nat.mem_primesLE.mpr ⟨hu,Nat.prime_two⟩⟩
  have hgate : ssGate z 1 2 = 0 := by simp [ssGate, ssG]
  have htwo : ssRisk z 1 2 = 1/2 := by
    rw [ssRisk,hgate]
    norm_num [ssH0,ZMod.χ₄_nat_eq_if_mod_four]
  unfold mainQ massQ
  rw [← mul_prod_erase _ (fun p => 1-ssRisk z 1 p) hm,htwo]
  ring

lemma sift_q (hray : SqARay) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ U : ℕ, 2 ≤ U →
      (U:ℝ) ≤ (X:ℝ)^(0.30:ℝ) → 8*q*U^2 ≤ X → ∀ z : ℝ, 0 < cut 1 z U →
      ssSelbergSift (sqPrimeB X q) (fun w => Real.log (gnorm w : ℝ)) (ssBad z 1)
        ((U.primesLE.erase q).erase 2) ≤
      mainQ X q U 1 z / 2 + (X:ℝ)^(1/2+2*ε)*U^2 := by
  filter_upwards [hray ε he,ss_errors ε he] with X hr herr
  intro q hq hq2 U hu hu' hqU z hcut
  let A := (U.primesLE.erase q).erase 2
  have hs : ∀ p ∈ U.primesLE, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE hp
  have ha : A ⊆ U.primesLE := (erase_subset _ _).trans (erase_subset _ _)
  have hA : ∀ p ∈ A, Nat.Prime p := fun p hp => hs p (ha hp)
  have hg : ∀ p ∈ U.primesLE, ssGate z 1 p ∈ Set.Icc (0:ℝ) 1 :=
    fun p hp => ⟨(ssGate_mem z 1 (hs p hp)).1,(ssGate_mem z 1 (hs p hp)).2.le⟩
  have hn : ∀ w ∈ sqPrimeB X q, 0 ≤ Real.log (gnorm w : ℝ) := by
    intro w hw
    have ht := gnorm_prime_ge_two (mem_gPrimeBall.mp (mem_filter.mp (mem_filter.mp hw).1).1).1
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm w))
  rw [← adjust hq2 hu X z]
  apply le_trans _ (add_le_add_right (herr A hA U hu') _)
  apply ssSelbergShift hs (fun p hp hp' => Nat.mem_primesLE.mpr ⟨hp',hp⟩) (by omega : 1 ≤ U)
    (ssRisk z 1) A ha (fun p hp => ssRisk_mem z 1 (hA p hp)) (ssGate z 1) hg
    (fun _ _ => le_rfl) hcut (sqPrimeB X q) _ hn (ssBad z 1)
    (gTheta X*((1-ssH0 q)*ssG 1 q)) (mul_nonneg (gTheta_nonneg X)
      (mul_nonneg (sub_nonneg.mpr (ssH0_mem hq).2.le) (ssG_mem 1 hq).1))
  intro m hm
  have hqm : ¬ q ∣ m := by
    intro h
    have hf := Nat.mem_primeFactors.mpr ⟨hq,h,(sqD hA hm).ne_zero⟩
    exact (notMem_erase q U.primesLE) (mem_erase.mp (facD hA hm hf)).2
  have h2m : ¬ 2 ∣ m := by
    intro h
    have hf := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,(sqD hA hm).ne_zero⟩
    exact (notMem_erase 2 _) (facD hA hm hf)
  exact hr q m hq hq2 (sqD hA hm) hqm h2m
    ((Nat.mul_le_mul_left (8*q) (mem_filter.mp hm).2).trans hqU) z

end QComp

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
