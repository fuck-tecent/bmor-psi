import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Uniform

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Kernel.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues

def freq (p : Idl) : ℝ := (mass p - 1)⁻¹

def spike (p : Idl) (y x : R) : ℝ := if red p x = red p y then 1 else 0

def centred (p : Idl) (y x : R) : ℝ := spike p y x - freq p * (1 - spike p 0 x)

variable {p : Idl} {x y : R} {f : R → ℝ}

theorem freq_pos (hp : Prime p) : 0 < freq p := inv_pos.mpr (sub_pos.mpr (prime_mass hp))

theorem spike_based (p : Idl) (y : R) : Based p (spike p y) :=
  fun _ _ h => by simp only [spike,h]

theorem centred_based (p : Idl) (y : R) : Based p (centred p y) :=
  fun _ _ h => by simp only [centred,spike,h]

theorem centred_at (hx : red p x ≠ 0) (y : R) :
    centred p y x = (if red p x = red p y then 1 else 0) - freq p := by
  simp [centred,spike,hx]

theorem centred_zero (hy : red p y ≠ 0) : centred p y 0 = 0 := by
  simp [centred,spike,Ne.symm hy]

theorem spike_eval (hp : p ≠ 0) (hf : Based p f) (y : R) :
    mean p (fun x => spike p y x * f x) = invN p * f y := by
  have := red_finite hp
  let := Fintype.ofFinite (O ⧸ p)
  rw [mean_eq hp]
  simp only [spike,red_rep,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [hf (red_rep p (red p y))]

theorem spike_mean (hp : p ≠ 0) (y : R) : mean p (spike p y) = invN p := by
  simpa only [mul_one] using spike_eval hp (f:=fun _ => 1) (fun _ _ _ => rfl) y

theorem centred_mean (hp : Prime p) (y : R) : mean p (centred p y) = 0 := by
  change mean p (fun x => spike p y x - freq p * (1 - spike p 0 x)) = _
  rw [(mean p).sub,(mean p).mul,(mean p).sub,spike_mean hp.ne_zero,
    spike_mean hp.ne_zero,mean_const hp.ne_zero]
  have h₁ := (sub_pos.mpr (prime_mass hp)).ne'
  have h₂ := (mass_pos hp.ne_zero).ne'
  unfold invN freq
  field_simp
  ring

theorem centred_pair (hp : Prime p) (hy : red p y ≠ 0) (x : R) :
    mean p (fun a => centred p x a * centred p y a) = invN p * centred p y x := by
  have hm (a : R) : centred p x a * centred p y a =
      spike p x a * centred p y a - freq p * (centred p y a - spike p 0 a * centred p y a) := by
    unfold centred
    ring
  simp only [hm,(mean p).sub,(mean p).mul,spike_eval hp.ne_zero (centred_based p y),
    centred_mean hp,centred_zero hy,mul_zero,sub_zero]

def md (s : Finset Idl) := ∏ p ∈ s, p
def kernel (s : Finset Idl) (y x : R) : ℝ := ∏ p ∈ s, centred p y x
def Good (s : Finset Idl) (y : R) : Prop := ∀ p ∈ s, red p y ≠ 0
def Primes (s : Finset Idl) : Prop := ∀ p ∈ s, Prime p

variable {s t : Finset Idl}

theorem Primes.sub (hs : Primes s) (ht : t ⊆ s) : Primes t := fun p h => hs p (ht h)
theorem Good.sub (hs : Good s y) (ht : t ⊆ s) : Good t y := fun p h => hs p (ht h)
theorem Primes.union (hs : Primes s) (ht : Primes t) : Primes (s ∪ t) :=
  fun p h => (mem_union.mp h).elim (hs p) (ht p)

theorem Primes.nz (hs : Primes s) : md s ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero

theorem md_mono (hs : s ⊆ t) : md s ∣ md t := prod_dvd_prod_of_subset s t id hs

theorem kernel_based (s : Finset Idl) (y : R) : Based (md s) (kernel s y) := by
  intro x z e
  apply prod_congr rfl
  intro p hp
  exact (centred_based p y).lift (dvd_prod_of_mem id hp) e

theorem prod_means (hs : Primes s) (f : Idl → R → ℝ)
    (hf : ∀ p ∈ s, Based p (f p)) :
    mean (md s) (fun x => ∏ p ∈ s, f p x) = ∏ p ∈ s, mean p (f p) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,md,mean_const one_ne_zero]
  | @insert p s hp ih =>
    have ht := hs.sub (subset_insert p s)
    have hq := hs p (mem_insert_self _ _)
    have he : IsCoprime p (md s) :=
      IsCoprime.prod_right fun q h => coprime_distinct hq (ht q h) (by rintro rfl; exact hp h)
    have hb : Based (md s) (fun x => ∏ q ∈ s, f q x) := by
      intro x z e
      exact prod_congr rfl fun q h => (hf q (mem_insert_of_mem h)).lift (dvd_prod_of_mem id h) e
    rw [show md (insert p s) = p * md s from prod_insert hp]
    simp only [prod_insert hp]
    rw [mean_prod hq.ne_zero ht.nz he (hf p (mem_insert_self _ _)) hb,
      ih ht (fun q h => hf q (mem_insert_of_mem h))]

theorem kernel_pair (hs : Primes s) (hy : Good s y) (x : R) :
    mean (md s) (fun a => kernel s x a * kernel s y a) =
      invN (md s) * kernel s y x := by
  unfold kernel
  simp only [← prod_mul_distrib]
  rw [prod_means hs _ (fun p _ => (centred_based p x).mul (centred_based p y))]
  rw [prod_congr rfl (fun p hp => centred_pair (hs p hp) (hy p hp) x),prod_mul_distrib]
  simp only [md,invN,mass_prod,prod_inv_distrib]

end Residues
end Disc47
