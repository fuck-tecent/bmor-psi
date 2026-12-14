import Mathlib
import Main
import Conjectures.Goldbach.Ogp12SieveShift.SsInput
import Conjectures.Goldbach.Ogp12SieveShift.SsARay
import Conjectures.Goldbach.Ogp12SieveShift.SsASquare
import Conjectures.Goldbach.Ogp12SieveShift.SsSFinish
import Conjectures.Goldbach.Ogp12SieveShift.SsEarly
import Conjectures.Goldbach.Ogp12SieveShift.SsLate

/- Fixed even shifts of primes with a prime coordinate.
Based on Corollary 2 and estimate (1.16) of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin,
revision c2efbcab, and on the verified GaussianChenRepresentation,
Ogp12ErdosTotal, Ogp12FiPrimes and FiSwitchedP6AndLargestPrime
developments. Portions adapted under Apache-2.0.
The first sieve uses the level approaching 1/8. For large divisors
switch to Gaussian primes, sieve the real coordinate, and exclude
the other small factors of the shift at the same time. -/

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Ogp12ErdosTotal_aux
open Ogp12FiPrimes_aux (primeIntegral)
open scoped Classical
noncomputable section

def ssTarget (h : ℤ) (X : ℕ) :=
  (Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
    (∃ u v : ℕ, Nat.Prime u ∧ p=u^2+v^2) ∧
    0 < ((p:ℤ)+h).toNat ∧ Squarefree ((p:ℤ)+h).toNat ∧
    ((p:ℤ)+h).toNat.primeFactorsList.length ≤ 6 ∧
    ∀ q ∈ ((p:ℤ)+h).toNat.primeFactors, X ≤ q^56)

lemma ssSubset (h : ℤ) (X : ℕ) :
    (ssRough (-h) X).filter (fun p => Squarefree (ssN (-h) p) ∧
      (ssN (-h) p).primeFactorsList.length ≤ 6) ⊆ ssTarget h X := by
  intro p hp
  obtain ⟨hr,hs,hl⟩ := mem_filter.mp hp
  obtain ⟨ha,hq⟩ := ssRough_mem.mp hr
  obtain ⟨hx,hp',hu,_⟩ := ssA_mem.mp ha
  have hn := ssN_pos ha
  have he : ssN (-h) p = ((p:ℤ)+h).toNat := by simp [ssN]
  rw [he] at hs hl hn hq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hx⟩,hp',hu,hn,hs,hl,?_⟩
  intro q h
  have ht := pow_le_pow_left₀ (by unfold ssZ; positivity : 0 ≤ ssZ X) (hq q h) 56
  rw [ssZ,← Real.rpow_mul_natCast (by positivity),show (1/56:ℝ) * (56:ℕ) = 1 by norm_num,
    Real.rpow_one] at ht
  exact_mod_cast ht

lemma ssFinal (hv : SsVolume) (hb : SsBV) (hr : SsRay)
    (h : ℤ) (hn : h ≠ 0) (he : Even h) :
    ∀ᶠ X : ℕ in atTop, 5.27 * ssS (-h) * psi 1 * primeIntegral X / Real.log X ≤
      (ssTarget h X).card := by
  have hc := neg_ne_zero.mpr hn
  have hh : Even (-h) := he.neg
  have hdata := ss_finish hv hc (by
    filter_upwards [ssEarly hv hb hc hh, ssLate hv hr hc hh, ss_nonsq hv hc]
      with X h1 h2 h3
    exact ⟨h1.1,h1.2,h2,h3⟩)
  filter_upwards [hdata] with X hX
  exact hX.trans (Nat.cast_le.mpr (card_le_card (ssSubset h X)))

end
end Conjectures.Goldbach.Ogp12SieveShift_aux

open Conjectures.Goldbach.Ogp12SieveShift_aux

theorem Conjectures.Goldbach.Ogp12SieveShift : (by
  classical
  exact
    let a : ℕ := 1
    let b : ℕ := 1
    let F := fun u v : ℕ => a*u^2 + b*v^2
    let r := fun p : ℕ => ((Finset.range p).filter (fun v => F 1 v % p = 0)).card
    let Ψ := fun q : ℕ => Filter.limUnder Filter.atTop (fun N : ℕ =>
      ∏ p ∈ (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), (1 - (r p : ℝ)/p)/(1-1/(p : ℝ)))
    let H := fun q c : ℕ => if Nat.Coprime c q then
      Ψ q / (Nat.totient q : ℝ)^2 * (((Finset.range q ×ˢ Finset.range q).filter (fun z => Nat.Coprime z.1 q ∧ F z.1 z.2 % q = c % q)).card : ℝ) else 0
    let M := fun y : ℝ => (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
      let w := (a : ℝ)*u^2+b*v^2
      if 3 ≤ w ∧ w ≤ y then 1/(Real.log u * Real.log w) else 0)/2
    ∀ h : ℤ, h ≠ 0 → Even h → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let c : ℤ := -h
    let g := fun p : ℕ => if p = 2 then (0 : ℝ) else H p (c % (p : ℤ)).toNat / Ψ 1
    let S := Filter.limUnder Filter.atTop (fun m : ℕ => ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, (1-g p)/(1-1/(p : ℝ)))
    let n := fun p : ℕ => ((p : ℤ)+h).toNat
    let T := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ (∃ u v : ℕ, Nat.Prime u ∧ p=u^2+v^2) ∧
      0 < n p ∧ Squarefree (n p) ∧ (n p).primeFactorsList.length ≤ 6 ∧ ∀ q ∈ (n p).primeFactors, X ≤ q^56)
    5.27*S*Ψ 1*M X / Real.log X ≤ T.card) := by
  dsimp only
  intro h hn he
  exact Filter.eventually_atTop.1 (ssFinal ssVolume ssBV ss_ray h hn he)
