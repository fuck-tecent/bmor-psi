import Mathlib
import Main
import Conjectures.Goldbach.Ogp12SieveShift.SsInput
import Conjectures.Goldbach.Ogp12SieveShift.SsARay
import Conjectures.Goldbach.Ogp12SieveQuarter.SqPCount
import Conjectures.Goldbach.Ogp12SieveQuarter.SqALate
import Conjectures.Goldbach.Ogp12SieveQuarter.SqSquare
import Conjectures.Goldbach.Ogp12SieveQuarter.SqEarly
import Conjectures.Goldbach.Ogp12SieveQuarter.SqFinish

/- The third row of Corollary 2 of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin
at c2efbcab. The proof adapts the distribution, sifting, and Richert weight
arguments of Ogp12SieveShift to the quarter shift under the Apache-2.0 license.
The odd divisor d corresponds to 4d+1 modulo 8d. The switched sieve retains
the norm class 5 modulo 8 and an odd real coordinate. -/

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

open Ogp12FiPrimes_aux (primeIntegral)

def sqTarget (X : ℕ) :=
  (Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
    (∃ u v : ℕ, Nat.Prime u ∧ p=u^2+v^2) ∧ p % 8 = 5 ∧
    0 < sqN p ∧ Squarefree (sqN p) ∧ (sqN p).primeFactorsList.length ≤ 6 ∧
    ∀ q ∈ (sqN p).primeFactors, X ≤ q^56)

lemma sqSubset (X : ℕ) :
    (sqRough X).filter (fun p => Squarefree (sqN p) ∧
      (sqN p).primeFactorsList.length ≤ 6) ⊆ sqTarget X := by
  intro p hp
  obtain ⟨hr,hs,hl⟩ := mem_filter.mp hp
  obtain ⟨ha,hq⟩ := sqRough_mem.mp hr
  obtain ⟨hx,hp',hu,he⟩ := sqA_mem.mp ha
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hx⟩,hp',hu,he,sqN_pos ha,hs,hl,?_⟩
  intro q h
  have ht := pow_le_pow_left₀ (by unfold ssZ; positivity : 0 ≤ ssZ X) (hq q h) 56
  rw [ssZ,← Real.rpow_mul_natCast (by positivity),show (1/56:ℝ) * (56:ℕ) = 1 by norm_num,
    Real.rpow_one] at ht
  exact_mod_cast ht

lemma sqFinal (hv : SsVolume) (hb : SsBV) (hr : SqARay) :
    ∀ᶠ X : ℕ in atTop, 5.27 * ssS 1 * psi 1 * primeIntegral X / (2*Real.log X) ≤
      (sqTarget X).card := by
  have hdata := sq_finish hv (by
    filter_upwards [sqEarly hv hb, sqLate hv hr, sq_nonsq hv]
      with X h1 h2 h3
    exact ⟨h1.1,h1.2,h2,h3⟩)
  filter_upwards [hdata] with X hX
  exact hX.trans (Nat.cast_le.mpr (card_le_card (sqSubset X)))

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux

open Conjectures.Goldbach.Ogp12SieveQuarter_aux Conjectures.Goldbach.Ogp12SieveShift_aux

theorem Conjectures.Goldbach.Ogp12SieveQuarter : (by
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
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let c : ℤ := 1
    let g := fun p : ℕ => if p = 2 then (0 : ℝ) else H p (c % (p : ℤ)).toNat / Ψ 1
    let S := Filter.limUnder Filter.atTop (fun m : ℕ => ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, (1-g p)/(1-1/(p : ℝ)))
    let n := fun p : ℕ => (p-1)/4
    let T := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ (∃ u v : ℕ, Nat.Prime u ∧ p=u^2+v^2) ∧
      p % 8 = 5 ∧ 0 < n p ∧ Squarefree (n p) ∧ (n p).primeFactorsList.length ≤ 6 ∧ ∀ q ∈ (n p).primeFactors, X ≤ q^56)
    5.27*S*Ψ 1*M X / (2*Real.log X) ≤ T.card) := by
  exact Filter.eventually_atTop.1 (sqFinal ssVolume ssBV (sqCountRay ss_ray))
