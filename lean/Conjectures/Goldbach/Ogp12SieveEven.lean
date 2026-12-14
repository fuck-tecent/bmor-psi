import Mathlib
import Main
import Conjectures.Goldbach.Ogp12SieveShift.SsInput
import Conjectures.Goldbach.Ogp12SieveShift.SsARay
import Conjectures.Goldbach.Ogp12SieveEven.SeALate
import Conjectures.Goldbach.Ogp12SieveEven.SeSquare
import Conjectures.Goldbach.Ogp12SieveEven.SeEarly
import Conjectures.Goldbach.Ogp12SieveEven.SeFinish

/- The even row of Corollary 2 in OurGoldbachProofs/fouvry-iwaniec-bv-and-artin.
The sieve arguments adapt the Apache-2.0 modules of Ogp12SieveShift.
For the shift X, divisibility of X-p imposes the progression p congruent
to X. The density bounds are uniform in the residue, with a separate
estimate for the primes dividing X in the tail of the singular series. -/

namespace Conjectures.Goldbach.Ogp12SieveEven_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

open Ogp12FiPrimes_aux (primeIntegral)

def seTarget (X : ℕ) :=
  (Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧
    (∃ u v : ℕ, Nat.Prime u ∧ p=u^2+v^2) ∧
    0 < seN X p ∧ Squarefree (seN X p) ∧ (seN X p).primeFactorsList.length ≤ 6 ∧
    ∀ q ∈ (seN X p).primeFactors, X ≤ q^56)

lemma seSubset (X : ℕ) :
    (seRough X).filter (fun p => Squarefree (seN X p) ∧
      (seN X p).primeFactorsList.length ≤ 6) ⊆ seTarget X := by
  intro p hp
  obtain ⟨hr,hs,hl⟩ := mem_filter.mp hp
  obtain ⟨ha,hq⟩ := seRough_mem.mp hr
  obtain ⟨hx,hp',hu,_⟩ := seA_mem.mp ha
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le,hx⟩,hp',hu,seN_pos ha,hs,hl,?_⟩
  intro q h
  have ht := pow_le_pow_left₀ (by unfold ssZ; positivity : 0 ≤ ssZ X) (hq q h) 56
  rw [ssZ,← Real.rpow_mul_natCast (by positivity),show (1/56:ℝ) * (56:ℕ) = 1 by norm_num,
    Real.rpow_one] at ht
  exact_mod_cast ht

lemma seFinal (hv : SsVolume) (hb : SsBV) (hr : SsRay) :
    ∀ᶠ X : ℕ in atTop, Even X → 5.27 * ssS X * psi 1 * primeIntegral X / Real.log X ≤
      (seTarget X).card := by
  have hdata := se_finish hv (by
    filter_upwards [seEarly hv hb, seLate hv hr, se_nonsq hv]
      with X h1 h2 h3
    intro he
    exact ⟨(h1 he).1,(h1 he).2,h2 he,h3⟩)
  filter_upwards [hdata] with X hX
  intro he
  exact (hX he).trans (Nat.cast_le.mpr (card_le_card (seSubset X)))

end
end Conjectures.Goldbach.Ogp12SieveEven_aux

open Conjectures.Goldbach.Ogp12SieveEven_aux Conjectures.Goldbach.Ogp12SieveShift_aux

theorem Conjectures.Goldbach.Ogp12SieveEven : (by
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
    Even X → let c : ℤ := X
    let g := fun p : ℕ => if p = 2 then (0 : ℝ) else H p (c % (p : ℤ)).toNat / Ψ 1
    let S := Filter.limUnder Filter.atTop (fun m : ℕ => ∏ p ∈ (Finset.Icc 2 m).filter Nat.Prime, (1-g p)/(1-1/(p : ℝ)))
    let n := fun p : ℕ => X-p
    let T := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ (∃ u v : ℕ, Nat.Prime u ∧ p=u^2+v^2) ∧
      0 < n p ∧ Squarefree (n p) ∧ (n p).primeFactorsList.length ≤ 6 ∧ ∀ q ∈ (n p).primeFactors, X ≤ q^56)
    5.27*S*Ψ 1*M X / Real.log X ≤ T.card) := by
  exact Filter.eventually_atTop.1 (seFinal ssVolume ssBV ss_ray)
