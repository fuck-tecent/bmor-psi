import Conjectures.Goldbach.Ogp12ErdosDistinct.HalfInterface
import Conjectures.Goldbach.Ogp12ErdosDistinct.PrimesMesh

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

noncomputable section

namespace Primes

open Finset

def density (modulus residue : ℕ) : ℝ :=
  let roots := fun prime : ℕ => ((range prime).filter (fun arg => form 1 arg % prime = 0)).card
  let series := Filter.limUnder Filter.atTop (fun limit : ℕ =>
    ∏ prime ∈ (Icc 2 limit).filter (fun prime => Nat.Prime prime ∧ ¬ prime ∣ modulus),
      (1 - (roots prime : ℝ) / prime) / (1 - 1 / (prime : ℝ)))
  if Nat.Coprime residue modulus then
    series / (Nat.totient modulus : ℝ) ^ 2 *
      (((range modulus ×ˢ range modulus).filter (fun point => Nat.Coprime point.1 modulus ∧
        form point.1 point.2 % modulus = residue % modulus)).card : ℝ)
  else 0

theorem combine (moduli : Finset ℕ) (power limit cost : ℝ) (residues : ℕ → ℕ)
    (endpoints : ℕ → ℝ)
    (hh : (∑ modulus ∈ moduli, weight power modulus *
      |logCount (endpoints modulus) modulus (residues modulus) -
        density modulus (residues modulus) * disk true (endpoints modulus)|) ≤ limit)
    (he : (∑ modulus ∈ moduli, weight power modulus *
      |2 * distinctCount (endpoints modulus) modulus (residues modulus) -
        logCount (endpoints modulus) modulus (residues modulus)|) ≤ cost) :
    (∑ modulus ∈ moduli, weight power modulus *
      |distinctCount (endpoints modulus) modulus (residues modulus) -
        density modulus (residues modulus) * (disk true (endpoints modulus) / 2)|) ≤
      (cost + limit) / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine le_trans ?_ (add_le_add he hh)
  rw [Finset.sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun modulus _ => ?_
  rw [mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg power modulus)
  have htri (count approx main : ℝ) : |count - main / 2| * 2 ≤ |2 * count - approx| + |approx - main| := by
    have heq : |count - main / 2| * 2 = |2 * count - main| := by
      rw [show 2 * count - main = (count - main / 2) * 2 by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [heq]
    exact abs_sub_le _ _ _
  rw [← mul_div_assoc]
  exact htri _ _ _

end Primes

open Primes

set_option maxHeartbeats 1000000 in
theorem primes_of_half (h_half : HalfWeightedBound) : (by
  classical
  exact
    ∀ θ J C : ℝ, 0 < J → 0 ≤ C → 0 ≤ θ → θ < 1/8 → ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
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
    let pairs := fun (y : ℝ) (q c : ℕ) => (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter
      (fun z => F z.1 z.2.natAbs ≤ ⌊y⌋₊ ∧ F z.1 z.2.natAbs % q = c % q)
    let P := fun (y : ℝ) (q c : ℕ) => ((((pairs y q c).filter (fun z => Nat.Prime z.1 ∧ Nat.Prime (F z.1 z.2.natAbs))).image (fun z => F z.1 z.2.natAbs)).card : ℝ)
    let Q := Finset.Icc 1 ⌊X^θ⌋₊
    ∀ c : ℕ → ℕ,
    ∀ y : ℕ → ℝ, (∀ q ∈ Q, 0 ≤ y q ∧ y q ≤ X) →
    (∑ q ∈ Q, (q.divisors.card : ℝ)^C * |P (y q) q (c q) - H q (c q)*M (y q)|) ≤ K * X / (Real.log X ^ J)) := by
  intro θ J C hJ hC hθ hθ'
  obtain ⟨main, start, hmain, hbound⟩ := h_half θ J C hJ hC hθ hθ'
  obtain ⟨cost, threshold, hcost, herror⟩ := aggregate_error θ J C hθ'
  refine ⟨(cost + main) / 2, max 3 (max start threshold), by positivity, fun X hX => ?_⟩
  have hthree := (le_max_left _ _).trans hX
  have hlarge := (le_max_right _ _).trans hX
  have hstart : start ≤ X := (le_max_left _ _).trans hlarge
  have hthreshold : threshold ≤ X := (le_max_right _ _).trans hlarge
  let moduli := Finset.Icc 1 ⌊X ^ θ⌋₊
  change ∀ residues : ℕ → ℕ, ∀ endpoints : ℕ → ℝ,
    (∀ modulus ∈ moduli, 0 ≤ endpoints modulus ∧ endpoints modulus ≤ X) →
    (∑ modulus ∈ moduli, weight C modulus *
      |distinctCount (endpoints modulus) modulus (residues modulus) -
        density modulus (residues modulus) * (disk true (endpoints modulus) / 2)|) ≤ _
  intro residues endpoints hb
  have hh := remove_log X C (main * X / Real.log X ^ J) moduli residues
    (fun modulus => density modulus (residues modulus)) endpoints hb (hbound X hstart residues)
  have he := herror X hthreshold (fun modulus =>
      |2 * distinctCount (endpoints modulus) modulus (residues modulus) -
        logCount (endpoints modulus) modulus (residues modulus)|)
    (fun modulus hm => point_error (hb modulus hm).2 hthree modulus (residues modulus))
  refine (combine moduli C _ _ residues endpoints hh he).trans ?_
  exact le_of_eq (by ring)

end

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
