import Mathlib

namespace Task4791Analytic
def oddComps105 : List ℕ :=
  [9, 15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 55, 57, 63, 65, 69, 75, 77, 81, 85, 87, 91, 93, 95, 99, 105]
private lemma oddComps105_mem_check :
    ∀ q ∈ Finset.Icc 3 105, (q % 2 = 1 ∧ ¬ Nat.Prime q) → q ∈ oddComps105 := by
  decide +kernel
theorem mem_oddComps105 {q : ℕ} (h3 : 3 ≤ q) (h105 : q ≤ 105) (hodd : Odd q) (hnp : ¬ Nat.Prime q) :
    q ∈ oddComps105 := by
  have hmod : q % 2 = 1 := by rcases hodd with ⟨k, hk⟩; omega
  exact oddComps105_mem_check q (Finset.mem_Icc.mpr ⟨h3, h105⟩) ⟨hmod, hnp⟩
def sqRootCap (q : ℕ) : ℕ :=
  match q with
  | 9 | 25 | 27 | 49 | 81 => 2
  | 105 => 8
  | _ => 4
theorem sqRootCap_spec :
    ∀ q ∈ oddComps105, ∀ a < q, a.Coprime q →
      ((Finset.range q).filter (fun r => r.Coprime q ∧ (r * r) % q = a % q)).card ≤ sqRootCap q := by
  decide +kernel
def resPenNum (q : ℕ) : ℕ :=
  match q with
  | 9 => 403310
  | 15 => 566802
  | 21 => 401954
  | 25 => 175490
  | 27 => 187018
  | 33 => 271058
  | 35 => 299079
  | 39 => 238627
  | 45 => 301795
  | 49 => 126744
  | 51 => 198408
  | 55 => 237292
  | 57 => 185122
  | 63 => 249872
  | 65 => 222430
  | 69 => 165950
  | 75 => 175490
  | 77 => 207591
  | 81 => 118874
  | 85 => 204492
  | 87 => 147721
  | 91 => 198284
  | 93 => 143319
  | 95 => 198748
  | 99 => 210307
  | 105 => 299079
  | _ => 1000000
def highCut (q : ℕ) : ℕ :=
  match q with
  | 9 => 11200000000000
  | 15 => 10700000000000
  | 21 => 10600000000000
  | 25 => 10700000000000
  | 27 => 10800000000000
  | 33 => 10500000000000
  | 35 => 10300000000000
  | 39 => 10500000000000
  | 45 => 10400000000000
  | 49 => 10600000000000
  | 51 => 10600000000000
  | 55 => 10300000000000
  | 57 => 10600000000000
  | 63 => 10300000000000
  | 65 => 10300000000000
  | 69 => 10600000000000
  | 75 => 10300000000000
  | 77 => 10200000000000
  | 81 => 10600000000000
  | 85 => 10300000000000
  | 87 => 10600000000000
  | 91 => 10200000000000
  | 93 => 10600000000000
  | 95 => 10300000000000
  | 99 => 10300000000000
  | 105 => 10000000000000
  | _ => 110000000000000
open scoped BigOperators
noncomputable def thetaAP (x : ℕ) (q a : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (x + 1) with k % q = a % q ∧ Nat.Prime k, Real.log (k : ℝ)
noncomputable def rhsTheta (x : ℝ) : ℝ :=
  x / ((3360 : ℝ) * Real.log x) - (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x)
end Task4791Analytic
