import Conjectures.Goldbach.GmxRoughFifthMass.QuadraticCharge

/-!
Certified vectors for the first-forbidden-prime sieve

A certificate may choose its supports and its vector separately at each
prime. The estimates below allow either explicit weights or an energy
bound from the Selberg dual. Only the normalized row and its cost enter
the final comparison with the sifted mass.
-/

noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Sieve
open Finset Real Rows

variable {n q : ℕ} {S : Finset (Finset ℕ)} {u : Finset ℕ → ℝ}

private lemma row_den_pos (hq : 3 ≤ q) : 0 < (q : ℝ) - 1 := by
  have : (3 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- A uniform bound on the logarithms puts the row cost in the form
optimized by `Sieve.cost_bound`. -/
theorem vectorCost_le_energy (L : ℝ) (hq : 3 ≤ q) (hS : S ⊆ supports q)
    (hu : ∀ s ∈ S, 0 ≤ u s) {C : ℝ}
    (hlog : ∀ s ∈ S, log ((q : ℝ) * (d s : ℝ) ^ 2) ≤ C) :
    vectorCost L q S u ≤ 1 / ((q : ℝ) - 1) *
      energy S c (Tail.principal L * C * ((q : ℝ) - 1)) u := by
  have hcu : ∀ s ∈ S, 0 ≤ c s * u s :=
    fun s hs => mul_nonneg (c_pos (hS hs)).le (hu s hs)
  have hlin := sum_nonneg hcu
  have hq' := row_den_pos hq
  have hle : (∑ s ∈ S, c s * u s * log ((q : ℝ) * (d s : ℝ) ^ 2)) ≤
      (∑ s ∈ S, c s * u s) * C := by
    rw [sum_mul]
    exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hlog s hs) (hcu s hs)
  unfold vectorCost
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle
    (mul_nonneg (by unfold Tail.principal; positivity) hlin))) ?_
  unfold energy
  field_simp
  exact le_of_eq (by ring)

/-- Turn a lower bound on the dual, valid for every nonnegative parameter,
into a normalized row with an explicit cost bound. -/
theorem vector_of_dual {L C V H : ℝ} (hq : 3 ≤ q) (hS : S ⊆ supports q)
    (hC : 0 < C) (hlog : ∀ s ∈ S, log ((q : ℝ) * (d s : ℝ) ^ 2) ≤ C)
    (hV : 0 < V) (hH : 0 < H)
    (hdual : ∀ a : ℝ, 0 ≤ a →
      H ≤ V * dual S c (Tail.principal L * C * ((q : ℝ) - 1)) a) :
    ∃ u : Finset ℕ → ℝ, (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧
      vectorCost L q S u ≤ 1 / ((q : ℝ) - 1) * (V / H) := by
  have hq' := row_den_pos hq
  have hη : 0 < Tail.principal L * C * ((q : ℝ) - 1) := by
    unfold Tail.principal
    positivity
  obtain ⟨u, hu, hsum, henergy⟩ := cost_bound S c (fun _ hs => c_pos (hS hs)) hη hV hH hdual
  exact ⟨u, hu, hsum, (vectorCost_le_energy L hq hS hu hlog).trans
    (mul_le_mul_of_nonneg_left henergy (by positivity))⟩

/-- Reciprocal weights on a truncated support. A lower bound `D` on the
normalizing sum controls the diagonal, while the pointwise bound `M`
on `c` controls the error independently of the number of supports. -/
theorem vector_of_reciprocals (L : ℝ) (hq : 3 ≤ q) (hS : S ⊆ supports q)
    {D M C : ℝ} (hD : 0 < D) (hden : D ≤ ∑ s ∈ S, 1 / c s)
    (hM : ∀ s ∈ S, c s ≤ M) (hC : 0 ≤ C)
    (hlog : ∀ s ∈ S, log ((q : ℝ) * (d s : ℝ) ^ 2) ≤ C) :
    ∃ u : Finset ℕ → ℝ, (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧
      vectorCost L q S u ≤ 1 / (((q : ℝ) - 1) * D) + Tail.principal L * C * M ^ 2 := by
  let A := ∑ s ∈ S, 1 / c s
  have hA : 0 < A := hD.trans_le hden
  let u := fun s => 1 / c s / A
  have hu : ∀ s ∈ S, 0 ≤ u s :=
    fun _ hs => div_nonneg (one_div_pos.mpr (c_pos (hS hs))).le hA.le
  have hsum : (∑ s ∈ S, u s) = 1 := by
    unfold u
    rw [← sum_div]
    exact div_self hA.ne'
  have hdiag : (∑ s ∈ S, c s * u s ^ 2) = 1 / A := by
    calc
      _ = ∑ s ∈ S, u s * (1 / A) := by
        apply sum_congr rfl
        intro s hs
        have hc := c_pos (hS hs)
        unfold u
        field_simp
      _ = _ := by rw [← sum_mul, hsum, one_mul]
  have hlin : (∑ s ∈ S, c s * u s) ≤ M := by
    calc
      _ ≤ ∑ s ∈ S, M * u s :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hM s hs) (hu s hs)
      _ = M := by rw [← mul_sum, hsum, mul_one]
  have hlin' : 0 ≤ ∑ s ∈ S, c s * u s :=
    sum_nonneg fun s hs => mul_nonneg (c_pos (hS hs)).le (hu s hs)
  have hq' := row_den_pos hq
  have hp : 0 ≤ Tail.principal L := by unfold Tail.principal; positivity
  refine ⟨u, hu, hsum, (vectorCost_le_energy L hq hS hu hlog).trans ?_⟩
  rw [energy, hdiag]
  calc
    _ ≤ 1 / ((q : ℝ) - 1) *
        (1 / D + Tail.principal L * C * ((q : ℝ) - 1) * M ^ 2) := by
      gcongr
    _ = _ := by field_simp

/-- At the first forbidden prime every earlier local factor is one. -/
lemma vectorRow_eq_one {b : ℕ} (hq : q ∈ moduli n) (hS : S ⊆ supports q)
    (hsum : (∑ s ∈ S, u s) = 1) (h : ∀ p ∈ moduli n, p < q → ¬bad n p b) :
    vectorRow n S u b = 1 :=
  linear_normalization S u (basis n) b hsum fun _ hs => basis_eq_one hq (hS hs) h

/-- Direct version for a family of normalized vectors indexed by the row prime. -/
theorem ratio_of_vector_family (hn : 442414 < n) (he : Even n)
    (S : ℕ → Finset (Finset ℕ)) (u : ℕ → Finset ℕ → ℝ)
    (hS : ∀ q ∈ moduli n, S q ⊆ supports q)
    (hu : ∀ q ∈ moduli n, ∀ s ∈ S q, 0 ≤ u q s)
    (hsum : ∀ q ∈ moduli n, (∑ s ∈ S q, u q s) = 1) :
    1 - Tail.principal (log n) - (∑ q ∈ moduli n, vectorCost (log n) q (S q) (u q)) ≤
      ratio n := by
  refine ratio_lower hn he (fun q => vectorRow n (S q) (u q)) _ ?_ ?_
  · intro b _ q hq _ h
    exact vectorRow_eq_one hq (hS q hq) (hsum q hq) h
  · intro q hq
    simpa only [charge, hit, ite_mul, one_mul, zero_mul] using
      quadratic_upper hn hq (hS q hq) (hu q hq)

/-- Each prime may have its own witness and cost upper bound. No support
outside the chosen finite subcollection needs to be enumerated. -/
theorem ratio_of_vectors (hn : 442414 < n) (he : Even n) (cost : ℕ → ℝ)
    (hv : ∀ q ∈ moduli n, ∃ (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ),
      S ⊆ supports q ∧ (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧
        vectorCost (log n) q S u ≤ cost q) :
    1 - Tail.principal (log n) - (∑ q ∈ moduli n, cost q) ≤ ratio n := by
  choose! S u hS hu hsum hcost using hv
  exact (sub_le_sub_left (sum_le_sum hcost) _).trans
    (ratio_of_vector_family hn he S u hS hu hsum)

/-- For an interval certificate the lower endpoint `L` can be used for
every error factor. The sum may also include additional primes, provided
the upper costs there are nonnegative. -/
theorem ratio_of_vector_bounds (hn : 442414 < n) (he : Even n)
    {L : ℝ} (hL : L ≤ log n) {P : Finset ℕ} (hP : moduli n ⊆ P)
    (cost : ℕ → ℝ) (hcost : ∀ q ∈ P, 0 ≤ cost q)
    (hv : ∀ q ∈ moduli n, ∃ (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ),
      S ⊆ supports q ∧ (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧
        vectorCost L q S u ≤ cost q) :
    1 - Tail.principal L - (∑ q ∈ P, cost q) ≤ ratio n := by
  have hp : Tail.principal (log n) ≤ Tail.principal L := by
    unfold Tail.principal
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  have hsum : (∑ q ∈ moduli n, cost q) ≤ ∑ q ∈ P, cost q :=
    sum_le_sum_of_subset_of_nonneg hP (fun q hq _ => hcost q hq)
  refine (sub_le_sub (sub_le_sub le_rfl hp) hsum).trans (ratio_of_vectors hn he cost ?_)
  intro q hq
  obtain ⟨S, u, hS, hu, hu1, hc⟩ := hv q hq
  exact ⟨S, u, hS, hu, hu1, (vectorCost_antitone hS hu hL).trans hc⟩

end Conjectures.Goldbach.GmxRoughFifthMass.Sieve
