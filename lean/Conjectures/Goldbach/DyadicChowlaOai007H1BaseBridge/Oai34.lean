import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai16
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai25
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai31
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai32
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai33

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai34: 13 source units.
-/

namespace DyadicChowlaOai007

section MWalksProhibitedCostComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def prohibitedCostCircuit {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) : AC0Circuit m :=
  AC0Circuit.conjunction (fun b : Bool => if b then c.relabel index else
    (degreeSubsetCircuit univ).relabel qindex)

lemma prohibitedCostCircuit_eval {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (x : BooleanCube m) :
    (prohibitedCostCircuit c index qindex).eval x = true ↔
      (∀ i, x (qindex i) = true) ∧ c.eval (fun i => x (index i)) = true := by
  rw [prohibitedCostCircuit, AC0Circuit.conjunction_eval]
  simp only [Bool.forall_bool, Bool.false_eq_true, ite_false, ite_true,
    AC0Circuit.relabel_eval, degreeSubsetCircuit_eval]
  have he : (univ : Finset (Fin t)) ⊆ activeState (fun i => x (qindex i)) ↔
      ∀ i, x (qindex i) = true := by
    simp only [subset_iff, mem_univ, activeState, mem_filter, true_and, forall_const]
  rw [he]

lemma prohibitedCostCircuit_depth {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (hc : c.depth ≤ 2) :
    (prohibitedCostCircuit c index qindex).depth ≤ 3 := by
  apply AC0Circuit.conjunction_depth
  intro b
  cases b
  · exact (AC0Circuit.relabel_depth _ _).trans ((degreeSubsetCircuit_depth _).trans (by omega))
  · exact (AC0Circuit.relabel_depth _ _).trans hc

lemma prohibitedCostCircuit_size {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) :
    (prohibitedCostCircuit c index qindex).size ≤ 2 + t + c.size := by
  rw [prohibitedCostCircuit, AC0Circuit.conjunction_size]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  have hq := AC0Circuit.relabel_size qindex (degreeSubsetCircuit (univ : Finset (Fin t)))
  have hp := AC0Circuit.relabel_size index c
  simp only [degreeSubsetCircuit_size, card_univ, Fintype.card_fin] at hq
  omega

lemma prohibitedCostCircuit_size_exp {n m t : ℕ} (c : AC0Circuit n)
    (index : Fin n → Fin m) (qindex : Fin t → Fin m) (L : ℝ)
    (hL : 4800 ≤ L) (ht : (t : ℝ) ≤ 100 * Real.log L)
    (hc : (c.size : ℝ) ≤ Real.exp (104 * L ^ 2)) :
    ((prohibitedCostCircuit c index qindex).size : ℝ) ≤ Real.exp (L ^ 3) := by
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hraw : ((prohibitedCostCircuit c index qindex).size : ℝ) ≤ 2 + t + c.size := by
    exact_mod_cast prohibitedCostCircuit_size c index qindex
  have hsmall : 2 + (t : ℝ) ≤ Real.exp (104 * L ^ 2) := by
    have he := Real.add_one_le_exp (104 * L ^ 2)
    nlinarith [sq_nonneg (L - 1)]
  calc
    _ ≤ 2 * Real.exp (104 * L ^ 2) := by linarith
    _ ≤ Real.exp (1 + 104 * L ^ 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hsq : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      have hh := mul_nonneg (sq_nonneg L) (show 0 ≤ L - 105 by linarith)
      nlinarith)

theorem BravermanDepth22Input.eventually_prohibited_cost_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B s cap : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ retainedPrimeDivisors data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S (n + site) *
        if (q : ℤ) ∣ n + site ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + site) then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_positive_prime_cost_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro h J M B s cap data hB hpool hBL hs hcap hpair hdegree S hS hSL q hq hqdegree site a N hN
  let U := data.P ∪ data.Q
  let n := Fintype.card (ProhibitedInputs data.pairs h s)
  let I := Fin n ⊕ Fin (Fintype.card U)
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let cindex : Fin n → Fin (Fintype.card I) := fun i => e (Sum.inl i)
  let uindex : Fin (Fintype.card U) → Fin (Fintype.card I) := fun i => e (Sum.inr i)
  let literal : Fin (Fintype.card I) → U × ℤ := fun i =>
    Sum.elim (fun j => ((data.prohibitedLiteral s j).1, site + (data.prohibitedLiteral s j).2))
      (fun j => ((Fintype.equivFin U).symm j, site)) (e.symm i)
  let index : Fin (Fintype.card S) → Fin (Fintype.card I) :=
    fun i => uindex (primeSubsetIndex U S hS i)
  let qindex : Fin (Fintype.card q.primeFactors) → Fin (Fintype.card I) :=
    fun i => uindex (primeSubsetIndex U q.primeFactors
      ((retainedPrimeDivisor_factors data.Q data.primeQ hq).trans subset_union_right) i)
  let c := prohibitedCostCircuit (prohibitedCircuit data.pairs h s) cindex qindex
  let bad := fun n : ℤ => (q : ℤ) ∣ n + site ∧
    ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + site)
  have hindex (i : Fin (Fintype.card S)) :
      (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site := by
    simp only [literal, index, uindex, Equiv.symm_apply_apply, Sum.elim_inr]
    exact ⟨primeSubsetIndex_value U S hS i, trivial⟩
  have hbad (n0 : ℤ) : c.eval
      (fun i => decide (((literal i).1.val : ℤ) ∣ n0 + (literal i).2)) = true ↔ bad n0 := by
    rw [prohibitedCostCircuit_eval]
    have hqbits : (∀ i, decide (((literal (qindex i)).1.val : ℤ) ∣
        n0 + (literal (qindex i)).2) = true) ↔ (q : ℤ) ∣ n0 + site := by
      simpa only [literal, qindex, uindex, Equiv.symm_apply_apply, Sum.elim_inr,
        primeSiteBits] using
        prime_divisor_all_bits U data.Q subset_union_right data.primeQ q hq (n0 + site)
    have hcbits : (fun i => decide (((literal (cindex i)).1.val : ℤ) ∣
        n0 + (literal (cindex i)).2)) = prohibitedInputAt data.pairs h s (n0 + site) := by
      funext i
      have hi := data.prohibitedLiteral_integer_input s (n0 + site) i
      rw [primeLiteral_integer_input] at hi
      simpa only [literal, cindex, Equiv.symm_apply_apply, Sum.elim_inl, add_assoc] using hi
    rw [hqbits, hcbits, prohibitedCircuit_correct data.pairs h s (n0 + site) data.whole_squarefree]
  have hsize : (c.size : ℝ) ≤ Real.exp (L ^ 3) := by
    apply prohibitedCostCircuit_size_exp _ _ _ L hL
    · simpa only [Fintype.card_coe] using hqdegree
    · exact prohibitedCircuit_size_quadratic data.pairs h s cap L (by linarith)
        hs hcap hpair hdegree
  have hc : c.depth ≤ 19 :=
    (prohibitedCostCircuit_depth _ _ _ (prohibitedCircuit_depth data.pairs h s)).trans (by omega)
  have hh := hb h J M B data hB hpool hBL S hS hSL q.primeFactors.card
    (Fintype.card I) hqdegree literal index site hindex c hc hsize bad hbad a N hN
  simpa [actualPaddingCoefficient, bad] using hh

end TwoPointCorrelations
end MWalksProhibitedCostComparison

section MWalksProhibitedRowComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def prohibitedPositiveRow {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (D : Finset ℕ)
    (padding : ℕ → Finset ℕ) (n : ℤ) : ℝ :=
  ∑ d ∈ D, ∑ q ∈ padding d,
    actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
      if (q : ℤ) ∣ n ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0

lemma prohibitedPositiveRow_nonneg {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (D : Finset ℕ)
    (padding : ℕ → Finset ℕ) (n : ℤ) : 0 ≤ prohibitedPositiveRow data s D padding n := by
  apply sum_nonneg
  intro d _
  apply sum_nonneg
  intro q _
  exact mul_nonneg (mul_nonneg (actualPaddingCoefficient_nonneg q)
    (positivePrimeWeight_nonneg _ _)) (by split_ifs <;> norm_num)

lemma ProhibitedPrimeFamily.prohibited_probability_translate {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s : ℕ) (site : ℤ) :
    (data.residueLaw B hB).probability (fun x =>
      ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x + site)) =
      (data.residueLaw B hB).probability (data.deletedEvent s B) := by
  let f := fun n : ℤ => if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n
    then (1 : ℝ) else 0
  have hf (n m : ℤ)
      (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) : f n = f m := by
    simp only [f, data.prohibitedSite_congr hB s n m hnm]
  have ht := data.residue_average_translate hB f hf site
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x) ↔
        data.deletedEvent s B x :=
    (data.deletedEvent_iff s B x (data.residueOrigin x) (data.residueOrigin_spec x)).symm
  simpa [FiniteLaw.probability, f, he] using ht

lemma prohibitedPositiveRow_le {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (D : Finset ℕ) (hD : D ⊆ primeTupleDivisors P)
    (padding : ℕ → Finset ℕ) (hpadding : ∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q)
    (n : ℤ) :
    prohibitedPositiveRow data s D padding n ≤ primeRowMajorant P data.Q n *
      if ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0 :=
  positive_rare_row_bound P hprime hdisjoint data.Q D data.primeQ hD padding hpadding n _

theorem BravermanDepth22Input.eventually_prohibited_row_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B s cap : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      ∀ (D : Finset ℕ),
      (∀ d ∈ D, d.primeFactors ⊆ data.P ∪ data.Q) →
      (∀ d ∈ D, (d.primeFactors.card : ℝ) ≤ L ^ 2) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N =>
          prohibitedPositiveRow data s D padding ((a + x.val : ℤ) + site)) -
        (data.residueLaw B hB).average (fun x =>
          prohibitedPositiveRow data s D padding (data.residueOrigin x + site))| ≤
          (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_prohibited_cost_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B s cap data hB hpool hBL hs hcap hpair hdegree D hD hcard
    padding hpadding hqdegree site a N hN
  let μ := data.residueLaw B hB
  let atom := fun (d q : ℕ) (n : ℤ) => actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
    if (q : ℤ) ∣ n ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0
  have hinner (d : D) :
      |uniformAverage (fun x : Fin N => ∑ q : padding d.val, atom d.val q.val ((a + x.val : ℤ) + site)) -
        μ.average (fun x => ∑ q : padding d.val, atom d.val q.val (data.residueOrigin x + site))| ≤
          (padding d.val).card * Real.exp (-(L ^ 9)) := by
    simpa only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] using
      uniformFiniteLaw_sum_error μ
        (fun (q : padding d.val) (x : Fin N) => atom d.val q.val ((a + x.val : ℤ) + site))
        (fun (q : padding d.val) x => atom d.val q.val (data.residueOrigin x + site))
        (fun _ => Real.exp (-(L ^ 9)))
        (fun q => hb h J M B s cap data hB hpool hBL hs hcap hpair hdegree
          d.val.primeFactors (hD _ d.property) (hcard _ d.property) q.val
          (hpadding _ d.property q.property) (hqdegree _ d.property _ q.property) site a N hN)
  have ht := uniformFiniteLaw_sum_error μ
    (fun (d : D) (x : Fin N) => ∑ q : padding d.val, atom d.val q.val ((a + x.val : ℤ) + site))
    (fun (d : D) x => ∑ q : padding d.val, atom d.val q.val (data.residueOrigin x + site))
    (fun d => (padding d.val).card * Real.exp (-(L ^ 9))) hinner
  have hqsum (d : ℕ) (n : ℤ) :
      (∑ q : padding d, atom d q.val n) = ∑ q ∈ padding d, atom d q n :=
    sum_coe_sort (padding d) (fun q : ℕ => atom d q n)
  have hdsum (n : ℤ) :
      (∑ d : D, ∑ q : padding d.val, atom d.val q.val n) =
        prohibitedPositiveRow data s D padding n := by
    simp only [hqsum]
    exact sum_coe_sort D (fun d : ℕ => ∑ q ∈ padding d, atom d q n)
  have herror : (∑ d : D, (padding d.val).card * Real.exp (-(L ^ 9))) =
      (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
    rw [sum_coe_sort D (fun d : ℕ => (padding d).card * Real.exp (-(L ^ 9))), ← sum_mul,
      Nat.cast_sum]
  simpa only [hdsum, herror, μ] using ht

end TwoPointCorrelations
end MWalksProhibitedRowComparison

section MBoundsActualRareDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma padding_pair_count_le (D : Finset ℕ) (padding : ℕ → Finset ℕ)
    (pairs : Finset (ℕ × ℕ))
    (hp : ∀ d ∈ D, ∀ q ∈ padding d, (d, q) ∈ pairs) :
    (∑ d ∈ D, (padding d).card) ≤ pairs.card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun z : (d : ℕ) × ℕ => (z.1, z.2))
  · intro z hz
    obtain ⟨hd, hq⟩ := mem_sigma.mp hz
    exact hp z.1 hd z.2 hq
  · intro x _ y _ hxy
    exact Sigma.ext (congrArg Prod.fst hxy) (by simpa using congrArg Prod.snd hxy)

theorem ModFiveThetaInput.eventually_prohibited_model_row (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (h M B s : ℕ)
      (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = centeredPrimePool E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.residueLaw B hB).probability (data.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      ∀ (A : ℝ), 0 ≤ A → A ≤ Real.exp (C * Real.log L) → ∀ site : ℤ,
      A * (data.residueLaw B hB).average (fun x =>
        prohibitedPositiveRow data s D padding (data.residueOrigin x + site)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) := by
  filter_upwards [hP.eventually_actual_rare_row E W C hW hC,
    eventually_ge_atTop (1 : ℝ)] with L hb hL
  intro h M B s data hp hq hB hprob D hD padding hpadding A hA hAcap site
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  let bad := fun x : ↥(data.P ∪ data.Q) → Fin B =>
    ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x + site)
  have hpbad : (data.residueLaw B hB).probability bad ≤
      Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) := by
    rw [data.prohibited_probability_translate hB s site]
    exact hprob
  have hrow (x : ↥(data.P ∪ data.Q) → Fin B) :
      prohibitedPositiveRow data s D padding (data.residueOrigin x + site) ≤
        primeRowMajorant P data.Q (data.residueOrigin x + site) * if bad x then 1 else 0 := by
    apply prohibitedPositiveRow_le data s P (centeredPrimeBands_prime E _ W _)
      (centeredPrimeBands_disjoint E _ W _ (Real.rpow_nonneg (by linarith) _) (by linarith))
      D hD padding hpadding
  exact (mul_le_mul_of_nonneg_left ((data.residueLaw B hB).average_mono hrow) hA).trans
    (hb h M B data hp hq hB site bad hpbad A hA hAcap)

theorem BravermanDepth22Input.eventually_actual_prohibited_deletion
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h M B s cap : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = centeredPrimePool E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      (data.residueLaw B hB).probability (data.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      (primeSupplyCount W L : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      (∀ d ∈ D, ∀ q ∈ padding d, (d, q) ∈ data.pairs) →
      ∀ (T : ℝ), 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        prohibitedPositiveRow data s D padding ((a + x.val : ℤ) + site)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) +
            T * data.pairs.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hc⟩ := hBr.eventually_prohibited_row_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hc, hP.eventually_prohibited_model_row E W C hW hC,
    eventually_ge_atTop (1 : ℝ)] with L hc hm hL
  intro h M B s cap data hp hq hB hpool hBL hs hcap hpair hdegree hprob hJ D hD
    padding hpadding hqdegree hpairs T hT hTcap site a N hN
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  have hprime := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  have hdisj := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
    (Real.rpow_nonneg (by linarith) _) (by linarith : 0 ≤ W)
  have hd (d : ℕ) (hd : d ∈ D) := primeTupleDivisors_arithmetic P hprime hdisj (hD hd)
  have hsupport (d : ℕ) (hmem : d ∈ D) : d.primeFactors ⊆ data.P ∪ data.Q := by
    apply (hd d hmem).2.2.trans
    rw [hp]
    exact subset_union_left
  have hcard (d : ℕ) (hmem : d ∈ D) : (d.primeFactors.card : ℝ) ≤ L ^ 2 := by
    rw [(hd d hmem).2.1]
    exact hJ
  have hcompare := hc h (primeSupplyCount W L) M B s cap data hB hpool hBL hs hcap
    hpair hdegree D hsupport hcard padding hpadding hqdegree site a N hN
  have hmodel := hm h M B s data hp hq hB hprob D hD padding hpadding T hT hTcap site
  have hcount : ((∑ d ∈ D, (padding d).card : ℕ) : ℝ) ≤ data.pairs.card := by
    exact_mod_cast padding_pair_count_le D padding data.pairs hpairs
  have hdiff := (le_abs_self _).trans hcompare
  have hdiffT := mul_le_mul_of_nonneg_left hdiff hT
  have hcountT := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-(L ^ 9))).le) hT
  nlinarith

end TwoPointCorrelations
end MBoundsActualRareDeletion

section MBoundsEndpointResidueAverage
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma positivePrimeWeight_residue_congr (S : Finset ℕ) (n m : ℤ)
    (hnm : ∀ p ∈ S, (n : ZMod p) = (m : ZMod p)) :
    positivePrimeWeight S n = positivePrimeWeight S m := by
  unfold positivePrimeWeight
  apply prod_congr rfl
  intro p hp
  have he : (p : ℤ) ∣ n ↔ (p : ℤ) ∣ m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hnm p hp]
  simp only [he]

lemma ProhibitedPrimeFamily.positive_divisor_event_average_endpoint {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (d q : ℕ) (hd : d.primeFactors ⊆ data.P ∪ data.Q)
    (hq : q ∈ retainedPrimeDivisors data.Q) (c : ℤ) (bad : ℤ → Prop)
    (hbad : ∀ n m, (∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) →
      (bad n ↔ bad m)) :
    (data.residueLaw B hB).average (fun x =>
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors (data.residueOrigin x) *
        if (q : ℤ) ∣ data.residueOrigin x ∧ bad (data.residueOrigin x + (d * q : ℕ) * c)
          then 1 else 0) =
    (data.residueLaw B hB).average (fun x =>
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors (data.residueOrigin x) *
        if (q : ℤ) ∣ data.residueOrigin x ∧ bad (data.residueOrigin x) then 1 else 0) := by
  let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
    if (q : ℤ) ∣ n ∧ bad n then 1 else 0
  have hF (n m : ℤ)
      (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) : F n = F m := by
    have hw := positivePrimeWeight_residue_congr d.primeFactors n m
      (fun p hp => hnm ⟨p, hd hp⟩)
    have hdiv := squarefree_divisor_congr data.Q q
      (retainedPrimeDivisor_squarefree data.Q data.primeQ hq)
      (retainedPrimeDivisor_factors data.Q data.primeQ hq) n m
      (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
    simp only [F, hw, hdiv, hbad n m hnm]
  calc
    _ = (data.residueLaw B hB).average (fun x => F (data.residueOrigin x + (d * q : ℕ) * c)) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      exact positive_divisor_endpoint d q (data.residueOrigin x) c bad
    _ = _ := data.residue_average_translate hB F hF ((d * q : ℕ) * c)

lemma ProhibitedPrimeFamily.prohibited_average_endpoint {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (s d q : ℕ) (hd : d.primeFactors ⊆ data.P ∪ data.Q)
    (hq : q ∈ retainedPrimeDivisors data.Q) (c : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors (data.residueOrigin x) *
        if (q : ℤ) ∣ data.residueOrigin x ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs)
            (data.residueOrigin x + (d * q : ℕ) * c) then 1 else 0) =
    (data.residueLaw B hB).average (fun x =>
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors (data.residueOrigin x) *
        if (q : ℤ) ∣ data.residueOrigin x ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x)
          then 1 else 0) :=
  data.positive_divisor_event_average_endpoint hB d q hd hq c _
    (fun n m hnm => data.prohibitedSite_congr hB s n m hnm)

end TwoPointCorrelations
end MBoundsEndpointResidueAverage

section MBoundsPositiveCostPeriodicity
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma ProhibitedPrimeFamily.paddingRejectionAtom_congr {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (S R : Finset ℕ)
    (hS : S ⊆ data.P ∪ data.Q) (hR : R ⊆ retainedPrimeDivisors data.Q)
    (eligible : ℕ → Prop) (L K : ℝ) (q : ℕ) (hq : q ∈ retainedPrimeDivisors data.Q)
    (n m : ℤ)
    (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) :
    paddingRejectionAtom data.Q S R eligible L K q n =
      paddingRejectionAtom data.Q S R eligible L K q m := by
  have hw := positivePrimeWeight_residue_congr S n m (fun p hp => hnm ⟨p, hS hp⟩)
  have hd := squarefree_divisor_congr data.Q q
    (retainedPrimeDivisor_squarefree data.Q data.primeQ hq)
    (retainedPrimeDivisor_factors data.Q data.primeQ hq) n m
    (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
  have hk := actualPaddingKeep_residue_congr data.Q data.primeQ R hR eligible L K n m
    (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
  simp only [paddingRejectionAtom, hw, hd, hk]

lemma ProhibitedPrimeFamily.padding_rejection_average_translate {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S R : Finset ℕ) (hS : S ⊆ data.P ∪ data.Q) (hR : R ⊆ retainedPrimeDivisors data.Q)
    (eligible : ℕ → Prop) (L K : ℝ) (q : ℕ) (hq : q ∈ retainedPrimeDivisors data.Q)
    (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      paddingRejectionAtom data.Q S R eligible L K q (data.residueOrigin x + site)) =
    (data.residueLaw B hB).average (fun x =>
      paddingRejectionAtom data.Q S R eligible L K q (data.residueOrigin x)) :=
  data.residue_average_translate hB _
    (fun n m hnm => data.paddingRejectionAtom_congr S R hS hR eligible L K q hq n m hnm) site

lemma ProhibitedPrimeFamily.prohibited_cost_average_translate {h J M B : ℕ}
    (data : ProhibitedPrimeFamily h J M) (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hS : S ⊆ data.P ∪ data.Q) (s q : ℕ)
    (hq : q ∈ retainedPrimeDivisors data.Q) (site : ℤ) :
    (data.residueLaw B hB).average (fun x => actualPaddingCoefficient q *
      positivePrimeWeight S (data.residueOrigin x + site) *
        if (q : ℤ) ∣ data.residueOrigin x + site ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x + site)
          then 1 else 0) =
    (data.residueLaw B hB).average (fun x => actualPaddingCoefficient q *
      positivePrimeWeight S (data.residueOrigin x) *
        if (q : ℤ) ∣ data.residueOrigin x ∧
          ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (data.residueOrigin x)
          then 1 else 0) := by
  let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S n *
    if (q : ℤ) ∣ n ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0
  have hF (n m : ℤ)
      (hnm : ∀ p : ↥(data.P ∪ data.Q), (n : ZMod p.val) = (m : ZMod p.val)) : F n = F m := by
    have hw := positivePrimeWeight_residue_congr S n m (fun p hp => hnm ⟨p, hS hp⟩)
    have hd := squarefree_divisor_congr data.Q q
      (retainedPrimeDivisor_squarefree data.Q data.primeQ hq)
      (retainedPrimeDivisor_factors data.Q data.primeQ hq) n m
      (fun p hp => hnm ⟨p, mem_union_right _ hp⟩)
    have hp := data.prohibitedSite_congr hB s n m hnm
    simp only [F, hw, hd, hp]
  exact data.residue_average_translate hB F hF site

end TwoPointCorrelations
end MBoundsPositiveCostPeriodicity

section MBoundsSourceDeletionTerms
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma uniformAverage_finset_sum {α ι : Type*} [Fintype α]
    (S : Finset ι) (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, uniformAverage (f i) := by
  unfold uniformAverage
  rw [sum_comm, sum_div]

lemma uniformAverage_prohibitedPositiveRow {α : Type*} [Fintype α] {h J M : ℕ}
    (data : ProhibitedPrimeFamily h J M) (s : ℕ) (D : Finset ℕ)
    (padding : ℕ → Finset ℕ) (f : α → ℤ) :
    uniformAverage (fun x => prohibitedPositiveRow data s D padding (f x)) =
      ∑ d ∈ D, ∑ q ∈ padding d, uniformAverage (fun x =>
        actualPaddingCoefficient q * positivePrimeWeight d.primeFactors (f x) *
          if (q : ℤ) ∣ f x ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (f x)
            then 1 else 0) := by
  simp only [prohibitedPositiveRow, uniformAverage_finset_sum]

noncomputable def positiveDeletionAtom (P Q R : Finset ℕ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ) (eligible : ℤ → ℕ → ℕ → Prop)
    (bad : ℤ → ℤ → Prop) (j : ℤ) (d q : ℕ) (n : ℤ) : ℝ :=
  if eligible j d q then
    actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
      if (q : ℤ) ∣ n ∧
        (¬integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
          (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n ∨
        6 * W * d.primeFactors.card < (actualPaddingDegree P n : ℝ) ∨ bad j n)
        then 1 else 0
  else 0

lemma positiveDeletionAtom_le (P Q R : Finset ℕ) (η : ℝ) (c : ℕ → ℝ)
    (L K W : ℝ) (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (j : ℤ) (d q : ℕ) (n : ℤ)
    (he : eligible j d q → actualPaddingBin η (c d) j q) :
    positiveDeletionAtom P Q R η c L K W eligible bad j d q n ≤
      paddingRejectionAtom Q d.primeFactors R (actualPaddingBin η (c d) j) L K q n +
      (if actualPaddingBin η (c d) j q then positiveDegreeCost P d.primeFactors W q n else 0) +
      (if eligible j d q then actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
        (if (q : ℤ) ∣ n ∧ bad j n then 1 else 0) else 0) := by
  have hw := mul_nonneg (actualPaddingCoefficient_nonneg q) (positivePrimeWeight_nonneg d.primeFactors n)
  by_cases h : eligible j d q
  · have hb := he h
    simp only [positiveDeletionAtom, h, hb, paddingRejectionAtom, positiveDegreeCost, ite_true]
    simpa using weighted_three_deletions _ hw ((q : ℤ) ∣ n)
      (¬integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n)
      (6 * W * d.primeFactors.card < (actualPaddingDegree P n : ℝ)) (bad j n)
  · simp only [positiveDeletionAtom, h, ite_false, add_zero]
    unfold paddingRejectionAtom positiveDegreeCost
    split_ifs <;> positivity

lemma variable_source_deletion_split (P Q D R : Finset ℕ) (bins : Finset ℤ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (he : ∀ j ∈ bins, ∀ d ∈ D, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q)
    (site : ℤ) (a N : ℤ → ℕ) :
    (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
      positiveDeletionAtom P Q R η c L K W eligible bad j d q ((a j + x.val : ℤ) + site))) ≤
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
        paddingRejectionAtom Q d.primeFactors R (actualPaddingBin η (c d) j) L K q
          ((a j + x.val : ℤ) + site))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
        uniformAverage (fun x : Fin (N j) =>
          positiveDegreeCost P d.primeFactors W q ((a j + x.val : ℤ) + site))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
        uniformAverage (fun x : Fin (N j) =>
          actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site) *
            if (q : ℤ) ∣ ((a j + x.val : ℤ) + site) ∧ bad j ((a j + x.val : ℤ) + site)
              then 1 else 0)) := by
  have hi (j : ℤ) (pred : Prop) (f : Fin (N j) → ℝ) :
      uniformAverage (fun x => if pred then f x else 0) =
        if pred then uniformAverage f else 0 := by
    by_cases hp : pred <;> simp only [hp, ite_true, ite_false]
    simp only [uniformAverage, sum_const_zero, zero_div]
  have hs (j : ℤ) (hj : j ∈ bins) (d : ℕ) (hd : d ∈ D) (q : ℕ) (hq : q ∈ R) :=
    uniformAverage_mono (fun x : Fin (N j) =>
      positiveDeletionAtom_le P Q R η c L K W eligible bad j d q
        ((a j + x.val : ℤ) + site) (he j hj d hd q hq))
  have hadd (j : ℤ) (f g k : Fin (N j) → ℝ) :
      uniformAverage (fun x => f x + g x + k x) =
        uniformAverage f + uniformAverage g + uniformAverage k := by
    simp only [uniformAverage, sum_add_distrib, add_div]
  simp only [hadd, hi] at hs
  have hs' := sum_le_sum (fun j hj => sum_le_sum (fun d hd =>
    sum_le_sum (fun q hq => hs j hj d hd q hq)))
  simp only [sum_add_distrib] at hs'
  simpa only [sum_filter] using hs'

lemma shifted_source_deletion_split (P Q D R : Finset ℕ) (bins : Finset ℤ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ)
    (eligible : ℤ → ℕ → ℕ → Prop) (bad : ℤ → ℤ → Prop)
    (he : ∀ j ∈ bins, ∀ d ∈ D, ∀ q ∈ R,
      eligible j d q → actualPaddingBin η (c d) j q)
    (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ) :
    (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
      positiveDeletionAtom P Q R η c L K W eligible bad j d q ((a j + x.val : ℤ) + site j d q))) ≤
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, uniformAverage (fun x : Fin (N j) =>
        paddingRejectionAtom Q d.primeFactors R (actualPaddingBin η (c d) j) L K q
          ((a j + x.val : ℤ) + site j d q))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
        uniformAverage (fun x : Fin (N j) =>
          positiveDegreeCost P d.primeFactors W q ((a j + x.val : ℤ) + site j d q))) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (eligible j d),
        uniformAverage (fun x : Fin (N j) =>
          actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a j + x.val : ℤ) + site j d q) *
            if (q : ℤ) ∣ ((a j + x.val : ℤ) + site j d q) ∧ bad j ((a j + x.val : ℤ) + site j d q)
              then 1 else 0)) := by
  have hi (j : ℤ) (pred : Prop) (f : Fin (N j) → ℝ) :
      uniformAverage (fun x => if pred then f x else 0) =
        if pred then uniformAverage f else 0 := by
    by_cases hp : pred <;> simp only [hp, ite_true, ite_false]
    simp only [uniformAverage, sum_const_zero, zero_div]
  have hs (j : ℤ) (hj : j ∈ bins) (d : ℕ) (hd : d ∈ D) (q : ℕ) (hq : q ∈ R) :=
    uniformAverage_mono (fun x : Fin (N j) =>
      positiveDeletionAtom_le P Q R η c L K W eligible bad j d q
        ((a j + x.val : ℤ) + site j d q) (he j hj d hd q hq))
  have hadd (j : ℤ) (f g k : Fin (N j) → ℝ) :
      uniformAverage (fun x => f x + g x + k x) =
        uniformAverage f + uniformAverage g + uniformAverage k := by
    simp only [uniformAverage, sum_add_distrib, add_div]
  simp only [hadd, hi] at hs
  have hs' := sum_le_sum (fun j hj => sum_le_sum (fun d hd =>
    sum_le_sum (fun q hq => hs j hj d hd q hq)))
  simp only [sum_add_distrib] at hs'
  simpa only [sum_filter] using hs'

end TwoPointCorrelations
end MBoundsSourceDeletionTerms

section MBoundsShiftedRareComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def shiftedProhibitedRow {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (s : ℕ) (D : Finset ℕ) (padding : ℕ → Finset ℕ) (site : ℕ → ℕ → ℤ) (n : ℤ) : ℝ :=
  ∑ d ∈ D, ∑ q ∈ padding d, actualPaddingCoefficient q *
    positivePrimeWeight d.primeFactors (n + site d q) *
      if (q : ℤ) ∣ n + site d q ∧
        ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) (n + site d q) then 1 else 0

theorem BravermanDepth22Input.eventually_shifted_prohibited_row_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B s cap : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      ∀ (D : Finset ℕ),
      (∀ d ∈ D, d.primeFactors ⊆ data.P ∪ data.Q) →
      (∀ d ∈ D, (d.primeFactors.card : ℝ) ≤ L ^ 2) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |(∑ d ∈ D, ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
          actualPaddingCoefficient q * positivePrimeWeight d.primeFactors ((a + x.val : ℤ) + site d q) *
            if (q : ℤ) ∣ (a + x.val : ℤ) + site d q ∧
              ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) ((a + x.val : ℤ) + site d q)
              then 1 else 0)) -
        (data.residueLaw B hB).average (fun x =>
          prohibitedPositiveRow data s D padding (data.residueOrigin x))| ≤
            (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_prohibited_cost_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B s cap data hB hpool hBL hs hcap hpair hdegree D hD hcard
    padding hpadding hqdegree site a N hN
  let μ := data.residueLaw B hB
  let atom := fun d q n => actualPaddingCoefficient q * positivePrimeWeight (Nat.primeFactors d) n *
    if (q : ℤ) ∣ n ∧ ProhibitedSite h s (fun d q => (d, q) ∈ data.pairs) n then 1 else 0
  have hpoint (d : ℕ) (hd : d ∈ D) (q : ℕ) (hq : q ∈ padding d) :
      |uniformAverage (fun x : Fin N => atom d q ((a + x.val : ℤ) + site d q)) -
        μ.average (fun x => atom d q (data.residueOrigin x))| ≤ Real.exp (-(L ^ 9)) := by
    have hx := hb h J M B s cap data hB hpool hBL hs hcap hpair hdegree
      d.primeFactors (hD d hd) (hcard d hd) q (hpadding d hd hq) (hqdegree d hd q hq)
      (site d q) a N hN
    dsimp only at hx
    rw [data.prohibited_cost_average_translate hB d.primeFactors (hD d hd) s q
      (hpadding d hd hq) (site d q)] at hx
    exact hx
  have hinner (d : ℕ) (hd : d ∈ D) :
      |(∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
          atom d q ((a + x.val : ℤ) + site d q))) -
        μ.average (fun x => ∑ q ∈ padding d, atom d q (data.residueOrigin x))| ≤
          (padding d).card * Real.exp (-(L ^ 9)) := by
    rw [μ.average_finset_sum]
    simpa only [sum_const, nsmul_eq_mul] using finset_sum_error (padding d)
      (fun q => uniformAverage (fun x : Fin N => atom d q ((a + x.val : ℤ) + site d q)))
      (fun q => μ.average (fun x => atom d q (data.residueOrigin x)))
      (fun _ => Real.exp (-(L ^ 9))) (hpoint d hd)
  have hout := finset_sum_error D
    (fun d => ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
      atom d q ((a + x.val : ℤ) + site d q)))
    (fun d => μ.average (fun x => ∑ q ∈ padding d, atom d q (data.residueOrigin x)))
    (fun d => (padding d).card * Real.exp (-(L ^ 9))) hinner
  rw [← μ.average_finset_sum, ← sum_mul, ← Nat.cast_sum] at hout
  exact hout

end TwoPointCorrelations
end MBoundsShiftedRareComparison

section MWalksCanonicalRareDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def canonicalPairPadding (Q : Finset ℕ) (M : ℕ)
    (eligible : ℕ → ℕ → Prop) (d : ℕ) : Finset ℕ :=
  (boundedPaddingDivisors Q M).filter (eligible d)

theorem ModFiveThetaInput.eventually_canonical_rare_deletion
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let M := ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL (by linarith) hE
      let padding := canonicalPairPadding Q M eligible
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        prohibitedPositiveRow data ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) padding
          ((a + x.val : ℤ) + site)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  have hWone : 1 ≤ W := by linarith
  obtain ⟨A, hA, hb⟩ := hBr.eventually_actual_prohibited_deletion hP E W C hW hC
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, hP.eventually_actual_prohibited_density h E hE W hWone,
    hP.eventually_actual_pool_masses E W hWone, eventually_ge_atTop (4800 : ℝ)]
      with L hb hd hm hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let data := canonicalTraceFamily h E W L eligible hL hWone hE
  let padding := canonicalPairPadding Q M eligible
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hWone hE
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hJM : ((J + M : ℕ) : ℝ) ≤ L ^ 2 :=
    (prime_trace_degree_budget W L hWone hL).1.trans (by
      have hlog : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith)
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have hjle : (J : ℝ) ≤ ((J + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J M
    exact hjle.trans hJM
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    actualProhibitedPrimeFamily_pairs_card h J M E (L ^ (199 / 200 : ℝ)) W L η eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hE hL hη hηone he
  have hpadding (d : ℕ) (_hd : d ∈ primeTupleDivisors P) :
      padding d ⊆ retainedPrimeDivisors data.Q := by
    intro q hq
    exact (mem_filter.mp (mem_filter.mp hq).1).1
  have hqdegree (d : ℕ) (_hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    have hM : q.primeFactors.card ≤ M := (mem_filter.mp (mem_filter.mp hq).1).2
    have hMr : (q.primeFactors.card : ℝ) ≤ M := by exact_mod_cast hM
    exact hMr.trans (prime_trace_degree_budget W L hWone hL).2
  have hpairs (d : ℕ) (hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (d, q) ∈ data.pairs := by
    have hm := mem_filter.mp hq
    have hq' := mem_filter.mp hm.1
    exact (actualProhibitedPrimeFamily_pairs h J M E (L ^ (199 / 200 : ℝ)) W L eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hE d q).mpr
      ⟨hd, hq'.1, hq'.2, hm.2⟩
  intro T hT hTcap site a N hN
  have ht := hb h M ⌊Real.exp L⌋₊ ⌊L ^ (1 / 10 : ℝ)⌋₊ (J + M) data rfl rfl hB
    hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair data.whole_factor_card_le
    (hd hL eligible) hJ (primeTupleDivisors P) subset_rfl padding hpadding hqdegree hpairs
    T hT hTcap site a N hN
  apply ht.trans
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hT)
    (Real.exp_pos (-(L ^ 9))).le
  linarith

end TwoPointCorrelations
end MWalksCanonicalRareDeletion

section MBoundsShiftedRareDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_shifted_actual_prohibited_deletion_uniform
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (E : Finset ℕ) (W C : ℝ),
      10 ≤ W → 0 ≤ C → ∀ᶠ L : ℝ in atTop,
      ∀ (h M B s cap : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = centeredPrimePool E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      (data.residueLaw B hB).probability (data.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      (primeSupplyCount W L : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      (∀ d ∈ D, ∀ q ∈ padding d, (d, q) ∈ data.pairs) →
      ∀ (T : ℝ), 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        shiftedProhibitedRow data s D padding site (a + x.val)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) +
            T * data.pairs.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hc⟩ := hBr.eventually_shifted_prohibited_row_comparison
  refine ⟨A, hA, ?_⟩
  intro E W C hW hC
  filter_upwards [hc, hP.eventually_prohibited_model_row E W C hW hC,
    eventually_ge_atTop (1 : ℝ)] with L hc hm hL
  intro h M B s cap data hp hq hB hpool hBL hs hcap hpair hdegree hprob hJ D hD
    padding hpadding hqdegree hpairs T hT hTcap site a N hN
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  have hprime := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
  have hdisj := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)
    (Real.rpow_nonneg (by linarith) _) (by linarith : 0 ≤ W)
  have hd (d : ℕ) (hd : d ∈ D) := primeTupleDivisors_arithmetic P hprime hdisj (hD hd)
  have hsupport (d : ℕ) (hmem : d ∈ D) : d.primeFactors ⊆ data.P ∪ data.Q := by
    apply (hd d hmem).2.2.trans
    rw [hp]
    exact subset_union_left
  have hcard (d : ℕ) (hmem : d ∈ D) : (d.primeFactors.card : ℝ) ≤ L ^ 2 := by
    rw [(hd d hmem).2.1]
    exact hJ
  have hcompare := hc h (primeSupplyCount W L) M B s cap data hB hpool hBL hs hcap
    hpair hdegree D hsupport hcard padding hpadding hqdegree site a N hN
  have hcompare' : |uniformAverage (fun x : Fin N =>
      shiftedProhibitedRow data s D padding site (a + x.val)) -
        (data.residueLaw B hB).average (fun x =>
          prohibitedPositiveRow data s D padding (data.residueOrigin x))| ≤
      (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
    simpa only [shiftedProhibitedRow, uniformAverage_finset_sum] using hcompare
  have hmodel := hm h M B s data hp hq hB hprob D hD padding hpadding T hT hTcap 0
  simp only [add_zero] at hmodel
  have hcount : ((∑ d ∈ D, (padding d).card : ℕ) : ℝ) ≤ data.pairs.card := by
    exact_mod_cast padding_pair_count_le D padding data.pairs hpairs
  have hdiff := (le_abs_self _).trans hcompare'
  have hdiffT := mul_le_mul_of_nonneg_left hdiff hT
  have hcountT := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcount (Real.exp_pos (-(L ^ 9))).le) hT
  nlinarith

theorem BravermanDepth22Input.eventually_shifted_actual_prohibited_deletion
    (hBr : BravermanDepth22Input) (hP : ModFiveThetaInput)
    (E : Finset ℕ) (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h M B s cap : ℕ) (data : ProhibitedPrimeFamily h (primeSupplyCount W L) M),
      data.P = centeredPrimePool E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L) →
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      (s : ℝ) ≤ L → (cap : ℝ) ≤ L ^ 2 →
      (data.pairs.card : ℝ) ≤ Real.exp (101 * L) →
      (∀ dq ∈ data.pairs, (dq.2 * dq.1).primeFactors.card ≤ cap) →
      (data.residueLaw B hB).probability (data.deletedEvent s B) ≤
        Real.exp (-(1 / 2 : ℝ) * L ^ (199 / 200 : ℝ)) →
      (primeSupplyCount W L : ℝ) ≤ L ^ 2 →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors
        (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)) →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      (∀ d ∈ D, ∀ q ∈ padding d, (d, q) ∈ data.pairs) →
      ∀ (T : ℝ), 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        shiftedProhibitedRow data s D padding site (a + x.val)) ≤
          Real.exp (-L ^ (9 / 10 : ℝ)) +
            T * data.pairs.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_shifted_actual_prohibited_deletion_uniform hP
  exact ⟨A, hA, hb E W C hW hC⟩

theorem ModFiveThetaInput.eventually_shifted_canonical_rare_deletion_uniform
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (h : ℕ) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ (W C : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let M := ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL (by linarith) hE
      let padding := canonicalPairPadding Q M eligible
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        shiftedProhibitedRow data ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) padding
          site (a + x.val)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_shifted_actual_prohibited_deletion_uniform hP
  refine ⟨A, hA, ?_⟩
  intro h E hE W C hW hC
  have hWone : 1 ≤ W := by linarith
  have hb := hb E W C hW hC
  filter_upwards [hb, hP.eventually_actual_prohibited_density h E hE W hWone,
    hP.eventually_actual_pool_masses E W hWone, eventually_ge_atTop (4800 : ℝ)]
      with L hb hd hm hlarge
  intro hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let M := ⌊100 * Real.log L⌋₊
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let data := canonicalTraceFamily h E W L eligible hL hWone hE
  let padding := canonicalPairPadding Q M eligible
  let hB := canonicalTraceFamily_residue_bound h E W L eligible hL hWone hE
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hm.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hJM : ((J + M : ℕ) : ℝ) ≤ L ^ 2 :=
    (prime_trace_degree_budget W L hWone hL).1.trans (by
      have hlog : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      nlinarith)
  have hJ : (J : ℝ) ≤ L ^ 2 := by
    have hjle : (J : ℝ) ≤ ((J + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J M
    exact hjle.trans hJM
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hL) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    actualProhibitedPrimeFamily_pairs_card h J M E (L ^ (199 / 200 : ℝ)) W L η eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hE hL hη hηone he
  have hpadding (d : ℕ) (_hd : d ∈ primeTupleDivisors P) :
      padding d ⊆ retainedPrimeDivisors data.Q := by
    intro q hq
    exact (mem_filter.mp (mem_filter.mp hq).1).1
  have hqdegree (d : ℕ) (_hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L := by
    have hM : q.primeFactors.card ≤ M := (mem_filter.mp (mem_filter.mp hq).1).2
    have hMr : (q.primeFactors.card : ℝ) ≤ M := by exact_mod_cast hM
    exact hMr.trans (prime_trace_degree_budget W L hWone hL).2
  have hpairs (d : ℕ) (hd : d ∈ primeTupleDivisors P) (q : ℕ) (hq : q ∈ padding d) :
      (d, q) ∈ data.pairs := by
    have hm := mem_filter.mp hq
    have hq' := mem_filter.mp hm.1
    exact (actualProhibitedPrimeFamily_pairs h J M E (L ^ (199 / 200 : ℝ)) W L eligible
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hWone) hE d q).mpr
      ⟨hd, hq'.1, hq'.2, hm.2⟩
  intro T hT hTcap site a N hN
  have ht := hb h M ⌊Real.exp L⌋₊ ⌊L ^ (1 / 10 : ℝ)⌋₊ (J + M) data rfl rfl hB
    hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair data.whole_factor_card_le
    (hd hL eligible) hJ (primeTupleDivisors P) subset_rfl padding hpadding hqdegree hpairs
    T hT hTcap site a N hN
  apply ht.trans
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hT)
    (Real.exp_pos (-(L ^ 9))).le
  linarith

theorem ModFiveThetaInput.eventually_shifted_canonical_rare_deletion
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (eligible : ℕ → ℕ → Prop),
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let M := ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily h E W L eligible hL (by linarith) hE
      let padding := canonicalPairPadding Q M eligible
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.exp (C * Real.log L) →
      ∀ (site : ℕ → ℕ → ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      T * uniformAverage (fun x : Fin N =>
        shiftedProhibitedRow data ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) padding
          site (a + x.val)) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hP.eventually_shifted_canonical_rare_deletion_uniform hBr
  exact ⟨A, hA, hb h E hE W C hW hC⟩

end TwoPointCorrelations
end MBoundsShiftedRareDeletion

section MBoundsShiftedVariableRare
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem ModFiveThetaInput.eventually_shifted_variable_rare_deletion_uniform
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ (h : ℕ) (E : Finset ℕ)
      (hE : ∀ p, p.Prime → p ∣ h → p ∈ E),
      ∀ (W C : ℝ) (hW : 10 ≤ W) (_hC : 0 ≤ C), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let M := ⌊100 * Real.log L⌋₊
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, uniformAverage (fun x : Fin (N j) =>
        shiftedProhibitedRow (canonicalTraceFamily h E W L (eligible j) hL (by linarith) hE)
          ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) (canonicalPairPadding Q M (eligible j))
            (site j) (a j + x.val))) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hP.eventually_shifted_canonical_rare_deletion_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro h E hE W C hW hC
  have hb := hb h E hE W C hW hC
  filter_upwards [hb] with L hb
  intro hL η hη hηone bins eligible he hbins
  dsimp only
  intro site a N hN
  by_cases hempty : bins = ∅
  · subst bins
    simp only [sum_empty, card_empty, Nat.cast_zero, zero_mul, add_zero]
    positivity
  let T : ℝ := bins.card
  let cost := fun j : ℤ => uniformAverage (fun x : Fin (N j) =>
    shiftedProhibitedRow (canonicalTraceFamily h E W L (eligible j) hL (by linarith) hE)
      ⌊L ^ (1 / 10 : ℝ)⌋₊
      (primeTupleDivisors (centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W (primeSupplyCount W L)))
      (canonicalPairPadding (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊ (eligible j))
      (site j) (a j + x.val))
  have hT : 0 < T := by
    dsimp only [T]
    exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
  have heach (j : ℤ) (hj : j ∈ bins) : T * cost j ≤
      Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9)) :=
    hb hL η hη hηone (eligible j) (he j hj) T hT.le hbins (site j) (a j) (N j) (hN j hj)
  have hsum : T * (∑ j ∈ bins, cost j) ≤
      T * (Real.exp (-L ^ (9 / 10 : ℝ)) + T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ bins, (Real.exp (-L ^ (9 / 10 : ℝ)) +
          T * Real.exp (101 * L) * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; rfl
  exact le_of_mul_le_mul_left hsum hT

theorem ModFiveThetaInput.eventually_shifted_variable_rare_deletion
    (hP : ModFiveThetaInput) (hBr : BravermanDepth22Input)
    (h : ℕ) (E : Finset ℕ) (hE : ∀ p, p.Prime → p ∣ h → p ∈ E)
    (W C : ℝ) (hW : 10 ≤ W) (hC : 0 ≤ C) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (bins : Finset ℤ) (eligible : ℤ → ℕ → ℕ → Prop),
      (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
      (bins.card : ℝ) ≤ Real.exp (C * Real.log L) →
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Q := paddingPrimeSupply E L
      let M := ⌊100 * Real.log L⌋₊
      ∀ (site : ℤ → ℕ → ℕ → ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, uniformAverage (fun x : Fin (N j) =>
        shiftedProhibitedRow (canonicalTraceFamily h E W L (eligible j) hL (by linarith) hE)
          ⌊L ^ (1 / 10 : ℝ)⌋₊ (primeTupleDivisors P) (canonicalPairPadding Q M (eligible j))
            (site j) (a j + x.val))) ≤
        Real.exp (-L ^ (9 / 10 : ℝ)) + bins.card * Real.exp (101 * L) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hP.eventually_shifted_variable_rare_deletion_uniform hBr
  exact ⟨A, hA, hb h E hE W C hW hC⟩

end TwoPointCorrelations
end MBoundsShiftedVariableRare

section MWalksTupleDeletionNormalizer
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma tuple_normalizer_sum {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l)) :
    (∑ d ∈ primeTupleDivisors P, positivePrimeNormalizer d.primeFactors) =
      (2 : ℝ) ^ J * ∏ j, primeHarmonicMass (P j) := by
  calc
    _ = ∑ d ∈ primeTupleDivisors P, (2 : ℝ) ^ J / d := by
      apply sum_congr rfl
      intro d hd
      have ha := primeTupleDivisors_arithmetic P hprime hdisjoint hd
      rw [positivePrimeNormalizer_squarefree d ha.1, ha.2.1]
    _ = (2 : ℝ) ^ J * ∑ d ∈ primeTupleDivisors P, 1 / (d : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [primeTupleDivisors_mass P hprime hdisjoint]; simp only [primeHarmonicMass_eq_sum]

lemma retained_padding_mass_le (Q D : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (hD : D ⊆ retainedPrimeDivisors Q) :
    (∑ q ∈ D, actualPaddingCoefficient q / (q : ℝ)) ≤ paddingTiltNormalizer Q := by
  rw [paddingTiltNormalizer_eq_divisor_sum Q hQ]
  apply sum_le_sum_of_subset_of_nonneg hD
  intro q _ _
  unfold actualPaddingCoefficient
  positivity

lemma tuple_normalizer_sum_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (D : Finset ℕ) (hD : D ⊆ primeTupleDivisors P) :
    (∑ d ∈ D, positivePrimeNormalizer d.primeFactors) ≤
      (2 : ℝ) ^ J * ∏ j, primeHarmonicMass (P j) := by
  rw [← tuple_normalizer_sum P hprime hdisjoint]
  exact sum_le_sum_of_subset_of_nonneg hD (fun d _ _ => by
    unfold positivePrimeNormalizer
    positivity)

lemma tuple_padding_normalizer_sum_le {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (Q D : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (hD : D ⊆ primeTupleDivisors P)
    (padding : ℕ → Finset ℕ) (hpadding : ∀ d ∈ D, padding d ⊆ retainedPrimeDivisors Q) :
    (∑ d ∈ D, positivePrimeNormalizer d.primeFactors *
      ∑ q ∈ padding d, actualPaddingCoefficient q / (q : ℝ)) ≤
        (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * paddingTiltNormalizer Q := by
  calc
    _ ≤ ∑ d ∈ D, positivePrimeNormalizer d.primeFactors * paddingTiltNormalizer Q := by
      apply sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left (retained_padding_mass_le Q (padding d) hQ (hpadding d hd))
      unfold positivePrimeNormalizer
      positivity
    _ = (∑ d ∈ D, positivePrimeNormalizer d.primeFactors) * paddingTiltNormalizer Q :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (tuple_normalizer_sum_le P hprime hdisjoint D hD)
      (paddingTiltNormalizer_pos Q).le

end TwoPointCorrelations
end MWalksTupleDeletionNormalizer

section MWalksTupleDegreeDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_integer_tuple_degree_deletion
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      ∀ W : ℝ, 10 ≤ W → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (J : ℝ) ≤ L ^ 2 → 6 * W * J ≤ 400 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (padding : ℕ → Finset ℕ),
      (∀ d ∈ D, padding d ⊆ retainedPrimeDivisors data.Q) →
      (∀ d ∈ D, ∀ q ∈ padding d, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      (∑ d ∈ D, ∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
        positiveDegreeCost data.P d.primeFactors W q ((a + x.val : ℤ) + site))) ≤
      (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * paddingTiltNormalizer data.Q *
        Real.exp (-2 * W * J) +
          (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_integer_degree_sum
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL P hP hprime hdisjoint W hW hV hJ hTL D hD
    padding hpadding hqdegree site a N hN
  have hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * J := by
    rw [← primeHarmonicMass_eq_sum, ← hP, primeTuplePool_mass P hdisjoint]
    calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => hV j)
      _ = _ := by simp; ring
  have hd (d : ℕ) (hd : d ∈ D) := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hd)
  have heach (d : ℕ) (hmem : d ∈ D) :
      (∑ q ∈ padding d, uniformAverage (fun x : Fin N =>
        positiveDegreeCost data.P d.primeFactors W q ((a + x.val : ℤ) + site))) ≤
      positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
        (∑ q ∈ padding d, actualPaddingCoefficient q / q) +
          (padding d).card * Real.exp (-(L ^ 9)) := by
    have ha := hd d hmem
    have hx := hb h J M B data hB hpool hBL d.primeFactors (ha.2.2.trans_eq hP)
      (by simpa only [ha.2.1] using hJ) W hW (by simpa only [ha.2.1] using hTL)
      (by simpa only [ha.2.1] using hmass) (padding d) (hpadding d hmem)
      (hqdegree d hmem) site a N hN
    simpa only [ha.2.1] using hx
  calc
    _ ≤ ∑ d ∈ D, (positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
          (∑ q ∈ padding d, actualPaddingCoefficient q / q) +
            (padding d).card * Real.exp (-(L ^ 9))) := sum_le_sum heach
    _ = (∑ d ∈ D, positivePrimeNormalizer d.primeFactors *
          ∑ q ∈ padding d, actualPaddingCoefficient q / q) * Real.exp (-2 * W * J) +
        (∑ d ∈ D, (padding d).card : ℕ) * Real.exp (-(L ^ 9)) := by
      rw [sum_add_distrib, Nat.cast_sum, sum_mul, sum_mul]
      congr 1
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right
        (tuple_padding_normalizer_sum_le P hprime hdisjoint data.Q D data.primeQ hD padding hpadding)
        (Real.exp_pos (-2 * W * J)).le
      linarith

end TwoPointCorrelations
end MWalksTupleDegreeDeletion

section MBoundsVariableDegreeDeletion
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

lemma padding_bin_reciprocal_sum_le (Q R : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (hR : R ⊆ retainedPrimeDivisors Q) (bins : Finset ℤ) (η c : ℝ) (hη : 0 < η) :
    (∑ j ∈ bins, ∑ q ∈ R.filter (actualPaddingBin η c j),
      actualPaddingCoefficient q / (q : ℝ)) ≤ paddingTiltNormalizer Q := by
  simp only [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ R, actualPaddingCoefficient q / (q : ℝ) := by
      apply sum_le_sum
      intro q _
      exact actualPaddingBin_sum_le bins η c hη q _
        (div_nonneg (actualPaddingCoefficient_nonneg q) (Nat.cast_nonneg q))
    _ ≤ _ := retained_padding_mass_le Q R hQ hR

theorem BravermanDepth22Input.eventually_variable_tuple_degree_deletion
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (P : Fin J → Finset ℕ), primeTuplePool P = data.P →
      (∀ j, ∀ p ∈ P j, p.Prime) →
      (∀ j l, l ≠ j → Disjoint (P j) (P l)) →
      ∀ W : ℝ, 10 ≤ W → (∀ j, primeHarmonicMass (P j) ≤ 2 * W) →
      (J : ℝ) ≤ L ^ 2 → 6 * W * J ≤ 400 * Real.log L →
      ∀ (D : Finset ℕ), D ⊆ primeTupleDivisors P →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (bins : Finset ℤ) (η : ℝ) (c : ℕ → ℝ), 0 < η →
      ∀ (site : ℤ) (a N : ℤ → ℕ), (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ Q.filter (actualPaddingBin η (c d) j),
        uniformAverage (fun x : Fin (N j) =>
          positiveDegreeCost data.P d.primeFactors W q ((a j + x.val : ℤ) + site))) ≤
      (2 : ℝ) ^ J * (∏ j, primeHarmonicMass (P j)) * paddingTiltNormalizer data.Q *
        Real.exp (-2 * W * J) +
          bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_integer_degree_sum
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL P hP hprime hdisjoint W hW hV hJ hTL D hD Q hQ
    hqdegree bins η c hη site a N hN
  have hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * J := by
    rw [← primeHarmonicMass_eq_sum, ← hP, primeTuplePool_mass P hdisjoint]
    calc
      _ ≤ ∑ _j : Fin J, 2 * W := sum_le_sum (fun j _ => hV j)
      _ = _ := by simp; ring
  have ht (d : ℕ) (hd : d ∈ D) :
      (∑ j ∈ bins, ∑ q ∈ Q.filter (actualPaddingBin η (c d) j),
        uniformAverage (fun x : Fin (N j) =>
          positiveDegreeCost data.P d.primeFactors W q ((a j + x.val : ℤ) + site))) ≤
      positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) * paddingTiltNormalizer data.Q +
        bins.card * Q.card * Real.exp (-(L ^ 9)) := by
    have ha := primeTupleDivisors_arithmetic P hprime hdisjoint (hD hd)
    have heach (j : ℤ) (hj : j ∈ bins) :
        (∑ q ∈ Q.filter (actualPaddingBin η (c d) j),
          uniformAverage (fun x : Fin (N j) =>
            positiveDegreeCost data.P d.primeFactors W q ((a j + x.val : ℤ) + site))) ≤
        positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
          (∑ q ∈ Q.filter (actualPaddingBin η (c d) j), actualPaddingCoefficient q / q) +
            Q.card * Real.exp (-(L ^ 9)) := by
      have hx := hb h J M B data hB hpool hBL d.primeFactors (ha.2.2.trans_eq hP)
        (by simpa only [ha.2.1] using hJ) W hW (by simpa only [ha.2.1] using hTL)
        (by simpa only [ha.2.1] using hmass) (Q.filter (actualPaddingBin η (c d) j))
        ((filter_subset _ _).trans hQ) (fun q hq => hqdegree q (mem_filter.mp hq).1)
        site (a j) (N j) (hN j hj)
      have hcard : ((Q.filter (actualPaddingBin η (c d) j)).card : ℝ) ≤ Q.card := by
        exact_mod_cast card_filter_le Q (actualPaddingBin η (c d) j)
      have herr := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(L ^ 9))).le
      simp only [ha.2.1] at hx
      linarith
    calc
      _ ≤ ∑ j ∈ bins, (positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
            (∑ q ∈ Q.filter (actualPaddingBin η (c d) j), actualPaddingCoefficient q / q) +
              Q.card * Real.exp (-(L ^ 9))) := sum_le_sum heach
      _ = positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
            (∑ j ∈ bins, ∑ q ∈ Q.filter (actualPaddingBin η (c d) j), actualPaddingCoefficient q / q) +
              bins.card * Q.card * Real.exp (-(L ^ 9)) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left
          (padding_bin_reciprocal_sum_le data.Q Q data.primeQ hQ bins η (c d) hη)
          (show 0 ≤ positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) by
            unfold positivePrimeNormalizer; positivity)
        linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ D, (positivePrimeNormalizer d.primeFactors * Real.exp (-2 * W * J) *
          paddingTiltNormalizer data.Q + bins.card * Q.card * Real.exp (-(L ^ 9))) := sum_le_sum ht
    _ = (∑ d ∈ D, positivePrimeNormalizer d.primeFactors) * Real.exp (-2 * W * J) *
          paddingTiltNormalizer data.Q + bins.card * D.card * Q.card * Real.exp (-(L ^ 9)) := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (tuple_normalizer_sum_le P hprime hdisjoint D hD)
          (Real.exp_pos (-2 * W * J)).le) (paddingTiltNormalizer_pos data.Q).le
      nlinarith

end TwoPointCorrelations
end MBoundsVariableDegreeDeletion

end DyadicChowlaOai007
