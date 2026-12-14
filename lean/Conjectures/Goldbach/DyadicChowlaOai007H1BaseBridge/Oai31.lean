import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai02
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai07
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai08
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai10
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai11
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai12
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai15
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai17
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai20
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai24
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai30

/-!
Ported from OpenAI math Family 007 (openai/math commit 231fff3d, Apache License 2.0).
Bundle Oai31: 17 source units.
-/

namespace DyadicChowlaOai007

section MBoundsGraphSpectralTransfer
namespace TwoPointCorrelations

open Finset
open scoped Classical NNReal ENNReal

theorem prime_graph_compression_bound {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W) :
    let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible g L K extra h gate
    let proj := coordinateProjection (fun i : V =>
      (actualPaddingDegree (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    ∀ R : ℝ, 0 ≤ R → 2 * K ≤ R → 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2 →
      spectralRadius ℂ (nonbacktrackingContinuous B) ≤ ENNReal.ofReal R →
      ‖proj * (∑ d, B d) * proj‖ ≤ 3 * R := by
  dsimp only
  intro R hR hsingle hsquare hradius
  let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
    site Q u eligible g L K extra h gate
  let keep := fun i : V => (actualPaddingDegree (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J
  let proj := coordinateProjection keep
  apply noncommuting_spectral_transfer B
    (fun d => primeFamilyGraphOperator_selfAdjoint _ _ _ _ _ _ _ _ _ _ _ _ hgate d)
    proj (coordinateProjection_selfAdjoint keep) (coordinateProjection_idempotent keep)
    ⟨R, hR⟩
  · intro d
    exact (primeFamilyGraphOperator_norm_le _ (fun j p => hprime j _ p.property)
      _ _ hinj _ _ _ _ _ _ _ _ _ hgate hL hK hu hg d).trans hsingle
  · intro v hv
    change (∑ d, ‖B d v‖ ^ 2) ≤ R ^ 2 * ‖v‖ ^ 2
    have hs := primeFamilyGraphOperator_square_sum (fun j (p : P j) => p.val)
      (fun j p => hprime j _ p.property) (fun _ _ => 0) site hinj
      Q u eligible g L K W extra h gate hgate hL hK hu hg hV v ?_
    · apply hs.trans
      exact mul_le_mul_of_nonneg_right (by simpa only [Fintype.card_fin] using hsquare)
        (sq_nonneg ‖v‖)
    · intro i hi
      have hk := coordinateProjection_support keep v hv i hi
      simpa only [zero_add, prime_band_indicator_sum P hdisjoint, Fintype.card_fin] using hk
  · convert hradius using 1
    exact (ENNReal.ofReal_eq_coe_nnreal hR).symm

end TwoPointCorrelations
end MBoundsGraphSpectralTransfer

section MBoundsGraphMatrixCompression
namespace TwoPointCorrelations

open Finset
open scoped Classical NNReal ENNReal

noncomputable def primeRealEdgeMatrix {J : ℕ} {V : Type*} [Fintype V]
    (P : Fin J → Finset ℕ) (site : V → ℤ) (Q : Finset ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (d : (j : Fin J) → P j) : Matrix V V ℝ :=
  fun i j => if gate (∏ k, (d k).val) i j then
    integerEdgeMatrix site Q u (eligible (∏ k, (d k).val)) g
      (centeredTuple (∏ k, (d k).val).primeFactors) L K
      (extra (∏ k, (d k).val)) h (∏ k, (d k).val) i j else 0

lemma primeFamilyGraphOperator_eq_realMatrix {J : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (d : (j : Fin J) → P j) :
    primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible g L K extra h gate d =
    matrixOperator (fun i j => (primeRealEdgeMatrix P site Q u eligible g L K extra h gate d i j : ℂ)) := by
  have hc : familyCenter (fun j (p : P j) => p.val) (fun _ _ => 0) d =
      centeredTuple (∏ j, (d j).val).primeFactors := by
    funext n
    exact familyCenter_zero_eq_centeredTuple _ (fun j p => hprime j _ p.property)
      d (selectedPrimeValues_injective d hdisjoint) n
  unfold primeFamilyGraphOperator
  rw [hc]
  congr 1
  funext i j
  simp only [maskedIntegerEdgeMatrix, maskMatrix, primeRealEdgeMatrix, familyTuple]
  split_ifs <;> simp

theorem prime_graph_compression_of_matrix_radius {J : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → V → V → Prop) (hgate : ∀ d i j, gate d i j ↔ gate d j i)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (R : ℝ) (hR : 0 ≤ R) (hsingle : 2 * K ≤ R)
    (hsquare : 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2)
    (hradius : realMatrixSpectralRadius (blockNonbacktrackingMatrix
      (primeRealEdgeMatrix P site Q u eligible g L K extra h gate)) ≤ R) :
    let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      site Q u eligible g L K extra h gate
    let proj := coordinateProjection (fun i : V =>
      (actualPaddingDegree (univ.biUnion P) (site i) : ℝ) ≤ 6 * W * J)
    ‖proj * (∑ d, B d) * proj‖ ≤ 3 * R := by
  apply prime_graph_compression_bound P hprime hdisjoint site hinj Q u eligible g
    L K W extra h gate hgate hL hK hu hg hV R hR hsingle hsquare
  have he : primeFamilyGraphOperator (fun j (p : P j) => p.val)
      (fun _ _ => 0) site Q u eligible g L K extra h gate =
      (fun d => matrixOperator (fun i j =>
        (primeRealEdgeMatrix P site Q u eligible g L K extra h gate d i j : ℂ))) := by
    funext d
    exact primeFamilyGraphOperator_eq_realMatrix P hprime hdisjoint site Q u eligible g
      L K extra h gate d
  rw [he, blockNonbacktracking_spectralRadius]
  have ht : spectralRadius ℂ (matrixOperator (fun i j =>
      (blockNonbacktrackingMatrix
        (primeRealEdgeMatrix P site Q u eligible g L K extra h gate) i j : ℂ))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm (𝕜 := ℂ) _)
  rw [← ENNReal.ofReal_toReal ht]
  exact ENNReal.ofReal_le_ofReal hradius

end TwoPointCorrelations
end MBoundsGraphMatrixCompression

section MBoundsPositiveWeightComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def positivePrimeTable {t : ℕ} (p : Fin t → ℕ) (r : ℕ)
    (bits : BooleanCube t) : ℝ :=
  (4 : ℝ) ^ r * ∏ i, ((if bits i then 1 else 0) + 1 / (p i : ℝ))

lemma positivePrimeTable_nonneg {t : ℕ} (p : Fin t → ℕ) (r : ℕ)
    (bits : BooleanCube t) : 0 ≤ positivePrimeTable p r bits := by
  apply mul_nonneg (pow_nonneg (by norm_num) _)
  apply prod_nonneg
  intro i _
  split_ifs <;> positivity

lemma positivePrimeTable_bound {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, 1 ≤ p i) (r : ℕ) (bits : BooleanCube t) :
    positivePrimeTable p r bits ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ t := by
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  calc
    _ ≤ ∏ _i : Fin t, (2 : ℝ) := by
      apply prod_le_prod₀
      · intro i _
        split_ifs <;> positivity
      · intro i _
        have hpi : (1 : ℝ) ≤ p i := by exact_mod_cast hp i
        have hi : 1 / (p i : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hpi
        split_ifs <;> linarith
    _ = _ := by simp

lemma positivePrimeTable_budget {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, 1 ≤ p i) (r : ℕ) (L : ℝ)
    (hL : 4800 ≤ L) (ht : (t : ℝ) ≤ L ^ 2)
    (hr : (r : ℝ) ≤ 100 * Real.log L) (bits : BooleanCube t) :
    |positivePrimeTable p r bits| ≤ Real.exp (L ^ 4) := by
  rw [abs_of_nonneg (positivePrimeTable_nonneg p r bits)]
  have hL0 : 0 ≤ L := by linarith
  have hlog : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ t := positivePrimeTable_bound p hp r bits
    _ ≤ (Real.exp 4) ^ r * (Real.exp 2) ^ t :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) h4 r)
        (pow_le_pow_left₀ (by norm_num) h2 t) (by positivity) (by positivity)
    _ = Real.exp ((r : ℝ) * 4 + (t : ℝ) * 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hquad := mul_nonneg hL0 (show 0 ≤ L - 400 by linarith)
      have hfour := mul_nonneg (sq_nonneg L) (show 0 ≤ L ^ 2 - 3 by nlinarith)
      nlinarith

lemma positivePrimeTable_actual {t : ℕ} (S : Finset ℕ) (e : Fin t ≃ S)
    (r : ℕ) (n : ℤ) :
    positivePrimeTable (fun i => (e i).val) r (fun i => decide (((e i).val : ℤ) ∣ n)) =
      (4 : ℝ) ^ r * positivePrimeWeight S n := by
  unfold positivePrimeTable positivePrimeWeight
  simp only [decide_eq_true_eq]
  congr 1
  rw [← prod_coe_sort S (fun p : ℕ => (if (p : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p : ℝ))]
  exact e.prod_comp (fun p : S =>
    (if (p.val : ℤ) ∣ n then (1 : ℝ) else 0) + 1 / (p.val : ℝ))

theorem BravermanDepth22Input.eventually_positive_weight_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (m : ℕ) (s : Fin m → ℕ) [∀ i, NeZero (s i)],
      0 < m → (m : ℝ) ≤ Real.exp L + 1 →
      Pairwise (fun i j => (s i).Coprime (s j)) →
      (∀ i, (s i : ℝ) ≤ Real.exp L) →
      ∀ (t r Ninput : ℕ) (p : Fin t → ℕ),
      (∀ i, 1 ≤ p i) → (t : ℝ) ≤ L ^ 2 → (r : ℝ) ≤ 100 * Real.log L →
      ∀ (coord : Fin Ninput → Fin m)
        (test : ∀ i, ZMod (s (coord i)) → Bool) (pindex : Fin t → Fin Ninput)
        (c : AC0Circuit Ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun z : ∀ j, ZMod (s j) =>
        let bits := residueCircuitInputs s coord test z
        positivePrimeTable p r (fun i => bits (pindex i)) * c.indicator bits
      |uniformAverage (fun x : Fin N => F (fun j => (a + x.val : ZMod (s j)))) -
        uniformAverage F| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_weighted_word_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro m s _ hm hmexp hcop hs t r Ninput p hp ht hr coord test pindex c hc hsize a N hN
  let qindex : Fin 0 → Fin 0 → Fin Ninput := fun i => Fin.elim0 i
  let f : (Fin 0 → Finset (Fin 0)) → BooleanCube t → ℝ :=
    fun _ bits => positivePrimeTable p r bits
  have hlog : 0 ≤ 400 * Real.log L :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hh := hb m s hm hmexp hcop hs 0 0 t Ninput 0
    (by simpa only [Nat.cast_zero] using (Real.exp_pos L).le)
    (by simpa only [Nat.cast_zero] using hlog)
    (by simp only [Nat.cast_zero]; linarith) ht coord test qindex pindex f c
    (fun b => positivePrimeTable_budget p hp r L hL ht hr b.2) hc hsize a N hN
  have he (z : ∀ j, ZMod (s j)) :
      (if (∀ i : Fin 0, (activeState (fun j => residueCircuitInputs s coord test z
          (qindex i j))).card ≤ 0) ∧ c.eval (residueCircuitInputs s coord test z) = true
        then f (fun i => activeState (fun j => residueCircuitInputs s coord test z (qindex i j)))
          (fun i => residueCircuitInputs s coord test z (pindex i)) else 0) =
      positivePrimeTable p r (fun i => residueCircuitInputs s coord test z (pindex i)) *
        c.indicator (residueCircuitInputs s coord test z) := by
    simp only [Fin.forall_fin_zero, true_and, f, AC0Circuit.indicator]
    split_ifs <;> simp
  dsimp only at hh ⊢
  simpa only [he] using hh

end TwoPointCorrelations
end MBoundsPositiveWeightComparison

section MBoundsPositivePrimeCostComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_positive_prime_cost_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (r ninput : ℕ), (r : ℝ) ≤ 100 * Real.log L →
      ∀ (literal : Fin ninput → ↥(data.P ∪ data.Q) × ℤ)
        (index : Fin (Fintype.card S) → Fin ninput) (site : ℤ),
      (∀ i, (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site) →
      ∀ (c : AC0Circuit ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 3) →
      ∀ (bad : ℤ → Prop),
      (∀ n, c.eval (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) = true ↔
        bad n) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => (4 : ℝ) ^ r * positivePrimeWeight S (n + site) *
        if bad n then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_positive_weight_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL S hS hSL r ninput hr literal index site hindex
    c hc hsize bad hbad a N hN
  let primes := data.P ∪ data.Q
  let modulus := primeResidueModuli primes
  let (i : Fin (Fintype.card primes)) : NeZero (modulus i) :=
    ⟨(primeResidueModuli_prime primes (fun p hp => data.prime ⟨p, hp⟩) i).ne_zero⟩
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let p : Fin (Fintype.card S) → ℕ := fun i => (e i).val
  let F := fun z : ∀ i, ZMod (modulus i) =>
    let bits := residueCircuitInputs modulus (primeLiteralCoordinate primes literal)
      (primeLiteralTest primes literal) z
    positivePrimeTable p r (fun i => bits (index i)) * c.indicator bits
  let cost := fun n : ℤ => (4 : ℝ) ^ r * positivePrimeWeight S (n + site) *
    if bad n then 1 else 0
  have hp (i : Fin (Fintype.card S)) : 1 ≤ p i :=
    (data.prime ⟨p i, hS (e i).property⟩).one_lt.le
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hh := primePool_card_bound primes (fun p hp => data.prime ⟨p, hp⟩) B hB
    have hh' : (primes.card : ℝ) ≤ B := by exact_mod_cast hh
    simpa only [Fintype.card_coe] using hh'.trans hBL
  have hm : 0 < Fintype.card primes := by
    simpa only [Fintype.card_coe] using card_pos.mpr hpool
  have hmod (i : Fin (Fintype.card primes)) : (modulus i : ℝ) ≤ Real.exp L :=
    primeResidueModuli_bound primes (Real.exp L)
      (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL) i
  have hh := hb (Fintype.card primes) modulus hm (by linarith)
    (primeResidueModuli_coprime primes (fun p hp => data.prime ⟨p, hp⟩)) hmod
    (Fintype.card S) r ninput p hp (by simpa only [Fintype.card_coe] using hSL) hr
    (primeLiteralCoordinate primes literal) (primeLiteralTest primes literal) index c
    hc hsize a N hN
  change |uniformAverage (fun x : Fin N => F (fun i => (a + x.val : ZMod (modulus i)))) -
    uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hh
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) = cost n := by
    let bits := residueCircuitInputs modulus (primeLiteralCoordinate primes literal)
      (primeLiteralTest primes literal) (fun i => (n : ZMod (modulus i)))
    have hall : bits = fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2) := by
      funext i
      exact primeLiteral_integer_input primes literal n i
    have hbits (i : Fin (Fintype.card S)) : bits (index i) =
        decide ((p i : ℤ) ∣ n + site) := by
      rw [hall]
      simp only [(hindex i).1, (hindex i).2, p, e]
    have hgate : c.indicator bits = if bad n then 1 else 0 := by
      have heval : c.eval bits = true ↔ bad n := by
        simpa only [hall] using hbad n
      simp only [AC0Circuit.indicator, heval]
    change positivePrimeTable p r (fun i => bits (index i)) * c.indicator bits = cost n
    simp only [hbits, hgate]
    rw [positivePrimeTable_actual S e r (n + site)]
  have hmodel : (data.residueLaw B hB).average (fun x => cost (data.residueOrigin x)) =
      uniformAverage F := by
    rw [← data.residue_average_canonical hB F]
    apply congrArg (data.residueLaw B hB).average
    funext x
    rw [← hF, data.canonical_origin]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : Fin N => cost (a + x.val)) =
      (fun x : Fin N => F (fun i => (a + x.val : ZMod (modulus i)))) := by
    funext x
    simpa only [Int.cast_add, Int.cast_natCast, Nat.cast_add] using (hF (a + x.val)).symm
  rw [hsample]
  exact hh

end TwoPointCorrelations
end MBoundsPositivePrimeCostComparison

section MBoundsDegreeCostComparison
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

theorem BravermanDepth22Input.eventually_degree_cost_comparison
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S V : Finset ℕ), S ⊆ data.P ∪ data.Q → V ⊆ data.P ∪ data.Q →
      (S.card : ℝ) ≤ L ^ 2 →
      ∀ (q : ℕ), q ∈ retainedPrimeDivisors data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (T : ℝ), 0 ≤ T → T ≤ 400 * Real.log L →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => actualPaddingCoefficient q * positivePrimeWeight S (n + site) *
        if (q : ℤ) ∣ n + site ∧ T < (actualPaddingDegree V (n + site) : ℝ) then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (data.residueLaw B hB).average (fun x => F (data.residueOrigin x))| ≤
          Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_positive_prime_cost_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (4800 : ℝ)] with L hb hL
  intro h J M B data hB hpool hBL S V hS hV hSL q hq hqdegree T hT hTL site a N hN
  let U := data.P ∪ data.Q
  let hQU : data.Q ⊆ U := subset_union_right
  let literal : Fin (Fintype.card U) → U × ℤ :=
    fun i => ((Fintype.equivFin U).symm i, site)
  let index := primeSubsetIndex U S hS
  let pindex := primeSubsetIndex U V hV
  let qindex := primeSubsetIndex U q.primeFactors
    ((retainedPrimeDivisor_factors data.Q data.primeQ hq).trans hQU)
  let c := degreeDivisorCircuit pindex qindex (⌊T⌋₊ + 1)
  let bad := fun n : ℤ => (q : ℤ) ∣ n + site ∧
    T < (actualPaddingDegree V (n + site) : ℝ)
  have hindex (i : Fin (Fintype.card S)) :
      (literal (index i)).1.val = ((Fintype.equivFin S).symm i).val ∧
        (literal (index i)).2 = site :=
    ⟨primeSubsetIndex_value U S hS i, rfl⟩
  have hVcard : (Fintype.card V : ℝ) ≤ Real.exp L := by
    have hbound : V.card ≤ B := (card_le_card hV).trans
      (primePool_card_bound U (fun p hp => data.prime ⟨p, hp⟩) B hB)
    have hbound' : (V.card : ℝ) ≤ B := by exact_mod_cast hbound
    simpa only [Fintype.card_coe] using hbound'.trans hBL
  have hqcard : (Fintype.card q.primeFactors : ℝ) ≤ 100 * Real.log L := by
    simpa only [Fintype.card_coe] using hqdegree
  have hfloor : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ 400 * Real.log L + 1 := by
    push_cast
    linarith [Nat.floor_le hT]
  have hsize : (c.size : ℝ) ≤ Real.exp (L ^ 3) :=
    degreeDivisorCircuit_size_exp pindex qindex (⌊T⌋₊ + 1) L hL hVcard hqcard hfloor
  have hc : c.depth ≤ 19 := (degreeDivisorCircuit_depth pindex qindex _).trans (by norm_num)
  have hbad (n : ℤ) : c.eval
      (fun i => decide (((literal i).1.val : ℤ) ∣ n + (literal i).2)) = true ↔ bad n :=
    degreeDivisorCircuit_integer U V data.Q hV hQU data.primeQ q hq T hT (n + site)
  have hh := hb h J M B data hB hpool hBL S hS hSL q.primeFactors.card
    (Fintype.card U) hqdegree literal index site hindex c hc hsize bad hbad a N hN
  simpa [actualPaddingCoefficient, bad] using hh

end TwoPointCorrelations
end MBoundsDegreeCostComparison

section MBoundsPrimePaddingFactorization
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

lemma independent_average_sum_product {ι κ A : Type*}
    [Fintype ι] [Fintype κ] [Fintype A] [DecidableEq ι] [DecidableEq κ]
    (μ : ι → FiniteLaw A) (ν : κ → FiniteLaw A)
    (f : (ι → A) → ℝ) (g : (κ → A) → ℝ) :
    (independent (Sum.elim μ ν)).average
      (fun x => f (fun i => x (Sum.inl i)) * g (fun k => x (Sum.inr k))) =
      (independent μ).average f * (independent ν).average g := by
  let e := Equiv.sumArrowEquivProdArrow ι κ A
  calc
    _ = ∑ xy : (ι → A) × (κ → A),
        (independent (Sum.elim μ ν)).weight (Sum.elim xy.1 xy.2) * (f xy.1 * g xy.2) :=
      (e.symm.sum_comp (fun x => (independent (Sum.elim μ ν)).weight x *
        (f (fun i => x (Sum.inl i)) * g (fun k => x (Sum.inr k))))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, independent, Fintype.prod_sum_type,
        Sum.elim_inl, Sum.elim_inr, average]
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring

end FiniteLaw

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

def tupleRestriction (x : ↥(data.P ∪ data.Q) → Fin B) : data.P → Fin B :=
  fun p => x ⟨p.val, mem_union_left _ p.property⟩

noncomputable def tupleResidueLaw (B : ℕ)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) : FiniteLaw (data.P → Fin B) :=
  FiniteLaw.independent (fun p : data.P =>
    uniformResidueLaw B p.val (data.primeP _ p.property).pos
      (hB _ (mem_union_left _ p.property)))

lemma residue_average_tuple_padding
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (f : (data.P → Fin B) → ℝ) (g : (data.Q → Fin B) → ℝ) :
    (data.residueLaw B hB).average (fun x =>
      f (data.tupleRestriction x) * g (data.paddingRestriction x)) =
      (data.tupleResidueLaw B hB).average f *
        (data.paddingResidueLaw B hB).average g := by
  let e : data.P ⊕ data.Q → ↥(data.P ∪ data.Q) := Sum.elim
    (fun p => ⟨p.val, mem_union_left _ p.property⟩)
    (fun p => ⟨p.val, mem_union_right _ p.property⟩)
  have he : Function.Injective e := by
    intro x y hxy
    have hv := congrArg (fun p : ↥(data.P ∪ data.Q) => p.val) hxy
    cases x with
    | inl p =>
      cases y with
      | inl q => exact congrArg Sum.inl (Subtype.ext hv)
      | inr q =>
        exact False.elim (disjoint_left.mp data.disjoint p.property (hv.symm ▸ q.property))
    | inr p =>
      cases y with
      | inl q =>
        exact False.elim (disjoint_left.mp data.disjoint q.property (hv ▸ p.property))
      | inr q => exact congrArg Sum.inr (Subtype.ext hv)
  let μ := fun p : ↥(data.P ∪ data.Q) =>
    uniformResidueLaw B p.val (data.prime p).pos (hB _ p.property)
  have hμ : (fun i => μ (e i)) = Sum.elim
      (fun p : data.P => uniformResidueLaw B p.val (data.primeP _ p.property).pos
        (hB _ (mem_union_left _ p.property)))
      (fun p : data.Q => uniformResidueLaw B p.val (data.primeQ _ p.property).pos
        (hB _ (mem_union_right _ p.property))) := by
    funext i
    cases i <;> rfl
  have ht := FiniteLaw.independent_average_embedding e he μ
    (fun x => f (fun p => x (Sum.inl p)) * g (fun p => x (Sum.inr p)))
  rw [hμ, FiniteLaw.independent_average_sum_product] at ht
  exact ht

lemma residue_average_prime_boolean_padding
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ)
    (F : (data.P → Bool) → ℝ) (g : ℤ → ℝ)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.residueLaw B hB).average (fun x =>
      F (fun p : data.P => decide ((p.val : ℤ) ∣ data.residueOrigin x + site)) *
        g (data.residueOrigin x + site)) =
      (paddingOriginalLaw data.P (fun p hp => (data.primeP p hp).two_le)).average F *
        (data.paddingResidueLaw B hB).average (fun z =>
          g (data.paddingResidueOrigin z + site)) := by
  calc
    _ = (data.residueLaw B hB).average (fun x =>
        F (paddingResidueAvailable data.P B site (data.tupleRestriction x)) *
          g (data.paddingResidueOrigin (data.paddingRestriction x) + site)) := by
      apply congrArg (data.residueLaw B hB).average
      funext x
      apply congrArg₂ (fun a b : ℝ => a * b)
      · apply congrArg F
        funext p
        change decide ((p.val : ℤ) ∣ data.residueOrigin x + site) =
          decide ((p.val : ℤ) ∣ (x ⟨p.val, mem_union_left _ p.property⟩).val + site)
        have hdiv : (p.val : ℤ) ∣ data.residueOrigin x + site ↔
            (p.val : ℤ) ∣ (x ⟨p.val, mem_union_left _ p.property⟩).val + site :=
          data.residueOrigin_divisibility x ⟨p.val, mem_union_left _ p.property⟩ site
        simp only [hdiv]
      · apply hg
        intro q hq
        let p : data.Q := ⟨q, hq⟩
        rw [Int.cast_add, Int.cast_add]
        exact congrArg (fun a : ZMod q => a + (site : ZMod q))
          ((data.residueOrigin_spec x (data.paddingCoordinate p)).trans
            (data.paddingResidueOrigin_spec (data.paddingRestriction x) p).symm)
    _ = (data.tupleResidueLaw B hB).average
        (fun z => F (paddingResidueAvailable data.P B site z)) *
          (data.paddingResidueLaw B hB).average
            (fun z => g (data.paddingResidueOrigin z + site)) :=
      data.residue_average_tuple_padding hB
        (fun z : data.P → Fin B => F (paddingResidueAvailable data.P B site z))
        (fun z : data.Q → Fin B => g (data.paddingResidueOrigin z + site))
    _ = _ := by
      congr 1
      exact padding_residue_average data.P B (fun p hp => (data.primeP p hp).two_le)
        (fun p hp => hB p (mem_union_left _ hp)) site F

lemma positive_prime_padding_average
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (site : ℤ) (g : ℤ → ℝ)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.residueLaw B hB).average (fun x =>
      positivePrimeWeight S (data.residueOrigin x + site) * g (data.residueOrigin x + site)) =
      positivePrimeNormalizer S * (data.paddingResidueLaw B hB).average
        (fun z => g (data.paddingResidueOrigin z + site)) := by
  let q := fun p : data.P => 1 / (p.val : ℝ)
  let T := primeSelection data.P S hSP
  have hq0 (p : data.P) : 0 ≤ q p := by dsimp [q]; positivity
  have hq1 (p : data.P) : q p ≤ 1 := by
    apply (div_le_one (by exact_mod_cast (data.primeP p p.property).pos)).mpr
    exact_mod_cast (data.primeP p p.property).one_lt.le
  simp_rw [positivePrimeWeight_eq_selection data.P S hSP]
  rw [data.residue_average_prime_boolean_padding hB site (positiveCenterWeight q T) g hg]
  have hm : (paddingOriginalLaw data.P (fun p hp => (data.primeP p hp).two_le)).average
      (positiveCenterWeight q T) = positivePrimeNormalizer S := by
    simpa only [paddingOriginalLaw, paddingOriginalPrimeLaw, q, T] using
      (positive_center_tilt_total q T hq0 hq1).trans
        (positivePrimeNormalizer_eq_selection data.P S hSP).symm
  rw [hm]

theorem positive_prime_padding_degree_tail
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card)
    (site : ℤ) (g : ℤ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.residueLaw B hB).average (fun x =>
      (positivePrimeWeight S (data.residueOrigin x + site) *
        if 6 * W * S.card < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then 1 else 0) * g (data.residueOrigin x + site)) ≤
      (positivePrimeNormalizer S * Real.exp (-2 * W * S.card)) *
        (data.paddingResidueLaw B hB).average (fun z =>
          g (data.paddingResidueOrigin z + site)) := by
  let q := fun p : data.P => 1 / (p.val : ℝ)
  let T := primeSelection data.P S hSP
  let F := fun a : data.P → Bool => positiveCenterWeight q T a *
    if 6 * W * T.card < booleanCount a then (1 : ℝ) else 0
  have he (x : ↥(data.P ∪ data.Q) → Fin B) :
      (positivePrimeWeight S (data.residueOrigin x + site) *
        if 6 * W * S.card < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then (1 : ℝ) else 0) =
      F (fun p : data.P => decide ((p.val : ℤ) ∣ data.residueOrigin x + site)) := by
    dsimp [F]
    rw [positivePrimeWeight_eq_selection data.P S hSP,
      actualPrimeDegree_eq_count, primeSelection_card]
  have htail : (paddingOriginalLaw data.P (fun p hp => (data.primeP p hp).two_le)).average F ≤
      positivePrimeNormalizer S * Real.exp (-2 * W * S.card) := by
    rw [← data.residue_average_prime_availability hB site F]
    simp_rw [← he]
    exact data.positive_prime_degree_tail hB S hSP W hW hmass site
  simp_rw [he]
  rw [data.residue_average_prime_boolean_padding hB site F g hg]
  exact mul_le_mul_of_nonneg_right htail
    ((data.paddingResidueLaw B hB).average_nonneg (fun z => hg0 _))

end ProhibitedPrimeFamily

end TwoPointCorrelations
end MBoundsPrimePaddingFactorization

section MBoundsPaddingCutCost
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def paddingRejectedMass (Q D : Finset ℕ) (bins : Finset ℤ)
    (η c L K : ℝ) (n : ℤ) : ℝ :=
  (actualPaddingVertex Q n) ^ 2 *
    ∑ j ∈ bins, if ¬integerEdgeKeep D actualPaddingCoefficient (actualPaddingBin η c j)
      (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n then
        paddingDensity D actualPaddingCoefficient (actualPaddingBin η c j)
          (actualPaddingVertex Q) n else 0

lemma paddingRejectedMass_nonneg (Q D : Finset ℕ) (bins : Finset ℤ)
    (η c L K : ℝ) (n : ℤ) : 0 ≤ paddingRejectedMass Q D bins η c L K n := by
  apply mul_nonneg (sq_nonneg _)
  apply sum_nonneg
  intro j _
  have hd := actualPaddingDensity_nonneg Q D (actualPaddingBin η c j) n
  split_ifs <;> linarith

lemma paddingRejectedMass_residue_congr (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (D : Finset ℕ) (hD : D ⊆ retainedPrimeDivisors Q)
    (bins : Finset ℤ) (η c L K : ℝ) (n m : ℤ)
    (hnm : ∀ p ∈ Q, (n : ZMod p) = (m : ZMod p)) :
    paddingRejectedMass Q D bins η c L K n = paddingRejectedMass Q D bins η c L K m := by
  unfold paddingRejectedMass
  rw [actualPaddingVertex_residue_congr Q n m hnm]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [actualPaddingKeep_residue_congr Q hQ D hD (actualPaddingBin η c j) L K n m hnm,
    actualPaddingDensity_residue_congr Q hQ D hD (actualPaddingBin η c j) n m hnm]

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

lemma positive_prime_padding_factor (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (site : ℤ) (g : ℤ → ℝ)
    (hg : ∀ n m : ℤ, (∀ q ∈ data.Q, (n : ZMod q) = (m : ZMod q)) → g n = g m) :
    (data.residueLaw B hB).average (fun x =>
      positivePrimeWeight S (data.residueOrigin x + site) * g (data.residueOrigin x + site)) =
      positivePrimeNormalizer S *
        (data.residueLaw B hB).average (fun x => g (data.residueOrigin x + site)) := by
  rw [data.positive_prime_padding_average hB S hSP site g hg,
    data.residue_average_padding_shift hB site g hg]

end ProhibitedPrimeFamily

theorem ModFiveThetaInput.eventually_positive_padding_cut_cost
    (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (bins : Finset ℤ),
      0 < η → η ≤ 1 → 0 < K →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      ∀ (S : Finset ℕ), S ⊆ data.P →
      (data.residueLaw B hB).average (fun x =>
        positivePrimeWeight S (data.residueOrigin x + site) *
          paddingRejectedMass data.Q D bins η c L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
              positivePrimeNormalizer S * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hP.eventually_actual_padding_keep_loss E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro η c K h J M B data hQ hB site bins hη hηone hK D hD S hSP
  have hg := paddingRejectedMass_residue_congr data.Q data.primeQ D hD bins η c L K
  have he := data.positive_prime_padding_factor hB S hSP site
    (paddingRejectedMass data.Q D bins η c L K) hg
  rw [he]
  calc
    _ = positivePrimeNormalizer S *
        ((data.residueLaw B hB).average (fun x =>
          paddingRejectedMass data.Q D bins η c L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hb η c K h J M B data hQ site bins hη hηone hK hB D hD)
      (by unfold positivePrimeNormalizer; positivity)

theorem ModFiveThetaInput.eventually_tuple_padding_cut_cost
    (hP : ModFiveThetaInput) (E : Finset ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (η c K : ℝ) (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M),
      data.Q = paddingPrimeSupply E L →
      ∀ (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (site : ℤ) (bins : Finset ℤ),
      0 < η → η ≤ 1 → 0 < K →
      ∀ (D : Finset ℕ), D ⊆ retainedPrimeDivisors data.Q →
      ∀ (d : ℕ), Squarefree d → d.primeFactors.card = J → d.primeFactors ⊆ data.P →
      (data.residueLaw B hB).average (fun x =>
        positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
          paddingRejectedMass data.Q D bins η c L K (data.residueOrigin x + site)) /
            paddingTiltNormalizer data.Q ≤
              ((2 : ℝ) ^ J / d) * (C / K + L ^ (-100 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := hP.eventually_positive_padding_cut_cost E
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hb
  intro η c K h J M B data hQ hB site bins hη hηone hK D hD d hd hdJ hdP
  simpa only [positivePrimeNormalizer_squarefree d hd, hdJ] using
    hb η c K h J M B data hQ hB site bins hη hηone hK D hD d.primeFactors hdP

end TwoPointCorrelations
end MBoundsPaddingCutCost

section MBoundsPaddingDeletionIdentity
namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def paddingRejectionAtom (Q S D : Finset ℕ) (eligible : ℕ → Prop)
    (L K : ℝ) (q : ℕ) (n : ℤ) : ℝ :=
  if eligible q then
    actualPaddingCoefficient q * positivePrimeWeight S n *
      if (q : ℤ) ∣ n ∧ ¬integerEdgeKeep D actualPaddingCoefficient eligible
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n then 1 else 0
  else 0

lemma padding_rejection_row_identity (Q S D : Finset ℕ) (eligible : ℕ → Prop)
    (L K : ℝ) (n : ℤ) :
    positivePrimeWeight S n * (actualPaddingVertex Q n) ^ 2 *
      (if ¬integerEdgeKeep D actualPaddingCoefficient eligible
        (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n then
          paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex Q) n else 0) =
      ∑ q ∈ D, paddingRejectionAtom Q S D eligible L K q n := by
  by_cases hk : integerEdgeKeep D actualPaddingCoefficient eligible
      (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n
  · simp only [paddingRejectionAtom, hk, not_true_eq_false, and_false, ite_false,
      mul_zero, ite_self, sum_const_zero]
  · simp only [paddingRejectionAtom, hk, not_false_eq_true, and_true, ite_true]
    calc
      _ = positivePrimeWeight S n *
          ∑ q ∈ D, if eligible q ∧ (q : ℤ) ∣ n then actualPaddingCoefficient q else 0 := by
        unfold paddingDensity
        field_simp [actualPaddingVertex_ne_zero Q n]
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        by_cases he : eligible q <;> by_cases hd : (q : ℤ) ∣ n <;>
          simp only [he, hd, and_true, and_false, ite_true, ite_false,
            mul_zero, mul_one]
        ring

lemma padding_rejection_failure_split (Q D : Finset ℕ) (eligible : ℕ → Prop)
    (L K : ℝ) (q : ℕ) (n : ℤ) :
    (if (q : ℤ) ∣ n ∧ ¬integerEdgeKeep D actualPaddingCoefficient eligible
      (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n then (1 : ℝ) else 0) =
    (if (q : ℤ) ∣ n ∧ 400 * Real.log L < (actualPaddingDegree Q n : ℝ) then 1 else 0) +
    (if (q : ℤ) ∣ n ∧ actualPaddingDegreeCut Q L n ∧
      K / L < paddingDensity D actualPaddingCoefficient eligible (actualPaddingVertex Q) n
      then 1 else 0) := by
  by_cases hd : (q : ℤ) ∣ n
  · by_cases hdegree : actualPaddingDegreeCut Q L n
    · by_cases hdensity : paddingDensity D actualPaddingCoefficient eligible
          (actualPaddingVertex Q) n ≤ K / L
      · simp only [integerEdgeKeep, hd, hdensity, hdegree, true_and, not_true_eq_false,
          ite_false, add_zero, not_lt.mpr hdensity]
        have hn : ¬400 * Real.log L < (actualPaddingDegree Q n : ℝ) :=
          not_lt.mpr hdegree
        simp only [hn, ite_false]
      · have hgt := lt_of_not_ge hdensity
        have hn : ¬400 * Real.log L < (actualPaddingDegree Q n : ℝ) :=
          not_lt.mpr hdegree
        simp only [integerEdgeKeep, hd, hdensity, hdegree, false_and, and_false,
          true_and, not_false_eq_true, ite_true, hgt, hn, ite_false, zero_add]
    · have hgt : 400 * Real.log L < (actualPaddingDegree Q n : ℝ) :=
        lt_of_not_ge hdegree
      simp only [integerEdgeKeep, hd, hdegree, and_false, false_and, true_and,
        not_false_eq_true, ite_true, hgt, ite_false, add_zero]
  · simp only [hd, false_and, ite_false, add_zero]

lemma padding_rejection_bin_identity (Q S D : Finset ℕ) (bins : Finset ℤ)
    (η c L K : ℝ) (n : ℤ) :
    positivePrimeWeight S n * paddingRejectedMass Q D bins η c L K n =
      ∑ j ∈ bins, ∑ q ∈ D, paddingRejectionAtom Q S D (actualPaddingBin η c j) L K q n := by
  unfold paddingRejectedMass
  rw [← mul_assoc, mul_sum]
  apply sum_congr rfl
  intro j _
  exact padding_rejection_row_identity Q S D (actualPaddingBin η c j) L K n

end TwoPointCorrelations
end MBoundsPaddingDeletionIdentity

section MBoundsPrimePaddingDeletion
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

lemma padding_vertex_square_average (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (site : ℤ) :
    (data.paddingResidueLaw B hB).average (fun z =>
      (actualPaddingVertex data.Q (data.paddingResidueOrigin z + site)) ^ 2) =
        paddingTiltNormalizer data.Q := by
  have he (z : data.Q → Fin B) :
      (actualPaddingVertex data.Q (data.paddingResidueOrigin z + site)) ^ 2 =
        paddingTiltWeight data.Q (paddingResidueAvailable data.Q B site z) := by
    rw [actualPaddingVertex_sq]
    apply actualPaddingWeight_lift
    intro p
    rw [Int.cast_add, data.paddingResidueOrigin_spec]
  simp_rw [he]
  change (FiniteLaw.independent (fun p : data.Q =>
    uniformResidueLaw B p.val (data.primeQ p p.property).pos
      (hB p (mem_union_right _ p.property)))).average
        (fun z => paddingTiltWeight data.Q (paddingResidueAvailable data.Q B site z)) = _
  rw [padding_residue_average data.Q B (fun p hp => (data.primeQ p hp).two_le)
    (fun p hp => hB p (mem_union_right _ hp)) site (paddingTiltWeight data.Q)]
  exact padding_tilt_total data.Q _

lemma positive_prime_padding_square_average
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      positivePrimeWeight S (data.residueOrigin x + site) *
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2) =
      positivePrimeNormalizer S * paddingTiltNormalizer data.Q := by
  have hh := data.positive_prime_padding_average hB S hSP site
    (fun n => (actualPaddingVertex data.Q n) ^ 2)
    (fun n m hnm => congrArg (fun t : ℝ => t ^ 2)
      (actualPaddingVertex_residue_congr data.Q n m hnm))
  rw [data.padding_vertex_square_average hB site] at hh
  exact hh

theorem positive_prime_padding_square_degree_tail
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      (positivePrimeWeight S (data.residueOrigin x + site) *
        if 6 * W * S.card < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then 1 else 0) * (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2) ≤
      (positivePrimeNormalizer S * Real.exp (-2 * W * S.card)) *
        paddingTiltNormalizer data.Q := by
  have hh := data.positive_prime_padding_degree_tail hB S hSP W hW hmass site
    (fun n => (actualPaddingVertex data.Q n) ^ 2) (fun n => sq_nonneg _)
    (fun n m hnm => congrArg (fun t : ℝ => t ^ 2)
      (actualPaddingVertex_residue_congr data.Q n m hnm))
  rw [data.padding_vertex_square_average hB site] at hh
  exact hh

theorem centered_tuple_padding_square_average
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (d : ℕ) (hd : Squarefree d) (hdP : d.primeFactors ⊆ data.P)
    (hdJ : d.primeFactors.card = J) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      |centeredTuple d.primeFactors (data.residueOrigin x + site)| *
        (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2) ≤
      ((2 : ℝ) ^ J / d) * paddingTiltNormalizer data.Q := by
  calc
    _ ≤ (data.residueLaw B hB).average (fun x =>
        positivePrimeWeight d.primeFactors (data.residueOrigin x + site) *
          (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2) := by
      apply FiniteLaw.average_mono
      intro x
      exact mul_le_mul_of_nonneg_right (abs_centeredTuple_le_positivePrimeWeight _ _)
        (sq_nonneg _)
    _ = _ := by
      rw [data.positive_prime_padding_square_average hB d.primeFactors hdP site,
        positivePrimeNormalizer_squarefree d hd, hdJ]

theorem centered_tuple_padding_square_degree_tail
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (d : ℕ) (hd : Squarefree d) (hdP : d.primeFactors ⊆ data.P)
    (hdJ : d.primeFactors.card = J) (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * J) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      (|centeredTuple d.primeFactors (data.residueOrigin x + site)| *
        if 6 * W * J < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then 1 else 0) * (actualPaddingVertex data.Q (data.residueOrigin x + site)) ^ 2) ≤
      (((2 : ℝ) ^ J / d) * Real.exp (-2 * W * J)) *
        paddingTiltNormalizer data.Q := by
  have ht := data.positive_prime_padding_square_degree_tail hB d.primeFactors hdP W hW
    (by simpa only [hdJ] using hmass) site
  rw [positivePrimeNormalizer_squarefree d hd, hdJ] at ht
  apply le_trans _ ht
  apply FiniteLaw.average_mono
  intro x
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right (abs_centeredTuple_le_positivePrimeWeight _ _)
  split_ifs <;> norm_num

end ProhibitedPrimeFamily

end TwoPointCorrelations
end MBoundsPrimePaddingDeletion

section MBoundsDegreeCostResidue
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

namespace ProhibitedPrimeFamily

variable {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)

lemma padding_divisor_probability_le (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (q : ℕ) (hq : q ∈ retainedPrimeDivisors data.Q) (site : ℤ) :
    (data.paddingResidueLaw B hB).average (fun z =>
      if (q : ℤ) ∣ data.paddingResidueOrigin z + site then (1 : ℝ) else 0) ≤
        1 / (q : ℝ) := by
  have hsupport := retainedPrimeDivisor_factors data.Q data.primeQ hq
  have hsq := retainedPrimeDivisor_squarefree data.Q data.primeQ hq
  have he (z : data.Q → Fin B) :
      (q : ℤ) ∣ data.paddingResidueOrigin z + site ↔
        PaddingResidueEvent data.Q (fun _ : Fin 1 => q) (fun _ => site) z := by
    rw [← padding_literal_support_iff_dvd data.Q data.primeQ
      (data.paddingResidueOrigin z + site) q hq, paddingAvailablePrimes_integer]
    constructor
    · intro hz i p hp
      have hdiv := (mem_filter.mp (hz hp)).2
      exact (residue_offset_divisibility
        ((z p).val : ZMod p.val) (data.paddingResidueOrigin z) site
        (data.paddingResidueOrigin_spec z p)).mp hdiv
    · intro hz p hp
      refine mem_filter.mpr ⟨hsupport hp, ?_⟩
      let p' : data.Q := ⟨p, hsupport hp⟩
      exact (residue_offset_divisibility ((z p').val : ZMod p)
        (data.paddingResidueOrigin z) site (data.paddingResidueOrigin_spec z p')).mpr
          (hz 0 p' hp)
  have hs : paddingPrimeSupport (fun _ : Fin 1 => q) = q.primeFactors := by
    ext p
    simp only [paddingPrimeSupport, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨0, hp⟩⟩
  have hsup : paddingPrimeSupport (fun _ : Fin 1 => q) ⊆ data.Q := by
    simpa only [hs] using hsupport
  have hh := paddingResidueEvent_probability_le data.Q (fun _ : Fin 1 => q)
    (fun _ => site) B (fun p hp => (data.primeQ p hp).pos)
    (fun p hp => hB p (mem_union_right _ hp)) hsup
  have hprod : (∏ p ∈ paddingPrimeSupport (fun _ : Fin 1 => q), (p : ℝ)⁻¹) =
      1 / (q : ℝ) := by
    rw [hs]
    rw [prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq, one_div]
  rw [hprod] at hh
  simpa [FiniteLaw.probability, he, ProhibitedPrimeFamily.paddingResidueLaw] using hh

theorem positive_divisor_degree_cost (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B)
    (S : Finset ℕ) (hSP : S ⊆ data.P) (q : ℕ) (hq : q ∈ retainedPrimeDivisors data.Q)
    (W : ℝ) (hW : 10 ≤ W)
    (hmass : (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card) (site : ℤ) :
    (data.residueLaw B hB).average (fun x =>
      actualPaddingCoefficient q * positivePrimeWeight S (data.residueOrigin x + site) *
        if (q : ℤ) ∣ data.residueOrigin x + site ∧
          6 * W * S.card < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
          then 1 else 0) ≤
      actualPaddingCoefficient q / q * positivePrimeNormalizer S *
        Real.exp (-2 * W * S.card) := by
  let g := fun n : ℤ => if (q : ℤ) ∣ n then (1 : ℝ) else 0
  have hg0 (n) : 0 ≤ g n := by dsimp [g]; split_ifs <;> norm_num
  have hg (n m : ℤ) (he : ∀ p ∈ data.Q, (n : ZMod p) = (m : ZMod p)) : g n = g m := by
    have hd := squarefree_divisor_congr data.Q q
      (retainedPrimeDivisor_squarefree data.Q data.primeQ hq)
      (retainedPrimeDivisor_factors data.Q data.primeQ hq) n m he
    simp only [g, hd]
  have hh := data.positive_prime_padding_degree_tail hB S hSP W hW hmass site g hg0 hg
  have hprob := data.padding_divisor_probability_le hB q hq site
  have hconstant : 0 ≤ positivePrimeNormalizer S * Real.exp (-2 * W * S.card) := by
    unfold positivePrimeNormalizer
    positivity
  have hbound := hh.trans (mul_le_mul_of_nonneg_left hprob hconstant)
  have hm := mul_le_mul_of_nonneg_left hbound (actualPaddingCoefficient_nonneg q)
  calc
    _ = actualPaddingCoefficient q * (data.residueLaw B hB).average (fun x =>
        (positivePrimeWeight S (data.residueOrigin x + site) *
          if 6 * W * S.card < (actualPaddingDegree data.P (data.residueOrigin x + site) : ℝ)
            then 1 else 0) * g (data.residueOrigin x + site)) := by
      rw [mul_comm (actualPaddingCoefficient q) _, ← FiniteLaw.average_mul_const]
      apply congrArg (data.residueLaw B hB).average
      funext x
      dsimp [g]
      split_ifs <;> simp_all
      all_goals ring
    _ ≤ _ := by convert hm using 1; ring

end ProhibitedPrimeFamily

theorem BravermanDepth22Input.eventually_integer_degree_cost
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (W : ℝ), 10 ≤ W → 6 * W * S.card ≤ 400 * Real.log L →
      (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card →
      ∀ (q : ℕ), q ∈ retainedPrimeDivisors data.Q →
      (q.primeFactors.card : ℝ) ≤ 100 * Real.log L →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N =>
        actualPaddingCoefficient q * positivePrimeWeight S ((a + x.val : ℤ) + site) *
          if (q : ℤ) ∣ (a + x.val : ℤ) + site ∧
            6 * W * S.card < (actualPaddingDegree data.P ((a + x.val : ℤ) + site) : ℝ)
            then 1 else 0) ≤
        actualPaddingCoefficient q / q * positivePrimeNormalizer S *
          Real.exp (-2 * W * S.card) + Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_degree_cost_comparison
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL S hSP hSL W hW hTL hmass q hq hqdegree site a N hN
  have hc := hb h J M B data hB hpool hBL S data.P
    (hSP.trans subset_union_left) subset_union_left hSL q hq hqdegree
    (6 * W * S.card) (by positivity) hTL site a N hN
  have hm := data.positive_divisor_degree_cost hB S hSP q hq W hW hmass site
  dsimp only at hc
  have hu := le_trans (le_abs_self _) hc
  linarith

end TwoPointCorrelations
end MBoundsDegreeCostResidue

section MBoundsDegreeDeletionSum
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

noncomputable def positiveDegreeCost (P S : Finset ℕ) (W : ℝ) (q : ℕ) (n : ℤ) : ℝ :=
  actualPaddingCoefficient q * positivePrimeWeight S n *
    if (q : ℤ) ∣ n ∧ 6 * W * S.card < (actualPaddingDegree P n : ℝ) then 1 else 0

theorem BravermanDepth22Input.eventually_integer_degree_sum
    (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (_hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (W : ℝ), 10 ≤ W → 6 * W * S.card ≤ 400 * Real.log L →
      (∑ p ∈ data.P, 1 / (p : ℝ)) ≤ 2 * W * S.card →
      ∀ (Q : Finset ℕ), Q ⊆ retainedPrimeDivisors data.Q →
      (∀ q ∈ Q, (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) →
      ∀ (site : ℤ) (a N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      (∑ q ∈ Q, uniformAverage (fun x : Fin N =>
        positiveDegreeCost data.P S W q ((a + x.val : ℤ) + site))) ≤
      positivePrimeNormalizer S * Real.exp (-2 * W * S.card) *
        (∑ q ∈ Q, actualPaddingCoefficient q / q) + Q.card * Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := hBr.eventually_integer_degree_cost
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB hpool hBL S hSP hSL W hW hTL hmass Q hQ hqdegree site a N hN
  calc
    _ ≤ ∑ q ∈ Q, (actualPaddingCoefficient q / q * positivePrimeNormalizer S *
        Real.exp (-2 * W * S.card) + Real.exp (-(L ^ 9))) := by
      apply sum_le_sum
      intro q hq
      simpa only [positiveDegreeCost] using
        hb h J M B data hB hpool hBL S hSP hSL W hW hTL hmass
          q (hQ hq) (hqdegree q hq) site a N hN
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
      ring

end TwoPointCorrelations
end MBoundsDegreeDeletionSum

section MBoundsDeletionRowSplit
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma actualPaddingBin_sum_le (bins : Finset ℤ) (η c : ℝ) (hη : 0 < η)
    (q : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    (∑ j ∈ bins, if actualPaddingBin η c j q then w else 0) ≤ w := by
  have he (j : ℤ) : actualPaddingBin η c j q ↔ paddingBin η c (Real.log q) = j :=
    (paddingBin_eq_iff η c (Real.log q) j hη).symm
  simp only [he]
  by_cases hm : paddingBin η c (Real.log q) ∈ bins
  · simp [hm]
  · simpa [hm] using hw

lemma weighted_three_deletions (w : ℝ) (hw : 0 ≤ w) (divisor A B C : Prop) :
    w * (if divisor ∧ (A ∨ B ∨ C) then 1 else 0) ≤
      w * (if divisor ∧ A then 1 else 0) +
      w * (if divisor ∧ B then 1 else 0) +
      w * (if divisor ∧ C then 1 else 0) := by
  by_cases hd : divisor <;> by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;>
    simp [hd, ha, hb, hc] <;> linarith

noncomputable def positiveSourceDeletion (P Q D R : Finset ℕ) (bins : Finset ℤ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ) (bad : ℤ → ℤ → Prop) (n : ℤ) : ℝ :=
  ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R,
    if actualPaddingBin η (c d) j q then
      actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
        (if (q : ℤ) ∣ n ∧
          (¬integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
            (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n ∨
          6 * W * d.primeFactors.card < (actualPaddingDegree P n : ℝ) ∨ bad j n)
          then 1 else 0)
    else 0

lemma positiveSourceDeletion_split (P Q D R : Finset ℕ) (bins : Finset ℤ)
    (η : ℝ) (c : ℕ → ℝ) (L K W : ℝ) (hη : 0 < η)
    (bad : ℤ → ℤ → Prop) (n : ℤ) :
    positiveSourceDeletion P Q D R bins η c L K W bad n ≤
      (∑ d ∈ D, positivePrimeWeight d.primeFactors n *
        paddingRejectedMass Q R bins η (c d) L K n) +
      (∑ d ∈ D, ∑ q ∈ R, positiveDegreeCost P d.primeFactors W q n) +
      (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
        actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
          if (q : ℤ) ∣ n ∧ bad j n then 1 else 0) := by
  let pad := fun j d q => paddingRejectionAtom Q d.primeFactors R
    (actualPaddingBin η (c d) j) L K q n
  let deg := fun j d q => if actualPaddingBin η (c d) j q then
    positiveDegreeCost P d.primeFactors W q n else 0
  let rare := fun j d q => if actualPaddingBin η (c d) j q then
    actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
      (if (q : ℤ) ∣ n ∧ bad j n then 1 else 0) else 0
  have hterm (j : ℤ) (d q : ℕ) :
      (if actualPaddingBin η (c d) j q then
        actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
          (if (q : ℤ) ∣ n ∧
            (¬integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
              (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n ∨
            6 * W * d.primeFactors.card < (actualPaddingDegree P n : ℝ) ∨ bad j n)
            then 1 else 0) else 0) ≤ pad j d q + deg j d q + rare j d q := by
    by_cases hb : actualPaddingBin η (c d) j q
    · simp only [pad, deg, rare, paddingRejectionAtom, hb, ite_true, positiveDegreeCost]
      simpa using weighted_three_deletions
        (actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n)
        (mul_nonneg (actualPaddingCoefficient_nonneg q) (positivePrimeWeight_nonneg _ _))
        ((q : ℤ) ∣ n)
        (¬integerEdgeKeep R actualPaddingCoefficient (actualPaddingBin η (c d) j)
          (actualPaddingVertex Q) L K (actualPaddingDegreeCut Q L) n)
        (6 * W * d.primeFactors.card < (actualPaddingDegree P n : ℝ)) (bad j n)
    · simp only [pad, deg, rare, paddingRejectionAtom, hb, ite_false, add_zero, le_refl]
  have hpad : (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, pad j d q) =
      ∑ d ∈ D, positivePrimeWeight d.primeFactors n * paddingRejectedMass Q R bins η (c d) L K n := by
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    exact (padding_rejection_bin_identity Q d.primeFactors R bins η (c d) L K n).symm
  have hdeg : (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, deg j d q) ≤
      ∑ d ∈ D, ∑ q ∈ R, positiveDegreeCost P d.primeFactors W q n := by
    rw [sum_comm]
    apply sum_le_sum
    intro d _
    rw [sum_comm]
    apply sum_le_sum
    intro q _
    apply actualPaddingBin_sum_le bins η (c d) hη q
    unfold positiveDegreeCost
    exact mul_nonneg (mul_nonneg (actualPaddingCoefficient_nonneg q)
      (positivePrimeWeight_nonneg _ _)) (by split_ifs <;> norm_num)
  have hrare : (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, rare j d q) =
      ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R.filter (actualPaddingBin η (c d) j),
        actualPaddingCoefficient q * positivePrimeWeight d.primeFactors n *
          if (q : ℤ) ∣ n ∧ bad j n then 1 else 0 := by
    simp only [sum_filter, rare]
  calc
    _ ≤ ∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, (pad j d q + deg j d q + rare j d q) := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro q _
      exact hterm j d q
    _ = (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, pad j d q) +
        (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, deg j d q) +
        (∑ j ∈ bins, ∑ d ∈ D, ∑ q ∈ R, rare j d q) := by simp only [sum_add_distrib]
    _ ≤ _ := by rw [hpad, hrare]; linarith

end TwoPointCorrelations
end MBoundsDeletionRowSplit

section MBoundsPrimePhysicalMatrix
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem primePhysicalMatrix_eq {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (site : V → ℤ) (Q : Finset ℕ)
    (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ)
    (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (c : ℤ) :
    shiftMatrix (fun x : ((j : Fin J) → P j) × V => (x.1, site x.2))
      (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
      (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h
        (fun d n m => gate (∏ j, (d j).val) n m)
        (fun t n => maskedSignedIntegerWeight Q u eligible g
          (fun d => centeredTuple d.primeFactors) L K extra h keep t (n + c))) =
    blockNonbacktrackingMatrix (primeRealEdgeMatrix P (fun i => site i + c)
      Q u eligible g L K extra h (fun d i j =>
        gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c))) := by
  have hs := physicalBlockMatrix_eq_integer site Q (fun d : (j : Fin J) → P j => ∏ j, (d j).val) h
    (fun d n m => gate (∏ j, (d j).val) n m) u eligible g
    (fun d => centeredTuple d.primeFactors) L K extra keep c
  apply hs.trans
  congr 1
  funext d i j
  unfold primeRealEdgeMatrix
  by_cases hc : gate (∏ j, (d j).val) (site i) (site j) ∧
      keep (site i + c) ∧ keep (site j + c)
  · simp only [ite_eq_left hc]
  · simp only [ite_eq_right hc]

theorem prime_physical_compression {J : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (P : Fin J → Finset ℕ) (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (site : V → ℤ) (hinj : Function.Injective site)
    (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (gate : ℕ → ℤ → ℤ → Prop) (hgate : ∀ d n m, gate d n m ↔ gate d m n)
    (keep : ℤ → Prop) (c : ℤ)
    (hL : 0 < L) (hK : 0 ≤ K) (hu : ∀ q ∈ Q, 0 ≤ u q) (hg : ∀ n, 0 < g n)
    (hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W)
    (R : ℝ) (hR : 0 ≤ R) (hsingle : 2 * K ≤ R)
    (hsquare : 4 * K ^ 2 * (8 * W) ^ J ≤ R ^ 2)
    (hradius : realMatrixSpectralRadius
      (shiftMatrix (fun x : ((j : Fin J) → P j) × V => (x.1, site x.2))
        (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h
          (fun d n m => gate (∏ j, (d j).val) n m)
          (fun t n => maskedSignedIntegerWeight Q u eligible g
            (fun d => centeredTuple d.primeFactors) L K extra h keep t (n + c)))) ≤ R) :
    let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
      (fun i => site i + c) Q u eligible g L K extra h
      (fun d i j => gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c))
    let proj := coordinateProjection (fun i : V =>
      (actualPaddingDegree (univ.biUnion P) (site i + c) : ℝ) ≤ 6 * W * J)
    ‖proj * (∑ d, B d) * proj‖ ≤ 3 * R := by
  rw [primePhysicalMatrix_eq] at hradius
  apply prime_graph_compression_of_matrix_radius P hprime hdisjoint (fun i => site i + c)
    (fun i j hij => hinj (add_right_cancel hij)) Q u eligible g L K W extra h
    (fun d i j => gate d (site i) (site j) ∧ keep (site i + c) ∧ keep (site j + c))
    ?_ hL hK hu hg hV R hR hsingle hsquare hradius
  intro d i j
  rw [hgate d (site i) (site j)]
  tauto

end TwoPointCorrelations
end MBoundsPrimePhysicalMatrix

section MBoundsPrimeRowSecondMoment
namespace TwoPointCorrelations

open Finset
open scoped Classical

namespace FiniteLaw

lemma average_add {α : Type*} [Fintype α] (μ : FiniteLaw α) (f g : α → ℝ) :
    μ.average (fun x => f x + g x) = μ.average f + μ.average g := by
  simp only [average, mul_add, sum_add_distrib]

lemma independent_average_coordinate_mul {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] (μ : ι → FiniteLaw α) (i j : ι) (hij : i ≠ j) (f g : α → ℝ) :
    (independent μ).average (fun x => f (x i) * g (x j)) =
      (μ i).average f * (μ j).average g := by
  let F : ι → α → ℝ := fun k a =>
    (if k = i then f a else 1) * (if k = j then g a else 1)
  have he (x : ι → α) : (∏ k, F k (x k)) = f (x i) * g (x j) := by
    simp only [F, prod_mul_distrib]
    simp
  have hm (k : ι) : (μ k).average (F k) =
      (if k = i then (μ i).average f else 1) *
        (if k = j then (μ j).average g else 1) := by
    by_cases hki : k = i
    · subst k
      simp [F, hij]
    · by_cases hkj : k = j
      · subst k
        simp [F, hki]
      · simp [F, hki, hkj]
  calc
    _ = (independent μ).average (fun x => ∏ k, F k (x k)) := by simp only [he]
    _ = ∏ k, (μ k).average (F k) := independent_average_product μ F
    _ = _ := by simp only [hm, prod_mul_distrib]; simp

end FiniteLaw

lemma booleanLaw_indicator_average (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (booleanLaw q hq0 hq1).average (fun b => if b then (1 : ℝ) else 0) = q := by
  simp [booleanLaw, FiniteLaw.average]

lemma independent_boolean_count_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      booleanCount = ∑ i, q i := by
  rw [show booleanCount = (fun a : ι → Bool => ∑ i, if a i then (1 : ℝ) else 0) from rfl,
    FiniteLaw.average_sum]
  apply sum_congr rfl
  intro i _
  rw [FiniteLaw.independent_average_coordinate
    (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
    (fun b => if b then (1 : ℝ) else 0), booleanLaw_indicator_average]

lemma independent_boolean_count_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => (booleanCount a) ^ 2) ≤ (∑ i, q i) ^ 2 + ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  have hp (i j : ι) : μ.average (fun a =>
      (if a i then (1 : ℝ) else 0) * (if a j then 1 else 0)) ≤
        q i * q j + if i = j then q i else 0 := by
    by_cases hij : i = j
    · subst j
      have he (a : ι → Bool) :
          (if a i then (1 : ℝ) else 0) * (if a i then 1 else 0) =
            if a i then 1 else 0 := by cases a i <;> norm_num
      simp only [he, ite_true]
      rw [FiniteLaw.independent_average_coordinate
        (fun k => booleanLaw (q k) (hq0 k) (hq1 k)) i
        (fun b => if b then (1 : ℝ) else 0), booleanLaw_indicator_average]
      nlinarith [sq_nonneg (q i)]
    · simp only [hij, ite_false, add_zero]
      exact le_of_eq ((FiniteLaw.independent_average_coordinate_mul
        (fun i => booleanLaw (q i) (hq0 i) (hq1 i)) i j hij
        (fun b => if b then (1 : ℝ) else 0) (fun b => if b then (1 : ℝ) else 0)).trans
          (by rw [booleanLaw_indicator_average, booleanLaw_indicator_average]))
  have he (a : ι → Bool) : (booleanCount a) ^ 2 =
      ∑ i, ∑ j, (if a i then (1 : ℝ) else 0) * (if a j then 1 else 0) := by
    simp only [booleanCount, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  change μ.average (fun a => (booleanCount a) ^ 2) ≤ (∑ i, q i) ^ 2 + ∑ i, q i
  simp_rw [he, μ.average_sum]
  calc
    _ ≤ ∑ i, ∑ j, (q i * q j + if i = j then q i else 0) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => hp i j))
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
      ring

lemma independent_boolean_shifted_count_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun a => (booleanCount a + ∑ i, q i) ^ 2) ≤
        4 * (∑ i, q i) ^ 2 + ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have he (a : ι → Bool) : (booleanCount a + V) ^ 2 =
      (booleanCount a) ^ 2 + booleanCount a * (2 * V) + V ^ 2 := by ring
  change μ.average (fun a => (booleanCount a + V) ^ 2) ≤ 4 * V ^ 2 + V
  simp_rw [he]
  rw [μ.average_add, μ.average_add, μ.average_mul_const, μ.average_const]
  have hm := independent_boolean_count_average q hq0 hq1
  have hs := independent_boolean_count_square q hq0 hq1
  change μ.average booleanCount = V at hm
  change μ.average (fun a => (booleanCount a) ^ 2) ≤ V ^ 2 + V at hs
  change μ.average (fun a => (booleanCount a) ^ 2) +
      μ.average booleanCount * (2 * V) + V ^ 2 ≤ 4 * V ^ 2 + V
  rw [hm]
  nlinarith

lemma padding_weight_square_average (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (paddingOriginalLaw Q hQ).average (fun a => (paddingTiltWeight Q a) ^ 2) =
      ∏ p : Q, (1 + 24 / (p.val : ℝ)) := by
  have he (a : Q → Bool) : (paddingTiltWeight Q a) ^ 2 =
      ∏ p : Q, if a p then (25 : ℝ) else 1 := by
    rw [paddingTiltWeight, ← prod_pow]
    apply prod_congr rfl
    intro p _
    cases a p <;> norm_num
  simp_rw [he]
  rw [paddingOriginalLaw, FiniteLaw.independent_average_product
    (fun p : Q => paddingOriginalPrimeLaw p (hQ p p.property))
    (fun _ b => if b then (25 : ℝ) else 1)]
  apply prod_congr rfl
  intro p _
  simp [paddingOriginalPrimeLaw, booleanLaw, FiniteLaw.average]
  ring

end TwoPointCorrelations
end MBoundsPrimeRowSecondMoment

section MCircuitsCircuitRestrictionProbability
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma FiniteLaw.probability_mul_le_average {α : Type*} [Fintype α]
    (μ : FiniteLaw α) (E : α → Prop) (f : α → ℝ) (a : ℝ)
    (hf : ∀ x, 0 ≤ f x) (hE : ∀ x, E x → a ≤ f x) :
    a * μ.probability E ≤ μ.average f := by
  calc
    _ = μ.average (fun x => if E x then a else 0) := by
      unfold FiniteLaw.probability FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : E x <;> simp [hx]
      ring
    _ ≤ _ := μ.average_mono (fun x => by by_cases hx : E x <;> simp [hx, hf x, hE x])

lemma independent_boolean_variance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).average
      (fun b => (booleanCount b - ∑ i, q i) ^ 2) ≤ ∑ i, q i := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have hm : μ.average booleanCount = V := independent_boolean_count_average q hq0 hq1
  have hs : μ.average (fun b => (booleanCount b) ^ 2) ≤ V ^ 2 + V :=
    independent_boolean_count_square q hq0 hq1
  have he (b : ι → Bool) : (booleanCount b - V) ^ 2 =
      (booleanCount b) ^ 2 + booleanCount b * (-2 * V) + V ^ 2 := by ring
  change μ.average (fun b => (booleanCount b - V) ^ 2) ≤ V
  simp_rw [he]
  rw [μ.average_add, μ.average_add, μ.average_mul_const, μ.average_const, hm]
  nlinarith

theorem independent_boolean_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (a : ℝ) (ha : 2 * a ≤ ∑ i, q i) (hlarge : 8 ≤ ∑ i, q i) :
    (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).probability
      (fun b => booleanCount b ≤ a) ≤ 1 / 2 := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  let V := ∑ i, q i
  have hV : 0 < V := by dsimp [V]; linarith
  have hp : ∀ b : ι → Bool, booleanCount b ≤ a →
      2 * V ≤ (booleanCount b - V) ^ 2 := by
    intro b hb
    have h1 : 0 ≤ V / 2 - booleanCount b := by dsimp [V]; linarith
    have h2 : 0 ≤ 3 * V / 2 - booleanCount b := by dsimp [V]; linarith
    have hh := mul_nonneg h1 h2
    have hv := mul_nonneg hV.le (show 0 ≤ V - 8 by dsimp [V]; linarith)
    nlinarith
  have hm := μ.probability_mul_le_average (fun b => booleanCount b ≤ a)
    (fun b => (booleanCount b - V) ^ 2) (2 * V) (fun _ => sq_nonneg _) hp
  have hv := independent_boolean_variance q hq0 hq1
  change μ.average (fun b => (booleanCount b - V) ^ 2) ≤ V at hv
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * V by positivity)).mp
  calc
    2 * V * μ.probability (fun b => booleanCount b ≤ a) ≤ V := hm.trans hv
    _ = 2 * V * (1 / 2) := by ring

theorem independent_boolean_survival {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (a : ℝ) (ha : 2 * a ≤ ∑ i, q i) (hlarge : 8 ≤ ∑ i, q i) :
    1 / 2 ≤ (FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))).probability
      (fun b => a < booleanCount b) := by
  let μ := FiniteLaw.independent (fun i => booleanLaw (q i) (hq0 i) (hq1 i))
  have h := independent_boolean_lower_tail q hq0 hq1 a ha hlarge
  have hc : μ.probability (fun b => a < booleanCount b) =
      1 - μ.probability (fun b => booleanCount b ≤ a) := by
    simpa only [not_le] using μ.probability_complement (fun b => booleanCount b ≤ a)
  rw [hc]
  linarith

end TwoPointCorrelations
end MCircuitsCircuitRestrictionProbability

section MCircuitsCircuitRestrictionSurvival
namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma booleanCount_restrict {n : ℕ} (S : Finset (Fin n)) (x : BooleanCube n) :
    booleanCount (fun i : S => x i) = ((S ∩ sampledCoordinates x).card : ℝ) := by
  unfold booleanCount
  rw [sum_coe_sort S (fun i => if x i then (1 : ℝ) else 0)]
  have hset : S ∩ sampledCoordinates x = S.filter (fun i => x i = true) := by
    ext i
    simp [sampledCoordinates]
  rw [hset]
  exact sum_boole (fun i => x i = true) S

theorem bernoulli_support_survival {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) (t : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * S.card) (hlarge : 8 ≤ p * S.card) :
    1 / 2 ≤ (bernoulliCubeLaw n p hp hp1).probability
      (fun x => t < (S ∩ sampledCoordinates x).card) := by
  have h := independent_boolean_survival (fun _ : S => p) (fun _ => hp) (fun _ => hp1)
    (t : ℝ) (by simpa [mul_comm] using ht) (by simpa [mul_comm] using hlarge)
  have heq : (bernoulliCubeLaw n p hp hp1).probability
      (fun x => t < (S ∩ sampledCoordinates x).card) =
      (FiniteLaw.independent (fun _ : S => booleanLaw p hp hp1)).probability
        (fun x => (t : ℝ) < booleanCount x) := by
    unfold FiniteLaw.probability
    refine Eq.trans ?_ (FiniteLaw.independent_average_restrict
      (fun _ : Fin n => booleanLaw p hp hp1) S
      (fun x => if (t : ℝ) < booleanCount x then (1 : ℝ) else 0))
    apply congrArg (bernoulliCubeLaw n p hp hp1).average
    funext x
    simp only [booleanCount_restrict, Nat.cast_lt]
    by_cases hx : t < (S ∩ sampledCoordinates x).card <;> simp [hx]
  rw [heq]
  exact h

end TwoPointCorrelations
end MCircuitsCircuitRestrictionSurvival

section MCircuitsCircuitRandomRestriction
namespace TwoPointCorrelations

open Finset
open scoped Classical

theorem restriction_fourier_average {n : ℕ} (f : BooleanCube n → ℝ)
    (μ : FiniteLaw (BooleanCube n)) (t : ℕ) :
    μ.average (fun mask => cubeAverage (fun y => cubeAverage (fun x =>
      (f (restrictCube (sampledCoordinates mask) y x) -
        walshTruncation (fun z => f (restrictCube (sampledCoordinates mask) y z)) t x) ^ 2))) =
      ∑ S : Finset (Fin n), (walshCoefficient f S) ^ 2 *
        μ.probability (fun mask => t < (S ∩ sampledCoordinates mask).card) := by
  simp_rw [restricted_fourier_tail_mean, sum_filter]
  rw [μ.average_sum]
  apply sum_congr rfl
  intro S _
  have heq : (fun mask : BooleanCube n =>
      if t < (S ∩ sampledCoordinates mask).card then (walshCoefficient f S) ^ 2 else 0) =
      fun mask => (if t < (S ∩ sampledCoordinates mask).card then (1 : ℝ) else 0) *
        (walshCoefficient f S) ^ 2 := by
    funext mask
    split_ifs <;> simp
  rw [heq, μ.average_mul_const]
  rw [mul_comm]
  congr 1
  unfold FiniteLaw.probability
  apply congrArg μ.average
  funext mask
  by_cases h : t < (S ∩ sampledCoordinates mask).card <;> simp [h]

theorem fourier_tail_le_random_restriction {n : ℕ} (f : BooleanCube n → ℝ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (t d : ℕ)
    (ht : 2 * (t : ℝ) ≤ p * (d + 1)) (hd : 8 ≤ p * (d + 1)) :
    cubeAverage (fun x => (f x - walshTruncation f d x) ^ 2) ≤
      2 * (bernoulliCubeLaw n p hp hp1).average (fun mask =>
        cubeAverage (fun y => cubeAverage (fun x =>
          (f (restrictCube (sampledCoordinates mask) y x) -
            walshTruncation (fun z => f (restrictCube (sampledCoordinates mask) y z)) t x) ^ 2))) := by
  rw [walshTruncation_error, restriction_fourier_average, sum_filter, mul_sum]
  apply sum_le_sum
  intro S _
  by_cases hS : d < S.card
  · rw [ite_eq_left hS]
    have hcard : (d : ℝ) + 1 ≤ S.card := by exact_mod_cast hS
    have hmul := mul_le_mul_of_nonneg_left hcard hp
    have hsurv := bernoulli_support_survival p hp hp1 S t (ht.trans hmul) (hd.trans hmul)
    have h := mul_le_mul_of_nonneg_left hsurv (sq_nonneg (walshCoefficient f S))
    nlinarith
  · rw [ite_eq_right hS]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      ((bernoulliCubeLaw n p hp hp1).probability_nonneg _))

lemma walshTruncation_error_le_square {n : ℕ} (f : BooleanCube n → ℝ) (t : ℕ) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) ≤
      cubeAverage (fun x => (f x) ^ 2) := by
  rw [walshTruncation_error, walsh_parseval]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun S _ _ => sq_nonneg (walshCoefficient f S))

lemma walshTruncation_error_eq_zero {n t : ℕ} {f : BooleanCube n → ℝ}
    (hf : WalshDegreeLE f t) :
    cubeAverage (fun x => (f x - walshTruncation f t x) ^ 2) = 0 := by
  rw [walshTruncation_error]
  apply sum_eq_zero
  intro S hS
  rw [hf.high_coefficient_zero S (mem_filter.mp hS).2]
  simp

end TwoPointCorrelations
end MCircuitsCircuitRandomRestriction

end DyadicChowlaOai007
