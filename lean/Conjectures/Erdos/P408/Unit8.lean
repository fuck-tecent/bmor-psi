import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit7
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.RingTheory.SimpleRing.Principal

section
namespace Erdos408
open Finset
noncomputable section
def patternIndex (c₂ x: ℝ): Finset (Σ _: Finset (Finset ℕ), Finset (Finset ℕ)) :=
  ((candidateGroups x).powerset.filter (ManySuccesses c₂ x)).sigma
    fun P => (candidateGroups x \ P).powerset
def monomialIndex (K: ℕ) (CN x: ℝ): Finset (Σ _: Finset ℕ, Finset (ℕ × ℕ)) :=
  (range K).powerset.sigma fun U => (U ×ˢ range (inertPerCluster K CN x)).powerset
def expansionCoeff (c₁ cw: ℝ) (i: Σ _: Finset (Finset ℕ), Finset (Finset ℕ))
    (m : Σ _ : Finset ℕ, Finset (ℕ × ℕ)) : ℝ :=
  (-1) ^ i.2.card * c₁ ^ (i.1 ∪ i.2).card * ((-1) ^ (m.1.card + m.2.card) * cw ^ m.2.card)
theorem sum_mul_successProb_eq (q cw: ℝ) (hq: q ≠ 0) (K: ℕ) (CN: ℝ) {x: ℝ} (hx: 0 < x)
    (κ : ℝ) (Φ : ℝ → ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (G : ℕ → ℝ)
    (c₁ c₂ : ℝ) :
    ∑ w ∈ Icc 1 ⌊κ * x⌋₊,
        Φ (w / x) * endpoint q cw K CN x u v B w * G (w + 1) * successProb c₁ c₂ x w =
      ∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x,
        expansionCoeff c₁ cw i m * x * twoSidedSum q K x κ Φ m.2 u v B G (i.1 ∪ i.2) := by
  have hterm : ∀ w ∈ Icc 1 ⌊κ * x⌋₊,
      Φ (w / x) * endpoint q cw K CN x u v B w * G (w + 1) * successProb c₁ c₂ x w =
        ∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x, expansionCoeff c₁ cw i m * x *
          ((fun y => y * Φ y) (w / x) / w *
            (markedWeight Finset.univ q (fun i => band x (monomialExponents K x m.2 i)) w *
              (slotCount x u v B w - slotMean x u v B)) *
            G (w + 1) * markedWeight (i.1 ∪ i.2) (1 / 2) id w *
            markedWeight (i.1 ∪ i.2) (1 / 2) id (w + 1)) := by
    intro w hw
    have hw0 : (w : ℝ) ≠ 0 := by
      have := (mem_Icc.1 hw).1
      positivity
    have hΦw : Φ (w / x) = x * ((w / x * Φ (w / x)) / w) := by
      field_simp
    rw [successProb_eq, sum_sigma', endpoint, inertPoly_eq_sum, sum_sigma']
    simp only [sum_mul, mul_sum]
    rw [patternIndex, monomialIndex]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro m _
    rw [inertMonomial_eq q hq, expansionCoeff]
    conv_lhs => rw [hΦw]
    simp only [monomialExponents]
    ring
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [twoSidedSum, mul_sum]
  rfl
lemma card_patternIndex_le (c₂ x: ℝ) :
    (patternIndex c₂ x).card ≤ 4 ^ (candidateGroups x).card := by
  rw [patternIndex, card_sigma]
  calc ∑ P ∈ (candidateGroups x).powerset.filter (ManySuccesses c₂ x),
        (candidateGroups x \ P).powerset.card
      ≤ ∑ _P ∈ (candidateGroups x).powerset, 2 ^ (candidateGroups x).card := by
        refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum fun P _ => ?_)
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by norm_num) (card_le_card sdiff_subset)
    _ = 4 ^ (candidateGroups x).card := by
        rw [sum_const, card_powerset, smul_eq_mul, ← mul_pow]
        norm_num
lemma card_monomialIndex_le (K: ℕ) (CN x: ℝ) :
    (monomialIndex K CN x).card ≤ 2 ^ K * 2 ^ (K * inertPerCluster K CN x) := by
  rw [monomialIndex, card_sigma]
  calc ∑ U ∈ (range K).powerset, (U ×ˢ range (inertPerCluster K CN x)).powerset.card
      ≤ ∑ _U ∈ (range K).powerset, 2 ^ (K * inertPerCluster K CN x) := by
        refine sum_le_sum fun U hU => ?_
        rw [card_powerset, card_product, card_range]
        refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ?_)
        simpa using card_le_card (mem_powerset.1 hU)
    _ = _ := by rw [sum_const, card_powerset, card_range, smul_eq_mul]
lemma abs_expansionCoeff_le {c₁ cw: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1) (hcw: 0 ≤ cw)
    (hcw' : cw ≤ 1) (i : Σ _ : Finset (Finset ℕ), Finset (Finset ℕ))
    (m : Σ _ : Finset ℕ, Finset (ℕ × ℕ)) : |expansionCoeff c₁ cw i m| ≤ 1 := by
  simp only [expansionCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hc₁, abs_of_nonneg hcw]
  have h1 := pow_le_one₀ (n := (i.1 ∪ i.2).card) hc₁ hc₁'
  have h2 := pow_le_one₀ (n := m.2.card) hcw hcw'
  have h3 : 0 ≤ cw ^ m.2.card := by positivity
  nlinarith
theorem abs_sum_expansion_le {c₁ cw c₂ x: ℝ} {K: ℕ} {CN: ℝ} (hc₁: 0 ≤ c₁) (hc₁' : c₁ ≤ 1)
    (hcw : 0 ≤ cw) (hcw' : cw ≤ 1) (hx : 0 ≤ x) {F : (Σ _ : Finset (Finset ℕ), Finset (Finset ℕ)) →
      (Σ _ : Finset ℕ, Finset (ℕ × ℕ)) → ℝ} {R : ℝ}
    (hF : ∀ i ∈ patternIndex c₂ x, ∀ m ∈ monomialIndex K CN x, |F i m| ≤ R) :
    |∑ i ∈ patternIndex c₂ x, ∑ m ∈ monomialIndex K CN x, expansionCoeff c₁ cw i m * x * F i m| ≤
      (patternIndex c₂ x).card * (monomialIndex K CN x).card * (x * R) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun m hm => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hx]
  have h1 := abs_expansionCoeff_le hc₁ hc₁' hcw hcw' i m
  have h2 := hF i hi m hm
  have hR : 0 ≤ R := (abs_nonneg _).trans h2
  calc |expansionCoeff c₁ cw i m| * x * |F i m| ≤ 1 * x * R := by gcongr
    _ = x * R := by ring
end
end Erdos408
end

section
namespace Erdos408
open Finset
theorem proxySum_eq_sum (q cw: ℝ) (K: ℕ) (CN: ℝ) {x: ℝ} (γ: ℝ) {κ: ℝ} (j: ℕ)
    {Φ : ℝ → ℝ} {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (hx : 0 < x)
    (hκ : 0 < κ) (hsupp : ∀ y, Φ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) :
    proxySum q cw K CN x γ κ j Φ u v B =
      ∑ w ∈ Icc 1 ⌊κ * x⌋₊,
        Φ (w / x) * endpoint q cw K CN x u v B w * proxyCoeff x γ j (w + 1) := by
  set box := Fintype.piFinset fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊
  set G : (Fin j → ℕ) → ℝ := fun m =>
    Φ (((∏ i, m i : ℕ) - 1 : ℝ) / x) * endpoint q cw K CN x u v B ((∏ i, m i) - 1) *
      ∏ i, strippedProxy x γ j (m i)
  have hκx : 0 ≤ κ * x := by positivity
  have hrange : ∀ m ∈ box, G m ≠ 0 → (∏ i, m i) - 1 ∈ Icc 1 ⌊κ * x⌋₊ := by
    intro m _ hm
    have hΦ : Φ (((∏ i, m i : ℕ) - 1 : ℝ) / x) ≠ 0 := by
      intro h
      exact hm (by simp only [G, h, zero_mul])
    obtain ⟨h1, h2⟩ := hsupp _ hΦ
    have hpos : 0 < (((∏ i, m i : ℕ) - 1 : ℝ) / x) := lt_of_lt_of_le (inv_pos.2 hκ) h1
    have hgt : (1 : ℝ) < (∏ i, m i : ℕ) := by
      have := (div_pos_iff_of_pos_right hx).1 hpos
      linarith
    have hgt' : 1 < ∏ i, m i := by exact_mod_cast hgt
    rw [mem_Icc]
    refine ⟨by omega, Nat.le_floor ?_⟩
    rw [Nat.cast_sub hgt'.le, Nat.cast_one]
    rwa [div_le_iff₀ hx] at h2
  rw [proxySum, ← sum_filter_of_ne hrange, ← sum_fiberwise_of_maps_to (t := Icc 1 ⌊κ * x⌋₊)
    (g := fun m => (∏ i, m i) - 1) (f := G) fun m hm => (mem_filter.1 hm).2]
  refine sum_congr rfl fun w hw => ?_
  have hw1 : 1 ≤ w := (mem_Icc.1 hw).1
  have hwN : w + 1 ≤ ⌊κ * x + 1⌋₊ := by
    rw [Nat.floor_add_one hκx]
    exact Nat.succ_le_succ (mem_Icc.1 hw).2
  have hfiber : (box.filter fun m => (∏ i, m i) - 1 ∈ Icc 1 ⌊κ * x⌋₊).filter
      (fun m => (∏ i, m i) - 1 = w) = Nat.finMulAntidiag j (w + 1) := by
    ext m
    simp only [mem_filter, Nat.mem_finMulAntidiag, box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨-, -⟩, h⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h, -⟩
      have hm : m ∈ Nat.finMulAntidiag j (w + 1) := Nat.mem_finMulAntidiag.2 ⟨h, by omega⟩
      refine ⟨⟨fun i => mem_Icc.2 ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_finMulAntidiag hm i),
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_finMulAntidiag hm i)).trans hwN⟩, ?_⟩, ?_⟩
      · rw [h]
        simpa using hw
      · omega
  rw [hfiber, proxyCoeff, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hprod := Nat.prod_eq_of_mem_finMulAntidiag hm
  simp only [G, hprod, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
end Erdos408
end

section
namespace Erdos408
open Finset Real
lemma abs_endpoint_le_at {q cw: ℝ} (hq: 0 < q) (hq₁: q < 1) (hcw: 0 < cw)
    (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) {K : ℕ} {CN c κ CΦ : ℝ} {M : ℕ → ℝ} (hκ : 1 < κ)
    (hc : 0 < c) {x : ℝ} {k : ℕ} (hbands : BandFacts K CN x)
    (hmassband : ∀ a : ℝ, 11 / 100 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hH : ∑ p ∈ primesIoc (x ^ (c / logLog x ^ 20)) x, (1 : ℝ) / p ≤ logLog x)
    (hx : 1 < x) (hxκ : κ ≤ x) (hT : 1 ≤ logLog x) (hk : k ≤ 2) {u v : Fin (k + 1) → ℝ}
    {B : (Fin k → ℕ) → ℝ} {Φ : ℝ → ℝ} (hadm : AdmissibleSlots c x u v)
    (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) (hΦ : IsCutoff κ CΦ M x Φ) :
    ∀ w ∈ Icc 1 ⌊κ * x⌋₊, |Φ (w / x) * endpoint q cw K CN x u v B w| ≤
      |M 0| * ((2 * logLog x ^ 20 / c + 1) ^ 3 + logLog x ^ 3) := by
  set T := logLog x
  have hκ0 : 0 < κ := by linarith
  intro w hw
  obtain ⟨hw1, hwN⟩ := mem_Icc.1 hw
  have hwx : (w : ℝ) ≤ κ * x := (Nat.le_floor_iff (by positivity)).1 hwN
  have hΦ0 : |Φ (w / x)| ≤ |M 0| := by
    have := hΦ.2.2.2 0 (w / x)
    simp only [iteratedDeriv_zero, Nat.cast_zero, mul_zero, rpow_zero, mul_one] at this
    exact this.trans (le_abs_self _)
  have hε : 0 < c / T ^ 20 := by positivity
  have hslot := abs_slotCount_sub_slotMean_le hx
    (Real.log_le_log hκ0 hxκ) hκ0 hε hH hT hk hadm.1
    (by
      have : 0 < c / T ^ 20 := hε
      linarith [hadm.2]) hB hw1 hwx
  have h2ε : 2 / (c / T ^ 20) = 2 * T ^ 20 / c := by
    field_simp
  rw [h2ε] at hslot
  have hP := inertPoly_mem hq hq₁ hcw.le hcw₁ (K := K) (CN := CN) (x := x)
    (fun c hc i hi => hmassband _ (hbands.1 (c, i) (mem_product.2 ⟨hc, hi⟩)).1) w
  rw [endpoint, abs_mul, abs_mul, abs_of_nonneg hP.1]
  calc |Φ (w / x)| * (inertPoly q cw K CN x w * |slotCount x u v B w - slotMean x u v B|)
      ≤ |M 0| * (1 * ((2 * T ^ 20 / c + 1) ^ 3 + T ^ 3)) :=
        mul_le_mul hΦ0 (mul_le_mul hP.2 hslot (abs_nonneg _) zero_le_one)
          (mul_nonneg hP.1 (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring
lemma card_mul_card_le_at {c₂ x: ℝ} {K: ℕ} {CN: ℝ} (hgroups: GroupFacts x)
    (hbands : BandFacts K CN x)
    (hterms : (4 : ℝ) ^ (2 * logLog x) *
        (2 ^ K * (2 : ℝ) ^ ((K : ℝ) + max CN 0 * logLogLog x)) ≤ Real.log x ^ (4 : ℝ)) :
    ((patternIndex c₂ x).card : ℝ) * (monomialIndex K CN x).card ≤ Real.log x ^ (4 : ℝ) := by
  set T := logLog x
  obtain ⟨-, -, -, -, hcs, hcb, -⟩ := hgroups
  have hC : ((candidateGroups x).card : ℝ) ≤ 2 * T := by
    have : ((candidateGroups x).card : ℝ) ≤ (smallGroups x).card + (bigGroups x).card := by
      exact_mod_cast card_union_le (smallGroups x) (bigGroups x)
    linarith
  have h1 : ((patternIndex c₂ x).card : ℝ) ≤ (4 : ℝ) ^ (2 * T) := by
    calc ((patternIndex c₂ x).card : ℝ) ≤ ((4 ^ (candidateGroups x).card : ℕ) : ℝ) := by
          exact_mod_cast card_patternIndex_le c₂ x
      _ = (4 : ℝ) ^ ((candidateGroups x).card : ℝ) := by push_cast; rw [rpow_natCast]
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) hC
  have h2 : ((monomialIndex K CN x).card : ℝ) ≤
      2 ^ K * (2 : ℝ) ^ ((K : ℝ) + max CN 0 * logLogLog x) := by
    calc ((monomialIndex K CN x).card : ℝ)
        ≤ ((2 ^ K * 2 ^ (K * inertPerCluster K CN x) : ℕ) : ℝ) := by
          exact_mod_cast card_monomialIndex_le K CN x
      _ = 2 ^ K * (2 : ℝ) ^ ((K * inertPerCluster K CN x : ℕ) : ℝ) := by
          rw [rpow_natCast]
          push_cast
          ring
      _ ≤ _ := by
          gcongr
          · norm_num
          · exact hbands.2.2
  calc ((patternIndex c₂ x).card : ℝ) * (monomialIndex K CN x).card
      ≤ (4 : ℝ) ^ (2 * T) * (2 ^ K * (2 : ℝ) ^ ((K : ℝ) + max CN 0 * logLogLog x)) := by
        gcongr
    _ ≤ _ := hterms
lemma abs_expansion_le_at {q cw: ℝ} (hq: 0 < q) (hq₁: q < 1) (hcw: 0 < cw)
    (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) {K : ℕ} {CN c κ CΦ γ : ℝ} {M : ℕ → ℝ} (hκ : 1 < κ)
    {c₁ c₂ c' C₅ Cs : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 4) {x : ℝ} {k j : ℕ}
    (hbody : TwoSidedBody q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c k
      (C₅ + 1 + 2 * c') κ (max CΦ 0) (fun r => κ * M r + r * M (r - 1)) (5 + c') Cs x)
    (hgroups : GroupFacts x) (hbands : BandFacts K CN x) (hx : 1 < x) (hT : 1 ≤ logLog x)
    (hγ : 1 ≤ x ^ γ) (hj1 : 1 ≤ j)
    (hterms : (4 : ℝ) ^ (2 * logLog x) *
        (2 ^ K * (2 : ℝ) ^ ((K : ℝ) + max CN 0 * logLogLog x)) ≤ Real.log x ^ (4 : ℝ))
    {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ} {Φ : ℝ → ℝ}
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    (hΦ : IsCutoff κ CΦ M x Φ) :
    |∑ w ∈ Icc 1 ⌊κ * x⌋₊, Φ (w / x) * endpoint q cw K CN x u v B w *
        min (proxyCore x γ j (w + 1)) (Real.log x ^ (C₅ + 1 + 2 * c')) * successProb c₁ c₂ x w| ≤
      |Cs| * (x / Real.log x * Real.log x ^ (-c')) := by
  set L := Real.log x with hLdef
  set Λ := L ^ (C₅ + 1 + 2 * c')
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hmain := sum_mul_successProb_eq q cw hq.ne' K CN hx0 κ Φ u v B
    (fun n => min (proxyCore x γ j n) Λ) c₁ c₂
  have hexp := abs_sum_expansion_le (c₂ := c₂) (K := K) (CN := CN) hc₁.le (by linarith) hcw.le
    (by nlinarith) hx0.le (R := Cs * L ^ (-(5 + c')))
    (F := fun i m => twoSidedSum q K x κ Φ m.2 u v B (fun n => min (proxyCore x γ j n) Λ)
      (i.1 ∪ i.2))
    (fun i hi m hm => by
      obtain ⟨hP, hQ⟩ := mem_sigma.1 hi
      obtain ⟨hP, hmany⟩ := mem_filter.1 hP
      obtain ⟨hU, hS⟩ := mem_sigma.1 hm
      have hPQ : i.1 ∪ i.2 ⊆ candidateGroups x :=
        union_subset (mem_powerset.1 hP) ((mem_powerset.1 hQ).trans sdiff_subset)
      refine abs_twoSidedSum_le hbody hgroups hbands hx hT hγ hj1 hκ hadm hB hΦ hPQ ?_ ?_ ?_
      · refine hmany.1.trans ?_
        exact_mod_cast card_le_card (inter_subset_inter_right subset_union_left)
      · refine hmany.2.trans ?_
        exact_mod_cast card_le_card (inter_subset_inter_right subset_union_left)
      · exact (mem_powerset.1 hS).trans
          (product_subset_product_left (by simpa using mem_powerset.1 hU)))
  set X := x / L * L ^ (-c') with hX
  have hrp : ∀ a b : ℝ, L ^ a * L ^ b = L ^ (a + b) := fun a b => (rpow_add hL a b).symm
  have hXe : ∀ a : ℝ, a = -c' - 1 → x * L ^ a = X := by
    intro a ha
    rw [ha, rpow_sub_one hL.ne', hX]
    ring
  have hcard := card_mul_card_le_at (c₂ := c₂) hgroups hbands hterms
  rw [hmain]
  refine hexp.trans ?_
  have hR : Cs * L ^ (-(5 + c')) ≤ |Cs| * L ^ (-(5 + c')) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_pos_of_pos hL _).le
  have hIJ : (0 : ℝ) ≤ ((patternIndex c₂ x).card : ℝ) * (monomialIndex K CN x).card := by
    positivity
  have hR' : 0 ≤ x * (|Cs| * L ^ (-(5 + c'))) :=
    mul_nonneg hx0.le (mul_nonneg (abs_nonneg _) (rpow_pos_of_pos hL _).le)
  calc ((patternIndex c₂ x).card : ℝ) * (monomialIndex K CN x).card *
        (x * (Cs * L ^ (-(5 + c'))))
      ≤ ((patternIndex c₂ x).card : ℝ) * (monomialIndex K CN x).card *
        (x * (|Cs| * L ^ (-(5 + c')))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hx0.le) hIJ
    _ ≤ L ^ (4 : ℝ) * (x * (|Cs| * L ^ (-(5 + c')))) := mul_le_mul_of_nonneg_right hcard hR'
    _ = |Cs| * (x * L ^ ((4 : ℝ) + -(5 + c'))) := by rw [← hrp]; ring
    _ = |Cs| * X := by rw [hXe _ (by ring)]
lemma card_squares_le_at {x κ c' C₅: ℝ} (hgroups: GroupFacts x) (hx: 1 < x) (hκ0: 0 < κ)
    (hL1 : 1 ≤ Real.log x)
    (hsq : (κ * x + 1) * Real.exp (-(Real.log x ^ (28 / 100 : ℝ))) * (6 * logLog x) ≤
      x * Real.log x ^ (-(2 + 4 * c' + C₅))) :
    ((((Icc 1 ⌊κ * x⌋₊).filter fun w => ∃ p ∈ candidatePrimes x, p * p ∣ w + 1).card : ℕ) :
      ℝ) ≤ x * Real.log x ^ (-(2 + 4 * c' + C₅)) := by
  set L := Real.log x
  set T := logLog x
  set N := ⌊κ * x⌋₊
  have hx0 : 0 < x := by linarith
  have h1 := card_filter_sq_dvd_le (candidatePrimes x) N
  have hN : (N : ℝ) + 1 ≤ κ * x + 1 := by
    have := Nat.floor_le (show 0 ≤ κ * x by positivity)
    linarith
  have hsum := sum_one_div_candidatePrimes_le hL1 hgroups
  set e := Real.exp (-(L ^ (28 / 100 : ℝ))) with he
  have he0 : 0 ≤ e := (exp_pos _).le
  have hp : ∀ p ∈ candidatePrimes x,
      ((N : ℝ) + 1) / (p * p) ≤ (κ * x + 1) * e * (1 / p) := by
    intro p hp
    have hp1 : Real.exp (L ^ (28 / 100 : ℝ)) ≤ p := hgroups.2.2.2.2.2.2 p hp
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (exp_pos _) hp1
    have hinv : 1 / (p : ℝ) ≤ e := by
      rw [one_div, he, exp_neg]
      exact inv_anti₀ (exp_pos _) hp1
    have h1p : 0 ≤ 1 / (p : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have heq : ((N : ℝ) + 1) / (p * p) = ((N : ℝ) + 1) * (1 / p) * (1 / p) := by
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hN hinv h1p (by linarith [mul_pos hκ0 hx0])) h1p
  calc _ ≤ _ := h1
    _ ≤ ∑ p ∈ candidatePrimes x, (κ * x + 1) * e * (1 / p) := sum_le_sum hp
    _ = (κ * x + 1) * e * ∑ p ∈ candidatePrimes x, (1 : ℝ) / p := by rw [mul_sum]
    _ ≤ (κ * x + 1) * e * (6 * T) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ _ := hsq
theorem abs_proxySum_le_at {q cw: ℝ} (hq: 0 < q) (hq₁: q < 1) (hcw: 0 < cw)
    (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) {K : ℕ} {CN c Ch κ CΦ : ℝ} {M : ℕ → ℝ} (hκ : 1 < κ)
    (hc : 0 < c) {c₁ c₂ c' C₃ C₅ Cs : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 4) {x : ℝ} {k j : ℕ}
    (hbody : TwoSidedBody q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c k
      (C₅ + 1 + 2 * c') κ (max CΦ 0) (fun r => κ * M r + r * M (r - 1)) (5 + c') Cs x)
    (hgroups : GroupFacts x) (hbands : BandFacts K CN x)
    (hmassband : ∀ a : ℝ, 11 / 100 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hH : ∑ p ∈ primesIoc (x ^ (c / logLog x ^ 20)) x, (1 : ℝ) / p ≤ logLog x)
    (hx : 1 < x) (hxκ : κ ≤ x) (hT : 1 ≤ logLog x)
    (hBd : |M 0| * ((2 * logLog x ^ 20 / c + 1) ^ 3 + logLog x ^ 3) ≤ Real.log x ^ c')
    (hterms : (4 : ℝ) ^ (2 * logLog x) *
        (2 ^ K * (2 : ℝ) ^ ((K : ℝ) + max CN 0 * logLogLog x)) ≤ Real.log x ^ (4 : ℝ))
    (hsq : (κ * x + 1) * Real.exp (-(Real.log x ^ (28 / 100 : ℝ))) * (6 * logLog x) ≤
      x * Real.log x ^ (-(2 + 4 * c' + C₅)))
    (hfail : ∑ w ∈ Icc 1 ⌊κ * x⌋₊ with x / κ ≤ ((w : ℕ) : ℝ),
        proxyCoeff x (presieveExponent c Ch x) j (w + 1) * failureProb c₁ c₂ x w ≤
      C₃ * (x / Real.log x) * Real.log x ^ (-(2 * c')))
    (hcore : ∑ w ∈ Icc 1 ⌊κ * x⌋₊, proxyCore x (presieveExponent c Ch x) j (w + 1) ^ 2 ≤
      x * Real.log x ^ C₅)
    (hk : k ≤ 2) {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ} {Φ : ℝ → ℝ}
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    (hΦ : IsCutoff κ CΦ M x Φ) (hj : 2 ≤ j) :
    |proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
      (|Cs| + |C₃| + 2) * (x / Real.log x) * Real.log x ^ (-c') := by
  set L := Real.log x with hLdef
  set T := logLog x with hTdef
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x⌋₊
  set Λ := L ^ (C₅ + 1 + 2 * c')
  set Bd := |M 0| * ((2 * T ^ 20 / c + 1) ^ 3 + T ^ 3)
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hL1 : 1 ≤ L := by
    have := Real.log_le_sub_one_of_pos hL
    rw [hTdef, logLog] at hT
    linarith
  have hγ0 : 0 ≤ γ := by
    simp only [γ, presieveExponent]
    positivity
  have hγ : 1 ≤ x ^ γ := one_le_rpow hx.le hγ0
  have hj1 : 1 ≤ j := by omega
  have hΛ : 0 < Λ := rpow_pos_of_pos hL _
  have hBd0 : 0 ≤ Bd := by positivity
  have hBdL : Bd ≤ L ^ c' := hBd
  have hE := abs_endpoint_le_at hq hq₁ hcw hcw₁ hκ hc hbands hmassband hH hx hxκ hT hk hadm hB hΦ
  have hFz : ∀ w ∈ Icc 1 N, ¬ x / κ ≤ (w : ℝ) →
      Φ (w / x) * endpoint q cw K CN x u v B w = 0 := by
    intro w _ hw
    by_contra h
    have h1 := (hΦ.2.2.1 _ (left_ne_zero_of_mul h)).1
    rw [inv_eq_one_div, div_le_div_iff₀ hκ0 hx0, one_mul] at h1
    exact hw (by rw [div_le_iff₀ hκ0]; linarith)
  have hA : ∀ w ∈ Icc 1 N, 0 ≤ proxyCoeff x γ j (w + 1) ∧
      proxyCoeff x γ j (w + 1) ≤ proxyCore x γ j (w + 1) := by
    intro w _
    rw [proxyCoeff_eq x γ j (by omega)]
    have h1 := proxyCore_nonneg hj1 hγ (w + 1)
    have h2 := allocationFactor_nonneg x j (w + 1)
    have h3 := allocationFactor_le_one x hj1 (w + 1)
    exact ⟨mul_nonneg h1 h2, mul_le_of_le_one_right h1 h3⟩
  have hAeq : ∀ w ∈ Icc 1 N, ¬ (∃ p ∈ candidatePrimes x, p * p ∣ w + 1) →
      proxyCoeff x γ j (w + 1) = proxyCore x γ j (w + 1) := by
    intro w _ hw
    rw [proxyCoeff_eq x γ j (by omega), allocationFactor_eq_one x hj1, mul_one]
    by_contra h
    exact hw (exists_sq_dvd_of_not_squarefree x (by omega) h)
  have hcoin : ∀ w : ℕ, ∀ g ∈ candidateGroups x,
      0 ≤ successCoin c₁ g w ∧ successCoin c₁ g w ≤ 1 :=
    fun w g hg => successCoin_mem hc₁.le hc₁' (hgroups.1 g hg).1 w
  rw [proxySum_eq_sum q cw K CN γ j u v B hx0 hκ0 hΦ.2.2.1]
  have hdec := abs_sum_le_of_decomp (W := Icc 1 N)
    (F := fun w => Φ (w / x) * endpoint q cw K CN x u v B w)
    (Aw := fun w => proxyCoeff x γ j (w + 1)) (Gt := fun w => proxyCore x γ j (w + 1))
    (S := successProb c₁ c₂ x) (Fl := failureProb c₁ c₂ x) (Λ := Λ)
    (fun w => ∃ p ∈ candidatePrimes x, p * p ∣ w + 1) (fun w => x / κ ≤ (w : ℝ)) hBd0 hΛ
    hE hFz hA hAeq (fun w _ => successProb_mem_Icc (hcoin w))
    (fun w _ => successProb_add_failureProb c₁ c₂ x w) (fun w _ => failureProb_nonneg (hcoin w))
  have hmainb := abs_expansion_le_at hq hq₁ hcw hcw₁ hκ hc₁ hc₁' hbody hgroups hbands hx hT hγ
    hj1 hterms hadm hB hΦ (j := j)
  set X := x / L * L ^ (-c') with hX
  have hX0 : 0 ≤ X := by positivity
  have hrp : ∀ a b : ℝ, L ^ a * L ^ b = L ^ (a + b) := fun a b => (rpow_add hL a b).symm
  have hXe : ∀ a : ℝ, a = -c' - 1 → x * L ^ a = X := by
    intro a ha
    rw [ha, rpow_sub_one hL.ne', hX]
    ring
  have hbadc := card_squares_le_at hgroups hx hκ0 hL1 hsq
  have hclip : Bd * (∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2) / Λ ≤ X := by
    rw [div_le_iff₀ hΛ]
    calc Bd * ∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2 ≤ L ^ c' * (x * L ^ C₅) :=
          mul_le_mul hBdL hcore (sum_nonneg fun w _ => sq_nonneg _) (rpow_pos_of_pos hL _).le
      _ = x * (L ^ (-c' - 1) * L ^ (C₅ + 1 + 2 * c')) := by
          rw [mul_left_comm, hrp, hrp]
          ring_nf
      _ = X * Λ := by rw [← mul_assoc, hXe (-c' - 1) rfl]
  have hsqb : Bd * ∑ w ∈ Icc 1 N with (∃ p ∈ candidatePrimes x, p * p ∣ w + 1),
      proxyCore x γ j (w + 1) ≤ X := by
    have hcs := sum_filter_le_sqrt (s := Icc 1 N) (f := fun w => proxyCore x γ j (w + 1))
      (fun w => ∃ p ∈ candidatePrimes x, p * p ∣ w + 1)
    set Y := x * L ^ (-1 - 2 * c') with hYdef
    have hY : 0 ≤ Y := by positivity
    have hcore0 : 0 ≤ ∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2 :=
      sum_nonneg fun w _ => sq_nonneg _
    have hprod : (((Icc 1 N).filter fun w => ∃ p ∈ candidatePrimes x, p * p ∣ w + 1).card : ℝ) *
        ∑ w ∈ Icc 1 N, proxyCore x γ j (w + 1) ^ 2 ≤ Y ^ 2 := by
      have h1 := mul_le_mul hbadc hcore hcore0 (by positivity)
      refine h1.trans (le_of_eq ?_)
      rw [show Y ^ 2 = x * x * (L ^ (-1 - 2 * c') * L ^ (-1 - 2 * c')) by rw [hYdef]; ring,
        show x * L ^ (-(2 + 4 * c' + C₅)) * (x * L ^ C₅) =
          x * x * (L ^ (-(2 + 4 * c' + C₅)) * L ^ C₅) by ring, hrp, hrp]
      ring_nf
    have hsq' : ∑ w ∈ Icc 1 N with (∃ p ∈ candidatePrimes x, p * p ∣ w + 1),
        proxyCore x γ j (w + 1) ≤ Y :=
      hcs.trans ((Real.sqrt_le_sqrt hprod).trans (by rw [Real.sqrt_sq hY]))
    have hnn : 0 ≤ ∑ w ∈ Icc 1 N with (∃ p ∈ candidatePrimes x, p * p ∣ w + 1),
        proxyCore x γ j (w + 1) := sum_nonneg fun w _ => proxyCore_nonneg hj1 hγ _
    calc Bd * _ ≤ L ^ c' * Y := mul_le_mul hBdL hsq' hnn (by positivity)
      _ = x * L ^ (-c' - 1) := by
          rw [hYdef, mul_left_comm, hrp]
          ring_nf
      _ = X := hXe (-c' - 1) rfl
  have hfailb : Bd * ∑ w ∈ Icc 1 N with x / κ ≤ ((w : ℕ) : ℝ),
      proxyCoeff x γ j (w + 1) * failureProb c₁ c₂ x w ≤ |C₃| * X := by
    have hnn : 0 ≤ ∑ w ∈ Icc 1 N with x / κ ≤ ((w : ℕ) : ℝ),
        proxyCoeff x γ j (w + 1) * failureProb c₁ c₂ x w :=
      sum_nonneg fun w hw => mul_nonneg (hA w (mem_filter.1 hw).1).1
        (failureProb_nonneg (hcoin w))
    have hxL : 0 ≤ x / L := div_nonneg hx0.le hL.le
    have h1 : C₃ * (x / L) * L ^ (-(2 * c')) ≤ |C₃| * (x / L) * L ^ (-(2 * c')) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hxL)
        (rpow_pos_of_pos hL _).le
    calc Bd * _ ≤ L ^ c' * (|C₃| * (x / L) * L ^ (-(2 * c'))) :=
          mul_le_mul hBdL (hfail.trans h1) hnn (rpow_pos_of_pos hL _).le
      _ = |C₃| * (x / L * (L ^ c' * L ^ (-(2 * c')))) := by ring
      _ = |C₃| * X := by rw [hrp, hX]; ring_nf
  calc _ ≤ |Cs| * X + X + X + |C₃| * X := by linarith
    _ = (|Cs| + |C₃| + 2) * (x / L) * L ^ (-c') := by rw [hX]; ring
end Erdos408
end

section
namespace Erdos408
open Filter Real
theorem eventually_abs_proxySum_le (h₂: TwoSidedCorrelation) (q cw: ℝ) (hq: 0 < q)
    (hq₁ : q < 1) (hcw : 0 < cw) (hcw₁ : cw ≤ (1 - q) ^ 2 / 3) :
    ∀ (K : ℕ) (CN c Ch Cj κ CΦ : ℝ) (M : ℕ → ℝ), 1 ≤ K → 0 < c → 1 < κ →
      ∃ C c' : ℝ, 0 < c' ∧ ∀ᶠ x : ℝ in atTop,
        ∀ k ≤ 2, ∀ (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (Φ : ℝ → ℝ) (j : ℕ),
          AdmissibleSlots c x u v → (∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) → IsCutoff κ CΦ M x Φ →
          2 ≤ j → j ≤ compositeCutoff Cj x →
          |proxySum q cw K CN x (presieveExponent c Ch x) κ j Φ u v B| ≤
            C * (x / Real.log x) * Real.log x ^ (-c') := by
  intro K CN c Ch Cj κ CΦ M hK hc hκ
  obtain ⟨c₁, c₂, c₃, C₃, hc₁, hc₁', hc₂, hc₃, hfail⟩ := exists_failure_mass_le c Ch Cj κ hc hκ
  obtain ⟨C₅, hcore⟩ := exists_sum_proxyCore_sq_le c Ch Cj κ hc hκ
  set c' := c₃ / 2 with hc'
  have hc'0 : 0 < c' := by positivity
  have hc₃' : c₃ = 2 * c' := by rw [hc']; ring
  have hbody : ∀ d : Fin 3, ∃ Cs : ℝ, ∀ᶠ x : ℝ in atTop,
      TwoSidedBody q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c d
        (C₅ + 1 + 2 * c') κ (max CΦ 0) (fun r => κ * M r + r * M (r - 1)) (5 + c') Cs x :=
    fun d => exists_twoSidedBody h₂ q (1 / 2) c₂ 1 (1 / 2) 3 (11 / 100) (39 / 200) K (max CN 0) c
      d (C₅ + 1 + 2 * c') κ (max CΦ 0) _ (5 + c') hq hq₁ (by norm_num) (by norm_num) hc₂
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc (by omega) hκ
  choose Cs hCs using hbody
  refine ⟨|Cs 0| + |Cs 1| + |Cs 2| + |C₃| + 2, c', hc'0, ?_⟩
  filter_upwards [Filter.eventually_all.2 hCs, hfail, hcore, eventually_candidateGroups,
    eventually_inertBands hK CN, eventually_harmonicMass_band, eventually_sum_primesIoc_le hc,
    Filter.eventually_gt_atTop 1, Filter.eventually_ge_atTop κ, eventually_le_logLog 1,
    eventually_endpoint_budget |M 0| hc hc'0, eventually_terms_budget K CN,
    eventually_squares_budget κ (2 + 4 * c' + C₅)]
    with x hCsx hfailx hcorex hgroups hbands hmassband hH hx hxκ hT hBd hterms hsq
  intro k hk u v B Φ j hadm hB hΦ hj hjJ
  have hfailx' := hfailx j hj hjJ
  rw [hc₃'] at hfailx'
  have hbound := abs_proxySum_le_at hq hq₁ hcw hcw₁ hκ hc hc₁ hc₁'
    (hCsx ⟨k, by omega⟩) hgroups hbands hmassband hH hx hxκ hT
    hBd hterms hsq hfailx' (hcorex j hj hjJ) hk hadm hB hΦ hj
  refine hbound.trans ?_
  have hL : 0 < Real.log x := Real.log_pos hx
  have hpos : 0 ≤ x / Real.log x * Real.log x ^ (-c') := by
    have := rpow_pos_of_pos hL (-c')
    have : 0 < x := by linarith
    positivity
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hpos
  have hk' : |Cs ⟨k, by omega⟩| ≤ |Cs 0| + |Cs 1| + |Cs 2| := by
    interval_cases k
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (abs_nonneg _)) (abs_nonneg _)
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
    · exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
  linarith
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
lemma tendsto_logLog: Tendsto logLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop
lemma tendsto_logLogLog: Tendsto logLogLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_logLog
lemma exp_logLog {x: ℝ} (hL: 0 < Real.log x): exp (logLog x) = Real.log x :=
  exp_log hL
lemma logLogLog_le_logLog {x: ℝ} (hT: 0 < logLog x): logLogLog x ≤ logLog x := by
  have := log_le_sub_one_of_pos hT
  rw [logLogLog]
  linarith
lemma logLog_rpow_eq {x: ℝ} (hT: 0 < logLog x) (a: ℝ) :
    logLog x ^ a = exp (a * logLogLog x) := by
  rw [rpow_def_of_pos hT, logLogLog, mul_comm]
lemma log_rpow_eq {x: ℝ} (hL: 0 < Real.log x) (a: ℝ) :
    Real.log x ^ a = exp (a * logLog x) := by
  rw [rpow_def_of_pos hL, logLog, mul_comm]
lemma eventually_mul_rpow_le_rpow (C: ℝ) {a b: ℝ} (hab: a < b) :
    ∀ᶠ x : ℝ in atTop, C * logLog x ^ a ≤ logLog x ^ b := by
  filter_upwards [tendsto_logLog.eventually
      ((tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop C),
    tendsto_logLog.eventually_gt_atTop 0] with x hC hT
  have : logLog x ^ b = logLog x ^ (b - a) * logLog x ^ a := by
    rw [← rpow_add hT]
    ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right hC (rpow_nonneg hT.le a)
lemma eventually_mul_rpow_le_log_rpow (C a: ℝ) {c: ℝ} (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * logLog x ^ a ≤ Real.log x ^ c := by
  filter_upwards [tendsto_logLog.eventually
      ((tendsto_exp_mul_div_rpow_atTop a c hc).eventually_ge_atTop C),
    tendsto_logLog.eventually_gt_atTop 0, tendsto_log_atTop.eventually_gt_atTop 0]
    with x hC hT hL
  rw [log_rpow_eq hL]
  rwa [le_div_iff₀ (rpow_pos_of_pos hT a)] at hC
lemma eventually_mul_logLogLog_le (C: ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (logLogLog x + 1) ≤ logLog x := by
  filter_upwards [eventually_mul_rpow_le_rpow (3 * |C|) (show (1 / 2 : ℝ) < 1 by norm_num),
    tendsto_logLog.eventually_ge_atTop 1] with x hC hT1
  rw [rpow_one] at hC
  have hT0 : 0 < logLog x := by linarith
  have hs : logLogLog x ≤ 2 * logLog x ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div hT0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [logLogLog]
    linarith
  have hs0 : 0 ≤ logLogLog x := by
    rw [logLogLog]
    exact log_nonneg hT1
  have h1 : 1 ≤ logLog x ^ (1 / 2 : ℝ) := one_le_rpow hT1 (by norm_num)
  have h2 : C * (logLogLog x + 1) ≤ |C| * (logLogLog x + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have h3 : |C| * (logLogLog x + 1) ≤ |C| * (3 * logLog x ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  linarith
lemma even_sieveDepth (Ch x: ℝ): Even (sieveDepth Ch x) :=
  even_two_mul _
lemma eventually_sieveDepth {Ch: ℝ} (hCh: 0 < Ch) (h₀: ℕ): ∀ᶠ x: ℝ in atTop,
    h₀ ≤ sieveDepth Ch x ∧ 2 ≤ sieveDepth Ch x ∧
      exp (-(sieveDepth Ch x : ℝ)) ≤ logLog x ^ (-(2 * Ch)) := by
  filter_upwards [tendsto_logLogLog.eventually_ge_atTop ((h₀ + 1) / Ch),
    tendsto_logLog.eventually_gt_atTop 0] with x hs hT
  have hs0 : 0 ≤ logLogLog x := le_trans (by positivity) hs
  have hceil : Ch * logLogLog x ≤ ⌈Ch * logLogLog x⌉₊ := Nat.le_ceil _
  have hh : (2 : ℝ) * (Ch * logLogLog x) ≤ sieveDepth Ch x := by
    rw [sieveDepth]
    push_cast
    linarith
  have hCs : (h₀ : ℝ) + 1 ≤ Ch * logLogLog x := by
    rwa [div_le_iff₀ hCh, mul_comm] at hs
  refine ⟨?_, ?_, ?_⟩
  · have : (h₀ : ℝ) ≤ sieveDepth Ch x := by nlinarith
    exact_mod_cast this
  · have h1 : 1 ≤ ⌈Ch * logLogLog x⌉₊ := by
      rw [Nat.one_le_ceil_iff]
      linarith [(Nat.cast_nonneg h₀ : (0 : ℝ) ≤ h₀)]
    rw [sieveDepth]
    omega
  · rw [logLog_rpow_eq hT]
    exact exp_le_exp.2 (by linarith)
lemma eventually_presieveExponent {c Ch: ℝ} (hc: 0 < c) (hCh: 0 < Ch): ∀ᶠ x: ℝ in atTop,
    0 < presieveExponent c Ch x ∧ presieveExponent c Ch x ≤ 1 ∧
      1 / presieveExponent c Ch x ≤ logLog x ^ 22 ∧
      presieveExponent c Ch x * (4 * sieveDepth Ch x + 2) ≤ c / logLog x ^ 20 / 4 := by
  filter_upwards [tendsto_logLog.eventually_ge_atTop (4 * (8 * Ch + 11) / c + 1),
    tendsto_logLog.eventually_ge_atTop c, tendsto_logLog.eventually_ge_atTop 1]
    with x hT hTc hT1
  have hγ : presieveExponent c Ch x =
      c / (4 * logLog x ^ 20 * (4 * (sieveDepth Ch x : ℝ) + 3)) := by
    rw [presieveExponent, div_div, div_div]
    ring_nf
  rw [hγ]
  set T := logLog x
  set h := sieveDepth Ch x
  have hT0 : 0 < T := by linarith
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hh : (h : ℝ) ≤ 2 * Ch * T + 2 := by
    have hs0 : 0 ≤ logLogLog x := by
      rw [logLogLog]
      exact log_nonneg hT1
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ Ch * logLogLog x by positivity)
    have h2 : (h : ℝ) = 2 * ⌈Ch * logLogLog x⌉₊ := by simp [h, sieveDepth]
    have h3 := logLogLog_le_logLog hT0
    nlinarith
  have hT20 : 0 < T ^ 20 := by positivity
  have hTT : T ≤ T ^ 20 := le_self_pow₀ hT1 (by norm_num)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    nlinarith
  · rw [one_div_div, div_le_iff₀ hc]
    have hcT : 4 * (4 * (h : ℝ) + 3) ≤ c * T ^ 2 := by
      have h1 : 4 * (8 * Ch + 11) ≤ c * (T - 1) := by
        have := (div_le_iff₀ hc).1 (show 4 * (8 * Ch + 11) / c ≤ T - 1 by linarith)
        linarith
      nlinarith
    calc 4 * T ^ 20 * (4 * h + 3) = T ^ 20 * (4 * (4 * h + 3)) := by ring
      _ ≤ T ^ 20 * (c * T ^ 2) := by gcongr
      _ = T ^ 22 * c := by ring
  · rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc hT20]
lemma two_pow_neg_compositeCutoff_le {Cj x: ℝ} (hT: 0 < logLog x) :
    ((2 : ℝ) ^ compositeCutoff Cj x)⁻¹ ≤ logLog x ^ (-(Cj * Real.log 2)) := by
  have h2 : (2 : ℝ) ^ compositeCutoff Cj x = exp (compositeCutoff Cj x * Real.log 2) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [logLog_rpow_eq hT, h2, ← exp_neg]
  apply exp_le_exp.2
  have hJ : Cj * logLogLog x ≤ compositeCutoff Cj x := Nat.le_ceil _
  have hl : 0 < Real.log 2 := log_pos (by norm_num)
  nlinarith
lemma sum_primesIoc_one_eq (f: ℕ → ℝ) (y: ℝ) :
    ∑ p ∈ primesIoc 1 y, f p = ∑ p ∈ Ioc 0 ⌊y⌋₊ with p.Prime, f p := by
  congr 1
  ext p
  simp only [primesIoc, Nat.floor_one, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨⟨hp.pos, h⟩, hp⟩
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨⟨hp.one_lt, h⟩, hp⟩
lemma abs_sum_inv_primes_sub_le: ∃ E: ℝ, 0 ≤ E ∧ ∀ y: ℝ, 2 ≤ y →
    |∑ p ∈ primesIoc 1 y, (1 : ℝ) / p - Real.log (Real.log y)| ≤ E := by
  obtain ⟨C, hC⟩ := Mertens.sum_prime_div_eq_log_log
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  rw [sum_primesIoc_one_eq]
  exact (hC y hy).trans (le_max_left _ _)
lemma prod_one_sub_inv_primes_le: ∃ C: ℝ, 0 < C ∧ ∀ y: ℝ, 2 ≤ y →
    ∏ p ∈ primesIoc 1 y, (1 - (1 : ℝ) / p) ≤ C / Real.log y := by
  obtain ⟨E, hE, h⟩ := abs_sum_inv_primes_sub_le
  refine ⟨exp E, exp_pos E, fun y hy => ?_⟩
  have hly : 0 < Real.log y := log_pos (by linarith)
  have hle : ∏ p ∈ primesIoc 1 y, (1 - (1 : ℝ) / p) ≤
      ∏ p ∈ primesIoc 1 y, exp (-((1 : ℝ) / p)) := by
    apply prod_le_prod₀
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_primesIoc.1 hp).1.one_lt.le
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hp1
    · intro p _
      exact one_sub_le_exp_neg _
  rw [← exp_sum, sum_neg_distrib] at hle
  have := (abs_le.1 (h y hy)).1
  calc _ ≤ exp (-∑ p ∈ primesIoc 1 y, (1 : ℝ) / p) := hle
    _ ≤ exp (E - Real.log (Real.log y)) := exp_le_exp.2 (by linarith)
    _ = exp E / Real.log y := by rw [exp_sub, exp_log hly]
lemma sum_inv_primes_block_le: ∃ C₀: ℝ, ∀ (P: Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ w: ℝ,
    1 < w → ∑ p ∈ P.filter (fun p : ℕ => w < p ∧ (p : ℝ) ≤ w ^ 2), (1 : ℝ) / p ≤ C₀ := by
  obtain ⟨E, hE, h⟩ := mertens_second
  refine ⟨Real.log 2 + E / Real.log 2 + 1, fun P hP w hw => ?_⟩
  have hl2 : 0 < Real.log 2 := log_pos (by norm_num)
  have hsub : P.filter (fun p : ℕ => w < p ∧ (p : ℝ) ≤ w ^ 2) ⊆ primesIoc w (w ^ 2) := by
    intro p hp
    obtain ⟨hpP, hlo, hhi⟩ := mem_filter.1 hp
    exact mem_primesIoc.2 ⟨hP p hpP, hlo, hhi⟩
  have hnn : ∀ p ∈ primesIoc w (w ^ 2), 0 ≤ (1 : ℝ) / p := fun p _ => by positivity
  refine (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn p hp).trans ?_
  rcases lt_or_ge w 2 with hw2 | hw2
  ·
    have hsub' : primesIoc w (w ^ 2) ⊆ {2, 3} := by
      intro p hp
      obtain ⟨hp, hlo, hhi⟩ := mem_primesIoc.1 hp
      have h4 : (p : ℝ) < 4 := by nlinarith
      have h4' : p < 4 := by exact_mod_cast h4
      have h2 := hp.two_le
      interval_cases p
      · simp
      · simp
    refine (sum_le_sum_of_subset_of_nonneg hsub' fun p _ _ => by positivity).trans ?_
    rw [sum_pair (by norm_num)]
    have : 0 ≤ E / Real.log 2 := div_nonneg hE hl2.le
    have : (0.6931471803 : ℝ) < Real.log 2 := log_two_gt_d9
    norm_num
    linarith
  · have hw0 : 0 < Real.log w := log_pos hw
    have := h w (w ^ 2) hw2 (by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_assoc, div_self hw0.ne', mul_one] at this
    have hEw : E / Real.log w ≤ E / Real.log 2 :=
      div_le_div_of_nonneg_left hE hl2 (log_le_log (by norm_num) hw2)
    have := (abs_le.1 this).2
    linarith
lemma sum_inv_primes_le_logLog {E: ℝ}
    (hE : ∀ y : ℝ, 2 ≤ y → |∑ p ∈ primesIoc 1 y, (1 : ℝ) / p - Real.log (Real.log y)| ≤ E)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog x + E := by
  have h := (abs_le.1 (hE y hy)).2
  have hly : 0 < Real.log y := log_pos (by linarith)
  have : Real.log (Real.log y) ≤ logLog x :=
    log_le_log hly (log_le_log (by linarith) hyx)
  linarith
lemma mem_slotTuples {x: ℝ} {k: ℕ} {u v: Fin k → ℝ} {Q: Fin k → ℕ} :
    Q ∈ slotTuples x u v ↔
      (∀ i, Q i ≤ ⌊x ^ v i⌋₊ ∧ (Q i).Prime ∧ x ^ u i < Q i) ∧ Function.Injective Q := by
  simp [slotTuples]
lemma slotCount_sub {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ) (B B' : (Fin k → ℕ) → ℝ) (n: ℕ) :
    slotCount x u v (fun Q => B Q - B' Q) n = slotCount x u v B n - slotCount x u v B' n := by
  simp only [slotCount, sum_sub_distrib]
lemma slotMean_sub {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ) (B B' : (Fin k → ℕ) → ℝ) :
    slotMean x u v (fun Q => B Q - B' Q) = slotMean x u v B - slotMean x u v B' := by
  simp only [slotMean, sub_div, sum_sub_distrib]
lemma slotCount_nonneg {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ) {B: (Fin k → ℕ) → ℝ}
    (hB : ∀ Q, 0 ≤ B Q) (n : ℕ) : 0 ≤ slotCount x u v B n :=
  sum_nonneg fun _ _ => hB _
lemma slotMean_nonneg {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ) {B: (Fin k → ℕ) → ℝ}
    (hB : ∀ Q, 0 ≤ B Q) : 0 ≤ slotMean x u v B :=
  sum_nonneg fun _ _ => div_nonneg (hB _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
lemma prod_le_of_mem_slotTuples {x: ℝ} (hx: 0 < x) {k: ℕ} {u v: Fin k → ℝ}
    {Q : Fin k → ℕ} (hQ : Q ∈ slotTuples x u v) : ∏ i, (Q i : ℝ) ≤ x ^ ∑ i, v i := by
  rw [rpow_sum_of_pos hx]
  refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
  exact (Nat.cast_le.2 ((mem_slotTuples.1 hQ).1 i).1).trans (Nat.floor_le (by positivity))
lemma card_slotTuples_le {x: ℝ} (hx: 0 < x) {k: ℕ} (u v: Fin k → ℝ) :
    (#(slotTuples x u v) : ℝ) ≤ x ^ ∑ i, v i := by
  have h1 : #(slotTuples x u v) ≤ ∏ i, #((Iic ⌊x ^ v i⌋₊).filter
      fun q : ℕ => q.Prime ∧ x ^ u i < q) := by
    rw [← Fintype.card_piFinset]
    exact card_filter_le _ _
  have h2 : ∀ i, (#((Iic ⌊x ^ v i⌋₊).filter fun q : ℕ => q.Prime ∧ x ^ u i < q) : ℝ) ≤
      x ^ v i := by
    intro i
    have hsub : (Iic ⌊x ^ v i⌋₊).filter (fun q : ℕ => q.Prime ∧ x ^ u i < q) ⊆
        Icc 1 ⌊x ^ v i⌋₊ := by
      intro q hq
      simp only [mem_filter, mem_Iic] at hq
      exact mem_Icc.2 ⟨hq.2.1.one_lt.le, hq.1⟩
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
  calc (#(slotTuples x u v) : ℝ) ≤ ∏ i, (#((Iic ⌊x ^ v i⌋₊).filter
        fun q : ℕ => q.Prime ∧ x ^ u i < q) : ℝ) := by exact_mod_cast h1
    _ ≤ ∏ i, x ^ v i := prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => h2 i
    _ = x ^ ∑ i, v i := (rpow_sum_of_pos hx _ _).symm
lemma mem_piFinset_of_mem_slotTuples {x: ℝ} (hx: 1 < x) {k: ℕ} {u v: Fin k → ℝ}
    (hv : ∑ i, v i ≤ 1) {Q : Fin k → ℕ} (hQ : Q ∈ slotTuples x u v) :
    Q ∈ Fintype.piFinset fun _ => primesIoc 1 x := by
  rw [Fintype.mem_piFinset]
  intro i
  have hp := ((mem_slotTuples.1 hQ).1 i).2.1
  have hpos : ∀ j, 0 < Q j := fun j => ((mem_slotTuples.1 hQ).1 j).2.1.pos
  have hdvd : Q i ≤ ∏ j, Q j :=
    Nat.le_of_dvd (prod_pos fun j _ => hpos j) (dvd_prod_of_mem _ (mem_univ i))
  have hprod := prod_le_of_mem_slotTuples (by linarith) hQ
  have hle : (Q i : ℝ) ≤ x := by
    calc (Q i : ℝ) ≤ ((∏ j, Q j : ℕ) : ℝ) := by exact_mod_cast hdvd
      _ = ∏ j, (Q j : ℝ) := by push_cast; rfl
      _ ≤ x ^ ∑ j, v j := hprod
      _ ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx.le hv
      _ = x := rpow_one x
  exact mem_primesIoc_one.2 ⟨hp, hle⟩
lemma sum_inv_slotTuples_le {x: ℝ} (hx: 1 < x) {k: ℕ} {u v: Fin k → ℝ}
    (hv : ∑ i, v i ≤ 1) :
    ∑ Q ∈ slotTuples x u v, 1 / ∏ i, (Q i : ℝ) ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ k := by
  have hsub : slotTuples x u v ⊆ Fintype.piFinset fun _ => primesIoc 1 x :=
    fun Q hQ => mem_piFinset_of_mem_slotTuples hx hv hQ
  calc ∑ Q ∈ slotTuples x u v, 1 / ∏ i, (Q i : ℝ)
      ≤ ∑ Q ∈ Fintype.piFinset (fun _ : Fin k => primesIoc 1 x), 1 / ∏ i, (Q i : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ Q ∈ Fintype.piFinset (fun _ : Fin k => primesIoc 1 x), ∏ i, (1 : ℝ) / Q i := by
        simp only [one_div, prod_inv_distrib]
    _ = ∏ _i : Fin k, ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p :=
        (prod_univ_sum (fun _ : Fin k => primesIoc 1 x) fun _ (p : ℕ) => (1 : ℝ) / p).symm
    _ = (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ k := by
        rw [prod_const, card_univ, Fintype.card_fin]
lemma card_primeFactors_gt_le {x ε: ℝ} (hx: 1 < x) (hε: 0 < ε) {n: ℕ} (hn: 0 < n)
    (hnx : (n : ℝ) ≤ x ^ 2) :
    (#(n.primeFactors.filter fun p : ℕ => x ^ ε < (p : ℝ)) : ℝ) ≤ 2 / ε := by
  set P := n.primeFactors.filter fun p : ℕ => x ^ ε < (p : ℝ)
  have hdvd : ∏ p ∈ P, p ∣ n :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have hle : (∏ p ∈ P, (p : ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn hdvd
  have hlo : (x ^ ε) ^ #P ≤ ∏ p ∈ P, (p : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun p hp => (mem_filter.1 hp).2.le
  have h : x ^ (ε * #P) ≤ x ^ (2 : ℝ) := by
    rw [rpow_mul (by linarith), rpow_natCast, rpow_two]
    linarith
  have := (rpow_le_rpow_left_iff hx).1 h
  rw [le_div_iff₀ hε]
  linarith
lemma abs_slotCount_le {x ε: ℝ} (hx: 1 < x) (hε: 0 < ε) {k: ℕ} {u v: Fin (k + 1) → ℝ}
    (hu : ∀ i, ε ≤ u i) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, |B Q| ≤ 1) {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≤ x ^ 2) : |slotCount x u v B n| ≤ (2 / ε) ^ (k + 1) := by
  set P := n.primeFactors.filter fun p : ℕ => x ^ ε < (p : ℝ)
  have hsub : (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n) ⊆
      Fintype.piFinset fun _ => P := by
    intro Q hQ
    obtain ⟨hQ, hdvd⟩ := mem_filter.1 hQ
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨-, hp, hlt⟩ := (mem_slotTuples.1 hQ).1 i
    refine mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, (dvd_prod_of_mem _ (mem_univ i)).trans hdvd,
      hn.ne'⟩, lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hx.le (hu i)) hlt⟩
  calc |slotCount x u v B n|
      ≤ ∑ Q ∈ (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n), |B (Fin.init Q)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q ∈ (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ n), (1 : ℝ) :=
        sum_le_sum fun _ _ => hB _
    _ ≤ #(Fintype.piFinset fun _ : Fin (k + 1) => P) := by
        rw [sum_const, nsmul_one]
        exact_mod_cast card_le_card hsub
    _ = (#P : ℝ) ^ (k + 1) := by rw [Fintype.card_piFinset]; simp
    _ ≤ (2 / ε) ^ (k + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (card_primeFactors_gt_le hx hε hn hnx) _
end Sieve
end Erdos408
end

section
namespace Erdos408
open Finset
namespace Sieve
noncomputable section
def Rough (z: ℝ) (n: ℕ): Prop :=
  ∀ p ∈ primesIcc 2 z, ¬ p ∣ n
instance (z : ℝ) : DecidablePred (Rough z) := fun n => by
  unfold Rough
  infer_instance
def tuplesWithProd (A: Finset ℕ) (j n: ℕ): Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j => A).filter fun p => ∏ i, p i = n
lemma mem_primesIcc_two {z: ℝ} {p: ℕ}: p ∈ primesIcc 2 z ↔ p.Prime ∧ (p: ℝ) ≤ z := by
  simp only [primesIcc, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 h⟩
  · rintro ⟨hp, h⟩
    refine ⟨⟨?_, (Nat.le_floor_iff' hp.ne_zero).2 h⟩, hp⟩
    rw [Nat.ceil_le]
    exact_mod_cast hp.two_le
lemma rough_iff {z: ℝ} {n: ℕ}: Rough z n ↔ ∀ p, p.Prime → p ∣ n → z < p := by
  simp only [Rough, mem_primesIcc_two]
  constructor
  · intro h p hp hpn
    by_contra hle
    exact h p ⟨hp, not_lt.1 hle⟩ hpn
  · rintro h p ⟨hp, hle⟩ hpn
    exact absurd (h p hp hpn) (not_lt.2 hle)
lemma Rough.of_dvd {z: ℝ} {n m: ℕ} (hn: Rough z n) (hm: m ∣ n): Rough z m :=
  fun p hp hpm => hn p hp (hpm.trans hm)
lemma Rough.lt {z: ℝ} {b: ℕ} (hb: Rough z b) (h2: 2 ≤ b): z < b := by
  have hp := Nat.minFac_prime (show b ≠ 1 by omega)
  have := rough_iff.1 hb _ hp (Nat.minFac_dvd b)
  have hle : (b.minFac : ℝ) ≤ b := by exact_mod_cast Nat.minFac_le (by omega)
  linarith
lemma dvd_prod_primes_iff' {S: Finset ℕ} (hS: ∀ p ∈ S, p.Prime) {p: ℕ} (hp: p.Prime) :
    p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).1 hpq]
  · exact fun h => ⟨p, h, dvd_rfl⟩
lemma card_tuplesWithProd_le {A: Finset ℕ} (hA: ∀ p ∈ A, p.Prime) (j n: ℕ) :
    #(tuplesWithProd A j n) ≤ j.factorial ∧
      ((tuplesWithProd A j n).Nonempty → n.primeFactorsList.length = j) := by
  have hperm : ∀ p ∈ tuplesWithProd A j n, (List.ofFn p).Perm n.primeFactorsList := by
    intro p hp
    obtain ⟨hpA, hprod⟩ := mem_filter.1 hp
    refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn, hprod]) fun q hq => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    exact hA _ (Fintype.mem_piFinset.1 hpA i)
  constructor
  · rcases (tuplesWithProd A j n).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
    · rw [h, card_empty]
      exact Nat.zero_le _
    have hlen : n.primeFactorsList.length = j := by
      rw [← (hperm p₀ hp₀).length_eq, List.length_ofFn]
    calc #(tuplesWithProd A j n) ≤ #(n.primeFactorsList.permutations.toFinset) := by
          refine card_le_card_of_injOn List.ofFn (fun p hp => ?_) fun p _ q _ h =>
            List.ofFn_injective h
          rw [mem_coe, List.mem_toFinset]
          exact List.mem_permutations.2 (hperm p hp)
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = j.factorial := by rw [List.length_permutations, hlen]
  · rintro ⟨p, hp⟩
    rw [← (hperm p hp).length_eq, List.length_ofFn]
lemma card_tuplesWithProd_of_squarefree {A: Finset ℕ} (hA: ∀ p ∈ A, p.Prime) {n: ℕ}
    (hn : Squarefree n) (hnA : n.primeFactors ⊆ A) :
    #(tuplesWithProd A #n.primeFactors n) = (#n.primeFactors).factorial := by
  refine le_antisymm (card_tuplesWithProd_le hA _ _).1 ?_
  set F := n.primeFactors
  let e : Fin #F ≃ F := F.equivFin.symm
  let t : Equiv.Perm (Fin #F) → Fin #F → ℕ := fun σ i => e (σ i)
  have ht : ∀ σ, t σ ∈ tuplesWithProd A #F n := by
    intro σ
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => hnA (e (σ i)).2, ?_⟩
    calc ∏ i, t σ i = ∏ i, ((e (σ i) : F) : ℕ) := rfl
      _ = ∏ i, ((e i : F) : ℕ) := Equiv.prod_comp σ fun i => ((e i : F) : ℕ)
      _ = ∏ q : F, (q : ℕ) := Equiv.prod_comp e fun q : F => (q : ℕ)
      _ = ∏ q ∈ F, q := prod_coe_sort F fun q => q
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  have hinj : Function.Injective t := by
    intro σ τ h
    ext i
    have := congrFun h i
    simp only [t] at this
    exact congrArg Fin.val (e.injective (Subtype.ext this))
  calc (#F).factorial = Fintype.card (Equiv.Perm (Fin #F)) := by
        rw [Fintype.card_perm, Fintype.card_fin]
    _ = #(univ.image t) := (card_image_of_injective _ hinj).symm
    _ ≤ #(tuplesWithProd A #F n) :=
        card_le_card fun p hp => by
          obtain ⟨σ, -, rfl⟩ := mem_image.1 hp
          exact ht σ
lemma length_primeFactorsList_of_squarefree {n: ℕ} (hn: Squarefree n) :
    n.primeFactorsList.length = #n.primeFactors := by
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hn.nodup_primeFactorsList]
def compositeWeight (A: Finset ℕ) (J n: ℕ): ℝ :=
  ∑ j ∈ Icc 2 J, ((j.factorial : ℝ))⁻¹ * #(tuplesWithProd A j n)
lemma compositeWeight_eq {A: Finset ℕ} (hA: ∀ p ∈ A, p.Prime) (J n: ℕ) :
    compositeWeight A J n = if n.primeFactorsList.length ∈ Icc 2 J then
      ((n.primeFactorsList.length.factorial : ℝ))⁻¹ *
        #(tuplesWithProd A n.primeFactorsList.length n) else 0 := by
  rw [compositeWeight]
  split_ifs with h
  · refine sum_eq_single_of_mem _ h fun j _ hj => ?_
    have : #(tuplesWithProd A j n) = 0 := by
      by_contra hne
      exact hj ((card_tuplesWithProd_le hA j n).2 (card_pos.1 (Nat.pos_of_ne_zero hne))).symm
    rw [this, Nat.cast_zero, mul_zero]
  · refine sum_eq_zero fun j hj => ?_
    have : #(tuplesWithProd A j n) = 0 := by
      by_contra hne
      have := (card_tuplesWithProd_le hA j n).2 (card_pos.1 (Nat.pos_of_ne_zero hne))
      exact h (this ▸ hj)
    rw [this, Nat.cast_zero, mul_zero]
lemma compositeWeight_mem {A: Finset ℕ} (hA: ∀ p ∈ A, p.Prime) (J n: ℕ) :
    0 ≤ compositeWeight A J n ∧ compositeWeight A J n ≤ 1 := by
  rw [compositeWeight_eq hA]
  split_ifs
  · set j := n.primeFactorsList.length
    have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hle : (#(tuplesWithProd A j n) : ℝ) ≤ j.factorial := by
      exact_mod_cast (card_tuplesWithProd_le hA j n).1
    refine ⟨by positivity, ?_⟩
    rw [inv_mul_le_iff₀ hj, mul_one]
    exact hle
  · exact ⟨le_rfl, zero_le_one⟩
lemma compositeWeight_prime {A: Finset ℕ} (hA: ∀ p ∈ A, p.Prime) (J: ℕ) {p: ℕ}
    (hp : p.Prime) : compositeWeight A J p = 0 := by
  rw [compositeWeight_eq hA, Nat.primeFactorsList_prime hp, ite_eq_right (by simp)]
lemma compositeWeight_squarefree {A: Finset ℕ} (hA: ∀ p ∈ A, p.Prime) {J n: ℕ}
    (hn : Squarefree n) (hnA : n.primeFactors ⊆ A) (h2 : 2 ≤ #n.primeFactors)
    (hJ : #n.primeFactors ≤ J) : compositeWeight A J n = 1 := by
  rw [compositeWeight_eq hA, length_primeFactorsList_of_squarefree hn,
    ite_eq_left (mem_Icc.2 ⟨h2, hJ⟩), card_tuplesWithProd_of_squarefree hA hn hnA]
  have : ((#n.primeFactors).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  exact inv_mul_cancel₀ this
lemma sum_piFinset_ite_eq {j: ℕ} (A: Finset ℕ) (z: ℝ) (F: (Fin j → ℕ) → ℝ) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin j => A), (if ∀ i, z < (p i : ℝ) then F p else 0) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin j => A.filter fun q : ℕ => z < (q : ℝ)), F p := by
  rw [← sum_filter]
  congr 1
  ext p
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩ i
    exact ⟨h1 i, h2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
lemma sum_piFinset_eq_sum_tuplesWithProd {j: ℕ} (A: Finset ℕ) (hA: ∀ p ∈ A, p.Prime)
    (N : ℕ) (G : ℕ → ℝ) (hG : ∀ n, N < n → G n = 0) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin j => A), G (∏ i, p i) =
      ∑ n ∈ Icc 1 N, #(tuplesWithProd A j n) * G n := by
  rw [Finset.sum_comp]
  simp only [nsmul_eq_mul]
  have hpos : ∀ p ∈ Fintype.piFinset (fun _ : Fin j => A), 0 < ∏ i, p i := fun p hp =>
    prod_pos fun i _ => (hA _ (Fintype.mem_piFinset.1 hp i)).pos
  set I := (Fintype.piFinset fun _ : Fin j => A).image fun p => ∏ i, p i
  calc ∑ n ∈ I, (#((Fintype.piFinset fun _ : Fin j => A).filter fun p => ∏ i, p i = n) : ℝ) * G n
      = ∑ n ∈ I ∪ Icc 1 N, (#(tuplesWithProd A j n) : ℝ) * G n := by
        refine sum_subset subset_union_left fun n _ hn => ?_
        have : #(tuplesWithProd A j n) = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpA, hprod⟩ := mem_filter.1 hp
          exact hn (mem_image.2 ⟨p, hpA, hprod⟩)
        change (#(tuplesWithProd A j n) : ℝ) * G n = 0
        rw [this, Nat.cast_zero, zero_mul]
    _ = ∑ n ∈ Icc 1 N, (#(tuplesWithProd A j n) : ℝ) * G n := by
        refine (sum_subset subset_union_right fun n hn hnN => ?_).symm
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ((mem_union.1 hn).resolve_right hnN)
        have h1 := hpos p hp
        have : N < ∏ i, p i := by
          by_contra hle
          exact hnN (mem_Icc.2 ⟨h1, not_lt.1 hle⟩)
        rw [hG _ this, mul_zero]
lemma abs_sum_rough_sub_le {z Y: ℝ} (J: ℕ) (G: ℕ → ℝ) (hG1: G 1 = 0)
    (hGY : ∀ n, ⌊Y⌋₊ < n → G n = 0) :
    |∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (Rough z), G n -
        ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n => Rough z n ∧ n.Prime), G n -
        ∑ j ∈ Icc 2 J, ((j.factorial : ℝ))⁻¹ *
          ∑ p ∈ Fintype.piFinset (fun _ : Fin j => primesIcc z Y),
            (if ∀ i, z < (p i : ℝ) then G (∏ i, p i) else 0)| ≤
      ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n => Rough z n ∧ ¬ (Squarefree n ∧ #n.primeFactors ≤ J)),
        |G n| := by
  set N := ⌊Y⌋₊
  set A := (primesIcc z Y).filter fun q : ℕ => z < (q : ℝ)
  have hA : ∀ p ∈ A, p.Prime := fun p hp => (mem_filter.1 (mem_filter.1 hp).1).2
  have hcomp : ∑ j ∈ Icc 2 J, ((j.factorial : ℝ))⁻¹ *
      ∑ p ∈ Fintype.piFinset (fun _ : Fin j => primesIcc z Y),
        (if ∀ i, z < (p i : ℝ) then G (∏ i, p i) else 0) =
      ∑ n ∈ Icc 1 N, compositeWeight A J n * G n := by
    have hj : ∀ j : ℕ, ∑ p ∈ Fintype.piFinset (fun _ : Fin j => primesIcc z Y),
        (if ∀ i, z < (p i : ℝ) then G (∏ i, p i) else 0) =
        ∑ n ∈ Icc 1 N, #(tuplesWithProd A j n) * G n := by
      intro j
      rw [sum_piFinset_ite_eq]
      exact sum_piFinset_eq_sum_tuplesWithProd A hA N G hGY
    simp only [hj, compositeWeight, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun j _ => by ring
  have hrough : ∀ n, compositeWeight A J n ≠ 0 → Rough z n := by
    intro n hn
    rw [compositeWeight] at hn
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hn
    have hne : (tuplesWithProd A j n).Nonempty := by
      rw [← card_pos]
      by_contra h
      simp [Nat.eq_zero_of_not_pos h] at hj
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hpA, rfl⟩ := mem_filter.1 hp
    rw [rough_iff]
    intro q hq hqd
    obtain ⟨i, -, hqi⟩ := (hq.prime.dvd_finsetProd_iff _).1 hqd
    have hpi := Fintype.mem_piFinset.1 hpA i
    rw [(Nat.prime_dvd_prime_iff_eq hq (hA _ hpi)).1 hqi]
    exact (mem_filter.1 hpi).2
  have hcomp' : ∑ n ∈ Icc 1 N, compositeWeight A J n * G n =
      ∑ n ∈ (Icc 1 N).filter (Rough z), compositeWeight A J n * G n := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · by_cases hw : compositeWeight A J n = 0
      · rw [hw, zero_mul]
      · exact absurd (hrough n hw) h
  have hsplit : ∑ n ∈ (Icc 1 N).filter (fun n => Rough z n ∧ n.Prime), G n =
      ∑ n ∈ (Icc 1 N).filter (Rough z), (if n.Prime then G n else 0) := by
    rw [sum_filter, sum_filter]
    exact sum_congr rfl fun n _ => by split_ifs <;> simp_all
  rw [hcomp, hcomp', hsplit, ← sum_sub_distrib, ← sum_sub_distrib]
  set R := (Icc 1 N).filter (Rough z)
  have hterm : ∀ n ∈ R, |G n - (if n.Prime then G n else 0) - compositeWeight A J n * G n| ≤
      if ¬ (Squarefree n ∧ #n.primeFactors ≤ J) then |G n| else 0 := by
    intro n hn
    obtain ⟨hnN, hnz⟩ := mem_filter.1 hn
    have hw := compositeWeight_mem hA J n
    by_cases hp : n.Prime
    · rw [ite_eq_left hp, compositeWeight_prime hA J hp]
      simp only [sub_self, zero_mul, abs_zero]
      split_ifs <;> simp
    rw [ite_eq_right hp, sub_zero]
    have h1 : |G n - compositeWeight A J n * G n| ≤ |G n| := by
      rw [show G n - compositeWeight A J n * G n = (1 - compositeWeight A J n) * G n by ring,
        abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    by_cases hbad : Squarefree n ∧ #n.primeFactors ≤ J
    · rw [ite_eq_right (not_not.2 hbad)]
      obtain ⟨hsq, hJ⟩ := hbad
      rcases Nat.lt_or_ge n 2 with hn2 | hn2
      · have : n = 1 := by have := (mem_Icc.1 hnN).1; omega
        rw [this, hG1]
        simp
      have hω : 2 ≤ #n.primeFactors := by
        by_contra hlt
        rw [not_le] at hlt
        have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (by omega)
        have h1 : #n.primeFactors = 1 := by have := card_pos.2 hne; omega
        obtain ⟨q, hq⟩ := card_eq_one.1 h1
        have := Nat.prod_primeFactors_of_squarefree hsq
        rw [hq, prod_singleton] at this
        have hq' : q ∈ n.primeFactors := by rw [hq]; exact mem_singleton_self q
        exact hp (this ▸ Nat.prime_of_mem_primeFactors hq')
      have hnA : n.primeFactors ⊆ A := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqn : q ≤ n := Nat.le_of_mem_primeFactors hq
        have hzq := rough_iff.1 hnz q hqp (Nat.dvd_of_mem_primeFactors hq)
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨Nat.ceil_le.2 hzq.le, ?_⟩, hqp⟩, hzq⟩
        exact hqn.trans (mem_Icc.1 hnN).2
      rw [compositeWeight_squarefree hA hsq hnA hω hJ]
      simp
    · rw [ite_eq_left hbad]
      exact h1
  calc _ ≤ ∑ n ∈ R, |G n - (if n.Prime then G n else 0) - compositeWeight A J n * G n| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ R, if ¬ (Squarefree n ∧ #n.primeFactors ≤ J) then |G n| else 0 :=
        sum_le_sum hterm
    _ = _ := by rw [← sum_filter, filter_filter]
lemma sum_Ioc_inv_sq_le {a: ℕ} (ha: 1 ≤ a): ∀ b: ℕ, a ≤ b →
    ∑ m ∈ Ioc a b, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / a - 1 / b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp [Finset.Ioc_eq_empty_of_le le_rfl]
  | succ b hab ih =>
    rw [sum_Ioc_succ_top hab]
    have hb : (1 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
    have : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / b - 1 / ((b + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
lemma card_filter_dvd_Icc (N d: ℕ): #((Icc 1 N).filter (d ∣ ·)) = N / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div N d]
  congr 1
lemma card_rough_not_squarefree_le {z: ℝ} (hz: 1 ≤ z) (N: ℕ) :
    (#((Icc 1 N).filter fun n => Rough z n ∧ ¬ Squarefree n) : ℝ) ≤ N / ⌊z⌋₊ := by
  have hz1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  set P := (Ioc ⌊z⌋₊ N).filter Nat.Prime
  have hsub : (Icc 1 N).filter (fun n => Rough z n ∧ ¬ Squarefree n) ⊆
      P.biUnion fun p => (Icc 1 N).filter (p * p ∣ ·) := by
    intro n hn
    obtain ⟨hnN, hr, hsq⟩ := mem_filter.1 hn
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    simp only [not_forall, not_not] at hsq
    obtain ⟨p, hp, hpp⟩ := hsq
    have hpn : p ∣ n := (Dvd.intro p rfl).trans hpp
    have hzp := rough_iff.1 hr p hp hpn
    have hpN : p ≤ N := (Nat.le_of_dvd (mem_Icc.1 hnN).1 hpn).trans (mem_Icc.1 hnN).2
    refine mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_Ioc.2 ⟨?_, hpN⟩, hp⟩, mem_filter.2 ⟨hnN, hpp⟩⟩
    exact (Nat.floor_lt (by linarith)).2 hzp
  have h1 := (card_le_card hsub).trans card_biUnion_le
  calc (#((Icc 1 N).filter fun n => Rough z n ∧ ¬ Squarefree n) : ℝ)
      ≤ ∑ p ∈ P, (#((Icc 1 N).filter (p * p ∣ ·)) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 := by
        refine sum_le_sum fun p _ => ?_
        rw [card_filter_dvd_Icc]
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := p * p)
        rw [sq]
        exact_mod_cast this
    _ ≤ ∑ m ∈ Ioc ⌊z⌋₊ N, (N : ℝ) / (m : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = N * ∑ m ∈ Ioc ⌊z⌋₊ N, (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ N * (1 / ⌊z⌋₊) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rcases le_or_gt ⌊z⌋₊ N with h | h
        · have := sum_Ioc_inv_sq_le hz1 N h
          have : (0 : ℝ) ≤ 1 / N := by positivity
          linarith
        · rw [Ioc_eq_empty (by omega), sum_empty]
          positivity
    _ = N / ⌊z⌋₊ := by ring
lemma sum_two_pow_card_primeFactors_le {z Y D: ℝ} (hz: 0 ≤ z) (hzY: z ≤ Y)
    (hup : ∀ Y' : ℝ, z ≤ Y' → Y' ≤ Y → (#((Icc 1 ⌊Y'⌋₊).filter (Rough z)) : ℝ) ≤ D * Y') :
    ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (Rough z), (2 : ℝ) ^ #n.primeFactors ≤
      D * Y * (1 + ∏ p ∈ primesIoc z Y, (1 + 1 / (p : ℝ))) := by
  set R := (Icc 1 ⌊Y⌋₊).filter (Rough z)
  set Q := primesIoc z Y
  have hY0 : 0 ≤ Y := hz.trans hzY
  have hD : 0 ≤ D * Y := by
    have := hup Y hzY le_rfl
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #((Icc 1 ⌊Y⌋₊).filter (Rough z)))]
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => (mem_primesIoc.1 hp).1
  have hpfQ : ∀ n ∈ R, n.primeFactors ⊆ Q := by
    intro n hn q hq
    obtain ⟨hnY, hr⟩ := mem_filter.1 hn
    have hqp := Nat.prime_of_mem_primeFactors hq
    refine mem_primesIoc.2 ⟨hqp, rough_iff.1 hr q hqp (Nat.dvd_of_mem_primeFactors hq), ?_⟩
    have hqY : q ≤ ⌊Y⌋₊ := (Nat.le_of_mem_primeFactors hq).trans (mem_Icc.1 hnY).2
    have : (q : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hqY
    exact this.trans (Nat.floor_le hY0)
  have h2 : ∀ n ∈ R, (2 : ℝ) ^ #n.primeFactors =
      ∑ S ∈ Q.powerset, if S ⊆ n.primeFactors then (1 : ℝ) else 0 := by
    intro n hn
    rw [sum_boole, show (2 : ℝ) ^ #n.primeFactors = ((2 ^ #n.primeFactors : ℕ) : ℝ) by
      push_cast; ring, ← card_powerset]
    congr 2
    ext S
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (hpfQ n hn), h⟩, fun h => h.2⟩
  rw [sum_congr rfl h2, sum_comm]
  simp only [← sum_filter, sum_const, nsmul_one]
  have hS : ∀ S ∈ Q.powerset, (#(R.filter fun n => S ⊆ n.primeFactors) : ℝ) ≤
      D * Y * (1 / ∏ p ∈ S, (p : ℝ)) +
        (if Y < z * ∏ p ∈ S, (p : ℝ) ∧ ∏ p ∈ S, (p : ℝ) ≤ Y then 1 else 0) := by
    intro S hSQ
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => hQ p (mem_powerset.1 hSQ hp)
    set d := ∏ p ∈ S, p
    have hd : 0 < d := prod_pos fun p hp => (hSp p hp).pos
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hdc : ((d : ℕ) : ℝ) = ∏ p ∈ S, (p : ℝ) := by push_cast [d]; rfl
    rw [← hdc]
    have hinj : #(R.filter fun n => S ⊆ n.primeFactors) ≤
        #((Icc 1 ⌊Y / d⌋₊).filter (Rough z)) := by
      refine card_le_card_of_injOn (fun n => n / d) (fun n hn => ?_) fun n₁ hn₁ n₂ hn₂ h => ?_
      · obtain ⟨hnR, hSn⟩ := mem_filter.1 hn
        obtain ⟨hnY, hr⟩ := mem_filter.1 hnR
        have hdn : d ∣ n := prod_primes_dvd n (fun p hp => (hSp p hp).prime)
          fun p hp => Nat.dvd_of_mem_primeFactors (hSn hp)
        obtain ⟨b, rfl⟩ := hdn
        have hb : (d * b) / d = b := Nat.mul_div_cancel_left b hd
        simp only [mem_coe, hb]
        have hb0 : 0 < b := by
          rcases Nat.eq_zero_or_pos b with h | h
          · simp [h] at hnY
          · exact h
        refine mem_filter.2 ⟨mem_Icc.2 ⟨hb0, Nat.le_floor ?_⟩, hr.of_dvd (Dvd.intro_left d rfl)⟩
        rw [le_div_iff₀ hd']
        have : ((d * b : ℕ) : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast (mem_Icc.1 hnY).2
        have := this.trans (Nat.floor_le hY0)
        push_cast at this
        linarith
      · have hdvd : ∀ n ∈ R.filter (fun n => S ⊆ n.primeFactors), d ∣ n := fun n hn =>
          prod_primes_dvd n (fun p hp => (hSp p hp).prime)
            fun p hp => Nat.dvd_of_mem_primeFactors ((mem_filter.1 hn).2 hp)
        have h₁ := Nat.div_mul_cancel (hdvd n₁ hn₁)
        have h₂ := Nat.div_mul_cancel (hdvd n₂ hn₂)
        simp only at h
        rw [← h₁, ← h₂, h]
    refine (Nat.cast_le.2 hinj).trans ?_
    split_ifs with hcase
    ·
      have hle : #((Icc 1 ⌊Y / d⌋₊).filter (Rough z)) ≤ 1 := by
        refine card_le_one.2 fun b₁ hb₁ b₂ hb₂ => ?_
        have key : ∀ b ∈ (Icc 1 ⌊Y / d⌋₊).filter (Rough z), b = 1 := by
          intro b hb
          obtain ⟨hbY, hbr⟩ := mem_filter.1 hb
          by_contra hb1
          have h2 : 2 ≤ b := by have := (mem_Icc.1 hbY).1; omega
          have h3 := hbr.lt h2
          have h4 : (b : ℝ) ≤ Y / d := by
            have := (Nat.le_floor_iff (div_nonneg hY0 hd'.le)).1 (mem_Icc.1 hbY).2
            exact this
          have h5 : Y / d < z := by
            rw [div_lt_iff₀ hd']
            linarith [hcase.1]
          linarith
        rw [key b₁ hb₁, key b₂ hb₂]
      have : 0 ≤ D * Y * (1 / (d : ℝ)) := mul_nonneg hD (by positivity)
      have : (#((Icc 1 ⌊Y / d⌋₊).filter (Rough z)) : ℝ) ≤ 1 := by exact_mod_cast hle
      linarith
    · rcases le_or_gt (z : ℝ) (Y / d) with hzd | hzd
      · have := hup (Y / d) hzd (div_le_self hY0 (by exact_mod_cast hd))
        rw [mul_one_div] at *
        have : D * (Y / d) = D * Y / d := by ring
        linarith
      ·
        have hYd : Y < d := by
          by_contra h
          rw [not_lt] at h
          exact hcase ⟨by rw [div_lt_iff₀ hd'] at hzd; linarith, h⟩
        have : ⌊Y / d⌋₊ = 0 := Nat.floor_eq_zero.2 ((div_lt_one hd').2 hYd)
        rw [this]
        simp only [zero_lt_one, Icc_eq_empty_of_lt, filter_empty, card_empty,
          Nat.cast_zero, add_zero]
        exact mul_nonneg hD (by positivity)
  refine (sum_le_sum hS).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have hprod : ∑ S ∈ Q.powerset, 1 / ∏ p ∈ S, (p : ℝ) = ∏ p ∈ Q, (1 + 1 / (p : ℝ)) := by
    rw [show ∏ p ∈ Q, (1 + 1 / (p : ℝ)) = ∏ p ∈ Q, (1 / (p : ℝ) + 1) from
      prod_congr rfl fun p _ => add_comm _ _, prod_add]
    refine sum_congr rfl fun S _ => ?_
    simp
  have hbd : ∑ S ∈ Q.powerset,
      (if Y < z * ∏ p ∈ S, (p : ℝ) ∧ ∏ p ∈ S, (p : ℝ) ≤ Y then (1 : ℝ) else 0) ≤ D * Y := by
    rw [sum_boole]
    refine le_trans ?_ (hup Y hzY le_rfl)
    refine Nat.cast_le.2 (card_le_card_of_injOn (fun S => ∏ p ∈ S, p) (fun S hS => ?_)
      fun S₁ hS₁ S₂ hS₂ h => ?_)
    · obtain ⟨hSQ, -, hSY⟩ := mem_filter.1 hS
      have hSp : ∀ p ∈ S, p.Prime := fun p hp => hQ p (mem_powerset.1 hSQ hp)
      refine mem_filter.2 ⟨mem_Icc.2 ⟨prod_pos fun p hp => (hSp p hp).pos, Nat.le_floor ?_⟩, ?_⟩
      · push_cast
        exact hSY
      · rw [rough_iff]
        intro q hq hqd
        rw [dvd_prod_primes_iff' hSp hq] at hqd
        exact (mem_primesIoc.1 (mem_powerset.1 hSQ hqd)).2.1
    · have hS₁p : ∀ p ∈ S₁, p.Prime := fun p hp =>
        hQ p (mem_powerset.1 (mem_filter.1 hS₁).1 hp)
      have hS₂p : ∀ p ∈ S₂, p.Prime := fun p hp =>
        hQ p (mem_powerset.1 (mem_filter.1 hS₂).1 hp)
      rw [← Nat.primeFactors_prod hS₁p, ← Nat.primeFactors_prod hS₂p]
      exact congrArg Nat.primeFactors h
  rw [hprod]
  nlinarith
lemma primesIcc_two_eq (w: ℝ): primesIcc 2 w = primesIoc 1 w := by
  ext p
  rw [mem_primesIcc_two, mem_primesIoc_one]
lemma sum_powerset_prod_le {P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime) (Y: ℝ) (F: ℕ → ℝ)
    (hF : ∀ r, 0 ≤ F r) :
    ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Y), F (∏ p ∈ D, p) ≤
      ∑ r ∈ Icc 1 ⌊Y⌋₊, F r := by
  have hinj : Set.InjOn (fun D : Finset ℕ => ∏ p ∈ D, p)
      (P.powerset.filter fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Y) := by
    intro D₁ h₁ D₂ h₂ h
    have hD₁ : ∀ p ∈ D₁, p.Prime := fun p hp =>
      hP p (mem_powerset.1 (mem_filter.1 h₁).1 hp)
    have hD₂ : ∀ p ∈ D₂, p.Prime := fun p hp =>
      hP p (mem_powerset.1 (mem_filter.1 h₂).1 hp)
    rw [← Nat.primeFactors_prod hD₁, ← Nat.primeFactors_prod hD₂]
    exact congrArg Nat.primeFactors h
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => hF r
  obtain ⟨D, hD, rfl⟩ := mem_image.1 hr
  obtain ⟨hDP, hDY⟩ := mem_filter.1 hD
  exact mem_Icc.2 ⟨prod_pos fun p hp => (hP p (mem_powerset.1 hDP hp)).pos, Nat.le_floor hDY⟩
lemma card_powerset_prod_le {P: Finset ℕ} (hP: ∀ p ∈ P, p.Prime) {Y: ℝ} (hY: 0 ≤ Y) :
    (#(P.powerset.filter fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Y) : ℝ) ≤ Y := by
  have := sum_powerset_prod_le hP Y (fun _ => (1 : ℝ)) fun _ => zero_le_one
  simp only [sum_const, nsmul_one, Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this.trans (Nat.floor_le hY)
lemma abs_card_multiples_sub_le {Y: ℝ} (hY: 0 ≤ Y) {d: ℕ} (hd: 0 < d) :
    |((⌊Y⌋₊ / d : ℕ) : ℝ) - Y / d| ≤ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((⌊Y⌋₊ / d : ℕ) : ℝ) ≤ Y / d :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hY) hd'.le)
  have h2 : (⌊Y⌋₊ : ℝ) < ((⌊Y⌋₊ / d : ℕ) : ℝ) * d + d := by
    exact_mod_cast Nat.lt_div_mul_add (a := ⌊Y⌋₊) hd
  have h3 : Y < ⌊Y⌋₊ + 1 := Nat.lt_floor_add_one Y
  have h4 : Y / d - 2 ≤ ((⌊Y⌋₊ / d : ℕ) : ℝ) := by
    rw [div_sub' hd'.ne', div_le_iff₀ hd']
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  rw [abs_le]
  constructor <;> linarith
lemma card_rough_le (h₃: BlockSieve): ∃ D₀: ℝ, 0 ≤ D₀ ∧ ∀ z Y: ℝ, 2 ^ 20 ≤ z → z ≤ Y →
    (#((Icc 1 ⌊Y⌋₊).filter (Rough z)) : ℝ) ≤ D₀ * Y / Real.log z := by
  obtain ⟨C₀, hC₀⟩ := sum_inv_primes_block_le
  obtain ⟨h₀, KB, hBS⟩ := h₃ (1 / 2) C₀ (by norm_num)
  obtain ⟨CM, hCM, hprod⟩ := prod_one_sub_inv_primes_le
  refine ⟨|KB| * (20 * CM + 4), by positivity, fun z Y hz hzY => ?_⟩
  have hz0 : 0 < z := by linarith
  have hY0 : 0 < Y := by linarith
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlzY : Real.log z ≤ Real.log Y := Real.log_le_log hz0 hzY
  set v := Y ^ (1 / 20 : ℝ)
  set w := min z v
  have hv : z ^ (1 / 20 : ℝ) ≤ v := Real.rpow_le_rpow hz0.le hzY (by norm_num)
  have hz20 : (2 : ℝ) ≤ z ^ (1 / 20 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ z ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hz)
          (by norm_num)
  have hw2 : 2 ≤ w := le_min (by linarith [show (2 : ℝ) ≤ 2 ^ 20 by norm_num]) (hz20.trans hv)
  have hlv : Real.log v = Real.log Y / 20 := by
    rw [Real.log_rpow hY0]
    ring
  have hlw : Real.log z / 20 ≤ Real.log w := by
    rcases le_total z v with h | h
    · rw [show w = z from min_eq_left h]
      linarith
    · rw [show w = v from min_eq_right h, hlv]
      linarith
  have hlw0 : 0 < Real.log w := by linarith
  have hw10 : w ^ 10 ≤ Y ^ (1 / 2 : ℝ) := by
    calc w ^ 10 ≤ v ^ 10 := pow_le_pow_left₀ (by linarith) (min_le_right _ _) 10
      _ = Y ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
          norm_num
  have hsqrt : Y ^ (1 / 2 : ℝ) * Real.log z ≤ 2 * Y := by
    have h1 := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
      rw [← Real.rpow_add hY0]
      norm_num
    have h3 : 0 ≤ Y ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  set P := primesIcc 2 w
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_primesIcc_two.1 hp).1
  have hBS' := hBS (Icc 1 ⌊Y⌋₊) (fun _ => (1 : ℝ)) P w Y (fun p b => p ∣ b)
    (fun p => 1 / (p : ℝ)) (fun _ _ => zero_le_one) (by linarith)
    (fun p hp => mem_primesIcc_two.1 hp)
    hY0.le (fun p hp => by
      have := (hPp p hp).two_le
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast this
      constructor
      · positivity
      · rw [div_le_iff₀ (by linarith)]
        linarith)
    (hC₀ P hPp)
  simp only at hBS'
  have hup := hBS'.2
  have hsift : (#((Icc 1 ⌊Y⌋₊).filter (Rough z)) : ℝ) ≤
      ∑ i ∈ (Icc 1 ⌊Y⌋₊).filter (fun b => ∀ p ∈ P, ¬ p ∣ b), (1 : ℝ) := by
    rw [sum_const, nsmul_one]
    refine Nat.cast_le.2 (card_le_card fun b hb => ?_)
    obtain ⟨hbY, hbr⟩ := mem_filter.1 hb
    refine mem_filter.2 ⟨hbY, fun p hp => hbr p ?_⟩
    obtain ⟨hpp, hpw⟩ := mem_primesIcc_two.1 hp
    exact mem_primesIcc_two.2 ⟨hpp, hpw.trans (min_le_left _ _)⟩
  have hmain : Y * ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ Y * (20 * CM / Real.log z) := by
    refine mul_le_mul_of_nonneg_left ?_ hY0.le
    rw [show P = primesIoc 1 w from primesIcc_two_eq w]
    refine (hprod w hw2).trans ?_
    rw [div_le_div_iff₀ hlw0 hlz]
    nlinarith
  have hmain0 : 0 ≤ Y * ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    refine mul_nonneg hY0.le (prod_nonneg fun p hp => ?_)
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hPp p hp).two_le
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hrem : ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ w ^ 10),
      |∑ i ∈ (Icc 1 ⌊Y⌋₊).filter (fun b => ∀ p ∈ D, p ∣ b), (1 : ℝ) -
        Y * ∏ p ∈ D, 1 / (p : ℝ)| ≤ 2 * w ^ 10 := by
    have hterm : ∀ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ w ^ 10),
        |∑ i ∈ (Icc 1 ⌊Y⌋₊).filter (fun b => ∀ p ∈ D, p ∣ b), (1 : ℝ) -
          Y * ∏ p ∈ D, 1 / (p : ℝ)| ≤ 2 := by
      intro D hD
      have hDp : ∀ p ∈ D, p.Prime := fun p hp => hPp p (mem_powerset.1 (mem_filter.1 hD).1 hp)
      have hd : 0 < ∏ p ∈ D, p := prod_pos fun p hp => (hDp p hp).pos
      have hfilt : (Icc 1 ⌊Y⌋₊).filter (fun b => ∀ p ∈ D, p ∣ b) =
          (Icc 1 ⌊Y⌋₊).filter ((∏ p ∈ D, p) ∣ ·) := by
        refine filter_congr fun b _ => ⟨fun h => prod_primes_dvd b (fun p hp => (hDp p hp).prime)
          h, fun h p hp => (dvd_prod_of_mem _ hp).trans h⟩
      rw [hfilt, sum_const, nsmul_one, card_filter_dvd_Icc]
      have : Y * ∏ p ∈ D, 1 / (p : ℝ) = Y / ((∏ p ∈ D, p : ℕ) : ℝ) := by
        push_cast
        rw [prod_div_distrib, prod_const_one, mul_one_div]
      rw [this]
      exact abs_card_multiples_sub_le hY0.le hd
    calc _ ≤ ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ w ^ 10), (2 : ℝ) :=
          sum_le_sum hterm
      _ ≤ 2 * w ^ 10 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (card_powerset_prod_le hPp (by positivity))
            (by norm_num)
  have hrem0 : 0 ≤ ∑ D ∈ P.powerset.filter (fun D => ((∏ p ∈ D, p : ℕ) : ℝ) ≤ w ^ 10),
      |∑ i ∈ (Icc 1 ⌊Y⌋₊).filter (fun b => ∀ p ∈ D, p ∣ b), (1 : ℝ) -
        Y * ∏ p ∈ D, 1 / (p : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have hKB1 := mul_le_mul_of_nonneg_left hmain (abs_nonneg KB)
  have hKB2 := mul_le_mul_of_nonneg_left hrem (abs_nonneg KB)
  have hKB3 : KB * (Y * ∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ |KB| * (Y * ∏ p ∈ P, (1 - 1 / (p : ℝ))) :=
    mul_le_mul_of_nonneg_right (le_abs_self KB) hmain0
  have hKB4 := mul_le_mul_of_nonneg_right (le_abs_self KB) hrem0
  have hfin : 2 * w ^ 10 ≤ 4 * Y / Real.log z := by
    rw [le_div_iff₀ hlz]
    nlinarith
  have hKB5 := mul_le_mul_of_nonneg_left hfin (abs_nonneg KB)
  calc (#((Icc 1 ⌊Y⌋₊).filter (Rough z)) : ℝ) ≤ _ := hsift
    _ ≤ _ := hup
    _ ≤ |KB| * (Y * (20 * CM / Real.log z)) + |KB| * (4 * Y / Real.log z) := by linarith
    _ = |KB| * (20 * CM + 4) * Y / Real.log z := by ring
end
end Sieve
end Erdos408
end

section
namespace Erdos408
open Finset
namespace Sieve
noncomputable section
def modelWeight (A S: Finset ℕ): ℝ :=
  (∏ p ∈ S, (1 : ℝ) / p) * ∏ p ∈ A \ S, (1 - (1 : ℝ) / p)
def modelMean (A: Finset ℕ) (f: Finset ℕ → ℝ): ℝ :=
  ∑ S ∈ A.powerset, modelWeight A S * f S
def divisorModel (A: Finset ℕ) (H: ℕ → ℝ): ℝ :=
  modelMean A fun S => H (∏ p ∈ S, p)
lemma modelWeight_nonneg {A: Finset ℕ} (hA: ∀ p ∈ A, 0 < p) (S: Finset ℕ) :
    0 ≤ modelWeight A S := by
  refine mul_nonneg (prod_nonneg fun p _ => by positivity) (prod_nonneg fun p hp => ?_)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hA p (mem_sdiff.1 hp).1
  rw [sub_nonneg, div_le_one (by linarith)]
  exact hp1
lemma sum_modelWeight (A: Finset ℕ): ∑ S ∈ A.powerset, modelWeight A S = 1 := by
  have h := prod_add (fun p : ℕ => (1 : ℝ) / p) (fun p => 1 - (1 : ℝ) / p) A
  simp only [add_sub_cancel, prod_const_one] at h
  exact h.symm
lemma modelMean_empty (f: Finset ℕ → ℝ): modelMean ∅ f = f ∅ := by
  simp [modelMean, modelWeight]
lemma modelMean_congr {A: Finset ℕ} {f g: Finset ℕ → ℝ} (h: ∀ S ⊆ A, f S = g S) :
    modelMean A f = modelMean A g :=
  sum_congr rfl fun S hS => by rw [h S (mem_powerset.1 hS)]
lemma modelMean_const (A: Finset ℕ) (c: ℝ): modelMean A (fun _ => c) = c := by
  rw [modelMean, ← sum_mul, sum_modelWeight, one_mul]
lemma modelMean_add (A: Finset ℕ) (f g: Finset ℕ → ℝ) :
    modelMean A (fun S => f S + g S) = modelMean A f + modelMean A g := by
  simp only [modelMean, mul_add, sum_add_distrib]
lemma modelMean_mul_left (A: Finset ℕ) (c: ℝ) (f: Finset ℕ → ℝ) :
    modelMean A (fun S => c * f S) = c * modelMean A f := by
  simp only [modelMean, mul_sum]
  exact sum_congr rfl fun S _ => by ring
lemma modelMean_sub (A: Finset ℕ) (f g: Finset ℕ → ℝ) :
    modelMean A (fun S => f S - g S) = modelMean A f - modelMean A g := by
  simp only [modelMean, mul_sub, sum_sub_distrib]
lemma modelMean_sum {ι: Type*} (A: Finset ℕ) (I: Finset ι) (f: ι → Finset ℕ → ℝ) :
    modelMean A (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, modelMean A (f i) := by
  simp only [modelMean, mul_sum]
  exact sum_comm
lemma modelMean_mono {A: Finset ℕ} (hA: ∀ p ∈ A, 0 < p) {f g: Finset ℕ → ℝ}
    (h : ∀ S ⊆ A, f S ≤ g S) : modelMean A f ≤ modelMean A g :=
  sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.1 hS))
    (modelWeight_nonneg hA S)
lemma modelMean_nonneg {A: Finset ℕ} (hA: ∀ p ∈ A, 0 < p) {f: Finset ℕ → ℝ}
    (h : ∀ S ⊆ A, 0 ≤ f S) : 0 ≤ modelMean A f := by
  have := modelMean_mono hA (f := fun _ => 0) h
  rwa [modelMean_const] at this
lemma modelMean_le_one {A: Finset ℕ} (hA: ∀ p ∈ A, 0 < p) {f: Finset ℕ → ℝ}
    (h : ∀ S ⊆ A, f S ≤ 1) : modelMean A f ≤ 1 := by
  have := modelMean_mono hA (g := fun _ => 1) h
  rwa [modelMean_const] at this
lemma modelMean_insert {A: Finset ℕ} {b: ℕ} (hb: b ∉ A) (f: Finset ℕ → ℝ) :
    modelMean (insert b A) f =
      (1 - (1 : ℝ) / b) * modelMean A f + (1 : ℝ) / b * modelMean A fun T => f (insert b T) := by
  rw [modelMean, sum_powerset_insert hb, modelMean, modelMean, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun T hT => ?_
    have hbT : b ∉ T := fun h => hb (mem_powerset.1 hT h)
    have : insert b A \ T = insert b (A \ T) := by
      rw [insert_sdiff_of_notMem _ hbT]
    rw [modelWeight, modelWeight, this, prod_insert (fun h => hb (mem_sdiff.1 h).1)]
    ring
  · refine sum_congr rfl fun T hT => ?_
    have hbT : b ∉ T := fun h => hb (mem_powerset.1 hT h)
    have : insert b A \ insert b T = A \ T := by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hb]
    rw [modelWeight, modelWeight, this, prod_insert hbT]
    ring
lemma modelMean_union {A B: Finset ℕ} (hAB: Disjoint A B) (f: Finset ℕ → ℝ) :
    modelMean (A ∪ B) f = modelMean A fun S => modelMean B fun T => f (S ∪ T) := by
  induction B using Finset.induction_on generalizing f with
  | empty =>
    simp only [union_empty, modelMean_empty]
  | insert b B hbB ih =>
    have hbA : b ∉ A := fun h => disjoint_left.1 hAB h (mem_insert_self b B)
    have hAB' : Disjoint A B := disjoint_of_subset_right (subset_insert b B) hAB
    have hb : b ∉ A ∪ B := by simp [hbA, hbB]
    rw [union_insert, modelMean_insert hb, ih hAB', ih hAB']
    simp only [modelMean_insert hbB, union_insert]
    rw [modelMean_add, modelMean_mul_left, modelMean_mul_left]
lemma modelMean_eq_of_subset {A U: Finset ℕ} (hUA: U ⊆ A) {f: Finset ℕ → ℝ}
    (hf : ∀ S ⊆ A, f S = f (S ∩ U)) : modelMean A f = modelMean U f := by
  have hA : A = U ∪ (A \ U) := (union_sdiff_of_subset hUA).symm
  rw [hA, modelMean_union disjoint_sdiff]
  refine modelMean_congr fun S hS => ?_
  rw [← modelMean_const (A \ U) (f S)]
  refine modelMean_congr fun T hT => ?_
  have hsub : S ∪ T ⊆ A := union_subset (hS.trans hUA) (hT.trans sdiff_subset)
  rw [hf _ hsub, union_inter_distrib_right, inter_eq_left.2 hS,
    disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hT sdiff_disjoint), union_empty]
lemma modelMean_prod {ι: Type*} [DecidableEq ι] (I: Finset ι) (B: ι → Finset ℕ)
    (hB : (I : Set ι).PairwiseDisjoint B) {A : Finset ℕ} (hA : I.biUnion B ⊆ A)
    (f : ι → Finset ℕ → ℝ) :
    modelMean A (fun S => ∏ i ∈ I, f i (S ∩ B i)) = ∏ i ∈ I, modelMean (B i) (f i) := by
  rw [modelMean_eq_of_subset hA fun S _ => prod_congr rfl fun i hi => by
    rw [inter_assoc, inter_eq_right.2 (subset_biUnion_of_mem B hi)]]
  clear hA
  induction I using Finset.induction_on with
  | empty => simp [modelMean_empty]
  | insert i₀ I hi₀ ih =>
    have hB' : (I : Set ι).PairwiseDisjoint B := hB.subset (by simp)
    have hdisj : Disjoint (B i₀) (I.biUnion B) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hB (by simp) (by simp [hi]) (fun h => hi₀ (h ▸ hi))
    rw [biUnion_insert, modelMean_union hdisj, prod_insert hi₀, ← ih hB', mul_comm,
      ← modelMean_mul_left]
    refine modelMean_congr fun S hS => ?_
    rw [mul_comm, ← modelMean_mul_left]
    refine modelMean_congr fun T hT => ?_
    rw [prod_insert hi₀]
    have hT0 : T ∩ B i₀ = ∅ :=
      disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hT hdisj.symm)
    congr 1
    · rw [union_inter_distrib_right, inter_eq_left.2 hS, hT0, union_empty]
    · refine prod_congr rfl fun i hi => ?_
      have hS0 : S ∩ B i = ∅ := disjoint_iff_inter_eq_empty.1
        (disjoint_of_subset_left hS (hB (by simp) (by simp [hi]) fun h => hi₀ (h ▸ hi)))
      rw [union_inter_distrib_right, hS0, empty_union]
lemma modelMean_pow_card (A: Finset ℕ) (t: ℝ) :
    modelMean A (fun S => t ^ #S) = ∏ p ∈ A, (1 - (1 - t) / p) := by
  have h := prod_add (fun p : ℕ => t * ((1 : ℝ) / p)) (fun p => 1 - (1 : ℝ) / p) A
  rw [modelMean]
  convert h.symm using 1
  · refine sum_congr rfl fun S _ => ?_
    rw [modelWeight, prod_mul_distrib, prod_const]
    ring
  · exact prod_congr rfl fun p _ => by ring
lemma le_modelMean_card_mul_zpow {A: Finset ℕ} (hA: ∀ p ∈ A, 0 < p) {t: ℝ} (ht: 0 ≤ t)
    (ht₁ : t ≤ 1) :
    (∑ p ∈ A, (1 : ℝ) / p) * ∏ p ∈ A, (1 - (1 - t) / p) ≤
      modelMean A (fun S => t ^ ((#S : ℤ) - 1) * #S) := by
  have hfac : ∀ p ∈ A, 0 ≤ 1 - (1 - t) / p ∧ 1 - (1 - t) / p ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hA p hp
    constructor
    · rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    · have : 0 ≤ (1 - t) / p := div_nonneg (by linarith) (by linarith)
      linarith
  have hid : ∀ S ⊆ A, t ^ ((#S : ℤ) - 1) * #S =
      ∑ p ∈ A, if p ∈ S then t ^ #(S.erase p) else 0 := by
    intro S hS
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    · have hc : 1 ≤ #S := card_pos.2 h
      have hz : t ^ ((#S : ℤ) - 1) = t ^ (#S - 1) := by
        rw [← zpow_natCast, Nat.cast_sub hc, Nat.cast_one]
      rw [hz, sum_congr rfl fun p hp => by rw [card_erase_of_mem hp], sum_const, nsmul_eq_mul,
        mul_comm]
  rw [modelMean_congr hid, modelMean_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hpA : p ∉ A.erase p := notMem_erase p A
  have hA' : insert p (A.erase p) = A := insert_erase hp
  conv_rhs => rw [← hA', modelMean_insert hpA]
  have h0 : modelMean (A.erase p) (fun S => if p ∈ S then t ^ #(S.erase p) else 0) = 0 := by
    rw [modelMean_congr (g := fun _ => (0 : ℝ)) fun S hS => ite_eq_right fun h => hpA (hS h)]
    exact modelMean_const _ 0
  have h1 : modelMean (A.erase p) (fun T => if p ∈ insert p T then t ^ #((insert p T).erase p)
      else 0) = modelMean (A.erase p) fun T => t ^ #T := by
    refine modelMean_congr fun T hT => ?_
    rw [ite_eq_left (mem_insert_self p T), erase_insert fun h => hpA (hT h)]
  rw [h0, h1, modelMean_pow_card, mul_zero, zero_add, ← prod_erase_mul _ _ hp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnn : 0 ≤ ∏ x ∈ A.erase p, (1 - (1 - t) / x) :=
    prod_nonneg fun q hq => (hfac q (mem_of_mem_erase hq)).1
  calc (∏ x ∈ A.erase p, (1 - (1 - t) / x)) * (1 - (1 - t) / p)
      ≤ (∏ x ∈ A.erase p, (1 - (1 - t) / x)) * 1 :=
        mul_le_mul_of_nonneg_left (hfac p hp).2 hnn
    _ = ∏ x ∈ A.erase p, (1 - (1 - t) / x) := mul_one _
lemma sum_modelWeight_mem {A: Finset ℕ} {p: ℕ} (hp: p ∈ A) :
    ∑ S ∈ A.powerset with p ∈ S, modelWeight A S = 1 / p := by
  have h : ∑ S ∈ A.powerset with p ∈ S, modelWeight A S =
      modelMean A fun S => if p ∈ S then 1 else 0 := by
    rw [modelMean, sum_filter]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [h, ← insert_erase hp, modelMean_insert (notMem_erase p A)]
  have h0 : modelMean (A.erase p) (fun S => if p ∈ S then (1 : ℝ) else 0) = 0 := by
    rw [modelMean_congr (g := fun _ => (0 : ℝ)) fun S hS =>
      ite_eq_right fun h => notMem_erase p A (hS h)]
    exact modelMean_const _ 0
  rw [h0, modelMean_congr (g := fun _ => (1 : ℝ)) fun T _ => ite_eq_left (mem_insert_self p T),
    modelMean_const]
  ring
lemma modelWeight_sdiff {A R S: Finset ℕ} (hRA: R ⊆ A) (hS: S ⊆ A \ R) :
    modelWeight A S = modelWeight (A \ R) S * ∏ p ∈ R, (1 - (1 : ℝ) / p) := by
  have h : A \ S = ((A \ R) \ S) ∪ R := by
    ext p
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hA, hS'⟩
      by_cases hR : p ∈ R
      · exact Or.inr hR
      · exact Or.inl ⟨⟨hA, hR⟩, hS'⟩
    · rintro (⟨⟨hA, -⟩, hS'⟩ | hR)
      · exact ⟨hA, hS'⟩
      · exact ⟨hRA hR, fun h => (mem_sdiff.1 (hS h)).2 hR⟩
  have hd : Disjoint ((A \ R) \ S) R := disjoint_left.2 fun p hp hR =>
    (mem_sdiff.1 (mem_sdiff.1 hp).1).2 hR
  rw [modelWeight, modelWeight, h, prod_union hd]
  ring
end
end Sieve
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
noncomputable section
def inertBands (K: ℕ) (CN x: ℝ): Finset ℕ :=
  (range K ×ˢ range (inertPerCluster K CN x)).biUnion fun ci =>
    band x (inertExponent K x ci.1 ci.2)
def bandPart (𝔅: Finset ℕ) (n: ℕ): ℕ :=
  ∏ p ∈ 𝔅.filter (· ∣ n), p
lemma mem_band {x a: ℝ} {p: ℕ} :
    p ∈ band x a ↔ p.Prime ∧ ⌈exp (Real.log x ^ a)⌉₊ ≤ p ∧ p ≤ ⌊exp (2 * Real.log x ^ a)⌋₊ := by
  simp only [band, mem_filter, mem_Icc]
  tauto
lemma le_of_mem_band {x a: ℝ} {p: ℕ} (hp: p ∈ band x a) :
    exp (Real.log x ^ a) ≤ p ∧ (p : ℝ) ≤ exp (2 * Real.log x ^ a) := by
  obtain ⟨-, h1, h2⟩ := mem_band.1 hp
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (exp_pos _).le).1 h2⟩
lemma prime_of_mem_band {x a: ℝ} {p: ℕ} (hp: p ∈ band x a): p.Prime :=
  (mem_band.1 hp).1
lemma prime_of_mem_inertBands {K: ℕ} {CN x: ℝ} {p: ℕ} (hp: p ∈ inertBands K CN x) :
    p.Prime := by
  obtain ⟨_, _, hp⟩ := mem_biUnion.1 hp
  exact prime_of_mem_band hp
lemma band_subset_inertBands {K: ℕ} {CN x: ℝ} {c i: ℕ} (hc: c < K)
    (hi : i < inertPerCluster K CN x) : band x (inertExponent K x c i) ⊆ inertBands K CN x := by
  intro p hp
  unfold inertBands
  exact mem_biUnion.2 ⟨(c, i), mem_product.2 ⟨mem_range.2 hc, mem_range.2 hi⟩, hp⟩
lemma harmonicMass_band_mem: ∃ t₀: ℝ, ∀ x a: ℝ, t₀ ≤ Real.log x ^ a →
    1 / 2 ≤ harmonicMass (band x a) ∧ harmonicMass (band x a) ≤ 1 := by
  obtain ⟨E, hE, h⟩ := mertens_second
  have hl2 : 0 < Real.log 2 := log_pos (by norm_num)
  have hl2' : Real.log 2 < 0.6931471808 := log_two_lt_d9
  have hl2'' : 0.6931471803 < Real.log 2 := log_two_gt_d9
  refine ⟨6 * E + 10 * (1 + E) + 4, fun x a ht => ?_⟩
  set t := Real.log x ^ a
  have ht0 : 0 < t := by linarith
  set y := exp t
  have hy : Real.log y = t := log_exp t
  have hz : Real.log (exp (2 * t)) = 2 * t := log_exp _
  have hy2 : 2 ≤ y := by
    have := add_one_le_exp t
    linarith
  have hnn : ∀ s : Finset ℕ, ∀ p ∈ s, 0 ≤ (1 : ℝ) / p := fun _ _ _ => by positivity
  constructor
  ·
    have hsub : primesIoc y (exp (2 * t)) ⊆ band x a := by
      intro p hp
      obtain ⟨hp, hlo, hhi⟩ := mem_primesIoc.1 hp
      exact mem_band.2 ⟨hp, Nat.ceil_le.2 hlo.le, Nat.le_floor hhi⟩
    have h1 := h y (exp (2 * t)) hy2 (exp_le_exp.2 (by linarith))
    rw [hy, hz, mul_div_assoc, div_self ht0.ne', mul_one] at h1
    have h2 := (abs_le.1 h1).1
    have h3 : E / t ≤ 1 / 6 := by
      rw [div_le_iff₀ ht0]
      linarith
    have := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn _ p hp
    rw [harmonicMass]
    linarith
  ·
    have hsub : band x a ⊆ primesIoc (y / 2) (exp (2 * t)) := by
      intro p hp
      obtain ⟨hlo, hhi⟩ := le_of_mem_band hp
      exact mem_primesIoc.2 ⟨prime_of_mem_band hp, by linarith [exp_pos t], hhi⟩
    have hy' : Real.log (y / 2) = t - Real.log 2 := by
      rw [log_div (exp_pos t).ne' (by norm_num), hy]
    have hd : 0 < t - Real.log 2 := by linarith
    have h1 := h (y / 2) (exp (2 * t)) (by
      have := add_one_le_exp t
      linarith) (by linarith [exp_le_exp.2 (show t ≤ 2 * t by linarith)])
    rw [hy', hz] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : Real.log (2 * t / (t - Real.log 2)) ≤ Real.log 2 + Real.log 2 / (t - Real.log 2) := by
      rw [mul_div_assoc, log_mul (by norm_num) (by positivity)]
      have := log_le_sub_one_of_pos (show 0 < t / (t - Real.log 2) by positivity)
      have h4 : t / (t - Real.log 2) - 1 = Real.log 2 / (t - Real.log 2) := by
        field_simp
        ring
      linarith
    have h4 : (Real.log 2 + E) / (t - Real.log 2) ≤ 3 / 10 := by
      rw [div_le_iff₀ hd]
      linarith
    have h5 : Real.log 2 / (t - Real.log 2) + E / (t - Real.log 2) ≤ 3 / 10 := by
      rw [← add_div]
      exact h4
    have := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnn _ p hp
    rw [harmonicMass]
    linarith
lemma eventually_inertExponent_mem {K: ℕ} (hK: 1 ≤ K) (CN: ℝ): ∀ᶠ x: ℝ in atTop,
    ∀ c < K, ∀ i < inertPerCluster K CN x,
      11 / 100 ≤ inertExponent K x c i ∧ inertExponent K x c i ≤ 1 / 5 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  filter_upwards [eventually_mul_logLogLog_le (200 * (|CN| / K + 1)),
    tendsto_logLog.eventually_ge_atTop 1] with x hT hT1
  intro c hc i hi
  set T := logLog x
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ logLogLog x := by
    rw [logLogLog]
    exact log_nonneg hT1
  have hc' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
  have hi' : (i : ℝ) + 1 ≤ inertPerCluster K CN x := by exact_mod_cast hi
  have hN : (inertPerCluster K CN x : ℝ) ≤ |CN| / K * logLogLog x + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ |CN| * logLogLog x / K by positivity)
    have h1 : (inertPerCluster K CN x : ℝ) ≤ ⌈|CN| * logLogLog x / K⌉₊ := by
      exact_mod_cast Nat.ceil_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self CN) hs0) hK0.le)
    have h2 : |CN| * logLogLog x / K = |CN| / K * logLogLog x := by ring
    linarith
  rw [inertExponent]
  have hci : (c : ℝ) * (8 / 100 / K) ≤ 8 / 100 - 8 / 100 / K := by
    rw [show (8 : ℝ) / 100 - 8 / 100 / K = (K - 1) * (8 / 100 / K) by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hii : (i : ℝ) * (2 / T) ≤ 1 / 100 := by
    rw [mul_div_assoc', div_le_iff₀ hT0]
    have : (i : ℝ) ≤ |CN| / K * logLogLog x := by linarith
    have : 0 ≤ |CN| / K := by positivity
    nlinarith
  constructor
  · have : 0 ≤ (c : ℝ) * (8 / 100 / K) := by positivity
    have : 0 ≤ (i : ℝ) * (2 / T) := by positivity
    linarith
  · have : 0 ≤ 8 / 100 / (K : ℝ) := by positivity
    linarith
lemma disjoint_band {x a b: ℝ} (hL: 1 < Real.log x)
    (hab : a + 2 / logLog x ≤ b) : Disjoint (band x a) (band x b) := by
  rw [disjoint_left]
  intro p hpa hpb
  have hL0 : 0 < Real.log x := by linarith
  have hT : 0 < logLog x := log_pos hL
  obtain ⟨-, hpa⟩ := le_of_mem_band hpa
  obtain ⟨hpb, -⟩ := le_of_mem_band hpb
  have h1 : Real.log x ^ b ≥ Real.log x ^ a * exp 2 := by
    calc Real.log x ^ b ≥ Real.log x ^ (a + 2 / logLog x) :=
          rpow_le_rpow_of_exponent_le hL.le hab
      _ = Real.log x ^ a * exp 2 := by
          rw [rpow_add hL0, log_rpow_eq hL0 (2 / logLog x), div_mul_cancel₀ _ hT.ne']
  have h2 : (2 : ℝ) < exp 2 := by
    have := add_one_le_exp (2 : ℝ)
    linarith
  have h3 : 0 < Real.log x ^ a := rpow_pos_of_pos hL0 a
  have : 2 * Real.log x ^ a < Real.log x ^ b := by nlinarith
  have := exp_lt_exp.2 this
  linarith
lemma pairwiseDisjoint_cluster {K: ℕ} {CN x: ℝ} (hL: 1 < Real.log x) (c: ℕ) :
    ((range (inertPerCluster K CN x) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun i => band x (inertExponent K x c i) := by
  have hT : 0 < logLog x := log_pos hL
  have key : ∀ i j : ℕ, i < j →
      Disjoint (band x (inertExponent K x c i)) (band x (inertExponent K x c j)) := by
    intro i j hij
    refine disjoint_band hL ?_
    rw [inertExponent, inertExponent]
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have : 0 ≤ 2 / logLog x := by positivity
    nlinarith
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm
lemma dvd_bandPart_iff {𝔅: Finset ℕ} (h𝔅: ∀ p ∈ 𝔅, p.Prime) {p: ℕ} (hp: p ∈ 𝔅) (n: ℕ) :
    p ∣ bandPart 𝔅 n ↔ p ∣ n := by
  rw [bandPart, (h𝔅 p hp).prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    obtain ⟨hq𝔅, hqn⟩ := mem_filter.1 hq
    rwa [(Nat.prime_dvd_prime_iff_eq (h𝔅 p hp) (h𝔅 q hq𝔅)).1 hpq]
  · exact fun h => ⟨p, mem_filter.2 ⟨hp, h⟩, dvd_rfl⟩
lemma dvd_prod_primes_iff {S: Finset ℕ} (hS: ∀ p ∈ S, p.Prime) {p: ℕ} (hp: p.Prime) :
    p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).1 hpq]
  · exact fun h => ⟨p, h, dvd_rfl⟩
lemma primeCount_congr {G: Finset ℕ} {n m: ℕ} (h: ∀ p ∈ G, p ∣ n ↔ p ∣ m) :
    primeCount G n = primeCount G m := by
  rw [primeCount, primeCount, filter_congr h]
lemma primeCount_prod {G S: Finset ℕ} (hG: ∀ p ∈ G, p.Prime) (hS: ∀ p ∈ S, p.Prime) :
    primeCount G (∏ p ∈ S, p) = #(S ∩ G) := by
  rw [primeCount, filter_congr fun p hp => dvd_prod_primes_iff hS (hG p hp), filter_mem_eq_inter,
    inter_comm]
lemma half_zpow_mul_le_one (m: ℕ): (1 / 2: ℝ) ^ ((m: ℤ) - 1) * m ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have hz : (1 / 2 : ℝ) ^ ((m : ℤ) - 1) = ((2 : ℝ) ^ (m - 1))⁻¹ := by
      rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, zpow_natCast, one_div, inv_pow]
    rw [hz, inv_mul_le_iff₀ (by positivity), mul_one]
    have : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
    have : m ≤ 2 ^ (m - 1) := by omega
    exact_mod_cast this
lemma bandWeight_eq (q x a: ℝ) (n: ℕ): bandWeight q x a n =
    q ^ ((primeCount (band x a) n : ℤ) - 1) * primeCount (band x a) n /
      harmonicMass (band x a) := by
  simp [bandWeight, markedWeight, mul_div_assoc]
lemma bandWeight_mem {x a: ℝ} (hV: 1 / 2 ≤ harmonicMass (band x a)) (n: ℕ) :
    0 ≤ 1 / 12 * bandWeight (1 / 2) x a n ∧ 1 / 12 * bandWeight (1 / 2) x a n ≤ 1 := by
  have hV0 : 0 < harmonicMass (band x a) := by linarith
  rw [bandWeight_eq]
  have h1 := half_zpow_mul_le_one (primeCount (band x a) n)
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ ((primeCount (band x a) n : ℤ) - 1) * primeCount (band x a) n :=
    by positivity
  constructor
  · positivity
  · rw [mul_div_assoc', div_le_one hV0]
    nlinarith
lemma one_sub_prod_one_sub_le {ι: Type*} (s: Finset ι) (a: ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) : 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have ih := ih fun i hi => ha i (mem_insert_of_mem hi)
    have hp0 : 0 ≤ ∏ i ∈ s, (1 - a i) := prod_nonneg fun i hi => by
      linarith [(ha i (mem_insert_of_mem hi)).2]
    have hp1 : ∏ i ∈ s, (1 - a i) ≤ 1 := prod_le_one₀ (fun i hi => by
      linarith [(ha i (mem_insert_of_mem hi)).2]) fun i hi => by
      linarith [(ha i (mem_insert_of_mem hi)).1]
    have := ha j (mem_insert_self j s)
    nlinarith
lemma prod_mem_unit {ι: Type*} (s: Finset ι) (f: ι → ℝ) (hf: ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 :=
  ⟨prod_nonneg fun i hi => (hf i hi).1, prod_le_one₀ (fun i hi => (hf i hi).1)
    fun i hi => (hf i hi).2⟩
lemma eventually_harmonicMass_inert {K: ℕ} (hK: 1 ≤ K) (CN: ℝ): ∀ᶠ x: ℝ in atTop,
    ∀ c < K, ∀ i < inertPerCluster K CN x,
      1 / 2 ≤ harmonicMass (band x (inertExponent K x c i)) ∧
        harmonicMass (band x (inertExponent K x c i)) ≤ 1 := by
  obtain ⟨t₀, ht₀⟩ := harmonicMass_band_mem
  filter_upwards [eventually_inertExponent_mem hK CN,
    (tendsto_rpow_atTop (show (0 : ℝ) < 11 / 100 by norm_num)).comp tendsto_log_atTop
      |>.eventually_ge_atTop t₀, tendsto_log_atTop.eventually_ge_atTop 1] with x ha ht hL c hc i hi
  refine ht₀ x _ (le_trans ht ?_)
  exact rpow_le_rpow_of_exponent_le hL (ha c hc i hi).1
lemma eventually_inertPoly_mem {K: ℕ} (hK: 1 ≤ K) (CN: ℝ): ∀ᶠ x: ℝ in atTop, ∀ n: ℕ,
    0 ≤ inertPoly (1 / 2) (1 / 12) K CN x n ∧ inertPoly (1 / 2) (1 / 12) K CN x n ≤ 1 := by
  filter_upwards [eventually_harmonicMass_inert hK CN] with x hV n
  refine prod_mem_unit _ _ fun c hc => ?_
  have h := prod_mem_unit (range (inertPerCluster K CN x))
    (fun i => 1 - 1 / 12 * bandWeight (1 / 2) x (inertExponent K x c i) n) fun i hi => by
    have := bandWeight_mem (hV c (mem_range.1 hc) i (mem_range.1 hi)).1 n
    constructor <;> linarith
  constructor <;> linarith [h.1, h.2]
lemma inertPoly_congr {q cw: ℝ} {K: ℕ} {CN x: ℝ} {n m: ℕ}
    (h : ∀ p ∈ inertBands K CN x, p ∣ n ↔ p ∣ m) :
    inertPoly q cw K CN x n = inertPoly q cw K CN x m := by
  unfold inertPoly
  refine prod_congr rfl fun c hc => congrArg (1 - ·) (prod_congr rfl fun i hi => ?_)
  have hsub := band_subset_inertBands (CN := CN) (mem_range.1 hc) (mem_range.1 hi)
  have hc' : primeCount (band x (inertExponent K x c i)) n =
      primeCount (band x (inertExponent K x c i)) m :=
    primeCount_congr fun p hp => h p (hsub hp)
  rw [bandWeight_eq, bandWeight_eq, hc']
lemma inertPoly_bandPart (q cw: ℝ) (K: ℕ) (CN x: ℝ) (n: ℕ) :
    inertPoly q cw K CN x n = inertPoly q cw K CN x (bandPart (inertBands K CN x) n) :=
  inertPoly_congr fun _ hp =>
    (dvd_bandPart_iff (fun _ h => prime_of_mem_inertBands h) hp n).symm
lemma exp_neg_two_mul_le {t: ℝ} (ht: 0 ≤ t) (ht₁: t ≤ 1 / 2): exp (-(2 * t)) ≤ 1 - t := by
  have h1 := add_one_le_exp (2 * t)
  have h2 : 1 / (2 * t + 1) ≤ 1 - t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 : exp (-(2 * t)) ≤ 1 / (2 * t + 1) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h1
  linarith
lemma modelMean_one_sub_bandWeight_le {G: Finset ℕ} (hG: ∀ p ∈ G, p.Prime)
    (hV : 1 / 2 ≤ harmonicMass G) (hV₁ : harmonicMass G ≤ 1) :
    modelMean G (fun T => 1 - 1 / 12 * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass G)) ≤
      exp (-(1 / (12 * exp 1))) := by
  have hG0 : ∀ p ∈ G, 0 < p := fun p hp => (hG p hp).pos
  have hV0 : 0 < harmonicMass G := by linarith
  have hlow := le_modelMean_card_mul_zpow hG0 (t := 1 / 2) (by norm_num) (by norm_num)
  have hprod : exp (-1) ≤ ∏ p ∈ G, (1 - (1 - 1 / 2 : ℝ) / p) := by
    have h1 : ∏ p ∈ G, exp (-(2 * ((1 - 1 / 2 : ℝ) / p))) ≤ ∏ p ∈ G, (1 - (1 - 1 / 2 : ℝ) / p) := by
      refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun p hp => exp_neg_two_mul_le
        (by have := hG0 p hp; positivity) ?_
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hG0 p hp
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [← exp_sum] at h1
    refine le_trans (exp_le_exp.2 ?_) h1
    rw [sum_neg_distrib, neg_le_neg_iff]
    have : ∑ p ∈ G, 2 * ((1 - 1 / 2 : ℝ) / p) = harmonicMass G := by
      rw [harmonicMass]
      exact sum_congr rfl fun p _ => by ring
    linarith
  have hmean : exp (-1) ≤ modelMean G (fun T => (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T) /
      harmonicMass G := by
    rw [le_div_iff₀ hV0]
    have : harmonicMass G * exp (-1) ≤
        (∑ p ∈ G, (1 : ℝ) / p) * ∏ p ∈ G, (1 - (1 - 1 / 2 : ℝ) / p) :=
      mul_le_mul_of_nonneg_left hprod hV0.le
    rw [harmonicMass] at this ⊢
    linarith
  have hfun : (fun T : Finset ℕ =>
      1 - 1 / 12 * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass G)) =
      fun T => 1 - 1 / 12 * (harmonicMass G)⁻¹ * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T) := by
    funext T
    rw [div_eq_mul_inv]
    ring
  rw [hfun, modelMean_sub, modelMean_const, modelMean_mul_left]
  have he : (exp 1)⁻¹ ≤ (harmonicMass G)⁻¹ *
      modelMean G (fun T => (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T) := by
    rw [← exp_neg, mul_comm, ← div_eq_mul_inv]
    exact hmean
  calc 1 - 1 / 12 * (harmonicMass G)⁻¹ *
        modelMean G (fun T => (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T)
      = 1 - 1 / 12 * ((harmonicMass G)⁻¹ *
        modelMean G (fun T => (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T)) := by ring
    _ ≤ 1 - 1 / 12 * (exp 1)⁻¹ := by linarith
    _ = 1 - 1 / (12 * exp 1) := by ring
    _ ≤ exp (-(1 / (12 * exp 1))) := one_sub_le_exp_neg _
lemma eventually_divisorModel_one_sub_inertPoly_le {K: ℕ} (hK: 1 ≤ K) (CN: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      divisorModel (inertBands K CN x) (fun n => 1 - inertPoly (1 / 2) (1 / 12) K CN x n) ≤
        K * exp (-(inertPerCluster K CN x / (12 * exp 1))) := by
  filter_upwards [eventually_harmonicMass_inert hK CN, eventually_gt_atTop (exp 1)]
    with x hV hx
  have hL : 1 < Real.log x := by
    rw [lt_log_iff_exp_lt (by linarith [exp_pos 1])]
    exact hx
  set 𝔅 := inertBands K CN x
  set N := inertPerCluster K CN x
  have h𝔅 : ∀ p ∈ 𝔅, p.Prime := fun p hp => prime_of_mem_inertBands hp
  have h𝔅0 : ∀ p ∈ 𝔅, 0 < p := fun p hp => (h𝔅 p hp).pos
  set G : ℕ → ℕ → Finset ℕ := fun c i => band x (inertExponent K x c i)
  have hG𝔅 : ∀ c ∈ range K, ∀ i ∈ range N, G c i ⊆ 𝔅 := fun c hc i hi =>
    band_subset_inertBands (mem_range.1 hc) (mem_range.1 hi)
  set f : ℕ → ℕ → Finset ℕ → ℝ := fun c i T =>
    1 - 1 / 12 * ((1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass (G c i))
  have hf : ∀ c ∈ range K, ∀ i ∈ range N, ∀ T, 0 ≤ f c i T ∧ f c i T ≤ 1 := by
    intro c hc i hi T
    have hV' := (hV c (mem_range.1 hc) i (mem_range.1 hi)).1
    have hV0 : 0 < harmonicMass (G c i) := by linarith
    have h1 := half_zpow_mul_le_one #T
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T := by positivity
    have h2 : (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass (G c i) ≤ 2 := by
      rw [div_le_iff₀ hV0]
      nlinarith
    have h3 : 0 ≤ (1 / 2 : ℝ) ^ ((#T : ℤ) - 1) * #T / harmonicMass (G c i) := by positivity
    simp only [f]
    constructor <;> linarith
  have hP : ∀ S ⊆ 𝔅, inertPoly (1 / 2) (1 / 12) K CN x (∏ p ∈ S, p) =
      ∏ c ∈ range K, (1 - ∏ i ∈ range N, f c i (S ∩ G c i)) := by
    intro S hS
    unfold inertPoly
    refine prod_congr rfl fun c hc => congrArg (1 - ·) (prod_congr rfl fun i hi => ?_)
    have hpc := primeCount_prod (G := G c i) (S := S) (fun p hp => prime_of_mem_band hp)
      fun p hp => h𝔅 p (hS hp)
    simp only [f, G]
    rw [bandWeight_eq, hpc]
  have hle : ∀ S ⊆ 𝔅, 1 - inertPoly (1 / 2) (1 / 12) K CN x (∏ p ∈ S, p) ≤
      ∑ c ∈ range K, ∏ i ∈ range N, f c i (S ∩ G c i) := by
    intro S hS
    rw [hP S hS]
    exact one_sub_prod_one_sub_le _ _ fun c hc =>
      prod_mem_unit _ _ fun i hi => hf c hc i hi _
  calc divisorModel 𝔅 (fun n => 1 - inertPoly (1 / 2) (1 / 12) K CN x n)
      ≤ modelMean 𝔅 (fun S => ∑ c ∈ range K, ∏ i ∈ range N, f c i (S ∩ G c i)) :=
        modelMean_mono h𝔅0 hle
    _ = ∑ c ∈ range K, ∏ i ∈ range N, modelMean (G c i) (f c i) := by
        rw [modelMean_sum]
        refine sum_congr rfl fun c hc => ?_
        exact modelMean_prod (range N) (G c) (pairwiseDisjoint_cluster hL c)
          (biUnion_subset.2 fun i hi => hG𝔅 c hc i hi) (f c)
    _ ≤ ∑ _c ∈ range K, ∏ _i ∈ range N, exp (-(1 / (12 * exp 1))) := by
        refine sum_le_sum fun c hc => prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
        · exact modelMean_nonneg (fun p hp => (prime_of_mem_band hp).pos)
            fun T _ => (hf c hc i hi T).1
        · have hVci := hV c (mem_range.1 hc) i (mem_range.1 hi)
          exact modelMean_one_sub_bandWeight_le (fun p hp => prime_of_mem_band hp) hVci.1 hVci.2
    _ = K * exp (-(N / (12 * exp 1))) := by
        rw [prod_const, card_range, ← exp_nat_mul, sum_const, card_range, nsmul_eq_mul]
        congr 2
        ring
end
end Sieve
end Erdos408
end

section
namespace Erdos408
open Filter Real Finset
namespace Sieve
noncomputable section
lemma abs_card_modEq_sub_le {q: ℕ} (hq: 0 < q) (v: ℕ) {m N: ℕ} (hm: 1 ≤ m)
    (hmN : m ≤ N + 1) :
    |(#((Icc m N).filter (· ≡ v [MOD q])) : ℝ) - ((N + 1 - m : ℕ) : ℝ) / q| ≤ 1 := by
  have hIcc : Icc m N = Ioc (m - 1) N := by
    ext x
    simp only [mem_Icc, mem_Ioc]
    omega
  rw [hIcc]
  have h := Nat.Ioc_filter_modEq_card (m - 1) N hq v
  set A : ℚ := ((N : ℚ) - v) / q
  set B : ℚ := (((m - 1 : ℕ) : ℚ) - v) / q
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hAB : A - B = ((N + 1 - m : ℕ) : ℚ) / q := by
    simp only [A, B]
    rw [Nat.cast_sub hm, Nat.cast_sub hmN]
    field_simp
    push_cast
    ring
  have hAB0 : 0 ≤ A - B := by rw [hAB]; positivity
  have h1 := Int.floor_le A
  have h2 := Int.lt_floor_add_one A
  have h3 := Int.floor_le B
  have h4 := Int.lt_floor_add_one B
  have hk : (0 : ℤ) ≤ ⌊A⌋ - ⌊B⌋ := by
    have : (-1 : ℚ) < ((⌊A⌋ - ⌊B⌋ : ℤ) : ℚ) := by push_cast; linarith
    have : (-1 : ℤ) < ⌊A⌋ - ⌊B⌋ := by exact_mod_cast this
    omega
  rw [max_eq_left hk] at h
  have hQ : |(#((Ioc (m - 1) N).filter (· ≡ v [MOD q])) : ℚ) - ((N + 1 - m : ℕ) : ℚ) / q| ≤ 1 := by
    have hc : (#((Ioc (m - 1) N).filter (· ≡ v [MOD q])) : ℚ) = ((⌊A⌋ - ⌊B⌋ : ℤ) : ℚ) := by
      exact_mod_cast h
    rw [hc, ← hAB, abs_le]
    push_cast
    constructor <;> linarith
  have hR := (Rat.cast_le (K := ℝ)).2 hQ
  push_cast at hR
  exact hR
lemma eq_sum_Icc_sub {f: ℕ → ℝ} (hf0: f 0 = 0) (u: ℕ) :
    f u = ∑ m ∈ Icc 1 u, (f m - f (m - 1)) := by
  induction u with
  | zero => simp [hf0]
  | succ u ih => rw [sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel]; ring
lemma sum_filter_eq_sum_sub {f: ℕ → ℝ} (hf0: f 0 = 0) (N: ℕ) (p: ℕ → Prop)
    [DecidablePred p] :
    ∑ u ∈ (Icc 1 N).filter p, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * #((Icc m N).filter p) := by
  rw [sum_congr rfl fun u _ => eq_sum_Icc_sub hf0 u]
  rw [sum_comm' (t' := Icc 1 N) (s' := fun m => (Icc m N).filter p)]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  · intro u m
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨⟨⟨h5, h2⟩, h3⟩, h4, h5.trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨⟨⟨h4.trans h1, h2⟩, h3⟩, h4, h1⟩
lemma abs_sum_modEq_sub_le {q: ℕ} (hq: 0 < q) (v N: ℕ) {f: ℕ → ℝ} (hf0: f 0 = 0) :
    |∑ u ∈ (Icc 1 N).filter (· ≡ v [MOD q]), f u - (1 / q) * ∑ u ∈ Icc 1 N, f u| ≤
      ∑ m ∈ Icc 1 N, |f m - f (m - 1)| := by
  have hfull : ∑ u ∈ Icc 1 N, f u = ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℝ) := by
    have := sum_filter_eq_sum_sub hf0 N (fun _ => True)
    rw [filter_true_of_mem fun _ _ => trivial] at this
    rw [this]
    refine sum_congr rfl fun m _ => ?_
    rw [filter_true_of_mem fun _ _ => trivial, Nat.card_Icc]
  rw [sum_filter_eq_sum_sub hf0, hfull, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨hm1, hmN⟩ := mem_Icc.1 hm
  have h := abs_card_modEq_sub_le hq v hm1 (by omega : m ≤ N + 1)
  rw [show (f m - f (m - 1)) * (#((Icc m N).filter (· ≡ v [MOD q])) : ℝ) -
      1 / q * ((f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℝ)) =
      (f m - f (m - 1)) * ((#((Icc m N).filter (· ≡ v [MOD q])) : ℝ) -
        ((N + 1 - m : ℕ) : ℝ) / q) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h
lemma exists_modEq_iff {r d: ℕ} (hr: 0 < r) (hrd: Nat.Coprime r d) :
    ∃ v, ∀ u, (r ∣ u + 1 ∧ d ∣ u) ↔ u ≡ v [MOD r * d] := by
  obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder hrd (r - 1) 0
  refine ⟨k, fun u => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hrd]
  have h1 : r ∣ u + 1 ↔ u ≡ k [MOD r] := by
    rw [← Nat.modEq_zero_iff_dvd]
    constructor
    · intro h
      refine (Nat.ModEq.add_right_cancel' 1 ?_).trans hk₁.symm
      rw [Nat.sub_add_cancel hr]
      exact h.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
    · intro h
      have := (h.trans hk₁).add_right 1
      rw [Nat.sub_add_cancel hr] at this
      exact this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
  have h2 : d ∣ u ↔ u ≡ k [MOD d] := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => h.trans hk₂.symm, fun h => h.trans hk₂⟩
  rw [h1, h2]
lemma abs_sum_dvd_sub_le {r d: ℕ} (hr: 0 < r) (hd: 0 < d) (hrd: Nat.Coprime r d) (N: ℕ)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    |∑ u ∈ (Icc 1 N).filter (fun u => r ∣ u + 1 ∧ d ∣ u), f u -
        (1 / ((r * d : ℕ) : ℝ)) * ∑ u ∈ Icc 1 N, f u| ≤
      ∑ m ∈ Icc 1 N, |f m - f (m - 1)| := by
  obtain ⟨v, hv⟩ := exists_modEq_iff hr hrd
  rw [filter_congr fun u _ => hv u]
  exact abs_sum_modEq_sub_le (Nat.mul_pos hr hd) v N hf0
lemma sum_abs_sub_cutoff_le {κ CΦ: ℝ} {M: ℕ → ℝ} {x: ℝ} (hx: 0 < x) {Φ: ℝ → ℝ}
    (hΦ : IsCutoff κ CΦ M x Φ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, |Φ ((m : ℝ) / x) - Φ (((m - 1 : ℕ) : ℝ) / x)| ≤
      N * (M 1 * logLog x ^ CΦ / x) := by
  have hd : Differentiable ℝ Φ := hΦ.1.differentiable (by simp)
  have hbd : ∀ y, ‖deriv Φ y‖ ≤ M 1 * logLog x ^ CΦ := fun y => by
    have := hΦ.2.2.2 1 y
    rwa [iteratedDeriv_one, Nat.cast_one, mul_one] at this
  have hterm : ∀ m ∈ Icc 1 N, |Φ ((m : ℝ) / x) - Φ (((m - 1 : ℕ) : ℝ) / x)| ≤
      M 1 * logLog x ^ CΦ / x := by
    intro m hm
    have hm1 := (mem_Icc.1 hm).1
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun y _ => hd y)
      (fun y _ => hbd y) convex_univ (Set.mem_univ (((m - 1 : ℕ) : ℝ) / x))
      (Set.mem_univ ((m : ℝ) / x))
    have he : ‖(m : ℝ) / x - ((m - 1 : ℕ) : ℝ) / x‖ = 1 / x := by
      rw [Nat.cast_sub hm1, Nat.cast_one, show (m : ℝ) / x - ((m : ℝ) - 1) / x = 1 / x by ring,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [he, Real.norm_eq_abs] at h
    calc _ ≤ M 1 * logLog x ^ CΦ * (1 / x) := h
      _ = _ := by ring
  calc _ ≤ ∑ _m ∈ Icc 1 N, M 1 * logLog x ^ CΦ / x := sum_le_sum hterm
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
end
end Sieve
end Erdos408
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2
lemma adjacent_swaps_product {α: Type*} [DecidableEq α] (l: List α) :
    ((l.zip l.tail).map (fun p => Equiv.swap p.1 p.2)).prod = l.formPerm := by
  have hz (l₁ l₂ : List α) :
      ((l₁.zip l₂).map (fun p => Equiv.swap p.1 p.2)) = List.zipWith Equiv.swap l₁ l₂ := by
    induction l₁ generalizing l₂ with
    | nil => simp
    | cons x xs ih =>
      cases l₂ with
      | nil => simp
      | cons y ys => simp [ih]
  exact congrArg List.prod (hz l l.tail)
lemma adjacent_pairs_length {α: Type*} (l: List α) :
    (l.zip l.tail).length = l.length - 1 := by
  simp only [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]
lemma cycleRank_sum {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    birthRank (cycleBirthBlocks σ) =
      ∑ c ∈ σ.cycleFactorsFinset, (c.support.card - 1) := by
  unfold birthRank cycleBirthBlocks
  rw [Finset.sum_image (cycleFactors_support_injective σ)]
lemma cycleRank_mul_disjoint {a: ℕ} {σ τ: Equiv.Perm (Fin a)}
    (h : σ.Disjoint τ) :
    birthRank (cycleBirthBlocks (σ * τ)) =
      birthRank (cycleBirthBlocks σ) + birthRank (cycleBirthBlocks τ) := by
  rw [cycleRank_sum, h.cycleFactorsFinset_mul_eq_union,
    Finset.sum_union h.disjoint_cycleFactorsFinset, ← cycleRank_sum, ← cycleRank_sum]
theorem exists_rank_swap_pairs {a: ℕ} (σ: Equiv.Perm (Fin a)) :
    ∃ l : List (Fin a × Fin a),
      l.length = birthRank (cycleBirthBlocks σ) ∧
      (l.map (fun p => Equiv.swap p.1 p.2)).prod = σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    refine ⟨[], ?_, rfl⟩
    simp [birthRank, cycleBirthBlocks]
  | base_cycles σ hσ =>
    have hcy := hσ
    obtain ⟨x, hx, _⟩ := hσ
    refine ⟨(σ.toList x).zip (σ.toList x).tail, ?_, ?_⟩
    · rw [adjacent_pairs_length, Equiv.Perm.length_toList, hcy.cycleOf_eq hx]
      simp [birthRank, cycleBirthBlocks, hcy.cycleFactorsFinset_eq_singleton]
    · rw [adjacent_swaps_product, Equiv.Perm.formPerm_toList, hcy.cycleOf_eq hx]
  | induction_disjoint σ τ hd _ ihσ ihτ =>
    obtain ⟨l, hl, hp⟩ := ihσ
    obtain ⟨l', hl', hp'⟩ := ihτ
    refine ⟨l ++ l', ?_, ?_⟩
    · simp only [List.length_append, hl, hl', cycleRank_mul_disjoint hd]
    · rw [List.map_append, List.prod_append, hp, hp']
def rankPermutations (a r: ℕ): Finset (Equiv.Perm (Fin a)) :=
  Finset.univ.filter (fun σ => birthRank (cycleBirthBlocks σ) = r)
def rankSwapList {a r: ℕ} (σ: rankPermutations a r): List (Fin a × Fin a) :=
  Classical.choose (exists_rank_swap_pairs σ.val)
lemma rankSwapList_properties {a r: ℕ} (σ: rankPermutations a r) :
    (rankSwapList σ).length = r ∧
      ((rankSwapList σ).map (fun p => Equiv.swap p.1 p.2)).prod = σ.val := by
  have hp := Classical.choose_spec (exists_rank_swap_pairs σ.val)
  exact ⟨hp.1.trans (Finset.mem_filter.mp σ.property).2, hp.2⟩
def swapPairCode {a r: ℕ} (σ: rankPermutations a r): Fin r → Fin a × Fin a :=
  fun i => (rankSwapList σ).get ⟨i.val, by rw [(rankSwapList_properties σ).1]; exact i.isLt⟩
theorem swapPairCode_injective {a r: ℕ} :
    Function.Injective (@swapPairCode a r) := by
  intro σ τ h
  have hl : rankSwapList σ = rankSwapList τ := by
    apply List.ext_getElem
    · rw [(rankSwapList_properties σ).1, (rankSwapList_properties τ).1]
    · intro i hi hi'
      have hir : i < r := by rw [← (rankSwapList_properties σ).1]; exact hi
      have he := congrArg (fun f : Fin r → Fin a × Fin a => f ⟨i, hir⟩) h
      simpa only [swapPairCode, List.get_eq_getElem] using he
  apply Subtype.ext
  calc
    σ.val = ((rankSwapList σ).map (fun p => Equiv.swap p.1 p.2)).prod :=
      (rankSwapList_properties σ).2.symm
    _ = ((rankSwapList τ).map (fun p => Equiv.swap p.1 p.2)).prod := by rw [hl]
    _ = τ.val := (rankSwapList_properties τ).2
theorem rankPermutations_card_le (a r: ℕ) :
    (rankPermutations a r).card ≤ a ^ (2 * r) := by
  calc
    (rankPermutations a r).card = Fintype.card (rankPermutations a r) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin r → Fin a × Fin a) := Fintype.card_le_of_injective _ swapPairCode_injective
    _ = a ^ (2 * r) := by
      rw [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin]
      rw [← pow_two, ← pow_mul]
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2
lemma birthMobius_natAbs_eq_card {a: ℕ} (π: Finset (Finset (Fin a)))
    (hπ : BirthCollection π) : (birthMobius π).natAbs = (permutationsWithBlocks π).card := by
  rw [birthMobius_eq_sign_mul_factorials, ← Nat.cast_prod]
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]
  exact (permutationsWithBlocks_card π hπ).symm
theorem rank_coefficient_eq_card (a r: ℕ) :
    (∑ π ∈ Finset.univ.powerset.powerset.filter
      (fun π : Finset (Finset (Fin a)) => BirthCollection π ∧ birthRank π = r),
        (birthMobius π).natAbs) = (rankPermutations a r).card := by
  let C : Finset (Finset (Finset (Fin a))) := Finset.univ.powerset.powerset.filter
    (fun π => BirthCollection π ∧ birthRank π = r)
  have hmap : (rankPermutations a r : Set (Equiv.Perm (Fin a))).MapsTo cycleBirthBlocks C := by
    intro σ hσ
    have hr := (Finset.mem_filter.mp hσ).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ, hr⟩
    intro B _
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hfiber (π : Finset (Finset (Fin a))) (hπ : π ∈ C) :
      (rankPermutations a r).filter (fun σ => cycleBirthBlocks σ = π) = permutationsWithBlocks π := by
    have hr : birthRank π = r := (Finset.mem_filter.mp hπ).2.2
    ext σ
    simp only [rankPermutations, permutationsWithBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨by rw [h, hr], h⟩
  calc
    _ = ∑ π ∈ C, (permutationsWithBlocks π).card := by
      apply Finset.sum_congr rfl
      intro π hπ
      exact birthMobius_natAbs_eq_card π (Finset.mem_filter.mp hπ).2.1
    _ = ∑ π ∈ C, ((rankPermutations a r).filter (fun σ => cycleBirthBlocks σ = π)).card :=
      Finset.sum_congr rfl (fun π hπ => congrArg Finset.card (hfiber π hπ).symm)
    _ = _ := (Finset.card_eq_sum_card_fiberwise hmap).symm
theorem rank_coefficient_count (a r: ℕ) :
    (∑ π ∈ Finset.univ.powerset.powerset.filter
      (fun π : Finset (Finset (Fin a)) => BirthCollection π ∧ birthRank π = r),
        (birthMobius π).natAbs) ≤ a ^ (2 * r) := by
  rw [rank_coefficient_eq_card]
  exact rankPermutations_card_le a r
end Erdos821.S2
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.Blueprint.Graph
theorem distinct_birth_expansion_proof: Erdos821.Blueprint.Graph.distinct_birth_expansion_statement := by
  intro a performed value
  let U : Finset (Finset (Finset (Fin a))) := Finset.univ.powerset.powerset
  have hfilter : U.filter Erdos821.S2.BirthCollection = U.filter BirthCollection := by
    ext π
    simp only [Finset.mem_filter, BirthCollection, Erdos821.S2.BirthCollection]
  calc
    _ = ∑ π ∈ U.filter Erdos821.S2.BirthCollection,
        if Erdos821.S2.birthEvent performed value π then Erdos821.S2.birthMobius π else 0 :=
      Erdos821.S2.distinct_birth_expansion a performed value
    _ = _ := by
      apply Finset.sum_congr hfilter
      intro π _
      have he : Erdos821.S2.birthEvent performed value π ↔ birthEvent performed value π := Iff.rfl
      by_cases hp : birthEvent performed value π
      · simp only [ite_eq_left hp, ite_eq_left (he.mpr hp), birthMobius, Erdos821.S2.birthMobius]
      · simp only [ite_eq_right hp, ite_eq_right (fun hs => hp (he.mp hs))]
example : Erdos821.Blueprint.Graph.distinct_birth_expansion_statement := @distinct_birth_expansion_proof


theorem rank_coefficient_count_proof: Erdos821.Blueprint.Graph.rank_coefficient_count_statement := by
  intro a r
  let U : Finset (Finset (Finset (Fin a))) := Finset.univ.powerset.powerset
  have hfilter :
      U.filter (fun π => BirthCollection π ∧ birthRank π = r) =
      U.filter (fun π => Erdos821.S2.BirthCollection π ∧ Erdos821.S2.birthRank π = r) := by
    ext π
    constructor
    · intro hp
      obtain ⟨hU, hc, hr⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      exact ⟨hU, hc, hr⟩
    · intro hp
      obtain ⟨hU, hc, hr⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      exact ⟨hU, hc, hr⟩
  rw [hfilter]
  simpa only [birthMobius, Erdos821.S2.birthMobius] using Erdos821.S2.rank_coefficient_count a r
example : Erdos821.Blueprint.Graph.rank_coefficient_count_statement := @rank_coefficient_count_proof
end Erdos821.Blueprint.Graph
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
theorem sum_fin_dite {M: Type*} [AddCommMonoid M] (b B: ℕ) (hb: b ≤ B) (f: Fin b → M) :
    (∑ h : Fin B, if hh : h.val < b then f ⟨h.val, hh⟩ else 0) = ∑ h : Fin b, f h := by
  induction B, hb using Nat.le_induction with
  | base =>
      apply Finset.sum_congr rfl
      intro h _
      simp
  | succ B hb ih =>
      rw [Fin.sum_univ_castSucc]
      simpa only [Fin.val_castSucc, Fin.val_last, dite_eq_right (Nat.not_lt.mpr hb), add_zero] using ih
theorem sum_singletons_eq_map {α β: Type*} (s: Finset α) (f: α → β) :
    (∑ a ∈ s, ({f a} : Multiset β)) = s.val.map f := by
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using Multiset.sum_map_singleton (s.val.map f)
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
theorem birthValues_eq_addresses (B: ℕ) (hH: H.Truncated B) :
    H.birthValues = ∑ a : BirthAddress P (J + F.ell) n B,
      if H.addressPerformed B a then ({H.addressValue B a} : Multiset ℕ) else 0 := by
  simp only [BirthAddress, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hin (g : P.BigGroup) (h : Fin (J + F.ell)) :
      (if H.addressPerformed B (.inl (g, h)) then
        ({H.addressValue B (.inl (g, h))} : Multiset ℕ) else 0) =
      {((H.before 0).2.1 g.val h).val} := by
    rw [ite_eq_left (show H.addressPerformed B (.inl (g, h)) from True.intro)]
    rfl
  have hf (i : Fin n) (g : P.BigGroup) (h : Fin (J + F.ell)) :
      (if H.addressPerformed B (.inr (.inl (i, g, h))) then
        ({H.addressValue B (.inr (.inl (i, g, h)))} : Multiset ℕ) else 0) =
      if h ∈ H.freshTargetSlots i g then
        {((permuteActive (H.edge i).2.1 (H.before i.succ)).2.1 g.val h).val} else 0 := by
    by_cases hh : h ∈ H.freshTargetSlots i g
    · rw [ite_eq_left (show H.addressPerformed B (.inr (.inl (i, g, h))) from hh), ite_eq_left hh]
      rfl
    · rw [ite_eq_right (show ¬ H.addressPerformed B (.inr (.inl (i, g, h))) from hh), ite_eq_right hh]
  have hg (i : Fin (n + 1)) (g : P.BigGroup) (h : Fin B) :
      (if H.addressPerformed B (.inr (.inr (i, g, h))) then
        ({H.addressValue B (.inr (.inr (i, g, h)))} : Multiset ℕ) else 0) =
      if hh : h.val < ((H.ghost i).2.1 g).val then
        {((H.ghost i).2.2 g ⟨h.val, hh⟩).val} else 0 := by
    by_cases hh : h.val < ((H.ghost i).2.1 g).val
    · rw [ite_eq_left (show H.addressPerformed B (.inr (.inr (i, g, h))) from hh), dite_eq_left hh]
      simp only [addressValue, dite_eq_left hh]
    · rw [ite_eq_right (show ¬ H.addressPerformed B (.inr (.inr (i, g, h))) from hh), dite_eq_right hh]
  have hb (i : Fin (n + 1)) (g : P.BigGroup) :
      (∑ h : Fin B, if hh : h.val < ((H.ghost i).2.1 g).val then
        ({((H.ghost i).2.2 g ⟨h.val, hh⟩).val} : Multiset ℕ) else 0) =
      ∑ h : Fin ((H.ghost i).2.1 g).val, ({((H.ghost i).2.2 g h).val} : Multiset ℕ) :=
    sum_fin_dite ((H.ghost i).2.1 g).val B (H.ghostBatch_le B hH i g)
      (fun h => ({((H.ghost i).2.2 g h).val} : Multiset ℕ))
  simp_rw [hin, hf, hg]
  simp_rw [hb, Finset.sum_ite_mem_eq]
  simp only [birthValues, initialBirthValues, ghostBirthValues, freshBirthValues]
  ac_rfl
theorem birthValues_eq_map (B: ℕ) (hH: H.Truncated B) :
    H.birthValues = (Finset.univ.filter (H.addressPerformed B)).val.map (H.addressValue B) := by
  rw [H.birthValues_eq_addresses B hH, ← Finset.sum_filter, sum_singletons_eq_map]
theorem distinctBirths_iff_addresses (B: ℕ) (hH: H.Truncated B) :
    H.DistinctBirths ↔ Set.InjOn (H.addressValue B)
      (Finset.univ.filter (H.addressPerformed B)) := by
  rw [DistinctBirths, H.birthValues_eq_map B hH]
  exact Multiset.nodup_map_iff_inj_on (Finset.univ.filter (H.addressPerformed B)).nodup
def performedFin (B: ℕ): Finset (Fin (Fintype.card (BirthAddress P (J + F.ell) n B))) :=
  Finset.univ.filter (fun i => H.addressPerformed B ((Fintype.equivFin _).symm i))
def valueFin (B: ℕ): Fin (Fintype.card (BirthAddress P (J + F.ell) n B)) → ℕ :=
  fun i => H.addressValue B ((Fintype.equivFin _).symm i)
theorem distinctBirths_iff_fin (B: ℕ) (hH: H.Truncated B) :
    H.DistinctBirths ↔ Set.InjOn (H.valueFin B) (H.performedFin B) := by
  rw [H.distinctBirths_iff_addresses B hH]
  constructor
  · intro hd x hx y hy he
    apply (Fintype.equivFin (BirthAddress P (J + F.ell) n B)).symm.injective
    apply hd
    · simpa [performedFin] using hx
    · simpa [performedFin] using hy
    · exact he
  · intro hd x hx y hy he
    apply (Fintype.equivFin (BirthAddress P (J + F.ell) n B)).injective
    apply hd
    · simpa [performedFin] using hx
    · simpa [performedFin] using hy
    · simpa [valueFin] using he
end MemoryHistory
end Erdos821.S2Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
