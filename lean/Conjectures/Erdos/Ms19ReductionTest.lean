import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace R29Field
noncomputable section
open Polynomial Finset Matrix
variable {K : Type} [Field K]

variable {d : ℕ}
abbrev Co (K : Type) (d : ℕ) := Fin 2 × Fin (d+1) → K
def pol (F : Co K d) (i : Fin 2) : K[X] :=
  ∑ j : Fin (d+1), C (F (i,j)) * X ^ j.val
lemma coeffPol (F : Co K d) (i : Fin 2) (j : ℕ) (h : j ≤ d) :
    (pol F i).coeff j = F (i,⟨j, by omega⟩) := by
  rw [pol,finsetSum_coeff,sum_eq_single (⟨j, by omega⟩ : Fin (d+1))]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right (fun e => hk (Fin.ext e.symm))]
  · simp
lemma degPol (F : Co K d) (i : Fin 2) : (pol F i).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [pol,finsetSum_coeff]
  apply sum_eq_zero
  intro k _
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
def good (F : Co K d) : Prop := ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (F (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
lemma resLeft (f g : K[X]) (hc : IsCoprime f g) (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (h : f.coeff d ≠ 0) : resultant f g d d ≠ 0 := by
  have hfd : f.natDegree = d := le_antisymm hf (le_natDegree_of_ne_zero h)
  have e := resultant_add_right_deg f g d g.natDegree (d-g.natDegree) le_rfl
  rw [Nat.add_sub_of_le hg] at e
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ h) (by rw [← hfd]; exact resultant_ne_zero _ _ hc)
def mat (F : Co K d) := (sylvester (pol F 0) (pol F 1) d d)ᵀ
lemma detGood (F : Co K d) (h : good F) : (mat F).det ≠ 0 := by
  have hc : IsCoprime (pol F 0) (pol F 1) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mpr
    intro a
    obtain ⟨i,hi⟩ := h a 1 (.inr one_ne_zero)
    fin_cases i
    · left; simpa [pol] using hi
    · right; simpa [pol] using hi
  obtain ⟨i,hi⟩ := h 1 0 (.inl one_ne_zero)
  rw [sum_eq_single (Fin.last d)] at hi
  · have hi' : (pol F i).coeff d ≠ 0 := by
      rw [coeffPol _ _ _ le_rfl]
      simpa [Fin.last] using hi
    rw [mat,det_transpose]
    change resultant (pol F 0) (pol F 1) d d ≠ 0
    fin_cases i
    · exact resLeft _ _ hc (degPol ..) (degPol ..) hi'
    · rw [resultant_comm]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (resLeft _ _ hc.symm (degPol ..) (degPol ..) hi')
  · intro j _ hj
    have hn : d - j.val ≠ 0 := by
      have : j.val ≠ d := fun he => hj (Fin.ext he)
      omega
    rw [zero_pow hn,mul_zero]
  · simp

lemma atInfinity (F : Co K d) (hd : 2 ≤ d)
    (x : AlgebraicClosure K) (hx : x ≠ 0)
    (H : ∀ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (F (i,j)) *
      x ^ j.val * (0:AlgebraicClosure K) ^ (d-j.val)) = 0) (i : Fin 2) :
    (pol F i).natDegree < d := by
  have hi := H i
  rw [sum_eq_single (Fin.last d)] at hi
  · have hz : algebraMap K (AlgebraicClosure K) (F (i, Fin.last d)) = 0 := by
      simpa [hx] using hi
    have hz' : (pol F i).coeff d = 0 := by
      rw [coeffPol _ _ _ le_rfl]
      exact (algebraMap K (AlgebraicClosure K)).injective (hz.trans (map_zero _).symm)
    have hle := degPol F i
    by_contra! he
    have heq := le_antisymm hle he
    have hz'' := (congrArg (pol F i).coeff heq).trans hz'
    rw [coeff_natDegree, leadingCoeff_eq_zero] at hz''
    rw [hz'', natDegree_zero] at heq
    omega
  · intro j _ hj
    have hn : d - j.val ≠ 0 := by
      have : j.val ≠ d := fun he => hj (Fin.ext he)
      omega
    rw [zero_pow hn,mul_zero]
  · simp

lemma affine (F : Co K d) (x y : AlgebraicClosure K) (hy : y ≠ 0)
    (H : ∀ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (F (i,j)) *
      x ^ j.val * y ^ (d-j.val)) = 0) (i : Fin 2) :
    aeval (x / y) (pol F i) = 0 := by
  apply (mul_eq_zero.mp (show aeval (x/y) (pol F i) * y^d = 0 from ?_)).resolve_right
    (pow_ne_zero _ hy)
  rw [← H i]
  simp only [pol, map_sum, map_mul, map_pow, aeval_C, aeval_X, sum_mul]
  refine sum_congr rfl ?_
  intro j _
  rw [div_pow, pow_sub₀ _ hy (show j.val ≤ d by omega)]
  ring

lemma projective (F : Co K d) (hd : 2 ≤ d) :
    resultant (pol F 0) (pol F 1) d d = 0 ↔
      ∃ x y : AlgebraicClosure K, (x ≠ 0 ∨ y ≠ 0) ∧
        ∀ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (F (i,j)) *
          x ^ j.val * y ^ (d-j.val)) = 0 := by
  constructor
  · intro h
    by_contra nh
    have hg : good F := by
      intro x y hxy
      by_contra! he
      exact nh ⟨x,y,hxy,he⟩
    have hn := detGood F hg
    rw [mat,det_transpose] at hn
    exact hn h
  · rintro ⟨x,y,hxy,H⟩
    by_cases hy : y = 0
    · subst y
      have hl := atInfinity F hd x (hxy.resolve_right (not_not.mpr rfl)) H
      exact resultant_eq_zero_of_lt_lt _ _ _ _ (hl 0) (hl 1)
    · obtain ⟨p,q,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant (pol F 0) (pol F 1)
        (degPol F 0) (degPol F 1) (Or.inl (by omega))
      have h := congrArg (aeval (x / y)) e
      rw [map_add, map_mul, map_mul, affine F x y hy H 0, affine F x y hy H 1,
        zero_mul, zero_mul, add_zero, aeval_C] at h
      exact (algebraMap K (AlgebraicClosure K)).injective (h.symm.trans (map_zero _).symm)

end
end R29Field

namespace R29Natural
noncomputable section
open Polynomial Finset

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

def poly (F : Fin 2 × Fin (d+1) → R) (i : Fin 2) : R[X] :=
  ∑ j : Fin (d+1), C (F (i,j)) * X ^ j.val

def disc (F : Fin 2 × Fin (d+1) → R) : R :=
  resultant (poly F 0) (poly F 1) d d

lemma disc_map (φ : R →+* S) (F : Fin 2 × Fin (d+1) → R) :
    disc (fun i => φ (F i)) = φ (disc F) := by
  have e (i : Fin 2) : poly (fun u => φ (F u)) i = (poly F i).map φ := by
    simp only [poly, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  rw [disc, e, e, resultant_map_map, disc]

lemma disc_scale (a : R) (F : Fin 2 × Fin (d+1) → R) :
    disc (fun i => a * F i) = a^(d+d) * disc F := by
  have e (i : Fin 2) : poly (fun u => a * F u) i = C a * poly F i := by
    simp only [poly, Finset.mul_sum, map_mul, mul_assoc]
  rw [disc, e, e, resultant_C_mul_left, resultant_C_mul_right, pow_add, mul_assoc, disc]

end
end R29Natural

open NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private abbrev r29ValRing (w : FinitePlace K) :=
  (w.maximalIdeal.valuation K).valuationSubring

private theorem r29Place_le_one (w : FinitePlace K) (x : K) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation K x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)

private theorem r29Place_lt_one (w : FinitePlace K) (x : K) :
    w x < 1 ↔ w.maximalIdeal.valuation K x < 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']
  exact_mod_cast WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)

private theorem r29Residue_eq_zero_iff (w : FinitePlace K) (x : r29ValRing w) :
    IsLocalRing.residue (r29ValRing w) x = 0 ↔ w (x : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, r29Place_lt_one]
  exact (w.maximalIdeal.valuation K).mem_maximalIdeal_iff

private theorem r29Primitive {ι : Type} [Fintype ι]
    (w : FinitePlace K) (F : ι → K) (hF : ∃ i, F i ≠ 0) :
    ∃ (a : K) (G : ι → r29ValRing w), a ≠ 0 ∧
      (∀ i, (G i : K) = a * F i) ∧ (∃ i, IsUnit (G i)) := by
  classical
  obtain ⟨i, hi⟩ := hF
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (F i)) ⟨i, Finset.mem_univ _⟩
  have hmax (k : ι) : w (F k) ≤ w (F j) := hj k (Finset.mem_univ k)
  have hp : 0 < w (F j) := (FinitePlace.pos_iff.mpr hi).trans_le (hmax i)
  have hj0 : F j ≠ 0 := FinitePlace.pos_iff.mp hp
  have hb (k : ι) : (F j)⁻¹ * F k ∈ r29ValRing w := by
    apply (r29Place_le_one w _).mp
    rw [map_mul, map_inv₀, ← div_eq_inv_mul]
    exact (div_le_one₀ hp).mpr (hmax k)
  let G : ι → r29ValRing w := fun k => ⟨(F j)⁻¹ * F k, hb k⟩
  have hG : G j = 1 := Subtype.ext (inv_mul_cancel₀ hj0)
  exact ⟨_, G, inv_ne_zero hj0, fun _ => rfl, j, hG.symm ▸ isUnit_one⟩

private theorem r29Compare {ι : Type} (w : FinitePlace K) (F : ι → K)
    (a R : K) (n : ℕ) (ha : a ≠ 0) (G : ι → r29ValRing w)
    (hG : ∀ i, (G i : K) = a * F i) (hu : ∃ i, IsUnit (G i)) :
    (∃ i, w R < w (F i) ^ n) ↔ w (a ^ n * R) < 1 := by
  have hp : 0 < w a ^ n := pow_pos (FinitePlace.pos_iff.mpr ha) _
  have hval (i : ι) : w ((G i : K)) ≤ 1 :=
    (r29Place_le_one w _).mpr (G i).property
  have he (i : ι) : w (a ^ n * R) < (w ((G i : K))) ^ n ↔
      w R < w (F i) ^ n := by
    rw [hG, map_mul, map_pow, map_mul, mul_pow, mul_lt_mul_iff_right₀ hp]
  constructor
  · rintro ⟨i, hi⟩
    exact ((he i).mpr hi).trans_le (pow_le_one₀ (apply_nonneg w _) (hval i))
  · intro h
    obtain ⟨i, hi⟩ := hu
    have heq : w (G i : K) = 1 := by
      apply le_antisymm (hval i)
      by_contra! hlt
      exact (IsLocalRing.mem_maximalIdeal (G i)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp ((r29Residue_eq_zero_iff w _).mpr hlt)) hi
    exact ⟨i, (he i).mp (by rwa [heq, one_pow])⟩


end

open R29Natural

theorem Conjectures.Erdos.Ms19ReductionTest : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ d : ℕ, 2 ≤ d →
    ∀ F : Fin 2 × Fin (d+1) → K, F ≠ 0 →
    let poly := fun i : Fin 2 => ∑ j : Fin (d+1), Polynomial.C (F (i,j)) * Polynomial.X ^ j.val
    let R := (Polynomial.sylvester (poly 0) (poly 1) d d).det
    ∀ w : NumberField.FinitePlace K,
    ((∃ i, w R < (w (F i)) ^ (d+d)) ↔ (
    let V := (w.maximalIdeal.valuation K).valuationSubring
    let k := IsLocalRing.ResidueField V
    ∃ (a : K) (G : Fin 2 × Fin (d+1) → V), a ≠ 0 ∧
      (∀ i, (G i : K) = a * F i) ∧ (∃ i, IsUnit (G i)) ∧
      ∃ x y : AlgebraicClosure k, (x ≠ 0 ∨ y ≠ 0) ∧
        ∀ i : Fin 2, (∑ j : Fin (d+1),
          algebraMap k (AlgebraicClosure k) (IsLocalRing.residue V (G (i,j))) *
          x ^ j.val * y ^ (d-j.val)) = 0))) := by
  classical
  intro K _ _ d hd F hF poly R w
  let V := r29ValRing w
  let k := IsLocalRing.ResidueField V
  let reduce : V →+* k := IsLocalRing.residue V
  have bridge (a : K) (G : Fin 2 × Fin (d+1) → V)
      (ha : a ≠ 0) (hG : ∀ i, (G i : K) = a * F i) (hu : ∃ i, IsUnit (G i)) :
      (∃ i, w R < (w (F i)) ^ (d+d)) ↔ disc (fun i => reduce (G i)) = 0 := by
    have e : V.subtype (disc G) = a^(d+d) * R := by
      have hcoe : (fun i => V.subtype (G i)) = (fun i => a * F i) := funext hG
      change V.subtype (disc G) = a^(d+d) * disc F
      rw [← disc_map, hcoe, disc_scale]
    rw [r29Compare w F a R (d+d) ha G hG hu, disc_map, ← e]
    exact (r29Residue_eq_zero_iff w (disc G)).symm
  constructor
  · intro h
    have hn : ∃ i, F i ≠ 0 := by
      by_contra! hz
      exact hF (funext hz)
    obtain ⟨a,G,ha,hG,hu⟩ := r29Primitive w F hn
    exact ⟨a,G,ha,hG,hu,
      (R29Field.projective (fun i => reduce (G i)) hd).mp ((bridge a G ha hG hu).mp h)⟩
  · rintro ⟨a,G,ha,hG,hu,H⟩
    exact (bridge a G ha hG hu).mpr ((R29Field.projective (fun i => reduce (G i)) hd).mpr H)

