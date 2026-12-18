import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Group.Units
import Conjectures.QuantumProblems.SicAllDimensions.P002
import Conjectures.QuantumProblems.SicAllDimensions.P032
import Conjectures.QuantumProblems.SicAllDimensions.P034
import Conjectures.QuantumProblems.SicAllDimensions.P039
import Conjectures.QuantumProblems.SicAllDimensions.P043

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
namespace SIC
theorem norm_one_add_of_norm_lt_one {E : Type*} [NontriviallyNormedField E]
    [IsUltrametricDist E] {a : E} (ha : ‖a‖ < 1) : ‖1 + a‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
  · simpa using ha.le
  · simp [ne_of_gt ha]
theorem exists_lattice_scale {E : Type*} [NontriviallyNormedField E]
    (π : E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (A : AddSubgroup E) (hAc : IsCompact (A : Set E))
    (hAo : IsOpen (A : Set E)) :
    ∃ k : ℕ,
      (∀ a ∈ A, ‖π ^ (k + 1) * a‖ < 1) ∧
      (∀ a ∈ A, ∀ b ∈ A, π ^ k * (a * b) ∈ A) := by
  obtain ⟨C₀, hC₀⟩ := hAc.isBounded.exists_norm_le
  let C := max 1 C₀
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : ∀ a ∈ A, ‖a‖ ≤ C := by
    intro a ha
    exact (hC₀ a ha).trans (le_max_right _ _)
  obtain ⟨ε, hεpos, hball⟩ := (Metric.isOpen_iff.mp hAo) 0 A.zero_mem
  have hsmall : ∀ z : E, ‖z‖ < ε → z ∈ A := by
    intro z hz
    apply hball
    simpa [Metric.mem_ball, dist_zero_left] using hz
  have hq : Filter.Tendsto (fun k : ℕ => ‖π‖ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hπ0.le hπ1
  have ht : 0 < min (ε / (C * C)) (1 / C) :=
    lt_min (div_pos hεpos (mul_pos hCpos hCpos)) (div_pos zero_lt_one hCpos)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖π‖ ^ k < min (ε / (C * C)) (1 / C) :=
    (hq.eventually (eventually_lt_nhds ht)).exists
  have hkε : ‖π‖ ^ k * (C * C) < ε := by
    have := (lt_min_iff.mp hk).1
    exact (lt_div_iff₀ (mul_pos hCpos hCpos)).mp this
  have hk1 : ‖π‖ ^ k * C < 1 := by
    have := (lt_min_iff.mp hk).2
    exact (lt_div_iff₀ hCpos).mp this
  refine ⟨k, ?_, ?_⟩
  · intro a ha
    rw [norm_mul, norm_pow]
    have hqa : ‖π‖ ^ k * ‖a‖ < 1 :=
      (mul_le_mul_of_nonneg_left (hC a ha) (pow_nonneg (norm_nonneg _) _)).trans_lt hk1
    calc
      ‖π‖ ^ (k + 1) * ‖a‖ = ‖π‖ * (‖π‖ ^ k * ‖a‖) := by ring
      _ < 1 := by nlinarith [mul_lt_mul_of_pos_left hqa hπ0]
  · intro a ha b hb
    apply hsmall
    rw [norm_mul, norm_pow, norm_mul]
    have hprod : ‖a‖ * ‖b‖ ≤ C * C :=
      mul_le_mul (hC a ha) (hC b hb) (norm_nonneg _) hCpos.le
    exact (mul_le_mul_of_nonneg_left hprod (pow_nonneg (norm_nonneg _) _)).trans_lt hkε
structure UnitLattice (E : Type*) [NontriviallyNormedField E] where
  π : E
  π_ne : π ≠ 0
  π_lt_one : ‖π‖ < 1
  k : ℕ
  A : AddSubgroup E
  π_mul_mem : ∀ a ∈ A, π * a ∈ A
  mul_mem : ∀ a ∈ A, ∀ b ∈ A, π ^ k * (a * b) ∈ A
  norm_lt_one : ∀ a ∈ A, ‖π ^ (k + 1) * a‖ < 1
  Acompact : IsCompact (A : Set E)
  Aopen : IsOpen (A : Set E)
noncomputable def UnitLattice.ofCompactOpen {E : Type*} [NontriviallyNormedField E]
    (π : E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (A : AddSubgroup E) (hAc : IsCompact (A : Set E))
    (hAo : IsOpen (A : Set E)) (hπA : ∀ a ∈ A, π * a ∈ A) : UnitLattice E := by
  let k := Classical.choose (exists_lattice_scale π hπ0 hπ1 A hAc hAo)
  let h := Classical.choose_spec (exists_lattice_scale π hπ0 hπ1 A hAc hAo)
  exact ⟨π, norm_pos_iff.mp hπ0, hπ1, k, A, hπA, h.2, h.1,
    hAc, hAo⟩
namespace UnitLattice
variable {E : Type*} [NontriviallyNormedField E] (D : UnitLattice E)
def scaledLevel (i : ℕ) : AddSubgroup E :=
  D.A.map (AddMonoidHom.mulLeft (D.π ^ (D.k + 1 + i)))
theorem mem_level (i : ℕ) (x : E) :
    x ∈ D.scaledLevel i ↔ ∃ a ∈ D.A, D.π ^ (D.k + 1 + i) * a = x := by
  rfl
theorem scaledLevel_antitone : Antitone D.scaledLevel := by
  apply antitone_nat_of_succ_le
  intro i x hx
  rcases (D.mem_level (i + 1) x).mp hx with ⟨a, ha, rfl⟩
  apply (D.mem_level i _).mpr
  refine ⟨D.π * a, D.π_mul_mem a ha, ?_⟩
  rw [show D.k + 1 + (i + 1) = (D.k + 1 + i) + 1 by omega, pow_succ]
  ring
theorem mul_pow_mem (n : ℕ) (a : E) (ha : a ∈ D.A) : D.π ^ n * a ∈ D.A := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ, mul_comm (D.π ^ n) D.π, mul_assoc]
    exact D.π_mul_mem _ ih
theorem mul_level (i : ℕ) {x y : E} (hx : x ∈ D.scaledLevel i) (hy : y ∈ D.scaledLevel i) :
    x * y ∈ D.scaledLevel (i + 1) := by
  rcases (D.mem_level i x).mp hx with ⟨a, ha, rfl⟩
  rcases (D.mem_level i y).mp hy with ⟨b, hb, rfl⟩
  apply (D.mem_level (i + 1) _).mpr
  have hA : D.π ^ i * (D.π ^ D.k * (a * b)) ∈ D.A :=
    D.mul_pow_mem i _ (D.mul_mem a ha b hb)
  refine ⟨D.π ^ i * (D.π ^ D.k * (a * b)), hA, ?_⟩
  have ht : D.k + 1 + (i + 1) + (i + D.k) = 2 * (D.k + 1 + i) := by omega
  calc
    D.π ^ (D.k + 1 + (i + 1)) * (D.π ^ i * (D.π ^ D.k * (a * b))) =
        D.π ^ (D.k + 1 + (i + 1) + (i + D.k)) * (a * b) := by
          simp [pow_add, mul_assoc, mul_comm, mul_left_comm]
    _ = (D.π ^ (D.k + 1 + i) * a) * (D.π ^ (D.k + 1 + i) * b) := by
      rw [ht, pow_mul]
      ring
theorem norm_level (i : ℕ) {x : E} (hx : x ∈ D.scaledLevel i) : ‖x‖ < 1 := by
  rcases (D.mem_level i x).mp hx with ⟨a, ha, rfl⟩
  have hpow : ‖D.π‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) D.π_lt_one.le
  have hpow' : D.π ^ (D.k + 1 + i) * a = D.π ^ i * (D.π ^ (D.k + 1) * a) := by
    rw [pow_add]
    ring
  rw [hpow', norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans_lt
    (by simpa using D.norm_lt_one a ha)
end UnitLattice
theorem one_add_inv_mem {E : Type*} [NontriviallyNormedField E] [CompleteSpace E]
    (B : AddSubgroup E) (hclosed : IsClosed (B : Set E))
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B)
    (hnorm : ∀ a ∈ B, ‖a‖ < 1)
    (x : Eˣ) (hx : (x : E) - 1 ∈ B) : ((x⁻¹ : Eˣ) : E) - 1 ∈ B := by
  let a : E := (x : E) - 1
  have haNorm : ‖-a‖ < 1 := by simpa using hnorm a hx
  have hsum : HasSum (fun n : ℕ => -a * (-a) ^ n) (-a * (1 + a)⁻¹) := by
    convert (hasSum_geometric_of_norm_lt_one haNorm).mul_left (-a) using 1; simp [a]
  have hpow : ∀ n : ℕ, (-a) ^ n * (-a) ∈ B := by
    intro n
    induction n with
    | zero => simpa [a] using B.neg_mem hx
    | succ n ih =>
      rw [pow_succ]
      exact hmul _ ih _ (B.neg_mem hx)
  have hpartial : ∀ n : ℕ, ∑ j ∈ Finset.range n, -a * (-a) ^ j ∈ B := by
    intro n
    apply B.sum_mem
    intro j hj
    rw [mul_comm]
    exact hpow j
  have hlim : -a * (1 + a)⁻¹ ∈ B :=
    hclosed.mem_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)
  convert hlim using 1
  have hxa : (x : E) = 1 + a := by simp [a]
  rw [Units.val_inv_eq_inv_val, hxa]
  have hne : (1 + a : E) ≠ 0 := by simp [← hxa]
  field_simp
  ring
namespace UnitLattice
variable {E : Type*} [NontriviallyNormedField E] (D : UnitLattice E)
theorem scaledLevel_isClosed (i : ℕ) : IsClosed (D.scaledLevel i : Set E) := by
  change IsClosed ((fun a : E => D.π ^ (D.k + 1 + i) * a) '' (D.A : Set E))
  exact (Homeomorph.mulLeft₀ _ (pow_ne_zero _ D.π_ne)).isClosedMap _
    (D.A.isClosed_of_isOpen D.Aopen)
theorem scaledLevel_isOpen (i : ℕ) : IsOpen (D.scaledLevel i : Set E) := by
  change IsOpen ((fun a : E => D.π ^ (D.k + 1 + i) * a) '' (D.A : Set E))
  exact (Homeomorph.mulLeft₀ _ (pow_ne_zero _ D.π_ne)).isOpenMap _ D.Aopen
variable [CompleteSpace E]
def unitSubgroup (i : ℕ) : Subgroup Eˣ where
  carrier := {x | (x : E) - 1 ∈ D.scaledLevel i}
  one_mem' := by
    change (1 : E) - 1 ∈ D.scaledLevel i
    simp
  mul_mem' := by
    intro x y hx hy
    have hxy : ((x : E) - 1) * ((y : E) - 1) ∈ D.scaledLevel i :=
      D.scaledLevel_antitone (Nat.le_succ i) (D.mul_level i hx hy)
    have heq : ((x : E) * (y : E) - 1) =
        ((x : E) - 1) + ((y : E) - 1) + ((x : E) - 1) * ((y : E) - 1) := by ring
    change ((x : E) * (y : E) - 1) ∈ D.scaledLevel i
    rw [heq]
    exact (D.scaledLevel i).add_mem ((D.scaledLevel i).add_mem hx hy) hxy
  inv_mem' := by
    intro x hx
    apply one_add_inv_mem (D.scaledLevel i) (D.scaledLevel_isClosed i) ?_ ?_ x hx
    · intro a ha b hb
      exact D.scaledLevel_antitone (Nat.le_succ i) (D.mul_level i ha hb)
    · intro a ha
      exact D.norm_level i ha
theorem unitSubgroup_isClosed (i : ℕ) : IsClosed (D.unitSubgroup i : Set Eˣ) := by
  change IsClosed ((fun x : Eˣ => (x : E) - 1) ⁻¹' (D.scaledLevel i : Set E))
  exact (D.scaledLevel_isClosed i).preimage (Units.continuous_val.sub continuous_const)
theorem unitSubgroup_isOpen (i : ℕ) : IsOpen (D.unitSubgroup i : Set Eˣ) := by
  change IsOpen ((fun x : Eˣ => (x : E) - 1) ⁻¹' (D.scaledLevel i : Set E))
  exact (D.scaledLevel_isOpen i).preimage (Units.continuous_val.sub continuous_const)
theorem unitSubgroup_antitone : Antitone D.unitSubgroup := by
  intro i j hij x hx
  exact D.scaledLevel_antitone hij hx
theorem unitSubgroup_norm_eq_one [IsUltrametricDist E]
    (i : ℕ) {x : Eˣ} (hx : x ∈ D.unitSubgroup i) : ‖(x : E)‖ = 1 := by
  have ha : ‖(x : E) - 1‖ < 1 := D.norm_level i hx
  have hxp : (x : E) = 1 + ((x : E) - 1) := by ring
  rw [hxp]
  exact norm_one_add_of_norm_lt_one ha
end UnitLattice
namespace UnitLattice
variable {E : Type*} [NontriviallyNormedField E] (D : UnitLattice E)
theorem scaledLevel_separated (x : E) (hx : ∀ i : ℕ, x ∈ D.scaledLevel i) : x = 0 := by
  obtain ⟨C, hC⟩ := D.Acompact.isBounded.exists_norm_le
  have hbound : ∀ i : ℕ, ‖x‖ ≤ ‖D.π‖ ^ (D.k + 1 + i) * C := by
    intro i
    rcases (D.mem_level i x).mp (hx i) with ⟨a, ha, rfl⟩
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hC a ha) (pow_nonneg (norm_nonneg _) _)
  have hlim : Filter.Tendsto (fun i : ℕ => ‖D.π‖ ^ (D.k + 1 + i) * C)
      Filter.atTop (nhds 0) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg D.π) D.π_lt_one
    convert hq.mul_const (‖D.π‖ ^ (D.k + 1) * C) using 1
    · funext i
      rw [pow_add]
      ring
    · simp
  have hxle : ‖x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
  exact norm_eq_zero.mp (le_antisymm hxle (norm_nonneg x))
variable [CompleteSpace E]
theorem unitSubgroup_separated : ⨅ i, D.unitSubgroup i = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hx0 : (x : E) - 1 = 0 :=
    D.scaledLevel_separated _ (fun i => (Subgroup.mem_iInf.mp hx i))
  apply Units.ext
  exact sub_eq_zero.mp hx0
end UnitLattice
theorem prod_one_add_mod {E ι : Type*} [CommRing E]
    (B C : AddSubgroup E) (hCB : C ≤ B)
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ C)
    (s : Finset ι) (f : ι → E) (hf : ∀ j ∈ s, f j ∈ B) :
    (∏ j ∈ s, (1 + f j)) - 1 - ∑ j ∈ s, f j ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hfj : f j ∈ B := hf j (Finset.mem_insert_self ..)
    have hfs : ∀ a ∈ s, f a ∈ B := by
      intro a ha
      exact hf a (Finset.mem_insert_of_mem ha)
    have he := ih hfs
    have hsum : ∑ a ∈ s, f a ∈ B := B.sum_mem fun a ha => hfs a ha
    have hprodsub : (∏ a ∈ s, (1 + f a)) - 1 ∈ B := by
      have heq : (∏ a ∈ s, (1 + f a)) - 1 =
          ((∏ a ∈ s, (1 + f a)) - 1 - ∑ a ∈ s, f a) + ∑ a ∈ s, f a := by ring
      rw [heq]
      exact B.add_mem (hCB he) hsum
    have hcross : f j * ((∏ a ∈ s, (1 + f a)) - 1) ∈ C :=
      hmul _ hfj _ hprodsub
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have heq : (1 + f j) * (∏ a ∈ s, (1 + f a)) - 1 -
        (f j + ∑ a ∈ s, f a) =
        ((∏ a ∈ s, (1 + f a)) - 1 - ∑ a ∈ s, f a) +
          f j * ((∏ a ∈ s, (1 + f a)) - 1) := by ring
    rw [heq]
    exact C.add_mem he hcross
theorem div_mod_of_sub_mem {E : Type*} [Field E]
    (B C : AddSubgroup E) (hCB : C ≤ B)
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ C)
    (u z : Eˣ) (hzd : ((z⁻¹ : Eˣ) : E) - 1 ∈ B)
    (hdiff : (u : E) - (z : E) ∈ C) :
    (((u / z : Eˣ) : E) - 1) ∈ C := by
  have hcross : ((u : E) - (z : E)) * (((z⁻¹ : Eˣ) : E) - 1) ∈ C :=
    hmul _ (hCB hdiff) _ hzd
  have heq : (((u / z : Eˣ) : E) - 1) =
      ((u : E) - (z : E)) +
        ((u : E) - (z : E)) * (((z⁻¹ : Eˣ) : E) - 1) := by
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [z.ne_zero]
    ring
  rw [heq]
  exact C.add_mem hdiff hcross
def unitOneAdd {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    (a : E) (ha : ‖a‖ < 1) : Eˣ :=
  Units.mk0 (1 + a) (by
    have hn : ‖(1 + a : E)‖ = 1 := norm_one_add_of_norm_lt_one ha
    intro h
    simp [h] at hn)
theorem unitOneAdd_val {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E]
    (a : E) (ha : ‖a‖ < 1) : (unitOneAdd a ha : E) = 1 + a := rfl
theorem prod_units_mod {E ι : Type*} [Field E]
    (B C : AddSubgroup E) (hCB : C ≤ B)
    (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ C)
    (s : Finset ι) (f : ι → Eˣ) (hf : ∀ j ∈ s, (f j : E) - 1 ∈ B) :
    ((∏ j ∈ s, f j : Eˣ) : E) - 1 - ∑ j ∈ s, ((f j : E) - 1) ∈ C := by
  convert prod_one_add_mod B C hCB hmul s (fun j => (f j : E) - 1) hf using 1; simp
theorem div_unit_linear_mod {E : Type*} [Field E]
    (B C : AddSubgroup E) (hmul : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ C)
    (u z : Eˣ) (hu : (u : E) - 1 ∈ B) (hz : (z : E) - 1 ∈ B)
    (hzi : ((z⁻¹ : Eˣ) : E) - 1 ∈ B) :
    (((u / z : Eˣ) : E) - 1) - ((u : E) - (z : E)) ∈ C := by
  have hdiff : (u : E) - (z : E) ∈ B := by
    convert B.sub_mem hu hz using 1; ring
  have hcross := hmul _ hdiff _ hzi
  have heq : (((u / z : Eˣ) : E) - 1) - ((u : E) - (z : E)) =
      ((u : E) - (z : E)) * (((z⁻¹ : Eˣ) : E) - 1) := by
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp [z.ne_zero]
  rw [heq]
  exact hcross
def UnitLattice.oneAdd {E : Type*} [NontriviallyNormedField E]
    [CompleteSpace E] [IsUltrametricDist E] (D : UnitLattice E) (i : ℕ) (a : E)
    (ha : a ∈ D.scaledLevel i) : Eˣ :=
  unitOneAdd a (D.norm_level i ha)
theorem UnitLattice.oneAdd_val {E : Type*} [NontriviallyNormedField E]
    [CompleteSpace E] [IsUltrametricDist E] (D : UnitLattice E) (i : ℕ) (a : E)
    (ha : a ∈ D.scaledLevel i) : (D.oneAdd i a ha : E) = 1 + a :=
  unitOneAdd_val _ _
theorem UnitLattice.oneAdd_mem {E : Type*} [NontriviallyNormedField E]
    [CompleteSpace E] [IsUltrametricDist E] (D : UnitLattice E) (i : ℕ) (a : E)
    (ha : a ∈ D.scaledLevel i) : D.oneAdd i a ha ∈ D.unitSubgroup i := by
  change (D.oneAdd i a ha : E) - 1 ∈ D.scaledLevel i
  simpa only [D.oneAdd_val, add_sub_cancel_left] using ha
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K}
namespace PseudolatticeBasis.IsPeriod
variable {B : PseudolatticeBasis F}
private def differenceHom {ε : K} (h : B.IsPeriod ε) :
    B.submodule →+ B.submodule := by
  refine AddMonoidHom.mk' (fun x => ⟨(ε - 1) * x, ?_⟩) ?_
  · simpa [sub_mul] using B.submodule.sub_mem (h.mul_mem x.property) x.property
  · intro x y
    apply Subtype.ext
    change (ε - 1) * ((x + y : B.submodule) : K) =
      (ε - 1) * (x : K) + (ε - 1) * (y : K)
    simp [mul_add]
private theorem modN_mkQ_nsmul (G : Type*) [AddCommGroup G] (p : ℕ) (x : G) :
    ModN.mkQ p (p • x) = 0 := by
  change (LinearMap.range (LinearMap.lsmul ℤ G p)).mkQ (p • x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨x, ?_⟩
  simp
private def differenceModHom {ε : K} (h : B.IsPeriod ε) (p : ℕ) :
    ModN B.submodule p →+ ModN B.submodule p :=
  (ModN.liftEquiv).symm ⟨(ModN.mkQ p).comp h.differenceHom, by
    intro x
    change p • (ModN.mkQ p) (h.differenceHom x) = 0
    rw [← map_nsmul]
    exact modN_mkQ_nsmul _ p _⟩
private theorem differenceModHom_mkQ {ε : K} (h : B.IsPeriod ε) (p : ℕ)
    (x : B.submodule) :
    h.differenceModHom p (ModN.mkQ p x) = ModN.mkQ p (h.differenceHom x) := by
  rfl
private def torsionToDifferenceKer {ε : K} (h : B.IsPeriod ε) (p : ℕ) :
    {g : finiteDilogGroup h.matrix // p • g = 0} → (h.differenceModHom p).ker := by
  intro g
  let x : B.torsionLattice ε := Classical.choose (h.residueHom_surjective g.1)
  have hx : h.residueHom x = g.1 := Classical.choose_spec (h.residueHom_surjective g.1)
  have hpx : (p : K) * (x : K) ∈ B.submodule := by
    exact (h.residueHom_nsmul_eq_zero_iff x p).mp (by simpa only [hx] using g.2)
  let y : B.submodule := ⟨(p : K) * (x : K), hpx⟩
  have hdy : h.differenceHom y = p • (⟨(ε - 1) * (x : K), x.property⟩ : B.submodule) := by
    apply Subtype.ext
    change (ε - 1) * ((p : K) * (x : K)) =
      (p • (⟨(ε - 1) * (x : K), x.property⟩ : B.submodule) : K)
    simp [nsmul_eq_mul, mul_left_comm]
  refine ⟨ModN.mkQ p y, ?_⟩
  change h.differenceModHom p (ModN.mkQ p y) = 0
  rw [h.differenceModHom_mkQ, hdy]
  exact modN_mkQ_nsmul _ p _
private theorem torsionToDifferenceKer_injective {ε : K} (h : B.IsPeriod ε)
    {p : ℕ} [Fact p.Prime] : Function.Injective (h.torsionToDifferenceKer p) := by
  intro a b hab
  let xa : B.torsionLattice ε := Classical.choose (h.residueHom_surjective a.1)
  let xb : B.torsionLattice ε := Classical.choose (h.residueHom_surjective b.1)
  have ha : h.residueHom xa = a.1 := Classical.choose_spec (h.residueHom_surjective a.1)
  have hb : h.residueHom xb = b.1 := Classical.choose_spec (h.residueHom_surjective b.1)
  have hq := congrArg Subtype.val hab
  change ModN.mkQ p
    (⟨(p : K) * (xa : K), by
      exact (h.residueHom_nsmul_eq_zero_iff xa p).mp (by simpa [ha] using a.2)⟩ : B.submodule) =
    ModN.mkQ p
    (⟨(p : K) * (xb : K), by
      exact (h.residueHom_nsmul_eq_zero_iff xb p).mp (by simpa [hb] using b.2)⟩ : B.submodule) at hq
  have hmem := ((Submodule.Quotient.eq
    (LinearMap.range (LinearMap.lsmul ℤ B.submodule p))).mp hq)
  obtain ⟨z, hz⟩ := hmem
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hdiff : (xa : K) - (xb : K) ∈ B.submodule := by
    have heq : (p : K) * ((xa : K) - (xb : K)) = (p : K) * (z : K) := by
      have hh := congrArg (fun t : B.submodule => (t : K)) hz
      simpa [nsmul_eq_mul, mul_sub] using hh.symm
    have : (xa : K) - (xb : K) = (z : K) := mul_left_cancel₀ hp0 heq
    rw [this]
    exact z.property
  have hr : h.residueHom xa = h.residueHom xb := by
    have hm : h.residueHom (xa - xb) = 0 :=
      (h.residueHom_eq_zero_iff (xa - xb)).mpr (by simpa using hdiff)
    simpa only [map_sub, sub_eq_zero] using hm
  exact Subtype.ext (ha ▸ hb ▸ hr)
private theorem differenceModHom_not_mem_ker {ε : K} (h : B.IsPeriod ε)
    {p : ℕ} [Fact p.Prime]
    (hε : ∃ y ∈ B.submodule, (ε - 1) / p * y ∉ B.submodule) :
    ∃ q : ModN B.submodule p, q ∉ (h.differenceModHom p).ker := by
  obtain ⟨y, hy, hnot⟩ := hε
  let yy : B.submodule := ⟨y, hy⟩
  refine ⟨ModN.mkQ p yy, ?_⟩
  intro hk
  have hz : ModN.mkQ p (h.differenceHom yy) = 0 := by
    have hm : h.differenceModHom p (ModN.mkQ p yy) = 0 := hk
    simpa only [h.differenceModHom_mkQ] using hm
  change (LinearMap.range (LinearMap.lsmul ℤ B.submodule p)).mkQ
    (h.differenceHom yy) = 0 at hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨z, hz⟩ := hz
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have heq : (p : K) * (z : K) = (ε - 1) * y := by
    have hh := congrArg (fun t : B.submodule => (t : K)) hz
    simpa [nsmul_eq_mul, yy, differenceHom] using hh
  have hdiv : (ε - 1) / (p : K) * y = (z : K) := by
    apply mul_left_cancel₀ hp0
    calc
      (p : K) * ((ε - 1) / (p : K) * y) = (ε - 1) * y := by
        field_simp [hp0]
      _ = (p : K) * z := heq.symm
  exact hnot (hdiv ▸ z.property)
private theorem differenceKer_card_le {ε : K} (h : B.IsPeriod ε) {p : ℕ}
    [Fact p.Prime]
    (hε : ∃ y ∈ B.submodule, (ε - 1) / p * y ∉ B.submodule) :
    Nat.card (h.differenceModHom p).ker ≤ p := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have : Module.Free ℤ B.submodule := Module.Free.of_basis B.basis
  have : Module.Finite ℤ B.submodule := Module.Finite.of_basis B.basis
  let f := h.differenceModHom p
  have hv : Nat.card (ModN B.submodule p) = p ^ 2 := by
    calc
      _ = Nat.card (Fin 2 → ZMod p) :=
        Nat.card_congr ((ModN.basis B.basis).equivFun).toEquiv
      _ = p ^ 2 := by simp
  obtain ⟨q, hq⟩ := h.differenceModHom_not_mem_ker hε
  have hproper : f.ker < ⊤ := (lt_top_iff_ne_top).2 (by
    intro heq
    exact hq (heq ▸ AddSubgroup.mem_top q))
  have hdlt : Nat.card f.ker < p ^ 2 := by
    simpa [hv] using AddSubgroup.card_lt_of_lt hproper
  have hdvd : Nat.card f.ker ∣ p ^ 2 := by
    have hh := AddSubgroup.card_dvd_of_le (show f.ker ≤ ⊤ from le_top)
    simpa [hv] using hh
  obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow (Fact.out : Nat.Prime p)).mp hdvd
  rw [heq]
  interval_cases k
  · simpa using (Fact.out : Nat.Prime p).one_le
  · simp
  · omega
theorem card_torsion_eq_prime {ε : K} (h : B.IsPeriod ε) {p : ℕ} [Fact p.Prime]
    (hp : p ∣ finiteDilogOrder h.matrix)
    (hε : ∃ y ∈ B.submodule, (ε - 1) / p * y ∉ B.submodule) :
    Nat.card {g : finiteDilogGroup h.matrix // p • g = 0} = p := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  have : Module.Free ℤ B.submodule := Module.Free.of_basis B.basis
  have : Module.Finite ℤ B.submodule := Module.Finite.of_basis B.basis
  have hu : Nat.card {g : finiteDilogGroup h.matrix // p • g = 0} ≤ p :=
    (Nat.card_le_card_of_injective (h.torsionToDifferenceKer p)
      h.torsionToDifferenceKer_injective).trans (h.differenceKer_card_le hε)
  have hGcard : Nat.card (finiteDilogGroup h.matrix) = finiteDilogOrder h.matrix := by
    rw [Nat.card_eq_fintype_card]
    exact card_fixedCharacteristics h.matrix _
      (det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint)
  have hpG : p ∣ Nat.card (finiteDilogGroup h.matrix) := by
    rw [hGcard]
    exact hp
  let H : AddSubgroup (finiteDilogGroup h.matrix) := (nsmulAddMonoidHom p).ker
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' p hpG
  have hpg : g ∈ H := (addOrderOf_dvd_iff_nsmul_eq_zero).mp (by rw [hg])
  let t : H := ⟨g, hpg⟩
  have ht : addOrderOf t = p := (AddSubgroup.addOrderOf_mk g hpg).trans hg
  have hdiv : p ∣ Nat.card H := ht ▸ addOrderOf_dvd_natCard t
  have hl : p ≤ Nat.card {g : finiteDilogGroup h.matrix // p • g = 0} := by
    change p ≤ Nat.card H
    exact Nat.le_of_dvd Nat.card_pos hdiv
  exact le_antisymm hu hl
private def primaryNumeratorHom {η : K} (h : B.IsPeriod η) {p s : ℕ}
    [Fact p.Prime] {T : K}
    (hT : η - 1 = (p : K) ^ s * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule) :
    B.submodule →+ finiteDilogGroup h.matrix := by
  let n : K := (p : K) ^ s
  refine AddMonoidHom.mk' (fun x => h.residueHom ⟨(x : K) / n, ?_⟩) ?_
  · change (η - 1) * ((x : K) / n) ∈ B.submodule
    have heq : (η - 1) * ((x : K) / n) = T * x := by
      rw [hT]
      simp only [n]
      have hn : (p : K) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast
        (Fact.out : Nat.Prime p).ne_zero)
      field_simp [hn]
    rw [heq]
    exact hTI x x.property
  · intro x y
    rw [← map_add]
    apply congrArg h.residueHom
    apply Subtype.ext
    change (((x + y : B.submodule) : K) / n) =
      ((x : K) / n) + ((y : K) / n)
    simp [add_div]
private theorem primaryNumeratorHom_nsmul {η : K} (h : B.IsPeriod η)
    {p s : ℕ} [Fact p.Prime] {T : K} (hT : η - 1 = (p : K) ^ s * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule) (x : B.submodule) :
    p ^ s • h.primaryNumeratorHom hT hTI x = 0 := by
  let n : K := (p : K) ^ s
  have hn : n ≠ 0 := pow_ne_zero _ (by exact_mod_cast
    (Fact.out : Nat.Prime p).ne_zero)
  change p ^ s • h.residueHom _ = 0
  apply (h.residueHom_nsmul_eq_zero_iff _ (p ^ s)).mpr
  have heq : (p : K) ^ s * ((x : K) / n) = (x : K) := by
    change n * ((x : K) / n) = (x : K)
    field_simp [hn]
  change ((p ^ s : ℕ) : K) * ((x : K) / n) ∈ B.submodule
  simp only [Nat.cast_pow] at *
  rw [heq]
  exact x.property
private theorem primaryNumeratorHom_eq_zero {η : K} (h : B.IsPeriod η)
    {p s : ℕ} [Fact p.Prime] {T : K} (hT : η - 1 = (p : K) ^ s * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule) (x : B.submodule)
    (hx : h.primaryNumeratorHom hT hTI x = 0) :
    ModN.mkQ (p ^ s) x = 0 := by
  have hn : (p : K) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast
    (Fact.out : Nat.Prime p).ne_zero)
  have hmem : (x : K) / (p : K) ^ s ∈ B.submodule :=
    (h.residueHom_eq_zero_iff _).mp hx
  change (LinearMap.range (LinearMap.lsmul ℤ B.submodule (p ^ s))).mkQ x = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨⟨(x : K) / (p : K) ^ s, hmem⟩, ?_⟩
  apply Subtype.ext
  change (p ^ s : ℤ) • ((x : K) / (p : K) ^ s) = (x : K)
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast] using
    (mul_div_cancel₀ (x : K) hn)
private theorem mem_of_primary {p : ℕ} {T : K}
    (hTp : ∀ y : K, T * y ∈ B.submodule → (p : K) * y ∈ B.submodule →
      y ∈ B.submodule) (y : K) (hTy : T * y ∈ B.submodule)
    (n : ℕ) (hpy : (p : K) ^ n * y ∈ B.submodule) : y ∈ B.submodule := by
  induction n generalizing y with
  | zero => simpa using hpy
  | succ n ih =>
      apply hTp y hTy
      apply ih ((p : K) * y)
      · have hm := B.submodule.smul_mem (p : ℤ) hTy
        convert hm using 1
        simp only [zsmul_eq_mul, Int.cast_natCast]
        ring
      · convert hpy using 1
        ring
private theorem primaryNumeratorHom_covers {η : K} (h : B.IsPeriod η)
    {p s : ℕ} [Fact p.Prime] {T : K}
    (hT : η - 1 = (p : K) ^ s * T)
    (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule)
    (hTp : ∀ y : K, T * y ∈ B.submodule → (p : K) * y ∈ B.submodule →
      y ∈ B.submodule)
    (q : ModN B.submodule (p ^ s) →+ finiteDilogGroup h.matrix)
    (hq : ∀ x : B.submodule,
      q (ModN.mkQ (p ^ s) x) = h.primaryNumeratorHom hT hTI x)
    (g : finiteDilogGroup h.matrix) (n : ℕ) (hg : p ^ n • g = 0) :
    g ∈ Set.range q := by
  obtain ⟨x, rfl⟩ := h.residueHom_surjective g
  have hpx : (p : K) ^ n * (x : K) ∈ B.submodule := by
    simpa only [Nat.cast_pow] using (h.residueHom_nsmul_eq_zero_iff x (p ^ n)).mp hg
  have hTy : T * ((p : K) ^ s * (x : K)) ∈ B.submodule := by
    have hx : (η - 1) * (x : K) ∈ B.submodule := x.property
    rw [hT] at hx
    convert hx using 1
    ring
  have hpy : (p : K) ^ n * ((p : K) ^ s * (x : K)) ∈ B.submodule := by
    have hm := B.submodule.smul_mem (p ^ s : ℤ) hpx
    convert hm using 1
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
    ring
  have hy : (p : K) ^ s * (x : K) ∈ B.submodule :=
    mem_of_primary hTp _ hTy n hpy
  let y : B.submodule := ⟨(p : K) ^ s * (x : K), hy⟩
  refine ⟨ModN.mkQ (p ^ s) y, ?_⟩
  rw [hq]
  apply congrArg h.residueHom
  apply Subtype.ext
  change ((y : K) / (p : K) ^ s) = (x : K)
  have hp0 : (p : K) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast
    (Fact.out : Nat.Prime p).ne_zero)
  simp [y, hp0]
theorem exists_primaryEmbedding {η : K} (h : B.IsPeriod η) {p : ℕ} [Fact p.Prime] {s : ℕ}
    {T : K} (hT : η - 1 = (p : K) ^ s * T) (hTI : ∀ x ∈ B.submodule, T * x ∈ B.submodule)
    (hTp : ∀ y : K, T * y ∈ B.submodule → (p : K) * y ∈ B.submodule → y ∈ B.submodule) :
    ∃ e : (Fin 2 → ZMod (p ^ s)) →+ finiteDilogGroup h.matrix,
      Function.Injective e ∧
        ∀ (g : finiteDilogGroup h.matrix) (n : ℕ), p ^ n • g = 0 → g ∈ Set.range e := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero⟩
  let f : B.submodule →+ finiteDilogGroup h.matrix := h.primaryNumeratorHom hT hTI
  let q : ModN B.submodule (p ^ s) →+ finiteDilogGroup h.matrix :=
    (ModN.liftEquiv).symm ⟨f, h.primaryNumeratorHom_nsmul hT hTI⟩
  let b : ModN B.submodule (p ^ s) ≃ₗ[ZMod (p ^ s)] Fin 2 → ZMod (p ^ s) :=
    (ModN.basis B.basis).equivFun
  have hq (x : B.submodule) : q (ModN.mkQ (p ^ s) x) = f x := by
    rfl
  have hqi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).2
    intro u hu
    obtain ⟨x, rfl⟩ :=
      (LinearMap.range (LinearMap.lsmul ℤ B.submodule (p ^ s))).mkQ_surjective u
    exact h.primaryNumeratorHom_eq_zero hT hTI x (hq x ▸ hu)
  let e : (Fin 2 → ZMod (p ^ s)) →+ finiteDilogGroup h.matrix :=
    q.comp b.symm.toAddMonoidHom
  refine ⟨e, hqi.comp b.symm.injective, ?_⟩
  intro g n hg
  obtain ⟨u, hu⟩ := h.primaryNumeratorHom_covers hT hTI hTp q hq g n hg
  refine ⟨b u, ?_⟩
  change q (b.symm (b u)) = g
  simpa using hu
end PseudolatticeBasis.IsPeriod
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
namespace PseudolatticeBasis.IsPeriod
theorem mul_mem_span (h : B.IsPeriod ε) {y : K} (hy : y ∈ Submodule.span ℤ {B.tau, 1}) :
    ε * y ∈ Submodule.span ℤ {B.tau, 1} := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  convert (Submodule.span ℤ {B.tau, 1}).add_mem
    ((Submodule.span ℤ {B.tau, 1}).smul_mem a h.mul_tau_mem)
    ((Submodule.span ℤ {B.tau, 1}).smul_mem b h.mem) using 1
  simp [zsmul_eq_mul]
  ring
theorem pow (h : B.IsPeriod ε) {n : ℕ} (hn : 0 < n) : B.IsPeriod (ε ^ n) := by
  have hspan : ∀ (k : ℕ) {y : K}, y ∈ Submodule.span ℤ {B.tau, 1} →
      ε ^ k * y ∈ Submodule.span ℤ {B.tau, 1} := by
    intro k
    induction k with
    | zero =>
        intro y hy
        simpa using hy
    | succ k ih =>
        intro y hy
        simpa only [pow_succ', mul_assoc] using h.mul_mem_span (ih hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hspan n (Submodule.subset_span (by simp))
  · simpa using hspan n (y := (1 : K)) (Submodule.subset_span (by simp))
  · simp [map_pow, h.norm_one]
  · simpa only [map_pow] using one_lt_pow₀ h.one_lt hn.ne'
theorem matrix_pow (h : B.IsPeriod ε) {n : ℕ} (hn : 0 < n) :
    (h.pow hn).matrix = h.matrix ^ n := by
  have hpair (k : ℕ) : IsPairMap ((h.matrix ^ k : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      B.tau (ε ^ k) B.tau := by
    induction k with
    | zero => simpa only [pow_zero, Matrix.SpecialLinearGroup.coe_one] using
        (IsPairMap.one B.tau)
    | succ k ih =>
        simpa only [pow_succ, Matrix.SpecialLinearGroup.coe_mul] using
          h.isPairMap_matrix.mul ih
  exact ((h.pow hn).matrix_eq_of_isPairMap (hpair n)).symm
theorem characteristic_mul (h : B.IsPeriod ε) (x : K) :
    B.characteristic (ε * x) =
      ratVecAction ((h.matrix⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic x) := by
  have hchar := h.characteristic_inv_mul (ε * x)
  have hx : ε⁻¹ * (ε * x) = x := by simp [h.ne_zero]
  rw [hx] at hchar
  rw [hchar, ratVecAction_inv_ratVecAction]
end PseudolatticeBasis.IsPeriod
theorem pseudolatticeDilog_pow_period (h : B.IsPeriod ε) {n : ℕ} (hn : 0 < n) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) :
    pseudolatticeDilog (h.pow hn) x = pseudolatticeDilog h x ^ n := by
  have hr := (h.mem_gammaSubgroup_characteristic_iff x).mpr hx
  have hden : 0 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta := by
    rw [h.fltDenominator_matrix]
    exact lt_trans zero_lt_one h.one_lt
  have hsqrt (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
      Real.sqrt (a ^ k) = Real.sqrt a ^ k := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul ha, ← Real.rpow_mul ha, mul_comm]
  unfold pseudolatticeDilog
  rw [h.matrix_pow hn]
  by_cases hint : IsIntegralIndex (B.characteristic x)
  · rw [finiteDilogValue_of_isIntegralIndex (h.matrix ^ n) B.beta hint,
      finiteDilogValue_of_isIntegralIndex h.matrix B.beta hint,
      fltDenominator_pow_of_flt_eq_self hden.ne' h.flt_matrix,
      hsqrt _ hden.le]
    norm_cast
  · rw [finiteDilogValue_of_not_isIntegralIndex (h.matrix ^ n) B.beta hint,
      finiteDilogValue_of_not_isIntegralIndex h.matrix B.beta hint,
      sfModularCocycleReal'_of_mem (pow_mem_gammaSubgroup hr n) B.beta,
      sfModularCocycleReal'_of_mem hr B.beta,
      etaMultiplier_pow_of_flt_eq_self (τ := B.tau) B.other_lt.ne h.flt_matrix
        (by change 1 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta
            rw [h.fltDenominator_matrix]
            exact h.one_lt) n,
      sfModularCocycleRealTotal_pow_of_flt_eq_self hr B.beta_irrational hint
        h.flt_matrix hden n,
      div_pow]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K}
namespace PseudolatticeBasis
def saturation (B : PseudolatticeBasis F) (ε : K) (Ψ : AddChar K ℂ) (i : ℕ) :
    Submodule ℤ K :=
  { carrier := {x | (ε - 1) ^ i * x ∈ B.submodule ∧ ∀ k : ℕ, Ψ (ε ^ k * x) = 1}, add_mem' := by
      intro x y hx hy
      refine ⟨?_, ?_⟩
      · simpa only [mul_add] using B.submodule.add_mem hx.1 hy.1
      · intro k
        simp only [mul_add, Ψ.map_add_eq_mul, hx.2 k, hy.2 k, one_mul]
    zero_mem' := by
      refine ⟨by simp, ?_⟩
      intro k
      simp
    smul_mem' := by
      intro z x hx
      refine ⟨?_, ?_⟩
      · simpa only [zsmul_eq_mul, mul_left_comm, mul_assoc] using
          B.submodule.smul_mem z hx.1
      · intro k
        rw [show ε ^ k * (z • x) = z • (ε ^ k * x) by
          simp only [zsmul_eq_mul]; ring, Ψ.map_zsmul_eq_zpow, hx.2 k]
        simp }
variable {B : PseudolatticeBasis F} {ε : K} {Ψ : AddChar K ℂ}
theorem mem_saturation {i : ℕ} {x : K} :
    x ∈ B.saturation ε Ψ i ↔ (ε - 1) ^ i * x ∈ B.submodule ∧ ∀ k : ℕ, Ψ (ε ^ k * x) = 1 :=
  Iff.rfl
private theorem card_p_torsion_le {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} [NeZero p] (χ : AddChar G ℂ)
    (hfaith : ∀ g : G, p • g = 0 → χ g = 1 → g = 0) :
    Nat.card {g : G // p • g = 0} ≤ p := by
  let T := {g : G // p • g = 0}
  let f : T → rootsOfUnity p ℂ := fun g =>
    ⟨Units.mk0 (χ g.1) (χ.val_isUnit g.1).ne_zero,
      (mem_rootsOfUnity p _).mpr (by
        apply Units.ext
        have hpow : χ g.1 ^ p = 1 := by
          rw [← χ.map_nsmul_eq_pow, g.2]
          exact χ.map_zero_eq_one
        simpa using hpow)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hchar : χ a.1 = χ b.1 := by
      have hh := congrArg (fun z : rootsOfUnity p ℂ => ((z : ℂˣ) : ℂ)) hab
      simpa only [f, Units.val_mk0] using hh
    have hdiff : χ (a.1 - b.1) = 1 := by
      rw [χ.map_sub_eq_div, hchar, div_self (χ.val_isUnit b.1).ne_zero]
    have hpab : p • (a.1 - b.1) = 0 := by rw [smul_sub, a.2, b.2, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (hfaith _ hpab hdiff))
  calc
    Nat.card T ≤ Nat.card (rootsOfUnity p ℂ) := Nat.card_le_card_of_injective f hf
    _ = p := Complex.card_rootsOfUnity p
private theorem prime_le_card_p_torsion {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card G) :
    p ≤ Nat.card {g : G // p • g = 0} := by
  let T : AddSubgroup G := (nsmulAddMonoidHom p).ker
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' p hp
  have hpg : g ∈ T := (addOrderOf_dvd_iff_nsmul_eq_zero).mp (by rw [hg])
  let t : T := ⟨g, hpg⟩
  have ht : addOrderOf t = p := (AddSubgroup.addOrderOf_mk g hpg).trans hg
  have hdiv : p ∣ Nat.card T := ht ▸ addOrderOf_dvd_natCard t
  have hle : p ≤ Nat.card T := Nat.le_of_dvd Nat.card_pos hdiv
  exact hle
private def coordinateForm (B : PseudolatticeBasis F) (s : Fin 2 → ℤ) (x : K) : ℚ :=
  (s 0 : ℚ) * B.characteristic x 0 + (s 1 : ℚ) * B.characteristic x 1
private def coordinateChar (B : PseudolatticeBasis F) (s : Fin 2 → ℤ) : AddChar K ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * (B.coordinateForm s x : ℂ))
  map_zero_eq_one' := by simp [coordinateForm]
  map_add_eq_mul' x y := by
    have hf : B.coordinateForm s (x + y) =
        B.coordinateForm s x + B.coordinateForm s y := by
      simp only [coordinateForm, B.characteristic_add, Pi.add_apply]
      ring
    simp only [hf, Rat.cast_add]
    rw [show 2 * Real.pi * Complex.I *
        ((B.coordinateForm s x : ℂ) + (B.coordinateForm s y : ℂ)) =
        2 * Real.pi * Complex.I * (B.coordinateForm s x : ℂ) +
          2 * Real.pi * Complex.I * (B.coordinateForm s y : ℂ) by ring,
      Complex.exp_add]
private noncomputable def integralCoordinateChar (N : ℕ) [NeZero N] (s : Fin 2 → ℤ) :
    AddChar (Fin 2 → ZMod N) ℂ :=
  residueCoordinateChar N (fun i => (s i : ZMod N))
private theorem exists_integralCoordinateChar (N : ℕ) [NeZero N]
    (χ : AddChar (Fin 2 → ZMod N) ℂ) :
    ∃ s : Fin 2 → ℤ, χ = integralCoordinateChar N s := by
  obtain ⟨c, hc⟩ := exists_residueCoordinateChar N χ
  let s : Fin 2 → ℤ := fun i => (c i).val
  refine ⟨s, ?_⟩
  have hs : (fun i => (s i : ZMod N)) = c := by
    funext i
    simp [s]
  change χ = residueCoordinateChar N (fun i => (s i : ZMod N))
  rwa [hs]
private theorem coordinateChar_eq_one_of_mem (s : Fin 2 → ℤ) {x : K}
    (hx : x ∈ B.submodule) : B.coordinateChar s x = 1 := by
  obtain ⟨z₀, hz₀⟩ := ((B.isIntegralIndex_characteristic_iff x).mpr hx) 0
  obtain ⟨z₁, hz₁⟩ := ((B.isIntegralIndex_characteristic_iff x).mpr hx) 1
  change Complex.exp (2 * Real.pi * Complex.I * (B.coordinateForm s x : ℂ)) = 1
  apply (exp_two_pi_I_ratCast_eq_one_iff _).mpr
  refine ⟨s 0 * z₀ + s 1 * z₁, ?_⟩
  simp only [coordinateForm, hz₀, hz₁]
  push_cast
  ring
private theorem proportional_of_linear_kernel {s r t : Fin 2 → ℚ}
    (hs : s ≠ 0) (hr : r ≠ 0)
    (hsr : s 0 * r 0 + s 1 * r 1 = 0)
    (hst : s 0 * t 0 + s 1 * t 1 = 0) :
    ∃ q : ℚ, t = q • r := by
  have hsne : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hs
    funext i
    fin_cases i <;> simp [hh.1, hh.2]
  have hc : t 0 * r 1 = t 1 * r 0 := by
    rcases hsne with hs₀ | hs₁
    · have hh : s 0 * (t 0 * r 1 - t 1 * r 0) = 0 := by
        linear_combination r 1 * hst - t 1 * hsr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hs₀)
    · have hh : s 1 * (t 0 * r 1 - t 1 * r 0) = 0 := by
        linear_combination t 0 * hsr - r 0 * hst
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hs₁)
  by_cases hr₀ : r 0 = 0
  · have hr₁ : r 1 ≠ 0 := by
      intro he
      apply hr
      funext i
      fin_cases i <;> simp [hr₀, he]
    have ht₀ : t 0 = 0 := (mul_eq_zero.mp (by simpa [hr₀] using hc)).resolve_right hr₁
    refine ⟨t 1 / r 1, ?_⟩
    funext i
    fin_cases i
    · simp [hr₀, ht₀]
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hr₁]
      rfl
  · refine ⟨t 0 / r 0, ?_⟩
    funext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hr₀]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hr₀]
      simpa using hc.symm
private theorem integral_coordinates_of_forms (s t : Fin 2 → ℤ) (r : Fin 2 → ℚ)
    {z₀ z₁ : ℤ}
    (h₀ : (s 0 : ℚ) * r 0 + (s 1 : ℚ) * r 1 = z₀)
    (h₁ : (t 0 : ℚ) * r 0 + (t 1 : ℚ) * r 1 = z₁) :
    ∀ i : Fin 2, ∃ z : ℤ,
      (((s 0 * t 1 - s 1 * t 0).natAbs *
        (s 0 * t 1 - s 1 * t 0).natAbs : ℕ) : ℚ) * r i = z := by
  let D : ℤ := s 0 * t 1 - s 1 * t 0
  let w : Fin 2 → ℤ := ![t 1 * z₀ - s 1 * z₁, s 0 * z₁ - t 0 * z₀]
  have hw (i : Fin 2) : (D : ℚ) * r i = (w i : ℚ) := by
    fin_cases i
    · simp only [w]
      dsimp [D]
      push_cast
      linear_combination (t 1 : ℚ) * h₀ - (s 1 : ℚ) * h₁
    · simp only [w]
      dsimp [D]
      push_cast
      linear_combination (s 0 : ℚ) * h₁ - (t 0 : ℚ) * h₀
  intro i
  refine ⟨D * w i, ?_⟩
  have hn : ((D.natAbs * D.natAbs : ℕ) : ℚ) = (D : ℚ) * D := by
    have hh := congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_mul_self (a := D))
    simpa only [Int.cast_natCast, Int.cast_mul] using hh
  change ((D.natAbs * D.natAbs : ℕ) : ℚ) * r i = (D * w i : ℤ)
  rw [hn, mul_assoc, hw]
  push_cast
  ring
theorem mul_mem_saturation {i : ℕ} {x : K} (hx : x ∈ B.saturation ε Ψ (i + 1)) :
    (ε - 1) * x ∈ B.saturation ε Ψ i := by
  rw [mem_saturation] at hx ⊢
  refine ⟨?_, ?_⟩
  · convert hx.1 using 1; ring
  · intro k
    have he : ε ^ k * ((ε - 1) * x) = ε ^ (k + 1) * x - ε ^ k * x := by
      rw [pow_succ']
      ring
    rw [he, Ψ.map_sub_eq_div, hx.2 (k + 1), hx.2 k, div_self (one_ne_zero)]
namespace IsPeriod
variable (h : B.IsPeriod ε)
include h
theorem saturation_zero (hΨ : ∀ x ∈ B.submodule, Ψ x = 1) : B.saturation ε Ψ 0 = B.submodule := by
  ext x
  simp only [mem_saturation, pow_zero, one_mul]
  refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
  intro k
  have hpow : ∀ j : ℕ, ε ^ j * x ∈ B.submodule := by
    intro j
    induction j with
    | zero => simpa using hx
    | succ j hj => simpa only [pow_succ', mul_assoc] using h.mul_mem hj
  exact hΨ _ (hpow k)
theorem saturation_le_succ (i : ℕ) : B.saturation ε Ψ i ≤ B.saturation ε Ψ (i + 1) := by
  intro x hx
  rw [mem_saturation] at hx ⊢
  refine ⟨?_, hx.2⟩
  rw [pow_succ]
  convert B.submodule.sub_mem (h.mul_mem hx.1) hx.1 using 1; ring
theorem exists_saturation_eq (hΨ : ∀ x ∈ B.submodule, Ψ x = 1) (i : ℕ) :
    ∃ B' : PseudolatticeBasis F, B'.submodule = B.saturation ε Ψ i ∧ B'.IsPeriod ε := by
  induction i with
  | zero => exact ⟨B, (h.saturation_zero hΨ).symm, h⟩
  | succ i ih =>
      obtain ⟨C, hC, hCper⟩ := ih
      have hle : C.submodule ≤ B.saturation ε Ψ (i + 1) := by
        rw [hC]
        exact h.saturation_le_succ i
      have hbound : ∀ x ∈ B.saturation ε Ψ (i + 1),
          (finiteDilogOrder h.matrix : K) * x ∈ C.submodule := by
        intro x hx
        have hdiff : (ε - 1) * x ∈ C.submodule := by
          rw [hC]
          exact B.mul_mem_saturation hx
        have hdiff2 : (ε - 1) * ((ε - 1) * x) ∈ C.submodule := by
          convert C.submodule.sub_mem (hCper.mul_mem hdiff) hdiff using 1; ring
        have hN : (finiteDilogOrder h.matrix : K) * (ε * x) ∈ C.submodule := by
          convert hdiff2 using 1
          rw [← mul_assoc, ← h.sub_one_sq]
          ring
        convert hCper.inv_mul_mem hN using 1
        field_simp [h.ne_zero]
      have hpos := finiteDilogOrder_pos h.isAttractiveFixedPoint
      obtain ⟨C', hC'⟩ := C.exists_submodule_eq hle hpos.ne' hbound
      refine ⟨C', hC', ?_⟩
      apply hCper.of_le
      · rw [hC']; exact hle
      · intro y hy
        rw [hC'] at hy
        rw [hC]
        exact B.mul_mem_saturation hy
private def orbitKernel (ε : K) (Ψ : AddChar K ℂ) : Submodule ℤ K :=
  { carrier := {x | ∀ k : ℕ, Ψ (ε ^ k * x) = 1}, add_mem' := by
      intro x y hx hy k
      simp only [mul_add, Ψ.map_add_eq_mul, hx k, hy k, one_mul]
    zero_mem' := by intro k; simp
    smul_mem' := by
      intro z x hx k
      rw [show ε ^ k * (z • x) = z • (ε ^ k * x) by
        simp only [zsmul_eq_mul]; ring, Ψ.map_zsmul_eq_zpow, hx k]
      simp }
private theorem pow_mul_mem_iff (j : ℕ) (x : K) :
    ε ^ j * x ∈ B.submodule ↔ x ∈ B.submodule := by
  induction j with
  | zero => simp
  | succ j ih =>
      calc
        ε ^ (j + 1) * x ∈ B.submodule ↔ ε * (ε ^ j * x) ∈ B.submodule := by
          rw [pow_succ']; simp only [mul_assoc]
        _ ↔ ε ^ j * x ∈ B.submodule := by
          constructor
          · intro hx
            have hinv := h.inv_mul_mem hx
            simpa only [← mul_assoc, inv_mul_cancel₀ h.ne_zero, one_mul] using hinv
          · exact h.mul_mem
        _ ↔ x ∈ B.submodule := ih
private theorem sub_one_pow_even (j : ℕ) :
    (ε - 1) ^ (2 * j) = (finiteDilogOrder h.matrix : K) ^ j * ε ^ j := by
  calc
    (ε - 1) ^ (2 * j) = ((ε - 1) ^ 2) ^ j := by rw [pow_mul]
    _ = ((finiteDilogOrder h.matrix : K) * ε) ^ j := by rw [h.sub_one_sq]
    _ = (finiteDilogOrder h.matrix : K) ^ j * ε ^ j := mul_pow ..
private theorem mem_saturation_even_iff (j : ℕ) (x : K) :
    x ∈ B.saturation ε Ψ (2 * j) ↔
      x ∈ orbitKernel ε Ψ ∧ (finiteDilogOrder h.matrix : K) ^ j * x ∈ B.submodule := by
  rw [mem_saturation, h.sub_one_pow_even]
  change (_ ∧ x ∈ orbitKernel ε Ψ) ↔ _
  constructor
  · rintro ⟨hx, hA⟩
    refine ⟨hA, ?_⟩
    apply (h.pow_mul_mem_iff j _).mp
    simpa only [mul_left_comm, mul_assoc] using hx
  · rintro ⟨hA, hx⟩
    refine ⟨?_, hA⟩
    simpa only [mul_left_comm, mul_assoc] using (h.pow_mul_mem_iff j _).mpr hx
omit [NumberField K] [NumberField.IsTotallyReal K] h in
private theorem mem_orbitKernel_of_sub_one_mul {x : K}
    (hx : (ε - 1) * x ∈ orbitKernel ε Ψ) (hchar : Ψ x = 1) :
    x ∈ orbitKernel ε Ψ := by
  intro k
  induction k with
  | zero => simpa using hchar
  | succ k ih =>
      have hstep := hx k
      have he : ε ^ k * ((ε - 1) * x) = ε ^ (k + 1) * x - ε ^ k * x := by
        rw [pow_succ']; ring
      rw [he, Ψ.map_sub_eq_div, ih, div_one] at hstep
      exact hstep
private theorem ordCompl_mul_mem_saturation {p n : ℕ} [Fact p.Prime]
    (hp : p ∣ finiteDilogOrder h.matrix) (hn : n ≠ 0)
    (hbound : ∀ x ∈ orbitKernel ε Ψ, (n : K) * x ∈ B.submodule)
    {x : K} (hx : x ∈ orbitKernel ε Ψ) :
    ((ordCompl[p] n : ℕ) : K) * x ∈ B.saturation ε Ψ (2 * n) := by
  have hdiv : ordProj[p] n ∣ (finiteDilogOrder h.matrix) ^ n := by
    exact (pow_dvd_pow p (Nat.factorization_lt p hn).le).trans
      (pow_dvd_pow_of_dvd hp n)
  obtain ⟨t, ht⟩ := hdiv
  have hnum : (finiteDilogOrder h.matrix) ^ n * ordCompl[p] n = t * n := by
    calc
      (finiteDilogOrder h.matrix) ^ n * ordCompl[p] n =
          (ordProj[p] n * t) * ordCompl[p] n := by rw [ht]
      _ = t * (ordProj[p] n * ordCompl[p] n) := by ring
      _ = t * n := by rw [Nat.ordProj_mul_ordCompl_eq_self]
  have hnumK : (finiteDilogOrder h.matrix : K) ^ n * ((ordCompl[p] n : ℕ) : K) =
      (t : K) * (n : K) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun z : ℕ => (z : K)) hnum
  apply (h.mem_saturation_even_iff n _).mpr
  constructor
  · intro k
    calc
      Ψ (ε ^ k * (((ordCompl[p] n : ℕ) : K) * x)) =
          Ψ (ordCompl[p] n • (ε ^ k * x)) := by
            congr 1
            simp only [nsmul_eq_mul]
            ring
      _ = Ψ (ε ^ k * x) ^ ordCompl[p] n := Ψ.map_nsmul_eq_pow ..
      _ = 1 := by rw [hx k, one_pow]
  · have htmem := B.submodule.smul_mem (t : ℤ) (hbound x hx)
    convert htmem using 1
    simp only [zsmul_eq_mul, Int.cast_natCast]
    rw [← mul_assoc, ← mul_assoc, hnumK]
private theorem inducedChar_faithful_on_p_torsion {p n : ℕ} [Fact p.Prime]
    (hp : p ∣ finiteDilogOrder h.matrix) (hn : n ≠ 0)
    (hbound : ∀ x ∈ orbitKernel ε Ψ, (n : K) * x ∈ B.submodule)
    (B' : PseudolatticeBasis F) (h' : B'.IsPeriod ε)
    (hEq : B'.submodule = B.saturation ε Ψ (2 * n))
    (hΨ' : ∀ x ∈ B'.submodule, Ψ x = 1)
    (g : finiteDilogGroup h'.matrix) (hpg : p • g = 0)
    (hchar : h'.inducedChar Ψ hΨ' g = 1) : g = 0 := by
  obtain ⟨x, hx⟩ := h'.residueHom_surjective g
  have hdiffA : (ε - 1) * (x : K) ∈ orbitKernel ε Ψ := by
    have hs : (ε - 1) * (x : K) ∈ B.saturation ε Ψ (2 * n) := by
      rw [← hEq]
      exact x.property
    exact (mem_saturation.mp hs).2
  have hcharx : Ψ (x : K) = 1 := by
    rw [← h'.inducedChar_residueHom Ψ hΨ' x, hx]
    exact hchar
  have hA : (x : K) ∈ orbitKernel ε Ψ :=
    mem_orbitKernel_of_sub_one_mul hdiffA hcharx
  have hmx : ((ordCompl[p] n : ℕ) : K) * (x : K) ∈ B'.submodule := by
    rw [hEq]
    exact h.ordCompl_mul_mem_saturation hp hn hbound hA
  have hmg : ordCompl[p] n • g = 0 := by
    rw [← hx]
    exact (h'.residueHom_nsmul_eq_zero_iff x _).mpr hmx
  have horderp : addOrderOf g ∣ p := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hpg
  have horderm : addOrderOf g ∣ ordCompl[p] n :=
    (addOrderOf_dvd_iff_nsmul_eq_zero).mpr hmg
  have hcop : Nat.gcd p (ordCompl[p] n) = 1 :=
    Nat.coprime_ordCompl Fact.out hn
  have hone : addOrderOf g = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd horderp horderm)
  exact (AddMonoid.addOrderOf_eq_one_iff).mp hone
omit h in
private theorem prime_dvd_card_group {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε)
    {p : ℕ} (hp : p ∣ finiteDilogOrder h'.matrix) :
    p ∣ Nat.card (finiteDilogGroup h'.matrix) := by
  have : NeZero (finiteDilogOrder h'.matrix) :=
    finiteDilogOrder_neZero h'.isAttractiveFixedPoint
  have hcard : Nat.card (finiteDilogGroup h'.matrix) =
      finiteDilogOrder h'.matrix := by
    rw [Nat.card_eq_fintype_card]
    exact card_fixedCharacteristics h'.matrix _
      (det_sub_one_eq_neg_finiteDilogOrder h'.isAttractiveFixedPoint)
  rw [hcard]
  exact hp
omit h in
private theorem exists_nontrivial_p_torsion {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε)
    {p : ℕ} [Fact p.Prime] (hΨ' : ∀ x ∈ B'.submodule, Ψ x = 1)
    (hpG : p ∣ Nat.card (finiteDilogGroup h'.matrix))
    (hfaith : ∀ g : finiteDilogGroup h'.matrix, p • g = 0 →
      h'.inducedChar Ψ hΨ' g = 1 → g = 0) :
    ∃ x : K, (ε - 1) * x ∈ B'.submodule ∧ (p : K) * x ∈ B'.submodule ∧ Ψ x ≠ 1 := by
  have : NeZero (finiteDilogOrder h'.matrix) :=
    finiteDilogOrder_neZero h'.isAttractiveFixedPoint
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' p hpG
  have hpg : p • g = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).mp (by rw [hg])
  obtain ⟨x, hx⟩ := h'.residueHom_surjective g
  have hpx : (p : K) * (x : K) ∈ B'.submodule := by
    exact (h'.residueHom_nsmul_eq_zero_iff x p).mp (by simpa only [hx] using hpg)
  refine ⟨x, x.property, hpx, ?_⟩
  intro hcharx
  have hχg : h'.inducedChar Ψ hΨ' g = 1 := by
    rw [← hx, h'.inducedChar_residueHom]
    exact hcharx
  have hz := hfaith g hpg hχg
  have horder : addOrderOf g = 1 := by rw [hz]; simp
  exact (Fact.out : Nat.Prime p).ne_one (hg.symm.trans horder)
theorem exists_card_torsion_eq {p : ℕ} [Fact p.Prime] (hp : p ∣ finiteDilogOrder h.matrix)
    (hdeg : ∃ n : ℕ, n ≠ 0 ∧ ∀ x : K, (∀ k : ℕ, Ψ (ε ^ k * x) = 1) → (n : K) * x ∈ B.submodule) :
    ∃ i : ℕ, ∀ (B' : PseudolatticeBasis F) (h' : B'.IsPeriod ε),
      B'.submodule = B.saturation ε Ψ i →
        Nat.card {g : finiteDilogGroup h'.matrix // p • g = 0} = p ∧
          ∃ x : K, (ε - 1) * x ∈ B'.submodule ∧ (p : K) * x ∈ B'.submodule ∧ Ψ x ≠ 1 := by
  obtain ⟨n, hn, hbound⟩ := hdeg
  refine ⟨2 * n, ?_⟩
  intro B' h' hEq
  have hΨ' : ∀ x ∈ B'.submodule, Ψ x = 1 := by
    intro x hx
    rw [hEq] at hx
    simpa using (mem_saturation.mp hx).2 0
  let χ := h'.inducedChar Ψ hΨ'
  have hfaith (g : finiteDilogGroup h'.matrix) (hpg : p • g = 0)
      (hχ : χ g = 1) : g = 0 :=
    h.inducedChar_faithful_on_p_torsion hp hn hbound B' h' hEq hΨ' g hpg hχ
  have : NeZero (finiteDilogOrder h'.matrix) :=
    finiteDilogOrder_neZero h'.isAttractiveFixedPoint
  have hle : Nat.card {g : finiteDilogGroup h'.matrix // p • g = 0} ≤ p :=
    card_p_torsion_le χ hfaith
  have hN' : finiteDilogOrder h.matrix = finiteDilogOrder h'.matrix :=
    h.finiteDilogOrder_eq h'
  have hp' : p ∣ finiteDilogOrder h'.matrix := hN' ▸ hp
  have hpG : p ∣ Nat.card (finiteDilogGroup h'.matrix) := h'.prime_dvd_card_group hp'
  have hge : p ≤ Nat.card {g : finiteDilogGroup h'.matrix // p • g = 0} :=
    prime_le_card_p_torsion hpG
  exact ⟨Nat.le_antisymm hle hge,
    h'.exists_nontrivial_p_torsion hΨ' hpG hfaith⟩
private theorem coordinateChar_residueHom [NeZero (finiteDilogOrder h.matrix)]
    (s : Fin 2 → ℤ) (x : B.torsionLattice ε) :
    B.coordinateChar s (x : K) =
      integralCoordinateChar (finiteDilogOrder h.matrix) s
        (h.residueHom x : Fin 2 → ZMod _) := by
  let N := finiteDilogOrder h.matrix
  have : NeZero N := finiteDilogOrder_neZero h.isAttractiveFixedPoint
  obtain ⟨z₀, hz₀⟩ := (h.isIntegralIndex_order_mul_characteristic x.2) 0
  obtain ⟨z₁, hz₁⟩ := (h.isIntegralIndex_order_mul_characteristic x.2) 1
  change (N : ℚ) * B.characteristic x 0 = (z₀ : ℚ) at hz₀
  change (N : ℚ) * B.characteristic x 1 = (z₁ : ℚ) at hz₁
  have hr₀ : h.residue (x : K) 0 = (z₀ : ZMod N) := by
    change ((⌊(N : ℚ) * B.characteristic x 0⌋ : ℤ) : ZMod N) = _
    rw [hz₀, Int.floor_intCast]
  have hr₁ : h.residue (x : K) 1 = (z₁ : ZMod N) := by
    change ((⌊(N : ℚ) * B.characteristic x 1⌋ : ℤ) : ZMod N) = _
    rw [hz₁, Int.floor_intCast]
  have hform : (N : ℚ) * B.coordinateForm s (x : K) =
      ((s 0 * z₀ + s 1 * z₁ : ℤ) : ℚ) := by
    calc
      (N : ℚ) * B.coordinateForm s (x : K) =
          (s 0 : ℚ) * ((N : ℚ) * B.characteristic x 0) +
            (s 1 : ℚ) * ((N : ℚ) * B.characteristic x 1) := by
              unfold coordinateForm
              ring
      _ = ((s 0 * z₀ + s 1 * z₁ : ℤ) : ℚ) := by rw [hz₀, hz₁]; push_cast; ring
  have hformC : (N : ℂ) * (B.coordinateForm s (x : K) : ℂ) =
      ((s 0 * z₀ + s 1 * z₁ : ℤ) : ℂ) := by exact_mod_cast hform
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hf : (B.coordinateForm s (x : K) : ℂ) =
      ((s 0 * z₀ + s 1 * z₁ : ℤ) : ℂ) / (N : ℂ) := by
    apply mul_left_cancel₀ hN
    rw [mul_div_cancel₀ _ hN]
    exact hformC
  have hres : (s 0 : ZMod N) * (h.residueHom x : Fin 2 → ZMod N) 0 +
      (s 1 : ZMod N) * (h.residueHom x : Fin 2 → ZMod N) 1 =
        ((s 0 * z₀ + s 1 * z₁ : ℤ) : ZMod N) := by
    rw [h.coe_residueHom, hr₀, hr₁]
    push_cast
    ring
  change Complex.exp (2 * Real.pi * Complex.I *
      (B.coordinateForm s (x : K) : ℂ)) = ZMod.stdAddChar _
  rw [hres, ZMod.stdAddChar_coe, hf]
  congr 1
  ring
private theorem ne_rat (q : ℚ) : ε ≠ (q : K) := by
  intro he
  have hf := congrArg (realEmbeddingAt K F.place) he
  have hg := congrArg (realEmbeddingAt K F.otherPlace) he
  simp only [map_ratCast] at hf hg
  have hq : (1 : ℝ) < (q : ℝ) := by simpa only [hf] using h.one_lt
  have hrec : (q : ℝ) = (q : ℝ)⁻¹ := by
    calc
      (q : ℝ) = realEmbeddingAt K F.otherPlace ε := hg.symm
      _ = (realEmbeddingAt K F.place ε)⁻¹ := h.other_eq_inv
      _ = (q : ℝ)⁻¹ := by rw [hf]
  have hmul : (q : ℝ) * (q : ℝ) = 1 :=
    (congrArg (fun r : ℝ => (q : ℝ) * r) hrec).trans
      (mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one hq)))
  nlinarith
private theorem coordinatePair_kernel (s : Fin 2 → ℤ) (hs : s ≠ 0) {x : K}
    (h₀ : B.coordinateForm s x = 0)
    (h₁ : B.coordinateForm s (ε * x) = 0) : x = 0 := by
  by_contra hx
  let sq : Fin 2 → ℚ := fun i => (s i : ℚ)
  let r := B.characteristic x
  let t := B.characteristic (ε * x)
  have hsq : sq ≠ 0 := by
    intro he
    apply hs
    funext i
    have hh : (s i : ℚ) = 0 := congrFun he i
    exact_mod_cast hh
  have hr : r ≠ 0 := by
    intro he
    have hrepr : x = B.scale * fracSymplecticFormRat r B.tau := by
      rw [B.fracSymplecticFormRat_characteristic, mul_div_cancel₀ x B.scale_ne_zero]
    rw [he] at hrepr
    simp only [fracSymplecticFormRat, Pi.zero_apply, Rat.cast_zero, zero_mul,
      sub_self, mul_zero] at hrepr
    exact hx hrepr
  have hsr : sq 0 * r 0 + sq 1 * r 1 = 0 := h₀
  have hst : sq 0 * t 0 + sq 1 * t 1 = 0 := h₁
  obtain ⟨q, hq⟩ := proportional_of_linear_kernel hsq hr hsr hst
  have hpair := B.fracSymplecticFormRat_characteristic (ε * x)
  change fracSymplecticFormRat t B.tau = ε * x / B.scale at hpair
  rw [hq, fracSymplecticFormRat_smul, B.fracSymplecticFormRat_characteristic] at hpair
  have hprod : (q : K) * x = ε * x := by
    calc
      (q : K) * x = B.scale * ((q : K) * (x / B.scale)) := by
        field_simp [B.scale_ne_zero]
      _ = B.scale * ((ε * x) / B.scale) := by rw [hpair]
      _ = ε * x := by field_simp [B.scale_ne_zero]
  exact h.ne_rat q ((mul_right_cancel₀ hx hprod).symm)
private def shiftedCoeff (s : Fin 2 → ℤ) (i : Fin 2) : ℤ :=
  s 0 * ((h.matrix⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) 0 i +
    s 1 * ((h.matrix⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) 1 i
private theorem coordinateForm_mul_period (s : Fin 2 → ℤ) (x : K) :
    B.coordinateForm s (ε * x) = B.coordinateForm (h.shiftedCoeff s) x := by
  simp only [coordinateForm, h.characteristic_mul, shiftedCoeff, ratVecAction,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  push_cast
  ring
private theorem coordinateDet_ne_zero (s : Fin 2 → ℤ) (hs : s ≠ 0) :
    s 0 * h.shiftedCoeff s 1 - s 1 * h.shiftedCoeff s 0 ≠ 0 := by
  intro hd
  let r : Fin 2 → ℚ := ![(s 1 : ℚ), -(s 0 : ℚ)]
  let x : K := B.scale * fracSymplecticFormRat r B.tau
  have hr : B.characteristic x = r := B.characteristic_scale_fracSymplecticFormRat r
  have h₀ : B.coordinateForm s x = 0 := by
    simp only [coordinateForm, hr, r, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have h₁ : B.coordinateForm s (ε * x) = 0 := by
    rw [h.coordinateForm_mul_period]
    simp only [coordinateForm, hr, r, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hdq : ((s 0 * h.shiftedCoeff s 1 - s 1 * h.shiftedCoeff s 0 : ℤ) : ℚ) = 0 :=
      by exact_mod_cast hd
    push_cast at hdq
    linear_combination -hdq
  have hx : x = 0 := h.coordinatePair_kernel s hs h₀ h₁
  have hrzero : r = 0 := by
    rw [← hr, hx, B.characteristic_zero]
  apply hs
  funext i
  fin_cases i
  · have hh : (s 0 : ℚ) = 0 := by
      have hz := congrFun hrzero (1 : Fin 2)
      simpa [r] using hz
    exact_mod_cast hh
  · have hh : (s 1 : ℚ) = 0 := by
      have hz := congrFun hrzero (0 : Fin 2)
      simpa [r] using hz
    exact_mod_cast hh
private theorem coordinateChar_nondegenerate (s : Fin 2 → ℤ) (hs : s ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x : K,
      (∀ k : ℕ, B.coordinateChar s (ε ^ k * x) = 1) →
        (n : K) * x ∈ B.submodule := by
  let t := h.shiftedCoeff s
  let D : ℤ := s 0 * t 1 - s 1 * t 0
  have hD : D ≠ 0 := h.coordinateDet_ne_zero s hs
  let n : ℕ := D.natAbs * D.natAbs
  have hn : n ≠ 0 := by
    have hdpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD
    exact (mul_pos hdpos hdpos).ne'
  refine ⟨n, hn, ?_⟩
  intro x hchar
  have hc₀ : B.coordinateChar s x = 1 := by simpa using hchar 0
  have hc₁ : B.coordinateChar s (ε * x) = 1 := by simpa using hchar 1
  change Complex.exp (2 * Real.pi * Complex.I * (B.coordinateForm s x : ℂ)) = 1 at hc₀
  change Complex.exp (2 * Real.pi * Complex.I *
    (B.coordinateForm s (ε * x) : ℂ)) = 1 at hc₁
  obtain ⟨z₀, hz₀⟩ := (exp_two_pi_I_ratCast_eq_one_iff _).mp hc₀
  obtain ⟨z₁, hz₁⟩ := (exp_two_pi_I_ratCast_eq_one_iff _).mp hc₁
  have hlin₀ : (s 0 : ℚ) * B.characteristic x 0 +
      (s 1 : ℚ) * B.characteristic x 1 = (z₀ : ℚ) := hz₀
  rw [h.coordinateForm_mul_period] at hz₁
  have hlin₁ : (t 0 : ℚ) * B.characteristic x 0 +
      (t 1 : ℚ) * B.characteristic x 1 = (z₁ : ℚ) := hz₁
  have hcoords := integral_coordinates_of_forms s t (B.characteristic x) hlin₀ hlin₁
  have hscale : B.characteristic ((n : K) * x) =
      (n : ℚ) • B.characteristic x := by
    apply B.characteristic_eq_of_eq
    rw [fracSymplecticFormRat_smul, B.fracSymplecticFormRat_characteristic]
    simp only [Rat.cast_natCast]
    ring
  apply (B.isIntegralIndex_characteristic_iff _).mp
  rw [hscale]
  intro i
  simpa only [Pi.smul_apply, smul_eq_mul, n, D] using hcoords i
theorem exists_inducedChar_eq [NeZero (finiteDilogOrder h.matrix)]
    (θ : AddChar (finiteDilogGroup h.matrix) ℂ) :
    ∃ (Ψ : AddChar K ℂ) (hΨ : ∀ x ∈ B.submodule, Ψ x = 1), h.inducedChar Ψ hΨ = θ ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ x : K, (∀ k : ℕ, Ψ (ε ^ k * x) = 1) → (n : K) * x ∈ B.submodule := by
  let N := finiteDilogOrder h.matrix
  obtain ⟨χ, hχ⟩ := exists_extend_addChar (finiteDilogGroup h.matrix) θ
  obtain ⟨s, hs⟩ := exists_integralCoordinateChar N χ
  let s' : Fin 2 → ℤ := if s = 0 then ![(N : ℤ), 0] else s
  have hs' : s' ≠ 0 := by
    by_cases hsz : s = 0
    · intro he
      have hh := congrFun he (0 : Fin 2)
      have hn0 : N = 0 := by simpa [s', hsz] using hh
      exact (NeZero.ne N) hn0
    · simp [s', hsz]
  have hsame : integralCoordinateChar N s' = integralCoordinateChar N s := by
    by_cases hsz : s = 0
    · subst s
      apply AddChar.ext
      intro v
      simp [s', integralCoordinateChar, residueCoordinateChar]
    · simp [s', hsz]
  let Ψ := B.coordinateChar s'
  have hΨ : ∀ x ∈ B.submodule, Ψ x = 1 := by
    intro x hx
    exact B.coordinateChar_eq_one_of_mem s' hx
  refine ⟨Ψ, hΨ, ?_, ?_⟩
  · apply AddChar.ext
    intro g
    obtain ⟨x, rfl⟩ := h.residueHom_surjective g
    calc
      h.inducedChar Ψ hΨ (h.residueHom x) = Ψ x := h.inducedChar_residueHom Ψ hΨ x
      _ = integralCoordinateChar N s' (h.residueHom x : Fin 2 → ZMod N) :=
        h.coordinateChar_residueHom s' x
      _ = χ (h.residueHom x : Fin 2 → ZMod N) := by rw [hsame, ← hs]
      _ = θ (h.residueHom x) := hχ (h.residueHom x)
  · exact h.coordinateChar_nondegenerate s' hs'
end IsPeriod
end PseudolatticeBasis
end SIC
end
end

section
noncomputable section
namespace SIC
open scoped MatrixGroups
def Gf (f : ℤ) : Set ((Matrix (Fin 2) (Fin 2) ℤ)) :=
  {M | M.det = f}
@[simp]
lemma mem_Gf {f : ℤ} {M : (Matrix (Fin 2) (Fin 2) ℤ)} : M ∈ Gf f ↔ M.det = f :=
  Iff.rfl
lemma mem_Gf_det_toNat {M : (Matrix (Fin 2) (Fin 2) ℤ)} (hdet : 0 < M.det) :
    M ∈ Gf (M.det.toNat : ℤ) := by
  rw [mem_Gf]
  exact (Int.toNat_of_nonneg hdet.le).symm
theorem exists_eq_upperTriangular_mul_of_mem_Gf {f : ℕ} (hf : 0 < f)
    {B : (Matrix (Fin 2) (Fin 2) ℤ)} (hB : B ∈ Gf (f : ℤ)) :
    ∃ a d : ℕ, ∃ b : ℤ, ∃ C : SL(2, ℤ), a * d = f ∧ 0 ≤ b ∧ b < (a : ℤ) ∧
      B = !![(a : ℤ), b; 0, (d : ℤ)] * (C : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = (f : ℤ) := by
    have h := mem_Gf.mp hB
    rwa [Matrix.det_fin_two] at h
  set g : ℕ := (B 1 0).gcd (B 1 1) with hg_def
  have hg0 : g ≠ 0 := by
    intro h
    rw [hg_def, Int.gcd_eq_zero_iff] at h
    rw [h.1, h.2, mul_zero, mul_zero, sub_zero] at hdetB
    omega
  have hgpos : (0 : ℤ) < (g : ℤ) := by positivity
  obtain ⟨c', hc'⟩ : (g : ℤ) ∣ B 1 0 := Int.gcd_dvd_left (B 1 0) (B 1 1)
  obtain ⟨d', hd'⟩ : (g : ℤ) ∣ B 1 1 := Int.gcd_dvd_right (B 1 0) (B 1 1)
  have hcop : c'.gcd d' = 1 := by
    have hmul : ((g : ℤ) * c').gcd ((g : ℤ) * d') = (g : ℤ).natAbs * c'.gcd d' :=
      Int.gcd_mul_left (g : ℤ) c' d'
    rw [← hc', ← hd', ← hg_def] at hmul
    have hnatabs : (g : ℤ).natAbs = g := by simp
    rw [hnatabs] at hmul
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0) (by rw [mul_one]; exact hmul)).symm
  obtain ⟨u, v, huv⟩ : IsCoprime c' d' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  set C₀ : (Matrix (Fin 2) (Fin 2) ℤ) := !![d', u; -c', v] with hC₀_def
  have hdetC₀ : C₀.det = 1 := by
    rw [hC₀_def, Matrix.det_fin_two_of]
    linear_combination huv
  set a₀ := B 0 0 * d' - B 0 1 * c' with ha₀_def
  set b₀ := B 0 0 * u + B 0 1 * v with hb₀_def
  have e00 : (B * C₀) 0 0 = a₀ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hC₀_def, ha₀_def]; ring
  have e01 : (B * C₀) 0 1 = b₀ := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hC₀_def, hb₀_def]
  have e10 : (B * C₀) 1 0 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hC₀_def]
    linear_combination hc' * d' - hd' * c'
  have e11 : (B * C₀) 1 1 = (g : ℤ) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hC₀_def]
    linear_combination hc' * u + hd' * v + (g : ℤ) * huv
  have hBC₀ : B * C₀ = !![a₀, b₀; 0, (g : ℤ)] := by
    rw [Matrix.eta_fin_two (B * C₀), e00, e01, e10, e11]
  have hga₀ : (g : ℤ) * a₀ = (f : ℤ) := by
    rw [ha₀_def]
    rw [hc', hd'] at hdetB
    linear_combination hdetB
  have ha₀pos : 0 < a₀ := by
    rcases lt_or_ge 0 a₀ with h | h
    · exact h
    · exfalso; nlinarith [hga₀, hgpos, (by exact_mod_cast hf : (0 : ℤ) < (f : ℤ))]
  set a : ℕ := a₀.toNat with ha_def
  have haq : (a : ℤ) = a₀ := Int.toNat_of_nonneg ha₀pos.le
  have had : a * g = f := by
    have hcast : (a : ℤ) * (g : ℤ) = (f : ℤ) := by rw [haq]; linear_combination hga₀
    exact_mod_cast hcast
  set k := b₀ / a₀ with hk_def
  set r := b₀ % a₀ with hr_def
  have hrnonneg : 0 ≤ r := Int.emod_nonneg b₀ ha₀pos.ne'
  have hrlt : r < a₀ := Int.emod_lt_of_pos b₀ ha₀pos
  have hbk : a₀ * k + r = b₀ := Int.mul_ediv_add_emod b₀ a₀
  set C₁ : (Matrix (Fin 2) (Fin 2) ℤ) := !![1, -k; 0, 1] with hC₁_def
  have hdetC₁ : C₁.det = 1 := by rw [hC₁_def, Matrix.det_fin_two_of]; ring
  have hUT : B * (C₀ * C₁) = !![a₀, r; 0, (g : ℤ)] := by
    rw [← Matrix.mul_assoc, hBC₀, hC₁_def]
    set P : (Matrix (Fin 2) (Fin 2) ℤ) :=
      !![a₀, b₀; 0, (g : ℤ)] * (!![1, -k; 0, 1] : (Matrix (Fin 2) (Fin 2) ℤ)) with hP_def
    have f00 : P 0 0 = a₀ := by simp [hP_def]
    have f01 : P 0 1 = r := by
      simp [hP_def]
      linear_combination -hbk
    have f10 : P 1 0 = 0 := by simp [hP_def]
    have f11 : P 1 1 = (g : ℤ) := by simp [hP_def]
    rw [Matrix.eta_fin_two P, f00, f01, f10, f11]
  set D : (Matrix (Fin 2) (Fin 2) ℤ) := C₀ * C₁ with hD_def
  have hDdet : D.det = 1 := by rw [hD_def, Matrix.det_mul, hdetC₀, hdetC₁, mul_one]
  set Cinv : (Matrix (Fin 2) (Fin 2) ℤ) := D.adjugate with hCinv_def
  have hCinvdet : Cinv.det = 1 := by
    rw [hCinv_def, Matrix.det_adjugate, hDdet]; norm_num
  have hDCinv : D * Cinv = 1 := by rw [hCinv_def, Matrix.mul_adjugate, hDdet, one_smul]
  refine ⟨a, g, r, ⟨Cinv, hCinvdet⟩, had, hrnonneg, by rw [haq]; exact hrlt, ?_⟩
  have hcomb : B = B * (D * Cinv) := by rw [hDCinv, mul_one]
  rw [← Matrix.mul_assoc, hUT, ← haq] at hcomb
  exact hcomb
end SIC
end
end

section
open scoped NNReal
namespace SIC
variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)
theorem valuation_natCast_le_one (n : ℕ) : v (n : L) ≤ 1 := by
  exact (show IsNonarchimedean (v : L → ℝ≥0) from v.map_add).apply_natCast_le_one
    (by simp [v.map_zero, v.map_one]) v.map_one
theorem valuation_intCast_le_one (z : ℤ) : v (z : L) ≤ 1 := by
  exact (show IsNonarchimedean (v : L → ℝ≥0) from v.map_add).apply_intCast_le_one
    (by simp [v.map_zero, v.map_one]) v.map_one v.map_neg
theorem valuation_natCast_eq_one {p : ℕ} [Fact p.Prime] (hp : v (p : L) < 1) {n : ℕ}
    (hn : ¬p ∣ n) : v (n : L) = 1 := by
  have hnp : n.Coprime p := (Nat.coprime_comm).mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)
  obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hnp
  have habL : (a : L) * n + (b : L) * p = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      congrArg (fun z : ℤ => (z : L)) hab
  have hnle := valuation_natCast_le_one v n
  by_contra hne
  have hlt : v (n : L) < 1 := lt_of_le_of_ne hnle hne
  have hale : v ((a : L) * n) < 1 := by
    rw [v.map_mul]
    calc
      _ ≤ 1 * v (n : L) :=
        mul_le_mul_of_nonneg_right (valuation_intCast_le_one v a) zero_le
      _ = v (n : L) := one_mul _
      _ < 1 := hlt
  have hble : v ((b : L) * p) < 1 := by
    rw [v.map_mul]
    calc
      _ ≤ 1 * v (p : L) :=
        mul_le_mul_of_nonneg_right (valuation_intCast_le_one v b) zero_le
      _ = v (p : L) := one_mul _
      _ < 1 := hp
  have h := v.map_add_lt hale hble
  rw [habL, v.map_one] at h
  exact (lt_irrefl 1 h)
lemma valuation_prod_sub_prod_lt_one {α : Type*} (t : Finset α)
    (g h : α → L) (hg : ∀ a ∈ t, v (g a) ≤ 1)
    (hh : ∀ a ∈ t, v (h a) ≤ 1)
    (hdiff : ∀ a ∈ t, v (g a - h a) < 1) :
    v ((∏ a ∈ t, g a) - ∏ a ∈ t, h a) < 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have heq : g a * (∏ x ∈ t, g x) - h a * (∏ x ∈ t, h x) =
        (g a - h a) * (∏ x ∈ t, g x) +
          h a * ((∏ x ∈ t, g x) - ∏ x ∈ t, h x) := by ring
    rw [heq]
    apply v.map_add_lt
    · rw [v.map_mul]
      have hprod : v (∏ x ∈ t, g x) ≤ 1 := by
        rw [map_prod]
        exact (Finset.prod_le_prod (fun x hx => hg x (Finset.mem_insert_of_mem hx))).trans_eq
          (by simp)
      calc
        v (g a - h a) * v (∏ x ∈ t, g x) ≤ v (g a - h a) * 1 :=
          mul_le_mul_of_nonneg_left hprod zero_le
        _ < 1 := by simpa using hdiff a (Finset.mem_insert_self a t)
    · rw [v.map_mul]
      calc
        v (h a) * v ((∏ x ∈ t, g x) - ∏ x ∈ t, h x) ≤
            1 * v ((∏ x ∈ t, g x) - ∏ x ∈ t, h x) :=
          mul_le_mul_of_nonneg_right (hh a (Finset.mem_insert_self a t)) zero_le
        _ < 1 := by
          simpa using ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
            (fun x hx => hh x (Finset.mem_insert_of_mem hx))
            (fun x hx => hdiff x (Finset.mem_insert_of_mem hx))
theorem valuation_div_sub_div_lt_one {a b c d : L}
    (hb : v b ≤ 1) (hc : v c = 1) (hd : v d = 1)
    (hab : v (a - b) < 1) (hcd : v (c - d) < 1) :
    v (a / c - b / d) < 1 := by
  have hc0 : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hz] at hd
  rw [div_sub_div a b hc0 hd0, v.map_div, v.map_mul, hc, hd]
  simp only [one_mul, div_one]
  have heq : a * d - c * b = (a - b) * d + b * (d - c) := by ring
  rw [heq]
  apply v.map_add_lt
  · rw [v.map_mul, hd, mul_one]
    exact hab
  · have hdc : v (d - c) < 1 := by
      rw [show d - c = -(c - d) by ring, v.map_neg]
      exact hcd
    rw [v.map_mul]
    calc
      v b * v (d - c) ≤ 1 * v (d - c) := mul_le_mul_of_nonneg_right hb zero_le
      _ < 1 := by simpa using hdc
lemma valuation_sum_mul_sub_lt_one {α : Type*} [Fintype α] (f a b : α → L)
    (hf : ∀ x, v (f x) ≤ 1) (hab : ∀ x, v (a x - b x) < 1) :
    v ((∑ x, f x * a x) - ∑ x, f x * b x) < 1 := by
  rw [← Finset.sum_sub_distrib]
  apply v.map_sum_lt' (by positivity)
  intro x hx
  rw [← mul_sub, map_mul]
  calc
    v (f x) * v (a x - b x) ≤ 1 * v (a x - b x) :=
      mul_le_mul_of_nonneg_right (hf x) (by positivity)
    _ = v (a x - b x) := one_mul _
    _ < 1 := hab x
lemma valuation_natCast_sub_lt_one_of_modEq {p a b : ℕ} (hvp : v (p : L) < 1)
    (h : a ≡ b [MOD p]) : v ((a : L) - (b : L)) < 1 := by
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  have hcast : (b : L) - (a : L) = (p : L) * (k : L) := by
    calc
      (b : L) - (a : L) = ((b : ℤ) - (a : ℤ) : L) := by norm_cast
      _ = ((p : ℤ) * k : L) := by
        simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : L)) hk
      _ = (p : L) * (k : L) := by norm_cast
  have hkval : v (k : L) ≤ 1 := valuation_intCast_le_one v k
  rw [v.map_sub_swap, hcast, map_mul]
  calc
    v (p : L) * v (k : L) ≤ v (p : L) * 1 :=
      mul_le_mul_of_nonneg_left hkval (by positivity)
    _ = v (p : L) := mul_one _
    _ < 1 := hvp
lemma valuation_zmod_sub_val_lt_one {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (x y : ZMod p) :
    v ((((x - y).val : ℕ) : L) - ((x.val : L) - (y.val : L))) < 1 := by
  have hm : (x - y).val + y.val ≡ x.val [MOD p] := by
    rw [Nat.ModEq, ← ZMod.val_add, sub_add_cancel, Nat.mod_eq_of_lt (ZMod.val_lt x)]
  have h := valuation_natCast_sub_lt_one_of_modEq v hvp hm
  have heq : (((x - y).val : ℕ) : L) - ((x.val : L) - (y.val : L)) =
      (((x - y).val + y.val : ℕ) : L) - (x.val : L) := by
    push_cast
    ring
  rw [heq]
  exact h
lemma valuation_pow_sub_pow_lt_one {x y : L} (hx : v x ≤ 1) (hy : v y ≤ 1)
    (hxy : v (x - y) < 1) (n : ℕ) : v (x ^ n - y ^ n) < 1 := by
  have h := valuation_prod_sub_prod_lt_one v (Finset.range n) (g := fun _ => x) (h := fun _ => y)
    (by intro i hi; exact hx) (by intro i hi; exact hy) (by intro i hi; exact hxy)
  simpa using h
theorem valuation_residue_charP {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1) :
    CharP (IsLocalRing.ResidueField v.valuationSubring) p := by
  let R := v.valuationSubring
  apply (CharP.charP_iff_prime_eq_zero (R := IsLocalRing.ResidueField R) Fact.out).mpr
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff L v).mpr
    exact hvp
  have hzero := (IsLocalRing.residue_eq_zero_iff (p : R)).mpr hp
  simpa only [map_natCast] using hzero
theorem valuation_residue_eq_zero_iff {x : L} (hx : v x ≤ 1) :
    (IsLocalRing.residue v.valuationSubring) (⟨x, hx⟩ : v.valuationSubring) = 0 ↔
      v x < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem valuation_residue_eq_iff {x y : L} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    (IsLocalRing.residue v.valuationSubring) (⟨x, hx⟩ : v.valuationSubring) =
      (IsLocalRing.residue v.valuationSubring) (⟨y, hy⟩ : v.valuationSubring) ↔
        v (x - y) < 1 := by
  have hsub : v (x - y) ≤ 1 := v.map_sub_le hx hy
  rw [← sub_eq_zero, ← map_sub]
  exact valuation_residue_eq_zero_iff (v := v) hsub
theorem valuation_residue_inv_eq {x : L} (hx : v x ≤ 1) (hxi : v x⁻¹ ≤ 1)
    (hx0 : x ≠ 0) :
    (IsLocalRing.residue v.valuationSubring) (⟨x⁻¹, hxi⟩ : v.valuationSubring) =
      ((IsLocalRing.residue v.valuationSubring) (⟨x, hx⟩ : v.valuationSubring))⁻¹ := by
  let R := v.valuationSubring
  have hmul : (⟨x, hx⟩ : R) * (⟨x⁻¹, hxi⟩ : R) = 1 := by
    apply Subtype.ext
    simp [hx0]
  exact eq_inv_of_mul_eq_one_right (by
    simpa only [map_mul, map_one] using congrArg (IsLocalRing.residue R) hmul)
end SIC
end
