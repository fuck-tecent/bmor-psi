import Conjectures.LogRank.SzQuarter.Part40

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentOptimize.Tests
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

structure ProgramTest (μ : Law X) (z : X → U × Y → ℝ) (K M δ : ℝ) where
  S : Type
  [fin : Fintype S]
  s : Signal μ S
  A : Matrix (Y × S) (U × S) ℝ
  dim : (Fintype.card S : ℝ) ≤ K^programCost M δ
  op : Op A M
  close : Bdd μ (fun x => z x - rotation A s.v (seed X U) x) (δ/4)

instance {μ : Law X} {z : X → U × Y → ℝ} {K M δ : ℝ} (obj : ProgramTest μ z K M δ) : Fintype obj.S := obj.fin

variable {K M δ : ℝ} {z : X → U × Y → ℝ}

lemma Certificate.witness (h : Certificate μ z K M) (hd : 0 < δ) (hd' : δ ≤ 1) :
    Nonempty (ProgramTest μ z K M δ) := by
  obtain ⟨S,i,s,A,hc,ha,hb⟩ := h.2.2.2 (δ/4) (by positivity) (by linarith)
  rw [show M/(δ/4) = programCost M δ by unfold programCost; field_simp] at hc
  exact ⟨⟨S,s,A,hc,ha,hb⟩⟩

namespace ProgramTest
variable (t : ProgramTest μ z K M δ)

def approx := rotation t.A t.s.v (seed X U)

def signal {ν : Law X} (hν : ν.AC μ) : Signal ν t.S :=
  ⟨t.s.v,fun x hx => t.s.unit x (hν x hx)⟩

lemma transfer {C : Mat (U × Y)} (hc : Op C 1) {x : X} (hx : 0 < μ x)
    (h : vnorm (t.approx x - C *ᵥ t.approx x) ≤ δ/2) :
    vnorm (z x - C *ᵥ z x) ≤ δ := by
  have h₁ : vnorm (z x - t.approx x) ≤ δ/4 := t.close _ hx
  have h₂ := op_one hc h₁
  rw [show z x - C *ᵥ z x = (z x - t.approx x) + (t.approx x - C *ᵥ t.approx x) -
      C *ᵥ (z x - t.approx x) by rw [mulVec_sub]; abel]
  refine (vnorm_sub _ _).trans ?_
  exact (add_le_add (vnorm_add _ _) h₂).trans (by linarith only [h₁,h])

end ProgramTest

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.List
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {I : Type} [Fintype I]

abbrev Inputs (I : Type) := I ⊕ I ⊕ I

def space (S : I → Type) : Inputs I → Type
  | .inl i => S i
  | .inr (.inl i) => Unit × S i
  | .inr (.inr i) => (Unit × S i) × S i

variable {S : I → Type} [∀ i, Fintype (S i)]

abbrev spaceFinite (S : I → Type) [∀ i, Fintype (S i)] : ∀ j, Fintype (space S j)
  | .inl i => inferInstanceAs (Fintype (S i))
  | .inr (.inl i) => inferInstanceAs (Fintype (Unit × S i))
  | .inr (.inr i) => inferInstanceAs (Fintype ((Unit × S i) × S i))

local instance (S : I → Type) [∀ i, Fintype (S i)] (j : Inputs I) : Fintype (space S j) := spaceFinite S j

def constantOne (X : Type) (_ : X) (_ : Unit) := (1:ℝ)

def unitPair (s : Signal μ Z) (x : X) := prodVec (constantOne X x) (s.v x)

def unitTriple (s : Signal μ Z) (x : X) := prodVec (unitPair s x) (s.v x)

def inputs (s : ∀ i, Signal μ (S i)) : ∀ j, X → space S j → ℝ
  | .inl i => (s i).v
  | .inr (.inl i) => unitPair (s i)
  | .inr (.inr i) => unitTriple (s i)

omit [Fintype I] in
lemma inputs_bdd (s : ∀ i, Signal μ (S i)) (j : Inputs I) :
    Bdd μ (inputs s j) 1 := by
  have hj (i : I) : Bdd μ (unitPair (s i)) 1 := by
    have h := pair_bdd (unit_bdd μ) (signal_bdd (s i))
    rw [one_mul] at h
    exact h
  rcases j with i|i|i
  · exact signal_bdd (s i)
  · exact hj i
  · have h := pair_bdd (hj i) (signal_bdd (s i))
    rw [mul_one] at h
    exact h

omit [Fintype I] in
lemma input_dim {K c : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c)
    (hs : ∀ i, (Fintype.card (S i) : ℝ) ≤ K^c) (j : Inputs I) :
    (Fintype.card (space S j) : ℝ) ≤ K^(2*c) := by
  have hk := zero_lt_one.trans_le hK
  have hd := Real.rpow_le_rpow_of_exponent_le hK (by linarith only [hc] : c ≤ 2*c)
  rcases j with i|i|i
  · exact (hs i).trans hd
  · change (Fintype.card (Unit × S i) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_unit,one_mul]
    exact (hs i).trans hd
  · change (Fintype.card ((Unit × S i) × S i) : ℝ) ≤ _
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_unit,one_mul,Nat.cast_mul,two_mul,rpow_add hk]
    exact mul_le_mul (hs i) (hs i) (Nat.cast_nonneg _) (by positivity)

namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p

lemma regular (hr : Regularization n) (hI : (Fintype.card I : ℝ) ≤ M)
    (s : ∀ i, Signal μ (S i)) (hs : ∀ i, (Fintype.card (S i) : ℝ) ≤ K^(programCost M δ)) :
    ∃ ν : Law X, Change μ ν (K^(α+σ/2)) ∧
      ∀ i, Scalar ν K α (unitTriple (s i)) ∧ Mixed ν K α (unitPair (s i)) (s i).v := by
  have h : (Fintype.card (Inputs I) : ℝ) ≤ 3*M := by
    rw [Fintype.card_sum,Fintype.card_sum,Nat.cast_add,Nat.cast_add]
    linarith only [hI]
  obtain ⟨ν,hν,h₁,h₂,_⟩ := p.margin.regular (W := space S) hr
    (by linarith only [p.p1] : 1 ≤ 2*(programCost M δ))
    (p.logCount (Nat.cast_nonneg _) h) p.logDim (input_dim p.k1 p.pp.le hs)
    (inputs s) (inputs_bdd s)
  exact ⟨ν,hν,fun i => ⟨h₁ (.inr (.inr i)),h₂ (.inr (.inl i)) (.inl i)⟩⟩

end Batch

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Approximate
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p

lemma approximate (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^(5*D))
    (hY : (Fintype.card Y : ℝ) ≤ K^(5*D)) {z : X → U × Y → ℝ} (t : ProgramTest μ z K M δ)
    {ν : Law X} (hν : ν.AC μ) (hs : Scalar ν K α (unitTriple t.s))
    (hm : Mixed ν K α (unitPair t.s) t.s.v) :
    ∃ C : Mat (U × Y), Admissible C (testBound K D M δ (threshold n)) ∧
      ν.E (fun x => vnorm (t.approx x - C *ᵥ t.approx x)^2) ≤ ((programCost M δ)⁻¹)^2 := by
  have hr := TangentQuantum.rotations (le_refl 256) (t.signal hν)
    (fun _ (_ : Unit) => (1:ℝ)) (column U) t.A p.base p.dim5 p.ap
    (by linarith only [p.rate']) p.m1 (inv_pos.mpr p.pp)
    (inv_le_one_of_one_le₀ p.p1) p.copies p.allowed hu hU hY
    (t.dim.trans p.program_dim) ((column_adm hu).mono p.m1) t.op (unit_bdd ν) hs hm
  rw [column_apply X U] at hr
  obtain ⟨C,hc,_,hh⟩ := hr
  refine ⟨C,hc.mono p.price,?_⟩
  exact (rms_sq ν _).symm.trans_le (pow_le_pow_left₀ (rms_nn _ _) hh 2)

end Batch

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Prepare
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p

lemma prepare (hr : Regularization n) {I : Type} [Fintype I]
    {Y : I → Type} [∀ i, Fintype (Y i)] (z : ∀ i, X → U × Y i → ℝ)
    (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^(5*D))
    (hI : (Fintype.card I : ℝ) ≤ M)
    (hY : ∀ i, (Fintype.card (Y i) : ℝ) ≤ K^(5*D))
    (hz : ∀ i, Certificate μ (z i) K M) :
    ∃ ν : Law X, Change μ ν (K^(α+σ)) ∧
      ∀ i, Almost ν (z i) (testBound K D M δ (threshold n)) δ := by
  let t (i : I) := Classical.choice ((hz i).witness p.positive p.accuracy)
  obtain ⟨ν,hν,h⟩ := p.regular hr hI (S := fun i => (t i).S)
    (fun i => (t i).s) (fun i => (t i).dim)
  choose C hc he using
    (fun i => p.approximate hu hU (hY i) (t i) hν.ac (h i).1 (h i).2)
  obtain ⟨η,hη,hh⟩ := simultaneous
    (fun i x => vnorm ((t i).approx x - C i *ᵥ (t i).approx x))
    (half_pos p.positive) he (p.mass hI)
  refine ⟨η,(hν.trans hη).mono p.margin.half_cost,fun i => ⟨C i,hc i,?_⟩⟩
  exact fun x hx => (t i).transfer (hc i).1 ((hν.trans hη).ac x hx) (hh i x hx)

end Batch

theorem prepare_of_regular {n : ℕ} (hr : Regularization n) : Prepare (threshold n) := by
  intro X U I _ _ _ Y _ μ z K D M δ α σ hK hD hM hδ hδ' hα hα' hσ hσ' hlarge
  have p : Batch K D M δ α σ n := ⟨hK,hD,hM,hδ,hδ',hα,hα',hσ,hσ',hlarge⟩
  exact p.prepare hr z

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Main
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

theorem optimize : ∃ n : ℕ, 1 ≤ n ∧ Optimize n ∧ Prepare n := by
  obtain ⟨n,hr⟩ := ScaleTransfer.regularization
  exact ⟨threshold n,by unfold threshold; omega,optimize_of_regular hr,prepare_of_regular hr⟩

end LogRank.TangentOptimize
end

-- LogRank.TangentCoarse.Main
noncomputable section
namespace LogRank.TangentCoarse

theorem search : ∃ C : ℝ, 1 ≤ C ∧ ∃ L B H : ℕ, Search C L B H :=
  search_from TangentArity.inverse TangentOptimize.optimize

end LogRank.TangentCoarse
end
