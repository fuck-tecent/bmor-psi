import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C069MarkedGraph

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Horizontal.Approx
/-! # A rational horizontal approximation on the original interval -/

noncomputable section

open OAI.Erdos3 Finset
open scoped TensorProduct

namespace Chowla.Horizontal
open Direct Terminal PrimeTwist.Spectrum

variable {s d : ℕ} {G : Geometry s d}

/-- A rational polynomial of degree at most A approximates the
horizontal component of the original orbit throughout the block.
Only the common denominator needs bounding. -/
def Approx (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (A u h : ℕ) (V : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ V ∧
    ∀ n ∈ Ico u (u+h), |(m : ℝ) *
      Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n : ℤ)) T.orbit).coord - rightEval A D n| ≤ V

theorem Approx.mono {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {A u h : ℕ} {V W : ℝ}
    (hA : Approx χ T A u h V) (hVW : V ≤ W) :
    Approx χ T A u h W := by
  obtain ⟨D,m,hm,hv,he⟩ := hA
  exact ⟨D,m,hm,hv.trans hVW,fun n hn => (he n hn).trans hVW⟩

end Chowla.Horizontal
end

-- Chowla.Horizontal.Piece
/-! # Retaining one subinterval and one residue of a significant test -/

noncomputable section

open Finset Real
open scoped TensorProduct
namespace Chowla.Horizontal

open Terminal MarkedGraph Levels Direct
open Levels.Band (F mark)

variable {P U : Finset ℕ} {j h u : ℕ} {β V W : ℝ} {f : Word}

theorem score_diff {ι : Type*} (A : Finset ι) (g : ι → Word)
    (he : ∀ n ∈ Ico u (u+h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β) :
    ‖score P U j h u f‖ ≤ β * blockMass P U j h u +
      ∑ i ∈ A, ‖score P U j h u (g i)‖ := by
  have heq : score P U j h u f - ∑ i ∈ A, score P U j h u (g i) =
      ∑ n ∈ Ico u (u+h), (F P (mark U) j n : ℂ) * (f n - ∑ i ∈ A, g i n) := by
    simp only [score,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (s := A)]
  apply (norm_le_norm_sub_add _ (∑ i ∈ A, score P U j h u (g i))).trans
  apply add_le_add _ (norm_sum_le _ _)
  rw [heq,blockMass,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,F,mul_assoc,mul_comm (mark U n),
    abs_mul,← weight,abs_of_nonneg (weight_nonneg P U j n),mul_comm β]
  exact mul_le_mul (mul_le_of_le_one_left (weight_nonneg P U j n) (Law.abs_L n))
    (he n hn) (norm_nonneg _) (weight_nonneg _ _ _ _)

theorem retain {D : Scene} {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (g : ι → Word) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4*V*β ≤ 1)
    (he : ∀ n ∈ Ico u (u+D.h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β)
    (hsize : 2*V*A.card ≤ W)
    (hbounded : ∀ i ∈ A, UnitTest (g i))
    (hsupp : ∀ i ∈ A, Supported u D.h (g i)) :
    ∃ i ∈ A, D.Large W u (g i) := by
  obtain ⟨i,hi,hm⟩ := exists_max_image A (fun i => D.sizeAt u (g i)) hA
  refine ⟨i,hi,hsupp i hi,hbounded i hi,hl.mass,?_⟩
  have hbound : D.sizeAt u f ≤ β*(2*D.h) + (A.card:ℝ)*D.sizeAt u (g i) := by
    apply (score_diff (P := D.S) (U := D.U) (j := D.j) A g he).trans
    refine add_le_add (mul_le_mul_of_nonneg_left hl.mass hb) ?_
    exact (sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsize (D.size_nonneg u (g i)))
  have hcorr := hl.corr.trans (mul_le_mul_of_nonneg_left hbound hV)
  linarith only [hcorr,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg D.h)]

variable {s d t e J M l r : ℕ} {G : Geometry s d} {E : Geometry t e}
    {p q : ℝ} {ψ : Word}

def piece (u h l r J M : ℕ) (ψ : Word) (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) : Word :=
  fun n => if n ∈ Ico l r ∧ (bucket u h J n,n % M) = i then
    ψ n * (S i).eval (fun _ => n) else 0

theorem piece_intrinsic {m : ℕ} (hL : u ≤ l) (hR : l ≤ r) (hT : r ≤ u+h)
    (hM : 0 < M) (hm : 0 < m) (hc : (M:ℝ)*m ≤ exp q)
    (hψ : Function.Periodic ψ m) (hψ' : UnitTest ψ)
    (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) (hs : (S i).ComplexityLE q)
    (hu : (S i).normBound ≤ 1) :
    Native E h q u (piece u h l r J M ψ S i) (S i) := by
  obtain ⟨a,b,ha,hab,hb,he⟩ := bucket_interval hL hR hT J i.1
  let ψ' : Word := fun n => if n % M = i.2 then ψ n else 0
  refine ⟨hs,hu,a,b,M*m,ha,hab,hb,Nat.mul_pos hM hm,by exact_mod_cast hc,
    ψ',?_,?_,?_⟩
  · intro n
    have he' : ψ (n + M*m) = ψ n := by simpa using hψ.nat_mul M n
    simp only [ψ',Nat.add_mul_mod_self_left,he']
  · intro n
    dsimp only [ψ']
    split
    · exact hψ' n
    · simp
  · intro n
    simp only [he]
    by_cases hn : n ∈ Ico l r <;> by_cases h₁ : bucket u h J n = i.1 <;>
      by_cases h₂ : n % M = i.2 <;> simp [piece,ψ',Prod.ext_iff,hn,h₁,h₂]

theorem intrinsic_bounds {T : Nil G} (hf : Native G h p u f T) :
    UnitTest f ∧ Supported u h f := by
  obtain ⟨a,b,m,ha,_,hb,_,_,w,_,hw,he⟩ := hf.data
  constructor
  · intro n
    rw [he]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans
        ((T.norm_eval_le _).trans (by exact_mod_cast hf.norm))
    · simp
  · intro n hn
    rw [he] at hn
    split at hn
    · next h' => exact ⟨ha.trans (mem_Ico.mp h').1,(mem_Ico.mp h').2.trans_le hb⟩
    · contradiction

theorem piece_sum {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hψ : UnitTest ψ)
    (hf : ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0)
    (S : ℕ × ℕ → Nil E)
    (hb : 0 ≤ β)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u+h), bucket u h J n = i.1 → n % M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β)
    (n : ℕ) (hn : n ∈ Ico u (u+h)) :
    ‖f n - ∑ i ∈ range J ×ˢ range M, piece u h l r J M ψ S i n‖ ≤ β := by
  let i := (bucket u h J n,n % M)
  have hi : i ∈ range J ×ˢ range M :=
    mem_product.mpr ⟨mem_range.mpr (bucket_lt hJ hn),mem_range.mpr (Nat.mod_lt _ hM)⟩
  rw [sum_eq_single_of_mem i hi,hf]
  · by_cases h' : n ∈ Ico l r
    · rw [ite_eq_left h',piece,ite_eq_left (show n ∈ Ico l r ∧ (bucket u h J n,n % M) = i
        from ⟨h',rfl⟩),← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ n)).trans (he i n hn rfl rfl)
    · simpa [piece,h'] using hb
  · intro k _ hk
    rw [piece,ite_eq_right (fun h' => hk h'.2.symm)]

theorem piece_select {D : Scene} {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hf : Native G D.h p u f T) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4*V*β ≤ 1)
    (hperiod : (M:ℝ)*exp p ≤ exp q)
    (hsize : 2*V*(J*M:ℕ) ≤ W)
    (S : ℕ × ℕ → Nil E)
    (hs : ∀ i, (S i).ComplexityLE q) (hu : ∀ i, (S i).normBound ≤ 1)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u+D.h), bucket u D.h J n = i.1 → n % M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β) :
    ∃ g, NativeTest E D.h q u g ∧ D.Large W u g := by
  obtain ⟨l,r,m,hL,hR,hT,hm,hc,w,hw,hw',heq⟩ := hf.data
  have hc' := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)).trans hperiod
  let g := piece u D.h l r J M w S
  have hn (i : ℕ × ℕ) : Native E D.h q u (g i) (S i) :=
    piece_intrinsic hL hR hT hM hm hc' hw hw' S i (hs i) (hu i)
  have ha : (range J ×ˢ range M).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hJ,mem_range.mpr hM⟩⟩
  obtain ⟨i,_,hi⟩ := retain ha g hl hV hb hβ (piece_sum hJ hM hw' heq S hb he)
    (by simpa only [card_product,card_range] using hsize)
    (fun i _ => (intrinsic_bounds (hn i)).1) (fun i _ => (intrinsic_bounds (hn i)).2)
  exact ⟨g i,⟨S i,hn i⟩,hi⟩

end Chowla.Horizontal
end

-- Chowla.Horizontal.Residue
/-! # The polynomial family on one common quotient

The horizontal component is split into an integral monomial polynomial
divided by m and one scalar error polynomial. The latter is independent
of the residue class.
-/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum
open Subdirect (realForm)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {F : NilpotentLieFiltration L s} {D : RationalFilteredNilmanifold L s d} {V : ℝ}

theorem residual (hU : χ U = 1) (g : F.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    (he : ∀ n ∈ Ico u (u+h), |(m:ℝ)*realForm χ (atN g n).coord - rightEval A R n| ≤ V) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s+A ∧
      (∀ n : ℕ, P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m) ∧
      ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V := by
  obtain ⟨r,hr,he'⟩ := right_log A R m 0 U
  have hf := degree_add (degree_mono g.degreeLE (Nat.le_add_right s A))
    (degree_mono hr (Nat.le_add_left A s))
  obtain ⟨P,hP,hp⟩ := scalar_log hf χ
  have hp' (n : ℕ) : P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m := by
    rw [hp,atN_coord,show valAt (g.log+r) n = valAt g.log n + valAt r n from map_add _ _ _,
      map_add,he',map_smul,Subdirect.realForm_tmul,hU]
    simp [sub_eq_add_neg]
  refine ⟨P,hP,hp',fun n hn => ?_⟩
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [hp',show realForm χ (atN g n).coord - rightEval A R n / m =
      ((m:ℝ)*realForm χ (atN g n).coord - rightEval A R n)/m by field_simp,
    abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact (div_le_self (abs_nonneg _) hm').trans (he n hn)

theorem class_orbit (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e)
    (hU : χ U = 1) (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k)
    (hk : 0 < k) (g : D.filtration.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, P.eval (n:ℝ) = realForm χ (atN g n).coord - rightEval A R n / m)
    (b : ℕ) :
    let M := D.grid*k*m
    let E' := slowModel E (s*(s+A+1))
    ∃ c : ℝ, |c| ≤ M ∧ ∃ v : E'.filtration.realification.PolynomialOrbit wt,
      ∀ n : ℕ, n % M = b → (QuotientGroup.mk (atN g n) : D.Space) =
        QuotientGroup.mk (line D.filtration U (P.eval (n:ℝ) + c) *
          inclusion D.filtration hc E'.filtration (atN v n)) := by
  let M := D.grid*k*m
  let c := rep A R m M b
  obtain ⟨r,hr,he⟩ := right_log A R m c U
  have hM := Nat.mul_pos (Nat.mul_pos D.grid_pos hk) hm
  obtain ⟨v,hv⟩ := factor D.filtration hc E.filtration hU g (Nat.le_add_right s A)
    (degree_mono hr (Nat.le_add_left A s)) he
  refine ⟨c,rep_le A R hm hM b,v,fun n hn => ?_⟩
  have heq : P.eval (n:ℝ) + c = realForm χ (atN g n).coord + (c - rightEval A R n / m) := by
    rw [hP]
    ring
  have hb : line D.filtration U (c-rightEval A R n/m) ∈ D.realLattice := by
    obtain ⟨z,hz⟩ := rep_diff A R hm hn
    change rep A R m (D.grid*k*m) b - rightEval A R n/m = _ at hz
    exact (congrArg (line D.filtration U) hz).symm ▸ line_mem D hu z
  have hv' := hv n
  rw [heq]
  refine (QuotientGroup.mk_mul_of_mem (atN g n) hb).symm.trans ?_
  exact congrArg (fun z : D.RealGroup => (QuotientGroup.mk z : D.Space)) hv'.symm

end Chowla.Horizontal
end

-- Chowla.Horizontal.Component
/-! # Freezing and descending a single time cell and residue -/

noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum Real

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A a : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {D : RationalFilteredNilmanifold L s d} {p q : ℝ}
  {hc : Subdirect.Horizontal χ}

/-- All image and complexity hypotheses hold on the same quotient
for the entire family of orbits. -/
structure Common (D : RationalFilteredNilmanifold L s d) (p : ℝ)
    (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e) : Prop where
  dim : e < d
  lattice : E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
    (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel hc).incl)
  geometry : E.GeometryComplexityLE (kernelCost p)
  height : ∀ i j, rationalLogHeight (D.basis.repr (E.basis i : L) j) ≤ 4*(p+1)+1

variable {E : RationalFilteredNilmanifold (kernel hc) s e}

theorem Common.comap (h : Common D p hc E) (r : ℕ) :
    (slowModel E r).lattice ≤ D.lattice.comap (mapOfSteps
      (hL := (slowModel E r).filtration.lowerCentralSeries_eq_bot) (kernel hc).incl) := by
  intro x hx
  exact h.lattice (slowModel_lattice E r hx)

theorem period_bound (hD : D.GeometryComplexityLE p)
    (hk : (k:ℝ) ≤ exp (p+1)) (hm : (m:ℝ) ≤ exp p) :
    ((D.grid*k*m:ℕ):ℝ) ≤ exp (3*(p+1)) := by
  push_cast
  apply (mul_le_mul (mul_le_mul hD.2.1 hk (Nat.cast_nonneg _) (exp_pos _).le)
    hm (Nat.cast_nonneg _) (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

theorem component (hE : Common D p hc E) (hp : 0 ≤ p) (hq : cost a (s+A) p ≤ q)
    (hL : PullBound D p a) (T : D.Niltest wt) (hT : T.ComplexityLE p)
    (hU : χ U = 1) (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => D.basis.repr U i) ∈ denominatorGrid k) (hk : 0 < k)
    (hm : 0 < m) (hM : ((D.grid*k*m:ℕ):ℝ) ≤ exp (3*(p+1)))
    (R : ℕ → ℤ) {P : Polynomial ℝ} (hP : P.natDegree ≤ s+A)
    (he : ∀ n : ℕ, P.eval (n:ℝ) =
      Subdirect.realForm χ (atN T.orbit n).coord - rightEval A R n / m)
    (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ exp p)
    (i : ℕ × ℕ) :
    ∃ S : (slowModel E (s*(s+A+1))).Niltest wt,
      S.ComplexityLE q ∧ S.normBound = T.normBound ∧
      ∀ n ∈ Ico u (u+h), bucket u h (parts (s+A) p) n = i.1 →
        n % (D.grid*k*m) = i.2 → ‖T.eval (fun _ => n) - S.eval (fun _ => n)‖ ≤ err p := by
  obtain ⟨c,hc',hfreeze⟩ := freeze hP (exp_pos p).le hv (exp_pos _) (parts_bound (s+A) p) i.1
  obtain ⟨b,hb,v,hv'⟩ := class_orbit hc E hU hg hk T.orbit R hm he i.2
  let r := s*(s+A+1)
  let g := line D.filtration U (c+b)
  have hb' : |b| ≤ exp (3*(p+1)) := hb.trans hM
  obtain ⟨S,hS,hn,he'⟩ := pull_test (kernel hc).incl hp (hE.comap r)
    (slowModel_geometry E r hE.geometry) hE.dim.le hE.height hL T hT g
    (shift_bound hp hu hc' hb') v
  refine ⟨S,hS.mono (cost_lower hp hq).1,hn,fun n hmem hi hres => ?_⟩
  let z := inclusion D.filtration hc (slowModel E r).filtration (atN v n)
  rw [he']
  change ‖T.observable (QuotientGroup.mk (atN T.orbit n)) -
    T.observable (QuotientGroup.mk (g*z))‖ ≤ _
  rw [hv' n hres]
  refine (line_observable hp hT hu (P.eval (n:ℝ)+b) (c+b) z).trans ?_
  rw [add_sub_add_right_eq_sub,← err_eq]
  exact mul_le_mul_of_nonneg_left (hfreeze n hmem hi) (exp_pos _).le

end Chowla.Horizontal
end

-- Chowla.Horizontal.One
/-! # Horizontal elimination for an individual significant block -/

noncomputable section

open OAI.Erdos3 Module Finset Real
open scoped TensorProduct
namespace Chowla.Horizontal
open Direct Terminal Levels

variable {s d e A a u : ℕ} {p q : ℝ}
  {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ} {hc : Subdirect.Horizontal χ}
  {E : RationalFilteredNilmanifold (kernel hc) s e}
  [TopologicalSpace (ℝ ⊗[ℚ] (kernel hc))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (kernel hc))] [T2Space (ℝ ⊗[ℚ] (kernel hc))]

def lowerGeometry (E : RationalFilteredNilmanifold (kernel hc) s e) (A : ℕ) :
    Geometry (step s A) e :=
  { L := kernel hc
    model := slowModel E (s*(s+A+1)) }

/-- All geometry used to descend is fixed before selecting the test
or choosing its rational polynomial. -/
theorem one {D : Scene} {f : Word} {T : Nil G}
    (hE : Common G.model p hc E) (hp : 0 ≤ p) (hq : cost a (s+A) p ≤ q)
    (hL : PullBound G.model p a)
    {U : G.L} {k : ℕ} (hU : χ U = 1) (hk : 0 < k) (hk' : (k:ℝ) ≤ exp (p+1))
    (hu : ∀ i, RationalHeightLE (G.model.basis.repr U i) ⌈exp p⌉₊)
    (hg : (fun i => G.model.basis.repr U i) ∈ denominatorGrid k)
    (hf : Native G D.h p u f T) (hl : D.Large (exp p) u f)
    (ha : Approx χ T A u D.h (exp p)) :
    ∃ g, NativeTest (lowerGeometry (G := G) E A) D.h q u g ∧ D.Large (exp q) u g := by
  obtain ⟨R,m,hm,hmp,hR⟩ := ha
  obtain ⟨P,hP,he,hv⟩ := residual hU T.orbit R hm hR
  have hM := period_bound hf.complexity.1 hk' hmp
  obtain ⟨_,hperiod,hsize⟩ := price hp hq hM
  choose S hs hn hem using component hE hp hq hL T hf.complexity hU hu hg hk hm hM R hP he hv
  have hm' := Nat.mul_pos (Nat.mul_pos G.model.grid_pos hk) hm
  exact piece_select (E := lowerGeometry (G := G) E A)
    (parts_pos _ _) hm' hf hl (exp_pos p).le (exp_pos _).le
    (err_bound hp) hperiod hsize S hs (fun i => (hn i).trans_le hf.norm) hem

end Chowla.Horizontal
end

-- Chowla.Horizontal.Descent
/-! # Eliminating a common horizontal obstruction

The dimension decreases strictly. Both the new step and the enlarged
logarithmic budget are fixed before the scene and its geometry are given.
-/

noncomputable section

open OAI.Erdos3 Module Finset Real Filter
open scoped TensorProduct
namespace Chowla.Horizontal
open Direct Terminal

variable {s d a A : ℕ} {D : Scene} {p q : ℝ}

theorem geometry_of_many {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
    (hy : 0 < D.Y)
    (h : D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
      Approx χ T A u D.h (exp p))) :
    G.model.GeometryComplexityLE p := by
  obtain ⟨V,_,hs,hV⟩ := h.data
  have hn : V.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at hs
    exact hy.not_ge hs
  obtain ⟨u,hu⟩ := hn
  obtain ⟨_,⟨_,hf,_⟩,_⟩ := hV u hu
  exact hf.complexity.1

theorem many (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ)
    (hc : Subdirect.Horizontal χ) (hn : χ ≠ 0)
    (hb : ∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ p)
    (hy : 0 < D.Y) (hp : 0 ≤ p) (hq : cost a (s+A) p ≤ q)
    (hL : G.model.GeometryComplexityLE p → PullBound G.model p a)
    (h : D.Many (exp p) (fun u f => ∃ T : Nil G, Native G D.h p u f T ∧
      Approx χ T A u D.h (exp p))) :
    ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
      D.Many (exp q) (NativeTest G' D.h q) := by
  have hD := geometry_of_many hy h
  obtain ⟨U,k,hU,hk,hk',hu,hg⟩ := pivot G.model.basis hn hp hb
  obtain ⟨E,hl,hE,he⟩ := model G.model hc hp hD hb hU hu
  have hdim := kernel_lt G.model hc hn
  have hcommon : Common G.model p hc E := ⟨hdim,hl,hE,he⟩
  let : FiniteDimensional ℚ (kernel hc) := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (kernel hc))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (kernel hc)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (kernel hc)) := realification_moduleTopology_t2 E.basis
  have hpq : p ≤ q := (price hp hq (M := 0) (by rw [Nat.cast_zero]; exact (exp_pos _).le)).1
  refine ⟨_,hdim,lowerGeometry (G := G) E A,h.transfer (exp_le_exp.mpr hpq) ?_⟩
  rintro u f hlarge ⟨T,hf,ha⟩
  exact one hcommon hp hq (hL hD) hU hk hk' hu hg hf hlarge ha

/-- A single common obstruction is enough, with no common observable,
period, orbit or rational approximation required. -/
theorem descent (a b B C : ℝ) (j s d k A : ℕ) :
    ∃ k' : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ), Subdirect.Horizontal χ → χ ≠ 0 →
        (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) →
        D.Many (rate D.x k) (fun u f => ∃ T : Nil G,
          Native G D.h (log (rate D.x k)) u f T ∧ Approx χ T A u D.h (rate D.x k)) →
        ∃ d' : ℕ, d' < d ∧ ∃ G' : Geometry (step s A) d',
          D.Many (rate D.x k') (NativeTest G' D.h (log (rate D.x k'))) := by
  obtain ⟨r,hL⟩ := pull_bound s
  obtain ⟨m,_,hm⟩ := uniform_cost r (s+A)
  refine ⟨(k+1)*m,?_⟩
  filter_upwards [window,large_x.eventually (rate_comp k m)] with D hw hcost
  intro G χ hc hn hb hmany
  have hp := log_nonneg hmany.one
  have hq := (hm _ hp).trans hcost
  have he := exp_log (rate_pos D.x k)
  have h := many G χ hc hn hb (Scene.y_pos hw.1) hp hq (hL G.model _ hp)
    (by simpa only [he] using hmany)
  simpa only [exp_log (rate_pos D.x ((k+1)*m))] using h

end Chowla.Horizontal
end

-- Chowla.Forbidden.Native
/-! # Forbidden labels for the polynomial orbits of the selected tests -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal Lift MarkedGraph

variable {s d A : ℕ} {G : Geometry s d} {ι : Type*}

/-- Real interpolation of the original orbit evaluated by a horizontal form. -/
def orbit (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (t : ℝ) : ℝ :=
  Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitRealEval
    (fun _ : Unit => 1) (fun _ => t) T.orbit).coord

theorem orbit_nat (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (n : ℕ) :
    orbit χ T n = Subdirect.realForm χ
      (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n:ℤ)) T.orbit).coord := by
  unfold orbit
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  simp only [Int.cast_natCast]

theorem Approx.horizontal {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {z h : ℕ} {K : ℝ}
    (a : Approx A (orbit χ T) z h K) :
    Horizontal.Approx χ T A z h K := by
  obtain ⟨D,m,hm,hk,ht⟩ := a.on_block
  exact ⟨D,m,hm,hk,fun n hn => by rw [← orbit_nat]; exact ht n hn⟩

variable [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}

/-- Every bounded nonzero horizontal character is excluded from the
cofactor comparison on both sides of a retained edge. -/
def Safe (E : Edges ι) (z : ι → ℕ) (T : ι → Nil G) (A h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms G.model.basis ⌊K⌋₊,
    ¬Cofactor A (orbit χ (T i)) (z i) h K Q q ∧
    ¬Cofactor A (orbit χ (T l)) (z l) h K Q p

theorem intrinsic (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (T : ι → Nil G)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation A * (2*K)) < h)
    (hc : 32 * (labelBound d ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms G.model.basis ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound d ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Safe E' z T A h K Q) := by
  rcases dichotomy a hδ G.model.basis (fun χ i => orbit χ (T i)) hK hr hc with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hs,hg,he⟩
  · exact .inl ⟨χ,hχ,V,hv,fun i hi => (hV i hi).horizontal⟩
  right
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  exact ⟨(he hm χ hχ).2.2,(he (hg.balanced hm) χ hχ).2.2⟩

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Scene
/-! # Absorbing all forbidden-label costs on terminal scenes -/

noncomputable section
noncomputable section
open Filter Finset Real OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal Lift MarkedGraph Ladder Levels

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

private lemma long_window {A : ℕ} {T Q h : ℝ}
    (hT : 1 ≤ T) (hq : 32 * Poly.interpolation A < Q) (hh : Q^5*T ≤ h) :
    (2*Q)^4 * max 1 (Poly.interpolation A * (2*T)) < h := by
  have hi := Poly.interpolation_ge A
  have hq' : 0 < Q := by linarith
  have ht' : 0 < T := zero_lt_one.trans_le hT
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hi (by linarith : 1 ≤ 2*T))]
  apply lt_of_lt_of_le _ hh
  linarith only [mul_lt_mul_of_pos_right hq (show 0 < Q^4*T by positivity)]

private lemma numerical {T T' N : ℝ} (d : ℕ) (hT : 32 ≤ T)
    (hN : T^(3*d+4) ≤ N) (hT' : T^(3*d+4) ≤ T') :
    32*(labelBound d ⌊T⌋₊ : ℝ) ≤ 1/T*N ∧
    16*(formBound d ⌊T⌋₊ : ℝ)*T ≤ T' ∧ 1/T' ≤ 1/T/2 := by
  have ht : 0 < T := by linarith
  have ht' := (pow_pos ht _).trans_le hT'
  have h₁ : 1 ≤ T := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ ht]
    calc
      _ ≤ T * T^(3*d+2) * T := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hT
          (labelBound_le (by linarith) (Nat.floor_le ht.le)) (by positivity) ht.le) ht.le
      _ = T^(3*d+4) := by rw [pow_add,pow_add]; ring
      _ ≤ _ := hN
  · calc
      _ ≤ T*T^(3*d)*T := mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (formBound_le (by linarith) (Nat.floor_le ht.le))
          (by positivity) ht.le) ht.le
      _ = T^(3*d+2) := by rw [pow_add]; ring
      _ ≤ _ := (pow_le_pow_right₀ h₁ (by omega : 3*d+2 ≤ 3*d+4)).trans hT'
  · have h₂ : 2*T ≤ T' :=
      (show 2*T ≤ T^2 by nlinarith).trans
        ((pow_le_pow_right₀ h₁ (by omega : 2 ≤ 3*d+4)).trans hT')
    field_simp
    linarith

/-- The dimension and the polynomial degree are fixed. All label costs,
the number of forms, and the density loss fit in one additional rate step. -/
theorem parameters (hb : 0 < b) (k d A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j,
      (2*(D.Q:ℝ))^4 * max 1 (Poly.interpolation A * (2*rate D.x k)) < D.h ∧
      32*(labelBound d ⌊rate D.x k⌋₊ : ℝ) ≤ 1/rate D.x k*D.U.card ∧
      16*(formBound d ⌊rate D.x k⌋₊ : ℝ)*rate D.x k ≤ rate D.x (k+1) ∧
      1/rate D.x (k+1) ≤ 1/rate D.x k/2 := by
  filter_upwards [Q_five_rate hb k, (Q_tendsto hb).eventually_gt_atTop
    (32 * Poly.interpolation A), (rate_tendsto hk).eventually_ge_atTop 32,
    rate_pow_card hb k (3*d+4),log_rad_tendsto.eventually_ge_atTop ((3*d+4:ℕ):ℝ)]
    with D hh hq ht hn hr
  exact ⟨long_window (by linarith) hq hh,
    numerical d ht hn (rate_nat_pow hr ((Nat.cast_nonneg _).trans hr) k)⟩

theorem eventually_intrinsic (hb : 0 < b) (s d k A : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
      (∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
        (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) ∧
        ∃ V : Finset ι, D.Y ≤ rate D.x (k+1) * V.card ∧
          ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) D.h (rate D.x k)) ∨
      (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f D.U D.X D.h D.Q (1 / rate D.x (k+1)) ∧
        Safe E' z T A D.h (rate D.x k) D.Q) := by
  filter_upwards [parameters hb k d A hk] with D hpar
  intro G ι hι E z f T hg
  have ht := rate_pos D.x k
  rcases intrinsic hg (by positivity) T ht.le hpar.1 hpar.2.1 with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hs,hg',he⟩
  · obtain ⟨h₁,h₂,h₃⟩ := mem_forms.mp hχ
    refine .inl ⟨χ,h₁,h₂,fun i => Subdirect.logHeight_le (h₃ i)
      (by rw [Real.exp_log ht]; exact Nat.floor_le ht.le),V,?_,hV⟩
    change 1 / rate D.x k * D.Y < _ at hv
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ ht] at hv
    exact hv.le.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hpar.2.2.1 (by positivity))
  exact .inr ⟨E',hs,graph_mono hg' hpar.2.2.2,he⟩

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Statement
/-! # The single-edge obstruction required by the terminal descent -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair MarkedGraph

/-- A horizontal character annihilating the middle factor of a projected
comparison approximates the corresponding orbit throughout its cofactor window. -/
def AlignedBound (s C : ℕ) : Prop :=
  ∀ {d : ℕ} {G : Geometry s d} {u h b q : ℕ} {Q p : ℝ}
    {i : Bool} {T : Nil G} {χ : G.L →ₗ[ℚ] ℚ}
    {K : LieSubalgebra ℚ (Bool → G.L)} {g : JointPath G},
    0 ≤ p → (d:ℝ) ≤ p → 0 < Q → Q ≤ (q:ℝ) → 0 < h →
    u ≤ q*b → q*b < u+h → Subdirect.Horizontal χ →
    (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p+2)^30) →
    (∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0) →
    Split (square G) g K (width h Q) p → Aligned G g i b q T →
    Cofactor s (orbit χ T) u h (exp ((p+C)^C)) Q q

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Projection
/-! # The projected polynomial identity in a horizontal direction -/

noncomputable section

noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair Subdirect

private lemma substitute_real {V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    [IsScalarTower ℚ ℝ V] (a b : ℚ) (t : ℝ) (P : VectorPolynomial Unit ℚ V) :
    eval₂ (fun _ => t) (substitute (lin a b) P) =
      eval₂ (fun _ => (a:ℝ) + (b:ℝ)*t) P := by
  have he :
      (fun i => MvPolynomial.aeval (fun _ : Unit => t) (lin a b i)) =
      (fun _ : Unit => (a:ℝ) + (b:ℝ)*t) := by
    funext i
    simp [lin]
  rw [← he]
  induction P using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [substitute_tmul,eval₂_tmul]
    rw [MvPolynomial.comp_aeval_apply]
  | add P Q hP hQ => simp only [map_add,hP,hQ]

variable {s d b q : ℕ} {G : Geometry s d} {i : Bool}
  {χ : G.L →ₗ[ℚ] ℚ} {g E B V : JointPath G} {T : Nil G}
  {K : LieSubalgebra ℚ (Bool → G.L)}

def component {L : Type*} [LieRing L] [LieAlgebra ℚ L] (i : Bool)
    (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] (Bool → L)) →ₗ[ℝ] ℝ :=
  (realForm χ).comp (realificationLieHom (liePiEval (M:=fun _ : Bool => L) i)).toLinearMap

def value (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) : ℝ :=
  component i χ (eval₂ (fun _ => t) g.coord.val)

lemma aligned_value (a : Aligned G g i b q T) (χ : G.L →ₗ[ℚ] ℚ) (t : ℝ) :
    value i χ g (t-b) = orbit χ T (q*t) := by
  unfold value component
  rw [LinearMap.comp_apply,← eval₂_map]
  unfold Aligned at a
  rw [a]
  rw [pull_log,substitute_real]
  push_cast
  rw [show (q:ℝ)*b + q*(t-b) = q*t by ring]
  rfl

lemma value_mul (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (i : Bool) (g g' : JointPath G) (t : ℝ) :
    value i χ (g*g') t = value i χ g t + value i χ g' t := by
  let F := (square G).filtration.realification
  let φ := (F.polynomialOrbitRealEval wt (fun _ : Unit => t)).comp
    (F.polynomialOrbitCoordinates wt).symm.toMonoidHom
  have hl : ∀ x y : ℝ ⊗[ℚ] (Bool → G.L), (component i χ).restrictScalars ℚ ⁅x,y⁆ = 0 := by
    intro x y
    change realForm χ (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) ⁅x,y⁆) = 0
    rw [LieHom.map_lie,realForm_lie hχ]
  change component i χ (φ (g*g')).coord =
    component i χ (φ g).coord + component i χ (φ g').coord
  rw [map_mul]
  exact linearMap_lieBCH_eq_add _ hl hs _ _

lemma vanishes (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
    (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (hb : Inside (square G) K B) (t : ℝ) : value i χ B t = 0 :=
  hk _ (eval₂_mem_of_coefficients (realificationLieSubalgebra K).toSubmodule
    B.coord.val hb (fun _ : Unit => t))

/-- Moving the grid by an arbitrary integer leaves its denominator unchanged. -/
lemma translate_grid {m : ℕ}
    (hg : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (b : ℕ) (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) :
    ∃ V' : JointPath G, (square G).filtration.PolynomialRationalGrid (square G).basis wt m V' ∧
      ∀ t : ℝ, value i χ V (t-b) = value i χ V' t := by
  refine ⟨pull (square G).filtration.realification (-(b:ℚ)) 1 V,?_,?_⟩
  · simpa using back_grid (square G).filtration (square G).basis (b:ℤ) 1 one_pos m V hg
  intro t
  rw [value,value,pull_log,substitute_real]
  simp only [Rat.cast_neg,Rat.cast_natCast,Rat.cast_one,one_mul,sub_eq_add_neg,
    (add_comm) (-(b:ℝ)) t]

/-- The projected comparison is the sum of a local slow term and a rational
polynomial on the global cofactor coordinate. -/
theorem decomposition (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (he : E*B*V = g) (hB : Inside (square G) K B)
    (ha : Aligned G g i b q T) (t : ℝ) :
    orbit χ T (q*t) = value i χ E (t-b) + value i χ V (t-b) := by
  rw [← aligned_value ha,← he,value_mul hs hχ,value_mul hs hχ,vanishes hk hB,add_zero]

lemma value_sum (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) :
    value i χ g t =
      ∑ n ∈ range (s+1), component i χ
        (coefficients g.coord.val (Finsupp.single () n)) * t^n := by
  have hg : DegreeLE wt s g.coord.val :=
    (((square G).filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE
  conv_lhs => rw [value,OrbitNet.univariate_sum _ hg]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [map_sum,eval₂_monomial,map_smul,smul_eq_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finsupp.prod_single_index (by simp),mul_comm]

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Aligned
/-! # Scalar slow bounds and common integral coefficients after projection -/

noncomputable section

noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair PrimeTwist.Spectrum

variable {s d m : ℕ} {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
  {E V : JointPath G} {p r H : ℝ}

theorem value_grid (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) * value i χ V t =
        rightEval s D t := by
  have hc (n : ℕ) : ∃ a : ℤ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) *
        component i χ (coefficients V.coord.val (Finsupp.single () n)) = a :=
    form_grid G.model.basis χ _ hm (fun j => proj_grid hm hV i j n)
  choose D hD using hc
  refine ⟨D,fun t => ?_⟩
  rw [value_sum,rightEval,coeffEval,mul_sum]
  exact sum_congr rfl fun n _ => by rw [← mul_assoc,hD]

theorem value_slow (i : Bool) (hH : 0 < H)
    (hr : ∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ r)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) {t : ℝ} (ht : |t| ≤ 2*H) :
    |value i χ E t| ≤ terms s * (d*(exp p * exp r)) := by
  let c (n : ℕ) := component i χ (coefficients E.coord.val (Finsupp.single () n))
  have hc (n : ℕ) : |c n| * H^n ≤ d*(exp p * exp r) :=
    form_slow G.model.basis χ _ hr (by positivity) (fun j => proj_slow hH hE i j n)
  rw [value_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ range (s+1), d*(exp p * exp r)*2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul,abs_pow]
      have hpow : |t|^n ≤ H^n * 2^s := by
        calc
          _ ≤ (2*H)^n := pow_le_pow_left₀ (abs_nonneg _) ht _
          _ = H^n * 2^n := by rw [mul_pow,mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity)
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg (c n))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,terms]; push_cast; ring

/-- On a projected edge with a horizontal annihilator, the cofactor
approximation has a common denominator. The bounds on its size and on
the error are independent of the edge scale and the position. -/
theorem aligned (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧ AlignedBound s C := by
  obtain ⟨C,hC,hcost⟩ := loss_bound s
  refine ⟨C,hC,?_⟩
  intro d G u h b q Q p i T χ K g hp hd hQ hq hh hb hu hχ hr hk hS ha
  obtain ⟨E,B,V,m,he,hE,hm,hm',hV,hB⟩ := hS
  obtain ⟨V',hV',hv⟩ := translate_grid hV b i χ
  obtain ⟨D,hD⟩ := value_grid i χ hm hV'
  let M := m * arrayDenominator (fun j => χ (G.model.basis j))
  have hM : 0 < M := Nat.mul_pos hm (arrayDenominator_pos _)
  have hM' : (M:ℝ) ≤ exp p * exp (d*(p+2)^30) := by
    dsimp only [M]
    rw [Nat.cast_mul]
    exact mul_le_mul hm' (denominator G.model.basis χ hr) (Nat.cast_nonneg _) (exp_nonneg _)
  have hL := loss_controls s hp hd hM'
  have ht := exp_le_exp.mpr (hcost p hp)
  have hw : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  refine ⟨D,M,hM,hL.1.trans ht,?_⟩
  intro t ht'
  have ha' := decomposition hs hχ hk he hB ha t
  change |(M:ℝ) * orbit χ T ((q:ℝ)*t) - rightEval s D t| ≤ _
  have hD' : rightEval s D t = (M:ℝ)*value i χ V' t := (hD t).symm
  rw [ha',hv t,hD',mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (Nat.cast_pos.mpr hM)]
  have he' := value_slow i hw hr hE (doubled hQ hq hb hu ht')
  exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans (hL.2.trans ht)

end Chowla.Forbidden
end
end

-- Chowla.Terminal.Incidence
/-! # Common horizontal obstruction on a selected set of vertices -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

/-- A common horizontal character but individual rational polynomials.
The degree is fixed independently of the geometry, as is the complexity
exponent. -/
def Obstructed (D : Scene) (G : Geometry s d) (z : ι → ℕ)
    (T : ι → Nil G) (A k : ℕ) : Prop :=
  ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
    (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) ∧
    ∃ W : Finset ι, D.Y ≤ rate D.x k * W.card ∧
      ∀ i ∈ W, Horizontal.Approx χ (T i) A (z i) D.h (rate D.x k)

/-- Restore the set of locations from a finite set of indices. -/
theorem selected {T : ι → Nil G} {z : ι → ℕ} {f : ι → Word}
    (h : Obstructed D G z T A l)
    (hb : Blocks D.X D.h z) (hz : Function.Injective z)
    (hl : ∀ i, D.Large (rate D.x k) (z i) (f i))
    (ht : ∀ i, Native G D.h (log (rate D.x k)) (z i) (f i) (T i))
    (hr : 1 ≤ R D.x) (hx : 1 ≤ log (R D.x)) :
    ∃ χ : G.L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ Subdirect.Horizontal χ ∧
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x (max k l))) ∧
      D.Many (rate D.x (max k l)) (fun u g => ∃ t : Nil G,
        Native G D.h (log (rate D.x (max k l))) u g t ∧
        Horizontal.Approx χ t A u D.h (rate D.x (max k l))) := by

  obtain ⟨χ,hχ,hhor,hχ',W,hW,happ⟩ := h
  have hk := rate_mono hx (le_max_left k l)
  have hl' := rate_mono hx (le_max_right k l)
  have hh : Blocks D.X D.h (fun w : W.image z => w.val) := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hb.extent i
    · rintro ⟨x,hx⟩ ⟨y,hy⟩ hne
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hb.sep i j (fun he => hne (Subtype.ext (congrArg z he)))
  refine ⟨χ,hχ,hhor,fun i => (hχ' i).trans (log_le_log (rate_pos ..) hl'),
    rate_ge_one hr _,W.image z,hh,?_,?_⟩
  · rw [card_image_of_injective _ hz]
    exact hW.trans (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨f i,⟨T i,(ht i).mono (log_le_log (rate_pos ..) hk),(happ i hi).mono hl'⟩,
      (hl i).mono hk⟩

end Chowla.Terminal
end
end

-- Chowla.Terminal.ReductionStep
/-! # Dimension loss from horizontal approximations -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

/-- Uniform passage from a family with the same horizontal obstruction
to a family on a single smaller rational geometry. -/
def Elimination (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ A k : ℕ, 1 ≤ k → ∃ S K : ℕ, ∀ᶠ D in F,
    ∀ (G : Geometry s d) (χ : G.L →ₗ[ℚ] ℚ),
      Subdirect.Horizontal χ → χ ≠ 0 →
      (∀ i, rationalLogHeight (χ (G.model.basis i)) ≤ log (rate D.x k)) →
      D.Many (rate D.x k) (fun u f => ∃ T : Nil G,
        Native G D.h (log (rate D.x k)) u f T ∧ Horizontal.Approx χ T A u D.h (rate D.x k)) →
      Drop D d S K

/-- Consequence of the lifted graph estimate on a two-step quotient. -/
def Projection (F : Filter Scene) (s d : ℕ) : Prop :=
  ∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
    ∃ A K : ℕ, ∀ᶠ D in F, ∀ {G : Geometry s d} {ι : Type} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
      (∃ x y : G.L, ⁅x,y⁆ ≠ 0) →
      G.model.GeometryComplexityLE (log (rate D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) →
      Links D G z T E l →
      Obstructed D G z T A K

variable {a b B C : ℝ} {j : ℕ}

theorem Elimination.drop (h : Elimination (scenes a b B C j) s d)
    (k A l : ℕ) (hk : 1 ≤ k) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {V : Finset ℕ}
      {T : V → Nil G} {f : V → Word},
      Blocks D.X D.h (fun i : V => i.val) →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (rate D.x k)) i.val (f i) (T i)) →
      Obstructed D G (fun i : V => i.val) T A l →
      Drop D d S K := by
  obtain ⟨S,K,hK⟩ := h A (max k l) (hk.trans (le_max_left ..))
  refine ⟨S,K,?_⟩
  filter_upwards [window,log_rad_tendsto.eventually_ge_atTop 1,hK] with D hw hx hD
  intro G V T f hb hl hn ho
  obtain ⟨χ,hχ,hhor,hb',hm⟩ := selected ho hb Subtype.val_injective hl hn hw.1.scale hx
  exact hD G χ hhor hχ hb' hm

end Chowla.Terminal
end
end

-- Chowla.Terminal.Clean
/-! # Excluding a deficient projection on every retained edge -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Filter Finset Levels Ladder MarkedGraph Forbidden

variable {D : Scene} {k l n A : ℕ} {ι : Type*}
    {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}
    {a b B C : ℝ} {j : ℕ}

/-- A deficient projection produces an approximation in a previously
excluded cofactor window. The diameter, height, and denominators of the
approximation all fit in the same enlarged budget. -/
theorem links_of_safe [Fintype ι] (h₀ : 0 < D.h) (hr : 0 ≤ log (rate D.x l))
    (hgeom : G.model.GeometryComplexityLE (log (rate D.x l)))
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (h₁ : (log (rate D.x l)+2)^30 ≤ log (rate D.x k))
    (h₂ : (log (rate D.x l)+A)^A ≤ log (rate D.x k))
    (hc : AlignedBound s A)
    (hgraph : Graph E z f D.U D.X D.h D.Q (1 / rate D.x n))
    (hs : Safe E z T s D.h (rate D.x k) D.Q)
    (h : Comparisons D G z T E l) :
    Links D G z T E l := by
  intro i j p q he
  obtain ⟨t,hi,hi',hj,hj',K,g,hK,hE,hsplit,ha,hb⟩ := h he
  rcases pair_choices G hcent hr hgeom hK hE with
    ⟨o,χ,hχ,hhor,hχ',ho⟩ | hg
  · exfalso
    have hm : χ ∈ forms G.model.basis ⌊rate D.x k⌋₊ := by
      rw [← exp_log (rate_pos ..),mem_forms_exp]
      exact ⟨hχ,hhor,fun j => (hχ' j).trans h₁⟩

    have hB : exp ((log (rate D.x l)+A)^A) ≤ rate D.x k :=
      (exp_le_exp.mpr h₂).trans_eq (exp_log (rate_pos ..))
    obtain ⟨hp,hq⟩ := hgraph.positions.labels he
    have hq₀ := hgraph.positions.qpos
    cases o
    · have hv := hc (G:=G) (i:=false) hr hgeom.1 hq₀
        (hgraph.positions.band q hq).1 h₀ hi hi' hhor hχ' ho hsplit ha
      exact (hs he χ hm).1 (Approx.mono hv hB)
    · have hv := hc (G:=G) (i:=true) hr hgeom.1 hq₀
        (hgraph.positions.band p hp).1 h₀ hj hj' hhor hχ' ho hsplit hb
      exact (hs he χ hm).2 (Approx.mono hv hB)
  · exact ⟨t,hi,hi',hj,hj',K,g,hsplit,ha,hb,hg⟩

/-- Exponent at which the forbidden-label argument must be applied,
given the input edge density and the log-height exponent. -/
def reserve (n l A : ℕ) : ℕ := max (n+1) (max ((l+1)*30) ((l+1)*A))

theorem reserve_ge (n l A : ℕ) : n+1 ≤ reserve n l A := le_max_left ..

theorem reserve_bounds (n l A : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (log (rate x l)+2)^30 ≤ log (rate x (reserve n l A)) ∧
      (log (rate x l)+A)^A ≤ log (rate x (reserve n l A)) := by
  filter_upwards [rate_comp l 30,rate_comp l A,tendsto_log_R.eventually_ge_atTop 1,
    R_tendsto.eventually_ge_atTop 1] with x ht hu hv hw
  have hr := log_nonneg (rate_ge_one hw l)
  constructor
  · have hx : 0 ≤ log (rate x l)+2 := by linarith
    have hh : (log (rate x l)+2)^30 ≤ (log (rate x l)+(↑(30:ℕ):ℝ))^30 :=
      pow_le_pow_left₀ hx (by norm_num) _
    exact (hh.trans ht).trans (log_le_log (rate_pos ..) (rate_mono hv
      ((le_max_left ..).trans (le_max_right ..))))
  · exact hu.trans (log_le_log (rate_pos ..) (rate_mono hv
      ((le_max_right ..).trans (le_max_right ..))))

/-- The vertex set, orbit at each vertex, and the associated test are
unchanged in the second other. Only some edges are removed. -/
theorem clean (hb : 0 < b) (s d n l A : ℕ) (hc : AlignedBound s A) :
    let k := reserve n l A
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G},
      G.model.GeometryComplexityLE (log (rate D.x l)) →
      Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 →
      Graph E z f D.U D.X D.h D.Q (1 / rate D.x n) → Comparisons D G z T E l →
      Obstructed D G z T s (k+1) ∨
        ∃ E' : Lift.Edges ι, Graph E' z f D.U D.X D.h D.Q (1 / rate D.x (k+1)) ∧
          Links D G z T E' l := by

  intro k
  have hn : n+1 ≤ k := reserve_ge ..
  have hk : 1 ≤ k := by omega
  filter_upwards [window, log_rad_tendsto.eventually_ge_atTop 1,
    large_x.eventually (reserve_bounds n l A), eventually_intrinsic hb s d k s hk]
    with D hw hx hbounds hsel
  intro G ι _ E z f T hg hcent hgraph hcomp
  have hr := rate_mono hx (show n ≤ k by omega)
  have h₁ := graph_mono hgraph (one_div_le_one_div_of_le (rate_pos ..) hr)
  rcases hsel T h₁ with ⟨χ,hχ,hhor,hχ',V,hv,hV⟩ | ⟨E',hsub,hG,hSafe⟩
  · have hR := rate_mono hx (Nat.le_succ k)
    exact Or.inl ⟨χ,hχ,hhor,fun i => (hχ' i).trans (log_le_log (rate_pos ..) hR),
      V,hv,fun i hi => (hV i hi).mono hR⟩
  · exact Or.inr ⟨E',hG,links_of_safe hw.1.h_pos
      (log_nonneg (rate_ge_one hw.1.scale l)) hg hcent hbounds.1 hbounds.2 hc
      hG hSafe (hcomp.sub hsub)⟩

end Chowla.Terminal
end
end

-- Chowla.Horizontal.Elimination
/-! # Horizontal elimination in the terminal induction -/

noncomputable section

open Filter
namespace Chowla.Horizontal
open Terminal

theorem elimination (a b B C : ℝ) (j s d : ℕ) :
    Elimination (scenes a b B C j) s d := by
  intro A k _
  obtain ⟨K,hK⟩ := descent a b B C j s d k A
  refine ⟨step s A,K,?_⟩
  filter_upwards [hK] with D h
  intro G χ hc hn hb hm
  obtain ⟨e,he,G',hg⟩ := h G χ hc hn hb hm
  exact ⟨step s A,e,le_rfl,he,G',hg⟩

end Chowla.Horizontal
end

-- Chowla.Terminal.Vertical
/-! # Descent on a nonabelian model of one-dimensional center -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

variable {a b B C : ℝ} {j : ℕ}

/-- Either a deficient projection or the eventual graph comparison
forces a common horizontal obstruction on many original tests. -/
theorem vertical_drop (hb : 0 < b) (s d k n A : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hel : Elimination (scenes a b B C j) s d)
    (hproj : Projection (scenes a b B C j) s d)
    (hc : Forbidden.AlignedBound s A) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  let l := (k+3)*n
  have hkl : k ≤ l := (Nat.le_add_right k 3).trans (Nat.le_mul_of_pos_right _ hn)
  let r := reserve (k+2) l A + 1
  obtain ⟨A',k',hpro⟩ := hproj r l (Nat.succ_pos _) (hk.trans hkl)
  obtain ⟨S₁,K₁,h₁⟩ := hel.drop k s r hk
  obtain ⟨S₂,K₂,h₂⟩ := hel.drop k A' k' hk
  refine ⟨max S₁ S₂,max K₁ K₂,?_⟩
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 1, h₁, h₂, hpro,
    clean (a:=a) (B:=B) (C:=C) (j:=j) hb s d (k+2) l A hc] with D hx h₁ h₂ hpro hclean
  intro G hG
  obtain ⟨V,f,T,E,hb',_,hl,ht,_,hg,hc'⟩ := hG.data
  have hgeom := GeometryComplexityLE.mono G.model hG.geometry (log_le_log (rate_pos ..) (rate_mono hx hkl))

  rcases hclean hgeom hG.center hg hc' with ho | ⟨E',hgraph,hlink⟩
  · exact (h₁ hb' hl ht ho).mono hx (le_max_left ..) (le_max_left ..)
  · have hLie := hG.nonabelian
    push Not at hLie
    have hobs := hpro T hLie hgeom hgraph hlink
    exact (h₂ hb' hl ht hobs).mono hx (le_max_right ..) (le_max_right ..)

end Chowla.Terminal
end
end
