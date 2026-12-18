import Conjectures.PaperProblems.ImperfectGraphEnergyGap.Cells
import Conjectures.PaperProblems.ImperfectGraphEnergyGap.Cover
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/- IGCSpecCore -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE.Spectrum

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def orth (U : I → I → ℝ) : Prop :=
  ∀ i j, (∑ k, U k i * U k j) = if i = j then (1 : ℝ) else 0

theorem norm_transform {U : I → I → ℝ} (ho : orth U) (x : I → E) :
    (∑ k, ‖∑ i, U k i • x i‖ ^ 2) = ∑ i, ‖x i‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  unfold orth at ho
  simp only [← sum_mul, ho, ite_mul, one_mul, zero_mul]
  simp

theorem row_norm {U : I → I → ℝ} (ho : orth U) (x : I → ℝ) :
    (∑ k, (∑ i, U k i * x i) ^ 2) = ∑ i, x i ^ 2 := by
  simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs] using norm_transform ho x

variable {A : Matrix I I ℝ} (hA : A.IsHermitian)

def entry (i k : I) : ℝ := hA.eigenvectorBasis k i

theorem columns : orth (entry hA) := by
  intro i j
  simpa only [PiLp.inner_apply, Real.inner_apply, entry] using
    hA.eigenvectorBasis.inner_eq_ite i j

theorem rows : orth (fun k i => entry hA i k) := by
  intro i j
  have he := hA.eigenvectorBasis.sum_inner_mul_inner
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, entry, eq_comm] using he

theorem eigeneq (i k : I) :
    (∑ j, A i j * entry hA j k) = hA.eigenvalues k * entry hA i k := by
  exact congrFun (hA.mulVec_eigenvectorBasis k) i

theorem recon (i j : I) :
    (∑ k, entry hA j k * (hA.eigenvalues k * entry hA i k)) = A i j := by
  simp_rw [← eigeneq, mul_sum]
  rw [sum_comm]
  have hr (l : I) : (∑ k, entry hA j k * (A i l * entry hA l k)) =
      A i l * (if j = l then 1 else 0) := by
    rw [← rows hA j l, mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm ..
  simp_rw [hr]
  simp

theorem rayleigh (p q : I → E)
    (h : ∀ i j, ⟪p i, p j⟫ - ⟪q i, q j⟫ = A i j) (k : I) :
    ‖∑ i, entry hA i k • p i‖^2 - ‖∑ i, entry hA i k • q i‖^2 = hA.eigenvalues k := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← sum_sub_distrib, ← mul_sub, h]
  rw [sum_comm]
  calc
    _ = ∑ i, hA.eigenvalues k * (entry hA i k * entry hA i k) := by
      refine sum_congr rfl fun i _ => ?_
      have ht : (∑ j, entry hA j k * A i j) = hA.eigenvalues k * entry hA i k := by
        rw [← eigeneq]
        exact sum_congr rfl fun _ _ => mul_comm _ _
      rw [mul_left_comm (hA.eigenvalues k), ← ht, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm ..
    _ = _ := by rw [← mul_sum, columns hA k k, ite_eq_left rfl, mul_one]

theorem lower (p q : I → E)
    (h : ∀ i j, ⟪p i, p j⟫ - ⟪q i, q j⟫ = A i j) :
    (∑ k, max (hA.eigenvalues k) 0) ≤ ∑ i, ‖p i‖^2 := by
  rw [← norm_transform (rows hA) p]
  refine sum_le_sum fun k _ => max_le ?_ (sq_nonneg _)
  exact le_trans (rayleigh hA p q h k).symm.le (sub_le_self _ (sq_nonneg _))

end IGE.Spectrum
end


/- IGCSpecSplit -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE.Spectrum

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsHermitian)

def vec (f : I → ℝ) (i : I) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun k => Real.sqrt (max (f k) 0) * entry hA i k)

theorem vec_inner (f : I → ℝ) (i j : I) :
    ⟪vec hA f i, vec hA f j⟫ =
      ∑ k, entry hA j k * (max (f k) 0 * entry hA i k) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.inner_apply]
  change (Real.sqrt (max (f k) 0) * entry hA i k) *
    (Real.sqrt (max (f k) 0) * entry hA j k) = _
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (le_max_right ..)]
  ring

theorem vec_sum (f : I → ℝ) :
    (∑ i, ‖vec hA f i‖^2) = ∑ k, max (f k) 0 := by
  simp only [← real_inner_self_eq_norm_sq, vec_inner]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (entry hA _ k) (max (f k) 0)]
  rw [← mul_sum, columns hA k k, ite_eq_left rfl, mul_one]

theorem split_exists :
    ∃ p q : I → EuclideanSpace ℝ I,
      (∀ i j, ⟪p i,p j⟫ - ⟪q i,q j⟫ = A i j) ∧
      (∑ i, ‖p i‖^2) = (∑ k, max (hA.eigenvalues k) 0) ∧
      ∀ i, (∑ j, (⟪p i,p j⟫ + ⟪q i,q j⟫)^2) = ∑ j, A i j ^ 2 := by
  let p := vec hA hA.eigenvalues
  let q := vec hA (fun k => -hA.eigenvalues k)
  refine ⟨p,q,?_,vec_sum hA _,?_⟩
  · intro i j
    dsimp only [p,q]
    rw [vec_inner, vec_inner, ← sum_sub_distrib, ← recon hA i j]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← sub_mul]
    have ht (x : ℝ) : max x 0 - max (-x) 0 = x := by
      rcases le_total x 0 with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [ht]
  · intro i
    have h1 (j : I) : ⟪p i,p j⟫ + ⟪q i,q j⟫ =
        ∑ k, entry hA j k * (|hA.eigenvalues k| * entry hA i k) := by
      dsimp only [p,q]
      rw [vec_inner,vec_inner,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_add, ← add_mul]
      have ht (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
        rcases le_total x 0 with h|h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
      rw [ht]
    simp_rw [h1, ← recon hA i]
    rw [row_norm (columns hA) (fun k => |hA.eigenvalues k| * entry hA i k),
      row_norm (columns hA) (fun k => hA.eigenvalues k * entry hA i k)]
    simp only [mul_pow,sq_abs]

end IGE.Spectrum
end


/- IGCSpec -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE

variable {V : Type}

def defect (G : SimpleGraph V) (T : Finset V) : ℝ :=
  (∑ i, max (((G.induce (T : Set V)).isHermitian_adjMatrix ℝ).eigenvalues i) 0)
    - T.card + alpha G T

namespace Spectrum

theorem entry_induced (G : SimpleGraph V) (T : Finset V) (i j : T) :
    (G.induce (T : Set V)).adjMatrix ℝ i j = arc G i j := by
  simp [SimpleGraph.adjMatrix_apply, arc]

theorem entry_original (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    G.adjMatrix ℝ i j = arc G i j := by
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, arc, h]

end Spectrum

theorem realize (G : SimpleGraph V) (T : Finset V) :
    ∃ p q : V → EuclideanSpace ℝ T,
      Gram G T p q ∧ amt G T p = defect G T ∧
      ∀ i ∈ T, (∑ j ∈ T, (⟪p i,p j⟫ + ⟪q i,q j⟫)^2) = ∑ j ∈ T, arc G i j := by
  obtain ⟨P,Q,hg,ha,hs⟩ := Spectrum.split_exists
    ((G.induce (T : Set V)).isHermitian_adjMatrix ℝ)
  let p (i : V) := if hi : i ∈ T then P ⟨i,hi⟩ else 0
  let q (i : V) := if hi : i ∈ T then Q ⟨i,hi⟩ else 0
  have hp (i : T) : p i = P i := by simp [p, i.property]
  have hq (i : T) : q i = Q i := by simp [q, i.property]
  refine ⟨p,q,⟨?_⟩,?_,?_⟩
  · intro i hi j hj
    rw [show p i = P ⟨i,hi⟩ from hp ⟨i,hi⟩,show p j = P ⟨j,hj⟩ from hp ⟨j,hj⟩,
      show q i = Q ⟨i,hi⟩ from hq ⟨i,hi⟩,show q j = Q ⟨j,hj⟩ from hq ⟨j,hj⟩,
      hg, Spectrum.entry_induced]
  · unfold amt defect
    rw [← sum_attach]
    simp only [hp, ← ha]
    rfl
  · intro i hi
    rw [← sum_attach, ← sum_attach T (arc G i)]
    simpa only [Spectrum.entry_induced, arc_sq, hp, hq,
      show p i = P ⟨i,hi⟩ from hp ⟨i,hi⟩,
      show q i = Q ⟨i,hi⟩ from hq ⟨i,hi⟩] using! hs ⟨i,hi⟩

theorem minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {T : Finset V} {p q : V → E} (g : Gram G T p q) :
    defect G T ≤ amt G T p := by
  unfold defect amt
  gcongr
  rw [← sum_attach T]
  exact Spectrum.lower ((G.induce (T : Set V)).isHermitian_adjMatrix ℝ)
    (fun i => p i) (fun j => q j)
    (fun i j => (g.eqn i.property j.property).trans (Spectrum.entry_induced G T i j).symm)

theorem formula [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (defect G univ + Fintype.card V - alpha G univ) =
      ∑ i, |(G.isHermitian_adjMatrix ℝ).eigenvalues i| := by
  let hA := G.isHermitian_adjMatrix ℝ
  have hz : ∑ i, hA.eigenvalues i = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, SimpleGraph.adjMatrix_apply] using
      hA.trace_eq_sum_eigenvalues.symm
  have hD : defect G univ + Fintype.card V - alpha G univ =
      ∑ i, max (hA.eigenvalues i) 0 := by
    apply le_antisymm
    · obtain ⟨p,q,hg,ha,_⟩ := Spectrum.split_exists hA
      have g : Gram G univ p q :=
        ⟨fun i _ j _ => (hg i j).trans (Spectrum.entry_original G i j)⟩
      have hh := minimum g
      unfold amt at hh
      rw [card_univ,ha] at hh
      linarith
    · obtain ⟨p,q,g,ha,_⟩ := realize G univ
      have hh := Spectrum.lower hA p q (fun i j =>
        (g.eqn (mem_univ i) (mem_univ j)).trans (Spectrum.entry_original G i j).symm)
      unfold amt at ha
      rw [card_univ] at ha
      linarith
  rw [hD]
  have ha (x : ℝ) : |x| = 2 * max x 0 - x := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right h]
      ring
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
  simp_rw [ha]
  rw [sum_sub_distrib, ← mul_sum, hz, sub_zero]

end IGE
end


/- IGCPivotBase -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE

variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V} {p q : V → E}

theorem defect_split (G : SimpleGraph V) (T : Finset V) (A : Finset V) (hs : A ⊆ T)
    (he : alpha G A + alpha G (T \ A) = alpha G T) :
    defect G A + defect G (T \ A) ≤ defect G T := by
  obtain ⟨P,Q,hg,ha,_⟩ := realize G T
  refine (add_le_add (minimum (hg.mono hs)) (minimum (hg.mono (show T \ A ⊆ T from sdiff_subset)))).trans ?_
  rw [← ha]
  unfold amt
  have hb : (∑ i ∈ A, ‖P i‖^2) + (∑ i ∈ T \ A, ‖P i‖^2) = ∑ i ∈ T, ‖P i‖^2 := by
    rw [← sum_union disjoint_sdiff,union_sdiff_of_subset hs]
  have hc : A.card + (T \ A).card = T.card := by
    rw [← card_union_of_disjoint disjoint_sdiff,union_sdiff_of_subset hs]
  rw [← hc,← he,← hb,Nat.cast_add,Nat.cast_add]
  linarith

namespace Pivot

private theorem le_equiv {W : Type} {H : SimpleGraph W} {U : Finset W}
    (f : ↥T ≃ ↥U) (hf : ∀ i j : ↥T, G.Adj i j ↔ H.Adj (f i) (f j)) :
    defect G T ≤ defect H U := by
  obtain ⟨P,Q,hg,ha,_⟩ := realize H U
  let p (i : V) := if hi : i ∈ T then P (f ⟨i,hi⟩) else 0
  let q (i : V) := if hi : i ∈ T then Q (f ⟨i,hi⟩) else 0
  have gr : Gram G T p q := by
    constructor
    intro i hi j hj
    have h : G.Adj i j ↔ H.Adj (f ⟨i,hi⟩) (f ⟨j,hj⟩) := hf ⟨i,hi⟩ ⟨j,hj⟩
    simp only [p,q,dite_eq_left hi,dite_eq_left hj,
      hg.eqn (f ⟨i,hi⟩).property (f ⟨j,hj⟩).property, arc,h]
  have hs : (∑ i ∈ T, ‖p i‖^2) = ∑ i ∈ U, ‖P i‖^2 := by
    rw [← sum_attach T,← sum_attach U]
    simpa [p] using! f.sum_comp (fun i : U => ‖P i‖^2)
  have hc : T.card = U.card := by simpa using Fintype.card_congr f
  refine (minimum gr).trans_eq ?_
  rw [← ha]
  unfold amt
  rw [hs,hc,alpha_equiv f hf]

end Pivot

theorem defect_equiv {W : Type} {H : SimpleGraph W} {U : Finset W}
    (f : ↥T ≃ ↥U) (hf : ∀ i j : ↥T, G.Adj i j ↔ H.Adj (f i) (f j)) :
    defect G T = defect H U := by
  refine le_antisymm (Pivot.le_equiv f hf) (Pivot.le_equiv f.symm ?_)
  intro x y
  simpa only [Equiv.apply_symm_apply] using (hf (f.symm x) (f.symm y)).symm

namespace Pivot

def rem (G : SimpleGraph V) (T : Finset V) (v : V) : Finset V :=
  T.filter (fun i => ¬ G.Adj v i ∧ i ≠ v)

lemma mem_rem {v i : V} : i ∈ rem G T v ↔ i ∈ T ∧ ¬ G.Adj v i ∧ i ≠ v :=
  mem_filter

lemma proper {v : V} (hv : v ∈ T) : rem G T v ⊂ T :=
  ⟨filter_subset _ _,fun h => (mem_rem.mp (h hv)).2.2 rfl⟩

lemma drop {v : V} (hv : v ∈ T) : alpha G (rem G T v) + 1 ≤ alpha G T := by
  obtain ⟨A,ha,hi,hsize⟩ := exists_alpha G (rem G T v)
  have h : insert v A ⊆ T := insert_subset hv (ha.trans (filter_subset _ _))
  have hind : ind G (insert v A) := by
    intro i h₁ j h₂ he
    rcases mem_insert.mp h₁ with rfl|hi₁ <;> rcases mem_insert.mp h₂ with rfl|hi₂
    · exact he.ne rfl
    · exact (mem_rem.mp (ha hi₂)).2.1 he
    · exact (mem_rem.mp (ha hi₁)).2.1 he.symm
    · exact hi _ hi₁ _ hi₂ he
  have hn : v ∉ A := fun h => (mem_rem.mp (ha h)).2.2 rfl
  simpa [card_insert_of_notMem hn,hsize] using le_alpha h hind

lemma edge_norm (g : Gram G T p q) {i j : V} (hi : i ∈ T) (hj : j ∈ T)
    (e : G.Adj i j) : 0 < ‖p i‖ := by
  have a := (abs_le.mp (abs_real_inner_le_norm (p i) (p j))).2
  have b := ilow (q i) (q j)
  rw [g.norm hi,g.norm hj] at b
  by_contra! h
  linarith [g.edge hi hj e,mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (p j))]

lemma active (hm : Minimal G T) (g : Gram G T p q) {i : V} (hi : i ∈ T) :
    0 < ‖p i‖ := by
  obtain ⟨A,hA,_,hc⟩ := hm.avoid {i} (singleton_subset_iff.mpr hi)
    (singleton_nonempty _) (by simp)
  have h : 0 < A.card := hc.symm ▸ alpha_pos G hm.ne
  obtain ⟨j,hj⟩ := card_pos.mp h
  have ht : ({i} : Finset V) ⊂ T :=
    ⟨singleton_subset_iff.mpr hi,fun hh =>
      (mem_sdiff.mp (hA hj)).2 (hh (mem_sdiff.mp (hA hj)).1)⟩
  obtain ⟨k,hk,l,hl,e⟩ := hm.cross _ ht (singleton_nonempty _)
  rw [mem_singleton.mp hk] at e
  exact edge_norm g hi (mem_sdiff.mp hl).1 e

end Pivot
end IGE
end


/- IGCPivotReduce -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE
namespace Pivot
variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V} {p q : V → E} {v i : V}

def coeff (p : V → E) (v i : V) := ⟪p v,p i⟫ / ‖p v‖^2

def res (p u : V → E) (v i : V) := u i - coeff p v i • u v

def pair (p q : V → E) (v i : V) := ⟪p v,p i⟫ + ⟪q v,q i⟫

def slack (p q : V → E) (v i : V) :=
  ‖p i‖^2 - 1 + (1 - pair p q v i ^ 2) / (4 * ‖p v‖^2)

lemma parts (p u : V → E) (v i : V) : u i = res p u v i + coeff p v i • u v :=
  (sub_add_cancel _ _).symm

lemma perp (g : Gram G T p q) (hv : v ∈ T) (hp : 0 < ‖p v‖) (hi : i ∈ rem G T v) :
    ⟪p v,res p p v i⟫ = 0 ∧ ⟪q v,res p q v i⟫ = 0 := by
  obtain ⟨ht,he,_⟩ := mem_rem.mp hi
  simp only [res, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, g.diag hv, ← g.miss hv ht he, coeff]
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  simp

lemma reduced (g : Gram G T p q) (hv : v ∈ T) :
    Gram G (rem G T v) (res p p v) (res p q v) := by
  constructor
  intro i hi j hj
  obtain ⟨ht,he,_⟩ := mem_rem.mp hi
  obtain ⟨hu,hf,_⟩ := mem_rem.mp hj
  simp only [res, inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
  rw [← g.miss ht hv (fun e => he e.symm), ← g.miss hv hu hf,
    ← g.miss hv hv (by simp), ← g.eqn ht hu]
  ring

def exact_row (G : SimpleGraph V) (T : Finset V) (p q : V → E) (v : V) : Prop :=
  (∑ i ∈ T, pair p q v i ^ 2) = ∑ i ∈ T, arc G v i

private lemma miss_norm (g : Gram G T p q) (hv : v ∈ T) (hp : 0 < ‖p v‖)
    (hi : i ∈ T) (he : ¬ G.Adj v i) :
    ‖p i‖^2 - pair p q v i ^ 2 / (4 * ‖p v‖^2) = ‖res p p v i‖^2 := by
  rw [pair, ← g.miss hv hi he, res, norm_sub_sq_real, norm_smul,
    real_inner_smul_right, real_inner_comm (p v) (p i), mul_pow, Real.norm_eq_abs,
    sq_abs, coeff]
  field_simp
  ring

private lemma point (g : Gram G T p q) (hv : v ∈ T) (hp : 0 < ‖p v‖) (hi : i ∈ T) :
    ‖p i‖^2 - 1 + (arc G v i - pair p q v i ^ 2)/(4*‖p v‖^2) + (if i = v then 1 else 0) =
    (if i ∈ rem G T v then ‖res p p v i‖^2 - 1 else 0) +
      if G.Adj v i then slack p q v i else 0 := by
  by_cases he : G.Adj v i
  · simp [he,he.ne.symm,mem_rem,arc_one he,slack]
  · rw [arc_zero he,zero_sub,neg_div]
    by_cases heq : i = v
    · subst i
      simp only [mem_rem, ne_eq, not_true_eq_false, and_false, ite_false, ite_true,
        he, pair, real_inner_self_eq_norm_sq, g.diag hv]
      field_simp
      ring
    · simp only [he, heq, mem_rem,hi,ne_eq,not_false_eq_true,and_self,ite_false,ite_true]
      linarith [miss_norm g hv hp hi he]

lemma decompose (g : Gram G T p q) (hv : v ∈ T) (hp : 0 < ‖p v‖)
    (hrow : exact_row G T p q v) :
    amt G T p = amt G (rem G T v) (res p p v) +
      ((alpha G T:ℝ) - alpha G (rem G T v) - 1) +
      ∑ i ∈ T.filter (G.Adj v), slack p q v i := by
  have hc : (∑ i ∈ T, if i = v then (1:ℝ) else 0) = 1 := by simp [hv]
  have h := sum_congr (show T = T from rfl) fun _ hi => point g hv hp hi
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_div,sum_sub_distrib,
    show (∑ i ∈ T, pair p q v i ^ 2) = ∑ i ∈ T, arc G v i from hrow,
    sub_self,zero_div,sum_add_distrib,hc, ← sum_filter,← sum_filter] at h
  have hh : T.filter (fun i => i ∈ rem G T v) = rem G T v := by
    ext i
    simp [mem_rem]
  rw [hh, sum_sub_distrib] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  unfold amt
  linarith

end Pivot
end IGE
end


/- IGCPivotSlack -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE
namespace Pivot
variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V} {p q : V → E} {v i : V}

lemma slack_bound (g : Gram G T p q) (hv : v ∈ T) (hi : i ∈ T)
    (he : G.Adj v i) (hl : ‖p v‖ ≤ ‖p i‖) :
    0 ≤ slack p q v i ∧
    ‖p i‖ - ‖p v‖ ≤ ‖p v‖ * slack p q v i ∧
    (2*‖p v‖*‖p i‖-1-|pair p q v i|)^2 ≤ 4*‖p v‖^2 * slack p q v i := by
  have hp := edge_norm g hv hi he
  have hp' := (abs_le.mp (abs_real_inner_le_norm (p v) (p i))).2
  have hq' := ilow (q v) (q i)
  rw [g.norm hv,g.norm hi] at hq'
  have hb : |pair p q v i| ≤ 2*‖p v‖*‖p i‖-1 := by
    unfold pair
    apply abs_le.mpr
    constructor <;> linarith [g.edge hv hi he]
  have hs : 4*‖p v‖^2 * slack p q v i =
      4*‖p v‖*(‖p i‖ - ‖p v‖) + (2*‖p v‖*‖p i‖-1)^2 - |pair p q v i|^2 := by
    unfold slack
    rw [sq_abs]
    field_simp
    ring
  have hc := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h1 : ‖p i‖ - ‖p v‖ ≤ ‖p v‖ * slack p q v i := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*‖p v‖ by positivity)
    linarith only [hs,hc]
  refine ⟨nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hl).trans h1) hp,h1,?_⟩
  have h2 := mul_nonneg (abs_nonneg (pair p q v i)) (sub_nonneg.mpr hb)
  have h3 := mul_nonneg hp.le (sub_nonneg.mpr hl)
  nlinarith only [hs,h2,h3]

lemma close {δ : ℝ} (hδ : 0 ≤ δ)
    (g : Gram G T p q) (hv : v ∈ T) (hi : i ∈ T) (he : G.Adj v i)
    (hl : ‖p v‖ ≤ ‖p i‖) (hc : ‖p i‖ ≤ 2)
    (h1 : 8 * slack p q v i ≤ δ)
    (h2 : 8 * slack p q v i ≤ δ^2 / 2)
    (h3 : 16 * slack p q v i ≤ (δ^2 / 2)^2) :
    ‖p i‖^2 ≤ ‖p v‖^2 + δ ∧ (‖p i - p v‖ ≤ δ ∨ ‖q i + q v‖ ≤ δ) := by
  obtain ⟨hs,hy,hb⟩ := slack_bound g hv hi he hl
  have hc' := hl.trans hc
  have ht : ‖p i‖ - ‖p v‖ ≤ 2 * slack p q v i :=
    hy.trans (mul_le_mul_of_nonneg_right hc' hs)
  have hgap : ‖p i‖^2 - ‖p v‖^2 ≤ 8 * slack p q v i := by
    rw [sq_sub_sq]
    have ht' : ‖p i‖ + ‖p v‖ ≤ 4 := by linarith
    nlinarith only [mul_le_mul ht' ht (sub_nonneg.mpr hl) (by positivity)]
  refine ⟨by linarith only [hgap,h1],?_⟩
  have hh : 2 * ‖p v‖ * ‖p i‖ - 1 - |pair p q v i| ≤ δ^2 / 2 := by
    have hq : 4*‖p v‖^2 ≤ 16 := by nlinarith [norm_nonneg (p v)]
    have hk := hb.trans ((mul_le_mul_of_nonneg_right hq hs).trans h3)
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      (by rw [sq_abs]; exact hk))
  have hd : ‖p i‖^2 + ‖p v‖^2 - 1 - |pair p q v i| ≤ δ^2 := by
    nlinarith only [hh,hgap,h2,mul_nonneg (norm_nonneg (p v)) (sub_nonneg.mpr hl)]
  by_cases h : 0 ≤ pair p q v i
  · rw [abs_of_nonneg h,pair] at hd
    left
    apply ibound hδ
    rw [norm_sub_sq_real,real_inner_comm (p v)]
    linarith [g.edge hv hi he]
  · rw [abs_of_nonpos (le_of_not_ge h),pair] at hd
    right
    apply ibound hδ
    rw [norm_add_sq_real,real_inner_comm (q v),g.diag hi,g.diag hv]
    linarith [g.edge hv hi he]

end Pivot
end IGE
end


/- IGCPivotPos -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE
variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V} {p q : V → E} {v i : V}
namespace Pivot

lemma component (g : Gram G T p q) (hv : v ∈ T) (hp : 0 < ‖p v‖)
    (hrow : exact_row G T p q v) (hl : ∀ i ∈ T, G.Adj v i → ‖p v‖ ≤ ‖p i‖) :
    amt G (rem G T v) (res p p v) + (∑ i ∈ T.filter (G.Adj v), slack p q v i) ≤ amt G T p ∧
    0 ≤ ∑ i ∈ T.filter (G.Adj v), slack p q v i := by
  have hα : (alpha G (rem G T v):ℝ) + 1 ≤ alpha G T := by
    exact_mod_cast (drop (G := G) hv)
  constructor
  · rw [decompose g hv hp hrow]
    linarith
  · apply sum_nonneg
    intro i hi
    obtain ⟨ht,he⟩ := mem_filter.mp hi
    exact (slack_bound g hv ht he (hl i ht he)).1

end Pivot

open Pivot

theorem defect_nn (G : SimpleGraph V) (T : Finset V) : 0 ≤ defect G T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨P,Q,g,ha,hs⟩ := realize G T
    rw [← ha]
    let S := T.filter fun i => 0 < ‖P i‖
    by_cases h : S.Nonempty
    · obtain ⟨v,hv,hl⟩ := exists_min_image S (fun i => ‖P i‖) h
      obtain ⟨ht,hp⟩ := mem_filter.mp hv
      have hm (i : V) (hi : i ∈ T) (he : G.Adj v i) : ‖P v‖ ≤ ‖P i‖ :=
        hl i (mem_filter.mpr ⟨hi,edge_norm g hi ht he.symm⟩)
      obtain ⟨hh,hk⟩ := component g ht hp (hs v ht) hm
      have hy := (ih _ (proper ht)).trans (minimum (reduced g ht))
      exact (add_nonneg hy hk).trans hh
    · have hh : ind G T := fun i hi j hj he =>
        h ⟨i,mem_filter.mpr ⟨hi,edge_norm g hi hj he⟩⟩
      have hα : (T.card:ℝ) ≤ alpha G T := by exact_mod_cast le_alpha (Subset.refl T) hh
      unfold amt
      linarith [show (0:ℝ) ≤ ∑ i ∈ T, ‖P i‖^2 from sum_nonneg fun _ _ => sq_nonneg _]

namespace Pivot

lemma cap (g : Gram G T p q) (hi : i ∈ T) : ‖p i‖^2 ≤ 1 + amt G T p := by
  have hm := (defect_nn G _).trans (minimum (g.mono (erase_subset i T)))
  have ha : (alpha G (T.erase i):ℝ) ≤ alpha G T := by
    exact_mod_cast alpha_mono G (erase_subset i T)
  have hc : ((T.erase i).card:ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hi
  unfold amt at hm ⊢
  have hh := add_sum_erase T (fun j => ‖p j‖^2) hi
  linarith

lemma small (g : Gram G T p q) (hv : v ∈ T) (hp : 0 < ‖p v‖)
    (hrow : exact_row G T p q v) (hl : ∀ i ∈ T, ‖p v‖ ≤ ‖p i‖) :
    amt G (rem G T v) (res p p v) ≤ amt G T p ∧
    ∀ i ∈ T, G.Adj v i → slack p q v i ≤ amt G T p := by
  obtain ⟨h,h'⟩ := component g hv hp hrow (fun i hi _ => hl i hi)
  refine ⟨by linarith,fun i hi he => ?_⟩
  have ha := (defect_nn G _).trans (minimum (reduced g hv))
  refine le_trans (single_le_sum (f := slack p q v) ?_ (mem_filter.mpr ⟨hi,he⟩ :
    i ∈ T.filter (G.Adj v))) ?_
  · intro j hj
    obtain ⟨ht,e⟩ := mem_filter.mp hj
    exact (slack_bound g hv ht e (hl j ht)).1
  · linarith

end Pivot
end IGE
end


/- IGCPivotZero -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE
variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : SimpleGraph V} {T : Finset V} {p q : V → E} {v i : V}
namespace Pivot

private def aligned (G : SimpleGraph V) (p : V → E) (i j : V) : Prop :=
  (p i = p j ∧ ¬ G.Adj i j) ∨ (p i ≠ p j ∧ G.Adj i j)

private def exactFrame (g : Gram G T p q)
    (hb : ∀ i ∈ T, ‖p i‖ ≤ 2)
    (he : ∀ i ∈ T, ∀ j ∈ T, G.Adj i j → p i = p j ∨ q i = -q j) :
    Frame G T := by
  have tw {i j k : V} (hi : i ∈ T) (hj : j ∈ T) (a : p i = p j)
      (b : ¬ G.Adj i j) (hk : k ∈ T) : G.Adj i k ↔ G.Adj j k :=
    g.twin hi hj b (by rw [a]; norm_num) hk (hb k hk)
  have opp {i j k : V} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
      (a : p i ≠ p j) (b : G.Adj i j) (c : p j ≠ p k) (d : G.Adj j k) :
      p i = p k ∧ ¬ G.Adj i k := by
    have h₁ := (he i hi j hj b).resolve_left a
    have h₂ := (he j hj k hk d).resolve_left c
    have h₃ : q i = q k := by rw [h₁,h₂,neg_neg]
    have h₄ := g.nedge hi hk (by rw [h₃]; simp)
    have h₅ := g.dmiss hi hk h₄
    rw [h₃,sub_self,norm_zero] at h₅
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp h₅.symm),h₄⟩
  refine {
    row := fun i j => p i = p j
    col := aligned G p
    row_refl := fun _ _ => rfl
    row_symm := fun _ _ _ _ h => h.symm
    row_trans := fun _ _ _ _ _ _ h h' => h.trans h'
    col_refl := fun _ _ => Or.inl ⟨rfl,by simp⟩
    col_symm := ?_
    col_trans := ?_
    adj := ?_
    two := ?_ }
  · rintro i _ j _ (⟨a,b⟩|⟨a,b⟩)
    · exact Or.inl ⟨a.symm,fun e => b e.symm⟩
    · exact Or.inr ⟨Ne.symm a,b.symm⟩
  · rintro i hi j hj k hk (⟨a,b⟩|⟨a,b⟩) (⟨c,d⟩|⟨c,d⟩)
    · exact Or.inl ⟨a.trans c,fun e => d ((tw hi hj a b hk).mp e)⟩
    · exact Or.inr ⟨fun e => c (a.symm.trans e),(tw hi hj a b hk).mpr d⟩
    · exact Or.inr ⟨fun e => a (e.trans c.symm),((tw hj hk c d hi).mp b.symm).symm⟩
    · exact Or.inl (opp hi hj hk a b c d)
  · intro i _ j _
    unfold aligned
    tauto
  · rintro i hi j hj k hk (⟨a,b⟩|⟨a,b⟩) (⟨c,d⟩|⟨c,d⟩)
    · exact Or.inl a
    · exact Or.inl a
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (opp hi hj hk a b c d).1)

end Pivot

theorem defect_zero (G : SimpleGraph V) (T : Finset V) (hm : Minimal G T)
    (_hc : ∀ A ⊂ T, defect G A ≤ defect G T → cover G A) (hd : defect G T = 0) :
    cover G T := by
  obtain ⟨P,Q,g,ha,hs⟩ := realize G T
  have hz := ha.trans hd
  have hb (i : V) (hi : i ∈ T) : ‖P i‖ ≤ 2 :=
    ibound (by norm_num) ((Pivot.cap g hi).trans (by rw [hz]; norm_num))
  have hp (i : V) (hi : i ∈ T) (hl : ∀ j ∈ T, ‖P i‖ ≤ ‖P j‖)
      (j : V) (hj : j ∈ T) (e : G.Adj i j) :
      ‖P j‖ ≤ ‖P i‖ ∧ (P j = P i ∨ Q j = -Q i) := by
    have h := (Pivot.small g hi (Pivot.active hm g hi) (hs i hi) hl).2 j hj e
    rw [hz] at h
    obtain ⟨h₁,h₂⟩ := Pivot.close (δ := 0) le_rfl g hi hj e (hl j hj) (hb j hj)
      (by linarith) (by linarith) (by linarith)
    refine ⟨ibound (norm_nonneg _) (by simpa using h₁),?_⟩
    rcases h₂ with h₂|h₂
    · exact Or.inl (sub_eq_zero.mp (norm_le_zero_iff.mp h₂))
    · exact Or.inr (eq_neg_iff_add_eq_zero.mpr (norm_le_zero_iff.mp h₂))
  obtain ⟨v,hv,hmin⟩ := exists_min_image T (fun x => ‖P x‖) hm.ne
  let A := T.filter fun i => ‖P i‖ ≤ ‖P v‖
  have hs' : T ⊆ A := by
    by_contra hn
    obtain ⟨i,hi,j,hj,e⟩ := hm.cross A ⟨filter_subset _ _,hn⟩
      ⟨v,mem_filter.mpr ⟨hv,le_rfl⟩⟩
    obtain ⟨ht,hiv⟩ := mem_filter.mp hi
    obtain ⟨hu,hj'⟩ := mem_sdiff.mp hj
    have hh := hp i ht (fun k hk => hiv.trans (hmin k hk)) j hu e
    exact hj' (mem_filter.mpr ⟨hu,hh.1.trans hiv⟩)
  apply Frame.cover (Pivot.exactFrame g hb ?_)
  intro i hi j hj e
  have hjv := (mem_filter.mp (hs' hj)).2
  exact (hp j hj (fun k hk => hjv.trans (hmin k hk)) i hi e.symm).2

end IGE
end


/- IGCPivot -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace IGE

set_option maxHeartbeats 800000 in
theorem pivot {V : Type} (G : SimpleGraph V) (T : Finset V) (hm : Minimal G T)
    (hc : ∀ A ⊂ T, defect G A ≤ defect G T → cover G A)
    (hd : defect G T ≤ 1/(10:ℝ)^600) :
    ∃ (p q : V → EuclideanSpace ℝ T) (v : V) (H : Finset V)
      (p' q' : V → EuclideanSpace ℝ T) (c : V → ℝ), Trunk G T p q v H p' q' c := by
  rw [show (10:ℝ)^600 = ((10:ℝ)^30)^20 from pow_mul (10:ℝ) 30 20] at hd
  obtain ⟨P,Q,g,ha,hs⟩ := realize G T
  obtain ⟨v,hv,hmin⟩ := exists_min_image T (fun i => ‖P i‖) hm.ne
  have hp := Pivot.active hm g hv
  obtain ⟨hr,hl⟩ := Pivot.small g hv hp (hs v hv) hmin
  have hg := Pivot.reduced g hv
  have ht := hc _ (Pivot.proper hv) ((minimum hg).trans (hr.trans_eq ha))
  refine ⟨P,Q,v,Pivot.rem G T v,Pivot.res P P v,Pivot.res P Q v,Pivot.coeff P v,
    hm,g,?_,hv,pow_pos hp 2,fun i hi => pow_le_pow_left₀ hp.le (hmin i hi) 2,?_,
    fun _ => Pivot.mem_rem,hg,ht,?_,fun _ _ => Pivot.parts _ _ _ _,fun _ _ => Pivot.parts _ _ _ _,
    fun _ hi => (Pivot.perp g hv hp hi).1,fun _ hi => (Pivot.perp g hv hp hi).2⟩
  · intro i hi
    refine (Pivot.cap g hi).trans (add_le_add le_rfl ((ha.trans_le hd).trans ?_))
    norm_num
  · intro i hi e
    have hb : ‖P i‖ ≤ 2 := by
      apply ibound (by norm_num)
      refine (Pivot.cap g hi).trans ((add_le_add le_rfl (ha.trans_le hd)).trans ?_)
      norm_num
    have hx := (hl i hi e).trans (ha.trans_le hd)
    exact Pivot.close (by norm_num) g hv hi e (hmin i hi) hb
      ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (by norm_num))
      ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (by norm_num))
      ((mul_le_mul_of_nonneg_left hx (by norm_num)).trans (by norm_num))
  · exact hr.trans ((ha.trans_le hd).trans (by norm_num))

end IGE
end
