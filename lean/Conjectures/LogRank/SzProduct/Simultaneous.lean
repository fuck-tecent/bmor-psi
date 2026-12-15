import Conjectures.LogRank.SzProduct.Tensor
import Conjectures.LogRank.SzProduct.MinimaxFiber
import Conjectures.LogRank.SzProduct.Rotate

/- Selection of a common trace certificate on one margin. -/

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable [DecidableEq I]

def kernel (t : I → ℝ) (A : Rack I) : Matrix I I ℝ :=
  (Fintype.card I : ℝ) • ∑ i, (diagonal t * A i) * (diagonal t * A i)ᵀ

lemma kernel_symm (t : I → ℝ) (A : Rack I) : (kernel t A).IsSymm := by
  simp only [IsSymm,kernel,transpose_smul,transpose_sum,transpose_mul,transpose_transpose]

lemma kernel_vec (t w : I → ℝ) (A : Rack I) :
    qf (kernel t A) w = test (Fintype.card I) t A w := by
  simp only [kernel,qf,smul_mulVec,sum_mulVec,dotProduct_smul,dotProduct_sum,
    smul_eq_mul,test]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have he : (diagonal t * A k)ᵀ *ᵥ w = dir t A w k := by
    ext j
    simp only [dir,Matrix.mulVec_apply,dotProduct,Matrix.row_apply,transpose_apply,diagonal_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hh := qf_mul (diagonal t * A k)ᵀ w
  rw [he,transpose_transpose] at hh
  exact hh

lemma kernel_trace (t : I → ℝ) (Q : Matrix I I ℝ) (A : Rack I)
    (h : ∀ i, (A i)ᵀ = A i) :
    trace (Q * kernel t A) =
    (Fintype.card I:ℝ) * ∑ i, trace (A i * (diagonal t * Q * diagonal t) * A i) := by
  unfold kernel
  rw [Matrix.mul_smul,Finset.mul_sum,trace_smul,trace_sum,smul_eq_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have ht : (diagonal t)ᵀ = diagonal t := by simp
  rw [trace_mul_cycle', transpose_mul, ht,h i]
  simp only [Matrix.mul_assoc]

lemma weight_eq (t : I → ℝ) {M : Matrix I I ℝ} (hm : M.PosSemidef) :
    weight t M = SZC.Trace.quad (diagonal t) M := by
  have hs : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hm.isHermitian.eq
  rw [SZC.Trace.quad_eq]
  simp only [weight,trace,Matrix.diag_apply,Matrix.diagonal_mul]
  simp only [Matrix.mul_apply,transpose_apply,sq]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show M j i = M i j from congrArg (fun N => N i j) hs]

lemma kernel_psd {α : Type} (s : Finset α) (w : α → ℝ)
    (t : I → ℝ) (A : α → Rack I)
    (hp : ((1/100000:ℝ) • (1 : Matrix I I ℝ) - ∑ x ∈ s, w x • kernel t (A x)).PosSemidef)
    (v : I → ℝ) :
    E (fun x : s => w x) (fun x => test (Fintype.card I) t (A x) v) ≤ ns v / 100000 := by
  have hh := hp.dotProduct_mulVec_nonneg v
  simp only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,sum_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,dotProduct_sum] at hh
  change 0 ≤ 1/100000 * (v ⬝ᵥ v) - ∑ x ∈ s, w x * qf (kernel t (A x)) v at hh
  simp only [kernel_vec] at hh
  have hv : v ⬝ᵥ v = ns v := by simp only [dotProduct,ns,sq]
  rw [hv] at hh
  have he := sum_attach s (fun x => w x * test (Fintype.card I) t (A x) v)
  rw [E,← show s.attach = (univ : Finset s) by ext; simp]
  refine le_trans he.le ?_
  linarith only [hh]

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

structure Regular (V : ℝ) (p : X → ℝ) (u : X → I → ℝ) : Prop where
  law : Law p
  iso : ∀ a, E p (fun x => (a ⬝ᵥ u x)^2) = ns a
  var : ∀ A : Matrix I I ℝ, E p (fun x => (qf A (u x) - trace A)^2) ≤ V * hs A

theorem regular_lift {α : Type} {V : ℝ} {p : X → ℝ} {u : X → I → ℝ}
    (h : Regular V p u) (f : α → X) (s : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hs : ∑ a ∈ s, w a = 1)
    (hb : ∀ x, ∑ a ∈ s.filter (fun a => f a = x), w a ≤ 4 * p x) :
    Moments V (fun i : s => w i) (fun i => u (f i)) := by
  have hu : s.attach = (univ : Finset s) := by ext; simp
  have he (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
      E (fun i : s => w i) (fun i => g (f i)) ≤ 4 * E p g := by
    rw [E,← hu]
    exact (sum_attach s (fun i => w i * g (f i))).le.trans
      (Minimax.ev_le f p s w hb g hg)
  refine ⟨⟨fun i => hw _ i.property,?_⟩,fun a => ?_,fun A => ?_⟩
  · rw [← hu]
    exact (sum_attach s w).trans hs
  · exact (he (fun x => (a ⬝ᵥ u x)^2) (fun _ => sq_nonneg _)).trans_eq (by rw [h.iso])
  · refine (he (fun x => (qf A (u x) - trace A)^2) (fun _ => sq_nonneg _)).trans ?_
    linarith only [h.var A]

def axis (σ : I → ℝ) (u : X → I → ℝ) (x i : X) := delta σ (u x) (u i)

def first (a : X → I → ℝ) (c : I → X → ℝ) := SZC.Trace.rows a c

def second (a : X → I → ℝ) (c : I → X → ℝ) : Rack I :=
  fun i => SZC.Trace.moment₂ a (c i)

def Valid (V : ℝ) (t : I → ℝ) (a : X → I → ℝ) (c : I → X → ℝ) :=
  (first a c).PosSemidef ∧ trace (first a c) = 1 ∧
    V * hs (first a c) ≤ 1/100000 ∧ weight t (first a c) ≤ 1/100000

variable [DecidableEq I]

def Both (n k : ℝ) (σ : I → ℝ) (p : X → ℝ) (u : X → I → ℝ) :=
  let T := diagonal (fun i => (σ i)⁻¹)
  ∃ Q : Matrix I I ℝ, Q.PosSemidef ∧ Q.trace = 1 ∧
    ∃ G : Finset X, 3/4 ≤ ∑ x ∈ G, p x ∧
      ∀ x ∈ G, SZC.Trace.lists n k (Fintype.card I) T (T * Q * T) (axis σ u x)

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable [DecidableEq I] [Nonempty I] {n k : ℝ}
    {σ : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}

def Sample (V : ℝ) (σ : I → ℝ) (u : X → I → ℝ) :=
  {z : X × (I → X → ℝ) // Valid V (fun i => (σ i)⁻¹) (axis σ u z.1) z.2}

def atPoint {V : ℝ} (z : Sample V σ u) := z.val.1

def poly {V : ℝ} (z : Sample V σ u) :=
  second (axis σ u z.val.1) z.val.2

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma second_symm (a : X → I → ℝ) (c : I → X → ℝ) (i : I) :
    (second a c i)ᵀ = second a c i := SZC.Trace.moment₂_symm a (c i)

lemma failed (hn : 0 < n) (hk : 0 < k) (hσ : ∀ i, 0 < σ i)
    (hr : Regular (4*n/k) p u) (hf : ¬ Both n k σ p u)
    (Q : Matrix I I ℝ) (hq : Q.PosSemidef) (hq1 : Q.trace = 1) :
    ∃ T : Finset X, 1/4 < ∑ x ∈ T, p x ∧
      ∀ x ∈ T, ∃ z : Sample (4*n/k) σ u, atPoint z = x ∧
        trace (Q * kernel (fun i => (σ i)⁻¹) (poly z)) < 1/100000 := by
  let t := fun i => (σ i)⁻¹
  let R := diagonal t
  let J := R * Q * R
  let good (x : X) := SZC.Trace.lists n k (Fintype.card I) R J (axis σ u x)
  have ht : R.PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => (inv_pos.mpr (hσ i)).le)
  have hj : J.PosSemidef := by
    simpa only [J,R,conjTranspose_eq_transpose_of_trivial,diagonal_transpose]
      using hq.mul_mul_conjTranspose_same (diagonal t)
  have hlow : ¬3/4 ≤ ∑ x ∈ univ.filter good, p x :=
    fun h => hf ⟨Q,hq,hq1,_,h,fun x hx => (mem_filter.mp hx).2⟩
  refine ⟨univ.filter (fun x => ¬good x),?_,?_⟩
  · have h := sum_filter_add_sum_filter_not univ good p
    rw [hr.law.2] at h
    linarith only [hlow,h]
  · intro x hx
    have hx' : ¬ good x := (mem_filter.mp hx).2
    obtain ⟨c,hc,he,h₁,h₂,h₃⟩ := SZC.Trace.normalize hn hk
      (by positivity : 0 < (Fintype.card I:ℝ)) ht hj hx'
    have hval : Valid (4*n/k) t (axis σ u x) c := by
      refine ⟨hc,he,?_,?_⟩
      · rw [SZC.Trace.hs_sum] at h₁
        exact h₁.le
      · rw [first,weight_eq t hc]
        exact h₂.le
    refine ⟨⟨(x,c),hval⟩,rfl,?_⟩
    exact lt_of_eq_of_lt (kernel_trace t Q _ (second_symm (axis σ u x) c)) h₃

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable [DecidableEq I] [Nonempty I] {n k : ℝ}
    {σ : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}

lemma contra_side (hn : 0 < n) (hk : 0 < k) (hσ : ∀ i, 0 < σ i)
    (hr : Regular (4*n/k) p u) (hf : ¬ Both n k σ p u) :
    ∃ (s : Finset (Sample (4*n/k) σ u)) (w : s → ℝ),
      Witness (4*n/k) (fun i => (σ i)⁻¹) w
        (fun z => u (atPoint z.val))
        (fun z => first (axis σ u (atPoint z.val)) z.val.val.2)
        (fun z => poly z.val) := by
  let t := fun i => (σ i)⁻¹
  let K (z : Sample (4*n/k) σ u) := kernel t (poly z)
  obtain ⟨s,w,hw,hs,hp,hb⟩ := Minimax.mix_dominated atPoint p K (1/100000)
    hr.law.1 (fun _ => kernel_symm _ _) (failed hn hk hσ hr hf)
  refine ⟨s,fun i => w i,regular_lift hr atPoint s w hw hs hb,
    (fun z => z.val.property.1),(fun z => z.val.property.2.1),
    (fun z => z.val.property.2.2.1),(fun z => z.val.property.2.2.2),?_,
    kernel_psd s w t poly hp⟩
  intro z k i j
  exact congrArg (fun M : Matrix I I ℝ => M j i)
    (second_symm (axis σ u (atPoint z.val)) z.val.val.2 k)

/-- Simultaneous estimate for all square coefficient lists on one of the two margins.
The trace formulation suffices for the first prediction step. -/
theorem simultaneous {q : Y → ℝ} {v : Y → I → ℝ}
    (hn : 0 < n) (hk : 0 < k) (hσ : ∀ i, 0 < σ i)
    (hr : Regular (4*n/k) p u) (hc : Regular (4*n/k) q v)
    (hS : ∀ x y, (cross σ (u x) (v y))^2 = 1) :
    Both n k σ p u ∨ Both n k σ q v := by
  by_contra! h
  obtain ⟨s,_,hs⟩ := contra_side hn hk hσ hr h.1
  obtain ⟨r,_,ht⟩ := contra_side hn hk hσ hc h.2
  apply hs.impossible ht (by positivity) (fun i => (inv_pos.mpr (hσ i)).le)
  intro x y
  exact joined_svd σ u v hσ hS (atPoint x.val) (atPoint y.val)
    x.val.val.2 y.val.val.2 (hs.pos x) (ht.pos y)

end
end SZC.Tensor
