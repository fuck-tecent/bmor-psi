import Conjectures.LogRank.SzProduct.Simultaneous
import Conjectures.LogRank.SzProduct.TracePrep
import Conjectures.LogRank.SzProduct.SVD
import Conjectures.LogRank.SzProduct.GramBasic

/- Singular coordinates, orientation and retention of good anchors. -/

namespace SZC
open Finset
open scoped Classical
noncomputable section

open Matrix
variable {m l d : ℕ} {n k : ℝ}

def Ortho (p : Fin m → ℝ) (u : Fin m → Fin d → ℝ) :=
  ∀ i j, ∑ x, p x * u x i * u x j = if i = j then 1 else 0

structure Adapted (n k : ℝ) (p : Fin m → ℝ) (A : Matrix (Fin m) (Fin l) ℝ) : Prop where
  full : Full p
  control : ∀ {d} (u : Fin m → Fin d → ℝ), Ortho p u →
    (∀ i, (fun x => u x i) ∈ Submodule.span ℝ (Set.range A.col)) →
    (∀ x, Tensor.ns (u x) ≤ n^20) ∧
    ∀ B : Matrix (Fin d) (Fin d) ℝ,
      Tensor.E p (fun x => (Tensor.qf B (u x) - trace B)^2) ≤ (4*n/k) * Tensor.hs B

lemma Adapted.regular {p : Fin m → ℝ} {A : Matrix (Fin m) (Fin l) ℝ}
    (h : Adapted n k p A) {u : Fin m → Fin d → ℝ} (hu : Ortho p u)
    (hs : ∀ i, (fun x => u x i) ∈ Submodule.span ℝ (Set.range A.col)) :
    Tensor.Regular (4*n/k) p u ∧ ∀ x, Tensor.ns (u x) ≤ n^20 := by
  obtain ⟨he,hv⟩ := h.control u hu hs
  exact ⟨⟨h.full.law, fun a => Spectral.weighted_parseval hu a,hv⟩,he⟩

structure Oriented (n k : ℝ) (A : Matrix (Fin m) (Fin l) ℝ) (p : Fin m → ℝ)
    (q : Fin l → ℝ) (σ : Fin d → ℝ) (u : Fin m → Fin d → ℝ)
    (v : Fin l → Fin d → ℝ) : Prop where
  left : Full p
  right : Full q
  sign : ∀ x y, A x y ^ 2 = 1
  ortho : Ortho p u
  gram : Ortho q v
  bounded : ∀ y, Tensor.ns (v y) ≤ n^20
  pos : ∀ i, 0 < σ i
  unit : ∑ i, σ i ^ 2 = 1
  row : ∀ x, ∑ i, (σ i * u x i)^2 = 1
  col : ∀ y, ∑ i, (σ i * v y i)^2 = 1
  expansion : ∀ x y, A x y = ∑ i, σ i * u x i * v y i
  both : Tensor.Both n k σ p u

lemma orient {p : Fin m → ℝ} {q : Fin l → ℝ} {A : Matrix (Fin m) (Fin l) ℝ}
    (hn : 0 < n) (hk : 0 < k) (hs : ∀ x y, A x y ^ 2 = 1)
    (hp : Adapted n k p A) (hq : Adapted n k q Aᵀ) :
    ∃ (σ : Fin A.rank → ℝ) (u : Fin m → Fin A.rank → ℝ) (v : Fin l → Fin A.rank → ℝ),
    Oriented n k A p q σ u v ∨ Oriented n k Aᵀ q p σ v u := by
  obtain ⟨σ,u,v,hσ,hb,hu,hv,hx,hy,he⟩ :=
    Spectral.svd A p q hp.full.1 hq.full.1 hp.full.2 hq.full.2 hs
  obtain ⟨hr,hu'⟩ := hp.regular hu (Spectral.left_mem hσ hv he)
  obtain ⟨hc,hv'⟩ := hq.regular hv (Spectral.right_mem hσ hu he)
  have : Nonempty (Fin A.rank) := by
    by_contra! hem
    simp at hb
  refine ⟨σ,u,v,?_⟩
  rcases Tensor.simultaneous hn hk hσ hr hc
    (fun x y => by rw [← show A x y = Mixed.cross σ (u x) (v y) from he x y,hs]) with h|h
  · exact Or.inl ⟨hp.full,hq.full,hs,hu,hv,hv',hσ,hb,hx,hy,he,h⟩
  · refine Or.inr ⟨hq.full,hp.full,(fun y x => hs x y),hv,hu,hu',hσ,hb,hy,hx,?_,h⟩
    intro y x
    rw [transpose_apply,he]
    exact sum_congr rfl fun i _ => mul_right_comm _ _ _

end
end SZC

namespace SZC
open Finset
open scoped Classical
noncomputable section

open Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]

def restrict (p : X → ℝ) (G : Finset X) := fun i => if i ∈ G then p i / (∑ j ∈ G, p j) else 0

lemma restrict_law {p : X → ℝ} (hp : Law p) {G : Finset X} (hg : 0 < ∑ j ∈ G,p j) :
    Law (restrict p G) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold restrict
    split
    · exact div_nonneg (hp.1 _) hg.le
    · exact le_rfl
  · simp [restrict,← sum_div, hg.ne']

omit [Fintype X] in
lemma restrict_mem {p : X → ℝ} {G : Finset X} {i : X} (h : 0 < restrict p G i) : i ∈ G := by
  by_contra hn
  simp [restrict,hn] at h

lemma restrict_transfer {p : X → ℝ} (hp : Law p) {G : Finset X}
    (hg : 1/2 ≤ ∑ j ∈ G,p j) (s : Finset X) :
    (∑ i ∈ s, restrict p G i) / 2 ≤ ∑ i ∈ s, p i := by
  rw [Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  unfold restrict
  split
  · rw [div_div,div_le_iff₀ (by linarith only [hg])]
    exact le_mul_of_one_le_right (hp.1 i) (by linarith only [hg])
  · rw [zero_div]
    exact hp.1 i

omit [Fintype X] [Fintype Y] in
lemma HasRect.flip {M : Matrix X Y ℝ} {p : X → ℝ} {q : Y → ℝ} {b : ℝ}
    (h : HasRect Mᵀ q p b) : HasRect M p q b := by
  obtain ⟨B,A,h,a,ha⟩ := h
  exact ⟨A,B,by rwa [mul_comm],a,fun x hx y hy => ha y hy x hx⟩

lemma class_size {p : X → ℝ} {d : ℕ} {K : Type} {f : X → K} (C : Classes p f d) :
    d ≤ Fintype.card X := by
  have h : Function.Injective C.rep := fun a b he => C.uniq (congrArg f he)
  simpa using Fintype.card_le_of_injective _ h

lemma event_transfer {p : X → ℝ} {q : Y → ℝ} {G : Finset X}
    (hp : Law p) (hq : Law q) (hg : 1/2 ≤ ∑ j ∈ G,p j)
    {d : ℕ} {K : Type} {f : X → K} (C : Classes (restrict p G) f d)
    (M : Matrix X Y ℝ) (he : ∀ x x', f x = f x' → ∀ y, M x y = M x' y)
    {b : ℝ} (h : HasRect (M.submatrix C.rep id) C.w q b) :
    HasRect M p q (b/2) := by
  obtain ⟨A,B,h,a,ha⟩ := h
  refine ⟨C.pull A,B,?_,a,?_⟩
  · have hm := restrict_transfer hp hg (C.pull A)
    rw [C.mass] at hm
    refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hm (sum_nonneg fun _ _ => hq.1 _)
  · intro x hx y hy
    obtain ⟨-,i,hi,he'⟩ := C.access A x hx
    exact (he _ _ he' y).trans (ha i hi y hy)

end
end SZC

namespace SZC
open Finset
open scoped Classical
noncomputable section

open Matrix
variable {m l d : ℕ} {n k : ℝ}

structure Anchors (n k : ℝ) (p : Fin m → ℝ) (q : Fin l → ℝ)
    (s : Matrix (Fin m) (Fin d) ℝ) (v : Fin l → Fin d → ℝ)
    (σ : Fin d → ℝ) (W J : Matrix (Fin d) (Fin d) ℝ) : Prop where
  left : Full p
  right : Full q
  sign : ∀ x y, (s x ⬝ᵥ v y)^2 = 1
  gram : Ortho q v
  bounded : ∀ y, Tensor.ns (v y) ≤ n^20
  pos : ∀ i, 0 < σ i
  unit : ∑ i, σ i ^ 2 = 1
  row : ∀ x, Tensor.ns (s x) = 1
  col : ∀ y, ∑ i, (σ i * v y i)^2 = 1
  inj : Function.Injective s
  hd : 0 < (Fintype.card (Fin d):ℝ)
  hs : SZC.Trace.hs (diagonal σ) = 1
  inv : (diagonal fun i => (σ i)⁻¹) * diagonal σ = 1
  ht : (diagonal fun i => (σ i)⁻¹).PosSemidef
  hj : J.PosSemidef
  hw : Wᵀ = W
  pd : W.PosDef
  sq : (W*W).PosDef
  eq : let T := diagonal fun i => (σ i)⁻¹
       W*W = 1 + J + (Fintype.card (Fin d):ℝ)⁻¹ • (T*T)
  norm : ∀ x, Tensor.ns (W *ᵥ s x) ≤ 17
  lists : ∀ x, SZC.Trace.lists n k (Fintype.card (Fin d)) (diagonal fun i => (σ i)⁻¹)
    J (Gram.diff s x)

def paired (s : Matrix (Fin m) (Fin d) ℝ) (v : Fin l → Fin d → ℝ) :
    Matrix (Fin m) (Fin l) ℝ := Matrix.of fun x y => s x ⬝ᵥ v y

lemma Oriented.extract {p : Fin m → ℝ} {q : Fin l → ℝ}
    {σ : Fin d → ℝ} {u : Fin m → Fin d → ℝ} {v : Fin l → Fin d → ℝ}
    {A : Matrix (Fin m) (Fin l) ℝ} (h : Oriented n k A p q σ u v) :
    ∃ (r : ℕ) (w : Fin r → ℝ) (s : Matrix (Fin r) (Fin d) ℝ)
      (W J : Matrix (Fin d) (Fin d) ℝ),
      r ≤ m ∧ Anchors n k w q s v σ W J ∧
      ∀ b, HasRect (paired s v) w q b → HasRect A p q (b/2) := by
  obtain ⟨Q,hq,htr,G,hg,hl⟩ := h.both
  obtain ⟨hd,hs,hinv,ht,hj,W,hw,hpd,hww,he,hbad⟩ :=
    SZC.Trace.prepare h.left.law.1 h.pos h.unit h.ortho h.row hq htr
  let f (x : Fin m) (i : Fin d) := σ i * u x i
  let R := G.filter fun x => Tensor.ns (W *ᵥ f x) ≤ 17
  have hr : 1/2 ≤ ∑ x ∈ R, p x := SZC.Trace.keep_finset h.left.law.1 G hg hbad
  obtain ⟨r,⟨C⟩⟩ := classes (restrict p R) (restrict_law h.left.law
    (lt_of_lt_of_le (by norm_num) hr)) f
  let s := Matrix.of fun i => f (C.rep i)
  have ha (i : Fin r) : C.rep i ∈ R := restrict_mem (C.pos i)
  have hep (x : Fin m) (y : Fin l) : A x y = f x ⬝ᵥ v y := h.expansion x y
  refine ⟨r,C.w,s,W,_,by simpa using class_size C,
    ⟨C.full,h.right,?_,h.gram,h.bounded,h.pos,h.unit,(fun x => h.row _),h.col,C.uniq,
      hd,hs,hinv,ht,hj,hw,hpd,hww,he,fun x => (mem_filter.mp (ha x)).2,?_⟩,?_⟩
  · intro x y
    change (f (C.rep x) ⬝ᵥ v y)^2 = 1
    rw [← hep,h.sign]
  · intro x
    have ha' := SZC.Trace.lists_comp (hl _ (mem_filter.mp (ha x)).1) C.rep
    have ee : (Gram.diff s x : Fin r → Fin d → ℝ) =
        fun i => Tensor.axis σ u (C.rep x) (C.rep i) := by
      funext i j
      simp only [Gram.diff,Gram.center,Matrix.smul_apply,smul_eq_mul,of_apply,s,
        Tensor.axis,Mixed.delta,f]
      ring
    rwa [ee]
  · intro b hb
    refine event_transfer h.left.law h.right.law hr C A
      (fun i j e y => by rw [hep,hep,e]) ?_
    have eq : A.submatrix C.rep id = paired s v := by
      ext x y
      exact hep _ _
    rwa [eq]

end
end SZC
