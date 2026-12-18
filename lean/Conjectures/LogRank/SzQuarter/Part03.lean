import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Prod.Lex.Basic
import Conjectures.LogRank.SzQuarter.Part02

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.SongBridge.Coordinates
noncomputable section
namespace LogRank.SongZhang.Bridge
open Entropy PowersEntropy Gram Fractional Finset Matrix Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]

def weights [DecidableEq X] (p : Law X) : Mat X := diagonal fun x => √(p x)

def regular (M : Matrix X Y ℝ) (p : Law X) (V : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : X → ι → ℝ) (K : Matrix Y ι ℝ),
    (∀ x, 0 < p x → ∀ i, u x i = (M*K) x i) → White p u → Quadratic p u V

lemma chart (M : Matrix X Y ℝ) :
    ∃ (α : Type) (_ : Fintype α) (a : X → α → ℝ),
      Fintype.card α = M.rank ∧ (∀ x i, ∃ y, a x i = M x y) ∧
      ∀ (ι : Type) [Fintype ι] (K : Matrix Y ι ℝ) (i : ι), ∃ w : α → ℝ,
        ∀ x, (M*K) x i = a x ⬝ᵥ w := by
  obtain ⟨T,_,hc,ht⟩ := basis_exists Mᵀ univ univ
  rw [rankOn_transpose,rankOn_univ] at hc
  choose c h using fun y => ht y (mem_univ _)
  refine ⟨T,inferInstance,fun x t => M x t.val,(Fintype.card_coe T).trans hc,
    fun _ i => ⟨i.val,rfl⟩,?_⟩
  intro ι _ K i
  refine ⟨fun t => ∑ y, c y t.val * K y i,fun x => ?_⟩
  rw [Matrix.mul_apply,dotProduct]
  calc
    _ = ∑ y, ∑ t : T, M x t.val * (c y t.val * K y i) := by
      refine sum_congr rfl fun y _ => ?_
      have he : M x y = ∑ t ∈ T, c y t * M x t := h y x (mem_univ x)
      rw [he,sum_mul]
      refine Eq.trans ?_ (sum_coe_sort T (fun t => M x t * (c y t * K y i))).symm
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

def anchor (p : Law X) (x : X) := if 0 < p x then x else (p.exists_pos).choose

lemma anchor_eq (p : Law X) (x : X) (hx : 0 < p x) : anchor p x = x := by
  rw [anchor,ite_eq_left hx]

lemma anchor_pos (p : Law X) (x : X) : 0 < p (anchor p x) := by
  rw [anchor]
  split
  · assumption
  · exact (p.exists_pos).choose_spec

lemma weighted_mass [DecidableEq X] [DecidableEq Y] (p : Law X) (q : Law Y)
    (M : Matrix X Y ℝ) (hm : ∀ x y, (M x y)^2 = 1) :
    hs2 (weights p * M * weights q) = 1 := by
  simp only [hs2,weights,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_pow,
    sq_sqrt (p.nn _),sq_sqrt (q.nn _),hm,mul_one,← mul_sum,q.total,p.total]

omit [Fintype ι] in
lemma whiten (p : Law X) (u : X → ι → ℝ)
    (F : Matrix X ι ℝ) (h : ∀ x i, F x i = √(p x) * u x i) (ho : Fᵀ * F = 1) :
    White p u := by
  unfold White
  rw [← ho]
  ext i j
  simp only [second,Matrix.sum_apply,Matrix.smul_apply,projector,vecMulVec_apply,smul_eq_mul,
    Matrix.mul_apply,transpose_apply,h]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_mul_mul_comm (√(p x)) (u x i),mul_self_sqrt (p.nn x)]

lemma side_coordinates [DecidableEq X] {M : Matrix X Y ℝ} {p : Law X} {V : ℝ}
    (hr : regular M p V) {F : Matrix X ι ℝ} (ho : Fᵀ*F = 1) (K : Matrix Y ι ℝ)
    (h : F = weights p * (M*K)) :
    ∃ u : X → ι → ℝ, White p u ∧ Quadratic p u V ∧
      (∀ x i, F x i = √(p x) * u x i) ∧ (∀ x, u (anchor p x) = u x) := by
  let u (x : X) (i : ι) := (M*K) (anchor p x) i
  have he (x : X) (i : ι) : F x i = √(p x) * u x i := by
    rw [h,weights,Matrix.diagonal_mul]
    rcases (p.nn x).eq_or_lt with hx|hx
    · rw [← hx,sqrt_zero,zero_mul,zero_mul]
    · simp only [u,anchor_eq p x hx]
  have hw := whiten p u F he ho
  refine ⟨u,hw,hr u K ?_ hw,he,fun x => ?_⟩
  · intro x hx i
    simp only [u,anchor_eq p x hx]
  · exact funext fun i => by simp only [u,anchor_eq p _ (anchor_pos p x)]

lemma coordinates {M : Matrix X Y ℝ} {p : Law X} {q : Law Y} {V : ℝ}
    (hm : ∀ x y, (M x y)^2 = 1) (hp : regular M p V) (hq : regular Mᵀ q V) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ),
      0 < Fintype.card ι ∧ Fintype.card ι ≤ M.rank ∧ (∀ i, 0 < σ i) ∧
      (∑ i, (σ i)^2) = 1 ∧ White p u ∧ White q v ∧ Quadratic p u V ∧ Quadratic q v V ∧
      ∀ x y, point σ u x ⬝ᵥ v y = M (anchor p x) (anchor q y) := by
  let A := weights p * M * weights q
  obtain ⟨ι,hι,hι',⟨e⟩⟩ := svd A
  have h₁ : e.U = weights p * (M * (weights q * (e.V * diagInv e.σ))) := by
    refine e.first.symm.trans ?_
    simp only [A,Matrix.mul_assoc]
  have h₂ : e.V = weights q * (Mᵀ * (weights p * (e.U * diagInv e.σ))) := by
    refine e.second.symm.trans ?_
    simp only [A,weights,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
  obtain ⟨u,hwu,hqu,hu,hu'⟩ := side_coordinates hp e.left _ h₁
  obtain ⟨v,hwv,hqv,hv,hv'⟩ := side_coordinates hq e.right _ h₂
  have hs : ∑ i, (e.σ i)^2 = 1 := e.mass.trans (weighted_mass p q M hm)
  have hi : 0 < Fintype.card ι := by
    by_contra! hh
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hs
  have hr : A.rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨ι,hι,hι',u,v,e.σ,hi,e.size.trans hr,e.pos,hs,hwu,hwv,hqu,hqv,?_⟩
  have he (x y) (hx : 0 < p x) (hy : 0 < q y) :
      point e.σ u x ⬝ᵥ v y = M x y := by
    have ha := congrArg (fun N : Matrix X Y ℝ => N x y) e.split
    change (weights p * M * weights q) x y = _ at ha
    rw [weights,weights,Matrix.mul_diagonal,Matrix.diagonal_mul] at ha
    apply mul_left_cancel₀ (sqrt_pos.mpr hx).ne'
    apply mul_right_cancel₀ (sqrt_pos.mpr hy).ne'
    rw [ha,Matrix.mul_apply,dotProduct,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal,transpose_apply,hu,hv,point]
    ring
  intro x y
  have hr := he _ _ (anchor_pos p x) (anchor_pos q y)
  simpa only [dotProduct,point,hu',hv'] using hr

end LogRank.SongZhang.Bridge
end

-- LogRank.ScaleBalance.Sample
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open SongZhang.Bridge

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

def weighted (M : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  Matrix.of fun x y => √(p x) * M x y * √(q y)

def cost (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) : ℝ :=
  nuclear (weighted M p q)

omit [Fintype X] [Fintype Y] in
lemma weighted_flip (M : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) :
    weighted Mᵀ q p = (weighted M p q)ᵀ := by
  ext x y
  simp only [weighted,of_apply,transpose_apply]
  ring

lemma cost_flip (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) :
    cost Mᵀ q p = cost M p q := by rw [cost,cost,weighted_flip,transpose_eq]

lemma weighted_eq (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) :
    weighted M p q = weights p * M * weights q := by
  ext x y
  simp only [weighted,weights,of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma weighted_rank (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) :
    (weighted M p q).rank ≤ M.rank := by
  rw [weighted_eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem cost_bounds (hm : ∀ x y, (M x y)^2 = 1) (p : Law X) (q : Law Y) :
    1 ≤ cost M p q ∧ cost M p q ^ 2 ≤ M.rank := by
  have h := frob_bound (weighted M p q)
  have hh := (congrArg hs2 (weighted_eq M p q)).trans (weighted_mass p q M hm)
  rw [hh,mul_one] at h
  exact ⟨by unfold cost; nlinarith only [h.1,ScaleNuclear.nonneg (weighted M p q)],
    h.2.trans (Nat.cast_le.mpr (weighted_rank _ _ _))⟩

def sample (p : Law X) (s : X → V → ℝ) : Matrix X V ℝ :=
  Matrix.of fun x i => √(p x) * s x i

omit [Fintype V] in
lemma sample_gram (p : Law X) (s : X → V → ℝ) :
    (sample p s)ᵀ * sample p s = second p s := by
  ext i j
  simp only [sample,of_apply,second,Matrix.sum_apply,Matrix.smul_apply,projector,
    vecMulVec_apply,smul_eq_mul,Matrix.mul_apply,transpose_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_mul_mul_comm (√(p x)) (s x i),mul_self_sqrt (p.nn x)]

lemma sample_sq (p : Law X) (s : X → V → ℝ) :
    hs2 (sample p s) = p.E (fun x => vnorm (s x)^2) := by
  simp only [hs2,sample,of_apply,mul_pow,sq_sqrt (p.nn _),← mul_sum,
    vnorm_sq,dot_sq,Law.E]

lemma sample_pair (p : Law X) (q : Law Y) (s : X → V → ℝ) (t : Y → V → ℝ) (x y) :
    (sample p s * (sample q t)ᵀ) x y =
      √(p x) * (s x ⬝ᵥ t y) * √(q y) := by
  simp only [Matrix.mul_apply,transpose_apply,sample,of_apply,dotProduct,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def Represents (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) (L : ℝ)
    (s : X → V → ℝ) (t : Y → V → ℝ) : Prop :=
  ∀ x y, 0 < p x → 0 < q y → M x y = L * (s x ⬝ᵥ t y)

lemma Represents.flip (h : Represents M p q L s t) :
    Represents Mᵀ q p L t s := fun y x hy hx => by
  rw [transpose_apply,dotProduct_comm]
  exact h x y hx hy

lemma Represents.ac {ν : Law Y} (h : Represents M p q L s t)
    (hρ : ρ.AC p) (hν : ν.AC q) : Represents M ρ ν L s t :=
  fun x y hx hy => h x y (hρ x hx) (hν y hy)

lemma Represents.formula (h : Represents M p q L s t) (hl : 0 ≤ L) :
    cost M p q = L * nuclear (sample p s * (sample q t)ᵀ) := by
  have he : weighted M p q = L • (sample p s * (sample q t)ᵀ) := by
    ext x y
    rw [weighted,of_apply,Matrix.smul_apply,smul_eq_mul,sample_pair]
    rcases (p.nn x).eq_or_lt with hx|hx
    · simp [← hx]
    rcases (q.nn y).eq_or_lt with hy|hy
    · simp [← hy]
    rw [h x y hx hy]
    ring
  rw [cost,he,ScaleNuclear.scale,abs_of_nonneg hl]

end LogRank.ScaleBalance
end

-- LogRank.TangentAlgebra.Spec
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y U V W : Type} [Fintype X] [Fintype Y]

def weightedStack (ν : Law X) (f : X → Matrix U V ℝ) : Matrix (X × U) V ℝ :=
  Matrix.of fun i j => √(ν i.1) * f i.1 i.2 j

def matMean (ν : Law X) (f : X → Matrix U V ℝ) : Matrix U V ℝ := ∑ x, ν x • f x

def center (ν : Law X) (f : X → Matrix U V ℝ) (x : X) := f x - matMean ν f

def doubleSample (μ : Law Y) (s : Y → V → ℝ) :=
  sample μ fun y => prodVec (s y) (s y)

variable [Fintype V] [Fintype W]

def thetaRoot [DecidableEq V] (μ : Law Y) (s : Y → V → ℝ) :=
  root (second_psd μ s)

structure Relative (μ : Law Y) (s : Y → V → ℝ) (M η : ℝ) : Prop where
  hM : 1 ≤ M
  hη : 0 ≤ η
  comparison : ∃ Δ : Mat (V × V), Δ.PosSemidef ∧ Δ.trace ≤ η^2 ∧
    Dom ((doubleSample μ s)ᵀ * doubleSample μ s) (M • (second μ s ⊗ₖ second μ s) + Δ)

def scale (n : ℕ) (M : ℝ) : ℕ := (n+1)^2 + ⌈log M / log 2⌉₊

def polynomialGain (n : ℕ) (M : ℝ) : ℝ := ((2:ℝ)^(1000*(n+1)*scale n M))⁻¹

def residualGain (n : ℕ) (M : ℝ) : ℝ := polynomialGain n M ^ 10

def productBound (n : ℕ) : ℝ := ((n:ℝ)+1)*2^n

def OneSided : Prop :=
  ∀ {Y V W : Type} [Fintype Y] [Fintype V] [DecidableEq V] [Fintype W]
    {n : ℕ} {M η : ℝ} {μ : Law Y} {s : Y → V → ℝ} {A : Matrix (Graded W n) V ℝ},
    1 ≤ n → Relative μ s M η → Symmetric A →
    fnorm A ^ 2 * η ≤ polynomialGain n M * nuclear (A * thetaRoot μ s)^2 →
    polynomialGain n M * nuclear (A * thetaRoot μ s)^2 ≤
      nuclear (square A * (doubleSample μ s)ᵀ)

end LogRank.TangentAlgebra
end

-- LogRank.TangentResidual.Spec
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  [DecidableEq V]

def pairing {U : Type} [Fintype U] (μ : Law Y) (s : Y → V → ℝ) (ν : Law X)
    (f : X → Matrix U V ℝ) : ℝ :=
  nuclear (weightedStack ν f * thetaRoot μ s)

def Criterion : Prop :=
  ∀ {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W] [DecidableEq V]
    {n : ℕ} {M η H l : ℝ} {μ : Law Y} {s : Y → V → ℝ} {ν : Law X}
    {f : X → Matrix (Graded W n) V ℝ},
    1 ≤ n → Relative μ s M η → (∀ x, 0 < ν x → Symmetric (f x)) →
    1 ≤ H → fnorm (weightedStack ν f) ≤ H → 0 < l → l ≤ pairing μ s ν f →
    H^2 * η ≤ residualGain n M * l^2 →
    nuclear (matMean ν (fun x => square (f x)) * (doubleSample μ s)ᵀ) ≤
      residualGain n M * l^2 →
    residualGain n M * pairing μ s ν f < pairing μ s ν (center ν f)

def Projected : Prop :=
  ∀ {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W] [DecidableEq V]
    {n : ℕ} {M η H l κ ζ : ℝ} {μ : Law Y} {s : Y → V → ℝ} {ν : Law X}
    {f : X → Matrix (Graded W n) V ℝ} {P : Mat (V × V)},
    1 ≤ n → Relative μ s M η → (∀ x, 0 < ν x → Symmetric (f x)) →
    1 ≤ H → fnorm (weightedStack ν f) ≤ H → 0 < l → l ≤ pairing μ s ν f →
    H^2 * η ≤ residualGain n M * l^2 →
    Pᵀ = P → fnorm (doubleSample μ s) ≤ 9 →
    fnorm (doubleSample μ s - doubleSample μ s * P) ≤ κ →
    (∀ x, 0 < ν x → fnorm (square (f x) * P) ≤ ζ) →
    9*ζ + productBound n * H^2 * κ ≤ residualGain n M * l^2 →
    residualGain n M * pairing μ s ν f < pairing μ s ν (center ν f)

end LogRank.TangentResidual
end

-- LogRank.Brouwer.Redundant
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical

variable {A B : Type} [DecidableEq A] [DecidableEq B]
  {S : Finset A} {T : Finset B} {f : A → B} {x y : A}

def removals (S : Finset A) (f : A → B) (T : Finset B) :=
  S.filter fun x => (S.erase x).image f = T

@[simp] lemma mem_removals :
    x ∈ removals S f T ↔ x ∈ S ∧ (S.erase x).image f = T := by
  simp [removals]

lemma remove_duplicate (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (heq : f x = f y) :
    x ∈ removals S f (S.image f) := by
  refine mem_removals.mpr ⟨hx,Subset.antisymm (image_mono f (erase_subset _ _)) ?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  by_cases h : a = x
  · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨hne.symm,hy⟩,heq.symm.trans (congrArg f h.symm)⟩
  exact mem_image_of_mem _ (mem_erase.mpr ⟨h,ha⟩)

lemma erase_inj (hc : T.card + 1 = S.card) (hx : x ∈ removals S f T) :
    Set.InjOn f ↑(S.erase x) := by
  obtain ⟨hx,he⟩ := mem_removals.mp hx
  apply card_image_iff.mp
  rw [he]
  exact Nat.add_right_cancel (hc.trans (card_erase_add_one hx).symm)

theorem two_removals (hc : (S.image f).card + 1 = S.card) :
    (removals S f (S.image f)).card = 2 := by
  obtain ⟨x,hx,y,hy,hn,he⟩ := exists_ne_map_eq_of_card_image_lt
    (show (S.image f).card < S.card by omega)
  refine card_eq_two.mpr ⟨x,y,hn,?_⟩
  ext z
  rw [mem_insert,mem_singleton]
  refine ⟨fun hz => ?_,?_⟩
  · by_contra! h
    exact hn (erase_inj hc hz (mem_erase.mpr ⟨h.1.symm,hx⟩)
      (mem_erase.mpr ⟨h.2.symm,hy⟩) he)
  rintro (rfl|rfl)
  · exact remove_duplicate hx hy hn he
  exact remove_duplicate hy hx hn.symm he.symm

end LogRank.Brouwer
end

-- LogRank.Brouwer.Orders
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical

structure Orders (I W L : Type) [LinearOrder L] where
  score : I → W → L
  inj : ∀ i, Function.Injective (score i)
  d : I → W
  distinct : Function.Injective d
  low : ∀ i w, score i (d i) ≤ score i w
  high : ∀ i j, i ≠ j → ∀ w, (∀ k, d k ≠ w) → score i w < score i (d j)
  point : ∃ w, ∀ i, d i ≠ w

namespace Orders
variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}

def RealPoint (s : Orders I W L) (w : W) : Prop := ∀ i, s.d i ≠ w

def Dominant (s : Orders I W L) (X : Finset W) : Prop :=
  ∀ w, ∃ i, ∀ x ∈ X, s.score i w ≤ s.score i x

def owner (s : Orders I W L) (X : Finset W) (i : I) : W :=
  if h : X.Nonempty then (exists_min_image X (s.score i) h).choose else s.d i

lemma owner_mem (s : Orders I W L) (h : X.Nonempty) (i : I) : s.owner X i ∈ X := by
  rw [owner,dite_eq_left h]
  exact (exists_min_image X (s.score i) h).choose_spec.1

lemma score_le (s : Orders I W L) (hw : w ∈ X) (i : I) :
    s.score i (s.owner X i) ≤ s.score i w := by
  have hn : X.Nonempty := ⟨w,hw⟩
  rw [owner,dite_eq_left hn]
  exact (exists_min_image X (s.score i) hn).choose_spec.2 _ hw

lemma owner_eq (hw : w ∈ X) (h : ∀ x ∈ X, s.score i w ≤ s.score i x) :
    s.owner X i = w :=
  s.inj i ((s.score_le hw i).antisymm (h _ (s.owner_mem ⟨_,hw⟩ _)))

lemma owner_boundary (hi : s.d i ∈ X) : s.owner X i = s.d i :=
  owner_eq hi (fun w _ => s.low i w)

lemma Dominant.mono (h : s.Dominant X) (hY : Y ⊆ X) : s.Dominant Y := by
  intro w
  obtain ⟨i,hi⟩ := h w
  exact ⟨i,fun x hx => hi x (hY hx)⟩

lemma Dominant.owns (h : s.Dominant X) (hw : w ∈ X) : ∃ i, s.owner X i = w := by
  obtain ⟨i,hi⟩ := h w
  exact ⟨i,owner_eq hw hi⟩

lemma Dominant.min (h : s.Dominant X) (hx : X.Nonempty) (w : W) :
    ∃ i, s.score i w ≤ s.score i (s.owner X i) := by
  obtain ⟨i,hi⟩ := h w
  exact ⟨i,hi _ (s.owner_mem hx _)⟩

lemma Dominant.missing (h : s.Dominant X) : ∃ i, s.d i ∉ X := by
  obtain ⟨v,hv⟩ := s.point
  obtain ⟨i,hi⟩ := h v
  exact ⟨i,fun hd => hv i (s.inj i ((s.low i _).antisymm (hi _ hd)))⟩

variable [Fintype I] [DecidableEq W]

lemma Dominant.image (h : s.Dominant X) (hx : X.Nonempty) :
    univ.image (s.owner X) = X := by
  ext w
  simp only [mem_image,mem_univ,true_and]
  exact ⟨fun ⟨i,hi⟩ => hi ▸ s.owner_mem hx i,h.owns⟩

omit [DecidableEq W] in
lemma Dominant.injective (h : s.Dominant X) (hx : X.Nonempty)
    (he : X.card = Fintype.card I) : Function.Injective (s.owner X) := by
  have hh : Set.InjOn (s.owner X) ↑(univ : Finset I) :=
    card_image_iff.mp (by rw [h.image hx,he,card_univ])
  exact fun _ _ h' => hh (mem_univ _) (mem_univ _) h'

end Orders

end LogRank.Brouwer
end

-- LogRank.Brouwer.Adjacent
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}

def Above (s : Orders I W L) (X : Finset W) (i : I) (w : W) : Prop :=
  ∀ j, j ≠ i → s.score j (s.owner X j) < s.score j w

lemma above_boundary (hv : v ∈ X) (hr : s.RealPoint v) (i : I) :
    s.Above X i (s.d i) :=
  fun j hj => (s.score_le hv j).trans_lt (s.high j i hj v hr)

lemma Above.at (ha : s.Above X i w) (h : s.Dominant X) (hx : X.Nonempty) :
    s.score i w ≤ s.score i (s.owner X i) := by
  obtain ⟨j,hj⟩ := h.min hx w
  by_cases he : j = i
  · exact he ▸ hj
  exact ((ha j he).not_ge hj).elim

variable [DecidableEq W]

lemma Above.unchanged (ha : s.Above X i w) (hx : X.Nonempty) (hj : j ≠ i) :
    s.owner (insert w X) j = s.owner X j := by
  apply owner_eq (mem_insert_of_mem (s.owner_mem hx j))
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact (ha _ hj).le
  exact s.score_le hz j

lemma Above.dominant (ha : s.Above X i w) (h : s.Dominant X)
    (hm : ∀ y, s.Above X i y → s.score i y ≤ s.score i w) :
    s.Dominant (insert w X) := by
  intro y
  by_cases hy : s.Above X i y
  · refine ⟨i,fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact hm y hy
    exact (hy.at h ⟨_,hx⟩).trans (s.score_le hx i)
  unfold Above at hy
  push Not at hy
  obtain ⟨j,hj,hy⟩ := hy
  refine ⟨j,fun x hx => ?_⟩
  rcases mem_insert.mp hx with rfl|hx
  · exact hy.trans (ha j hj).le
  exact hy.trans (s.score_le hx j)

variable [Fintype I]

lemma above_owner (h : s.Dominant (insert w X)) (hc : (insert w X).card = Fintype.card I)
    (he : s.owner (insert w X) i = w) : s.Above X i w := by
  intro j hj
  by_contra! hh
  have he' : s.owner (insert w X) j = w := by
    apply owner_eq (mem_insert_self ..)
    intro x hmem
    rcases mem_insert.mp hmem with rfl|hm
    · exact le_rfl
    exact hh.trans (s.score_le hm j)
  exact hj (h.injective (insert_nonempty ..) hc (he'.trans he.symm))

omit [Fintype I] in
lemma maximal (h : s.Dominant (insert w X)) (hx : X.Nonempty)
    (hy : s.Above X i v) : s.score i v ≤ s.score i w := by
  obtain ⟨j,hj⟩ := h v
  by_cases he : j = i
  · exact he ▸ hj _ (mem_insert_self ..)
  exact ((hy j he).not_ge (hj _ (mem_insert_of_mem (s.owner_mem hx _)))).elim

variable [DecidableEq I]

def choices (s : Orders I W L) (X : Finset W) : Finset I :=
  removals univ (s.owner X) X

lemma Above.fresh (ha : s.Above X i w) (hi : i ∈ s.choices X) : w ∉ X := by
  intro hw
  obtain ⟨_,he⟩ := mem_removals.mp hi
  obtain ⟨j,hj,he'⟩ := mem_image.mp (he.symm ▸ hw : w ∈ (univ.erase i).image (s.owner X))
  exact (ha j (mem_erase.mp hj).1).ne (congrArg _ he')

lemma Above.choice (ha : s.Above X i w) (hw : w ∉ X)
    (h : s.Dominant (insert w X)) (hx : X.Nonempty)
    (he : s.owner (insert w X) i = w) : i ∈ s.choices X := by
  refine mem_removals.mpr ⟨mem_univ _,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact s.owner_mem hx _
  intro hz
  obtain ⟨j,hj⟩ := h.owns (mem_insert_of_mem hz)
  have hne : j ≠ i := by
    rintro rfl
    exact hw ((hj.symm.trans he) ▸ hz)
  exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hne,mem_univ _⟩,
    (ha.unchanged hx hne).symm.trans hj⟩

end LogRank.Brouwer.Orders
end

-- LogRank.Brouwer.Extensions
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}

variable [DecidableEq W] [Fintype W]

def extensions (s : Orders I W L) (X : Finset W) :=
  univ.filter fun w => w ∉ X ∧ s.Dominant (insert w X)

@[simp] lemma mem_extensions :
    w ∈ s.extensions X ↔ w ∉ X ∧ s.Dominant (insert w X) := by simp [extensions]

variable [Fintype I]

lemma two_extensions (h : s.Dominant X) (hc : X.card + 1 = Fintype.card I)
    (hv : v ∈ X) (hr : s.RealPoint v) : (s.extensions X).card = 2 := by
  have hn : X.Nonempty := ⟨v,hv⟩
  have hm (i : I) : ∃ w, s.Above X i w ∧
      ∀ y, s.Above X i y → s.score i y ≤ s.score i w := by
    let S := univ.filter (s.Above X i)
    obtain ⟨w,hw,hf⟩ := exists_max_image S (s.score i)
      ⟨_,mem_filter.mpr ⟨mem_univ _,above_boundary hv hr i⟩⟩
    exact ⟨w,(mem_filter.mp hw).2,fun y hy => hf y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  choose f ha hf using hm
  have hd (i : I) := (ha i).dominant h (hf i)
  have ho (i : I) : s.owner (insert (f i) X) i = f i := by
    apply owner_eq (mem_insert_self ..)
    intro x hx
    rcases mem_insert.mp hx with he|hx
    · rw [he]
    exact ((ha i).at h hn).trans (s.score_le hx i)
  have he : (s.choices X).image f = s.extensions X := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact mem_extensions.mpr ⟨(ha i).fresh hi,hd i⟩
    intro hw
    obtain ⟨hw,h'⟩ := mem_extensions.mp hw
    obtain ⟨i,hi⟩ := h'.owns (mem_insert_self ..)
    have ha' := above_owner h' (by rw [card_insert_of_notMem hw,hc]) hi
    exact mem_image.mpr ⟨i,ha'.choice hw h' hn hi,
      s.inj i ((maximal h' hn (ha i)).antisymm (hf i w ha'))⟩
  have hin : Set.InjOn f ↑(s.choices X) := by
    intro i hi j _ hij
    apply (hd i).injective (insert_nonempty ..) (by rw [card_insert_of_notMem ((ha i).fresh hi),hc])
    rw [ho,hij,ho]
  have hh := two_removals (f := s.owner X) (S := univ) (by rw [h.image hn,card_univ,hc])
  rw [h.image hn] at hh
  rw [← he,card_image_of_injOn hin]
  exact hh

variable [DecidableEq I]

def exterior (s : Orders I W L) (i : I) := (univ.erase i).image s.d

omit [Fintype W] in
lemma exterior_mem : w ∈ s.exterior i ↔ ∃ j, j ≠ i ∧ s.d j = w := by
  simp [exterior]

omit [Fintype W] in
lemma exterior_dom (s : Orders I W L) (i : I) : s.Dominant (s.exterior i) := by
  intro w
  by_cases hr : s.RealPoint w
  · refine ⟨i,fun x hx => ?_⟩
    obtain ⟨j,hj,rfl⟩ := exterior_mem.mp hx
    exact (s.high i j hj.symm w hr).le
  unfold RealPoint at hr
  push Not at hr
  obtain ⟨j,rfl⟩ := hr
  exact ⟨j,fun x _ => s.low j x⟩

lemma one_extension (s : Orders I W L) (i : I) :
    (s.extensions (s.exterior i)).card = 1 := by
  obtain ⟨v,hv⟩ := s.point
  let A := univ.filter s.RealPoint
  obtain ⟨u,hu,hm⟩ := exists_max_image A (s.score i)
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have hr := (mem_filter.mp hu).2
  have ht {w : W} (hw : s.RealPoint w) (x : W) (hx : x ∈ s.exterior i) :
      s.score i w < s.score i x := by
    obtain ⟨j,hj,rfl⟩ := exterior_mem.mp hx
    exact s.high i j hj.symm w hw
  have hdom : s.Dominant (insert u (s.exterior i)) := by
    intro w
    by_cases hw : s.RealPoint w
    · refine ⟨i,fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact hm _ (mem_filter.mpr ⟨mem_univ _,hw⟩)
      exact (ht hw _ hx).le
    unfold RealPoint at hw
    push Not at hw
    obtain ⟨j,rfl⟩ := hw
    exact ⟨j,fun x _ => s.low j x⟩
  have hu' : u ∉ s.exterior i := by
    intro h
    exact (ht hr _ h).false
  refine card_eq_one.mpr ⟨u,?_⟩
  ext w
  rw [mem_singleton]
  refine ⟨fun hw => ?_,fun he => he.symm ▸ mem_extensions.mpr ⟨hu',hdom⟩⟩
  obtain ⟨hw,hd⟩ := mem_extensions.mp hw
  obtain ⟨j,hj⟩ := hd u
  have he : j = i := by
    by_contra hn
    have hm' := hj (s.d j) (mem_insert_of_mem (exterior_mem.mpr ⟨j,hn,rfl⟩))
    exact hr j (s.inj j ((s.low j _).antisymm hm'))
  subst j
  have hw' : s.RealPoint w := by
    rintro j rfl
    by_cases hn : j = i
    · subst j
      exact hr i (s.inj i ((s.low i _).antisymm (hj _ (mem_insert_self ..))))
    exact hw (exterior_mem.mpr ⟨j,hn,rfl⟩)
  exact s.inj i ((hm _ (mem_filter.mpr ⟨mem_univ _,hw'⟩)).antisymm (hj _ (mem_insert_self ..)))

end LogRank.Brouwer.Orders
end

-- LogRank.Brouwer.Faces
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}
variable [DecidableEq W] [DecidableEq I] [Fintype I] [Fintype W]
  {f : W → I}

def faces (s : Orders I W L) (f : W → I) (i : I) : Finset (Finset W) :=
  univ.filter fun X => s.Dominant X ∧ X.card+1 = Fintype.card I ∧ X.image f = univ.erase i

def cells (s : Orders I W L) (f : W → I) (i : I) : Finset (Finset W) :=
  univ.filter fun X => s.Dominant X ∧ X.card = Fintype.card I ∧ X.image f = univ.erase i

omit [DecidableEq W] in
@[simp] lemma mem_faces : X ∈ s.faces f i ↔
    s.Dominant X ∧ X.card+1 = Fintype.card I ∧ X.image f = univ.erase i :=
  by simp [faces]

omit [DecidableEq W] in
@[simp] lemma mem_cells : X ∈ s.cells f i ↔
    s.Dominant X ∧ X.card = Fintype.card I ∧ X.image f = univ.erase i :=
  by simp [cells]

lemma exterior_face (hc : ∀ i, f (s.d i) = i) (i : I) :
    s.exterior i ∈ s.faces f i := by
  refine mem_faces.mpr ⟨s.exterior_dom i,?_,?_⟩
  · rw [exterior,card_image_of_injective _ s.distinct,card_erase_add_one (mem_univ _),card_univ]
  rw [exterior,image_image,show f ∘ s.d = id from funext hc,image_id]

omit [Fintype W] in
lemma real_or_exterior (hc : ∀ i, f (s.d i) = i) (he : X.image f = univ.erase i)
    (hne : X ≠ s.exterior i) : ∃ v ∈ X, s.RealPoint v := by
  by_contra! h
  apply hne
  have hd (v : W) (hv : v ∈ X) : s.d (f v) = v := by
    have hh := h v hv
    unfold RealPoint at hh
    push Not at hh
    obtain ⟨j,rfl⟩ := hh
    rw [hc]
  rw [exterior,← he,image_image]
  exact (image_congr (g := id) (fun v hv => hd v hv)).trans image_id
    |>.symm

lemma odd_count (hc : ∀ i, f (s.d i) = i) (i : I) :
    ∑ X ∈ s.faces f i, (s.extensions X).card =
      ((s.faces f i).erase (s.exterior i)).card * 2 + 1 := by
  rw [← sum_erase_add _ _ (exterior_face hc i),one_extension]
  congr 1
  calc
    _ = ∑ _X ∈ (s.faces f i).erase (s.exterior i), (2:ℕ) := by
      apply sum_congr rfl
      intro X hX
      obtain ⟨hne,hh⟩ := mem_erase.mp hX
      obtain ⟨h,hc',he⟩ := mem_faces.mp hh
      obtain ⟨v,hv,hr⟩ := real_or_exterior hc he hne
      exact two_extensions h hc' hv hr
    _ = _ := by rw [sum_const]; rfl

lemma even_count (s : Orders I W L) (f : W → I) (i : I) :
    ∑ Y ∈ s.cells f i, (removals Y f (Y.image f)).card = (s.cells f i).card * 2 := by
  calc
    _ = ∑ _Y ∈ s.cells f i, (2:ℕ) := by
      apply sum_congr rfl
      intro Y hY
      obtain ⟨_,hh,he⟩ := mem_cells.mp hY
      apply two_removals
      rw [he,card_erase_add_one (mem_univ _),card_univ,hh]
    _ = _ := by rw [sum_const]; rfl

end LogRank.Brouwer.Orders
end

-- LogRank.Brouwer.Parity
noncomputable section
namespace LogRank.Brouwer.Orders
open Finset
open scoped Classical

variable {I W L : Type} [LinearOrder L] {s : Orders I W L}
  {X Y : Finset W} {v w : W} {i j : I}
variable [DecidableEq W] [DecidableEq I] [Fintype I] [Fintype W]
  {f : W → I}

theorem colored [Nonempty I] (hc : ∀ i, f (s.d i) = i) :
    ∃ X, s.Dominant X ∧ X.card = Fintype.card I ∧ X.image f = univ := by
  by_contra! hn
  obtain ⟨i⟩ := ‹Nonempty I›
  have hcard : ((s.faces f i).sigma (fun X => s.extensions X)).card =
      ((s.cells f i).sigma (fun Y => removals Y f (Y.image f))).card := by
    refine card_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩)
      (fun a _ => ⟨a.1.erase a.2,a.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨X,w⟩ h
      obtain ⟨hX,hw⟩ := mem_sigma.mp h
      obtain ⟨_,h₁,h₂⟩ := mem_faces.mp hX
      obtain ⟨ho,hD⟩ := mem_extensions.mp hw
      have hs : (insert w X).card = Fintype.card I := (card_insert_of_notMem ho).trans h₁
      have hi : (insert w X).image f = univ.erase i := by
        by_cases he : f w = i
        · exact (hn _ hD hs (by rw [image_insert,h₂,he,insert_erase (mem_univ _)] )).elim
        rw [image_insert,h₂,insert_eq_of_mem (mem_erase.mpr ⟨he,mem_univ _⟩)]
      exact mem_sigma.mpr ⟨mem_cells.mpr ⟨hD,hs,hi⟩,mem_removals.mpr
        ⟨mem_insert_self ..,by dsimp; rw [erase_insert ho,hi,h₂]⟩⟩
    · rintro ⟨Y,w⟩ h
      obtain ⟨hY,hw⟩ := mem_sigma.mp h
      obtain ⟨hD,h₁,h₂⟩ := mem_cells.mp hY
      obtain ⟨ho,he⟩ := mem_removals.mp hw
      exact mem_sigma.mpr ⟨mem_faces.mpr ⟨hD.mono (erase_subset ..),
        (card_erase_add_one ho).trans h₁,he.trans h₂⟩,
        mem_extensions.mpr ⟨notMem_erase _ _,by dsimp; rwa [insert_erase ho]⟩⟩
    · rintro ⟨X,w⟩ h
      have hw : w ∉ X := (mem_extensions.mp (mem_sigma.mp h).2).1
      dsimp
      rw [erase_insert hw]
    rintro ⟨Y,w⟩ h
    have hw : w ∈ Y := (mem_removals.mp (mem_sigma.mp h).2).1
    dsimp
    rw [insert_erase hw]
  rw [card_sigma,card_sigma,odd_count hc,even_count] at hcard
  omega

omit [DecidableEq W] [Fintype W] in
lemma real_in_colored (hc : ∀ i, f (s.d i) = i) (he : X.image f = univ)
    (hi : s.d i ∉ X) : ∃ w ∈ X, s.RealPoint w ∧ f w = i := by
  obtain ⟨w,hw,hf⟩ := mem_image.mp (show i ∈ X.image f by rw [he]; simp)
  refine ⟨w,hw,?_,hf⟩
  rintro j rfl
  rw [hc] at hf
  exact hi (hf ▸ hw)

lemma real_exists [Nonempty I] (hc : ∀ i, f (s.d i) = i) :
    ∃ X : Finset W, (∃ w ∈ X, s.RealPoint w) ∧
      ∀ w, s.RealPoint w → ∃ i, (∃ x ∈ X, s.RealPoint x ∧ f x = i) ∧
        ∀ x ∈ X, s.score i w ≤ s.score i x := by
  obtain ⟨X,hX,_,he⟩ := colored hc
  obtain ⟨i,hi⟩ := hX.missing
  obtain ⟨v,hv,hv',_⟩ := real_in_colored hc he hi
  refine ⟨X,⟨v,hv,hv'⟩,fun w hw => ?_⟩
  obtain ⟨j,hj⟩ := hX w
  exact ⟨j,real_in_colored hc he (fun hd => hw j (s.inj j ((s.low j _).antisymm (hj _ hd)))),hj⟩

end LogRank.Brouwer.Orders
end

-- LogRank.Brouwer.Grid
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical

variable {T I : Type} [Fintype T] [Fintype I]

def simplex (I : Type) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma unit_le (x : simplex I) (i : I) : x.val i ≤ 1 :=
  (single_le_sum (s := univ) (f := x.val) (fun j _ => x.property.1 j)
    (mem_univ i)).trans_eq x.property.2

lemma simplex_compact (I : Type) [Fintype I] : IsCompact (simplex I) := by
  apply (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset
  · have h : IsClosed {x : I → ℝ | ∀ i, 0 ≤ x i} := isClosed_Ici
    exact h.inter (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i))
      continuous_const)
  exact fun x hx => ⟨hx.1,unit_le ⟨x,hx⟩⟩

instance [Nonempty I] : Nonempty (simplex I) :=
  ⟨⟨fun i => if i = Classical.arbitrary I then 1 else 0,by
    constructor
    · intro i
      dsimp
      split <;> norm_num
    simp⟩⟩

instance : CompactSpace (simplex I) := isCompact_iff_compactSpace.mp (simplex_compact I)

def level (p : T → simplex I) (i : I) : T ⊕ I → ℝ
  | .inl t => (p t).val i
  | .inr j => if i = j then -1 else 2

def grid [Nonempty T] (p : T → simplex I) :
    Orders I (T ⊕ I) (ℝ ×ₗ Fin (Fintype.card (T ⊕ I))) where
  score i w := toLex (level p i w,Fintype.equivFin _ w)
  inj _ := fun _ _ h => (Fintype.equivFin _).injective
    (congrArg (fun w => (ofLex w).2) h)
  d := Sum.inr
  distinct := Sum.inr_injective
  low i w := by
    cases w with
    | inl t =>
      apply le_of_lt
      apply Prod.Lex.lt_iff.mpr
      left
      simpa [level] using (show -1 < (p t).val i by
        exact lt_of_lt_of_le (by norm_num) ((p t).property.1 i))
    | inr j =>
      by_cases h : i = j
      · subst j; exact le_rfl
      apply le_of_lt
      apply Prod.Lex.lt_iff.mpr
      left
      norm_num [level,h]
  high i j h w hw := by
    cases w with
    | inl t =>
      apply Prod.Lex.lt_iff.mpr
      left
      simpa [level,h] using (show (p t).val i < 2 from
        (unit_le (p t) i).trans_lt (by norm_num))
    | inr a => exact (hw a rfl).elim
  point := ⟨Sum.inl (Classical.arbitrary T),fun _ => by simp⟩

theorem grid_cell [Nonempty I] [Nonempty T] (p : T → simplex I) (c : T → I) :
    ∃ S : Finset T, S.Nonempty ∧
      ∀ t, ∃ a ∈ S, ∀ z ∈ S, (p t).val (c a) ≤ (p z).val (c a) := by
  let f : T ⊕ I → I := Sum.elim c id
  obtain ⟨X,⟨v,hv,hr⟩,hh⟩ := Orders.real_exists (s := grid p) (f := f) (fun _ => rfl)
  let S := univ.filter fun t : T => Sum.inl t ∈ X
  refine ⟨S,?_,fun t => ?_⟩
  · cases v with
    | inl v => exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    | inr i => exact (hr i rfl).elim
  obtain ⟨i,⟨x,hx,hx',rfl⟩,hi⟩ := hh (Sum.inl t) (fun _ => by simp [grid])
  cases x with
  | inr i => exact (hx' i rfl).elim
  | inl a =>
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩,fun z hz =>
      Prod.Lex.monotone_fst _ _ (hi (Sum.inl z) (mem_filter.mp hz).2)⟩

end LogRank.Brouwer
end

-- LogRank.Brouwer.Mesh
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical

theorem net {E : Type} [MetricSpace E] [CompactSpace E] [Nonempty E]
    {δ : ℝ} (hd : 0 < δ) :
    ∃ T : Finset E, T.Nonempty ∧ ∀ x : E, ∃ y : ↥T, dist x y.val < δ := by
  obtain ⟨s,_,hs,h⟩ := (isCompact_univ (X := E)).finite_cover_balls hd
  have h' (x : E) : ∃ y : ↥hs.toFinset, dist x y.val < δ := by
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (h (Set.mem_univ x))
    obtain ⟨hy,he⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y,hs.mem_toFinset.mpr hy⟩,he⟩
  obtain ⟨y,_⟩ := h' (Classical.arbitrary E)
  exact ⟨_,⟨y.val,y.property⟩,h'⟩

variable {I T : Type} [Fintype I] [Nonempty I] [Fintype T] [Nonempty T]

lemma small_cell {δ : ℝ} (hd : 0 < δ) (p : T → simplex I) (c : T → I)
    (hn : ∀ x : simplex I, ∃ t, dist x (p t) < δ) :
    ∃ S : Finset T, S.Nonempty ∧ ∃ m : I → ℝ,
      (∀ i, 0 ≤ m i) ∧ (∀ i, 0 < m i → ∃ a ∈ S, c a = i) ∧
      ∀ a ∈ S, ∀ i, m i ≤ (p a).val i ∧
        (p a).val i ≤ m i + Fintype.card I * δ := by
  obtain ⟨S,hS,h⟩ := grid_cell p c
  let m (i : I) := if i ∈ S.image c then S.inf' hS fun t => (p t).val i else 0
  have hm (i : I) : 0 ≤ m i := by
    unfold m
    split
    · exact le_inf' _ _ fun t _ => (p t).property.1 i
    exact le_rfl
  have low (a : T) (ha : a ∈ S) (i : I) : m i ≤ (p a).val i := by
    unfold m
    split
    · exact inf'_le _ ha
    exact (p a).property.1 i
  have hI : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hs : 1 - ∑ i, m i ≤ Fintype.card I * δ := by
    by_contra! he
    let t := (1 - ∑ i, m i) / Fintype.card I
    have ht : δ < t := (lt_div_iff₀ hI).mpr (by rwa [mul_comm])
    have hp : (fun i => m i+t) ∈ simplex I := by
      refine ⟨fun i => add_nonneg (hm i) (hd.trans ht).le,?_⟩
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      unfold t
      rw [mul_div_cancel₀ _ hI.ne']
      ring
    let x : simplex I := ⟨_,hp⟩
    obtain ⟨z,hz⟩ := hn x
    obtain ⟨a,ha,hu⟩ := h z
    have hh : (p z).val (c a) ≤ m (c a) := by
      unfold m
      rw [ite_eq_left (mem_image_of_mem c ha)]
      exact le_inf' _ _ hu
    have hh' := (dist_le_pi_dist x.val (p z).val (c a)).trans_lt hz
    rw [Real.dist_eq,abs_lt] at hh'
    have hh'' : m (c a) + t - (p z).val (c a) < δ := hh'.2
    linarith
  refine ⟨S,hS,m,hm,?_,fun a ha i => ⟨low a ha i,?_⟩⟩
  · intro i hi
    by_contra he
    have hm' : i ∉ S.image c := fun h => he (mem_image.mp h)
    simp only [m,ite_eq_right hm',lt_self_iff_false] at hi
  have hu := single_le_sum (s := univ) (f := fun j => (p a).val j - m j)
    (fun j _ => sub_nonneg.mpr (low a ha j)) (mem_univ i)
  rw [sum_sub_distrib,(p a).property.2] at hu
  linarith

end LogRank.Brouwer
end

-- LogRank.Brouwer.Simplex
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical

lemma compact_zero {E : Type} [TopologicalSpace E] [Nonempty E] [CompactSpace E]
    (g : E → ℝ) (hg : Continuous g) (h : ∀ ε : ℝ, 0 < ε → ∃ x, g x ≤ ε) :
    ∃ x, g x ≤ 0 := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  refine ⟨x,le_of_forall_pos_le_add fun ε he => ?_⟩
  obtain ⟨y,hy⟩ := h ε he
  rw [zero_add]
  exact (hx (Set.mem_univ y)).trans hy

variable {I : Type} [Fintype I] [Nonempty I]

lemma label (x y : simplex I) : ∃ i, x.val i ≤ y.val i := by
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => h i)
  rw [x.property.2,y.property.2] at hh
  exact hh.false

theorem coordinate_approx (f : simplex I → simplex I) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ x, ∀ i, x.val i ≤ (f x).val i + ε := by
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (half_pos he)
  let δ := min (η/2) (ε/2)
  have hd : 0 < δ := lt_min (half_pos hη) (half_pos he)
  have hη' : δ < η := lt_of_le_of_lt (min_le_left ..) (half_lt_self hη)
  have he' : δ ≤ ε/2 := min_le_right ..
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  obtain ⟨T,hT,ht⟩ := net (E := simplex I) (div_pos hd hn)
  have : Nonempty ↥T := nonempty_coe_sort.mpr hT
  choose c hc using fun a : ↥T => label a.val (f a.val)
  obtain ⟨S,⟨a,ha⟩,m,hm,hh,hs⟩ := small_cell (div_pos hd hn) (fun t : ↥T => t.val) c ht
  rw [mul_div_cancel₀ _ hn.ne'] at hs
  refine ⟨a.val,fun i => ?_⟩
  obtain ⟨h₁,h₂⟩ := hs a ha i
  by_cases hi : 0 < m i
  · obtain ⟨b,hb,hc'⟩ := hh i hi
    have hclose : dist b.val a.val ≤ δ := by
      rw [Subtype.dist_eq,dist_pi_le_iff hd.le]
      intro j
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hs a ha j,hs b hb j]
    have hb' := h (hclose.trans_lt hη')
    have hc'' := hc b
    rw [hc'] at hc''
    have hu := (dist_le_pi_dist (f b.val).val (f a.val).val i).trans_lt hb'
    rw [Real.dist_eq,abs_lt] at hu
    linarith [hs b hb i]
  linarith [(f a.val).property.1 i]

theorem simplex_fixed (f : simplex I → simplex I) (hf : Continuous f) :
    ∃ x, f x = x := by
  let g (x : simplex I) (i : I) := max 0 (x.val i - (f x).val i)
  have hg : Continuous (fun x => ∑ i, g x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.max (((continuous_apply i).comp continuous_subtype_val).sub
      ((continuous_apply i).comp (continuous_subtype_val.comp hf)))
  have hx (ε : ℝ) (he : 0 < ε) : ∃ x, ∑ i, g x i ≤ ε := by
    have hI : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hp := div_pos he hI
    obtain ⟨x,hx⟩ := coordinate_approx f hf hp
    refine ⟨x,(sum_le_sum (s := univ) (fun i _ => show g x i ≤ ε / Fintype.card I from
      max_le hp.le (by linarith [hx i]))).trans_eq ?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hI.ne']
  obtain ⟨x,h⟩ := compact_zero _ hg hx
  have hl (i : I) (_ : i ∈ univ) : x.val i ≤ (f x).val i := by
    apply sub_nonpos.mp
    exact (le_max_right _ _).trans ((single_le_sum (f := g x) (s := univ)
      (fun _ _ => le_max_left _ _) (mem_univ i)).trans h)
  have heq := (sum_eq_sum_iff_of_le hl).mp (x.property.2.trans (f x).property.2.symm)
  exact ⟨x,Subtype.ext (funext fun i => (heq i (mem_univ i)).symm)⟩

end LogRank.Brouwer
end

-- LogRank.Brouwer.Main
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
  [Fintype I]

omit [NormedSpace ℝ E] in

theorem weights {ε : ℝ} (p : I → K) (hp : ∀ x : K, ∃ i, dist x (p i) < ε) :
    ∃ w : K → simplex I, Continuous w ∧
      ∀ x i, ε ≤ dist x (p i) → (w x).val i = 0 := by
  let a (x : K) (i : I) := max 0 (ε - dist x (p i))
  let b (x : K) := ∑ i, a x i
  have ha (x i) : 0 ≤ a x i := le_max_left _ _
  have hb (x) : 0 < b x := by
    obtain ⟨i,hi⟩ := hp x
    exact (lt_of_lt_of_le (sub_pos.mpr hi) (le_max_right _ _)).trans_le
      (single_le_sum (s := univ) (f := a x) (fun j _ => ha x j) (mem_univ i))
  have hac (i : I) : Continuous (fun x => a x i) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hbc : Continuous b := continuous_finsetSum _ fun i _ => hac i
  have hmem (x : K) : (fun i => a x i / b x) ∈ simplex I := by
    refine ⟨fun i => div_nonneg (ha x i) (hb x).le,?_⟩
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (hb x).ne'
  refine ⟨fun x => ⟨_,hmem x⟩,Continuous.subtype_mk (continuous_pi fun i =>
    (hac i).div hbc fun x => (hb x).ne') _,?_⟩
  intro x i he
  change a x i / b x = 0
  rw [show a x i = 0 from max_eq_left (sub_nonpos.mpr he),zero_div]

theorem approximate [Nonempty I] (hc : Convex ℝ K) (f : K → K) (hf : Continuous f)
    {ε : ℝ} (p : I → K) (hp : ∀ x : K, ∃ i, dist x (p i) < ε) :
    ∃ x, dist (f x) x ≤ ε := by
  obtain ⟨w,hw,hzero⟩ := weights p hp
  let b : simplex I → K := fun u => ⟨∑ i, u.val i • (p i).val,
    hc.sum_mem (fun i _ => u.property.1 i) u.property.2 (fun i _ => (p i).property)⟩
  have hb : Continuous b := Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _
  obtain ⟨u,hu⟩ := simplex_fixed (fun u => w (f (b u))) (hw.comp (hf.comp hb))
  let y := f (b u)
  refine ⟨b u,?_⟩
  change dist y (b u) ≤ ε
  have hh (i : I) : ‖u.val i • (y.val - (p i).val)‖ ≤ u.val i * ε := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (u.property.1 i),← dist_eq_norm]
    by_cases hi : dist y (p i) < ε
    · exact mul_le_mul_of_nonneg_left hi.le (u.property.1 i)
    have hz : u.val i = 0 := by rw [← hu]; exact hzero y i (le_of_not_gt hi)
    rw [hz,zero_mul,zero_mul]
  have he : y.val - (b u).val = ∑ i, u.val i • (y.val - (p i).val) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,u.property.2,one_smul,b]
  rw [Subtype.dist_eq,dist_eq_norm,he]
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => hh i).trans_eq ?_)
  rw [← sum_mul,u.property.2,one_mul]

theorem fixed_point (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x, f x = x := by
  have : Nonempty K := hn.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h (ε : ℝ) (he : 0 < ε) : ∃ x, dist (f x) x ≤ ε := by
    obtain ⟨T,hT,ht⟩ := net (E := K) he
    have : Nonempty ↥T := nonempty_coe_sort.mpr hT
    exact approximate hc f hf (fun i : ↥T => i.val) ht
  obtain ⟨x,hx⟩ := compact_zero _ (hf.dist continuous_id) h
  exact ⟨x,dist_eq_zero.mp (hx.antisymm dist_nonneg)⟩

theorem fixed_point_on (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (f : E → E) (hf : ContinuousOn f K) (hm : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨x,hx⟩ := fixed_point hK hc hn _ (hf.mapsToRestrict hm)
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

end LogRank.Brouwer
end

-- LogRank.ScaleAlgebra.Ball
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]

def coneBall (I : Type) [Fintype I] : Set (Mat I) :=
  {X | X.PosSemidef ∧ fnorm X ≤ 1}

lemma coneBall_nonempty : (coneBall I).Nonempty := by
  refine ⟨0,PosSemidef.zero,?_⟩
  simp [fnorm,hs2]

open scoped Matrix.Norms.Frobenius

lemma fnorm_eq_norm (M : Matrix I J ℝ) : fnorm M = ‖M‖ := by
  simp only [fnorm,hs2,Matrix.frobenius_norm_def,Real.rpow_two,Real.norm_eq_abs,
    sq_abs,Real.sqrt_eq_rpow]

lemma fnorm_zero {M : Matrix I J ℝ} : fnorm M = 0 ↔ M = 0 := by
  rw [fnorm_eq_norm,norm_eq_zero]

lemma fnorm_pos {M : Matrix I J ℝ} : 0 < fnorm M ↔ M ≠ 0 := by
  rw [fnorm_eq_norm,norm_pos_iff]

lemma fnorm_continuous : Continuous (fun X : Matrix I J ℝ => fnorm X) := by
  simp only [fnorm_eq_norm]
  exact continuous_norm

lemma coneBall_compact : IsCompact (coneBall I) := by
  have hc : IsClosed {X : Mat I | X.PosSemidef} := isClosed_setOfPred_posSemidef
  have he : coneBall I = Metric.closedBall 0 1 ∩ {X : Mat I | X.PosSemidef} := by
    ext X
    simp [coneBall,Metric.mem_closedBall,fnorm_eq_norm,and_comm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right hc

lemma coneBall_convex : Convex ℝ (coneBall I) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb), (fnorm_add _ _).trans ?_⟩
  rw [fnorm_scale,fnorm_scale,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha hX.2)
    (mul_le_of_le_one_right hb hY.2)).trans_eq hab

lemma fnorm_ip_self (M : Matrix I J ℝ) : ip M M = fnorm M ^ 2 := by
  rw [ip_self,fnorm_sq]

lemma ip_smul (r : ℝ) (M N : Matrix I J ℝ) : ip (r • M) N = r * ip M N := by
  rw [ip,ip,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]

lemma ip_smul_right (r : ℝ) (M N : Matrix I J ℝ) : ip M (r • N) = r * ip M N := by
  rw [ip_comm,ip_smul,ip_comm]

lemma ip_zero (M : Matrix I J ℝ) : ip (0 : Matrix I J ℝ) M = 0 := by simp [ip]

lemma ip_zero_right (M : Matrix I J ℝ) : ip M 0 = 0 := by rw [ip_comm,ip_zero]

lemma ip_nonneg {X Y : Mat I} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ ip X Y := by
  rw [ip,symm_of_psd hx]
  exact psd_pair hx hy

lemma cone_extreme {Z X : Mat I} (hz : Z.PosSemidef) (hx : X ∈ coneBall I)
    (hm : ∀ U ∈ coneBall I, ip U Z ≤ ip X Z) :
    Z = ip X Z • X := by
  by_cases h : Z = 0
  · rw [h,ip_zero_right,zero_smul]
  have hf := fnorm_pos.mpr h
  have hu : (fnorm Z)⁻¹ • Z ∈ coneBall I := by
    refine ⟨hz.smul (by positivity),?_⟩
    rw [fnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hf.ne']
  have he : fnorm Z ≤ ip X Z := by
    have ht := hm _ hu
    rw [ip_smul,fnorm_ip_self,sq,inv_mul_cancel_left₀ hf.ne'] at ht
    exact ht
  have hi : ip X Z = fnorm Z := le_antisymm ((le_abs_self _).trans
    ((ip_bound _ _).trans (mul_le_of_le_one_left hf.le hx.2))) he
  apply sub_eq_zero.mp
  apply fnorm_zero.mp
  have hb : fnorm X ^ 2 ≤ 1 := by
    nlinarith [hx.2,fnorm_nn X]
  have hh := fnorm_nn (Z - ip X Z • X)
  suffices fnorm (Z - ip X Z • X)^2 ≤ 0 by nlinarith
  rw [← fnorm_ip_self,ip_sub,ip_sub_right,ip_sub_right,ip_smul,ip_smul_right,
    ip_smul,ip_smul_right,ip_comm Z X,fnorm_ip_self,fnorm_ip_self,hi]
  nlinarith [mul_le_of_le_one_right (sq_nonneg (fnorm Z)) hb]

lemma ip_pos {X E : Mat I} (hx : X.PosSemidef) (h : X ≠ 0) (he : E.PosDef) :
    0 < ip X E := by
  let R := root hx
  have hr : R * Rᵀ = X := by rw [show Rᵀ = R from root_symm _,root_mul]
  have ht : ip X E = (Rᵀ * E * R).trace := by
    rw [ip,symm_of_psd hx,trace_mul_comm (Rᵀ * E),← Matrix.mul_assoc,hr]
  have hz : ∃ i, R.col i ≠ 0 := by
    by_contra! hh
    have h0 : R = 0 := Matrix.ext_col fun i => hh i
    exact h (by rw [← hr,h0,Matrix.zero_mul])
  obtain ⟨i,hi⟩ := hz
  rw [ht,trace]
  simp only [diag_apply,gram_entry]
  refine sum_pos' (fun k _ => quad_nonneg he.posSemidef _) ⟨i,mem_univ _,?_⟩
  simpa only [star_trivial,quad] using he.dotProduct_mulVec_pos hi

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Pair
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma kron_psd {A : Mat I} {B : Mat J} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  have h := gram_psd (root ha ⊗ₖ root hb)
  rwa [kron_trans,← mul_kronecker_mul,root_gram,root_gram] at h

lemma kron_pd {A : Mat I} {B : Mat J} (ha : A.PosDef) (hb : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  refine (kron_psd ha.posSemidef hb.posSemidef).posDef_iff_isUnit.mpr ?_
  refine isUnit_iff_exists_inv.mpr ⟨A⁻¹ ⊗ₖ B⁻¹,?_⟩
  rw [← mul_kronecker_mul,right_inv ha,right_inv hb,one_kronecker_one]

lemma kron_dom {A C : Mat I} {B D : Mat J} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (hd : D.PosSemidef)
    (he : Dom A C) (hf : Dom B D) : Dom (A ⊗ₖ B) (C ⊗ₖ D) := by
  apply Dom.of_psd
  have h := (kron_psd (he.psd (symm_of_psd ha) (symm_of_psd hc)) hd).add
    (kron_psd ha (hf.psd (symm_of_psd hb) (symm_of_psd hd)))
  convert h using 1
  ext i j
  simp only [kron_entry,Matrix.sub_apply,Matrix.add_apply]
  ring

def turn (R : Mat (I × J)) : Mat (J × I) := R.submatrix Prod.swap Prod.swap

omit [Fintype I] [Fintype J] in
lemma turn_turn (R : Mat (I × J)) : turn (turn R) = R := rfl

omit [Fintype I] [Fintype J] in
lemma turn_psd {R : Mat (I × J)} (h : R.PosSemidef) : (turn R).PosSemidef := h.submatrix _

def probe (R : Mat (I × J)) (X : Mat I) (Y : Mat J) : ℝ := ip R (X ⊗ₖ Y)

lemma probe_nonneg {R : Mat (I × J)} (hr : R.PosSemidef)
    {X : Mat I} {Y : Mat J} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ probe R X Y := ip_nonneg hr (kron_psd hx hy)

lemma probe_comm (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = probe (turn R) Y X := by
  simp only [probe,ip_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q => ?_
  simp only [kron_entry,turn,Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_swap]
  rw [mul_comm (X _ _)]
  rfl

lemma probe_val (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = ∑ i, ∑ j, ∑ k, ∑ l, R (i,k) (j,l) * (X i j * Y k l) := by
  simp only [probe,ip_sum,Fintype.sum_prod_type,kron_entry]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

def response (R : Mat (I × J)) (Y : Mat J) : Mat I :=
  Matrix.of fun i j => ∑ k, ∑ l, R (i,k) (j,l) * Y k l

lemma probe_response (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = ip X (response R Y) := by
  simp only [probe_val,ip_sum,response,of_apply,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  ring

lemma probe_response_right (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe R X Y = ip Y (response (turn R) X) := by
  rw [probe_comm,probe_response]

lemma response_psd {R : Mat (I × J)} (hr : R.PosSemidef)
    {Y : Mat J} (hy : Y.PosSemidef) : (response R Y).PosSemidef := by
  apply psd_of_quad
  · ext i j
    simp only [response,transpose_apply,of_apply]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← Matrix.transpose_apply R,← Matrix.transpose_apply Y,
      symm_of_psd hr,symm_of_psd hy]
  · intro v
    have h := probe_nonneg hr (posSemidef_projector v) hy
    rwa [probe_response,ip,symm_of_psd (posSemidef_projector v),
      trace_mul_comm,← quad_trace] at h

omit [Fintype I] in
lemma response_one [DecidableEq J] (R : Mat (I × J)) :
    response R 1 = ptr (turn R) := by
  ext i j
  simp [response,Matrix.one_apply,ptr,turn]

lemma probe_one [DecidableEq J] (R : Mat (I × J)) (X : Mat I) :
    probe R X 1 = ip X (ptr (turn R)) := by rw [probe_response,response_one]

lemma probe_one_left [DecidableEq I] (R : Mat (I × J)) (Y : Mat J) :
    probe R 1 Y = ip Y (ptr R) := by rw [probe_comm,probe_one,turn_turn]

lemma probe_smul (R : Mat (I × J)) (X : Mat I) (Y : Mat J) (a b : ℝ) :
    probe R (a • X) (b • Y) = a * (b * probe R X Y) := by
  rw [probe,smul_kronecker,kronecker_smul,ip_smul_right,ip_smul_right,probe]

lemma probe_continuous (R : Mat (I × J)) :
    Continuous (fun p : Mat I × Mat J => probe R p.1 p.2) := by
  simp only [probe_val]
  fun_prop

lemma probe_compress (R : Mat (I × J)) (P : Matrix K I ℝ) (Q : Matrix L J ℝ)
    (X : Mat K) (Y : Mat L) :
    probe ((P ⊗ₖ Q) * R * (P ⊗ₖ Q)ᵀ) X Y =
      probe R (Pᵀ * X * P) (Qᵀ * Y * Q) := by
  rw [probe,probe,ip,ip,transpose_mul,transpose_transpose,transpose_mul,
    mul_kronecker_mul,mul_kronecker_mul,← kron_trans]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (P ⊗ₖ Q)]
  simp only [Matrix.mul_assoc]

lemma probe_mono {R : Mat (I × J)} {A C : Mat I} {B D : Mat J} (hr : R.PosSemidef)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (hd : D.PosSemidef)
    (he : Dom A C) (hf : Dom B D) : probe R A B ≤ probe R C D := by
  rw [probe,probe,ip_comm,ip_comm R,ip,ip,symm_of_psd (kron_psd ha hb),
    symm_of_psd (kron_psd hc hd)]
  exact (kron_dom ha hb hc hd he hf).pair hr

end LogRank.ScaleAlgebra
end

-- LogRank.TangentAlgebra.Tensor
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {A : Matrix I J ℝ} {a : ℝ}

lemma op_fnorm_left (h : Op A a) (B : Matrix J K ℝ) :
    fnorm (A * B) ≤ a * fnorm B := by
  rw [fnorm_iff (mul_nonneg h.nn (fnorm_nn _)),mul_pow,fnorm_sq]
  exact h.hs_left _

lemma op_fnorm_right (h : Op A a) (B : Matrix K I ℝ) :
    fnorm (B * A) ≤ a * fnorm B := by
  rw [fnorm_iff (mul_nonneg h.nn (fnorm_nn _)),mul_pow,fnorm_sq]
  exact h.hs_right _

lemma op_normalize (h : Op A a) (ha : 0 < a) : Small (a⁻¹ • A) := by
  have ht := h.scale (inv_pos.mpr ha).le
  rw [inv_mul_cancel₀ ha.ne'] at ht
  exact ht.small

lemma op_nuclear_left (h : Op A a) (ha : 0 < a) (B : Matrix J K ℝ) :
    nuclear (A*B) ≤ a * nuclear B := by
  have h' := contract_left B (op_normalize h ha)
  rw [Matrix.smul_mul,ScaleNuclear.scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at h'
  exact h'

lemma op_nuclear_right (h : Op A a) (ha : 0 < a) (B : Matrix K I ℝ) :
    nuclear (B*A) ≤ a * nuclear B := by
  have h' := contract_right B (op_normalize h ha)
  rw [Matrix.mul_smul,ScaleNuclear.scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at h'
  exact h'

lemma op_dual (h : Op A a) (ha : 0 < a) (B : Matrix I J ℝ) :
    ip A B ≤ a * nuclear B := by
  have h' := (le_abs_self _).trans (ScaleNuclear.dual B (op_normalize h ha))
  rw [ip_comm,ip_scale,inv_mul_le_iff₀ ha] at h'
  exact h'

lemma nuclear_kron (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    nuclear (A ⊗ₖ B) ≤ nuclear A * nuclear B := by
  let R := root (cogram_psd A)
  let S := root (cogram_psd B)
  obtain ⟨ha,hu⟩ := factor (show Dom (A*Aᵀ) (R*Rᵀ) by
    rw [show Rᵀ = R from root_symm _,show R*R = _ from root_mul (cogram_psd A)]
    exact Dom.refl _)
  obtain ⟨hb,hv⟩ := factor (show Dom (B*Bᵀ) (S*Sᵀ) by
    rw [show Sᵀ = S from root_symm _,show S*S = _ from root_mul (cogram_psd B)]
    exact Dom.refl _)
  have h := contract_right (R ⊗ₖ S) (small_kron hu hv)
  rwa [← mul_kronecker_mul,ha,hb,psd_eq (kron_psd (root_psd _) (root_psd _)),
    trace_kronecker] at h

lemma split_factor {A : Matrix I L ℝ} {B : Matrix J L ℝ} {C : Matrix K L ℝ}
    (h : Dom (Aᵀ * A) (Bᵀ*B + Cᵀ*C)) :
    ∃ U : Matrix I J ℝ, ∃ V : Matrix I K ℝ, Small U ∧ Small V ∧ A = U*B + V*C := by
  let D : Matrix (J ⊕ K) L ℝ := Matrix.of (Sum.elim B C)
  have hd : Dᵀ * D = Bᵀ*B + Cᵀ*C := by
    ext i j
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply]
    rfl
  obtain ⟨he,ho⟩ := factor (show Dom (Aᵀ * Aᵀᵀ) (Dᵀ * Dᵀᵀ) by
    rwa [transpose_transpose,transpose_transpose,hd])
  let Q := (back Dᵀ * Aᵀ)ᵀ
  have hq : Small Q := ho.transpose
  let U := Q * push (Sum.inl : J → J ⊕ K)
  let V := Q * push (Sum.inr : K → J ⊕ K)
  refine ⟨U,V,hq.comp (push_small Sum.inl_injective),hq.comp (push_small Sum.inr_injective),?_⟩
  have ht : A = Q * D := by
    have ht := congrArg Matrix.transpose he.symm
    rw [transpose_mul,transpose_transpose,transpose_transpose] at ht
    exact ht
  rw [ht]
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.mul_apply,Matrix.mul_apply]
  simp only [U,V,mul_push_apply]
  rfl

lemma approximate_factor {A : Matrix I L ℝ} {B : Matrix J L ℝ} {C : Matrix K L ℝ}
    (ha : 0 ≤ a) (h : Dom (Aᵀ * A) ((a • B)ᵀ * (a • B) + Cᵀ*C)) :
    ∃ T : Matrix I J ℝ, Op T a ∧ fnorm (A - T*B) ≤ fnorm C := by
  obtain ⟨U,V,hu,hv,he⟩ := split_factor h
  refine ⟨a • U,by simpa using (Op.of_small hu).scale ha,?_⟩
  rw [he,Matrix.mul_smul,Matrix.smul_mul,add_sub_cancel_left]
  exact fnorm_small_left hv _

variable {V Y : Type} [Fintype V] [Fintype Y] [DecidableEq V] {μ : Law Y}
  {s : Y → V → ℝ} {M η : ℝ}

lemma thetaRoot_transpose (μ : Law Y) (s : Y → V → ℝ) :
    (thetaRoot μ s)ᵀ = thetaRoot μ s := root_symm _

lemma thetaRoot_gram (μ : Law Y) (s : Y → V → ℝ) :
    (thetaRoot μ s)ᵀ * thetaRoot μ s = second μ s := root_gram _

theorem Relative.whiten (h : Relative μ s M η) :
    ∃ R : Matrix Y (V × V) ℝ, Op R (√M) ∧
      fnorm (doubleSample μ s - R * (thetaRoot μ s ⊗ₖ thetaRoot μ s)) ≤ η := by
  obtain ⟨Δ,hΔ,ht,hd⟩ := h.comparison
  obtain ⟨R,ho,he⟩ := approximate_factor (B := thetaRoot μ s ⊗ₖ thetaRoot μ s)
    (A := doubleSample μ s) (C := root hΔ) (sqrt_nonneg M) (by
      rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        mul_self_sqrt (zero_le_one.trans h.hM),kron_trans,← mul_kronecker_mul,
        thetaRoot_gram,root_gram]
      exact hd)
  refine ⟨R,ho,he.trans ?_⟩
  rwa [fnorm_iff h.hη,hs2_tr,root_gram]

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Stack
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X U V W : Type} [Fintype X]

lemma matMean_apply (ν : Law X) (f : X → Matrix U V ℝ) (i j) :
    matMean ν f i j = ν.E (fun x => f x i j) := by
  simp only [matMean,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Law.E]

lemma matMean_congr {ν : Law X} {f g : X → Matrix U V ℝ}
    (h : ∀ x, 0 < ν x → f x = g x) : matMean ν f = matMean ν g := by
  ext i j
  rw [matMean_apply,matMean_apply]
  exact ν.E_congr fun x hx => by rw [h _ hx]

lemma matMean_add (ν : Law X) (f g : X → Matrix U V ℝ) :
    matMean ν (fun x => f x + g x) = matMean ν f + matMean ν g := by
  simp only [matMean,smul_add,sum_add_distrib]

lemma matMean_sub (ν : Law X) (f g : X → Matrix U V ℝ) :
    matMean ν (fun x => f x - g x) = matMean ν f - matMean ν g := by
  simp only [matMean,smul_sub,sum_sub_distrib]

@[simp] lemma matMean_const (ν : Law X) (A : Matrix U V ℝ) :
    matMean ν (fun _ => A) = A := by rw [matMean,← sum_smul,ν.total,one_smul]

@[simp] lemma matMean_center (ν : Law X) (f : X → Matrix U V ℝ) :
    matMean ν (center ν f) = 0 := by
  unfold center
  rw [matMean_sub,matMean_const,sub_self]

lemma matMean_transpose (ν : Law X) (f : X → Matrix U V ℝ) :
    matMean ν (fun x => (f x)ᵀ) = (matMean ν f)ᵀ := by
  ext i j
  rw [matMean_apply,transpose_apply,matMean_apply]
  rfl

lemma matMean_mul [Fintype V] (ν : Law X) (f : X → Matrix U V ℝ) (A : Matrix V W ℝ) :
    matMean ν (fun x => f x * A) = matMean ν f * A := by
  simp only [matMean,Matrix.sum_mul,Matrix.smul_mul]

lemma mul_matMean [Fintype V] (ν : Law X) (A : Matrix U V ℝ) (f : X → Matrix V W ℝ) :
    matMean ν (fun x => A * f x) = A * matMean ν f := by
  simp only [matMean,Matrix.mul_sum,Matrix.mul_smul]

lemma center_mul [Fintype V] (ν : Law X) (f : X → Matrix U V ℝ) (A : Matrix V W ℝ) :
    center ν (fun x => f x * A) = fun x => center ν f x * A := by
  funext x
  simp only [center,matMean_mul,Matrix.sub_mul]

lemma weightedStack_apply (ν : Law X) (f : X → Matrix U V ℝ) (x i j) :
    weightedStack ν f (x,i) j = √(ν x) * f x i j := rfl

lemma weightedStack_congr {ν : Law X} {f g : X → Matrix U V ℝ}
    (h : ∀ x, 0 < ν x → f x = g x) : weightedStack ν f = weightedStack ν g := by
  ext ⟨x,i⟩ j
  rcases (ν.nn x).eq_or_lt with hn|hn
  · simp [weightedStack,← hn]
  rw [weightedStack_apply,weightedStack_apply,h x hn]

lemma weightedStack_add (ν : Law X) (f g : X → Matrix U V ℝ) :
    weightedStack ν (fun x => f x + g x) = weightedStack ν f + weightedStack ν g := by
  ext ⟨x,i⟩ j
  simp only [weightedStack_apply,Matrix.add_apply,mul_add]

lemma weightedStack_sub (ν : Law X) (f g : X → Matrix U V ℝ) :
    weightedStack ν (fun x => f x - g x) = weightedStack ν f - weightedStack ν g := by
  ext ⟨x,i⟩ j
  simp only [weightedStack_apply,Matrix.sub_apply,mul_sub]

lemma weightedStack_mul [Fintype V] (ν : Law X) (f : X → Matrix U V ℝ) (A : Matrix V W ℝ) :
    weightedStack ν (fun x => f x * A) = weightedStack ν f * A := by
  ext ⟨x,i⟩ j
  simp only [weightedStack_apply,Matrix.mul_apply,mul_sum,mul_assoc]

lemma weightedStack_gram [Fintype U] (ν : Law X) (f : X → Matrix U V ℝ)
    (g : X → Matrix U W ℝ) :
    (weightedStack ν f)ᵀ * weightedStack ν g = matMean ν (fun x => (f x)ᵀ * g x) := by
  ext i j
  simp only [matMean_apply,Law.E,Matrix.mul_apply,Fintype.sum_prod_type,transpose_apply,
    weightedStack_apply,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,mul_self_sqrt (ν.nn _)]

lemma weightedStack_center [Fintype U] (ν : Law X) (f : X → Matrix U V ℝ) :
    (weightedStack ν (center ν f))ᵀ * weightedStack ν (center ν f) =
      (weightedStack ν f)ᵀ * weightedStack ν f - (matMean ν f)ᵀ * matMean ν f := by
  rw [weightedStack_gram,weightedStack_gram]
  simp only [center,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,matMean_sub,matMean_mul,
    mul_matMean,matMean_const,matMean_transpose,sub_self,sub_zero]

variable [Fintype U] [Fintype V]

lemma weightedStack_fnorm (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (weightedStack ν f)^2 = ν.E (fun x => fnorm (f x)^2) := by
  simp only [fnorm_sq,hs2,Law.E,Fintype.sum_prod_type,weightedStack_apply,mul_pow,
    sq_sqrt (ν.nn _),← mul_sum]

lemma center_energy (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (weightedStack ν (center ν f))^2 =
      fnorm (weightedStack ν f)^2 - fnorm (matMean ν f)^2 := by
  rw [fnorm_sq,fnorm_sq,fnorm_sq,hs2_tr,weightedStack_center,trace_sub,hs2_tr,hs2_tr]

lemma center_fnorm (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (weightedStack ν (center ν f)) ≤ fnorm (weightedStack ν f) := by
  nlinarith only [fnorm_nn (weightedStack ν f),center_energy ν f,sq_nonneg (fnorm (matMean ν f))]

lemma matMean_fnorm (ν : Law X) (f : X → Matrix U V ℝ) :
    fnorm (matMean ν f) ≤ fnorm (weightedStack ν f) := by
  nlinarith only [fnorm_nn (weightedStack ν f),center_energy ν f,
    sq_nonneg (fnorm (weightedStack ν (center ν f)))]

lemma matMean_nuclear (ν : Law X) (f : X → Matrix U V ℝ) :
    nuclear (matMean ν f) ≤ ν.E (fun x => nuclear (f x)) := by
  obtain ⟨B,hB,hb⟩ := ScaleNuclear.polar (matMean ν f)
  rw [← hb,ip_flip,← matMean_mul,matMean,trace_sum]
  refine sum_le_sum fun x _ => ?_
  rw [trace_smul,smul_eq_mul,← ip_flip]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dual _ hB)) (ν.nn _)

lemma weightedStack_const_nuclear (ν : Law X) (A : Matrix U V ℝ) :
    nuclear (weightedStack ν (fun _ => A)) = nuclear A := by
  have h := ScaleNuclear.product_eq
    (show (weightedStack ν (fun _ => A))ᵀ * weightedStack ν (fun _ => A) = Aᵀ * A by
      rw [weightedStack_gram,matMean_const]) (1 : Mat V)
  simpa only [transpose_one,Matrix.mul_one] using h

lemma weightedStack_lower (ν : Law X) (f : X → Matrix U V ℝ) :
    nuclear (weightedStack ν f) ≤ nuclear (weightedStack ν (center ν f)) +
      nuclear (matMean ν f) := by
  rw [← weightedStack_const_nuclear ν (matMean ν f)]
  apply le_trans _ (ScaleNuclear.triangle _ _)
  unfold center
  rw [weightedStack_sub,sub_add_cancel]

end LogRank.TangentAlgebra
end

-- LogRank.TangentResidual.Energy
noncomputable section
namespace LogRank.TangentResidual
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function TangentAlgebra

open ScaleModel
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]

lemma stacked_dot (ν : Law X) (f : X → Matrix U V ℝ) (v : V → ℝ) :
    (weightedStack ν f *ᵥ v) ⬝ᵥ (weightedStack ν f *ᵥ v) =
      ν.E (fun x => (f x *ᵥ v) ⬝ᵥ (f x *ᵥ v)) := by
  have he (x : X) (i : U) :
      (weightedStack ν f *ᵥ v) (x,i) = √(ν x) * (f x *ᵥ v) i := by
    simp only [mulVec_apply,dotProduct,Matrix.row_apply,weightedStack_apply,mul_sum,mul_assoc]
  simp only [dot_sq,Fintype.sum_prod_type,he,mul_pow,sq_sqrt (ν.nn _),Law.E,← mul_sum]

lemma stacked_ip (ν : Law X) (f g : X → Matrix U V ℝ) :
    ip (weightedStack ν f) (weightedStack ν g) = ν.E (fun x => ip (f x) (g x)) := by
  rw [ip,weightedStack_gram,matMean,trace_sum]
  simp only [trace_smul,smul_eq_mul,ip,Law.E]

theorem stacked_nuclear (ν : Law X) (f : X → Matrix U V ℝ) :
    ν.E (fun x => nuclear (f x)^2) ≤ nuclear (weightedStack ν f)^2 := by
  choose O ho he using fun x => ScaleNuclear.polar (f x)
  let a := ν.E (fun x => nuclear (f x)^2)
  have ha : 0 ≤ a := ν.E_nonneg (fun _ => sq_nonneg _)
  rcases ha.eq_or_lt with h|h
  · exact h.symm.le.trans (sq_nonneg _)
  let B := fun x => nuclear (f x) • O x
  have hb : Op (weightedStack ν B) (√a) := by
    refine ⟨sqrt_nonneg _,fun v => ?_⟩
    rw [vnorm_iff (mul_nonneg (sqrt_nonneg _) (vnorm_nn _)),mul_pow,sq_sqrt ha,vnorm_sq,
      stacked_dot]
    calc
      _ ≤ ν.E (fun x => nuclear (f x)^2 * (v ⬝ᵥ v)) := by
        apply ν.E_mono
        intro x _
        rw [show B x = _ from rfl,smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,
          smul_eq_mul,← mul_assoc,← sq]
        exact mul_le_mul_of_nonneg_left (ho x v) (sq_nonneg _)
      _ = _ := by simp only [a,Law.E,sum_mul,mul_assoc]
  have h' := op_dual hb (sqrt_pos.mpr h) (weightedStack ν f)
  rw [stacked_ip] at h'
  have ht : ν.E (fun x => ip (B x) (f x)) = a := by
    apply ν.E_congr
    intro x _
    exact (ip_scale _ _ _).trans (by rw [ip_comm,he,sq])
  rw [ht] at h'
  have hn := pow_le_pow_left₀ ha h' 2
  rw [mul_pow,sq_sqrt ha,sq a] at hn
  exact le_of_mul_le_mul_left hn h

variable {n : ℕ}

lemma productBound_pos (n : ℕ) : 0 < productBound n := by unfold productBound; positivity

lemma multiplication_op (W : Type) [Fintype W] (n : ℕ) :
    Op (ScaleAlgebra.mul W n n) (productBound n) := by
  refine ⟨(productBound_pos n).le,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (productBound_pos n).le (vnorm_nn _)),mul_pow,vnorm_sq]
  simpa [productBound] using mul_bound (W := W) (le_refl n) (le_refl n) v

lemma square_fnorm (A : Matrix (Graded W n) V ℝ) :
    fnorm (square A) ≤ productBound n * fnorm A ^ 2 := by
  simpa only [square,fnorm_kron,sq] using op_fnorm_left (multiplication_op W n) (A ⊗ₖ A)

lemma square_nuclear (A : Matrix (Graded W n) V ℝ) :
    nuclear (square A) ≤ productBound n * nuclear A ^ 2 := by
  rw [square,sq]
  exact (op_nuclear_left (multiplication_op W n) (productBound_pos n) _).trans
    (mul_le_mul_of_nonneg_left (nuclear_kron _ _) (productBound_pos n).le)

omit [Fintype U] in
lemma square_mul (A : Matrix (Graded W n) V ℝ) (B : Matrix V U ℝ) :
    square (A * B) = square A * (B ⊗ₖ B) := by
  rw [square,square,mul_kronecker_mul,Matrix.mul_assoc]

omit [Fintype V] [Fintype W] in
lemma matMean_symm {ν : Law X} {f : X → Matrix (Graded W n) V ℝ}
    (h : ∀ x, 0 < ν x → Symmetric (f x)) : Symmetric (matMean ν f) := by
  intro d w σ i
  rw [matMean_apply,matMean_apply]
  exact ν.E_congr fun x hx => h x hx d w σ i

omit [Fintype U] [Fintype V] in
lemma mean_center_kron (ν : Law X) (f : X → Matrix U V ℝ) :
    matMean ν (fun x => center ν f x ⊗ₖ center ν f x) =
      matMean ν (fun x => f x ⊗ₖ f x) - matMean ν f ⊗ₖ matMean ν f := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [matMean_apply,center,kron_entry,Matrix.sub_apply]
  have hr (g : X → ℝ) (c : ℝ) : ν.E (fun x => g x * c) = ν.E g * c := by
    simp only [Law.E,Finset.sum_mul,mul_assoc]
  simp only [sub_mul,mul_sub,ν.E_sub,ν.E_const,ν.E_mul_left,hr,sub_self,sub_zero]

omit [Fintype V] in
lemma mean_center_square (ν : Law X) (f : X → Matrix (Graded W n) V ℝ) :
    matMean ν (fun x => square (center ν f x)) =
      matMean ν (fun x => square (f x)) - square (matMean ν f) := by
  simp only [square,mul_matMean,mean_center_kron,Matrix.mul_sub]

end LogRank.TangentResidual
end

-- LogRank.TangentFock.Product
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open TangentAlgebra

def ratio (x : Mono W a) (y : Mono W b) : ℝ :=
  (x.times y).weight / (x.weight * y.weight)

def product (W : Type) [Fintype W] (a b : ℕ) :
    Matrix (Mono W (a+b)) (Mono W a × Mono W b) ℝ :=
  push (fun p => Mono.times p.1 p.2) * diagonal (fun p => ratio p.1 p.2)

lemma product_entry (x : Mono W a) (y : Mono W b) (z : Mono W (a+b)) :
    product W a b z (x,y) = if x.times y = z then ratio x y else 0 := by
  rw [product,Matrix.mul_diagonal]
  simp [push,ite_mul,eq_comm]

omit [Fintype I] in
lemma times_col (T : Matrix I (Mono W (a+b)) ℝ) (x : Mono W a) (y : Mono W b) (i : I) :
    (T * product W a b) i (x,y) = T i (x.times y) * ratio x y := by
  rw [product,← Matrix.mul_assoc,Matrix.mul_diagonal,mul_push_apply]

lemma word_times (x : Mono W a) (y : Mono W b) :
    ScaleAlgebra.mul W a b *ᵥ prodVec ((basis W a).col x) ((basis W b).col y) =
      ratio x y • (basis W (a+b)).col (x.times y) := by
  rw [basis_col,basis_col,basis_col,prodVec_scale,mulVec_smul,word_mul,smul_smul]
  have he : counts (Fin.append x.word y.word) = counts (x.times y).word := by
    rw [counts_append,x.word_counts,y.word_counts,Mono.word_counts,Mono.exp_times]
  rw [word_eq he]
  congr 1
  unfold ratio
  have hp := (x.times y).weight_pos
  rw [div_eq_mul_inv,mul_inv]
  ring_nf
  field_simp

theorem intertwine (W : Type) [Fintype W] (a b : ℕ) :
    ScaleAlgebra.mul W a b * (basis W a ⊗ₖ basis W b) = basis W (a+b) * product W a b := by
  ext i ⟨x,y⟩
  rw [times_col]
  exact (congrFun (word_times x y) i).trans (mul_comm _ _)

end LogRank.TangentFock
end

-- LogRank.TangentFock.Columns
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open Mono

omit [Fintype I] in
lemma cols_old (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (x : Mono W a) (y : Mono W b) :
    (T * (old W U a ⊗ₖ old W U b)) i (x,y) = T i (keep U x,keep U y) := by
  simp [Matrix.mul_apply,old,push,Fintype.sum_prod_type,mul_ite]

omit [Fintype I] in
lemma cols_left (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (u : U) (x : Mono W a) (y : Mono W b) (hx : x.deg < a) :
    (T * (put W U a ⊗ₖ old W U b)) i ((u,x),y) = T i (mark u x hx,keep U y) := by
  simp [Matrix.mul_apply,put,hx,old,push,Fintype.sum_prod_type,mul_ite]

omit [Fintype I] in
lemma cols_right (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (u : U) (x : Mono W a) (y : Mono W b) (hy : y.deg < b) :
    (T * (old W U a ⊗ₖ put W U b)) i (x,(u,y)) = T i (keep U x,mark u y hy) := by
  simp [Matrix.mul_apply,put,hy,old,push,Fintype.sum_prod_type,mul_ite]

omit [Fintype I] in
lemma cols_both (T : Matrix I (Mono (W ⊕ U) a × Mono (W ⊕ U) b) ℝ)
    (i : I) (u v : U) (x : Mono W a) (y : Mono W b) :
    (T * (put W U a ⊗ₖ put W U b)) i ((u,x),(v,y)) =
      if hx : x.deg < a then
        if hy : y.deg < b then T i (mark u x hx,mark v y hy) else 0
      else 0 := by
  by_cases hx : x.deg < a <;> by_cases hy : y.deg < b <;>
    simp [Matrix.mul_apply,put,hx,hy,Fintype.sum_prod_type,mul_ite]

lemma product_old (W U : Type) [Fintype W] [Fintype U] (a b : ℕ) :
    product (W ⊕ U) a b * (old W U a ⊗ₖ old W U b) = old W U (a+b) * product W a b := by
  ext z ⟨x,y⟩
  rw [cols_old,product_entry,times_col,times_keep]
  simp [ratio,times_keep,old,push,ite_mul]

lemma product_left (z : Mono (W ⊕ U) (a+b)) (u : U) (x : Mono W a) (y : Mono W b)
    (hx : x.deg < a) :
    (product (W ⊕ U) a b * (put W U a ⊗ₖ old W U b)) z ((u,x),y) =
      put W U (a+b) z (u,x.times y) * ratio x y := by
  have h : (x.times y).deg < a+b := by
    rw [deg_times]
    exact Nat.add_lt_add_of_lt_of_le hx y.le
  rw [cols_left _ _ _ _ _ hx,product_entry,times_left u x y hx h]
  simp [put,show x.deg + y.deg < a+b from by simpa only [deg_times] using h,ratio,times_left u x y hx h,ite_mul]

lemma product_right (z : Mono (W ⊕ U) (a+b)) (u : U) (x : Mono W a) (y : Mono W b)
    (hy : y.deg < b) :
    (product (W ⊕ U) a b * (old W U a ⊗ₖ put W U b)) z (x,(u,y)) =
      put W U (a+b) z (u,x.times y) * ratio x y := by
  have h : (x.times y).deg < a+b := by
    rw [deg_times]
    exact Nat.add_lt_add_of_le_of_lt x.le hy
  rw [cols_right _ _ _ _ _ hy,product_entry,times_right u x y hy h]
  simp [put,show x.deg + y.deg < a+b from by simpa only [deg_times] using h,ratio,times_right u x y hy h,ite_mul]

lemma product_both (W U : Type) [Fintype W] [Fintype U] (a b : ℕ) :
    (old W U (a+b))ᵀ * product (W ⊕ U) a b * (put W U a ⊗ₖ put W U b) = 0 := by
  ext z ⟨⟨u,x⟩,v,y⟩
  rw [cols_both]
  split
  · rename_i hx
    split
    · rename_i hy
      rw [times_col]
      simp [old,push,Ne.symm (times_ne u v x y hx hy z)]
    rfl
  rfl

end LogRank.TangentFock
end

-- LogRank.TangentFock.Attach
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

def face (R : Matrix (U × I) V ℝ) (u : U) : Matrix I V ℝ :=
  Matrix.of fun i v => R (u,i) v

def bundle (f : U → Matrix I V ℝ) : Matrix (U × I) V ℝ :=
  Matrix.of fun i v => f i.1 i.2 v

omit [Fintype U] [Fintype I] [Fintype J] in
lemma bundle_right (f : U → Matrix I V ℝ) (A : Matrix V J ℝ) :
    bundle (fun u => f u * A) = bundle f * A := rfl

omit [Fintype U] [Fintype I] [Fintype V] in
lemma bundle_add (f g : U → Matrix I V ℝ) :
    bundle (fun u => f u + g u) = bundle f + bundle g := rfl

omit [Fintype V] in
lemma bundle_product (D : U → Matrix (Mono W a × Mono W b) V ℝ)
    (z : Mono (W ⊕ U) (a+b)) (i : V) :
    (put W U (a+b) * bundle (fun u => product W a b * D u)) z i =
      ∑ u, ∑ x : Mono W a, ∑ y : Mono W b, put W U (a+b) z (u,x.times y) * ratio x y * D u (x,y) i := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  change ∑ t, put W U (a+b) z (u,t) * (product W a b * D u) t i = _
  let A : Matrix (Mono (W ⊕ U) (a+b)) (Mono W (a+b)) ℝ :=
    Matrix.of fun w t => put W U (a+b) w (u,t)
  change (A * (product W a b * D u)) z i = _
  rw [← Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [times_col,A,of_apply]

omit [Fintype V] [Fintype I] in
theorem attach_left (X : Matrix (Mono W b) I ℝ) {R : Matrix (U × Mono W a) V ℝ}
    (hr : Short R) :
    product (W ⊕ U) a b * ((put W U a * R) ⊗ₖ (old W U b * X)) =
      put W U (a+b) * bundle (fun u => product W a b * (face R u ⊗ₖ X)) := by
  ext z ⟨v,i⟩
  rw [bundle_product,mul_kronecker_mul,← Matrix.mul_assoc,Matrix.mul_apply,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : x.deg < a
  · rw [product_left z u x y hx]
    rfl
  simp [face,hr u x v hx]

omit [Fintype V] [Fintype I] in
theorem attach_right (X : Matrix (Mono W a) I ℝ) {R : Matrix (U × Mono W b) V ℝ}
    (hr : Short R) :
    product (W ⊕ U) a b * ((old W U a * X) ⊗ₖ (put W U b * R)) =
      put W U (a+b) * bundle (fun u => product W a b * (X ⊗ₖ face R u)) := by
  ext z ⟨i,v⟩
  rw [bundle_product,mul_kronecker_mul,← Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hy : y.deg < b
  · rw [product_right z u x y hy]
    rfl
  simp [face,hr u y v hy]

end LogRank.TangentFock
end

-- LogRank.PowersEntropy.DPI.Diagonal
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {J : Type} [Fintype J] [DecidableEq J]

def asState (p : Law J) : State J where
  A := diagonal p
  psd := posSemidef_diagonal_iff.mpr p.nn
  tr := (trace_diagonal p).trans p.total

namespace asState
variable (p q : Law J)

def diagResolution : Resolution (asState p) :=
  ⟨1,p,by simp,by simp,by simp [asState]⟩

lemma logM : (asState p).logM = diagonal (fun i => log (p i)) := by
  rw [(diagResolution p).logM]
  simp [diagResolution,Function.comp_def]

lemma rel : (asState p).rel (asState q) = p.KL q := by
  rw [State.rel,logM,logM]
  change (diagonal (p : J → ℝ) * _).trace = _
  rw [mul_sub,trace_sub,diagonal_mul_diagonal,diagonal_mul_diagonal,
    trace_diagonal,trace_diagonal,← Finset.sum_sub_distrib]
  simp only [Law.KL,Law.E,mul_sub]

lemma tr (Y : Mat J) : (Y * (asState p).A).trace = ∑ j, Y j j * p j := by
  simp only [asState,Matrix.trace,diag_apply,Matrix.mul_diagonal]

lemma diag_le (Y : Mat J) :
    ∑ j, Y j j ^ 2 * p j ≤ (Yᵀ * Y * (asState p).A).trace := by
  rw [tr]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (p.nn j)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,← sq]
  exact single_le_sum (f := fun k => (Y k j)^2) (fun _ _ => sq_nonneg _) (mem_univ j)

lemma diag_le' (Y : Mat J) :
    ∑ j, Y j j ^ 2 * p j ≤ (Y * Yᵀ * (asState p).A).trace := by
  simpa only [transpose_transpose,transpose_apply] using diag_le p Yᵀ

lemma quad_eq (v : J → ℝ) :
    quad (asState p).A v = ∑ j, p j * (v j)^2 := by
  rw [quad_trace]
  simp only [asState,Matrix.trace,diag_apply,diagonal_mul,projector,vecMulVec_apply,sq]

lemma ac {p q : Law J} (h : p.AC q) : (asState p).AC (asState q) := by
  intro v hv
  rw [quad_eq] at hv ⊢
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (q.nn i) (sq_nonneg (v i)))).mp hv
  refine sum_eq_zero fun i hi => ?_
  rcases (p.nn i).eq_or_lt with he|he
  · rw [← he,zero_mul]
  rw [(mul_eq_zero.mp (hz i hi)).resolve_left (h i he).ne',mul_zero]

end asState
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.DPI.Measurement
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]

omit [DecidableEq ι] in
lemma psd_of_projection {F : Mat ι} (hs : Fᵀ = F) (he : F * F = F) :
    F.PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,hs,he] using
    posSemidef_conjTranspose_mul_self F

lemma contractive_of_projection {F : Mat ι} (hs : Fᵀ = F) (he : F * F = F) :
    Contractive F := by
  refine ⟨psd_of_projection hs he,psd_of_projection ?_ ?_⟩
  · rw [transpose_sub,transpose_one,hs]
  rw [sub_mul,one_mul,mul_sub,Matrix.mul_one,he,sub_self,sub_zero]

lemma Contractive.le {F : Mat ι} (h : Contractive F) (v : ι → ℝ) : quad F v ≤ v ⬝ᵥ v := by
  have hh := quad_nonneg h.2 v
  rw [quad_sub,quad_one] at hh
  exact sub_nonneg.mp hh

namespace Measurement

variable (M : Measurement J ι) (ρ σ : State ι)

lemma contractive (j : J) : Contractive (M.F j) :=
  contractive_of_projection (M.symm j) (M.idem j)

lemma mass_sum (j : J) : M.mass ρ j = ∑ i, quad ρ.A ((M.F j).col i) := by
  simp only [quad_col,M.symm]
  change _ = ((M.F j) * ρ.A * M.F j).trace
  rw [trace_mul_cycle,M.idem,mass]

lemma mass_nn (j : J) : 0 ≤ M.mass ρ j := by
  rw [mass_sum]
  exact sum_nonneg fun _ _ => quad_nonneg ρ.psd _

lemma mass_total : ∑ j, M.mass ρ j = 1 := by
  simp only [mass,← trace_sum,← Finset.sum_mul,M.total,one_mul,ρ.tr]

def law : Law J := ⟨M.mass ρ,M.mass_nn ρ,M.mass_total ρ⟩

lemma law_ac {ρ σ : State ι} (h : ρ.AC σ) : (M.law ρ).AC (M.law σ) := by
  intro j hj
  change 0 < M.mass ρ j at hj
  change 0 < M.mass σ j
  refine lt_of_le_of_ne (M.mass_nn _ j) fun he => hj.ne' ?_
  rw [mass_sum] at he ⊢
  exact sum_eq_zero fun i hi => h _ ((sum_eq_zero_iff_of_nonneg
    (fun i _ => quad_nonneg σ.psd ((M.F j).col i))).mp he.symm i hi)

def lift (y : J → ℝ) : Mat ι := ∑ j, y j • M.F j

lemma lift_transpose (y : J → ℝ) : (M.lift y)ᵀ = M.lift y := by
  simp only [lift,transpose_sum,transpose_smul,M.symm]

lemma lift_mul (y z : J → ℝ) : M.lift y * M.lift z = M.lift (fun j => y j * z j) := by
  rw [lift,lift,lift,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem j (mem_univ _)]
  · rw [Matrix.smul_mul,Matrix.mul_smul,M.idem,mul_smul]
  intro k _ hk
  rw [Matrix.smul_mul,Matrix.mul_smul,M.orth _ _ hk.symm,smul_zero,smul_zero]

lemma trace_lift (y : J → ℝ) :
    (M.lift y * ρ.A).trace = ∑ j, y j * M.law ρ j := by
  simp only [lift,Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,
    smul_eq_mul,law,mass]

theorem dpi {ρ σ : State ι} (h : ρ.AC σ) : (M.law ρ).KL (M.law σ) ≤ ρ.rel σ := by
  rw [← asState.rel]
  apply DPI.dpi_of_value h (asState.ac (M.law_ac h))
  intro t ht ht' Y
  refine ⟨M.lift (fun j => Y j j),?_⟩
  simp only [DPI.value,M.lift_transpose,M.lift_mul,M.trace_lift,← sq]
  rw [asState.tr]
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (asState.diag_le _ _) (sub_nonneg.mpr ht'.le))) (mul_le_mul_of_nonneg_left
      (asState.diag_le' _ _) ht.le)

end Measurement
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Tests.Repeat
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I J ι X : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype X]

namespace Measurement
variable (M : Measurement J ι)

def repeated (I : Type) [Fintype I] [DecidableEq I] : Measurement (I → J) (I → ι) where
  F y := productMat (fun i => M.F (y i))
  symm y := by rw [productMat_transpose]; simp only [M.symm]
  idem y := by rw [productMat_mul]; simp only [M.idem]
  orth y z h := by
    rw [productMat_mul]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    ext a b
    change (∏ j, (M.F (y j) * M.F (z j)) (a j) (b j)) = 0
    exact prod_eq_zero (mem_univ i) (by rw [M.orth _ _ hi,Matrix.zero_apply])
  total := by
    rw [← productMat_one (I := I) (β := fun _ => ι)]
    ext a b
    simp only [Matrix.sum_apply,productMat,Matrix.of_apply]
    rw [← Fintype.prod_sum (fun i j => M.F j (a i) (b i))]
    exact prod_congr rfl fun i _ => by rw [← Matrix.sum_apply,M.total]

variable (e : Ensemble X ι)

lemma test_eq (j : J) : M.mass e.state j = e.μ.E (e.test (M.F j)) :=
  (e.mean_test _).symm

lemma test_total {x : X} (hx : 0 < e.μ x) : ∑ j, e.test (M.F j) x = 1 := by
  simp only [Ensemble.test,← quad_sum,M.total,quad_one,e.unit x hx]

def outcome (x : X) : Law J :=
  if h : 0 < e.μ x then
    ⟨fun j => e.test (M.F j) x,fun j => quad_nonneg (M.contractive j).1 _,M.test_total e h⟩
  else M.law e.state

lemma outcome_eq {x : X} (hx : 0 < e.μ x) (j : J) :
    M.outcome e x j = e.test (M.F j) x := by
  rw [outcome,dite_eq_left hx]

lemma law_eq : M.law e.state = e.μ.bind (M.outcome e) := by
  apply Law.ext
  intro j
  exact (M.test_eq e j).trans (e.μ.E_congr fun _ hx => (M.outcome_eq e hx j).symm)

lemma repeated_mass (z : I → J) :
    (M.repeated I).mass (e.copies I).state z =
      e.μ.E (fun x => ∏ i, e.test (M.F (z i)) x) := by
  rw [test_eq]
  exact e.μ.E_congr fun x _ => quad_product (fun i => M.F (z i)) (fun _ => e.s x)

lemma repeated_law :
    (M.repeated I).law (e.copies I).state =
      e.μ.bind (fun x => (M.outcome e x).samples I) := by
  apply Law.ext
  intro z
  refine (M.repeated_mass e z).trans (e.μ.E_congr ?_)
  intro x hx
  rw [Law.samples_apply]
  exact prod_congr rfl fun i _ => (M.outcome_eq e hx _).symm

lemma repeated_coord (i : I) :
    ((M.repeated I).law (e.copies I).state).push (fun z => z i) = M.law e.state := by
  apply Law.ext_E
  intro f
  rw [repeated_law,M.law_eq e,Law.E_push,Law.E_bind,Law.E_bind]
  exact e.μ.E_congr fun x _ => Law.E_tensor_coord (fun _ : I => M.outcome e x) i f

end Measurement
end LogRank.PowersEntropy
end
