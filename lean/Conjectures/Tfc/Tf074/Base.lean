import Conjectures.Tfc.Tf074.Tf072CompactLimit
import Mathlib
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. Added a two-profile power estimate. -/

open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75

abbrev cfg75 (a p q : ℝ) : Parameters := ⟨3,a,p,q⟩

def conv (a : ℝ) (g : X → ℝ) (x : X) := ∫ y, rieszKernel 3 a (x-y)*g y

def coef (p q : ℝ) (v : X → ℝ) (y : X) :=
  p*|v y|^(2*p-2) / ((2-p)+(q-p)*|v y|^(q-2))

structure Window (a p q : ℕ → ℝ) : Prop where
  ab : ∀ n, 0.99 ≤ a n ∧ a n ≤ 1.01
  pb : ∀ n, 1.49 ≤ p n ∧ p n ≤ 1.51
  qb : ∀ n, 10 ≤ q n
  al : Tendsto a atTop (𝓝 1)
  pl : Tendsto p atTop (𝓝 (3/2))
  ql : Tendsto q atTop atTop

structure Profiles (a p q : ℕ → ℝ) (v : ℕ → X → ℝ) : Prop extends Window a p q where
  gr : ∀ n, IsGroundState (cfg75 (a n) (p n) (q n)) (v n)
  cont : ∀ n, Continuous (v n)
  pos : ∀ n x, 0 < v n x
  cen : ∀ n, centered (v n)
  peak : ∀ n, ∀ᵐ x ∂volume, v n x ≤ v n 0

def BoundedMom (_p q : ℕ → ℝ) (v : ℕ → X → ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ n, massL2 (v n) + localLq (q n) (v n) ≤ L

structure Envelope (p q : ℕ → ℝ) (v : ℕ → X → ℝ) (m : X → ℝ) : Prop where
  guard : Guard m
  orig : ∀ n, under m (v n)
  density : ∀ n, under m (absPow (p n) (v n))
  major : ∀ n, ∀ᵐ x ∂volume, 4 * |v n x| ^ (2*p n-2) ≤ m x
  linear : ∀ n, under m (coef (p n) (q n) (v n))

structure Bad (a p q : ℝ) (v W : X → ℝ) : Prop where
  cont : Continuous W
  bdd : ∀ x, |W x| ≤ 1
  rad : ∀ x y, ‖x‖=‖y‖ → W x=W y
  eqn : ∀ x, W x = conv a (fun y => coef p q v y * W y) x
  large : ∃ x, 3/4 < |W x|

variable {a p q : ℕ → ℝ} {v : ℕ → X → ℝ} {m : X → ℝ}

lemma Profiles.subseq (h : Profiles a p q v) {i : ℕ → ℕ} (hi : StrictMono i) :
    Profiles (a ∘ i) (p ∘ i) (q ∘ i) (v ∘ i) :=
  ⟨⟨fun n => h.ab (i n), fun n => h.pb (i n), fun n => h.qb (i n), h.al.comp hi.tendsto_atTop,
      h.pl.comp hi.tendsto_atTop, h.ql.comp hi.tendsto_atTop⟩,
    fun n => h.gr (i n), fun n => h.cont (i n), fun n => h.pos (i n), fun n => h.cen (i n), fun n => h.peak (i n)⟩

lemma Envelope.subseq (h : Envelope p q v m) (i : ℕ → ℕ) :
    Envelope (p ∘ i) (q ∘ i) (v ∘ i) m :=
  ⟨h.guard, fun n => h.orig (i n), fun n => h.density (i n), fun n => h.major (i n), fun n => h.linear (i n)⟩

theorem constant_tendsto (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => rieszConstant 3 (a n)) atTop (𝓝 (rieszConstant 3 1)) := by
  have aux {b : ℕ → ℝ} {s : ℝ} (hs : 0 < s) (hb : Tendsto b atTop (𝓝 s)) :
      Tendsto (fun n => Real.Gamma (b n)) atTop (𝓝 (Real.Gamma s)) :=
    (Real.hasDerivAt_Gamma_of_pos hs).continuousAt.tendsto.comp hb
  unfold rieszConstant
  refine Tendsto.div (aux (by norm_num) ((tendsto_const_nhds.sub ha).div_const _))
    ((tendsto_const_nhds.mul (tendsto_const_nhds.rpow ha (Or.inl (by norm_num)))).mul
      (aux (by norm_num) (ha.div_const _))) ?_
  have := Real.Gamma_pos_of_pos (show 0 < (1:ℝ)/2 by norm_num)
  positivity

end Near75
