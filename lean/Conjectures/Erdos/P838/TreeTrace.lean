import Conjectures.Erdos.P838.TreeParams
import Conjectures.Erdos.P838.TreeDense
import Conjectures.Erdos.P838.BandPolarized
import Conjectures.Erdos.P838.SelectMoment

/- A trace stores only the current reference path. All subsets of bands are
evaluated on the very same path. The record, screen, and factor for each
subset are carried along as bookkeeping data. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

structure Setup where
  P : Finset Pt
  S : Finset Pt
  step : ℝ
  ell : ℝ
  w : ℝ
  L : ℝ
  p : ℝ
  η : ℝ
  τ : ℝ
  κ : ℝ
  u : ℝ
  m : ℕ
  T : ℕ
  d : BandData P S step ell w
  sm : Small p η L τ κ (step + 4*w) m T (bandCount P step) (bandHeightBound step ell w) u
  n_le : lnN S.card ≤ L
  dense : DenseScales (bandHeightBound step ell w) m τ κ

namespace Setup
variable (C : Setup)
def N := lnN C.S.card
def q := bandCount C.P C.step
def H := bandHeightBound C.step C.ell C.w
def I := range C.q
def rules (B : Finset ℕ) := selectedBandRules C.P C.step B C.p C.η C.sm.pos C.sm.ep
def budget (r : ℕ) := bandBudget C.P C.step C.w r
def fits (B : Finset ℕ) : Prop := (∑ r ∈ B, C.budget r) ≤
  C.p * (∑ r ∈ C.I, C.budget r) + C.p*C.η*C.L
def rev (r : ℕ) := Poset.reversal (C.d.rank r) (C.d.rank (r+1))
def rel (r : ℕ) (i j : Pt) := C.rev r i j ∨ C.rev r j i
def base := Real.exp (-C.p*C.N-C.p*C.η)
def unit := Real.exp (-2*C.p*C.η)
def loss := risk C.p C.η C.L C.m C.T C.u
def coeff := varianceCoeff C.p C.η C.L

lemma thin (B : Finset ℕ) : Thin (C.rules B) C.S :=
  fun _ hj => (C.d.incoming_exp_le_one hj).trans (by norm_num)

lemma rel_symm (r : ℕ) : ∀ ⦃i j : Pt⦄, C.rel r i j → C.rel r j i := fun _ _ h => h.symm

lemma rel_bound {r : ℕ} (hr : r ∈ C.I) {T : Finset Pt} (ht : T ⊆ C.S)
    (hc : IsClique (C.rel r) T) : T.card ≤ C.H := by
  have h : r < bandCount C.P C.step := mem_range.mp hr
  apply C.d.height_bound ht h
  intro a ha b hb hab
  exact (C.d.bandPair_event_iff ⟨r,h⟩ (ht ha) (ht hb) hab).mp
    (hc ha hb (ne_of_apply_ne x hab.ne))

lemma coeff_nonneg : 0 ≤ C.coeff := by
  have := C.sm.scale
  have := C.sm.ep
  have := C.sm.pos
  unfold coeff varianceCoeff
  positivity

lemma loss_nonneg : 0 ≤ C.loss := by
  have := C.sm.young
  unfold loss risk leak
  positivity

lemma unit_pos : 0 < C.unit := Real.exp_pos _

end Setup

structure Trace where
  t : ℕ
  z : ℕ → ℕ → Pt → ℝ
  J : Finset CutBit
  W : Finset ℕ → Pt → Record
  ρ : Finset ℕ → Record → ℝ
  D : Finset ℕ → Finset Pt

namespace Trace

def total (a : Trace) (B : Finset ℕ) (i : Pt) := ∑ r ∈ B, a.z a.t r i

def bal (a : Trace) (C : Setup) (X : State) (i : Pt) :=
  C.N + Real.log (X.μ i) - a.total C.I i

def ok (a : Trace) (C : Setup) (i : Pt) (B : Finset ℕ) :=
  ∀ k ≤ a.t, |Random.selectedError C.p C.I (fun r => a.z k r i) B| ≤ 2*(C.p*(C.η/4))

def worthB (a : Trace) (C : Setup) (X : State) (B : Finset ℕ) :=
  if C.fits B then value (C.rules B) X (a.ρ B) (a.D B) (a.W B) else 0

def V (a : Trace) (C : Setup) (X : State) :=
  Random.expect C.p C.I (a.worthB C X)

def edit (a : Trace) (z : ℕ → Pt → ℝ) (k r : ℕ) (i : Pt) :=
  if k ≤ a.t then a.z k r i else a.z a.t r i + z r i

def idle (a : Trace) : Trace where
  t := a.t + 1
  z := a.edit (fun _ _ => 0)
  J := a.J
  W := a.W
  ρ := a.ρ
  D := a.D

def push (a : Trace) (C : Setup) {X : State} (A : Plan X) (r : ℕ) (F : Finset CutBit) : Trace where
  t := a.t + 1
  z := a.edit (fun s i => if s = r then A.charge i else 0)
  J := a.J ∪ F
  W := fun B => if r ∈ B then save (a.W B) A.f else a.W B
  ρ := fun B => if r ∈ B then A.extend (a.ρ B) else a.ρ B
  D := fun B => if r ∈ B then Plan.screen (C.rules B) X.μ (a.ρ B) (a.D B) (a.W B) else a.D B

end Trace

structure Ready (C : Setup) (X : State) (a : Trace) : Prop where
  sub : X.s ⊆ C.S
  mono : ∀ i ∈ X.s, ∀ r ∈ C.I, ∀ k l, k ≤ l → l ≤ a.t → a.z k r i ≤ a.z l r i
  nonneg : ∀ i ∈ X.s, ∀ r ∈ C.I, ∀ k ≤ a.t, 0 ≤ a.z k r i
  bal : ∀ i ∈ X.s, 0 ≤ a.bal C X i
  same : ∀ r ∈ C.I, ∀ i ∈ X.s, ∀ j ∈ X.s, C.rel r i j → a.z a.t r i = a.z a.t r j
  size : a.J.card ≤ 2*C.m*a.t
  bits : ∀ b ∈ a.J, C.d.isBit b
  rigid : ∀ b ∈ a.J, ∀ i ∈ X.s, ∀ j ∈ X.s, C.rel b.1 i j → b.2 i = b.2 j
  distinguish : ∀ B ⊆ C.I, ∀ i ∈ X.s, ∀ j ∈ X.s, a.W B i ≠ a.W B j →
    ∃ b ∈ a.J, b.1 ∈ B ∧ b.2 i ≠ b.2 j
  factor : ∀ B ⊆ C.I, ∀ i ∈ X.s, a.ρ B (a.W B i) =
    Real.exp (a.total B i - C.p*C.N - C.p*C.η)
  screen : ∀ B ⊆ C.I, ∀ i ∈ X.s, a.bal C X i ≤ C.η/2 → a.ok C i B → i ∈ a.D B

namespace Ready
variable {C : Setup} {X : State} {a : Trace} {i : Pt} {B : Finset ℕ}

lemma full (h : Ready C X a) (hi : i ∈ X.s) : a.total C.I i ≤ C.L := by
  have hμ : X.μ i ≤ 1 :=
    (single_le_sum (s := X.s) (f := X.μ) (fun j hj => (X.law.pos j hj).le) hi).trans_eq X.law.total
  have hb := h.bal i hi
  unfold Trace.bal at hb
  exact (sub_nonneg.mp hb).trans
    ((add_le_of_nonpos_right (Real.log_nonpos (X.law.pos i hi).le hμ)).trans C.n_le)

lemma test_ok (h : Ready C X a) (hB : B ⊆ C.I) (hi : i ∈ X.s)
    (hb : a.bal C X i ≤ C.η/2) (hok : a.ok C i B) :
    test (C.rules B) X.μ (a.ρ B (a.W B i)) i := by
  have hh : |a.total B i - C.p * a.total C.I i| ≤ 2 * (C.p*(C.η/4)) := hok a.t le_rfl
  rw [test,h.factor _ hB _ hi,Real.exp_le_exp]
  change C.p * (Real.log (X.μ i) - 2*C.η) ≤ _
  unfold Trace.bal at hb
  linarith only [(abs_le.mp hh).1,mul_le_mul_of_nonneg_left hb C.sm.pos.le]

lemma ρ_pos (h : Ready C X a) (hB : B ⊆ C.I) {w : Record} (hw : w ∈ X.s.image (a.W B)) :
    0 < a.ρ B w := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  rw [h.factor B hB _ hi]
  exact Real.exp_pos _

lemma ρ_leak (h : Ready C X a) (hB : B ⊆ C.I) {w : Record} (hw : w ∈ X.s.image (a.W B)) :
    2 * Real.exp (-6 * (C.rules B).η) ≤ a.ρ B w * leak C.p C.η C.L := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  rw [h.factor B hB i hi,leak,mul_left_comm,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hz : 0 ≤ a.total B i := sum_nonneg fun r hr => h.nonneg i hi r (hB hr) _ le_rfl
  rw [Real.exp_le_exp]
  change -6 * C.η ≤ _
  linarith only [hz,mul_le_mul_of_nonneg_left C.sm.el C.sm.pos.le,
    mul_le_mul_of_nonneg_left (show C.N ≤ C.L from C.n_le) C.sm.pos.le]

lemma records_le (h : Ready C X a) (hB : B ⊆ C.I) :
    (X.s.image (a.W B)).card ≤ (a.J.card + 1)^2 := by
  have he : X.s.image (a.W B) = @Finset.image Pt Record (Classical.decEq _) (a.W B) X.s := by
    ext w
    simp
  rw [he]
  apply C.d.bit_profile_card h.sub _ h.bits
  intro i hi j hj he
  obtain ⟨b,hb,_,hne⟩ := h.distinguish B hB i hi j hj he
  exact ⟨b,hb,hne⟩

end Ready
end Erdos838.Tree
