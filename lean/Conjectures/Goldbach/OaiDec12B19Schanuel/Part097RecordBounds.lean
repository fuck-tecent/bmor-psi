import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part062Length
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Truncation
section

/-!
# Swapping truncated states

In nested positions `H → x → L` (meaning that the corresponding
shears are free), the tails of either adjacent step are controlled
by those of the total. Proved also with displacement errors.
This only requires circuit algebra and the fee axioms, in particular
dilution.
In an arena with a buffer, a point between caps can thus compare
to anchors with concrete estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

namespace Circuit

variable {R : Type*} [GateSystem R] {V : R → Type*} [Wires V]
    [∀ A, MetricSpace (V A)] [∀ A, Space (V A)] [∀ A, Tail (V A)]
    [IsometricGates V] [Nice V] [MassTail V] {A : R}

/-- If three shears give a swap (on at least one register), displacement
tails control the pair. More precisely, paying distance for outer shears
leaves just the fee for one reverse displacement. -/
lemma tailNorm_swap (g : (GateSystem.Gate (GateSystem.pair A A) (GateSystem.pair A A))) (x y : V A)
    (hswap : ∃ z : V A,
      run ((GateSystem.seq g (GateSystem.seq swapG (GateSystem.seq (invG g) (GateSystem.seq (invG swapG) g))))) ((Wiring.pack x y)) = (Wiring.pack y z))
    (s : ℝ) :
    tailNorm x y s ≤
      2 * dist (run g ((Wiring.pack x y))) ((Wiring.pack x y)) +
      tailNorm (run g ((Wiring.pack y x))) ((Wiring.pack y x)) s := by
  obtain ⟨z,h⟩ := hswap
  apply (tailNorm_pack_lower_right x y y z s).trans
  rw [← h]
  rw [run_seq]
  apply (tailNorm_triangle_right _ (run ((GateSystem.seq swapG (GateSystem.seq (invG g) (GateSystem.seq (invG swapG) g)))) ((Wiring.pack x y))) _ _).trans
  rw [dist_run]
  simp only [run_seq, run_swap]
  have core : tailNorm ((Wiring.pack x y)) (run (invG swapG) (run (invG g) ((Wiring.pack y x)))) s =
      tailNorm (run g ((Wiring.pack y x))) ((Wiring.pack y x)) s := by
    rw [← tailNorm_run swapG, run_inv', run_swap, ← tailNorm_run g, run_inv']
  rw [two_mul, add_right_comm, ← core, dist_comm (run g ((Wiring.pack x y)))]
  exact add_le_add_left (by
    simpa only [tailNorm_run] using
      tailNorm_triangle_left ((Wiring.pack x y)) (run g ((Wiring.pack x y)))
        (run g (run (invG swapG) (run (invG g) ((Wiring.pack y x))))) s) _

omit [IsometricGates V] [Nice V] in
lemma tailNorm_run_bridge
    (d : (GateSystem.Gate A A)) (a b : V A) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm (run d a) a (2*s) ≤ 2*tailNorm a b s + dist (run d b) b := by
  rw [two_mul s]
  refine (tailNorm_triangle _ (run d b) _ hs hs).trans ?_
  rw [tailNorm_run, tailNorm_comm a b]
  linarith only [tailNorm_triangle_left (run d b) b a s]

lemma tailNorm_nested_lower (g : (GateSystem.Gate (GateSystem.pair A A) (GateSystem.pair A A))) (hi x lo : V A)
    (hswap : ∃ z : V A,
      run ((GateSystem.seq g (GateSystem.seq swapG (GateSystem.seq (invG g) (GateSystem.seq (invG swapG) g))))) ((Wiring.pack x lo)) = (Wiring.pack lo z))
    {s : ℝ} (hs : 0 ≤ s) :
    tailNorm x lo (2*s) ≤ 2*tailNorm hi lo s +
      (dist (run g ((Wiring.pack hi x))) ((Wiring.pack hi x)) + 2*dist (run g ((Wiring.pack x lo))) ((Wiring.pack x lo))) := by
  have h := tailNorm_run_bridge g ((Wiring.pack lo x)) ((Wiring.pack hi x)) hs
  rw [tailNorm_pack_right, tailNorm_comm lo hi] at h
  linarith only [h, tailNorm_swap g x lo hswap (2*s)]

lemma tailNorm_nested_upper (g : (GateSystem.Gate (GateSystem.pair A A) (GateSystem.pair A A))) (hi x lo : V A)
    (hswap : ∃ z : V A,
      run ((GateSystem.seq g (GateSystem.seq swapG (GateSystem.seq (invG g) (GateSystem.seq (invG swapG) g))))) ((Wiring.pack hi x)) = (Wiring.pack x z))
    {s : ℝ} (hs : 0 ≤ s) :
    tailNorm hi x (2*s) ≤ 2*tailNorm hi lo s +
      (2*dist (run g ((Wiring.pack hi x))) ((Wiring.pack hi x)) + dist (run g ((Wiring.pack x lo))) ((Wiring.pack x lo))) := by
  have h := tailNorm_run_bridge g ((Wiring.pack x hi)) ((Wiring.pack x lo)) hs
  rw [tailNorm_pack_left] at h
  linarith only [h, tailNorm_swap g hi x hswap (2*s)]

end Circuit

open Circuit

/-- Signed swap by three shears. -/
lemma tailNorm_swapGate (X : Type) [AddCommGroup X] :
    let g : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair X X)) := shear id
    ((GateSystem.seq g (GateSystem.seq swapG (GateSystem.seq (invG g) (GateSystem.seq (invG swapG) g))))) = (GateSystem.seq swapG (GateSystem.par idG (Equiv.neg X))) := by
  apply Equiv.ext
  rintro ⟨x,y⟩
  change (x + (y-x), y-x-(x+(y-x))) = (y,-x)
  congr 1 <;> abel

lemma tailNorm_swapWitness {S : Type → Type*} [Wires S] {X : Type} [AddCommGroup X] (x y : S X) :
    let g : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair X X)) := shear id
    ∃ z, run ((GateSystem.seq g (GateSystem.seq swapG (GateSystem.seq (invG g) (GateSystem.seq (invG swapG) g))))) ((Wiring.pack x y)) = (Wiring.pack y z) := by
  dsimp only
  rw [tailNorm_swapGate, run_seq, run_swap, run_par, run_id]
  exact ⟨_, rfl⟩

namespace StateSpace

variable {A : StateSpace} [A.Buffered] {X : Type} [AddCommGroup X]

lemma tailNorm_lower (hi x lo : A X) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm x lo (2*s) ≤ 2*tailNorm hi lo s +
      (displacement id hi x + 2*displacement id x lo) :=
  tailNorm_nested_lower (V := A.S) (A := X) (shear id) hi x lo
    (tailNorm_swapWitness (S := A.S) (X := X) x lo) hs

lemma tailNorm_upper (hi x lo : A X) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm hi x (2*s) ≤ 2*tailNorm hi lo s +
      (2*displacement id hi x + displacement id x lo) :=
  tailNorm_nested_upper (V := A.S) (A := X) (shear id) hi x lo
    (tailNorm_swapWitness (S := A.S) (X := X) hi x) hs

variable [Alphabet X] {l u : ℝ} {x : A X}

lemma Caps.tailNorm_lower (hx : Caps l u x) {s : ℝ} (hs : 0 ≤ s) :
    tailNorm x (A.anchor X l) (2*s) ≤ 2*tailNorm (A.anchor X u) (A.anchor X l) s := by
  have h := StateSpace.tailNorm_lower (A.anchor X u) x (A.anchor X l) hs
  have hlow : Circuit.run (shear id) ((Wiring.pack x (A.anchor X l))) = (Wiring.pack x (A.anchor X l)) :=
    hx.lower (fun a => Equiv.subRight a)
  simpa [displacement, hx.upper, hlow] using h

lemma Caps.tailNorm_anchor_lower (hx : Caps l u x) (s : ℝ) :
    s * tailNorm x (A.anchor X l) s ≤ 400 * ((u-l)^2 * width X) := by
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (tailNorm_nonneg ..)).trans
      (by have := width_nonneg X; positivity)
  have h := hx.tailNorm_lower (s := s/2) (by positivity)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  have hx' := Buffered.tailNorm_anchor (A := A) X u l (s/2)
  rw [A.dist_anchor_sq] at hx'
  linear_combination s * h + 4*hx'

lemma Caps.tailNorm_anchor (hx : Caps l u x) (v s : ℝ) :
    s * tailNorm x (A.anchor X v) s ≤
      800 * ((u-l)^2 * width X) + 200 * ((l-v)^2 * width X) := by
  rcases le_total s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs (tailNorm_nonneg ..)).trans
      (by have := width_nonneg X; positivity)
  have ht : 0 ≤ s/2 := by positivity
  have h := tailNorm_triangle x (A.anchor X l) (A.anchor X v) ht ht
  rw [add_halves] at h
  have hv := Buffered.tailNorm_anchor (A := A) X l v (s/2)
  rw [A.dist_anchor_sq] at hv
  linear_combination s*h + 2 * hx.tailNorm_anchor_lower (s/2) + 2 * hv

end StateSpace

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Pattern
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Presentation Circuit
open scoped Topology

/-- Macro scale. -/
abbrev SelectedScales.scale {p : Plan} (f : SelectedScales p) : OAI.Analysis.Scale f.I where
  U := f.V
  weight i := (Real.log (p.K (f.n i)))⁻¹
  nonneg _ := (inv_pos.mpr (p.log_K_pos _)).le

/-- Bands written using concrete index instances downstream. -/
abbrev bandRack (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)] :
    Rack :=
  fun n => Reg.mkOf (fun b => Site b → X n)

private lemma Rack.dim_eq (X Y : Rack) {n b : ℕ} (e : X n b ≃ Y n b) :
    X.dim n b = Y.dim n b :=
  congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr e)

namespace Plan
variable (p : Plan)

/-- The replication pattern corresponding to the plan. -/
abbrev pattern (n : ℕ) : Pattern (p.sky n) where
  k := p.K n
  one_lt := p.one_lt_K n
  bits b := b
  law := tendsto_const_nhds.congr fun b => by
    change 2 / _ = p.t _ _ ^ 2 * _
    simpa only [sites, Nat.cast_pow, Nat.cast_ofNat] using (p.t_sq_sites n b).symm

variable (X : ℕ → Type) [∀ n, Alphabet (X n)]

/-- Using D instances. -/
abbrev block : Rack :=
  fun n => ((p.pattern n).block (X n)).toReg

lemma warm_block (n : ℕ) : ((p.block X).post p n).Warm :=
  (p.pattern n).warm_block _

lemma weight_block (n b : ℕ) :
    p.t n b ^ 2 * p.K n ^ 2 * Real.log ((p.block X).dim n b) =
      2 * (Real.log (p.K n))⁻¹ * width (X n) := by
  rw [show Real.log ((p.block X).dim n b) = ↑(sites b) * width (X n) by
    rw [sites, Nat.cast_pow, Nat.cast_ofNat]
    exact (p.pattern n).log_dim_block (X n) b]
  rw [← mul_assoc, mul_right_comm (_ ^ 2) (_ ^ 2), p.t_sq_sites]
  have hp := p.K_pos n
  have hl := p.log_K_pos n
  field_simp

lemma sized_block_of_bound
    (h : ∃ C, ∀ᶠ n in p.U, (Real.log (p.K n))⁻¹ * width (X n) ≤ C) :
    p.Sized (p.block X) := by
  obtain ⟨C, h⟩ := h
  refine ⟨2 * C, h.mono fun n hn => Eventually.of_forall fun b => ?_⟩
  dsimp only
  rw [weight_block, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn zero_le_two

lemma sized_block
    (h : ∃ C, ∀ᶠ n in p.U, width (X n) ≤ C * Real.log (p.K n)) :
    p.Sized (p.block X) := by
  obtain ⟨C, h⟩ := h
  refine p.sized_block_of_bound _ ⟨C, h.mono fun n hn => ?_⟩
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (p.log_K_pos n)).mpr hn

section
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]

abbrev readLabel (n b : ℕ) : p.block X n b ≃ bandRack X n b := Equiv.refl _

/-- Read a block on concrete labels. This permutation is the identity
on labels. -/
abbrev readout (n : ℕ) : (GateSystem.Gate ((p.block X).post p n) ((bandRack X).post p n)) :=
  MatrixIso.perm (p.readLabel X n)

lemma warm_bandRack (n : ℕ) : ((bandRack X).post p n).Warm :=
  (p.warm_block X n).equiv (p.readLabel X n)

lemma sized_bandRack_of_block (h : p.Sized (p.block X)) :
    p.Sized (bandRack X) :=
  h.fits.congr (Eventually.of_forall fun n => Eventually.of_forall fun b =>
    Rack.dim_eq (p.block X) (bandRack X) (p.readLabel X n b))

lemma sized_bandRack
    (h : ∃ C, ∀ᶠ n in p.U, width (X n) ≤ C * Real.log (p.K n)) :
    p.Sized (bandRack X) :=
  p.sized_bandRack_of_block _ (p.sized_block _ h)

end
end Plan

lemma SelectedScales.sized_block {p : Plan} (f : SelectedScales p)
    (X : ℕ → Type) [∀ n, Alphabet (X n)]
    (h : ∃ C, ∀ᶠ i in f.V, f.scale.weight i * width (X (f.n i)) ≤ C) :
    p.Sized (p.block X) :=
  p.sized_block_of_bound X (h.imp fun _ => f.eventually_iff.mp)

end OAI.NumberTheory.Transcendence.Schanuel.Calibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Closure
section

/-!
# Closure properties for arithmetic pairing

`ClosedPairs` specifies closure properties of a predicate on families of
limit states. In applications, these families are approximated by arithmetic
circuits of low height independent of the packet, allowing auxiliary registers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter Presentation Circuit CAT Calibration
namespace Pairing

variable {p : Plan}

abbrev StateFamily (f : SelectedScales p) := ∀ (i : f.I) (_ : p.P), ThermalSystem (p.sky (f.n i))

abbrev Family (f : SelectedScales p) (E : StateFamily f) (X : Rack) :=
  ∀ i s, Phases → StateLimit (E i s) (X.post p (f.n i))

abbrev Perm (X Y : Rack) := ∀ n b, X n b ≃ Y n b

abbrev Act (f : SelectedScales p) (X Y : Rack) :=
  ∀ (i : f.I) (_ : p.P), Phases → ((GateSystem.Gate (X.post p (f.n i)) (Y.post p (f.n i))))

/-- Arithmetic gates. The representation hypothesis is eventual;
an arbitrary placeholder action can be used at bad indices. -/
def Binds (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X) (d : Act f X X) : Prop :=
  Usable w X g ∧ ∀ᶠ i in f.V, ∀ s θ, ∀ᶠ b in cloud,
    (d i s θ).mat b = MatrixHeight.run (f.σ i s b) (Phase.z (w.S (f.n i)) (θ b)) (g (f.n i) b).val

def Drives (f : SelectedScales p) (w : Waist p) (X : Rack) (d : Act f X X) : Prop :=
  ∃ g : Program X, Binds f w X g d

section

variable {f : SelectedScales p} {E : StateFamily f} {X Y : Rack}

def Close (ε : ℝ) (x y : Family f E X) : Prop :=
  ∀ᶠ i in f.V, ∀ s θ, dist (x i s θ) (y i s θ) ≤ ε

abbrev Perm.act (e : Perm X Y) (f : SelectedScales p) : Act f X Y :=
  fun i _ _ => MatrixIso.perm (e (f.n i))

namespace Family

def cold (f : SelectedScales p) (E : StateFamily f) (X : Rack) : Family f E X :=
  fun i s _ => StateLimit.cold (E i s) _

def ghz (f : SelectedScales p) (E : StateFamily f) (X : Rack) (a b : ℕ → ℝ) : Family f E X :=
  fun i s _ => StateLimit.pure _ ((E i s).ghz _ (a (f.n i)) (b (f.n i)))

def run (d : Act f X Y) (x : Family f E X) : Family f E Y :=
  fun i s θ => Circuit.Wiring.run (d i s θ) (x i s θ)

abbrev perm (e : Perm X Y) (x : Family f E X) : Family f E Y :=
  run (e.act f) x

def pack (x : Family f E X) (y : Family f E Y) : Family f E (X.prod Y) :=
  fun i s θ => (Wiring.pack (x i s θ) (y i s θ))

def chord (x y : Family f E X) (t : unitInterval) : Family f E X :=
  fun i s θ => CAT.chord (x i s θ) (y i s θ) t

end Family

end

/-- Core pairing rules. -/
structure PairClass (f : SelectedScales p) (w : Waist p) (E : StateFamily f) where
  admissiblePair (X : Rack) (x : Family f E X) : Prop
  sized {X : Rack} {x : Family f E X} : admissiblePair X x → p.Sized X
  bounded {X : Rack} {x : Family f E X} : admissiblePair X x → ∃ b, Close b x (.cold f E X)
  cold {X} : p.Sized X → admissiblePair X (.cold f E X)
  pack {X Y : Rack} {x : Family f E X} {y : Family f E Y} :
    admissiblePair X x → admissiblePair Y y → admissiblePair (X.prod Y) (x.pack y)
  perm {X Y : Rack} (e : Perm X Y) {x : Family f E X} :
    admissiblePair X x → admissiblePair Y (x.perm e)
  run {X : Rack} {d : Act f X X} {x : Family f E X} :
    Drives f w X d → admissiblePair X x → admissiblePair X (x.run d)
  chord {X : Rack} {x y : Family f E X} :
    admissiblePair X x → admissiblePair X y → ∀ t, admissiblePair X (x.chord y t)

structure ClosedPairs (f : SelectedScales p) (w : Waist p) (E : StateFamily f) extends PairClass f w E where
  ghz {X} (sx : p.Sized X) (dy : ∀ᶠ n in p.U, (X n).Dyadic) (a b : ℕ → ℝ)
    (hb : ∃ C, ∀ᶠ n in p.U, a n ≤ b n ∧
      (X.post p n).rate * ((a n)^2 + (b n)^2) ≤ C) :
    admissiblePair X (.ghz f E X a b)
  excise {X} {x : Family f E X}
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (Y : Rack) (y : Family f E Y) (z : Family f E (X.prod Y)),
        admissiblePair (X.prod Y) z ∧ Close ε (x.pack y) z) :
    admissiblePair X x

end Pairing

namespace Calibration.Plan.Sized

variable {p : Plan} {X : Rack}

lemma rate_bound (h : p.Sized X) :
    ∃ C, ∀ᶠ n in p.U,
      (X.post p n).HasRate (X.post p n).rate ∧ (X.post p n).rate * p.K n ^ 2 ≤ C := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, h.mono fun n hn => ?_⟩
  let r (b : ℕ) := p.t n b ^ 2 * Real.log (X.dim n b)
  have ic : Set.Icc 0 (C / p.K n ^ 2) ∈ cloud.map r := by
    change ∀ᶠ b in cloud, 0 ≤ r b ∧ r b ≤ C / p.K n ^ 2
    filter_upwards [hn] with b hb
    exact ⟨mul_nonneg (sq_nonneg _) (Real.log_nonneg (X.one_le_dim n b)),
      (le_div_iff₀ (pow_pos (p.K_pos n) _)).mpr (by unfold r; rwa [mul_right_comm])⟩
  obtain ⟨a, ha, ha'⟩ := isCompact_Icc.ultrafilter_le_nhds' _ ic
  have rate : (X.post p n).HasRate a := ha'
  rw [rate.rate]
  exact ⟨rate, (le_div_iff₀ (pow_pos (p.K_pos n) _)).mp ha.2⟩

lemma warm (h : p.Sized X) (dy : ∀ᶠ n in p.U, (X n).Dyadic) :
    ∀ᶠ n in p.U, (X.post p n).Warm := by
  obtain ⟨_, hb⟩ := h.rate_bound
  filter_upwards [hb, dy] with n hr hd using ⟨hd, hr.1⟩

end Calibration.Plan.Sized

namespace Pairing

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f} {X Y : Rack}

lemma ClosedPairs.ghz_small (H : ClosedPairs f w E) (sx : p.Sized X)
    (dy : ∀ᶠ n in p.U, (X n).Dyadic) (a b : ℕ → ℝ)
    (hb : ∃ C, ∀ᶠ n in p.U, -(C * p.K n) ≤ a n ∧ a n ≤ b n ∧ b n ≤ C * p.K n) :
    H.admissiblePair X (.ghz f E X a b) := by
  obtain ⟨C, hb⟩ := hb
  obtain ⟨M, hk⟩ := sx.rate_bound
  apply H.ghz sx dy
  refine ⟨2 * C^2 * M, ?_⟩
  filter_upwards [hb, hk] with n hb hk
  refine ⟨hb.2.1, ?_⟩
  calc
    _ ≤ _ * ((C * p.K n)^2 + (C * p.K n)^2) := mul_le_mul_of_nonneg_left
      (add_le_add (sq_le_sq' hb.1 (hb.2.1.trans hb.2.2)) (sq_le_sq' (hb.1.trans hb.2.1) hb.2.2))
      hk.1.nonneg
    _ = 2 * C^2 * ((X.post p n).rate * p.K n ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk.2 (by positivity)

namespace Close

variable {ε δ : ℝ} {x y z : Family f E X}

lemma zero (x : Family f E X) : Close 0 x x :=
  .of_forall fun _ _ _ => (dist_self _).le

lemma weaken (h : Close ε x y) (hle : ε ≤ δ) : Close δ x y :=
  h.mono fun _ i s θ => (i s θ).trans hle

lemma symm (h : Close ε x y) : Close ε y x :=
  h.mono fun _ i s θ => (dist_comm ..).trans_le (i s θ)

lemma trans (h : Close ε x y) (k : Close δ y z) : Close (ε + δ) x z :=
  (h.and k).mono fun _ i s θ =>
    (dist_triangle _ _ _).trans (add_le_add (i.1 s θ) (i.2 s θ))

lemma run (h : Close ε x y) (d : Act f X Y) : Close ε (x.run d) (y.run d) :=
  h.mono fun _ i s θ => (dist_run ..).trans_le (i s θ)

lemma pack {u v : Family f E Y} (h : Close ε x y) (k : Close δ u v) :
    Close (ε + δ) (x.pack u) (y.pack v) :=
  (h.and k).mono fun _ i s θ => (dist_pack_le ..).trans (add_le_add (i.1 s θ) (i.2 s θ))

lemma pack_right (h : Close ε x y) (u : Family f E Y) :
    Close ε (x.pack u) (y.pack u) :=
  (h.pack (.zero u)).weaken (add_zero _).le

lemma chord {u v : Family f E X} (h : Close ε x y) (k : Close ε u v) (t : unitInterval) :
    Close ε (x.chord u t) (y.chord v t) :=
  (h.and k).mono fun _ i s θ => (dist_chord_le ..).trans <|
    (add_le_add (mul_le_mul_of_nonneg_left (i.1 s θ) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (i.2 s θ) t.property.1)).trans_eq (by ring)

end Close

namespace ClosedPairs

variable (H : ClosedPairs f w E)

lemma closed {x : Family f E X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, H.admissiblePair X y ∧ Close ε x y) : H.admissiblePair X x := by
  apply H.excise
  intro ε hε
  obtain ⟨y, hy, c⟩ := h ε hε
  exact ⟨X, y, y.pack y, H.pack hy hy, c.pack_right y⟩

lemma of_eventually {x y : Family f E X} (hy : H.admissiblePair X y)
    (he : ∀ᶠ i in f.V, ∀ s θ, x i s θ = y i s θ) : H.admissiblePair X x :=
  H.closed fun _ hε => ⟨y, hy, he.mono fun _ i s θ => by rw [i, dist_self]; exact hε.le⟩

lemma fst {x : Family f E X} {y : Family f E Y}
    (h : H.admissiblePair _ (x.pack y)) : H.admissiblePair X x :=
  H.excise fun _ e => ⟨Y, y, _, h, (Close.zero _).weaken e.le⟩

open scoped Topology

lemma chord_vary {x y : Family f E X} (hx : H.admissiblePair X x) (hy : H.admissiblePair X y)
    (t : f.I → unitInterval) :
    H.admissiblePair X (fun i s θ => CAT.chord (x i s θ) (y i s θ) (t i)) := by
  let u := (f.V.map t).lim
  have hu : Tendsto t f.V (𝓝 u) := Ultrafilter.le_nhds_lim _
  obtain ⟨a, ha⟩ := H.bounded hx
  obtain ⟨b, hb⟩ := H.bounded hy
  apply H.closed
  intro ε he
  refine ⟨x.chord y u, H.chord hx hy u, ?_⟩
  have hlim : Tendsto (fun i => dist (t i) u * (a+b)) f.V (𝓝 0) := by
    simpa using (hu.dist (tendsto_const_nhds (x := u))).mul_const (a+b)
  filter_upwards [hlim.eventually (ge_mem_nhds he), ha.trans hb.symm] with i h g s θ
  rw [Family.chord, dist_chord_time]
  exact (mul_le_mul_of_nonneg_left (g s θ) dist_nonneg).trans h

end ClosedPairs

end Pairing
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Recenter.Basic
section

/-!
# Recentering

Recentering transfers configurations to a common register system.
The transfer respects bounds in every interval [0,T].
-/
section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Broadcast CAT Circuit
open scoped unitInterval

structure Recenter (B : Broadcast) (A : StateSpace) where
  send {X : Type} [Alphabet X] [AddCommGroup X] : A X → B.Late (B.young X)
  dist_send {X : Type} [Alphabet X] [AddCommGroup X]
      {T : ℝ} {x y : A X} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    dist (send x) (send y) = dist x y
  send_pack {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      {T : ℝ} {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    send (X := X × Y) ((Wiring.pack x y)) = run (B.youngZip X Y) ((Wiring.pack (send x) (send y)))
  send_anchor (X : Type) [Alphabet X] [AddCommGroup X] {t : ℝ} (ht : 0 ≤ t) :
    send (A.anchor X t) = B.still (B.ghz X 0 t)
  send_wCenter {X : Type} [Alphabet X] [AddCommGroup X]
      {T : ℝ} (f : C(Circle, A X)) (hf : ∀ z, Caps 0 T (f z))
      (g : C(Circle, B.Late (B.young X))) (hg : ∀ z, send (f z) = g z) :
    send (wCenter f) = wCenter g
  run_estimate {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      {T : ℝ} {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) (f : X ≃ Y) :
    dist (run (B.youngPerm f) (send x)) (send y) ≤
      dist (run f x) y + 2*T*√(width ↥(Set.range fun p : X × X => f (p.1+p.2)-f p.1-f p.2))

/-- Assembly node. -/
class Recenter.Laws : Prop where
  supplies {B : Broadcast} {A : StateSpace} (m : B.LimitEmbedding A) : Nonempty (Recenter B A)

variable {B : Broadcast} {A : StateSpace}

def Broadcast.LimitEmbedding.recenter [Recenter.Laws] (m : B.LimitEmbedding A) : Recenter B A :=
  (Recenter.Laws.supplies m).some

namespace Recenter

variable (R : Recenter B A)
  {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y] {T : ℝ}

theorem continuousOn_send (T : ℝ) : ContinuousOn R.send {x : A X | Caps 0 T x} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Isometry.continuous
  exact Isometry.of_dist_eq fun x y => R.dist_send x.property y.property

theorem send_run [StateSpace.Facts] {x : A X} (hx : Caps 0 T x) (e : X ≃+ Y) :
    R.send (run e.toEquiv x) = run (B.youngPerm e.toEquiv) (R.send x) := by
  have h := R.run_estimate hx (hx.run e) e.toEquiv
  apply Eq.symm
  simpa [map_add, width, sub_sub, Set.range_const] using h

theorem send_chord [StateSpace.Facts] {x y : A X} (hx : Caps 0 T x) (hy : Caps 0 T y) (t : I) :
    R.send (chord x y t) = chord (R.send x) (R.send y) t := by
  apply eq_chord
  · rw [R.dist_send hx hy, R.dist_send (hx.chord hy t) hx, dist_chord_left]
  · rw [R.dist_send hx hy, R.dist_send (hx.chord hy t) hy, dist_chord_right]

theorem wholo_send {s : Set ℂ} {f : ℂ → A X} (hf : WHolo f s)
    (hc : ∀ z ∈ s, Caps 0 T (f z)) : WHolo (fun z => R.send (f z)) s where
  continuousOn := (R.continuousOn_send T).comp hf.continuousOn fun z hz => hc z hz
  center φ hφ hs u hu := by
    have hcirc (z : Circle) : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    let l : C(Circle, A X) := ⟨fun z => f (φ z),
      (hf.continuousOn.comp hφ.1 hs).comp_continuous continuous_subtype_val hcirc⟩
    rw [← hf.center φ hφ hs l (fun _ => rfl),
      R.send_wCenter l (fun z => hc _ (hs (hcirc z))) u (fun z => (hu z).symm)]

end Recenter
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.DiskCriterion
section

/-!
# Disk detection

The innovation/calibration property required of our ClosedPairs. If
the two-circle samples of a W-disk family are realized by arithmetic
constructions (expressed by hatching), and the centers are stable
on the minute scales, distances between such centers must agree
across packets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter CAT Calibration

namespace Pairing.ClosedPairs

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}

abbrev DiskFamily (f : SelectedScales p) (E : StateFamily f) (X : Rack) :=
  ∀ i s, ℂ → StateLimit (E i s) (X.post p (f.n i))

abbrev stills (w : Waist p) {X : Rack} (d : DiskFamily f E X) : Family f E X :=
  fun i s θ => d i s (Phase.shrink (w.S (f.n i)) θ.tip)

structure NiceDisk (H : ClosedPairs f w E) {X : Rack} (d : DiskFamily f E X) : Prop where
  hol : ∀ i s, WHolo (d i s) (Metric.closedBall 0 1)
  admissiblePair : H.admissiblePair X (stills w d)
  stable : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in f.V, ∀ s z,
    ‖z‖ ≤ Real.exp (-C * p.K (f.n i)) → dist (d i s z) (d i s 0) ≤ ε

def Detect (H : ClosedPairs f w E) : Prop :=
  ∀ {X : Rack} {d e : DiskFamily f E X}, H.NiceDisk d → H.NiceDisk e →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s t,
    |dist (d i s 0) (e i s 0) - dist (d i t 0) (e i t 0)| ≤ ε

end Pairing.ClosedPairs

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Extension
section

/-!
# Pairing with spectators

Approximation using auxiliary registers extends a class of paired families.
Iterated dilution on fresh registers removes dependence on the auxiliary
state to any prescribed tolerance at fixed calibration and normalization.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation Circuit CAT Calibration

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y Z U V : Rack}

namespace Act

abbrev id (f : SelectedScales p) (X : Rack) : Act f X X := fun _ _ _ => idG

abbrev par (d : Act f X U) (e : Act f Y V) : Act f (X.prod Y) (U.prod V) :=
  fun i s θ => (GateSystem.par (d i s θ) (e i s θ))

abbrev seq (d : Act f X Y) (e : Act f Y Z) : Act f X Z :=
  fun i s θ => (GateSystem.seq (d i s θ) (e i s θ))

end Act

namespace Perm

abbrev refl (X : Rack) : Perm X X := fun _ _ => .refl _

abbrev symm (e : Perm X Y) : Perm Y X := fun n b => (e n b).symm

abbrev trans (e : Perm X Y) (d : Perm Y Z) : Perm X Z :=
  fun n b => (e n b).trans (d n b)

abbrev prod (e : Perm X Y) (d : Perm U V) : Perm (X.prod U) (Y.prod V) :=
  fun n b => (e n b).prodCongr (d n b)

abbrev assoc (X Y Z : Rack) : Perm ((X.prod Y).prod Z) (X.prod (Y.prod Z)) :=
  fun _ _ => .prodAssoc ..

abbrev swap (X Y : Rack) : Perm (X.prod Y) (Y.prod X) :=
  fun _ _ => .prodComm ..

lemma sized (e : Perm X Y) (h : p.Sized X) : p.Sized Y :=
  h.fits.congr (.of_forall fun n => .of_forall fun b =>
    congrArg Nat.cast (Fintype.card_congr (e n b)))

end Perm

namespace Binds

lemma id : Binds f w X (fun _ _ => 1) (.id f X) :=
  ⟨.one, .of_forall fun _ _ _ => .of_forall fun _ => (MatrixHeight.run_one ..).symm⟩

lemma par {g : Program X} {h : Program Y} {d : Act f X X} {e : Act f Y Y}
    (hg : Binds f w X g d) (hh : Binds f w Y h e) :
    Binds f w (X.prod Y) (fun n b => PolyGate.par (g n b) (h n b)) (d.par e) := by
  refine ⟨hg.1.par hh.1, ?_⟩
  filter_upwards [hg.2, hh.2] with i hi hj s θ
  filter_upwards [hi s θ, hj s θ] with b hb hc
  rw [Act.par, MatrixIso.mat_par, hb, hc, PolyGate.par_val, MatrixHeight.run_kronecker]

lemma seq {g h : Program X} {d e : Act f X X}
    (hg : Binds f w X g d) (hh : Binds f w X h e) :
    Binds f w X (fun n b => h n b * g n b) (d.seq e) := by
  refine ⟨hh.1.mul hg.1, ?_⟩
  filter_upwards [hg.2, hh.2] with i hi hj s θ
  filter_upwards [hi s θ, hj s θ] with b hb hc
  rw [Act.seq, MatrixIso.mat_seq, hb, hc, Units.val_mul, MatrixHeight.run_mul]

lemma reindex {g : Program X} {d : Act f X X}
    (hg : Binds f w X g d) (e : Perm X Y) :
    Binds f w Y (fun n b => PolyGate.reindex (e n b) (g n b))
      ((e.symm.act f).seq (d.seq (e.act f))) := by
  refine ⟨hg.1.reindex e, hg.2.mono fun i hi s θ => (hi s θ).mono fun b hb => ?_⟩
  rw [Act.seq, Act.seq, MatrixIso.mat_seq, MatrixIso.mat_seq, hb, Perm.act, Perm.act,
    MatrixIso.mat_perm, MatrixIso.mat_perm, PolyGate.reindex_val, MatrixHeight.run_submatrix]
  exact (Equiv.reindex_pmat (e (f.n i) b) (e (f.n i) b) _).symm

end Binds

namespace Family

lemma run_pack (x : Family f E X) (y : Family f E Y)
    (d : Act f X U) (e : Act f Y V) :
    (x.pack y).run (d.par e) = (x.run d).pack (y.run e) :=
  funext fun _ => funext fun _ => funext fun _ => run_par ..

lemma run_id (x : Family f E X) : x.run (.id f X) = x :=
  funext fun _ => funext fun _ => funext fun _ => Circuit.Wires.run_id _

lemma perm_refl (x : Family f E X) : x.perm (.refl _) = x := by
  funext i s θ
  exact (congrArg (fun g => Circuit.Wiring.run g (x i s θ))
    MatrixIso.perm_idG.symm).trans (Circuit.Wires.run_id _)

lemma perm_prod (x : Family f E X) (y : Family f E Y)
    (e : Perm X U) (d : Perm Y V) :
    (x.pack y).perm (e.prod d) = (x.perm e).pack (y.perm d) := by
  funext i s θ
  exact (congrArg (fun g => Circuit.Wiring.run g ((Wiring.pack (x i s θ) (y i s θ))))
    (MatrixIso.perm_par (e (f.n i)) (d (f.n i))).symm).trans (run_par ..)

lemma perm_trans (x : Family f E X) (e : Perm X Y) (d : Perm Y Z) :
    x.perm (e.trans d) = (x.perm e).perm d := by
  funext i s θ
  exact (congrArg (fun g => Circuit.Wiring.run g (x i s θ))
    (MatrixIso.perm_seq (e (f.n i)) (d (f.n i))).symm).trans (run_seq ..)

lemma perm_assoc (x : Family f E X) (y : Family f E Y) (z : Family f E Z) :
    ((x.pack y).pack z).perm (.assoc X Y Z) = x.pack (y.pack z) :=
  funext fun _ => funext fun _ => funext fun _ => run_assoc ..

lemma perm_assoc_symm (x : Family f E X) (y : Family f E Y) (z : Family f E Z) :
    (x.pack (y.pack z)).perm (Perm.assoc X Y Z).symm = (x.pack y).pack z :=
  funext fun _ => funext fun _ => funext fun _ => run_inv_assoc ..

lemma perm_swap (x : Family f E X) (y : Family f E Y) :
    (x.pack y).perm (.swap _ _) = y.pack x :=
  funext fun _ => funext fun _ => funext fun _ => run_swap ..

lemma pack_cold :
    (cold f E X).pack (cold f E Y) = .cold f E (X.prod Y) :=
  funext fun _ => funext fun _ => funext fun _ => StateLimit.pack_cold ..

lemma chord_pack (x x' : Family f E X) (y y' : Family f E Y) (t) :
    (x.pack y).chord (x'.pack y') t = (x.chord x' t).pack (y.chord y' t) :=
  funext fun _ => funext fun _ => funext fun _ => Circuit.chord_pack ..

lemma chord_same (x : Family f E X) (t) : x.chord x t = x :=
  funext fun _ => funext fun _ => funext fun _ => CAT.chord_same ..

end Family

variable {ε δ : ℝ}

namespace Close

variable {x x' : Family f E X} {y y' : Family f E Y}

lemma pack_left (h : Close ε y y') (x : Family f E X) :
    Close ε (x.pack y) (x.pack y') :=
  ((Close.zero x).pack h).weaken (zero_add _).le

lemma fst (h : Close ε (x.pack y) (x'.pack y')) : Close ε x x' :=
  h.mono fun _ hi s θ => le_trans (le_of_sq_le_sq ?_ dist_nonneg) (hi s θ)
where finally
  rw [Family.pack, Family.pack, sq_pack]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma snd (h : Close ε (x.pack y) (x'.pack y')) : Close ε y y' :=
  h.mono fun _ hi s θ => le_trans (le_of_sq_le_sq ?_ dist_nonneg) (hi s θ)
where finally
  rw [Family.pack, Family.pack, sq_pack]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Close

namespace PairClass

/-- Closed ε-neighborhood of the class with an explicit witness. -/
def Thick (C : PairClass f w E) (ε : ℝ) {X : Rack} (x : Family f E X) : Prop :=
  ∃ y, C.admissiblePair X y ∧ Close ε x y

variable {C : PairClass f w E} {x x' : Family f E X} {y y' : Family f E Y}

namespace Thick

lemma zero (h : C.admissiblePair X x) : C.Thick 0 x := ⟨_, h, .zero _⟩

lemma weaken (h : C.Thick ε x) (le : ε ≤ δ) : C.Thick δ x :=
  let ⟨_, k, c⟩ := h
  ⟨_, k, c.weaken le⟩

lemma thick (h : C.Thick ε x) (hd : Close δ x' x) : C.Thick (δ + ε) x' :=
  let ⟨_, k, c⟩ := h
  ⟨_, k, hd.trans c⟩

lemma sized (h : C.Thick ε x) : p.Sized X := h.elim fun _ k => C.sized k.1

lemma bounded (h : C.Thick ε x) : ∃ b, Close b x (.cold f E X) :=
  let ⟨_, k, c⟩ := h
  let ⟨_, b⟩ := C.bounded k
  ⟨_, c.trans b⟩

lemma perm (h : C.Thick ε x) (e : Perm X Y) : C.Thick ε (x.perm e) :=
  let ⟨_, k, c⟩ := h
  ⟨_, C.perm e k, c.run _⟩

lemma run (h : C.Thick ε x) {d : Act f X X} (hd : Drives f w X d) :
    C.Thick ε (x.run d) :=
  let ⟨_, k, c⟩ := h
  ⟨_, C.run hd k, c.run _⟩

lemma pack (h : C.Thick ε x) (j : C.Thick δ y) : C.Thick (ε+δ) (x.pack y) :=
  let ⟨_, k, c⟩ := h
  let ⟨_, l, d⟩ := j
  ⟨_, C.pack k l, c.pack d⟩

lemma chord (h : C.Thick ε x) (j : C.Thick ε x') (t) : C.Thick ε (x.chord x' t) :=
  let ⟨_, k, c⟩ := h
  let ⟨_, l, d⟩ := j
  ⟨_, C.chord k l t, c.chord d t⟩

lemma pad (h : C.Thick ε x) (s : p.Sized Y) :
    C.Thick ε (x.pack (.cold f E Y)) :=
  (h.pack (.zero (C.cold s))).weaken (add_zero _).le

lemma assoc {z : Family f E Z} (h : C.Thick ε ((x.pack y).pack z)) :
    C.Thick ε (x.pack (y.pack z)) :=
  Family.perm_assoc .. ▸ h.perm (.assoc X Y Z)

lemma assoc' {z : Family f E Z} (h : C.Thick ε (x.pack (y.pack z))) :
    C.Thick ε ((x.pack y).pack z) :=
  Family.perm_assoc_symm .. ▸ h.perm (Perm.assoc X Y Z).symm

lemma tailSwap {z : Family f E Z} (h : C.Thick ε (x.pack (y.pack z))) :
    C.Thick ε (x.pack (z.pack y)) := by
  simpa only [Family.perm_prod, Family.perm_refl, Family.perm_swap] using
    h.perm (.prod (.refl X) (.swap Y Z))

lemma interlace {a : Family f E U} {b : Family f E V}
    (h : C.Thick ε ((x.pack a).pack (y.pack b))) :
    C.Thick ε ((x.pack y).pack (a.pack b)) := by
  -- x, (a, (y, b)) → x, ((y, b), a)
  have h := h.assoc.tailSwap
  have k : C.Thick ε (x.pack (y.pack (b.pack a))) := by
    simpa only [Family.perm_prod, Family.perm_refl, Family.perm_assoc] using
      h.perm (.prod (.refl X) (.assoc Y V U))
  exact k.assoc'.tailSwap

end Thick

/-- Paired to arbitrary precision with an extra cold rack. -/
def Pairs (C : PairClass f w E) (X : Rack) (x : Family f E X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : Rack, C.Thick ε (x.pack (.cold f E U))

namespace Pairs

lemma both (h : C.Pairs X x) (k : C.Pairs Y y) (he : 0 < ε) :
    ∃ U, C.Thick ε (x.pack (.cold f E U)) ∧ C.Thick ε (y.pack (.cold f E U)) := by
  obtain ⟨A, ha⟩ := h ε he
  obtain ⟨B, hb⟩ := k ε he
  refine ⟨A.prod B, ?_⟩
  rw [← Family.pack_cold]
  exact ⟨(ha.pad hb.sized.snd).assoc, (hb.pad ha.sized.snd).assoc.tailSwap⟩

lemma of_admissiblePair (h : C.admissiblePair X x) : C.Pairs X x :=
  fun _ he => ⟨X, ((Thick.zero h).pad (C.sized h)).weaken he.le⟩

lemma sized (h : C.Pairs X x) : p.Sized X :=
  let ⟨_, k⟩ := h 1 zero_lt_one
  k.sized.fst

lemma bounded (h : C.Pairs X x) : ∃ b, Close b x (.cold f E X) := by
  obtain ⟨A, k⟩ := h 1 zero_lt_one
  obtain ⟨b, hb⟩ := k.bounded
  rw [← Family.pack_cold] at hb
  exact ⟨b, hb.fst⟩

lemma pack (h : C.Pairs X x) (k : C.Pairs Y y) :
    C.Pairs (X.prod Y) (x.pack y) := by
  intro ε he
  obtain ⟨A, ha⟩ := h _ (half_pos he)
  obtain ⟨B, hb⟩ := k _ (half_pos he)
  refine ⟨A.prod B, ?_⟩
  rw [← Family.pack_cold]
  exact (ha.pack hb).interlace.weaken (add_halves _).le

lemma perm (h : C.Pairs X x) (e : Perm X Y) : C.Pairs Y (x.perm e) := by
  intro ε he
  obtain ⟨A, ha⟩ := h ε he
  refine ⟨A, ?_⟩
  simpa only [Family.perm_prod, Family.perm_refl] using ha.perm (.prod e (.refl A))

lemma run (h : C.Pairs X x) {d : Act f X X} (hd : Drives f w X d) :
    C.Pairs X (x.run d) := by
  intro ε he
  obtain ⟨A, ha⟩ := h ε he
  obtain ⟨g, hg⟩ := hd
  have hm : Drives f w (X.prod A) (d.par (.id f A)) := ⟨_, hg.par .id⟩
  refine ⟨A, ?_⟩
  simpa only [Family.run_pack, Family.run_id] using ha.run hm

lemma chord (h : C.Pairs X x) (k : C.Pairs X x') (t) : C.Pairs X (x.chord x' t) := by
  intro ε he
  obtain ⟨A, ha, hb⟩ := h.both k he
  exact ⟨A, by simpa only [Family.chord_pack, Family.chord_same] using ha.chord hb t⟩

end Pairs

/-! ## Dilution -/

private lemma diluteDist {R : Type*} [GateSystem R] {S : R → Type*} [Wires S]
    [∀ A, MetricSpace (S A)] [∀ A, CAT.Space (S A)] [IsometricGates S] [Nice S]
    {A : R} (y o : S A) (m : unitInterval) (half : (m:ℝ) = 1/2) :
    dist (CAT.chord ((Wiring.pack y o)) ((Wiring.pack o y)) m) ((Wiring.pack o o)) ≤ 3/4 * dist y o := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Circuit.chord_pack, sq_pack, dist_chord_right, dist_chord_left, half, dist_comm o y]
  linarith [sq_nonneg (dist y o)]

private lemma dilute (h : C.Thick ε (x.pack y)) {b : ℝ}
    (hy : Close b y (.cold f E Y)) :
    ∃ u : Family f E (Y.prod Y), C.Thick ε (x.pack u) ∧ Close (3/4*b) u (.cold f E _) := by
  let m : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have h₀ := (h.pad h.sized.snd).assoc
  have h₁ := h₀.chord h₀.tailSwap m
  rw [Family.chord_pack, Family.chord_same] at h₁
  refine ⟨_, h₁, ?_⟩
  rw [← Family.pack_cold]
  exact hy.mono fun i hi s θ => (diluteDist (y i s θ) _ m rfl).trans
    (mul_le_mul_of_nonneg_left (hi s θ) (by norm_num))

open scoped Topology

lemma Thick.cool (h : C.Thick ε (x.pack y)) (hd : 0 < δ) :
    ∃ U : Rack, C.Thick (δ + ε) (x.pack (.cold f E U)) := by
  obtain ⟨b, hb⟩ := h.bounded
  rw [← Family.pack_cold] at hb
  have iter (n : ℕ) : ∃ (Z : Rack) (z : Family f E Z),
      C.Thick ε (x.pack z) ∧ Close ((3/4)^n * b) z (.cold f E Z) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact ⟨Y, y, h, hb.snd⟩
    | succ n ih =>
      obtain ⟨Z, z, hz, cz⟩ := ih
      rw [pow_succ', mul_assoc]
      exact ⟨Z.prod Z, dilute hz cz⟩
  have lim : Tendsto (fun n : ℕ => (3/4)^n * b) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const b
  obtain ⟨n, hn⟩ := (lim.eventually (ge_mem_nhds hd)).exists
  obtain ⟨Z, z, hz, cz⟩ := iter n
  exact ⟨Z, hz.thick ((cz.weaken hn).symm.pack_left x)⟩

theorem excise {x : Family f E X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Y : Rack) (y : Family f E Y) (z : Family f E (X.prod Y)),
      C.Pairs (X.prod Y) z ∧ Close ε (x.pack y) z) :
    C.Pairs X x := by
  intro ε he
  have ht : 0 < ε/3 := by positivity
  obtain ⟨Y, y, z, hz, c⟩ := h _ ht
  obtain ⟨Z, k⟩ := hz _ ht
  obtain ⟨U, a⟩ := (k.thick (c.pack_right _)).assoc.cool ht
  exact ⟨U, a.weaken (by linarith)⟩

lemma fromShearMidpoint {x : Family f E X} {y : Family f E Y}
    {a b : Family f E (X.prod Y)} (ha : C.Pairs (X.prod Y) a) (hb : C.Pairs (X.prod Y) b)
    (t : unitInterval)
    (h : ∀ᶠ i in f.V, ∀ s θ, CAT.chord (a i s θ) (b i s θ) t = (Wiring.pack (x i s θ) (y i s θ))) :
    C.Pairs X x :=
  excise fun _ e => ⟨Y, y, _, ha.chord hb t,
    h.mono fun _ i s θ => le_trans (dist_eq_zero.mpr (i s θ).symm).le e.le⟩

/-- Remaining condition: pairing GHZ families. -/
def PairsDyadic (C : PairClass f w E) : Prop :=
  ∀ {X}, p.Sized X → (∀ᶠ n in p.U, (X n).Dyadic) → ∀ a b : ℕ → ℝ,
    (∃ D, ∀ᶠ n in p.U, a n ≤ b n ∧ (X.post p n).rate * ((a n)^2 + (b n)^2) ≤ D) →
    C.Pairs X (.ghz f E X a b)

def closePairs (C : PairClass f w E) (pairsDyadic : PairsDyadic C) : ClosedPairs f w E where
  admissiblePair := C.Pairs
  sized := Pairs.sized
  bounded := Pairs.bounded
  cold h := Pairs.of_admissiblePair (C.cold h)
  pack := Pairs.pack
  perm e _ h := h.perm e
  run d h := h.run d
  chord := Pairs.chord
  ghz := pairsDyadic
  excise := excise

end PairClass

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Width
section

/-!
# Window widths for pairing

Apply the analytic nil-window test with two sampled radii, relative
log-gap `S/5`; points are stable well inside log-radius `C*K`.

The width of a window is narrow on the inner scale for damping.
But many windows cover the available mode bandwidth with gain, since
`K/S` is smaller than slack `h` by a power factor.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing
open Filter Presentation Calibration
open scoped Topology Matrix.Norms.L2Operator

variable {p : Plan}

namespace Width

def blocks (p : Plan) (n : ℕ) : ℕ := ⌈p.h n ^ 2⌉₊

instance (n) : NeZero (blocks p n) := ⟨(Nat.ceil_pos.mpr (pow_pos (p.h_pos n) _)).ne'⟩

lemma blocks_large : ∀ᶠ n in p.U, 4 ≤ blocks p n := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop 2)] with n hn
  have : (4:ℝ) ≤ (blocks p n : ℝ) := le_trans (by nlinarith) (Nat.le_ceil (p.h n ^ 2))
  exact_mod_cast this

lemma blocks_le (n : ℕ) : (blocks p n : ℝ) ≤ 2 * p.h n ^ 3 := by
  refine (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans ?_
  have h := (p.one_lt_h n).le
  linarith [one_le_pow₀ (n:=2) h, pow_le_pow_right₀ h (by decide : 2 ≤ 3)]

variable (w : Waist p)

def rate (n : ℕ) : ℝ := (w.S n * p.h n)⁻¹

def span (n b : ℕ) : ℕ := ⌈rate w n / p.t n b⌉₊

lemma rate_pos (n : ℕ) : 0 < rate w n :=
  inv_pos.mpr (mul_pos (w.S_pos n) (p.h_pos n))

instance (n b : ℕ) : NeZero (span w n b) :=
  ⟨(Nat.ceil_pos.mpr (div_pos (rate_pos w n) (p.t_pos n b))).ne'⟩

lemma le_span (n b : ℕ) :
    rate w n ≤ p.t n b * span w n b :=
  (div_le_iff₀' (p.t_pos ..)).mp (Nat.le_ceil _)

lemma span_limit (n : ℕ) :
    Tendsto (fun b => p.t n b * span w n b) cloud (𝓝 (rate w n)) := by
  have up : Tendsto (fun b => rate w n + p.t n b) cloud (𝓝 (rate w n)) := by
    simpa using (tendsto_const_nhds (x := rate w n)).add (p.t_small n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (le_span w n) (fun b => ?_)
  calc
    _ ≤ _ * (_ + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
      (div_pos (rate_pos w n) (p.t_pos n b)).le).le (p.t_pos ..).le
    _ = rate w n + p.t n b := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (p.t_pos ..).ne']

lemma span_fits : p.Fits (fun n b => span w n b) := by
  refine ⟨1, .of_forall fun n => ?_⟩
  have lim : Tendsto (fun b => p.t n b ^ 2 * p.K n ^ 2 * (span w n b : ℝ)) cloud (𝓝 0) := by
    have h := ((p.t_small n).mul_const (p.K n ^ 2)).mul (span_limit w n)
    rw [zero_mul, zero_mul] at h
    exact h.congr (fun _ => by ring)
  refine (lim.eventually (ge_mem_nhds zero_lt_one)).mono fun b hb => le_trans ?_ hb
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rate_tiny :
    Tendsto (fun n => rate w n * p.K n) p.U (𝓝 0) := by
  have slack : 0 < w.β + p.a - 1 := by linarith [w.lower]
  have lim : Tendsto (fun n => p.K n ^ (w.β + p.a - 1)) p.U atTop :=
    (tendsto_rpow_atTop slack).comp p.K_grows
  refine lim.inv_tendsto_atTop.congr fun n => ?_
  simp only [Real.rpow_sub (p.K_pos _), Real.rpow_add (p.K_pos _), Real.rpow_one,
    Pi.inv_apply, inv_div, rate, Waist.S, Plan.h]
  rw [div_eq_mul_inv, mul_comm]

lemma narrow {δ} (hd : 0 < δ) (c : ℝ) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      p.t n b * span w n b * (c * p.K n) ≤ δ := by
  have ht := (rate_tiny w).mul_const c
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
  rw [mul_right_comm, mul_assoc] at hn
  exact ((span_limit w n).mul_const _).eventually (ge_mem_nhds hn)

abbrev total (n b : ℕ) : ℕ := blocks p n * span w n b

lemma gain (n b : ℕ) :
    p.h n ≤ p.t n b * total w n b * w.S n := by
  calc
    p.h n = p.h n ^ 2 * rate w n * w.S n := by
      rw [rate]; field_simp [(w.S_pos n).ne', (p.h_pos n).ne']
    _ ≤ blocks p n * (p.t n b * span w n b) * w.S n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.le_ceil _) (le_span w n b) (rate_pos w n).le (Nat.cast_nonneg _))
        (w.S_pos n).le
    _ = _ := by rw [total, Nat.cast_mul, mul_left_comm]

lemma long_enough (c : ℝ) :
    ∀ᶠ n in p.U, ∀ b,
      c ≤ p.t n b * total w n b * (w.S n / 5) := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop (c*5))] with n hn b
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by norm_num)).mpr (hn.trans (gain w n b))

lemma lanes_small {R α} (hR : 0 ≤ R) (ha : 0 < α) :
    ∀ᶠ n in p.U, ∀ b,
      (lanes w R n b : ℝ) ≤ α * total w n b := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop (R / α))] with n hn b
  apply (mul_le_mul_iff_right₀ (mul_pos (p.t_pos n b) (w.S_pos n))).mp
  refine (lanes_le w hR n b).trans ?_
  nlinarith only [(div_le_iff₀ ha).mp (hn.trans (gain w n b))]

end Width

/-! ## Width and analytic bounds on program gates -/

variable {w : Waist p} {f : SelectedScales p} {X : Rack}

abbrev via (f : SelectedScales p) (X : Rack) (g : Program X) (i : f.I) (s : p.P) (b : ℕ) :
    PolyGate (X (f.n i) b) :=
  PolyGate.conj (f.σ i s b) (g (f.n i) b)

/-- Bounds on a polynomial gate on the closed disk. -/
structure Bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (t d : ℝ) (g : PolyGate ι) : Prop where
  degree : ∀ i j, ((g.val i j).natDegree : ℝ) ≤ d
  norm (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(eval z g).val‖ ≤ Real.exp (1 / t)

def Scene (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X)
    (α : ℝ) (i : f.I) (s : p.P) : Prop :=
  ∀ᶠ b in cloud,
    Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b) ∧
    Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b)⁻¹

private lemma Usable.bound {g : Program X} (hg : Usable w X g) (hf : f.Focus)
    {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in cloud,
      Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b) := by
  obtain ⟨R, hR, hpay⟩ := ((eventually_ge_atTop 0).and hg.fare).exists
  have he := hf.choose
    (fun n b v c => MatrixHeight.LocalPolyBound v (lanes w R n b) c (g n b).val)
    (tariff_cheap p R) (hpay.mono fun _ hn => hn.mono fun _ hb => hb.1)
  filter_upwards [he, f.eventually (Width.lanes_small w hR ha)] with i hi hl s
  filter_upwards [hi s] with b hb
  obtain ⟨x, _, hc, hx⟩ := hb
  constructor
  · intro j k
    exact le_trans (Nat.cast_le.mpr
      ((PolyGate.natDegree_conj_le ..).trans (hx.degree j k))) (hl b)
  · intro z hz
    rw [via, PolyGate.eval_conj]
    apply (hx.arch z hz).trans
    rw [Real.exp_le_exp, le_div_iff₀' (p.t_pos ..)]
    exact hc.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (p.one_lt_h _).le) |>.trans_eq (by norm_num))

lemma Usable.scene {g : Program X} (hg : Usable w X g) (hf : f.Focus)
    {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in f.V, ∀ s, Scene f w X g α i s := by
  filter_upwards [hg.bound hf ha, hg.inv.bound hf ha] with i hi hj s
  exact (hi s).and (hj s)

abbrev evalAt (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X)
    (i : f.I) (s : p.P) (θ : Phases) (b : ℕ) :=
  eval (Phase.z (w.S (f.n i)) (θ b)) (via f X g i s b)

def Matches (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X) (d : Act f X X)
    (i : f.I) (s : p.P) : Prop :=
  ∀ θ, ∀ᶠ b in cloud, (d i s θ).mat b = (evalAt f w X g i s θ b).val

lemma Binds.agreement {g : Program X} {d : Act f X X} (h : Binds f w X g d) :
    ∀ᶠ i in f.V, ∀ s, Matches f w X g d i s :=
  h.2.mono fun _ hi s θ => (hi s θ).mono fun _ hb => hb.trans (PolyGate.eval_conj ..).symm

lemma Drives.norm {d : Act f X X} (h : Drives f w X d) (hf : f.Focus) :
    ∀ᶠ i in f.V, ∀ s θ, ∀ᶠ b in cloud,
      ‖(d i s θ).mat b‖ ≤ Real.exp (1 / p.t (f.n i) b) ∧
      ‖(d i s θ).back b‖ ≤ Real.exp (1 / p.t (f.n i) b) := by
  obtain ⟨g, hg⟩ := h
  filter_upwards [hg.agreement, hg.1.scene hf zero_lt_one] with i hi hj s θ
  filter_upwards [hi s θ, hj s] with b hb hc
  have he : (d i s θ).back b = (evalAt f w X g i s θ b)⁻¹.val :=
    left_inv_eq_right_inv ((d i s θ).backward b) (by rw [hb]; exact Units.mul_inv _)
  rw [he, hb]
  have hz := Phase.norm_z_le_one (w.S_pos (f.n i)).le (θ b)
  exact ⟨hc.1.norm _ hz, hc.2.norm _ hz⟩

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Recenter.Flow
section

/-!
# Flow and split for recentering

Products place the young coordinate before the old coordinate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

open StateSpace Broadcast Circuit CAT Filter
open scoped NNReal Topology

section
variable {Z : Type*} [MetricSpace Z]

def idle (x : Z) : Ray Z where
  path _ := x
  speed := 0
  dist_eq _ _ := by simp

lemma idle_bus (x y : Z) : (idle x).bus y = 0 :=
  tendsto_nhds_unique ((idle x).tendsto_bus y) (by simp [idle])

lemma idle_flow [Space Z] [CompleteSpace Z] (x y : Z) (t : ℝ≥0) :
    (idle x).flow t y = y := by
  rw [eq_comm, ← dist_eq_zero, (idle x).dist_flow]
  simp [idle]

end

variable (B : Broadcast) (X : Type) [Alphabet X]

/-! ## Opposite rays -/

def heat : Ray (B X) where
  path t := B.ghz X 0 t
  speed := √(width X)
  dist_eq s t := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp
    rw [B.dist_ghz_sq X s.coe_nonneg t.coe_nonneg, mul_pow, Real.sq_sqrt (width_nonneg _)]
    simp [NNReal.dist_eq]

def gold : Ray (B.Late (B.young X)) := (heat B X).map B.isometry_still

def r : Ray (B.Late ((GateSystem.pair (B.young X) (B.old X)))) :=
  (idle (gold B X 0)).pack (B.ancLine X).neg

lemma r_speed : (r B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (r B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  simp [r, idle]

lemma r_apply (s : ℝ≥0) :
    r B X s = (Wiring.pack (gold B X 0) (B.anc X (-s : ℝ))) := rfl

variable [AddCommGroup X]

/-- From X,P to Y,X coordinates: Y=X+P. -/
def g : (GateSystem.Gate (GateSystem.pair (B.old X) (B.young X)) (GateSystem.pair (B.young X) (B.old X))) :=
  (GateSystem.seq (B.keyG Equiv.addLeft) swapG)

def c : Ray (B.Late ((GateSystem.pair (B.young X) (B.old X)))) :=
  ((idle (B.anc X 0)).pack (gold B X)).map (isometry_run (g B X))

lemma c_speed : (c B X).speed = √(width X) := by
  apply (sq_eq_sq₀ (c B X).speed_nonneg (Real.sqrt_nonneg _)).mp
  change ((idle _).pack (gold B X)).speed ^ 2 = _
  rw [Ray.pack_speed_sq]
  simp only [idle, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rfl

/-- The two rays are opposite. -/
lemma opposite (s : ℝ≥0) :
    dist (r B X s) (c B X s) = (s+s : ℝ) * √(width X) := by
  rw [r_apply]
  change dist ((Wiring.pack _ _)) (run (g B X) ((Wiring.pack _ _))) = _
  rw [g, run_seq, ← run_swap _ (gold B X 0), dist_run]
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (width_nonneg X)]
  apply tendsto_nhds_unique
    ((((B.lim_anc X (-s : ℝ)).pack (B.lim_still (heat B X 0))).dist
      (((B.lim_anc X 0).pack (B.lim_still (heat B X s))).run _)).pow 2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_bottom (-s : ℝ), eventually_bottom 0] with n hs h
  simpa only [sub_neg_eq_add] using! (B.dist_cross_sq X Equiv.addLeft
    (fun p => (Equiv.addRight p).bijective)
    h le_rfl hs (neg_nonpos.mpr s.coe_nonneg) s.coe_nonneg).symm

lemma bus_sum (x : B.Late ((GateSystem.pair (B.young X) (B.old X)))) :
    0 ≤ (r B X).bus x + (c B X).bus x := by
  refine ge_of_tendsto' (((r B X).tendsto_bus x).add ((c B X).tendsto_bus x)) fun s => ?_
  rw [r_speed, c_speed, ← mul_add]
  refine mul_nonneg (Real.sqrt_nonneg _) ?_
  have h := dist_triangle (r B X s) x (c B X s)
  rw [opposite, dist_comm _ x] at h
  linarith

/-! ## Shear algebra -/

-- On Y,X + fresh X': S adds X into X', U subtracts X' from X.
-- L adds X' into Y, j adds X into Y.

def pairG (p : Equiv.Perm (X × X)) : (GateSystem.Gate (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X)) (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X))) :=
  let old := (GateSystem.seq (B.oldZip X X) (GateSystem.seq (B.oldPerm p) (invG (B.oldZip X X))))
  (GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG old) (invG assocG)))

def S : (GateSystem.Gate (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X)) (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X))) := pairG B X (byKey Equiv.addLeft)

def U : (GateSystem.Gate (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X)) (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X))) := pairG B X ((GateSystem.seq (swapG (A := X) (B := X)) (GateSystem.seq (shear (id : X → X)) swapG)))

def L : (GateSystem.Gate (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X)) (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X))) :=
  (GateSystem.seq swapG (GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par (B.keyG Equiv.addLeft) idG) (GateSystem.seq assocG swapG))))

def j : (GateSystem.Gate (GateSystem.pair (B.young X) (B.old X)) (GateSystem.pair (B.young X) (B.old X))) := (GateSystem.seq swapG (g B X))

def j₃ : (GateSystem.Gate (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X)) (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X))) := (GateSystem.par (j B X) idG)

def changeG : (GateSystem.Gate (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X)) (GateSystem.pair (GateSystem.pair (B.young X) (B.old X)) (B.old X))) :=
  (GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG swapG) (invG assocG)))

lemma js : (GateSystem.seq (j₃ B X) (S B X)) = (GateSystem.seq (S B X) (j₃ B X)) := rfl

lemma ju : (GateSystem.seq (j₃ B X) (U B X)) = (GateSystem.seq (U B X) (GateSystem.seq (L B X) (j₃ B X))) := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change X at x y a
  change (x + y : X) = x - a + (a + y)
  abel

lemma sl : (GateSystem.seq (S B X) (L B X)) = (GateSystem.seq (L B X) (GateSystem.seq (S B X) (j₃ B X))) := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change X at x y a
  exact add_assoc x a y

lemma usu : (GateSystem.seq (U B X) (GateSystem.seq (S B X) (U B X))) =
    (GateSystem.seq (GateSystem.par idG ((B.oldPerm (Equiv.neg X)))) (changeG B X)) := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨y, x⟩, a⟩
  change X at x y a
  change ((y, x-a-(x-a+a)), x-a+a) = ((y, -a), x)
  rw [sub_add_cancel, sub_right_comm, sub_self, zero_sub]

lemma L_fix (t : ℝ≥0) (x : B.Late (B.old X)) :
    run (L B X) ((Wiring.pack (((Wiring.pack (gold B X t) x))) (B.anc X t))) =
      (Wiring.pack (((Wiring.pack (gold B X t) x))) (B.anc X t)) := by
  have h : run (B.keyG Equiv.addLeft) ((Wiring.pack (B.anc X t) (gold B X t))) = _ :=
    B.run_keyG _ t.coe_nonneg le_rfl
  rw [L, run_seq, run_swap, run_seq, run_inv_assoc, run_seq, run_par, run_id, h, run_seq,
    run_assoc, run_swap]
  rfl

variable {B X} {A : StateSpace} (m : B.LimitEmbedding A)

omit [AddCommGroup X] in
lemma pairG_fix {p : Equiv.Perm (X × X)} {x y : A X}
    (h : run p ((Wiring.pack x y)) = (Wiring.pack x y)) (w : B.Late (B.young X)) :
    run (pairG B X p) ((Wiring.pack (((Wiring.pack w (m.put x)))) (m.put y))) =
      (Wiring.pack (((Wiring.pack w (m.put x)))) (m.put y)) := by
  unfold pairG
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_seq, ← m.put_pack,
    run_seq, ← m.put_run, h, m.put_pack, run_inv, run_inv_assoc]

lemma S_fix {x : A X} (hx : Lower 0 x) (w : B.Late (B.young X)) :
    run (S B X) ((Wiring.pack (((Wiring.pack w (m.put x)))) (B.anc X 0))) = (Wiring.pack (((Wiring.pack w (m.put x)))) (B.anc X 0)) := by
  rw [← m.put_anchor]
  exact pairG_fix m (hx _) w

lemma U_fix {x : A X} {v : ℝ} (hx : Upper v x) (w : B.Late (B.young X)) :
    run (U B X) ((Wiring.pack (((Wiring.pack w (m.put x)))) (B.anc X v))) = (Wiring.pack (((Wiring.pack w (m.put x)))) (B.anc X v)) := by
  rw [← m.put_anchor]
  apply pairG_fix
  rw [run_seq, run_swap, run_seq, hx, run_swap]

def z (t : ℝ≥0) (x : A X) : B.Late (GateSystem.pair (B.young X) (B.old X)) :=
  run (g B X) ((Wiring.pack (m.put x) (gold B X t)))

def y (t : ℝ≥0) (x : A X) : B.Late (GateSystem.pair (B.young X) (B.old X)) := (r B X).flow t (z m t x)

lemma z_extra (t : ℝ≥0) (x : A X) (v : ℝ) :
    (Wiring.pack (z m t x) (B.anc X v)) =
      run (j₃ B X) ((Wiring.pack (((Wiring.pack (gold B X t) (m.put x)))) (B.anc X v))) := by
  rw [j₃, run_par, run_id, j, run_seq, run_swap]
  rfl

variable {x : A X} {t : ℝ≥0}

lemma S_z (hx : Lower 0 x) (t : ℝ≥0) :
    run (S B X) ((Wiring.pack (z m t x) (B.anc X 0))) = (Wiring.pack (z m t x) (B.anc X 0)) := by
  rw [z_extra, ← run_seq, js, run_seq, S_fix m hx]

lemma U_z (hx : Upper t x) :
    run (U B X) ((Wiring.pack (z m t x) (B.anc X t))) = (Wiring.pack (z m t x) (B.anc X t)) := by
  rw [z_extra, ← run_seq, ju, run_seq, U_fix m hx, run_seq, L_fix]

/-- At initial temperature the label change is free (for change-of-law estimate). -/
lemma z_initial (hx : Lower 0 x) :
    z m 0 x = (Wiring.pack (gold B X 0) (m.put x)) := by
  have h := congrArg (fun p => run p ((Wiring.pack (((Wiring.pack (gold B X 0) (m.put x)))) (B.anc X 0)))) (sl B X)
  have hl := L_fix B X 0 (m.put x)
  rw [NNReal.coe_zero] at hl
  rw [run_seq, S_fix m hx, hl, run_seq, hl, run_seq, S_fix m hx, ← z_extra] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## Computation after flowing -/

lemma fresh_flow (B : Broadcast) (X : Type) [Alphabet X] (t : ℝ≥0) :
    (B.ancLine X).neg.flow t (B.anc X t) = B.anc X 0 := by
  rw [← (B.ancLine X).shift_neg, ← ancLine_apply, Line.shift_line]
  simp

section
variable [StateSpace.Facts]

include m in
lemma U_r (s : ℝ≥0) (v : ℝ) (hv : -↑s ≤ v) :
    run (U B X) ((Wiring.pack (r B X s) (B.anc X v))) = (Wiring.pack (r B X s) (B.anc X v)) := by
  rw [r_apply, ← m.put_anchor _ (-↑s)]
  exact U_fix m (A.caps_anchor le_rfl hv).upper _

lemma U_y (hx : Upper t x) :
    run (U B X) ((Wiring.pack (y m t x) (B.anc X 0))) = (Wiring.pack (y m t x) (B.anc X 0)) := by
  let r' := (r B X).pack (B.ancLine X).neg
  have he : r'.map (isometry_run (U B X)) = r' := Ray.ext fun s => U_r m s _ le_rfl
  have hf := r'.flow_map (isometry_run (U B X)) t ((Wiring.pack (z m t x) (B.anc X t)))
  rw [he, U_z m hx, Ray.flow_pack, fresh_flow] at hf
  exact hf.symm

lemma US_y (hx : Upper t x) :
    run (U B X) (run (S B X) ((Wiring.pack (y m t x) (B.anc X 0)))) =
      run (changeG B X) ((Wiring.pack (y m t x) (B.anc X 0))) := by
  have h := congrArg (fun p => run p ((Wiring.pack (y m t x) (B.anc X 0)))) (usu B X)
  rw [run_seq, U_y m hx, run_seq, run_seq, run_par, run_id, run_anc] at h
  exact h

lemma bus_S_y (hx : Upper t x) :
    ((r B X).pack (idle (B.anc X 0))).bus
      (run (S B X) ((Wiring.pack (y m t x) (B.anc X 0)))) = 0 := by
  let r' := (r B X).pack (idle (B.anc X 0))
  have he : r'.map (isometry_run (U B X)) = r' :=
    Ray.ext fun s => U_r m s _ (neg_nonpos.mpr s.coe_nonneg)
  let fresh := (idle ((Wiring.pack (gold B X 0) (B.anc X 0)))).pack (B.ancLine X).neg
  have hr : fresh.map (isometry_run (changeG B X)) = r' := by
    refine Ray.ext fun s => ?_
    change run (changeG B X) ((Wiring.pack (((Wiring.pack _ _))) _)) = _
    rw [changeG, run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_inv_assoc]
    rfl
  change r'.bus _ = 0
  rw [← r'.bus_map (isometry_run (U B X)), he, US_y m hx, ← hr, fresh.bus_map,
    Ray.bus_pack, idle_bus, ← ancLine_apply, Line.neg_bus, zero_mul, zero_add]

end

lemma c_z (t : ℝ≥0) (x : A X) : (c B X).bus (z m t x) = -t * (r B X).speed ^ 2 := by
  rw [c, z, Ray.bus_map, Ray.bus_pack, idle_bus, zero_add, Ray.bus_ray, r_speed]
  rfl

variable [StateSpace.Facts]

/-- Shearing the would-be result preserves the distance allowance and has
Busemann value zero via swap, so is itself the precise flow. -/
lemma S_y (hx : Caps 0 t x) :
    run (S B X) ((Wiring.pack (y m t x) (B.anc X 0))) = (Wiring.pack (y m t x) (B.anc X 0)) := by
  let r' := (r B X).pack (idle (B.anc X 0))
  have hs : r'.speed = (r B X).speed := by
    apply (sq_eq_sq₀ r'.speed_nonneg (r B X).speed_nonneg).mp
    simp [r', idle]
  have hf : r'.flow t ((Wiring.pack (z m t x) (B.anc X 0))) = (Wiring.pack (y m t x) (B.anc X 0)) := by
    rw [Ray.flow_pack, idle_flow]
    rfl
  refine Eq.trans (r'.eq_flow ?_ ?_) hf
  · rw [hs, ← S_z m hx.lower t, dist_run, dist_pack_right, y, Ray.dist_flow]
  · rw [hs]
    unfold r'
    rw [bus_S_y m hx.upper, Ray.bus_pack, idle_bus, add_zero, sub_eq_add_neg,
      ← neg_mul, ← c_z m t x]
    exact bus_sum ..

/-- The exact spectator split. -/
lemma splits (hx : Caps 0 t x) :
    ∃ a, y m t x = (Wiring.pack a (B.anc X 0)) := by
  have h := US_y m hx.upper
  rw [S_y m hx, U_y m hx.upper, changeG] at h
  obtain ⟨a, h'⟩ := Saturated.split (y m t x) (B.anc X 0)
  rw [← h, dist_self, dist_le_zero] at h'
  exact ⟨a, h'⟩

lemma r_y (hx : Caps 0 t x) : (r B X).bus (y m t x) = 0 := by
  obtain ⟨a, h⟩ := splits m hx
  rw [h, r, Ray.bus_pack, idle_bus, ← ancLine_apply, Line.neg_bus, zero_mul, zero_add]

lemma recover (hx : Caps 0 t x) :
    z m t x = (c B X).flow t (y m t x) := by
  apply Ray.eq_flow
  · rw [dist_comm, y, Ray.dist_flow, r_speed, c_speed]
  · have h := bus_sum B X (y m t x)
    rw [r_y m hx, zero_add] at h
    rw [c_z, r_speed, c_speed]
    linarith

lemma r_z (hx : Caps 0 t x) : (r B X).bus (z m t x) = t * (r B X).speed ^ 2 :=
  sub_eq_zero.mp (by rw [← Ray.bus_flow]; exact r_y m hx)

lemma persists (hx : Caps 0 t x) (s : ℝ≥0) :
    y m (t+s) x = y m t x := by
  have hx' : Caps 0 ↑(t+s) x := hx.mono le_rfl (by simp)
  have h : z m t x = (r B X).flow s (z m (t+s) x) := by
    apply Ray.eq_flow
    · rw [z, z, dist_run, dist_pack_left, (gold B X).dist_eq, r_speed]
      rw [show dist (t+s) t = s by simp [NNReal.dist_eq]]
      exact le_rfl
    · rw [r_z m hx, r_z m hx', NNReal.coe_add, add_mul, add_sub_cancel_right]
  rw [y, y, h, ← Ray.flow_add, add_comm s]

/-! ## Map -/

lemma exists_out (x : A X) :
    ∃ a, ∀ t : ℝ≥0, Caps 0 t x → y m t x = (Wiring.pack a (B.anc X 0)) := by
  by_cases h : ∃ t : ℝ≥0, Caps 0 t x
  · obtain ⟨t, ht⟩ := h
    obtain ⟨a, e⟩ := splits m ht
    exact ⟨a, fun u hu => by rw [← persists m hu t, add_comm, persists m ht, e]⟩
  · exact ⟨gold B X 0, fun u hu => (h ⟨u, hu⟩).elim⟩

def post (x : A X) : B.Late (B.young X) := (exists_out m x).choose

lemma split (hx : Caps 0 t x) : y m t x = (Wiring.pack (post m x) (B.anc X 0)) :=
  (exists_out m x).choose_spec t hx

lemma iso {x' : A X} (hx : Caps 0 t x) (hx' : Caps 0 t x') :
    dist (post m x) (post m x') = dist x x' := by
  rw [← dist_pack_right _ _ (B.anc X 0), ← split m hx, ← split m hx',
    show dist x x' = dist (z m t x) (z m t x') by simp [z]]
  apply le_antisymm
  · exact (r B X).dist_flow_le ..
  · rw [recover m hx, recover m hx']
    exact (c B X).dist_flow_le ..

end OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Realization
section

/-!
# Calibration venue

The context for specializing arithmetic diagrams: given a foam,
engines and a family of transmissions, we aim at a séance on this
venue (seeing positive-primitive correspondences between packets).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open DiskDiagram Pairing

variable {p : Plan}

abbrev SelectedScales.venue (f : SelectedScales p) (A : f.I → p.P → StateSpace) : DiagramScale f.I p.P where
  toScale := f.scale
  k := f.n
  arena s i := A i s

abbrev SelectedScales.lens (f : SelectedScales p) (w : Waist p) : Lens f.I where
  Phase := Phase
  sample i := Phase.shrink (w.S (f.n i))
  mem i q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Phase.norm_shrink_le_one (w.S_pos _).le q
  tiny i C := Real.exp (-C * p.K (f.n i))
  anti i := fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (p.K_pos _).le)

abbrev Relay (f : SelectedScales p) (E : StateFamily f)
    (B : f.I → p.P → Broadcast) (A : f.I → p.P → StateSpace) :=
  ∀ i s, Transmission (E i s) (p.pattern (f.n i)) (B i s) (A i s)

end OAI.NumberTheory.Transcendence.Schanuel.Calibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Record
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Transmission

open StateSpace CAT Circuit

variable [Recenter.Laws]

section

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
  {B : Broadcast} {A : StateSpace}
  (T : Transmission E P B A)
  {X Y : Type} [Alphabet X] [AddCommGroup X] [Alphabet Y] [AddCommGroup Y]
  {u : ℝ}

def record (x : A X) : StateLimit E (P.block X) :=
  T.toLink.glow (T.recenter.send x)

lemma dist_record {x y : A X} (hx : Caps 0 u x) (hy : Caps 0 u y) :
    dist (T.record x) (T.record y) * √(Real.log P.k) = dist x y :=
  (T.toLink.dist_glow _ _).trans (T.recenter.dist_send hx hy)

lemma dist_record_sq {x y : A X} (hx : Caps 0 u x) (hy : Caps 0 u y) :
    dist (T.record x) (T.record y) ^ 2 = (Real.log P.k)⁻¹ * dist x y ^ 2 := by
  rw [← div_eq_inv_mul, eq_div_iff P.log_pos.ne', ← T.dist_record hx hy, mul_pow,
    Real.sq_sqrt P.log_pos.le]

lemma record_anchor (X : Type) [Alphabet X] [AddCommGroup X] {t : ℝ} (ht : 0 ≤ t) :
    T.record (A.anchor X t) = StateLimit.pure E (P.ghz E X 0 t) := by
  rw [record, T.recenter.send_anchor X ht, T.toLink.glow_still_ghz ht]

lemma record_pack {x : A X} {y : A Y} (hx : Caps 0 u x) (hy : Caps 0 u y) :
    T.record (X := X × Y) ((Wiring.pack x y)) = run (P.zip X Y) ((Wiring.pack (T.record x) (T.record y))) := by
  unfold record
  rw [T.recenter.send_pack hx hy, T.toLink.glow_pack]

lemma record_run [Facts] {x : A X} (hx : Caps 0 u x) (e : X ≃+ Y) :
    T.record (run e.toEquiv x) = run (P.embed e.toEquiv) (T.record x) := by
  unfold record
  rw [T.recenter.send_run hx, T.toLink.glow_run]

lemma record_chord [Facts] {x y : A X} (hx : Caps 0 u x) (hy : Caps 0 u y) (t : unitInterval) :
    T.record (chord x y t) = chord (T.record x) (T.record y) t := by
  unfold record
  rw [T.recenter.send_chord hx hy, T.toLink.glow_chord]

lemma wholo_record {s : Set ℂ} {f : ℂ → A X} (hf : WHolo f s)
    (hc : ∀ z ∈ s, Caps 0 u (f z)) :
    WHolo (fun z => T.record (f z)) s :=
  (T.recenter.wholo_send hf hc).map T.toLink.wMap_glow

lemma dist_run_record_le {x : A X} {y : A Y} (hx : Caps 0 u x) (hy : Caps 0 u y) (f : X ≃ Y) :
    dist (run (P.embed f) (T.record x)) (T.record y) * √(Real.log P.k) ≤
      dist (run f x) y + 2*u*√(width ↥(Set.range fun p : X × X => f (p.1+p.2)-f p.1-f p.2)) := by
  unfold record
  rw [← T.toLink.glow_run, T.toLink.dist_glow]
  exact T.recenter.run_estimate hx hy f

end

open Calibration Presentation

variable {p : Plan} {n : ℕ} {E : ThermalSystem (p.sky n)} {B : Broadcast} {A : StateSpace}
    (T : Transmission E (p.pattern n) B A)

/-- Natural for relabelings, even after reading the record on concrete bands. -/
lemma readout_record_run [Facts] (X : ℕ → Type) [∀ k, Alphabet (X k)]
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] [∀ k, Nonempty (X k)]
    [AddCommGroup (X n)] {u : ℝ} {x : A (X n)} (hx : Caps 0 u x) (e : X n ≃+ X n) :
    run (p.readout X n) (T.record (run e.toEquiv x)) =
      run (MatrixIso.perm (fun b => Equiv.arrowCongr (.refl (Calibration.Site b)) e.toEquiv))
        (run (p.readout X n) (T.record x)) := by
  rw [T.record_run hx, ← run_seq, ← run_seq]
  rw [Pattern.embed, Plan.readout, MatrixIso.perm_seq, MatrixIso.perm_seq]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Transmission

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Recenter.Construction
section

/-!
# Properties of the recentering
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

open StateSpace Broadcast Circuit CAT Filter
open scoped NNReal Topology

/-! ## Change of law estimate -/

lemma slope {Z : Type*} [MetricSpace Z] [Space Z] (p q : Ray Z)
    (C d : ℝ) (h : ∀ t : ℝ≥0, dist (p t) (q t) ≤ C + 2*t*d)
    (t : ℝ≥0) : dist (p t) (q t) ≤ dist (p 0) (q 0) + 2*t*d := by
  let f (s : ℝ≥0) := dist (p s) (q s) - 2*s*d
  have H (s) : f s ≤ ⨆ s, f s :=
    le_ciSup (f := f) ⟨C, by rintro _ ⟨s, rfl⟩; exact sub_le_iff_le_add.mpr (h s)⟩ s
  have M (r : Ray Z) (s : ℝ≥0) : r s = chord (r 0) (r (s+s)) halfTime := by
    apply eq_chord <;>
      rw [Ray.dist_eq, Ray.dist_zero] <;>
      simp [NNReal.dist_eq] <;> linarith
  have step : (⨆ s, f s) ≤ dist (p 0) (q 0) / 2 + (⨆ s, f s) / 2 := by
    apply ciSup_le
    intro s
    have h₁ := dist_chord_le (p 0) (p (s+s)) (q 0) (q (s+s)) halfTime
    rw [← M, ← M, coe_halfTime] at h₁
    have h₂ := H (s+s)
    dsimp [f] at h₂ ⊢
    linarith
  exact sub_le_iff_le_add.mp ((H t).trans (by linarith))

variable (B : Broadcast) {X Y : Type}
  [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]

def delta (e : Equiv.Perm (X × X)) : ℝ :=
  √(width ↥(Set.range fun p => (e p).2 - p.2))

lemma early_bound (e : Equiv.Perm (X × X)) (a b : B X) (t : ℝ≥0) :
    dist (run e ((Wiring.pack a (heat B X t)))) ((Wiring.pack b (heat B X t))) ≤
      dist (run e ((Wiring.pack a (heat B X 0)))) ((Wiring.pack b (heat B X 0))) + 2*t*delta e := by
  let o := B.ghz X 0 0
  refine slope (((idle a).pack (heat B X)).map (isometry_run e)) ((idle b).pack (heat B X))
    (dist a o + dist o b) (delta e) ?_ t
  intro s
  let w := heat B X s
  have h : dist (run e ((Wiring.pack o w))) ((Wiring.pack o w)) ≤ 2*s*delta e := by
    rw [dist_comm, delta]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (width_nonneg _)]
    exact (B.dist_run_split_sq_le e le_rfl s.coe_nonneg).trans_eq (by ring)
  change dist (run e ((Wiring.pack a w))) ((Wiring.pack b w)) ≤ _
  refine (dist_triangle4 _ (run e ((Wiring.pack o w))) ((Wiring.pack o w)) _).trans ?_
  rw [dist_run, dist_pack_right, dist_pack_right]
  linarith

lemma late_bound (p : (GateSystem.Gate (GateSystem.pair (B.old X) (B.young X)) (GateSystem.pair (B.old X) (B.young X))))
    (a b : B.Late (B.old X)) (t : ℝ≥0) :
    dist (run p ((Wiring.pack a (gold B X t)))) ((Wiring.pack b (gold B X t))) ≤
      dist (run p ((Wiring.pack a (gold B X 0)))) ((Wiring.pack b (gold B X 0))) + 2*t*delta p.e := by
  have l (s) := ((a.lim_rep.pack (B.lim_still (heat B X s))).run p).dist
    (b.lim_rep.pack (B.lim_still (heat B X s)))
  exact le_of_tendsto_of_tendsto' (l t) ((l 0).add_const _) fun _ =>
    early_bound B p.e _ _ t

omit [AddCommGroup X] [AddCommGroup Y] in
lemma run_gold (f : X ≃ Y) (t : ℝ≥0) :
    run (B.youngPerm f) (gold B X t) = gold B Y t := by
  change run _ (B.still (B.ghz X 0 t)) = B.still (B.ghz Y 0 t)
  rw [← B.still_run, B.run_ghz f t.coe_nonneg]

def gg (f : X ≃ Y) := (GateSystem.par (B.youngPerm f) (B.oldPerm f))

/-- Correction for the additive defect of the coordinate change. -/
def corrG (f : X ≃ Y) :=
  (GateSystem.seq (invG ((GateSystem.par (B.oldPerm f) (B.youngPerm f)))) (GateSystem.seq (g B X) (GateSystem.seq (gg B f) (invG (g B Y)))))

lemma delta_corr (f : X ≃ Y) :
    delta (corrG B f).e =
      √(width ↥(Set.range fun p : X × X => f (p.1+p.2) - f p.1 - f p.2)) := by
  have h (a b : X) :
      ((corrG B f).e (f a, f b)).2 = f (a+b) - f a := by
    change -(f (f.symm (f a))) + f (f.symm (f a) + f.symm (f b)) = _
    rw [f.symm_apply_apply, f.symm_apply_apply]
    abel
  unfold delta
  congr 3
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    exact ⟨(a, b), congrArg (· - f b) (h a b).symm⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨(f a, f b), congrArg (· - f b) (h a b)⟩

variable {B} {A : StateSpace} (m : B.LimitEmbedding A) [StateSpace.Facts]
  {x : A X} {v : A Y} {t : ℝ≥0}

lemma estimate (f : X ≃ Y) (hx : Caps 0 t x) (hv : Caps 0 t v) :
    dist (run (B.youngPerm f) (post m x)) (post m v) ≤ dist (run f x) v +
      2*t*√(width ↥(Set.range fun p : X × X => f (p.1+p.2) - f p.1 - f p.2)) := by
  have e (s) : dist (run (corrG B f)
      ((Wiring.pack (run (B.oldPerm f) (m.put x)) (gold B Y s)))) ((Wiring.pack (m.put v) (gold B Y s))) =
      dist (run (gg B f) (z m s x)) (z m s v) := by
    rw [corrG, run_seq, run_inv_par, run_inv]
    have e : run (invG (B.youngPerm f)) (gold B Y s) = gold B X s := by
      rw [← run_gold B f, run_inv]
    rw [e, run_seq, run_seq, ← dist_run (g B Y), run_inv']
    rfl
  have h := late_bound B (corrG B f) (run (B.oldPerm f) (m.put x)) (m.put v) t
  rw [delta_corr, e, e, z_initial m hx.lower, z_initial m hv.lower, gg, run_par,
    run_gold, dist_pack_left, ← m.put_run, m.dist_put] at h
  have hr : (r B X).map (isometry_run (gg B f)) = r B Y := by
    refine Ray.ext fun s => ?_
    change run _ (r B X s) = _
    rw [r_apply, gg, run_par, run_gold, run_anc]
    rfl
  have hf : dist (run (gg B f) (y m t x)) (y m t v) ≤
      dist (run (gg B f) (z m t x)) (z m t v) := by
    rw [y, y, ← Ray.flow_map (r B X) (isometry_run (gg B f)), hr]
    exact Ray.dist_flow_le ..
  rw [split m hx, split m hv, gg, run_par, run_anc, dist_pack_right] at hf
  exact hf.trans h

lemma warms (X : Type) [Alphabet X] [AddCommGroup X] (t : ℝ≥0) :
    post m (A.anchor X t) = B.still (B.ghz X 0 t) := by
  have h := split m (t := t) (x := A.anchor X t) (A.caps_anchor t.coe_nonneg le_rfl)
  have hg : run (B.keyG Equiv.addLeft) ((Wiring.pack (B.anc X t) (gold B X t))) =
      (Wiring.pack (B.anc X t) (gold B X t)) :=
    B.run_keyG _ t.coe_nonneg le_rfl
  rw [y, z, m.put_anchor, g, run_seq, hg, run_swap, r, Ray.flow_pack, idle_flow, fresh_flow] at h
  exact (isometry_pack_right _).injective h.symm

/-! ## Products -/

section
variable {R S T V E F : B.Reg}

def zip (p : (GateSystem.Gate (GateSystem.pair R T) E)) (q : (GateSystem.Gate (GateSystem.pair S V) F)) :
    (GateSystem.Gate (GateSystem.pair (((GateSystem.pair R S))) (GateSystem.pair T V)) (GateSystem.pair E F)) :=
  (GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG (((GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par swapG idG) assocG))))) (GateSystem.seq (invG assocG) (GateSystem.par p q))))

omit [StateSpace.Facts] in
lemma zip_run (p : (GateSystem.Gate (GateSystem.pair R T) E)) (q : (GateSystem.Gate (GateSystem.pair S V) F))
    (a : B.Late R) (b : B.Late S) (c : B.Late T) (d : B.Late V) :
    run (zip p q) ((Wiring.pack (((Wiring.pack a b))) (Wiring.pack c d))) = (Wiring.pack (run p ((Wiring.pack a c))) (run q ((Wiring.pack b d)))) := by
  rw [zip, run_seq, run_assoc, run_seq, run_par, run_id, run_seq, run_seq, run_inv_assoc,
    run_seq, run_par, run_swap, run_id, run_assoc, run_inv_assoc, run_par]

end

lemma tensors (hx : Caps 0 t x) (hv : Caps 0 t v) :
    post m (X := X × Y) ((Wiring.pack x v)) = run (B.youngZip X Y) ((Wiring.pack (post m x) (post m v))) := by
  let zo := B.oldZip X Y
  let zy := B.youngZip X Y
  have e : (GateSystem.seq (zip zo zy) (g B (X × Y))) = (GateSystem.seq (GateSystem.par (g B X) (g B Y)) (zip zy zo)) := rfl
  have goldzip (s : ℝ≥0) :
      gold B (X × Y) s = run zy ((Wiring.pack (gold B X s) (gold B Y s))) := by
    change B.still (B.ghz _ 0 s) = _
    rw [B.ghz_prod X Y s.coe_nonneg, B.still_pack]
    rfl
  have rz : ((r B X).pack (r B Y)).map (isometry_run (zip zy zo)) = r B (X × Y) := by
    refine Ray.ext fun s => ?_
    change run _ ((Wiring.pack (r B X s) (r B Y s))) = _
    rw [r_apply, r_apply, r_apply, zip_run, goldzip, anc_prod]
  have hz : z m t (X := X × Y) ((Wiring.pack x v)) = run (zip zy zo) ((Wiring.pack (z m t x) (z m t v))) := by
    rw [z, m.put_pack, goldzip, ← zip_run zo zy, ← run_seq, e, run_seq, run_par]
    rfl
  have hy : y m t (X := X × Y) ((Wiring.pack x v)) = run (zip zy zo) ((Wiring.pack (y m t x) (y m t v))) := by
    rw [y, hz, ← rz, Ray.flow_map, Ray.flow_pack]
    rfl
  rw [split m (hx.pack hv), split m hx, split m hv, zip_run, anc_prod] at hy
  exact (isometry_pack_right _).injective hy

/-! ## W centers -/

omit [StateSpace.Facts] in
lemma pack_fixed {R S : B.Reg} (b : B.Late S) : WMap (fun a : B.Late R => (Wiring.pack a b)) where
  continuous := (isometry_pack_right b).continuous
  map f h e := by
    have m := PreservesInterpolation.wMap_pack.map f (ContinuousMap.const _ b) h e
    rw [wCenter_const] at m
    exact m

lemma centers (f : C(Circle, A X)) (hf : ∀ s, Caps 0 t (f s))
    (h : C(Circle, B.Late (B.young X))) (hh : ∀ s, post m (f s) = h s) :
    post m (wCenter f) = wCenter h := by
  have hz : WMap (z m t (X := X)) :=
    (PreservesInterpolation.wMap_run (g B X)).comp ((pack_fixed (gold B X t)).comp m.wMap_put)
  let zz : C(Circle, _) := ⟨_, hz.continuous.comp f.continuous⟩
  let yy : C(Circle, _) := ⟨_, (pack_fixed (B.anc X 0)).continuous.comp h.continuous⟩
  have e (s : Circle) : dist (zz s) (yy s) = t*(r B X).speed := by
    change dist (z m t (f s)) ((Wiring.pack (h s) (B.anc X 0))) = _
    rw [← hh, ← split m (hf s), y, Ray.dist_flow]
  apply (isometry_pack_right (B.anc X 0)).injective
  dsimp only
  rw [← split m (caps_wCenter f hf)]
  refine ((r B X).eq_flow ?_ ?_).symm
  · rw [hz.map f zz (fun _ => rfl), (pack_fixed _).map h yy (fun _ => rfl)]
    simpa [e] using dist_wCenter_le zz yy
  · rw [r_z m (caps_wCenter f hf), sub_self, r, Ray.bus_pack, idle_bus,
      ← ancLine_apply, Line.neg_bus]
    simp

def build : Recenter B A where
  send := post m
  dist_send hx hv := iso m (t := ⟨_, hx.ordered⟩) hx hv
  send_pack hx hv := tensors m (t := ⟨_, hx.ordered⟩) hx hv
  send_anchor X _ _ _ ht := warms m X ⟨_, ht⟩
  send_wCenter f hf := centers m (t := ⟨_, (hf 1).ordered⟩) f hf
  run_estimate hx hv f := estimate m (t := ⟨_, hx.ordered⟩) f hx hv

end OAI.NumberTheory.Transcendence.Schanuel.Recenter.Proof

namespace OAI.NumberTheory.Transcendence.Schanuel

theorem Recenter.Laws.of_estimates [StateSpace.Facts] : Recenter.Laws where
  supplies m := ⟨Recenter.Proof.build m⟩

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence
section

/-!
# The correspondence theorem

Given a detecting ClosedPairs, obtain a séance along any transmission relay.
Use recentring to seed the boundary correspondence: it suffices to admissiblePair
the genuine positive data, after recentring.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit Calibration

/-! ## Two hatching rules -/

namespace Pairing

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
  {X Y : Rack}

lemma PairClass.admissiblePair_perm_iff (H : PairClass f w E) (e : Perm X Y) (x : Family f E X) :
    H.admissiblePair Y (x.perm e) ↔ H.admissiblePair X x := by
  let e' : Perm Y X := fun n b => (e n b).symm
  have eq : (x.perm e).perm e' = x := by
    funext i s θ
    exact run_inv (e.act f i s θ) (x i s θ)
  exact ⟨fun h => eq ▸ H.perm e' h, H.perm e⟩

lemma ClosedPairs.admissiblePair_pack_iff (H : ClosedPairs f w E) (x : Family f E X) (y : Family f E Y) :
    H.admissiblePair (X.prod Y) (x.pack y) ↔ H.admissiblePair X x ∧ H.admissiblePair Y y := by
  refine ⟨fun h => ⟨H.fst h, ?_⟩, fun h => H.pack h.1 h.2⟩
  let e : Perm (X.prod Y) (Y.prod X) := fun _ _ => .prodComm _ _
  have eq : (x.pack y).perm e = y.pack x := by
    funext i s θ
    exact run_swap (x i s θ) (y i s θ)
  have h' := H.perm e h
  rw [eq] at h'
  exact H.fst h'

end Pairing

namespace Calibration

open Pairing DiskDiagram

section

variable {p : Plan} [StateSpace.Facts] [Recenter.Laws]

/-- A séance equipped with a boundary seeding rule. -/
structure Medium (f : SelectedScales p) (w : Waist p) (E : StateFamily f) (H : ClosedPairs f w E)
    (B : f.I → p.P → Broadcast) (A : f.I → p.P → StateSpace) (T : Relay f E B A)
    extends SampleRelation (f.venue A) (f.lens w) where
  hear (X : Wire (f.venue A)) (x : X.Family Phase) (a) :
    Positive x →
    H.admissiblePair (p.block X.carrier) (fun i s θ => (T i s).record (x s i θ.tip)) →
    Samples x a → boundary.Related X a

variable {f : SelectedScales p} {w : Waist p} {E : StateFamily f} {H : ClosedPairs f w E}
  {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace} {T : Relay f E B A}

/-- The seeding rule using user instances on band registers. -/
lemma Medium.hear_band (M : Medium f w E H B A T) (X : Wire (f.venue A))
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    (x : X.Family Phase) (a)
    (hx : Positive x)
    (hh : H.admissiblePair (bandRack X.carrier) (fun i s θ =>
      run (p.readout X.carrier (f.n i)) ((T i s).record (x s i θ.tip))))
    (hs : Samples x a) :
    M.boundary.Related X a :=
  M.hear X x a hx ((H.admissiblePair_perm_iff (p.readLabel X.carrier) _).mp hh) hs

end

class Correspondence : Prop where
  supplies [StateSpace.Facts] [Recenter.Laws] {p : Plan} {f : SelectedScales p}
    {w : Waist p} {E : StateFamily f} {H : ClosedPairs f w E}
    (hd : H.Detect) {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}
    (T : Relay f E B A) :
    Nonempty (Medium f w E H B A T)

end Calibration

end OAI.NumberTheory.Transcendence.Schanuel

end
end

/-!
## Disk detection consequences

Center distances aren't merely close between packets; they converge.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.ClosedPairs

open Filter CAT Calibration Metric Topology

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
    {H : ClosedPairs f w E} {X : Rack} {d e : DiskFamily f E X}

lemma NiceDisk.bounded (hd : H.NiceDisk d) :
    ∃ C : ℝ, ∀ᶠ i in f.V, ∀ s z, z ∈ closedBall (0 : ℂ) 1 →
      dist (d i s z) (StateLimit.cold (E i s) _) ≤ C := by
  obtain ⟨C, h⟩ := H.bounded hd.admissiblePair
  refine ⟨C, h.mono fun i hi s => ?_⟩
  refine ((hd.hol i s).psh_dist (.const _ _)).le_const_closedBall one_pos ?_
  intro z hz
  have h := hi s (fun _ => (false, ⟨z, hz⟩))
  rw [stills, Phases.tip_const] at h
  exact h

lemma Detect.tendsto (det : H.Detect) (hd : H.NiceDisk d) (he : H.NiceDisk e) :
    ∃ a : ℝ, ∀ t : p.P, Tendsto (fun i => dist (d i t 0) (e i t 0)) f.V (𝓝 a) := by
  cases isEmpty_or_nonempty p.P
  · exact ⟨0, fun s => isEmptyElim s⟩
  obtain ⟨s⟩ := ‹Nonempty p.P›
  obtain ⟨C, hc⟩ := hd.bounded
  obtain ⟨C', hc'⟩ := he.bounded
  let D t i := dist (d i t 0) (e i t 0)
  have h : Set.Icc 0 (C + C') ∈ f.V.map (D s) :=
    (hc.and hc').mono fun i hi =>
      ⟨dist_nonneg, (dist_triangle_right ..).trans (add_le_add
        (hi.1 s 0 (mem_closedBall_self zero_le_one))
        (hi.2 s 0 (mem_closedBall_self zero_le_one)))⟩
  obtain ⟨a, _, ha : Tendsto (D s) f.V (𝓝 _)⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  refine ⟨a, fun t => ?_⟩
  apply ha.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [det hd he (ε/2) (half_pos hε)] with i hi
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, Real.dist_eq]
  exact (hi s t).trans_lt (half_lt_self hε)

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.ClosedPairs

end
end

/-!
## Building the medium

The admissiblePair-after-recording predicate has the full calculus of a
`DiskDiagram.Calibration`: everything translates directly via a
transmission's recording rules, with deterministic distance
scaling on each band.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence

open StateSpace CAT Pairing Circuit Filter Metric DiskDiagram

section

variable [StateSpace.Facts] [Recenter.Laws]
variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f} (H : ClosedPairs f w E)
  {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace} (T : Relay f E B A)

noncomputable abbrev tape {X : Wire (f.venue A)} (x : X.Family Phase) : Family f E (p.block (Wire.carrier (X))) :=
  fun i s θ => (T i s).record (x s i θ.tip)

abbrev Paired (X : Wire (f.venue A)) (x : X.Family Phase) :=
  H.admissiblePair (p.block (Wire.carrier (X))) (tape T x)

omit [StateSpace.Facts] in
private lemma anchor (X : Wire (f.venue A)) (t : ℝ) (ht : 0 ≤ t) :
    Paired H T X (fun s i _ => (A i s).anchor (X.lab i) t) := by
  have hx := f.sized_block X.carrier X.narrow
  have hg : H.admissiblePair (p.block (Wire.carrier (X))) (.ghz _ _ _
      (fun n => p.K n * 0) (fun n => p.K n * t)) := by
    refine H.ghz_small hx (.of_forall fun n => (p.warm_block _ n).1)
      _ _ ⟨t, .of_forall fun n => ?_⟩
    have ht' := mul_nonneg (p.K_pos n).le ht
    rw [mul_zero, mul_comm t]
    exact ⟨neg_nonpos.mpr ht', ht', le_rfl⟩
  exact H.of_eventually hg (.of_forall fun i s _ => (T i s).record_anchor _ ht)

private lemma tensor (X Y : Wire (f.venue A)) (x : X.Family Phase) (y : Y.Family Phase)
    (hx : Positive x) (hy : Positive y) :
    Paired H T (X.prod Y) (fun s i p => (Wiring.pack (x s i p) (y s i p))) ↔
      Paired H T X x ∧ Paired H T Y y := by
  obtain ⟨u, hx⟩ := hx
  obtain ⟨v, hy⟩ := hy
  let e : Perm ((p.block (Wire.carrier (X))).prod (p.block (Wire.carrier (Y)))) (p.block (Wire.carrier (X.prod Y))) :=
    fun n => (p.pattern n).zipEquiv _ _
  unfold Paired
  rw [← H.admissiblePair_pack_iff, ← H.admissiblePair_perm_iff e]
  refine iff_of_eq <| congrArg (H.admissiblePair _) ?_
  funext i s θ
  exact (T i s).record_pack ((hx s i θ.tip).mono le_rfl (le_max_left _ _))
    ((hy s i θ.tip).mono le_rfl (le_max_right _ _))

private lemma perm (X Y : Wire (f.venue A)) (x : X.Family Phase) (e : ∀ n, X n ≃+ Y n)
    (hx : Positive x) (hx' : Paired H T X x) :
    Paired H T Y (fun s i p => run (e (f.n i)).toEquiv (x s i p)) := by
  obtain ⟨_, hx⟩ := hx
  let E : Perm (p.block (Wire.carrier (X))) (p.block (Wire.carrier (Y))) := fun n => (p.pattern n).embedEquiv (e n).toEquiv
  exact H.of_eventually (H.perm E hx') (.of_forall fun i s θ =>
    (T i s).record_run (hx s i θ.tip) _)

private lemma paired_chord (X : Wire (f.venue A)) (x y : X.Family Phase) (t : unitInterval)
    (hx : Positive x) (hy : Positive y) (hx' : Paired H T X x) (hy' : Paired H T X y) :
    Paired H T X (fun s i p => chord (x s i p) (y s i p) t) := by
  obtain ⟨u, hx⟩ := hx
  obtain ⟨v, hy⟩ := hy
  exact H.of_eventually (H.chord hx' hy' t) (.of_forall fun i s θ =>
    (T i s).record_chord ((hx s i θ.tip).mono le_rfl (le_max_left _ _))
      ((hy s i θ.tip).mono le_rfl (le_max_right _ _)) _)

private lemma paired_approx (X : Wire (f.venue A)) (x : X.Family Phase) (hx : Positive x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, Positive y ∧ Paired H T X y ∧ DiskDiagram.Close x y ε) :
    Paired H T X x := by
  obtain ⟨u, hx⟩ := hx
  refine H.closed fun ε hε => ?_
  obtain ⟨y, ⟨v, hy⟩, hy', c⟩ := h _ (pow_pos hε 2)
  refine ⟨tape T y, hy', ?_⟩
  filter_upwards [eventually_all.mpr c] with i hi s θ
  refine le_of_sq_le_sq ?_ hε.le
  exact ((T i s).dist_record_sq ((hx s i θ.tip).mono le_rfl (le_max_left _ _))
    ((hy s i θ.tip).mono le_rfl (le_max_right _ _))).trans_le (hi s θ.tip)

noncomputable abbrev film {X : Wire (f.venue A)} (d : X.Family ℂ) : ClosedPairs.DiskFamily f E (p.block (Wire.carrier (X))) :=
  fun i s z => (T i s).record (d s i z)

omit [StateSpace.Facts] in
private lemma nice {X : Wire (f.venue A)} {d : X.Family ℂ} (hd : Spot (f.lens w) d) (pos : Spot.Pos d)
    (h : Paired H T X (sample (f.lens w) d)) : H.NiceDisk (film T d) := by
  obtain ⟨u, pos⟩ := pos
  refine ⟨fun i s => (T i s).wholo_record (hd.hol s i) (pos s i), h, ?_⟩
  intro ε hε
  choose D hD using fun s => hd.center s _ (pow_pos hε 2)
  obtain ⟨C, hC⟩ := (Set.finite_range D).bddAbove
  have hp : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨_, hp, ?_⟩
  filter_upwards [eventually_all.mpr hD] with i hi s z hz
  have hz' : z ∈ (closedBall (0 : ℂ) 1) := by
    rw [mem_closedBall, dist_zero_right]
    exact hz.trans <| Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hp.le) (p.K_pos _).le
  refine le_of_sq_le_sq ?_ hε.le
  refine ((T i s).dist_record_sq (pos s i z hz')
    (pos s i 0 (mem_closedBall_self zero_le_one))).trans_le (hi s z hz' ?_)
  exact hz.trans (((f.lens w)).anti _ ((hC (Set.mem_range_self s)).trans (le_max_left _ _)))

private lemma test (det : H.Detect)
    (X : Wire (f.venue A)) (d e : X.Family ℂ)
    (hd : Spot (f.lens w) d) (he : Spot (f.lens w) e) (dp : Spot.Pos d) (ep : Spot.Pos e)
    (hd' : Paired H T X (sample (f.lens w) d)) (he' : Paired H T X (sample (f.lens w) e)) (s t : p.P) :
    ((f.venue A)).eval (fun i => dist (d s i 0) (e s i 0) ^ 2) =
      ((f.venue A)).eval (fun i => dist (d t i 0) (e t i 0) ^ 2) := by
  obtain ⟨a, ha⟩ := det.tendsto (nice H T hd dp hd') (nice H T he ep he')
  obtain ⟨u, dp⟩ := dp
  obtain ⟨v, ep⟩ := ep
  have hz : (0 : ℂ) ∈ (closedBall (0 : ℂ) 1) := mem_closedBall_self zero_le_one
  have ht r : ((f.venue A)).eval (fun i => dist (d r i 0) (e r i 0) ^ 2) =
      algebraMap ℝ _ (a ^ 2) :=
    ((f.venue A)).eval_tendsto_iff.mpr (((ha r).pow 2).congr fun i =>
      (T i r).dist_record_sq ((dp r i 0 hz).mono le_rfl (le_max_left _ _))
        ((ep r i 0 hz).mono le_rfl (le_max_right _ _)))
  exact (ht s).trans (ht t).symm

def calibration (det : H.Detect) : Calibration (f.venue A) (f.lens w) where
  Paired := Paired H T
  anchor := anchor H T
  tensor := tensor H T
  run := perm H T
  chord := paired_chord H T
  approx := paired_approx H T
  test := test H T det

end

theorem of_estimates : SampleCorrespondence → Correspondence := by
  intro h
  refine ⟨?_⟩
  intro _ _ _ _ _ _ H hd _ _ T
  obtain ⟨S, hS⟩ := h.provides _ _ (calibration H T hd)
  exact ⟨⟨S, hS⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.Correspondence

end

-- OAI.NumberTheory.Transcendence.Schanuel.Broadcast.RecordBounds
section

/-!
# Displacement bounds for the record map

For bounded positive temperature band and bounded width/log k
ratio, the move to the recorded state has uniformly vanishing
tail. This uses only the ThermalSystem buffer; cap-shear trick on recorded
products. No need to assume the recorder construction preserves
any stronger tail law.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Presentation

namespace Pattern

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
    (X : Type) [Alphabet X] [AddCommGroup X]

def sweep : (GateSystem.Gate (GateSystem.pair (P.block X) (P.block X)) (GateSystem.pair (P.block X) (P.block X))) :=
  (GateSystem.seq (P.zip X X) (GateSystem.seq (P.embed (shear id)) (invG (P.zip X X))))

lemma sweep_three :
    (GateSystem.seq (P.sweep X) (GateSystem.seq swapG (GateSystem.seq (invG (P.sweep X)) (GateSystem.seq (invG swapG) (P.sweep X))))) =
      (GateSystem.seq swapG (GateSystem.par idG (P.embed (Equiv.neg X)))) := by
  refine MatrixIso.PermTrace.finish (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _)
      (MatrixIso.PermTrace.stepInv (MatrixIso.PermTrace.leaf _ _ _)))) (MatrixIso.PermTrace.stepSeq
      MatrixIso.perm_swapG (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepInv
      (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepInv (MatrixIso.PermTrace.leaf _ _ _)))))
      (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.stepInv MatrixIso.perm_swapG)
      (MatrixIso.PermTrace.stepSeq (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepSeq
      (MatrixIso.PermTrace.leaf _ _ _) (MatrixIso.PermTrace.stepInv (MatrixIso.PermTrace.leaf _ _ _))))))))
      (MatrixIso.PermTrace.stepSeq MatrixIso.perm_swapG (MatrixIso.PermTrace.stepPar MatrixIso.perm_idG
      (MatrixIso.PermTrace.leaf _ _ _))) ?_
  rintro i ⟨x,y⟩
  apply Prod.ext
  · funext j
    change x j + (y j - x j) = y j
    abel
  · funext j
    change y j - x j - (x j + (y j - x j)) = -(x j)
    abel

lemma sweep_swap {S : ThermalReg w → Type*} [Wires S] (x y : S (P.block X)) :
    ∃ z, run ((GateSystem.seq (P.sweep X) (GateSystem.seq swapG (GateSystem.seq (invG (P.sweep X)) (GateSystem.seq (invG swapG) (P.sweep X)))))) ((Wiring.pack x y)) = (Wiring.pack y z) := by
  rw [sweep_three, run_seq, run_swap, run_par, run_id]
  exact ⟨_, rfl⟩

end Pattern

namespace Transmission

variable {ι : Type} {w : ThermalScale ι} {P : Pattern w} {E : ThermalSystem w}
    {A : StateSpace} {B : Broadcast} [StateSpace.Facts] [Recenter.Laws]
    (T : Transmission E P B A)
    {X : Type} [Alphabet X] [AddCommGroup X] {u : ℝ} {x y : A X}

/-- A forward free shear on a pair is a free block shear on its recording. -/
lemma sweep_record (hx : StateSpace.Caps 0 u x) (hy : StateSpace.Caps 0 u y)
    (h : run (shear id) ((Wiring.pack x y)) = (Wiring.pack x y)) :
    run (P.sweep X) ((Wiring.pack (T.record x) (T.record y))) = (Wiring.pack (T.record x) (T.record y)) := by
  let e : (X × X) ≃+ (X × X) := {
    toEquiv := shear id
    map_add' := by
      intros
      apply Prod.ext
      · rfl
      · exact add_sub_add_comm ..
  }
  change run e.toEquiv ((Wiring.pack x y)) = _ at h
  rw [Pattern.sweep, run_seq, run_seq, ← T.record_pack hx hy]
  change run _ (run (P.embed e.toEquiv) _) = _
  rw [← T.record_run (hx.pack hy), h, T.record_pack hx hy, run_inv]

lemma tailNorm_record [E.Buffered] (hx : StateSpace.Caps 0 u x) (s : ℝ) :
    s * tailNorm (StateLimit.cold E _) (T.record x) s ≤
      400 * u ^ 2 * (width X / Real.log P.k) := by
  have hu := hx.ordered
  rcases le_total s 0 with hs | hs
  · have := width_nonneg X
    have := P.log_pos
    exact (mul_nonpos_of_nonpos_of_nonneg hs (tailNorm_nonneg ..)).trans (by positivity)
  have lo := T.sweep_record hx (StateSpace.caps_anchor _ le_rfl hu)
    (hx.lower (fun a => Equiv.subRight a))
  have hi := T.sweep_record (StateSpace.caps_anchor _ hu le_rfl) hx (hx.upper id)
  have bound := tailNorm_nested_lower (P.sweep X)
    (T.record (A.anchor X u)) (T.record x) (T.record (A.anchor X 0))
    (P.sweep_swap X _ _) (show 0 ≤ s/2 by positivity)
  rw [lo, hi, dist_self, dist_self, mul_zero, add_zero, add_zero,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    tailNorm_comm (T.record x), T.record_anchor X hu, T.record_anchor X le_rfl,
    StateLimit.tailNorm_pure] at bound
  have cold : StateLimit.cold E (P.block X) = StateLimit.pure E (P.ghz E X 0 0) := by
    rw [Pattern.ghz, mul_zero, E.ghz_zero]
    rfl
  have decay : s/2 * tailNorm (P.ghz E X 0 u) (P.ghz E X 0 0) (s/2) ≤
      100 * dist (P.ghz E X 0 u) (P.ghz E X 0 0) ^ 2 :=
    ThermalSystem.Buffered.tailNorm_ghz (P.warm_block _) (P.kmul hu) le_rfl _
  rw [(eq_div_iff P.log_pos.ne').mpr (P.dist_ghz_sq E X hu le_rfl)] at decay
  rw [cold]
  linear_combination s * bound + 4 * decay

end Transmission
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
