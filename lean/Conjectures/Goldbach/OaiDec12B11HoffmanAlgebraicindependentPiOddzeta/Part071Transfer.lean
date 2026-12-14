import Mathlib.Analysis.Normed.Ring.Ultra
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part047Crossing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part065Final

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.Principle
section

/-! # Sensor principle assembly interface

We derive the sensor from a separated, single-target core obligation. This way the
price/multiplicity argument does not need to know anything about the place transfer
argument; the interface is only the existence of an integral functional satisfying
some identities.
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

/-- Core multiplicity obstruction (on the target's compact port sizes only). -/
class SensorCore : Prop where
  core (s : Target) : s.Admissible → Core s

/-- Sensor, also without the catalyst bound. -/
class SensorStrong : Prop where
  defender (s : Target) : s.Admissible → Nonempty (Defender s)

theorem SensorPrinciple.assemblyStep [SensorStrong] : SensorPrinciple :=
  ⟨fun s h => SensorStrong.defender s h.admissible⟩

end OAI.NumberTheory.Transcendence.Tensor.Sensor

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.RawPrice
section

/-!
# Sensor gate price bounds

This file gives upper bounds at the raw gate layout. The layout has an
isosceles triangle of sites A (state input), B (memory output) and C
(state output), together with a site W (memory input) collinear with
B,C. These choices serve the lift calculation in the next file.

* Compare to a baseline price for sending state A → C and memory W → B.
* Arbitrary gates: gather the indices. Overhead O(R) despite possibly
  enormous state size.
* Low-rank corrections: factor between two nodes, using the logarithmic
  rank savings.
* Seam gates: place a node at each of A,B,C and one at the AC-midpoint.
  Vertical-tag cost is cheap. For aggregation, pay to move memory from W
  to B; the sum is priced at the sharp triangle width.

This gives a strict gap relative to the raw price benchmark.
Compare paper 1 §S, adapted here to the single-gate sensor formulation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox

variable (t : Target)

/-- Baseline price: two wires. -/
def baseline : ℝ := 2 * t.N + 2 * (1 + t.γ) * t.M

/-- A conservative raw price benchmark. -/
def benchmark : ℝ :=
  t.baseline + t.γ * (t.bitX + 2 * t.bitY) - 4 * t.C

/-! ## Plane geometry -/

def ht : ℝ := √(2 * t.γ + t.γ^2)
def siteA : Plane := !₂[-1, 0]
def siteC : Plane := !₂[1, 0]
def siteB : Plane := !₂[0, t.ht]
def siteW : Plane := !₂[-2, 3 * t.ht]
def mid : Plane := !₂[0, 0]
def quarter : Plane := !₂[-1/2, 0]

private theorem coords (x y z w : ℝ) :
    dist (!₂[x, y] : Plane) !₂[z, w] ^ 2 = (x-z)^2 + (y-w)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem distAC : dist siteA siteC = 2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteA, siteC, coords]; norm_num

theorem distMA : dist mid siteA = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), mid, siteA, coords]; norm_num

theorem distMC : dist mid siteC = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), mid, siteC, coords]; norm_num

theorem distAQ : dist siteA quarter = 1/2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteA, quarter, coords]; norm_num

theorem distCQ : dist siteC quarter = 3/2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteC, quarter, coords]; norm_num

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem ht_sq : t.ht ^ 2 = 2 * t.γ + t.γ ^ 2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg (by norm_num) h.slope_pos.le) (sq_nonneg _))

theorem distBA : dist t.siteB siteA = 1 + t.γ := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteB, siteA, coords]
  linear_combination h.ht_sq

theorem distBC : dist t.siteB siteC = 1 + t.γ := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteB, siteC, coords]
  linear_combination h.ht_sq

theorem distWB : dist t.siteW t.siteB = 2 * (1 + t.γ) := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteW, siteB, coords]
  linear_combination 4 * h.ht_sq

theorem distWC : dist t.siteW siteC = 3 * (1 + t.γ) := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteW, siteC, coords]
  linear_combination 9 * h.ht_sq

theorem distMB : dist mid t.siteB ≤ 2 * √t.γ := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt h.slope_pos.le,
    mid, siteB, coords]
  linarith [h.ht_sq, mul_le_mul_of_nonneg_left h.slope h.slope_pos.le, h.slope_pos]

theorem distBQ : dist t.siteB quarter ≤ 1/2 + 2*t.γ := by
  have := h.slope_pos
  rw [← sq_le_sq₀ dist_nonneg (by positivity), siteB, quarter, coords]
  linarith [h.ht_sq, sq_nonneg t.γ]

theorem distWA : dist t.siteW siteA ≤ 1 + 9*t.γ := by
  have := h.slope_pos
  rw [← sq_le_sq₀ dist_nonneg (by positivity), siteW, siteA, coords]
  linarith [h.ht_sq, sq_nonneg t.γ]

theorem perimACB : perim3 siteA siteC t.siteB = 2 + t.γ := by
  rw [perim3, distAC, h.distBA, dist_comm, h.distBC]
  ring

theorem perimWCB : perim3 t.siteW siteC t.siteB = 3 * (1 + t.γ) := by
  rw [perim3, h.distWC, dist_comm, h.distBC, dist_comm, h.distWB]
  ring

theorem width3 : Width ({siteA, siteC, t.siteB} : Set Plane) (2 + t.γ) :=
  h.perimACB ▸ width_triangle _ _ _

theorem width4 : Width ({t.siteW, siteA, siteC, t.siteB} : Set Plane) 100 := by
  refine (width_quad _ _ _ _).mono ?_
  rw [distAC, dist_comm siteC, h.distBC, dist_comm t.siteB, h.distWB]
  linarith [h.distWA, h.slope]

theorem le_benchmark :
    t.baseline + t.γ * (t.ν + 2 * t.τ) + 996 * t.C ≤ t.benchmark := by
  unfold benchmark
  linarith [h.gap]

theorem baseline_le : t.baseline + 1000 ≤ t.benchmark := by
  refine le_trans ?_ h.le_benchmark
  linarith [h.slack, mul_nonneg h.slope_pos.le
    (add_nonneg h.cells (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.slants))]

end Admissible

/-! ## Gate layout -/

def rawAt (w : Plane) : Layout Plane t.ports.Index :=
  ((Layout.atom siteC _).prod (Layout.atom t.siteB _)).prod
    ((Layout.atom siteA _).prod (Layout.atom w _))

abbrev raw := t.rawAt t.siteW
abbrev merged := t.rawAt t.siteB

theorem rawAt_supp (w) :
    (t.rawAt w).supp ⊆ {w, siteA, siteC, t.siteB} := by
  rintro s ⟨x,y,h⟩
  by_contra e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
  exact h (by simp [rawAt, e.1, e.2.1, e.2.2.1, e.2.2.2])

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem width_raw : Width t.raw.supp 100 :=
  h.width4.subset (t.rawAt_supp _)

theorem width_merged : Width t.merged.supp (2 + t.γ) :=
  h.width3.subset <| (t.rawAt_supp _).trans (by simp)

theorem send_memory {T : t.ports.Index → ℂ} {p : ℝ} (hT : TP t.merged T p) :
    TP t.raw T (p + 2 * (1 + t.γ) * t.M) := by
  have hl : (t.raw.prod (Layout.atom t.siteB t.ports.W)).Local t.merged
      (fun x => (x.1.1, x.1.2.1, x.2)) :=
    fun _ _ _ e => ⟨e.1.1, e.1.2.1, e.2⟩
  have ha : t.raw.At t.siteW (fun x => x.2.2) :=
    fun _ _ e => e.2.2 rfl
  rw [← h.bit_W, ← h.distWB]
  exact (hT.pull hl).send ha

end Admissible

/-! ## Rank pricing -/

theorem tp_factor {I : Type} [Fintype I] (F : Matrix (t.ports.C × t.ports.B) I ℂ)
    (G : Matrix I (t.ports.A × t.ports.W) ℂ) :
    TP t.raw (Gate.asFn (F * G))
      (dist siteC quarter * bits t.ports.C + dist t.siteB quarter * bits t.ports.B +
        dist siteA quarter * bits I + dist t.siteW siteA * bits t.ports.W) := by
  let L := t.raw.prod (Layout.atom siteA I)
  have hc : L.At siteC (fun x => x.1.1.1) := fun _ _ e => e.1.1.1 rfl
  have hb : L.At t.siteB (fun x => x.1.1.2) := fun _ _ e => e.1.1.2 rfl
  have ha : L.At siteA (fun x => x.1.2.1) := fun _ _ e => e.1.2.1 rfl
  have hw : L.At t.siteW (fun x => x.1.2.2) := fun _ _ e => e.1.2.2 rfl
  have hi : L.At siteA Prod.snd := fun _ _ e => e.2 rfl
  have f := (((hc.band_send quarter).prod (hb.band_send _)).prod
    (hi.band_send _)).tp fun p => F p.1 p.2
  have g := (hi.band.prod (ha.band.prod (hw.band_send _))).tp fun p => G p.1 p.2
  rw [zero_add, zero_add] at g
  exact (f.mul g).contract

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem tp_lowRank {T : Gate t.ports ℂ} {d : ℝ}
    (hr : LowRank ((2:ℝ) ^ (t.N + t.M - d)) T) :
    TP t.raw T.asFn (t.baseline + 10 * t.R - d / 2) := by
  by_cases hz : T.rank = 0
  · have : LowRank 0 T := by simp [LowRank, hz]
    rw [this.eq_zero]
    exact TP.zero _ _
  obtain ⟨F,G,e⟩ := factor_rank T
  have q := t.tp_factor F G
  rw [e, distCQ, distAQ, h.bit_C, h.bit_W] at q
  apply q.mono
  have : NeZero T.rank := ⟨hz⟩
  have hi : bits (Fin T.rank) ≤ t.N + t.M - d := by
    rw [bits_le_iff, Fintype.card_fin]
    exact hr
  have hb : dist t.siteB quarter * bits t.ports.B ≤
      (1/2 + 2*t.γ) * (t.M + t.C) :=
    mul_le_mul h.distBQ h.bit_B (bits_nonneg _) (dist_nonneg.trans h.distBQ)
  have hy : (1/2 + 2*t.γ) * t.C ≤ t.R := calc
    _ ≤ 1 * t.C := mul_le_mul_of_nonneg_right (by linarith [h.slope]) (by linarith [h.slack])
    _ ≤ _ := by rw [one_mul]; exact h.slack_le
  unfold baseline
  linarith only [hi, hb, hy, mul_le_mul_of_nonneg_right h.distWA t.M_nonneg, h.excess]

theorem tp_all (T : t.ports.Index → ℂ) :
    TP t.raw T (t.benchmark + 10 * t.R) := by
  have := h.idle
  have := h.read
  have := h.swap
  let G : Gate t.ports ℂ := Matrix.of fun i j => T (i,j)
  have hr : LowRank ((2:ℝ) ^ (t.N + t.M - 0)) G := by
    rw [sub_zero, ← h.bit_A, ← h.bit_W, ← bits_prod, rpow_bits]
    exact LowRank.width _
  exact (h.tp_lowRank hr).mono (by linarith [h.baseline_le])

theorem tp_correction {T : Gate t.ports ℂ} (hr : LowRank t.rankBudget T) :
    TP t.raw T.asFn (t.benchmark - 1000) :=
  (h.tp_lowRank hr).mono (by linarith [h.baseline_le, h.R_pos])

end Admissible

/-! ## Seam pricing -/

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem tp_cell {s : CellShape} {T : Gate t.ports ℂ} (hT : IsCell s T) :
    TP t.merged T.asFn
      (2 * bits s.P + 2 * (1 + t.γ) * bits s.U + 2 * √t.γ * bits s.V) := by
  obtain ⟨a,c,d,e,hT⟩ := hT
  -- Location of the internal indices.
  let Y := s.P × s.P × s.U × s.U × s.V
  let M : Layout Plane Y :=
    (Layout.atom mid _).prod <| (Layout.atom mid _).prod <|
      (Layout.atom t.siteB _).prod <| (Layout.atom t.siteB _).prod <| Layout.atom mid _
  let L := t.merged.prod M
  have hc : L.At siteC (fun z => z.1.1.1) := fun _ _ r => r.1.1.1 rfl
  have hb : L.At t.siteB (fun z => z.1.1.2) := fun _ _ r => r.1.1.2 rfl
  have ha : L.At siteA (fun z => z.1.2.1) := fun _ _ r => r.1.2.1 rfl
  have hw : L.At t.siteB (fun z => z.1.2.2) := fun _ _ r => r.1.2.2 rfl
  have hi : L.At mid (fun z => z.2.1) := fun _ _ r => r.2.1 rfl
  have hj : L.At mid (fun z => z.2.2.1) := fun _ _ r => r.2.2.1 rfl
  have hx : L.At t.siteB (fun z => z.2.2.2.1) := fun _ _ r => r.2.2.2.1 rfl
  have hy : L.At t.siteB (fun z => z.2.2.2.2.1) := fun _ _ r => r.2.2.2.2.1 rfl
  have hv : L.At mid (fun z => z.2.2.2.2.2) := fun _ _ r => r.2.2.2.2.2 rfl
  -- Assemble factors.
  have pa := (ha.band.prod ((hi.band_send _).prod (hx.band_send _))).tp
    (fun z => a z.1 z.2.1 z.2.2)
  have pc := (hc.band.prod ((hj.band_send _).prod (hy.band_send _))).tp
    (fun z => c z.1 z.2.1 z.2.2)
  have pd := (hi.band.prod (hj.band.prod hv.band)).tp
    (fun z => d z.1 z.2.1 z.2.2)
  have pe := (hb.band.prod (hw.band.prod (hx.band.prod (hy.band.prod (hv.band_send _))))).tp
    (fun z => e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  refine ((((pa.mul pc).mul pd).mul pe).contract.congr ?_).mono ?_
  · rintro ⟨⟨_, _⟩, _, _⟩
    simp only [Y, Fintype.sum_prod_type, Gate.asFn, hT]
  · rw [distMA, h.distBA, distMC, h.distBC]
    linarith only [mul_le_mul_of_nonneg_right h.distMB (bits_nonneg s.V)]

omit h in
/-- Lengths from a mixture between the count weight and mass weight.
Both budgets are met up to one extra bit. -/
private theorem lengths {ι : Type} [Fintype ι] (s : ι → CellShape)
    (hs : CellBounds t s) :
    ∃ ℓ : ι → ℝ, (∑ i, (2:ℝ)^(-ℓ i)) ≤ 1 ∧ (∀ i, ℓ i ≤ t.ν + 1) ∧
      ∀ i, Nonempty (s i).P → Nonempty (s i).U →
        bits (s i).P + bits (s i).U + ℓ i ≤ t.N + t.C + 1 := by
  let p i : ℝ := (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U / 2^(t.N+t.C)
  have p0 i : 0 ≤ p i := by unfold p; positivity
  have sp : ∑ i, p i ≤ 1 := by
    simp only [p, ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hs.mass
  let q i := (p i + 1 / 2^t.ν) / 2
  have q0 i : 0 < q i := by have := p0 i; unfold q; positivity
  have two : (0:ℝ) < 2 := by norm_num
  refine ⟨fun i => -Real.logb 2 (q i), ?_, ?_, ?_⟩
  · simp_rw [neg_neg, Real.rpow_logb two (by norm_num) (q0 _)]
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have sc : (Fintype.card ι : ℝ) / 2^t.ν ≤ 1 := (div_le_one (by positivity)).mpr hs.count
    linarith
  · intro i
    have h : 0 - t.ν - 1 ≤ Real.logb 2 (q i) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (q0 i), Real.rpow_sub two,
        Real.rpow_sub two, Real.rpow_zero, Real.rpow_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (p0 i)) two.le
    linarith
  · intro i _ _
    have h : bits (s i).P + bits (s i).U - (t.N+t.C) - 1 ≤ Real.logb 2 (q i) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (q0 i), Real.rpow_sub two,
        Real.rpow_sub two, Real.rpow_add two, rpow_bits, rpow_bits, Real.rpow_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) two.le
    linarith

theorem tp_merged {T : Gate t.ports ℂ} (hT : Seam t T) :
    TP t.merged T.asFn (2 * t.N + t.γ * (t.ν + 2 * t.τ) + 4 * t.C) := by
  obtain ⟨ι, inst, s, G, hs, hG, rfl⟩ := hT
  obtain ⟨ℓ,hℓ,count,mass⟩ := lengths s hs
  have eq : Gate.asFn (∑ i, G i) = fun x => ∑ i, (G i).asFn x := by
    ext; exact Matrix.sum_apply ..
  rw [eq]
  apply tp_sum_length h.width_merged ℓ hℓ
  intro i
  rcases isEmpty_or_nonempty (s i).P with e | nep
  · obtain ⟨_,_,_,_,h⟩ := hG i
    refine (TP.zero _ _).congr ?_
    rintro ⟨⟨_,_⟩,_,_⟩
    simp [Gate.asFn, h]
  rcases isEmpty_or_nonempty (s i).U with e | neu
  · obtain ⟨_,_,_,_,h⟩ := hG i
    refine (TP.zero _ _).congr ?_
    rintro ⟨⟨_,_⟩,_,_⟩
    simp [Gate.asFn, h]
  apply (h.tp_cell (hG i)).mono
  have sl : bits (s i).U ≤ t.τ := (bits_le_iff _ _).mpr (hs.slant i)
  rw [bits_eq (s i).V]
  linarith only [hs.vertical i, mass i nep neu,
    mul_le_mul_of_nonneg_left sl h.slope_pos.le,
    mul_le_mul_of_nonneg_left (count i) h.slope_pos.le, h.slope, h.slack]

theorem tp_seam {T : Gate t.ports ℂ} (hT : Seam t T) :
    TP t.raw T.asFn (t.benchmark - 1000) := by
  apply (h.send_memory (h.tp_merged hT)).mono
  have hle := h.le_benchmark
  unfold baseline at hle
  linarith [h.slack]

theorem tp_cheap {T X : Gate t.ports ℂ} (hT : Seam t T) (hX : LowRank t.rankBudget X) :
    TP t.raw (Gate.asFn (T + X)) (t.benchmark - 1) :=
  ((h.tp_seam hT).add (h.tp_correction hX) h.width_raw).mono (by rw [max_self]; linarith)

end Admissible

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.Lift
section

/-!
# The single-gate sensor lift

We use a Laurent catalyst. This changes the construction of §S (paper 1)
and avoids a lower bound on an auxiliary product length for amortizing
a catalyst. Here the catalyst itself costs — and refunds — just one
W-to-C wire of alphabet X (up to O(1)).

Write x,w for X-labels. An added BC wire checks

    add xB wB = add xC wC.

On the ideal this forces xC = xW (using preservation of w). We want
also xW = xB; then necessarily all w match. Use catalyst wire
ends kW, kC ∈ X. Send both

    kW (from W), kC + xC (from C)

to B, where this time + is *integer* addition (enumerate X).
Check kW + xB = kC + xC. Then the sum of local exponents

    (xW² + 2*xW*kW) - 2*xC*(kC+xC) + xB²

on the ideal is (xW−xB)². Thus we can degenerate to exactly the
product of shared labels (including kW = kC), and compare prices by
the Laurent multiplicity theorem. Importantly, the degeneration
is priced on arbitrary raw tensors where the exponents need not be
nonnegative.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox OAI.NumberTheory.Transcendence.Tensor.Dual Classical

variable (t : Target)

/-! ## Lifted layout -/

abbrev Full :=
  (t.I × t.I) × (t.X × t.X × t.X) × (t.Y × t.Y) ×
    (t.X × t.X × t.X) × (t.Y × t.Y) × (t.X × t.X)

def full : Layout Plane t.Full :=
  (Layout.wire siteA siteC _).prod <|
  (Layout.triple siteA siteC t.siteB _).prod <|
  (Layout.wire siteA t.siteB _).prod <|
  (Layout.triple t.siteW siteC t.siteB _).prod <|
  (Layout.wire t.siteW siteC _).prod <|
  Layout.wire t.siteW siteC _

namespace Full
variable {t} (u : t.Full)

abbrev iA := u.1.1
abbrev iC := u.1.2
abbrev wA := u.2.1.1
abbrev wC := u.2.1.2.1
abbrev wB := u.2.1.2.2
abbrev hA := u.2.2.1.1
abbrev hB := u.2.2.1.2
abbrev xW := u.2.2.2.1.1
abbrev xC := u.2.2.2.1.2.1
abbrev xB := u.2.2.2.1.2.2
abbrev yW := u.2.2.2.2.1.1
abbrev yC := u.2.2.2.2.1.2
abbrev kW := u.2.2.2.2.2.1
abbrev kC := u.2.2.2.2.2.2

def aligned : Prop :=
  u.iA = u.iC ∧ (u.wA = u.wC ∧ u.wA = u.wB) ∧ u.hA = u.hB ∧
    (u.xW = u.xC ∧ u.xW = u.xB) ∧ u.yW = u.yC ∧ u.kW = u.kC

end Full

open Full

theorem at_iA : t.full.At siteA iA := fun _ _ r => r.1.1 rfl
theorem at_iC : t.full.At siteC iC := fun _ _ r => r.1.2 rfl
theorem at_wA : t.full.At siteA wA := fun _ _ r => r.2.1.1 rfl
theorem at_wC : t.full.At siteC wC := fun _ _ r => r.2.1.2.1 rfl
theorem at_wB : t.full.At t.siteB wB := fun _ _ r => r.2.1.2.2 rfl
theorem at_hA : t.full.At siteA hA := fun _ _ r => r.2.2.1.1 rfl
theorem at_hB : t.full.At t.siteB hB := fun _ _ r => r.2.2.1.2 rfl
theorem at_xW : t.full.At t.siteW xW := fun _ _ r => r.2.2.2.1.1 rfl
theorem at_xC : t.full.At siteC xC := fun _ _ r => r.2.2.2.1.2.1 rfl
theorem at_xB : t.full.At t.siteB xB := fun _ _ r => r.2.2.2.1.2.2 rfl
theorem at_yW : t.full.At t.siteW yW := fun _ _ r => r.2.2.2.2.1.1 rfl
theorem at_yC : t.full.At siteC yC := fun _ _ r => r.2.2.2.2.1.2 rfl
theorem at_kW : t.full.At t.siteW kW := fun _ _ r => r.2.2.2.2.2.1 rfl
theorem at_kC : t.full.At siteC kC := fun _ _ r => r.2.2.2.2.2.2 rfl

/-- Shared-label target. -/
def gold : t.Full → ℂ :=
  tmul (wire _ _) <| tmul (triple _ _) <| tmul (wire _ _) <|
    tmul (triple _ _) <| tmul (wire _ _) <| wire _ _

theorem gold_apply (u : t.Full) :
    t.gold u = if u.aligned then 1 else 0 := by
  simp only [gold, tmul_apply, triple, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  exact if_congr Iff.rfl rfl rfl

def standard : ℝ :=
  2 * t.bitI + (2 + t.γ) * t.bitX + (1 + t.γ) * t.bitY +
    3 * (1 + t.γ) * (2 * t.bitX + t.bitY)

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem isTarget : IsTarget t.full t.gold t.standard := by
  have := h.idle
  have := h.read
  have := h.swap
  have g :=
    (IsTarget.wire siteA siteC t.I).prod <|
    (IsTarget.triple siteA siteC t.siteB t.X).prod <|
    (IsTarget.wire siteA t.siteB t.Y).prod <|
    (IsTarget.triple t.siteW siteC t.siteB t.X).prod <|
    (IsTarget.wire t.siteW siteC t.Y).prod <|
    IsTarget.wire t.siteW siteC t.X
  rw [distAC, h.perimACB, dist_comm siteA, h.distBA, h.perimWCB, h.distWC,
    t.bits_I, t.bits_X, t.bits_Y] at g
  unfold full gold
  convert g using 1
  unfold standard
  ring

theorem width_full : Width t.full.supp 100 := by
  apply h.width4.subset
  rintro s ⟨x,y,h⟩
  by_contra e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
  exact h (by simp [full, Layout.wire, Layout.triple, e.1, e.2.1, e.2.2.1, e.2.2.2])

theorem card_full :
    (Fintype.card t.Full : ℝ) ≤ (2:ℝ) ^ (8 * t.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  rw [← bits_le_iff]
  simp only [Full, bits_prod, t.bits_I, t.bits_X, t.bits_Y]
  have hstate := h.state
  unfold N M at hstate
  linarith [t.bitI_nonneg, t.bitY_nonneg]

end Admissible

/-! ## Lift with Laurent weights -/

abbrev Twice := Fin (2 * Fintype.card t.X)

/-- Integer encoding of X. -/
def code (x : t.X) : ℤ := (Fintype.equivFin t.X x).val

theorem code_inj : Function.Injective t.code :=
  fun _ _ h => (Fintype.equivFin t.X).injective (Fin.ext (Int.ofNat_inj.mp h))

def plus (x y : t.X) : t.Twice :=
  ⟨(Fintype.equivFin _ x).val + (Fintype.equivFin _ y).val, by omega⟩

theorem plus_eq {x y z w : t.X} (h : t.plus x y = t.plus z w) :
    t.code x + t.code y = t.code z + t.code w := by
  simpa [code, plus] using congrArg (fun k => (k.val : ℤ)) h

namespace Full
variable {t} (u : t.Full)

def zB := t.add u.xB u.wB

def zC := t.add u.xC u.wC

def gateIndex : t.ports.Index :=
  (((u.iC, u.wC, u.yC), u.zB, u.hB), (u.iA, u.wA, u.hA), u.xW, u.yW)

def check : Prop :=
  u.zB = u.zC ∧ t.plus u.kW u.xB = t.plus u.kC u.xC

def gateOK : Prop :=
  (u.iC = u.iA ∧ u.wC = u.wA ∧ u.yC = u.yW) ∧
    u.zB = t.add u.xW u.wA ∧ u.hB = u.hA

theorem ideal_apply :
    (t.ideal ℤ).asFn u.gateIndex = if u.gateOK then 1 else 0 := by
  simp only [Gate.asFn, ideal, gateIndex, Matrix.of_apply, Prod.mk.injEq]
  exact if_congr Iff.rfl rfl rfl

def weightW : ℤ := t.code u.xW ^ 2 + 2 * t.code u.xW * t.code u.kW

def weightC : ℤ := - 2 * t.code u.xC * (t.code u.kC + t.code u.xC)

def weightB : ℤ := t.code u.xB ^ 2

def weight : ℤ := u.weightW + u.weightC + u.weightB

variable (h : t.Admissible)
include h

theorem x_eq (c : u.check) (g : u.gateOK) : u.xW = u.xC := by
  apply h.inj_left u.wC
  change t.add u.xW u.wC = u.zC
  rw [g.1.2.1, ← g.2.1, c.1]

theorem weight_eq (c : u.check) (g : u.gateOK) :
    u.weight = (t.code u.xW - t.code u.xB)^2 := by
  unfold weight weightW weightC weightB
  rw [← t.plus_eq c.2, ← u.x_eq h c g]
  ring

theorem aligned_iff :
    u.aligned ↔ u.weight = 0 ∧ u.check ∧ u.gateOK := by
  constructor
  · rintro ⟨i, ⟨wc,wb⟩, r, ⟨xc,xb⟩, y, k⟩
    have c : u.check := by
      simp [check, zB, zC, ← wb, ← wc, ← xb, ← xc, k]
    have g : u.gateOK := by simp [gateOK, zB, i, ← wb, ← wc, xb, y, r]
    exact ⟨by rw [u.weight_eq h c g, xb]; simp, c, g⟩
  · rintro ⟨e,c,g⟩
    have xc := u.x_eq h c g
    rw [u.weight_eq h c g] at e
    have xb : u.xW = u.xB := t.code_inj (sub_eq_zero.mp (sq_eq_zero_iff.mp e))
    refine ⟨g.1.1.symm, ⟨g.1.2.1.symm, ?_⟩, g.2.2.symm, ⟨xc,xb⟩, g.1.2.2.symm, ?_⟩
    · apply h.inj_right u.xB
      exact (xb ▸ g.2.1.symm : t.add u.xB u.wA = u.zB)
    · have e := t.plus_eq c.2
      rw [← xb, ← xc] at e
      exact t.code_inj (add_right_cancel e)

end Full

def laurent : LaurentLift t.ports.Index t.Full where
  row := gateIndex
  sign u := if u.check then 1 else 0
  bound u := by split <;> norm_num
  degree := weight

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem laurent_degree (u : t.Full) (hneg : t.laurent.degree u < 0) :
    t.laurent.sign u * (t.ideal ℤ).asFn (t.laurent.row u) = 0 := by
  change (if u.check then 1 else 0) * (t.ideal ℤ).asFn u.gateIndex = 0
  rw [u.ideal_apply, ite_mul, one_mul, zero_mul, ← ite_and, ite_eq_right]
  rintro ⟨c,g⟩
  change u.weight < 0 at hneg
  rw [u.weight_eq h c g] at hneg
  exact (sq_nonneg _).not_gt hneg

theorem laurent_leading :
    t.laurent.leading (fun i => (t.ideal ℤ).asFn i) = t.gold := by
  funext u
  rw [gold_apply]
  simp only [LaurentLift.leading, laurent, ideal_apply]
  push_cast
  rw [ite_mul, one_mul, zero_mul, ← ite_and, ← ite_and]
  exact if_congr (and_assoc.trans (u.aligned_iff h).symm) rfl rfl

end Admissible

/-! ## Pricing the lift -/

theorem at_zB : t.full.At t.siteB zB := by
  intro u v r
  rw [zB, zB, t.at_xB u v r, t.at_wB u v r]

theorem at_zC : t.full.At siteC zC := by
  intro u v r
  rw [zC, zC, t.at_xC u v r, t.at_wC u v r]

theorem local_gateIndex : t.full.Local t.raw gateIndex := by
  intro s u v r
  unfold gateIndex
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro rfl; dsimp; rw [t.at_iC u v r, t.at_wC u v r, t.at_yC u v r]
  · rintro rfl; dsimp; rw [t.at_zB u v r, t.at_hB u v r]
  · rintro rfl; dsimp; rw [t.at_iA u v r, t.at_wA u v r, t.at_hA u v r]
  · rintro rfl; dsimp; rw [t.at_xW u v r, t.at_yW u v r]

theorem tp_weight {z : ℂ} (hz : z ≠ 0) :
    TP t.full (fun u => z ^ u.weight) 0 := by
  have w : t.full.At t.siteW (fun u => z ^ u.weightW) := by
    intro u v r
    simp only [weightW, t.at_xW u v r, t.at_kW u v r]
  have c : t.full.At siteC (fun u => z ^ u.weightC) := by
    intro u v r
    simp only [weightC, t.at_xC u v r, t.at_kC u v r]
  have b : t.full.At t.siteB (fun u => z ^ u.weightB) := by
    intro u v r
    simp only [weightB, t.at_xB u v r]
  simpa only [weight, zpow_add₀ hz, add_zero] using (w.tp.mul c.tp).mul b.tp

/-- Cost for the check (send three labels to B). -/
def extra : ℝ :=
  dist siteC t.siteB * bits t.Z +
    dist t.siteW t.siteB * bits t.X + dist siteC t.siteB * bits t.Twice

theorem tp_check :
    TP t.full (fun u => (t.laurent.sign u : ℂ)) t.extra := by
  have m : t.full.At siteC (fun u => t.plus u.kC u.xC) := by
    intro u v r
    simp only [t.at_kC u v r, t.at_xC u v r]
  have b := ((t.at_zC.band_send t.siteB).prod (t.at_kW.band_send _)).prod (m.band_send _)
  have a := (t.at_zB.band.prod t.at_xB.band).prod b
  rw [add_zero, zero_add] at a
  apply a.tp_of_factors
  intro u v e
  simp only [Prod.mk.injEq] at e
  have c : u.check ↔ v.check := by
    simp only [check, e.1.1, e.1.2, e.2.1.1, e.2.1.2, e.2.2]
  exact congrArg _ (if_congr c rfl rfl : t.laurent.sign u = t.laurent.sign v)

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem bits_twice : bits t.Twice = 1 + t.bitX := by
  have := h.read
  unfold Twice
  rw [bits_eq, Fintype.card_fin, bitX]
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity)]
  simp

/-- Key comparison: the extra cost is fully covered. -/
theorem extra_le : t.extra + t.benchmark ≤ t.standard := by
  rw [extra, dist_comm siteC, h.distBC, h.distWB, t.bits_Z, t.bits_X, h.bits_twice]
  unfold benchmark baseline standard N M
  linarith [mul_le_mul_of_nonneg_left h.expansion h.slope_pos.le, h.expansion, h.slack,
    h.slope, mul_le_mul_of_nonneg_right h.slope (by linarith [h.slack] : 0 ≤ t.C)]

theorem price_transfer {T : t.ports.Index → ℂ} {p : ℝ}
    (hT : TP t.raw T (t.benchmark + p)) :
    t.laurent.Price t.full T (t.standard + p) := by
  intro z hz
  exact (((t.tp_weight hz).mul t.tp_check).mul (hT.pull t.local_gateIndex)).mono
    (by linarith only [h.extra_le])

theorem price_all (T : t.ports.Index → ℂ) :
    t.laurent.Price t.full T (t.standard + 10 * t.R) :=
  h.price_transfer (h.tp_all T)

theorem price_cheap {T X : Gate t.ports ℂ} (hT : Seam t T) (hX : LowRank t.rankBudget X) :
    t.laurent.Price t.full (Gate.asFn (T + X)) (t.standard - 1) :=
  h.price_transfer (h.tp_cheap hT hX)

/-! ## Application of Laurent multiplicity -/

omit h in
private theorem rate {R : ℝ} (hR : 5000 ≤ R) :
    1 / R ^ 5 ≤ 1 / 2 ∧
      2 * (10 * R) * (1 / R ^ 5) + 400 * √(1 / R ^ 5) ≤ 1 / 2 := by
  have rp : 0 < R := by linarith
  have a : 1 / R ^ 5 ≤ (1 / R) ^ 2 := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
  have b : 1 / R ≤ 1 / 5000 := one_div_le_one_div_of_le (by norm_num) hR
  constructor
  · exact le_trans (a.trans (pow_le_pow_left₀ (by positivity) b 2)) (by norm_num)
  · calc
      _ ≤ 2 * (10 * R) * (1 / R) ^ 2 + 400 * (1 / R) := add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
          (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).mpr ⟨by positivity, a⟩) (by norm_num))
      _ = 420 * (1 / R) := by field_simp; ring
      _ ≤ _ := by linarith

private theorem coeff_bound :
    10^6 * (20 * t.L) * (10 * t.R) / 1 ≤ t.R ^ 20 * t.L := calc
  _ = 200000000 * t.R * t.L := by ring
  _ ≤ t.R ^ 19 * t.R * t.L := by
    apply mul_le_mul_of_nonneg_right _ h.L_pos.le
    apply mul_le_mul_of_nonneg_right _ h.R_pos.le
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.R_ge 19)
  _ = _ := by rw [← pow_succ]

theorem separator [LaurentMultiplicity] :
    ∃ n : ℕ, 0 < n ∧ ∃ f : (Fin n → t.ports.Index) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2:ℝ) ^ (t.R ^ 20 * t.L * n)) ∧
      splitDot f 0 (t.ideal ℤ).asFn (t.ideal ℤ).asFn ≠ 0 ∧
      ∀ a b, Atom (t.laurent.Price t.full) (20*t.L) (t.standard - 1) a →
        Atom (t.laurent.Price t.full) (20*t.L) (t.standard + 10*t.R) b →
          PairVanishes f (1/t.R^5) a b := by
  have hB : 100 ≤ 20*t.L := by linarith [h.L_ge]
  have hi : (Nat.card t.ports.Index : ℝ) ≤ (2:ℝ) ^ (20*t.L) := by
    rw [Nat.card_eq_fintype_card]
    exact h.card_index.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [h.L_pos]))
  have hx : (Nat.card t.Full : ℝ) ≤ (2:ℝ) ^ (20*t.L) := by
    rw [Nat.card_eq_fintype_card]
    exact h.card_full.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [h.L_pos]))
  have hd : 1 ≤ 10*t.R := by linarith [h.R_ge]
  obtain ⟨r₁,r₂⟩ := rate h.R_large
  have ev := LaurentMultiplicity.lift (E := t.laurent) (Y := (t.ideal ℤ).asFn)
    (w := t.standard) h.laurent_degree (by rw [h.laurent_leading]; exact h.isTarget)
    h.width_full hB hi hx zero_lt_one hd hd le_rfl h.price_all
    (by have := h.R_pos; positivity) r₁ r₂
  obtain ⟨n,hn,f,hf,ne,van⟩ := ((Filter.eventually_gt_atTop 0).and ev).exists
  refine ⟨n,hn,f,fun i => (hf i).trans ?_,ne,van⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right h.coeff_bound (Nat.cast_nonneg n))

end Admissible

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.Core
section

/-!
# Sensor core separator

Turn vanishing against short-height atoms into vanishing against
all seams plus low-rank corrections, in all directions. We do this by
lifting to formal polynomials with integer coefficients and specializing
the variables to roots of unity. The polynomials are constructed by using
a variable for each entry value of all parameter arrays. At root-of-unity
specializations, conjugates are bounded simply by counting summands.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

noncomputable section
open MatrixApprox OAI.NumberTheory.Transcendence.Tensor.Dual

open TorusInterpolation MvPolynomial
variable {K : Type}

/-! ## Lifting seam and low-rank pieces -/

variable {t : Target}

private theorem poly_cell [CommRing K] {p : Ports} {s : CellShape} {T : Gate p K}
    (hT : IsCell s T) :
    ∃ G : Gate p (Poly K), IsCell s G ∧ G.map (specialize K) = T ∧
      ∀ φ : Poly K →+* ℂ, Torus φ → ∀ i j,
        ‖φ (G i j)‖ ≤
          ((Fintype.card s.P : ℝ) * Fintype.card s.U)^2 * Fintype.card s.V := by
  obtain ⟨d,rfl⟩ := hT.exists_data
  refine ⟨(d.map X).matrix, CellData.matrix_cell _, ?_, ?_⟩
  · rw [CellData.matrix_map]
    obtain ⟨_,_,_,_⟩ := d
    simp [CellData.map, specialize_X]
  · rintro φ hφ ⟨_,_⟩ ⟨_,_⟩
    simp only [CellData.matrix_apply, CellData.map, map_sum, map_mul]
    calc
      _ ≤ ∑ _ : s.P, ∑ _ : s.P, ∑ _ : s.U, ∑ _ : s.U, ∑ _ : s.V, (1:ℝ) := by
        iterate 5 refine norm_sum_le_of_le _ fun _ _ => ?_
        simp [hφ _]
      _ = _ := by simp; ring

namespace Target.Admissible
variable (h : t.Admissible)
include h

private theorem poly_seam [CommRing K] {p : Ports} {T : Gate p K}
    (hT : Seam t T) :
    ∃ G : Gate p (Poly K), Seam t G ∧ G.map (specialize K) = T ∧
      ∀ φ : Poly K →+* ℂ, Torus φ → ∀ i j, ‖φ (G i j)‖ ≤ (2:ℝ) ^ (5*t.L) := by
  obtain ⟨ι, inst, s, T, hs, hcell, rfl⟩ := hT
  choose G hc he hn using fun i => poly_cell (hcell i)
  refine ⟨∑ i, G i, ⟨ι,inst,s,G,hs,hc,rfl⟩, ?_, ?_⟩
  · ext
    simp [Matrix.sum_apply, ← he]
  intro φ hφ i j
  rw [Matrix.sum_apply, map_sum]
  let w k : ℝ := (Fintype.card (s k).P : ℝ) * Fintype.card (s k).U
  have w0 k : 0 ≤ w k := by unfold w; positivity
  have m : ∑ k, w k ≤ (2:ℝ) ^ (2*t.L) :=
    hs.mass.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [h.state, h.C_le_L]))
  have mw k : w k ≤ (2:ℝ) ^ (2*t.L) :=
    (Finset.single_le_sum (fun k _ => w0 k) (Finset.mem_univ k)).trans m
  have mv k : (Fintype.card (s k).V : ℝ) ≤ (2:ℝ) ^ t.L :=
    (card_le_rpow_bits _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by rw [bits_eq]; exact hs.tag k))
  calc
    _ ≤ ∑ k, w k * 2 ^ (2*t.L) * 2 ^ t.L := by
      refine norm_sum_le_of_le _ fun k _ => (hn k φ hφ i j).trans ?_
      rw [sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mw k) (w0 k)) (mv k)
        (by positivity) (mul_nonneg (w0 k) (by positivity))
    _ ≤ (2:ℝ) ^ (2*t.L) * 2 ^ (2*t.L) * 2 ^ t.L := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      gcongr
    _ = _ := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      ring_nf

private theorem poly_rank [Field K] {p : Ports} {T : Gate p K}
    (hr : LowRank t.rankBudget T) :
    ∃ G : Gate p (Poly K), G.map (specialize K) = T ∧
      ∀ φ : Poly K →+* ℂ, Torus φ →
        LowRank t.rankBudget (G.map φ) ∧
        ∀ i j, ‖φ (G i j)‖ ≤ (2:ℝ) ^ (5*t.L) := by
  obtain ⟨a,b,e⟩ := factor_rank T
  let v : K → Poly K := MvPolynomial.X
  refine ⟨a.map v * b.map v, ?_, ?_⟩
  · ext i j
    apply Eq.trans _ (congrArg (fun M => M i j) e)
    simp [Matrix.mul_apply, v, specialize_X]
  intro φ hφ
  constructor
  · rw [Matrix.map_mul]
    exact (LowRank.mul _ _).mono (by rw [Fintype.card_fin]; exact hr)
  · intro i j
    rw [Matrix.mul_apply, map_sum]
    calc
      _ ≤ ∑ _ : Fin T.rank, (1:ℝ) :=
        norm_sum_le_of_le _ (fun k _ => by simp [v, hφ _])
      _ = T.rank := by simp
      _ ≤ t.rankBudget := hr
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [h.state, h.M_le_L, h.R_pos, h.L_pos])

variable [Field K]

private theorem probe_cheap {T R : Gate t.ports K}
    (hT : Seam t T) (hR : LowRank t.rankBudget R) :
    ∃ a : t.ports.Index → Poly K, specialize K ∘ a = Gate.asFn (T + R) ∧
      ProbeOK (t.laurent.Price t.full) (20*t.L) (t.standard - 1) a := by
  obtain ⟨F,s,eF,nF⟩ := h.poly_seam hT
  obtain ⟨G,eG,nG⟩ := h.poly_rank hR
  let a := Gate.asFn (F + G)
  have eq {S : Type} [Semiring S] (φ : Poly K →+* S) :
      φ ∘ a = Gate.asFn (F.map φ + G.map φ) := by funext; exact map_add φ _ _
  refine ⟨a, by rw [eq, eF, eG], ?_⟩
  intro φ hφ
  obtain ⟨hr,nG⟩ := nG φ hφ
  rw [eq]
  refine ⟨?_, h.price_cheap (s.map φ) hr⟩
  rintro ⟨i,j⟩
  change ‖φ (F i j + G i j)‖ ≤ _
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (nF φ hφ i j) (nG i j)).trans
  calc
    _ = (2:ℝ) ^ (1 + 5*t.L) := by rw [Real.rpow_add (by norm_num), Real.rpow_one, two_mul]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h.L_ge])

private theorem probe_direction (T : t.ports.Index → K) :
    ∃ b : t.ports.Index → Poly K, specialize K ∘ b = T ∧
      ProbeOK (t.laurent.Price t.full) (20*t.L) (t.standard + 10*t.R) b := by
  refine ⟨fun i => MvPolynomial.X (T i), funext (fun _ => specialize_X _),
    fun φ hφ => ⟨fun i => ?_, h.price_all _⟩⟩
  rw [hφ]
  exact Real.one_le_rpow (by norm_num) (by linarith [h.L_pos])

end Target.Admissible

theorem SensorCore.assemblyStep [LaurentMultiplicity] : SensorCore where
  core t h := by
    obtain ⟨n,hn,f,hf,ne,van⟩ := h.separator
    refine ⟨n,hn,f,hf,ne,?_⟩
    intro K _ _ T R B hT hR
    obtain ⟨a,ea,ha⟩ := h.probe_cheap hT hR
    obtain ⟨b,eb,hb⟩ := h.probe_direction B.asFn
    rw [← ea, ← eb]
    exact interpolate van ha hb

end

end OAI.NumberTheory.Transcendence.Tensor.Sensor

end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerLocal
section

/-!
# Local estimates for split powers

The main estimate: if `f` vanishes to high order at a pair, and a small perturbation is
added to its base point, then `f` remains small through somewhat fewer terms. We gain
the smallness of the perturbation raised to the number of terms lost.

All bounds are in natural log scale. The parameter `c` below is 1 in archimedean estimates,
and may be 0 in nonarchimedean estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Finset

/-- A switch: 1 to use general triangle inequalities, or 0 in the ultrametric case. -/
def ArchCost (K : Type*) [NormedField K] (c : ℝ) : Prop :=
  c = 1 ∨ (c = 0 ∧ IsUltrametricDist K)

variable {K : Type*} [NormedField K] {c : ℝ}

namespace ArchCost

lemma nonneg (h : ArchCost K c) : 0 ≤ c := by rcases h with rfl | ⟨rfl, _⟩ <;> norm_num

lemma cast (h : ArchCost K c) {z : ℤ} {B : ℝ} (hz : |(z : ℝ)| ≤ exp B) :
    ‖(z : K)‖ ≤ exp (c * B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · rw [one_mul]
    apply le_trans _ hz
    simpa [Int.norm_eq_abs] using norm_zsmul_le z (1 : K)
  · simpa using IsUltrametricDist.norm_intCast_le_one K z

lemma sum (h : ArchCost K c) {ι : Type*} {s : Finset ι} {x : ι → K} {D B : ℝ}
    (hs : s.card ≤ exp D) (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∑ i ∈ s, x i‖ ≤ exp (c * D + B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · apply (norm_sum_le_of_le s hx).trans
    simpa [Real.exp_add] using mul_le_mul_of_nonneg_right hs (Real.exp_pos B).le
  · simpa using
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos B).le hx

lemma add (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x+y‖ ≤ exp (c + B) := by
  let z : Fin 2 → K := ![x,y]
  have h' := h.sum (s := univ) (x := z) (D := 1) (B := B)
    (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (by intro i _; fin_cases i <;> simpa [z])
  simpa [z, Fin.sum_univ_two] using h'

lemma sub (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x-y‖ ≤ exp (c + B) := by
  rw [sub_eq_add_neg]
  exact h.add hx (by simpa using hy)

end ArchCost

lemma expbound_mul {x y : K} {B C : ℝ} (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp C) :
    ‖x*y‖ ≤ exp (B+C) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

lemma expbound_prod {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∏ i ∈ s, x i‖ ≤ exp (s.card * B) := by
  rw [norm_prod, Real.exp_nat_mul, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hx

private lemma expbound_weaken {x : K} {A B : ℝ}
    (hx : ‖x‖ ≤ exp A) (h : A ≤ B) : ‖x‖ ≤ exp B :=
  hx.trans (Real.exp_le_exp.mpr h)

open Polynomial

private lemma powerset_bound {n : ℕ} (s : Finset (Fin n)) (j : ℕ) :
    ((s.powersetCard j).card : ℝ) ≤ exp n := by
  have hc : s.card ≤ n := by simpa using card_le_card (subset_univ s)
  have h : (s.powersetCard j).card ≤ 2^n := by
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) hc)
  apply (show ((s.powersetCard j).card : ℝ) ≤ 2^n by exact_mod_cast h).trans
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) n

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Local step. The error allowance is relative to the upper bound `H`, which helps
absorb archimedean losses in preprocessing the error. -/
lemma norm_splitDot_step [Infinite K] (hc : ArchCost K c)
    {f : (Fin n → I) → ℤ} {a b e : I → K} {D F θ θ' H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (ha : ∀ i, ‖a i‖ ≤ exp H)
    (hb : ∀ i, ‖b i‖ ≤ exp H)
    (hP : 0 ≤ P)
    (he : ∀ i, ‖e i‖ ≤ exp (H-P))
    (hvan : 0 < P → ∀ t : K, PairVanishes f θ' (a - e) (b + t • e))
    {j : ℕ} (hj : (j : ℝ) ≤ θ*n) :
    ‖splitDot f j a b‖ ≤ exp ((c * (D + F + 4) + H - (θ'-θ)*P)*n) := by
  let B := (c + H - (θ'-θ)*P) * n
  have hsub (x) : ‖(a-e) x‖ ≤ exp (c + H) :=
    hc.sub (ha x) (expbound_weaken (he x) (sub_le_self _ hP))
  rw [show a = a-e+e from (sub_add_cancel ..).symm, splitDot_translate]
  apply expbound_weaken (hc.sum (D := n) (B := c*(n*D) + (c*n + (c*n + (c*(F*n)+B))))
    (by simpa using Real.add_one_le_exp n) ?_)
  · unfold B; apply le_of_eq; ring
  intro k hk
  by_cases hk' : 0 < P ∧ (k : ℝ) ≤ θ'*n
  · rw [PairVanishes.rev_dir (hvan hk'.1) k hk'.2, coeff_zero, norm_zero]
    exact (Real.exp_pos _).le
  simp only [coeff_splitDot, Finset.mul_sum, Finset.sum_mul]
  have hd : ((univ : Finset (Fin n → I)).card : ℝ) ≤ exp (n*D) := by
    simpa [Fintype.card_fun, Real.exp_nat_mul] using pow_le_pow_left₀
      (Nat.cast_nonneg _) hD n
  refine hc.sum hd fun i _ ↦ hc.sum (powerset_bound ..) fun s hs ↦
    hc.sum (powerset_bound ..) fun t ht ↦ expbound_mul (hc.cast (hf i)) ?_
  apply expbound_weaken (expbound_mul (expbound_mul
    (expbound_prod fun _ _ ↦ hb _) (expbound_prod fun _ _ ↦ he _))
    (expbound_prod fun _ _ ↦ hsub _))
  obtain ⟨hs, hks⟩ := mem_powersetCard.mp hs
  obtain ⟨ht, hjt⟩ := mem_powersetCard.mp ht
  rw [card_sdiff_of_subset ht, card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card ht), Nat.cast_sub (card_le_card hs), hks, hjt,
    card_univ, Fintype.card_fin]
  have hgain : (θ'-θ)*n*P ≤ ((k:ℝ)-j)*P := by
    rcases hP.eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hk'' : θ'*n < (k:ℝ) := lt_of_not_ge fun h ↦ hk' ⟨hpos,h⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hj,hk'']) hP
  unfold B
  linarith only [hgain, mul_nonneg hc.nonneg (Nat.cast_nonneg (α:=ℝ) k)]

/-- Archimedean separation. A pair with base `a` and direction `Y-a` vanishing to
high order stays a definite distance from an integer point `Y` on which the form does not
vanish. Equivalently the direction may be taken to be `Y`, by `PairVanishes.add_base`. -/
lemma PairVanishes.far {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ} {Y : I → ℤ}
    (h : PairVanishes f θ a ((fun i ↦ (Y i : ℂ)) - a))
    {D F H P : ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hY : ∀ i, |(Y i : ℝ)| ≤ exp H)
    (hne : splitDot f 0 Y 0 ≠ 0)
    (hP : 0 ≤ P) (hgain : D + F + 4 + H < θ*P) :
    ¬ (∀ i, ‖(Y i : ℂ) - a i‖ ≤ exp (H-P)) := by
  intro he
  let y := (Int.castRingHom ℂ) ∘ Y
  have hy (i) : ‖y i‖ ≤ exp H := by simpa [y] using hY i
  have hv (_ : 0 < P) (t : ℂ) : PairVanishes f θ (y-(y-a)) (0 + t • (y-a)) := by
    rw [sub_sub_cancel, zero_add]
    exact h.smul_right _
  have hlo : 1 ≤ ‖splitDot f 0 y 0‖ := by
    rw [show (0 : I → ℂ) = (Int.castRingHom ℂ) ∘ (0 : I → ℤ) by ext; simp,
      ← map_splitDot, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  apply not_lt_of_ge hlo
  apply lt_of_le_of_lt <| norm_splitDot_step (θ := 0) (e := y-a)
    (Or.inl rfl) hD hf hy (fun _ ↦ by simpa using (Real.exp_pos H).le)
    hP he hv (by simp)
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith only [hgain]) (by exact_mod_cast hn)

end OAI.NumberTheory.Transcendence.Tensor.Dual

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep
section

/-!
# The split-power arithmetic step

This is a dual transfer. Each use spends a bit of multiplicity.
No degree or counting of branches, nor limits, enter here. We use this to
implement quantitative transfer rules (e.g., in the single-gate sensor).
-/

section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Arith Arith.Emb

theorem ArchCost.emb {K : Type*} [Field K] (v : Emb K) :
    ArchCost (completedAt v.base) (v.arch 1) := by
  unfold arch
  split
  case isTrue => exact Or.inl rfl
  case isFalse h => exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem vanish_adelic {x : K} {H : Emb K → ℝ} (hH : light H) (h : mean K H < 0)
    (hx : ∀ v : Emb K, ‖v.cHom x‖ ≤ exp (H v)) :
    x = 0 := by
  by_contra hx'
  apply not_le.mpr h
  rw [← Emb.product_formula x]
  apply Emb.mean_mono (light_log x) hH
  intro v
  exact (Real.log_le_iff_le_exp (v.abv.pos hx')).mpr (by simpa using hx v)

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Spend multiplicity in return for errors at suitable places. The errors are paid
for in the exponent with multiplicity equal to the budget spent. -/
theorem PairVanishes.step {f : (Fin n → I) → ℤ} {a b : I → K}
    {D F θ θ' : ℝ} {H P : Emb K → ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hP₀ : ∀ v, 0 ≤ P v)
    (ha : ∀ (v : Emb K) i, ‖v.cHom (a i)‖ ≤ exp (H v))
    (hb : ∀ (v : Emb K) i, ‖v.cHom (b i)‖ ≤ exp (H v))
    (hcost : D + F + 4 + mean K H < (θ'-θ)*mean K P)
    (hstep : ∀ v : Emb K, 0 < P v →
      ∃ e, (∀ i, ‖e i‖ ≤ exp (H v - P v)) ∧
        (∀ t : completedAt v.base, PairVanishes f θ' (v.cHom ∘ a - e) (v.cHom ∘ b + t • e))) :
    PairVanishes f θ a b := by
  intro j hj
  have hd := light_arch (K := K) (D+F+4)
  apply vanish_adelic (((hd.add hH).sub (hP.const_mul (θ'-θ))).const_mul n)
  · rw [mean_const_mul, mean_sub, mean_add, mean_arch, mean_const_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) (sub_neg.mpr hcost)
  intro v
  have heq : v.arch (D+F+4) = v.arch 1 * (D+F+4) := by
    unfold arch; split <;> simp
  rw [map_splitDot, mul_comm (n : ℝ), heq]
  by_cases h : 0 < P v
  · obtain ⟨e, he, hv⟩ := hstep v h
    exact norm_splitDot_step (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v) he (fun _ => hv) hj
  · exact norm_splitDot_step (e := 0) (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v)
      (fun _ => by simpa using (Real.exp_pos _).le) (fun h' => (h h').elim) hj

end OAI.NumberTheory.Transcendence.Tensor.Dual

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Sensor.Transfer
section

/-!
# Arithmetic transfer in the sensor

We implement all the rules of the single-gate game from just the multiplicity core.
Work in dual form: we keep one integral functional fixed. Defeat of a gate will
mean it passes all the corresponding multiplicity tests after restriction to target
size, with allowed rank corrections.

* Field passage and closedness are free, because parameters can be moved polynomially.
* The arithmetic transfer rule is now the split-power step with multiplicity as fuel.
  To avoid any dependence on raw format sizes or heights of test parameters:
  (1) after fixing the gate we can sparsify the restriction (even if other
  continuations don't implement the same restrictions anymore!); and
  (2) it suffices to test on roots of unity.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open OAI.NumberTheory.Transcendence.Tensor.Dual MatrixApprox

namespace Impl
variable {p q : Ports} {K L : Type} {n : ℕ} {f : (Fin n → q.Index) → ℤ}
  {θ θ' r r' : ℝ}

lemma asFn_map (A : Gate q K) (φ : K → L) :
    φ ∘ A.asFn = Gate.asFn (p := q) (A.map φ) := rfl

lemma restrict_map_twice {R : Type} (g : Restr p q K) (φ : K → L) (ψ : L → R) :
    (g.map φ).map ψ = g.map (ψ ∘ φ) := rfl

section
variable [Field K] [Field L] {M X : Gate p K}

/-- Defeat = vanishing against all tests. -/
def Loses (f : (Fin n → q.Index) → ℤ) (θ r : ℝ) (M : Gate p K) : Prop :=
  ∀ (g : Restr p q K) (X : Gate q K), LowRank r X →
    ∀ B : Gate q K, PairVanishes f θ (Gate.asFn (g.act M + X)) B.asFn

lemma Loses.mono (h : Loses f θ' r' M) (hθ : θ ≤ θ') (hr : r ≤ r') :
    Loses f θ r M :=
  fun g X hX B => (h g X (hX.mono hr) B).mono hθ

lemma Loses.restrict (h : Loses f θ r M) {p' : Ports} (g : Restr p p' K) :
    Loses f θ r (g.act M) := by
  intro k X hX
  rw [← Restr.comp_act]
  exact h _ _ hX

lemma Loses.add (h : Loses f θ (r+r') M) (hX : LowRank r' X) :
    Loses f θ r (M + X) := by
  intro g Y hY
  rw [Restr.act_add, add_assoc, add_comm _ Y]
  exact h _ _ (hY.add (g.act_lowRank hX))

open MvPolynomial

lemma loses_zcl (h : M.asFn ∈ zcl (Gate.asFn '' {N | Loses f θ r N})) :
    Loses f θ r M := by
  intro g Y hY B
  let P : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => MvPolynomial.X (i,j)
  let a := Gate.asFn ((g.map C).act P + Y.map C)
  let b := Gate.asFn (p := q) (B.map (C (σ := p.Index)))
  have eva (N : Gate p K) : eval N.asFn ∘ a = Gate.asFn (g.act N + Y) := by
    have eC : eval N.asFn ∘ C = id := by ext; simp
    have eP : P.map (eval N.asFn) = N := by ext; simp [P, Gate.asFn]
    unfold a
    rw [asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
      restrict_map_twice, Matrix.map_map, eC, eP]
    rfl
  have evb (x : p.Index → K) : eval x ∘ b = B.asFn := by ext; simp [b, Gate.asFn]
  rw [← eva, ← evb M.asFn]
  refine PairVanishes.of_zcl _ _ ?_ h
  rintro _ ⟨N,hN,rfl⟩
  rw [eva, evb]
  exact hN g Y hY B

/-- It suffices to use sparsified restrictions, rank factorizations of controlled
inner size, and replacement of all nonzero parameters by elements of an infinite
set in the ground field. -/
lemma loses_grid (φ : K →+* L) {S : Set K} (hS : S.Infinite)
    (h : ∀ (g : Restr p q L), g.AllSparse (Fintype.card q.Index) →
      ∀ m : ℕ, m ≤ Fintype.card (q.A × q.W) → (m : ℝ) ≤ r →
        ∀ (U : Matrix (q.C × q.B) (Fin m) L) (V : Matrix (Fin m) (q.A × q.W) L) (B : Gate q L)
          (z : L → K), z 0 = 0 → (∀ x, z x = 0 ∨ z x ∈ S) →
          PairVanishes f θ
            (Gate.asFn ((g.map z).act M + U.map z * V.map z))
            (Gate.asFn (p := q) (B.map z))) :
    Loses (p := p) f θ r (M.map φ) := by
  classical
  intro k Y hY B
  obtain ⟨g, eg, sg⟩ := k.exists_allSparse (M.map φ)
  obtain ⟨U,V,eY⟩ := factor_rank Y
  let z (x : L) : MvPolynomial L K := if x = 0 then 0 else MvPolynomial.X x
  have hp : PairVanishes f θ
      (Gate.asFn ((g.map z).act (M.map C) + U.map z * V.map z))
      (Gate.asFn (p := q) (B.map z)) := by
    apply PairVanishes.of_grid _ (fun _ => hS)
    intro x hx
    have em : (M.map C).map (eval x) = M := by ext; simp
    rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
      restrict_map_twice, em, Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map]
    apply h g sg _ Y.rank_le_card_width hY U V B _ (by simp [z])
    intro i
    by_cases hi : i = 0
    · left; simp [z, hi]
    · right; simpa [z, hi] using hx i
  have hv := hp.map (eval₂Hom φ id)
  have ez : eval₂Hom φ id ∘ z = id := by
    ext i
    by_cases hi : i = 0 <;> simp [z, hi]
  have em : (M.map C).map (eval₂Hom φ (id : L → L)) = M.map φ := by ext; simp
  rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map,
    restrict_map_twice, em, Matrix.map_mul, Matrix.map_map, Matrix.map_map, Matrix.map_map,
    ez] at hv
  rw [← eg, ← eY]
  exact hv

lemma low_prod {m : ℕ} (U : Matrix (q.C × q.B) (Fin m) K) (V : Matrix (Fin m) (q.A × q.W) K)
    (hr : (m : ℝ) ≤ r) : LowRank r (U*V) :=
  (LowRank.mul U V).mono (by simpa)

lemma loses_map [Infinite K] (φ : K →+* L) :
    Loses (p := p) f θ r (M.map φ) ↔ Loses f θ r M := by
  constructor
  · intro h g Y hY B
    apply (PairVanishes.map_iff φ φ.injective).mp
    rw [asFn_map, asFn_map, Matrix.map_add _ (map_add _), Restr.act_map]
    exact h _ _ (hY.map φ) _
  · intro h
    apply loses_grid φ (Set.infinite_univ)
    intro g _ m _ hr U V B z _ _
    exact h _ _ (low_prod _ _ hr) _

end

/-! ## Estimates at one place -/

open Real (exp)
open Matrix

section
variable [NormedField K] {α β γ δ : Type} {c D a b : ℝ} {d : ℕ}

lemma small_kron {A : Matrix α β K} {B : Matrix γ δ K}
    (hA : MatSmall 0 A) (hB : MatSmall 0 B) : MatSmall 0 (A.kronecker B) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  exact (add_zero (0 : ℝ)) ▸ expbound_mul (hA i j) (hB k l)

lemma small_right [Fintype β] (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall a A) (hB : MatSmall 0 B)
    (h : Restr.Sparse d B) : MatSmall (c * D + a) (A*B) := by
  obtain ⟨s,hs,h⟩ := h.exists_rows
  intro i j
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ s)]
  · apply hc.sum ((Nat.cast_le.mpr hs).trans hd)
    intro k _
    simpa only [add_zero] using expbound_mul (hA i k) (hB k j)
  · intro k _ hk
    rw [h k hk, mul_zero]

lemma small_left [Fintype β] (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall 0 A) (hB : MatSmall b B)
    (h : Restr.Sparse d A) : MatSmall (c * D + b) (A*B) := by
  simpa using (small_right hc hd hB.transpose hA.transpose h.transpose).transpose

lemma small_prod [Fintype β] (hc : ArchCost K c) (hd : (Fintype.card β : ℝ) ≤ exp D)
    {A : Matrix α β K} {B : Matrix β γ K} (hA : MatSmall 0 A) (hB : MatSmall 0 B) :
    MatSmall (c * D) (A*B) := by
  intro i j
  rw [Matrix.mul_apply, ← add_zero (c*D), ← add_zero (0 : ℝ)]
  exact hc.sum (by simpa) (fun k _ => expbound_mul (hA i k) (hB k j))

lemma small_map {z : L → K} (hz : ∀ x, ‖z x‖ ≤ exp 0) (A : Matrix α β L) :
    MatSmall 0 (A.map z) := fun _ _ => hz _

variable [Zero L] {z : L → K} {g : Restr p q L} {N : Gate p K}

lemma small_res (hc : ArchCost K c) (hd : (d : ℝ) ≤ exp D) (sg : g.AllSparse d)
    (hz₀ : z 0 = 0) (hz : ∀ x, ‖z x‖ ≤ exp 0)
    (hN : MatSmall a N) :
    MatSmall (c*(4*D) + a) ((g.map z).act N) := by
  have hd₂ : ((d*d : ℕ) : ℝ) ≤ exp (D+D) := by
    rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hd hd (Nat.cast_nonneg _) (Real.exp_pos _).le
  have sg' := sg.map hz₀
  have hcb := small_kron (small_map hz g.c) (small_map hz g.b)
  have haw := small_kron (small_map hz g.a) (small_map hz g.w)
  rw [show c*(4*D)+a = c*(D+D)+(c*(D+D)+a) by ring]
  exact small_right hc hd₂ (small_left hc hd₂ hcb hN (sg'.c.kronecker sg'.b)) haw
    (sg'.a.kronecker sg'.w)

lemma small_input (hc : ArchCost K c) (hD : 0 ≤ D) (hd : (d : ℝ) ≤ exp D) (sg : g.AllSparse d)
    (hz₀ : z 0 = 0) (hz : ∀ x, ‖z x‖ ≤ exp 0)
    {m : ℕ} (U : Matrix (q.C × q.B) (Fin m) L) (V : Matrix (Fin m) (q.A × q.W) L)
    (hm : (m : ℝ) ≤ exp D)
    (ha : 0 ≤ a) (hN : MatSmall a N) :
    MatSmall (c*(1+4*D) + a) ((g.map z).act N + U.map z * V.map z) := by
  have h₁ := small_res hc hd sg hz₀ hz hN
  have h₂ := small_prod hc (D := D) (by simpa) (small_map hz U) (small_map hz V)
  have hl : c*D ≤ c*(4*D) + a := by linarith [mul_nonneg hc.nonneg hD]
  rw [show c*(1+4*D)+a = c+(c*(4*D)+a) by ring]
  exact fun i j => hc.add (h₁ i j) (h₂.mono hl i j)

end

/-! ## Transfer -/

open Arith Arith.Emb

lemma root_short (v : Emb qbar) {z : L → qbar} (hz : ∀ x, z x = 0 ∨ IsOfFinOrder (z x)) (x : L) :
    ‖(v.cHom ∘ z) x‖ ≤ exp 0 := by
  rw [Real.exp_zero]
  rcases hz x with h | h
  · simp [h]
  · exact (v.cHom.toMonoidHom.isOfFinOrder h).norm_eq_one.le

lemma arch_scale (v : Emb qbar) (a : ℝ) : v.arch a = v.arch 1 * a := by
  unfold arch; split <;> simp

lemma loses_step {M : Gate p qbar} {H P : Emb qbar → ℝ}
    {D F : ℝ} (hD : 0 ≤ D) (hd : (Fintype.card q.Index : ℝ) ≤ exp D)
    (hd' : (Fintype.card (q.A × q.W) : ℝ) ≤ exp D)
    (hn : 0 < n) (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : D + F + 4 + (1 + 4*D + mean qbar H) < (θ'-θ) * mean qbar P)
    (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
    (hstep : ∀ v : Emb qbar, 0 < P v →
      ∃ N : Gate p _, Loses f θ' r N ∧ MatSmall (-P v) (M.map v.cHom - N)) :
    Loses f θ r M := by
  suffices Loses (p := p) f θ r (M.map (RingHom.id _)) from this
  apply loses_grid _ (infinite_roots _)
  intro g sg m hm hr U V B z hz₀ hz
  have hm' := (Nat.cast_le.mpr hm).trans hd'
  have h0 (v : Emb qbar) : (v.cHom ∘ z) 0 = 0 := by simp [hz₀]
  have ein (v : Emb qbar) :
      v.cHom ∘ Gate.asFn ((g.map z).act M + U.map z * V.map z) =
        Gate.asFn ((g.map (v.cHom ∘ z)).act (M.map v.cHom) +
          U.map (v.cHom ∘ z) * V.map (v.cHom ∘ z)) := by
    rw [asFn_map, Matrix.map_add _ (map_add _), Restr.act_map, Matrix.map_mul]
    rfl
  apply PairVanishes.step (θ' := θ') hn hd hf ((light_arch (1+4*D)).add hH) hP hP₀
  · intro v i
    rw [← Function.comp_apply (f := v.cHom), ein, arch_scale]
    exact small_input (ArchCost.emb v) hD hd sg (h0 v) (root_short v hz) U V hm'
      (hH₀ v) (hheight v) i.1 i.2
  · intro v i
    exact (root_short v hz _).trans (Real.exp_le_exp.mpr
      (add_nonneg (v.arch_nonneg (by positivity)) (hH₀ v)))
  · rw [mean_add, mean_arch]; exact hcost
  intro v hv
  obtain ⟨N,hN,herr⟩ := hstep v hv
  rw [ein]
  let k := g.map (v.cHom ∘ z)
  let X : Gate q _ := U.map (v.cHom ∘ z) * V.map (v.cHom ∘ z)
  let E := k.act (M.map v.cHom - N)
  refine ⟨E.asFn, ?_, fun t => ?_⟩
  · have he := small_res (ArchCost.emb v) hd sg (h0 v) (root_short v hz) herr
    have hl : v.arch 1 * (4*D) + -P v ≤ v.arch (1+4*D) + H v - P v := by
      rw [arch_scale _ (1+4*D)]
      linarith only [hH₀ v, v.arch_nonneg zero_le_one]
    exact fun i => he.mono hl i.1 i.2
  · have ee : Gate.asFn (k.act (M.map v.cHom) + X) - E.asFn =
        Gate.asFn (k.act N + X) := by
      change Gate.asFn (_ - k.act _) = _
      congr 1
      rw [k.act_sub]
      abel
    rw [ee]
    exact hN k X (low_prod _ _ hr) (B.map (v.cHom ∘ z) + t • E)

/-! ## Constants -/

lemma pow_le_exp {a : ℝ} (h : 0 ≤ a) : (2 : ℝ)^a ≤ exp a := by
  calc
    _ ≤ (exp 1)^a := Real.rpow_le_rpow (by norm_num)
      (by linarith [Real.add_one_le_exp 1]) h
    _ = _ := by rw [← Real.exp_mul, one_mul]

def fuel (R t : ℝ) := (1+t) / R^6

lemma fuel_mono (R : ℝ) : Monotone (fuel R) := fun _ _ h =>
  div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma fuel_le {R t : ℝ} (hR : 10 ≤ R) (ht : t ≤ 1) : fuel R t ≤ 1 / R^5 := by
  have h : 0 < R := by linarith
  rw [fuel, div_le_div_iff₀ (by positivity) (by positivity), pow_succ R 5, one_mul, mul_comm _ R]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

set_option maxRecDepth 4000 in
lemma fuel_cost {R L H P t t' : ℝ} (hR : 5000 ≤ R) (hL : 10 ≤ L) (hH : 0 ≤ H)
    (hc : R^100*(L+H) ≤ (t'-t)*P) :
    5*L + R^20*L + 4 + (1 + 4*(5*L) + H) < (fuel R t' - fuel R t)*P := by
  have h : 1 ≤ R := by linarith
  have hlo : 26 + R^20 ≤ R^94 := by
    apply le_trans _ (pow_le_pow_right₀ h (show 21 ≤ 94 by decide))
    linarith only [mul_le_mul_of_nonneg_left hR (show 0 ≤ R^20 by positivity), one_le_pow₀ (n := 20) h]
  calc
    _ < R^94*(L+H) := by
      linarith only [hL, mul_le_mul_of_nonneg_right hlo (show 0 ≤ L by linarith),
        mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 94) h) hH]
    _ ≤ _ := by
      rw [fuel, fuel, ← sub_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hc]

set_option maxRecDepth 4000 in
lemma fuel_gain {R L : ℝ} (hR : 5000 ≤ R) (hL : 10 ≤ L) :
    5*L + R^20*L + 4 + 0 < fuel R 0 * (R^100*L) := by
  have h := fuel_cost hR hL (H := 0) le_rfl (P := R^100*L) (t := -1) (t' := 0) (by simp)
  rw [show fuel R (-1) = 0 by simp [fuel]] at h
  linarith only [hL, h]

/-! ## Separation -/

lemma loses_far {f : (Fin n → q.Index) → ℤ} {Y : Gate q ℤ} {M : Gate q ℂ}
    (h : Loses f θ 0 M)
    {D F P : ℝ} (hd : (Fintype.card q.Index : ℝ) ≤ exp D)
    (hn : 0 < n) (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hne : splitDot f 0 Y.asFn Y.asFn ≠ 0)
    (hY : ∀ i j, |(Y i j : ℝ)| ≤ 1)
    (hP : 0 ≤ P) (hg : D + F + 4 + 0 < θ*P) :
    ¬ MatSmall (-P) (M - Y.map (Int.castRingHom ℂ)) := by
  have hv := h (Restr.id q ℂ) 0 LowRank.zero (Y.map (Int.castRingHom ℂ) - M)
  rw [Restr.id_act, add_zero] at hv
  have hne' : splitDot f 0 Y.asFn 0 ≠ 0 := by simpa [splitDot_zero] using hne
  intro herr
  exact PairVanishes.far hv hn hd hf (fun i => by rw [Real.exp_zero]; exact hY _ _) hne' hP hg
    (fun i => by rw [zero_sub, norm_sub_rev]; exact herr _ _)

end Impl

open Impl
open Real (exp)

set_option maxRecDepth 4000 in
/-- It remains to supply the core, independently of any place data. -/
theorem Core.defender {s : Target} (hc : Core s) (hs : s.Admissible) :
    Nonempty (Defender s) := by
  obtain ⟨n, hn, f, hf, hne, hseam⟩ := hc
  have hR := hs.R_pos
  have hL := hs.L_pos
  have hD : 0 ≤ 5*s.L := by positivity
  have hd := hs.card_index.trans (pow_le_exp hD)
  have hd' := hs.card_columns.trans ((pow_le_exp (by positivity)).trans
    (Real.exp_le_exp.mpr (show 2*s.L ≤ 5*s.L by linarith)))
  have hf' (i) := (hf i).trans (pow_le_exp (by positivity))
  exact ⟨{
    defeated := fun t => Loses f (fuel s.R t)
    mono := fun ht hr h => h.mono (fuel_mono _ ht) hr
    restrict := fun g h => h.restrict g
    rank_add_move := fun h => h.add
    map_iff := fun φ => loses_map φ
    of_mem_zcl := loses_zcl
    step := fun _ _ _ _ _ hH hP hH₀ hP₀ hcost =>
      loses_step hD hd hd' hn hf' hH hP hH₀ hP₀
        (fuel_cost hs.R_large hs.L_ge (Arith.Emb.mean_nonneg hH hH₀) hcost)
    terminal := fun ht hr h g _ hX B =>
      (hseam _ _ B (h.act g) (hX.mono hr)).mono (fuel_le hs.R_ge ht)
    good := by
      intro M h herr
      have hY (i j) : |(s.ideal ℤ i j : ℝ)| ≤ 1 := by
        simp only [Target.ideal, Matrix.of_apply]
        split <;> simp
      exact loses_far h hd hn hf' hne hY (by positivity) (fuel_gain hs.R_large hs.L_ge)
        (by rwa [s.map_ideal])
  }⟩

theorem SensorStrong.assemblyStep [SensorCore] : SensorStrong :=
  ⟨fun s h => (SensorCore.core s h).defender h⟩

end OAI.NumberTheory.Transcendence.Tensor.Sensor

end
end
