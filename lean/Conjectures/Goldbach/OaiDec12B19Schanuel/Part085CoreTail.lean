import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Truncation
section

/-!
# Two-sided truncation on a shifted lattice

Fee = cost of clipping = smallest distance to an allowed strip.
Equivalently, hypotenuse of the two oriented tails.

With strike convention at negative input this gives `Tail` (local,
not a global instance), plus W and market compatibility. On a
complete book these fees always vanish at large strikes in the
limit; what is important is controlling this uniformly.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open CAT
open scoped unitInterval

variable {X : Type*} [Lattice X] [Book X]

lemma clip_time_strip (x y : X) (s t : ℝ) :
    Strip (clip x y s) (clip x y t) |s-t| := by
  have h (s t : ℝ) : clip x y s ≤ shift (clip x y t) |s-t| := by
    have b := abs_sub_le_iff.mp (le_refl |s-t|)
    rw [clip, clip, shift_sup, shift_inf, shift_shift, shift_shift]
    exact sup_le_sup (inf_le_inf (le_shift _ (abs_nonneg _))
      (shift_mono_right _ (by linarith))) (shift_mono_right _ (by linarith))
  exact ⟨h s t, by rw [abs_sub_comm]; exact h t s⟩

variable [MetricSpace X] [Priced X] {x y z : X} {s : ℝ}

lemma dist_clip_comm (x y : X) (hs : 0 ≤ s) :
    dist x (clip x y s) = dist y (clip y x s) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_clip_sq x y hs, dist_clip_sq y x hs, add_comm]

lemma clip_nearest (h : Strip z y s) (x : X) : dist x (clip x y s) ≤ dist x z := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_clip_sq x y h.nonneg, dist_sq_tail]
  refine add_le_add (pow_le_pow_left₀ (tail_nonneg ..) ?_ _)
    (pow_le_pow_left₀ (tail_nonneg ..) ?_ _)
  · simpa [tail_shift_right] using tail_mono_right x h.2 s
  · simpa [tail_shift_left] using tail_anti_left h.1 x 0

lemma dist_clip_le_of_strip (x y : X) {z w : X} (h : Strip z w s) :
    dist x (clip x y s) ≤ dist x z + dist y w := by
  apply (clip_nearest (clip_strip z y h.nonneg) x).trans
  refine (dist_triangle _ z _).trans (add_le_add le_rfl ?_)
  rw [dist_clip_comm _ _ h.nonneg]
  exact clip_nearest h.symm y

variable [sp : CAT.Space X]

abbrev clipTail : Tail X where
  tailNorm x y s := dist x (clip x y (max s 0))
  tailNorm_nonneg _ _ _ := dist_nonneg
  tailNorm_comm _ _ _ := dist_clip_comm _ _ (le_max_right ..)
  tailNorm_antitone x y _ _ le :=
    clip_nearest ((clip_strip x y (le_max_right ..)).mono (max_le_max_right _ le)) x
  tailNorm_of_nonpos x y s hs := by
    rw [max_eq_right hs, clip]
    simp
  tailNorm_lip x y s t := by
    rw [dist_comm x, dist_comm x]
    apply (abs_dist_sub_le ..).trans
    exact (clip_time_strip ..).dist_le.trans (abs_max_sub_max_le_abs ..)
  tailNorm_triangle x y z s t hs ht := by
    rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), dist_clip_comm y z ht]
    exact dist_clip_le_of_strip x z ((clip_strip x y hs).trans (clip_strip z y ht).symm)
  tailNorm_chord_le x y z w s t hs ht r := by
    have h := (clip_strip x z hs).chord (clip_strip y w ht) r
    rw [max_eq_left h.nonneg, max_eq_left hs, max_eq_left ht]
    exact (clip_nearest h _).trans (dist_chord_le ..)

local instance fieldsch19405p0 : OAI.schProjectionType (@clipTail) := @clipTail

lemma tailNorm_clip_def (x y : X) (s : ℝ) :
    @tailNorm X _ sp clipTail x y s = dist x (clip x y (max s 0)) := rfl

lemma clipWTail [WSpace X] [CompleteSpace X] [WOrder X] : WTail X where
  tailNorm_wCenter_le u v s := by
    let w : C(Circle, X) := ⟨fun z => clip (u z) (v z) (max s 0), continuous_clip_comp u.continuous v.continuous continuous_const⟩
    have h (z) : Strip (w z) (v z) (max s 0) := clip_strip _ _ (le_max_right ..)
    exact (clip_nearest (strip_wCenter h) (wCenter u)).trans (dist_wCenter_le u w)

open Circuit

variable {R : Type*} [GateSystem R]

lemma clipMassTail (V : R → Type*) [Wires V]
    [∀ A, Lattice (V A)] [∀ A, Book (V A)] [∀ A, MetricSpace (V A)] [∀ A, Priced (V A)]
    [∀ A, CAT.Space (V A)] [LatticeAction V] [IsometricGates V] : MassTail V where
  tailNorm_run _ _ _ _ := by
    rw [tailNorm_clip_def, tailNorm_clip_def, ← LatticeAction.run_clip, dist_run]
  tailNorm_pack_right _ _ _ _ := by
    rw [tailNorm_clip_def, tailNorm_clip_def, ← LatticeAction.clip_pack, dist_pack_right]

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Averages
section

/-!
# Panels

A panel assigns colors (from a finite palette index type) to rows at
each place in a mode register. It comes with an averaging functional,
the limit of placewise averages.

When an operation, modeled here by a relation, respects supremum and
shift and charges volume at the rates of a panel, it prices calls and
squared distance at those same rates.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

open Circuit Presentation ShiftedLattice Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A B M N : ThermalReg w} {J K : Type}

/-- An indexing of the rows of a register. The color type will
be finite. -/
structure Panel (M : ThermalReg w) (J : Type) where
  color : ∀ i, M i → J

namespace Panel

variable (p : Panel M J)

def comp (f : J → K) : Panel M K :=
  ⟨fun i k => f (p.color i k)⟩

def prod (q : Panel N K) : Panel ((GateSystem.pair M N)) (J × K) :=
  ⟨fun i k => (p.color i k.1, q.color i k.2)⟩

def reindex (e : ∀ i, M i ≃ N i) : Panel N J :=
  ⟨fun i k => p.color i ((e i).symm k)⟩

include p in
theorem nonempty : Nonempty J := by
  obtain ⟨i, _⟩ := (eventually_true (f := (w.U : Filter ι))).exists
  exact ⟨p.color i (Classical.arbitrary _)⟩

open MatrixIso

variable [Finite J]

def avg (f : J → ℝ) : ℝ :=
  limUnder w.U (fun i => 𝔼 k, f (p.color i k))

private theorem avg_spec (f : J → ℝ) :
    Tendsto (fun i => 𝔼 k, f (p.color i k)) w.U (𝓝 (p.avg f)) ∧
      Admissible w.U M.toFrame (fun i k => f (p.color i k) - p.avg f) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun j => f j ^ 2)
  obtain ⟨c, hc, ha⟩ := Admissible.recenter (X := M) (u := w.U)
    (s := fun i k => f (p.color i k))
    (.of_forall fun _ => Finset.expect_le Finset.univ_nonempty fun _ _ => hC _)
  rw [avg, hc.limUnder_eq]
  exact ⟨hc, ha⟩

theorem tendsto (f : J → ℝ) :
    Tendsto (fun i => 𝔼 k, f (p.color i k)) w.U (𝓝 (p.avg f)) :=
  (p.avg_spec f).1

theorem admissible (f : J → ℝ) :
    Admissible w.U M.toFrame (fun i k => f (p.color i k) - p.avg f) :=
  (p.avg_spec f).2

theorem avg_const (r : ℝ) : p.avg (fun _ => r) = r :=
  tendsto_nhds_unique (p.tendsto _) (by simp)

theorem avg_add (f g : J → ℝ) :
    p.avg (fun j => f j + g j) = p.avg f + p.avg g :=
  tendsto_nhds_unique (p.tendsto _) (by
    simpa only [Finset.expect_add_distrib] using (p.tendsto f).add (p.tendsto g))

theorem avg_mul (r : ℝ) (f : J → ℝ) :
    p.avg (fun j => r * f j) = r * p.avg f :=
  tendsto_nhds_unique (p.tendsto _) (by
    simpa only [← Finset.mul_expect] using (p.tendsto f).const_mul r)

private def lin : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun := p.avg
  map_add' := p.avg_add
  map_smul' := p.avg_mul

theorem avg_sub (f g : J → ℝ) :
    p.avg (fun j => f j - g j) = p.avg f - p.avg g :=
  map_sub p.lin f g

theorem avg_le {f : J → ℝ} {r : ℝ} (h : ∀ j, f j ≤ r) : p.avg f ≤ r :=
  le_of_tendsto' (p.tendsto f) fun _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => h _

open MeasureTheory

theorem integral_avg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → J → ℝ} (h : ∀ j, Integrable (f · j) μ) :
    (∫ t, p.avg (f t) ∂μ) = p.avg (fun j => ∫ t, f t j ∂μ) := by
  let := Fintype.ofFinite J
  rw [← funext (eval_integral h)]
  exact p.lin.toContinuousLinearMap.integral_comp_comm (.of_eval h)

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y]

/-- Input and output are related compatibly with sup, shift,
and volume at panel rates (up to a constant). -/
structure Meter (c : ℝ) (R : (J → X) → Y → Prop) : Prop where
  sup {x y z w} (hx : R x z) (hy : R y w) : R (x ⊔ y) (z ⊔ w)
  slide {x z} (hx : R x z) (t : ℝ) : R (fun j => shift (x j) t) (shift z t)
  cost {x z} (hx : R x z) : vol z = c + p.avg (fun j => vol (x j))

variable {p} {c : ℝ} {R : (J → X) → Y → Prop}
variable {x y : J → X} {z z' : Y}

theorem Meter.gap_eq (h : p.Meter c R) (hx : R x z) (hy : R y z') :
    gap z z' = p.avg (fun j => gap (x j) (y j)) := by
  unfold gap
  rw [h.cost (h.sup hx hy), h.cost hy, add_sub_add_left_eq_sub, ← p.avg_sub]
  rfl

theorem Meter.call_eq (h : p.Meter c R) (hx : R x z) (hy : R y z') (t : ℝ) :
    call z z' t = p.avg (fun j => call (x j) (y j) t) :=
  h.gap_eq hy (h.slide hx t)

variable [MetricSpace X] [Priced X] [MetricSpace Y] [Priced Y]

theorem Meter.dist_sq (h : p.Meter c R) (hx : R x z) (hy : R y z') :
    dist z z' ^ 2 = p.avg (fun j => dist (x j) (y j) ^ 2) := by
  simp only [Priced.dist_sq, h.call_eq hx hy, h.call_eq hy hx, ← p.avg_add]
  rw [integral_avg, p.avg_mul]
  exact fun j => (integrable_call_Ioi (x j) (y j) _).add (integrable_call_Ioi (y j) (x j) _)

theorem Meter.dist_le (h : p.Meter c R) (hx : R x z) (hy : R y z') {d : ℝ}
    (hd : ∀ j, dist (x j) (y j) ≤ d) :
    dist z z' ≤ d := by
  let := p.nonempty
  apply le_of_sq_le_sq _ (dist_nonneg.trans (hd (Classical.arbitrary _)))
  rw [h.dist_sq hx hy]
  exact p.avg_le fun j => pow_le_pow_left₀ dist_nonneg (hd j) _

theorem Meter.unique (h : p.Meter c R) (hx : R x z) (hy : R x z') : z = z' :=
  dist_le_zero.mp (h.dist_le hx hy fun _ => dist_le_zero.mpr rfl)

/-- Fill a closed relation if already able to reach over tuples in
bounded strips. -/
theorem Meter.fill [CompleteSpace Y] (h : p.Meter c R)
    (reach : ∀ (y : J → X) (t : ℝ), 0 ≤ t →
      (∀ j k, Strip (y j) (y k) t) → ∃ z, R y z)
    (close : ∀ {y : ℕ → J → X} {z : ℕ → Y} {z' : Y},
      (∀ j, Tendsto (y · j) atTop (𝓝 (x j))) →
      Tendsto z atTop (𝓝 z') → (∀ n, R (y n) (z n)) → R x z') :
    ∃ z, R x z := by
  let := p.nonempty
  let b := x (Classical.arbitrary _)
  let y (n : ℕ) (j : J) := clip (x j) b n
  choose z hz using fun n => reach (y n) (n + (n : ℝ)) (by positivity) fun _ _ =>
    (clip_strip _ _ (Nat.cast_nonneg n)).trans (clip_strip _ _ (Nat.cast_nonneg n)).symm
  have hy (j) : Tendsto (y · j) atTop (𝓝 (x j)) :=
    (tendsto_clip (x j) b).comp tendsto_natCast_atTop_atTop
  let := Fintype.ofFinite J
  have cz : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mpr hy).cauchySeq ε hε
    exact ⟨N, fun m hm n hn =>
      (h.dist_le (hz m) (hz n) (dist_le_pi_dist _ _)).trans_lt (hN m hm n hn)⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete cz
  exact ⟨w, close hy hw hz⟩

end Panel

/-! ## Asymptotic order -/

variable {Y : Type*} [Lattice Y] [Book Y]

/-- Inequality to within a gap that tends to zero. -/
def Below (x y : ℝ → Y) : Prop :=
  Tendsto (fun r => gap (x r) (y r)) atTop (𝓝 0)

namespace Below

variable {x y z x' y' : ℝ → Y}

theorem of_eventually (h : ∀ᶠ r in atTop, x r ≤ y r) : Below x y :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => (gap_eq_zero.mpr hi).symm)

theorem refl (x : ℝ → Y) : Below x x :=
  of_eventually (.of_forall fun _ => le_rfl)

private theorem of_sum (h : Below x y) (h' : Below x' y')
    {a b : ℝ → Y} (hsum : ∀ r, gap (a r) (b r) ≤ gap (x r) (y r) + gap (x' r) (y' r)) :
    Below a b :=
  squeeze_zero (fun _ => gap_nonneg ..) hsum (by simpa using Tendsto.add h h')

theorem trans (h : Below x y) (h' : Below y z) : Below x z :=
  h.of_sum h' fun _ => gap_triangle ..

theorem sup (h : Below x y) (h' : Below x' y') :
    Below (fun r => x r ⊔ x' r) (fun r => y r ⊔ y' r) :=
  h.of_sum h' fun _ => gap_sup_le ..

theorem inf (h : Below x y) (h' : Below x' y') :
    Below (fun r => x r ⊓ x' r) (fun r => y r ⊓ y' r) :=
  h.of_sum h' fun _ => gap_inf_le ..

theorem join (h : Below x z) (h' : Below y z) :
    Below (fun r => x r ⊔ y r) z := by
  simpa using h.sup h'

theorem meet (h : Below x y) (h' : Below x z) :
    Below x (fun r => y r ⊓ z r) := by
  simpa using h.inf h'

theorem slide (h : Below x y) (t : ℝ) :
    Below (fun r => shift (x r) t) (fun r => shift (y r) t) := by
  simpa only [Below, gap_shift] using h

theorem comp (h : Below x y) {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Below (fun r => x (f r)) (fun r => y (f r)) :=
  Tendsto.comp (f := f) (g := fun r => gap (x r) (y r)) h hf

theorem negligible [Light Y] (a b : Y) :
    Below (fun r => shift a (-r)) (fun _ => b) := by
  unfold Below
  simp only [← call_eq_gap]
  exact squeeze_zero (fun _ => call_nonneg ..) (fun _ => call_le_tail ..) (tendsto_tail b a)

variable [MetricSpace Y] [Priced Y]

/-- Pass to a limit under uniform approximation of both sides. -/
theorem close {xₙ yₙ : ℕ → ℝ → Y} {a b : ℕ → ℝ} (h : ∀ n, Below (xₙ n) (yₙ n))
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hx : ∀ n r, dist (x r) (xₙ n r) = a n)
    (hy : ∀ n r, dist (y r) (yₙ n r) = b n) : Below x y := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := ((ha.add hb).eventually
    (gt_mem_nhds (by simpa using half_pos hε : (0:ℝ) + 0 < ε / 2))).exists
  filter_upwards [Metric.tendsto_nhds.mp (h n) _ (half_pos hε)] with r hr
  apply (dist_triangle _ (gap (xₙ n r) (yₙ n r)) _).trans_lt
  rw [← add_halves ε]
  refine add_lt_add ((dist_gap_le ..).trans_lt ?_) hr
  rw [hx, hy]
  exact hn

variable {l u : Y}

private def test (l u a : Y) : ℝ := dist l a ^ 2 - dist u a ^ 2

private theorem test_le (hl : l ≤ u) (hu : u ≤ shift l 1) (a b : Y) :
    test l u a ≤ test l u b + 2 * gap a b := by
  apply (sq_sub_mono hl (le_sup_left (a := a) (b := b))).trans
  have h := sq_sub_le (le_sup_right (a := a) (b := b)) hu
  rw [dist_comm b, dist_comm _ u, dist_comm b, dist_comm _ l] at h
  unfold test gap
  linarith only [h]

/-- A squared-distance difference test determined by an asymptotic
order sandwich. -/
theorem test_eq (hl : l ≤ u) (hu : u ≤ shift l 1)
    {p : ℝ → Y} {a : Y} {d : ℝ}
    (hp : ∀ r, dist l (p r) ^ 2 - dist u (p r) ^ 2 = d)
    (h₁ : Below (fun r => p (-r)) (fun _ => a))
    (h₂ : Below (fun _ => a) p) :
    dist l a ^ 2 - dist u a ^ 2 = d := by
  change ∀ r, test l u (p r) = d at hp
  have ht {x y : ℝ → Y} (h : Below x y) (c : ℝ) :
      Tendsto (fun r => c + 2 * gap (x r) (y r)) atTop (𝓝 c) := by
    simpa using (Tendsto.const_mul 2 h).const_add c
  change test l u a = d
  refine le_antisymm (ge_of_tendsto' (ht h₂ _) fun r => ?_)
    (ge_of_tendsto' (ht h₁ _) fun r => ?_)
  · rw [← hp r]
    exact test_le hl hu ..
  · rw [← hp (-r)]
    exact test_le hl hu ..

end Below

/-! ## Compatibility with packing and gates -/

variable {X : ThermalReg w → Type u} [Wires X] [∀ A, Lattice (X A)]
variable [∀ A, Book (X A)] [LatticeAction X]
variable {x y : ℝ → X A}

open LatticeAction

theorem Below.pack_left (h : Below x y) (z : ℝ → X B) :
    Below (fun r => (Wiring.pack (z r) (x r))) (fun r => (Wiring.pack (z r) (y r))) := by
  simpa only [Below, gap_pack_left] using h

theorem Below.pack_right (h : Below x y) (z : ℝ → X B) :
    Below (fun r => (Wiring.pack (x r) (z r))) (fun r => (Wiring.pack (y r) (z r))) := by
  simpa only [Below, gap_pack_right] using h

theorem below_run (g : (GateSystem.Gate A B)) :
    Below (fun r => run g (x r)) (fun r => run g (y r)) ↔ Below x y := by
  simp only [Below, gap_run]

theorem Below.run_gate (h : Below x y) (g : (GateSystem.Gate A B)) :
    Below (fun r => run g (x r)) (fun r => run g (y r)) :=
  (below_run g).mpr h

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowScores
section

/-!
# Row scores painted diagonally

A panel turns scalar values (one per color) into row states. This
elementary case will power general state painting.

Each score list gives an admissible diagonal *up to overall
translation*. We bundle a door with a translation; its matrix includes
the temperature-exponential of the translation. This symbol pays
off when matching matrices, including across tensor products.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

open Circuit Presentation ShiftedLattice Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A B M N : ThermalReg w} {J K : Type}

open LatticeAction MatrixIso

/-- Temperature-exponential factor. -/
def fac (w : ThermalScale ι) (i : ι) (t : ℝ) : ℂ :=
  (Real.exp (t / w.temp i) : ℂ)

@[simp]
theorem fac_zero (i) : fac w i 0 = 1 := by simp [fac]

theorem fac_add (i) (s t : ℝ) : fac w i (s + t) = fac w i s * fac w i t := by
  rw [fac, add_div, Real.exp_add, Complex.ofReal_mul]
  rfl

theorem norm_fac (i) (s : ℝ) : ‖fac w i s‖ = Real.exp (s / w.temp i) := by
  simp [fac, -Complex.ofReal_exp]

/-- A shifted gate. -/
structure SG (A B : ThermalReg w) where
  d : (GateSystem.Gate A B)
  t : ℝ

namespace SG

variable {C : ThermalReg w}

def mat (g : SG A B) (i : ι) : Matrix (B i) (A i) ℂ :=
  fac w i g.t • g.d.mat i

def lift (d : (GateSystem.Gate A B)) : SG A B := ⟨d, 0⟩

def iden (A : ThermalReg w) : SG A A := lift idG

def add (g : SG A B) (t : ℝ) : SG A B := ⟨g.d, g.t + t⟩

def seq (g : SG A B) (h : SG B C) : SG A C :=
  ⟨(GateSystem.seq g.d h.d), g.t + h.t⟩

def par (g : SG M N) (h : SG A B) : SG ((GateSystem.pair M A)) ((GateSystem.pair N B)) :=
  ⟨(GateSystem.par g.d h.d), g.t + h.t⟩

@[simp]
theorem mat_lift (d : (GateSystem.Gate A B)) (i) : (lift d).mat i = d.mat i := by simp [lift, mat]

@[simp]
theorem mat_iden (i) : (iden A).mat i = 1 := by simp [iden]

theorem mat_add (g : SG A B) (t : ℝ) (i) :
    (g.add t).mat i = fac w i t • g.mat i := by
  simp only [mat, add, smul_smul]
  rw [add_comm, fac_add]

theorem mat_seq (g : SG A B) (h : SG B C) (i) :
    (g.seq h).mat i = h.mat i * g.mat i := by
  simp only [mat, seq, MatrixIso.mat_seq, fac_add]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

theorem mat_par (g : SG M N) (h : SG A B) (i) :
    (g.par h).mat i = g.mat i ⊗ₖ h.mat i := by
  simp only [mat, par, MatrixIso.mat_par, fac_add]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

variable {X : ThermalReg w → Type u} [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]

def act (g : SG A B) (x : X A) : X B :=
  shift (run g.d x) g.t

@[simp]
theorem act_lift (d : (GateSystem.Gate A B)) (x : X A) : (lift d).act x = run d x :=
  shift_zero _

@[simp]
theorem act_iden (x : X A) : (iden A).act x = x :=
  (act_lift _ _).trans (run_id _)

theorem act_add (g : SG A B) (t : ℝ) (x : X A) :
    (g.add t).act x = shift (g.act x) t :=
  (shift_shift _ _ _).symm

section
variable [LatticeAction X]

theorem act_seq (g : SG A B) (h : SG B C) (x : X A) :
    (g.seq h).act x = h.act (g.act x) := by
  simp only [act, seq, run_shift, shift_shift]
  rw [run_seq]

theorem act_par (g : SG M N) (h : SG A B) (x : X M) (y : X A) :
    (g.par h).act ((Wiring.pack x y)) = (Wiring.pack (g.act x) (h.act y)) := by
  simp only [act, par]
  rw [run_par, pack_shift, shift_pack, shift_shift]

end

variable [∀ A, MetricSpace (X A)] [Anchor X] [Gallery X]

/-- Tropical triangle-type inequality from a matrix difference identity. -/
theorem exchange (g h j k : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i - h.mat i = j.mat i - k.mat i)
    (x : X A) :
    g.act x ≤ h.act x ⊔ j.act x ⊔ k.act x := by
  refine (shift_mono_left g.t (Gallery.span g.d h.d j.d k.d
    (h.t - g.t) (j.t - g.t) (k.t - g.t) ?_ x)).trans_eq ?_
  · filter_upwards [he] with i hi
    refine ⟨fac w i (h.t - g.t), fac w i (j.t - g.t), -fac w i (k.t - g.t),
      (norm_fac ..).le, (norm_fac ..).le, by rw [norm_neg, norm_fac], ?_⟩
    have pack (a : SG A B) :
        fac w i (a.t - g.t) • a.d.mat i = fac w i (-g.t) • a.mat i := by
      rw [mat, smul_smul, ← fac_add, add_comm, ← sub_eq_add_neg]
    rw [neg_smul, pack, pack, pack, ← smul_add, ← smul_neg, ← smul_add]
    have hh : h.mat i + j.mat i + -k.mat i = g.mat i := by
      rw [add_assoc, ← sub_eq_add_neg, ← hi]; abel
    rw [hh, ← pack, sub_self, fac_zero, one_smul]
  · simp only [shift_sup, shift_shift, sub_add_cancel, act]

private theorem act_le (g h : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i = h.mat i) (x : X A) :
    g.act x ≤ h.act x :=
  (g.exchange h h h (he.mono fun i hi => by rw [hi]) x).trans (by simp)

theorem act_eq (g h : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i = h.mat i) (x : X A) :
    g.act x = h.act x :=
  le_antisymm (g.act_le h he x) (h.act_le g (he.mono fun _ hi => hi.symm) x)

variable [Light (X B)]

private theorem below_of (g h : ℝ → SG A B) (a b : SG A B)
    (he : ∀ r, ∀ᶠ i in w.U, (g r).mat i - (h r).mat i =
      (a.add (-r)).mat i - (b.add (-r)).mat i)
    (x : X A) (y : X B)
    (hh : Below (fun r => (h r).act x) (fun _ => y)) :
    Below (fun r => (g r).act x) (fun _ => y) :=
  (Below.of_eventually (.of_forall fun r => by
    simpa only [act_add] using exchange _ _ _ _ (he r) x)).trans
    ((hh.join (.negligible (a.act x) y)).join (.negligible (b.act x) y))

/-- Exchange gates under a decaying matrix difference, preserving
an asymptotic comparison with a fixed state. -/
theorem below_iff (g h : ℝ → SG A B) (a b : SG A B)
    (he : ∀ r, ∀ᶠ i in w.U, (g r).mat i - (h r).mat i =
      (a.add (-r)).mat i - (b.add (-r)).mat i)
    (x : X A) (y : X B) :
    Below (fun r => (g r).act x) (fun _ => y) ↔
      Below (fun r => (h r).act x) (fun _ => y) :=
  ⟨below_of h g b a (fun r => (he r).mono fun _ hi => by rw [← neg_sub, hi, neg_sub]) x y,
   below_of g h a b he x y⟩

end SG

namespace Panel

variable [Finite J] [Finite K]
variable (p : Panel M J) (q : Panel N K)

/-- Shifted diagonal gate with given scores. -/
def keys (s : J → ℝ) : SG M M :=
  ⟨MatrixIso.dial M (p.admissible s), p.avg s⟩

theorem mat_keys (s : J → ℝ) (i) :
    (p.keys s).mat i =
      Matrix.diagonal (fun k => fac w i (s (p.color i k))) := by
  simp only [SG.mat, keys, MatrixIso.mat_dial, MatrixIso.expDiag]
  rw [← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun k => ?_)
  change fac w i _ * fac w i _ = _
  rw [← fac_add, add_sub_cancel]

variable (X : ThermalReg w → Type u)
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]

/-- Row state from one real value per color. -/
def row (s : J → ℝ) : X M :=
  (p.keys s).act (basePt M)

theorem vol_row [LatticeAction X] (s : J → ℝ) :
    vol (p.row X s) = vol (basePt M : X M) + p.avg s := by
  rw [row, SG.act, vol_shift, vol_run]
  rfl

variable [Gallery X]

theorem row_shift (s : J → ℝ) (r : ℝ) :
    p.row X (fun j => s j + r) = shift (p.row X s) r := by
  rw [row, row, ← SG.act_add]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_add, mat_keys, mat_keys, ← Matrix.diagonal_smul]
  exact congrArg Matrix.diagonal (funext fun k => by rw [add_comm, fac_add]; rfl)

theorem row_zero :
    p.row X (fun _ => 0) = basePt M := by
  rw [row]
  refine (SG.act_eq _ (SG.iden M) (.of_forall fun i => ?_) _).trans (SG.act_iden _)
  simp [mat_keys]

theorem row_const (r : ℝ) :
    p.row X (fun _ => r) = shift (basePt M) r := by
  simpa only [zero_add, row_zero] using p.row_shift X (fun _ => 0) r

variable [LatticeAction X]

theorem row_le (p' : Panel M K) {s : J → ℝ} {t : K → ℝ}
    (h : ∀ i k, s (p.color i k) ≤ t (p'.color i k)) :
    p.row X s ≤ p'.row X t :=
  ((phaseInvariant_base X M).matching Gallery.span).mono
    (p.admissible s) (p'.admissible t) (p.avg s) (p'.avg t)
    (fun i k => by simpa using h i k)

theorem row_mono {s t : J → ℝ} (h : ∀ j, s j ≤ t j) :
    p.row X s ≤ p.row X t :=
  p.row_le X p (fun _ _ => h _)

theorem row_sup (s t : J → ℝ) :
    p.row X (s ⊔ t) = p.row X s ⊔ p.row X t :=
  ((phaseInvariant_base X M).matching Gallery.span).join
    (p.admissible (s ⊔ t)) (p.admissible s) (p.admissible t)
    (p.avg (s ⊔ t)) (p.avg s) (p.avg t) (by simp)

theorem row_pack (s : J → ℝ) (t : K → ℝ) :
    (Wiring.pack (p.row X s) (q.row X t)) =
      (p.prod q).row X (fun j => s j.1 + t j.2) := by
  rw [row, row, ← SG.act_par, row, Anchor.base_pair]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_par, mat_keys, mat_keys, Matrix.diagonal_kronecker_diagonal, mat_keys]
  exact congrArg Matrix.diagonal (funext fun k => (fac_add ..).symm)

theorem run_perm_row (s : J → ℝ) (e : ∀ i, M i ≃ N i) :
    run (MatrixIso.perm e) (p.row X s) = (p.reindex e).row X s := by
  rw [← SG.act_lift, row, ← SG.act_seq, row,
      ← run_perm_base (A := M) X e, ← SG.act_lift, ← SG.act_seq]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_seq, SG.mat_seq, SG.mat_lift, mat_perm, mat_keys, mat_keys]
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.pmat_apply]
  split_ifs with h
  · rw [one_mul, mul_one, ← h]; rfl
  · rw [zero_mul, mul_zero]

/-- Shifted copies of the base point on the individual colors correspond
to the row state on the whole register. -/
private def RowRelation (x : J → X M) (y : X M) : Prop :=
  ∃ s : J → ℝ, x = (fun j => shift (basePt M) (s j)) ∧ y = p.row X s

private theorem meterRow : p.Meter 0 (p.RowRelation X) where
  sup := by
    rintro _ _ _ _ ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩
    refine ⟨s ⊔ t, funext fun j => ?_, (p.row_sup X s t).symm⟩
    exact ((shift_mono_right _).map_sup (s j) (t j)).symm
  slide := by
    rintro _ _ ⟨s, rfl, rfl⟩ t
    exact ⟨_, funext fun _ => shift_shift .., (p.row_shift X s t).symm⟩
  cost := by
    rintro _ _ ⟨s, rfl, rfl⟩
    simp only [vol_row, vol_shift, avg_add, avg_const, zero_add]

variable [∀ A, Priced (X A)]

theorem row_dist_sq (s t : J → ℝ) :
    dist (p.row X s) (p.row X t) ^ 2 = p.avg (fun j => (s j - t j) ^ 2) := by
  simpa only [dist_shift_left, Real.dist_eq, sq_abs] using
    (p.meterRow X).dist_sq ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩

variable [∀ A, CAT.Space (X A)] [IsometricGates X]

private theorem dss {Y : Type*} [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y]
    (x y : Y) (a b : ℝ) :
    dist (shift x a) (shift y b) ^ 2 =
      dist x y ^ 2 + (a - b)^2 + 2 * (vol x - vol y) * (a - b) := by
  rw [← dist_shift _ _ (-b), shift_neg_cancel, shift_shift,
    dist_shift_sq, ← sub_eq_add_neg]
  ring

/-- Packing row-states with another wire. Centered rows are
balanced, so the only interference is via volume. -/
theorem row_pack_dist_sq (s t : J → ℝ) (x y : X A) :
    dist ((Wiring.pack (p.row X s) x)) ((Wiring.pack (p.row X t) y)) ^ 2 =
      p.avg (fun j => dist (shift x (s j)) (shift y (t j)) ^ 2) := by
  let z (r) : X M := run (p.keys r).d (basePt M)
  have row (r) : p.row X r = shift (z r) (p.avg r) := rfl
  have bal (r) : Balanced (basePt M) (z r) := Anchor.run_balanced _
  simp only [dss, p.avg_add, p.avg_mul, p.avg_sub, p.avg_const]
  have hv : vol (z s) = vol (z t) := by simp only [z, vol_run]
  rw [← p.row_dist_sq X s t, row, row, dss, hv, sub_self, mul_zero, zero_mul, add_zero]
  rw [shift_pack, ← pack_shift, shift_pack, ← pack_shift,
      ((bal s).symm.trans (bal t)).sq_pack_left, dss]
  ring

end Panel
end OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Interpolation
section

/-!
# Painting by order sandwiches

A finite index type `J` labels colors, assigned to rows of mode `M`
by a panel. A tuple `x` of states on `A`, one per color, combines
into one state on the composite register.

This works by abstract laws on gallery/market systems; we start
with the palette of *scalar* scorings (`Panel.row`). Use tones,
states on `M` washed with a discouraging (or encouraging) score
everywhere *except* one color. For each color `j`, the painting
must lie between the `j`-tones of either sign packed with `x j`,
in asymptotic order as the washing grows extreme.

For the construction here:

* If all `x j` are pairwise in a bounded strip, it's easy to
  sandwich: between finitely many lower and upper bounds satisfying
  all pairwise inequalities just use sup.
* We compute the volume of any asymptotic solution. For this,
  `row_pack_dist_sq` gives a family of tests on the bounds via
  squared-distance differences. Moving up by one on color `j`
  measures the volume contribution there precisely (thanks to
  the ShiftedLattice metric/order compatibility). Sum up.
* Thus the relation meters correctly; it prices squared distance.
  This lets us complete by metric density.

See `Panel.RowInterpolation`, `RowInterpolation.cost`, `Panel.blend`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

open Circuit Presentation ShiftedLattice Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A B M N : ThermalReg w} {J K : Type}

namespace Panel

open LatticeAction MatrixIso

open Classical in
/-- Score zero on one color, and a common score elsewhere. -/
def off (j : J) (r : ℝ) : J → ℝ :=
  fun k => if k = j then 0 else r

variable [Finite J] [Finite K]
variable (p : Panel M J) (q : Panel N K)
variable (X : ThermalReg w → Type u)
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]

def tone (j : J) (r : ℝ) : X M :=
  p.row X (off j r)

variable {X}

/-- The painting relation. -/
structure RowInterpolation (x : J → X A) (z : X ((GateSystem.pair M A))) : Prop where
  low (j : J) : Below (fun r => (Wiring.pack (p.tone X j (-r)) (x j))) (fun _ => z)
  high (j : J) : Below (fun _ => z) (fun r => (Wiring.pack (p.tone X j r) (x j)))

variable {x x' : J → X A} {z z' : X ((GateSystem.pair M A))}

section
variable {p} [LatticeAction X]

theorem RowInterpolation.sup (hx : p.RowInterpolation x z) (hx' : p.RowInterpolation x' z') :
    p.RowInterpolation (x ⊔ x') (z ⊔ z') where
  low j := by
    simpa only [Pi.sup_apply, pack_sup] using (hx.low j).sup (hx'.low j)
  high j := by
    simpa only [Pi.sup_apply, pack_sup] using (hx.high j).sup (hx'.high j)

theorem RowInterpolation.slide (hx : p.RowInterpolation x z) (t : ℝ) :
    p.RowInterpolation (fun j => shift (x j) t) (shift z t) where
  low j := by simpa only [pack_shift] using (hx.low j).slide t
  high j := by simpa only [pack_shift] using (hx.high j).slide t

end

section

variable (X)
variable [Gallery X] [LatticeAction X]

theorem tone_mono (j : J) : Monotone (p.tone X j) :=
  fun _ _ h => p.row_mono X fun _ => by unfold off; split <;> simp [h]

omit [LatticeAction X] in
theorem tone_zero (j : J) : p.tone X j 0 = basePt M := by
  rw [tone, show off j 0 = fun _ => 0 from funext fun _ => by simp [off], row_zero]

variable {X}

theorem paint_sandwich {t : ℝ}
    (lo : ∀ j, (Wiring.pack (p.tone X j (-t)) (x j)) ≤ z)
    (hi : ∀ j, z ≤ (Wiring.pack (p.tone X j t) (x j))) :
    p.RowInterpolation x z where
  low j := .of_eventually ((eventually_ge_atTop t).mono fun _ h =>
    (le_pack (p.tone_mono X j (neg_le_neg h)) le_rfl).trans (lo j))
  high j := .of_eventually ((eventually_ge_atTop t).mono fun _ h =>
    (hi j).trans (le_pack (p.tone_mono X j h) le_rfl))

theorem paint_const (a : X A) :
    p.RowInterpolation (fun _ => a) ((Wiring.pack (basePt M) a)) := by
  apply p.paint_sandwich (t := 0) <;> simp [tone_zero]

/-- Exact bounded-strip construction: take the join using the
lower tones. -/
theorem paint_of_join {t : ℝ} (ht : 0 ≤ t) (hs : ∀ j k, Strip (x j) (x k) t)
    (lo : ∀ j, (Wiring.pack (p.tone X j (-t)) (x j)) ≤ z)
    (least : ∀ y, (∀ j, (Wiring.pack (p.tone X j (-t)) (x j)) ≤ y) → z ≤ y) :
    p.RowInterpolation x z := by
  refine p.paint_sandwich lo (fun k => least _ fun j => ?_)
  by_cases hj : j = k
  · subst j
    exact le_pack (p.tone_mono X k (by linarith)) le_rfl
  · calc
      _ ≤ (Wiring.pack (p.tone X j (-t)) (shift (x k) t)) :=
        le_pack le_rfl (hs j k).1
      _ = (Wiring.pack (shift (p.tone X j (-t)) t) (x k)) := by rw [pack_shift, shift_pack]
      _ ≤ _ := le_pack (by
        unfold tone
        rw [← p.row_shift]
        apply p.row_mono
        intro i
        by_cases h : i = j
        · simp [off, h, hj]
        · simp only [off, ite_eq_right h, neg_add_cancel]
          split
          · exact le_rfl
          · exact ht) le_rfl

private theorem reach (t : ℝ) (ht : 0 ≤ t) (hs : ∀ j k, Strip (x j) (x k) t) :
    ∃ z, p.RowInterpolation x z := by
  let := p.nonempty
  let := Fintype.ofFinite J
  exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun j => (Wiring.pack (p.tone X j (-t)) (x j))),
    p.paint_of_join ht hs
      (fun j => Finset.le_sup' (fun j => (Wiring.pack (p.tone X j (-t)) (x j))) (Finset.mem_univ j))
      (fun _ h => Finset.sup'_le _ _ (fun j _ => h j))⟩

end

private theorem close [∀ A, Priced (X A)] [IsometricGates X]
    {y : ℕ → J → X A} {u : ℕ → X ((GateSystem.pair M A))}
    (hy : ∀ j, Tendsto (y · j) atTop (𝓝 (x j)))
    (hu : Tendsto u atTop (𝓝 z)) (h : ∀ n, p.RowInterpolation (y n) (u n)) :
    p.RowInterpolation x z := by
  have ay (j) : Tendsto (fun n => dist (x j) (y n j)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.dist (hy j) (a := x j)
  have bu : Tendsto (fun n => dist z (u n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.dist hu (a := z)
  exact ⟨fun j => .close (fun n => (h n).low j) (ay j) bu
    (fun _ _ => dist_pack_left ..) (fun _ _ => rfl),
    fun j => .close (fun n => (h n).high j) bu (ay j)
    (fun _ _ => rfl) (fun _ _ => dist_pack_left ..)⟩

section

variable {p}
variable [Gallery X] [LatticeAction X]
variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]

/-- Compare an actual single-color increment against the
reference increment in an average. -/
private theorem RowInterpolation.step (h : p.RowInterpolation x z) (b : X A)
    {s t : J → ℝ} (hl : ∀ k, s k ≤ t k) (hu : ∀ k, t k ≤ s k + 1)
    (j : J) (hlocal : ∀ k, k ≠ j → s k = t k) :
    dist ((Wiring.pack (p.row X s) b)) z ^ 2 - dist ((Wiring.pack (p.row X t) b)) z ^ 2 =
      p.avg (fun k => dist (shift b (s k)) (x k) ^ 2) -
        p.avg (fun k => dist (shift b (t k)) (x k) ^ 2) := by
  apply Below.test_eq (p := fun r => (Wiring.pack (p.tone X j r) (x j))) _ _ _ (h.low j) (h.high j)
  · exact le_pack (p.row_mono X hl) le_rfl
  · rw [← shift_pack, ← p.row_shift]
    exact le_pack (p.row_mono X hu) le_rfl
  · intro r
    rw [tone, p.row_pack_dist_sq, p.row_pack_dist_sq, ← p.avg_sub, ← p.avg_sub]
    apply congrArg p.avg
    funext k
    by_cases hk : k = j
    · subst k
      simp [off]
    · rw [hlocal k hk, sub_self, sub_self]

private theorem telescope (D : (J → ℝ) → ℝ)
    (step : ∀ s t, (∀ k, s k ≤ t k) → (∀ k, t k ≤ s k + 1) →
      ∀ j, (∀ k, k ≠ j → s k = t k) → D s = D t) :
    D (fun _ => 0) = D (fun _ => 1) := by
  classical
  let mark (S : Finset J) (k : J) : ℝ := if k ∈ S then 1 else 0
  have same (S : Finset J) : D (mark ∅) = D (mark S) := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert j S _ ih =>
      refine ih.trans (step _ _ (fun k => ?_) (fun k => ?_) j fun k hk => ?_)
      · by_cases h : k ∈ S
        · simp [mark, h]
        · simp [mark, h]; split <;> norm_num
      · unfold mark
        split_ifs <;> norm_num
      · simp [mark, hk]
  let := Fintype.ofFinite J
  simpa [mark] using same Finset.univ

theorem RowInterpolation.cost (h : p.RowInterpolation x z) :
    vol z = vol (basePt M : X M) + p.avg (fun j => vol (x j)) := by
  let b : X A := basePt A
  have move := telescope
    (fun s => dist ((Wiring.pack (p.row X s) b)) z ^ 2 -
      p.avg (fun j => dist (shift b (s j)) (x j) ^ 2))
    (fun _ _ hl hu j hlocal =>
      sub_eq_sub_iff_sub_eq_sub.mp (h.step b hl hu j hlocal))
  rw [row_zero, row_const, shift_pack, dist_shift_sq, vol_pack] at move
  simp only [shift_zero, dist_shift_sq, avg_add, avg_mul, avg_sub, avg_const] at move
  linarith only [move]

variable (p X)

theorem measuredTree :
    p.Meter (vol (basePt M : X M)) (p.RowInterpolation (X := X) (A := A)) :=
  ⟨RowInterpolation.sup, RowInterpolation.slide, RowInterpolation.cost⟩

variable {p X}

/-- Upper-bound characterization. -/
theorem RowInterpolation.le_iff (h : p.RowInterpolation x z) :
    z ≤ z' ↔ ∀ j, Below (fun r => (Wiring.pack (p.tone X j (-r)) (x j))) (fun _ => z') := by
  refine ⟨fun hz j => (h.low j).trans (.of_eventually (.of_forall fun _ => hz)), fun hz => ?_⟩
  have hd : p.RowInterpolation x (z ⊓ z') := {
    low j := (h.low j).meet (hz j)
    high j := (Below.of_eventually (.of_forall fun _ => inf_le_left)).trans (h.high j)
  }
  exact ((p.measuredTree X).unique h hd).trans_le inf_le_right

variable (p)
variable [∀ A, CompleteSpace (X A)]

theorem exists_paint (x : J → X A) : ∃ z, p.RowInterpolation x z :=
  (p.measuredTree X).fill (fun _ => p.reach) (p.close)

/-- Blend a tuple using the panel. -/
def blend (x : J → X A) : X ((GateSystem.pair M A)) :=
  (p.exists_paint x).choose

theorem paint_blend (x : J → X A) : p.RowInterpolation x (p.blend x) :=
  (p.exists_paint x).choose_spec

theorem RowInterpolation.eq {p : Panel M J} (h : p.RowInterpolation x z) : z = p.blend x :=
  (p.measuredTree X).unique h (p.paint_blend x)

theorem blend_dist_sq (x y : J → X A) :
    dist (p.blend x) (p.blend y) ^ 2 = p.avg (fun j => dist (x j) (y j) ^ 2) :=
  (p.measuredTree X).dist_sq (p.paint_blend x) (p.paint_blend y)

theorem blend_const (a : X A) :
    p.blend (fun _ => a) = (Wiring.pack (basePt M) a) :=
  (p.paint_const a).eq.symm

end

/-! ## Packing, permutations and color refinement -/

variable [Gallery X] [LatticeAction X]

section

variable {p}

omit [Gallery X] in
private theorem RowInterpolation.pack (h : p.RowInterpolation x z) (b : X B) :
    p.RowInterpolation (fun j => (Wiring.pack (x j) b)) (run assocG ((Wiring.pack z b))) where
  low j := by
    simpa only [run_assoc (X := X)] using ((h.low j).pack_right (fun _ => b)).run_gate assocG
  high j := by
    simpa only [run_assoc (X := X)] using ((h.high j).pack_right (fun _ => b)).run_gate assocG

private theorem RowInterpolation.perm (h : p.RowInterpolation x z) (e : ∀ i, M i ≃ N i) :
    (p.reindex e).RowInterpolation x (run ((GateSystem.par (MatrixIso.perm e) idG)) z) where
  low j := by
    simpa only [run_par (X := X), tone, run_perm_row, run_id (X := X)] using
      (h.low j).run_gate ((GateSystem.par ((MatrixIso.perm e : (GateSystem.Gate M N))) idG))
  high j := by
    simpa only [run_par (X := X), tone, run_perm_row, run_id (X := X)] using
      (h.high j).run_gate ((GateSystem.par ((MatrixIso.perm e : (GateSystem.Gate M N))) idG))

private theorem RowInterpolation.comp {f : J → K} {y : K → X A}
    (h : (p.comp f).RowInterpolation y z) :
    p.RowInterpolation (fun j => y (f j)) z where
  low j := by
    refine (Below.of_eventually ?_).trans (h.low (f j))
    filter_upwards [eventually_ge_atTop 0] with r hr
    refine le_pack (p.row_le X _ (fun i k => ?_)) le_rfl
    by_cases e : p.color i k = j
    · simp [off, Panel.comp, e]
    · simp only [off, ite_eq_right e]
      split <;> linarith
  high j := by
    refine (h.high (f j)).trans (.of_eventually ?_)
    filter_upwards [eventually_ge_atTop 0] with r hr
    refine le_pack (row_le _ X p (fun i k => ?_)) le_rfl
    by_cases e : p.color i k = j
    · simp [off, Panel.comp, e]
    · simp only [off, ite_eq_right e]
      split <;> linarith

variable (p X)

omit [Finite J] [Finite K] in
/-- Product-washing comparison on scores. -/
private theorem off_prod (j : J × K) {r : ℝ} (hr : 0 ≤ r) (k : J × K) :
    off j (-r) k ≤ off j.1 (-(r/2)) k.1 + off j.2 (-(r/2)) k.2 ∧
      off j.1 (r/2) k.1 + off j.2 (r/2) k.2 ≤ off j r k := by
  by_cases e : k = j
  · simp [off, e]
  · simp only [off, ite_eq_right e]
    split_ifs <;> constructor <;> linarith

private theorem cheap_prod (j : J × K) {r : ℝ} (hr : 0 ≤ r) :
    (p.prod q).tone X j (-r) ≤ (Wiring.pack (p.tone X j.1 (-(r/2))) (q.tone X j.2 (-(r/2)))) := by
  unfold tone
  rw [row_pack]
  exact row_mono _ _ (fun k => (off_prod j hr k).1)

private theorem pricey_prod (j : J × K) {r : ℝ} (hr : 0 ≤ r) :
    (Wiring.pack (p.tone X j.1 (r/2)) (q.tone X j.2 (r/2))) ≤ (p.prod q).tone X j r := by
  unfold tone
  rw [row_pack]
  exact row_mono _ _ (fun k => (off_prod j hr k).2)

private theorem half : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

variable {p q X}

private theorem RowInterpolation.prod {u : J → K → X A} {v : J → X ((GateSystem.pair N A))}
    {y : X ((GateSystem.pair (((GateSystem.pair M N))) A))}
    (hp : p.RowInterpolation v (run assocG y)) (hq : ∀ j, q.RowInterpolation (u j) (v j)) :
    (p.prod q).RowInterpolation (fun j => u j.1 j.2) y where
  low j := by
    rw [← below_run assocG]
    refine Below.trans ?_ ((hp.low j.1).comp half)
    refine (Below.of_eventually ?_).trans
      ((((hq j.1).low j.2).comp half).pack_left (fun r => p.tone X j.1 (-(r/2))))
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [← run_assoc, le_run]
    exact le_pack (p.cheap_prod q X j hr) le_rfl
  high j := by
    rw [← below_run assocG]
    refine ((hp.high j.1).comp half).trans ?_
    refine ((((hq j.1).high j.2).comp half).pack_left (fun r => p.tone X j.1 (r/2))).trans
      (.of_eventually ?_)
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [← run_assoc, le_run]
    exact le_pack (p.pricey_prod q X j hr) le_rfl

end

variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]

theorem blend_pack (x : J → X A) (b : X B) :
    p.blend (fun j => (Wiring.pack (x j) b)) = run assocG ((Wiring.pack (p.blend x) b)) :=
  ((p.paint_blend x).pack b).eq.symm

theorem run_perm_blend (x : J → X A) (e : ∀ i, M i ≃ N i) :
    run ((GateSystem.par (MatrixIso.perm e) idG)) (p.blend x) = (p.reindex e).blend x :=
  ((p.paint_blend x).perm e).eq

theorem blend_comp (f : J → K) (y : K → X A) :
    p.blend (fun j => y (f j)) = (p.comp f).blend y :=
  ((p.comp f).paint_blend y).comp.eq.symm

theorem blend_blend (x : J → K → X A) :
    p.blend (fun j => q.blend (x j)) =
      run assocG ((p.prod q).blend (fun j => x j.1 j.2)) := by
  apply run_injective (invG assocG)
  rw [run_inv]
  exact (RowInterpolation.prod (by rw [run_inv']; exact p.paint_blend _) fun j => q.paint_blend (x j)).eq

/-! ## Controlled gates -/

/-- A gate assembled from one shifted gate per color acts on
blendings accordingly.

Use the upper-bound characterization, a conjunction over colors.
Test on the low tone for a given color. In the resulting asymptotic
comparison, changing matrix columns off that color is harmless:
the tone attenuates the difference. -/
theorem run_blend (x : J → X A)
    (g : (GateSystem.Gate (((GateSystem.pair M A))) (((GateSystem.pair M B))))) (f : J → SG A B)
    (he : ∀ᶠ i in w.U, ∀ u v, g.mat i u v =
      ((1 : Matrix (M i) (M i) ℂ) ⊗ₖ (f (p.color i v.1)).mat i) u v) :
    run g (p.blend x) = p.blend (fun j => (f j).act (x j)) := by
  apply eq_of_forall_ge_iff
  intro y
  have left :
      run g (p.blend x) ≤ y ↔
        ∀ j, Below (fun r => run g ((Wiring.pack (p.tone X j (-r)) (x j)))) (fun _ => y) := by
    rw [← le_run (invG g), run_inv, (p.paint_blend x).le_iff]
    apply forall_congr'
    intro j
    rw [← below_run g]
    simp only [run_inv' (X := X)]
  rw [left, (p.paint_blend _).le_iff]
  apply forall_congr'
  intro j

  let L := SG.lift g
  let R := (SG.iden M).par (f j)
  let wash r := (p.keys (off j (-r))).par (SG.iden A)
  have diff (r) :
      ∀ᶠ i in w.U, ((wash r).seq L).mat i - ((wash r).seq R).mat i =
        (L.add (-r)).mat i - (R.add (-r)).mat i := by
    filter_upwards [he] with i hi
    have wash_mat : (wash r).mat i =
        Matrix.diagonal (fun k => fac w i (off j (-r) (p.color i k.1))) := by
      dsimp only [wash]
      rw [SG.mat_par, mat_keys, SG.mat_iden, ← Matrix.diagonal_one,
        Matrix.diagonal_kronecker_diagonal]
      simp
    rw [SG.mat_seq, SG.mat_seq, ← Matrix.sub_mul,
      SG.mat_add, SG.mat_add, ← smul_sub, wash_mat]
    ext u v
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases h : p.color i v.1 = j
    · rw [Matrix.sub_apply]
      dsimp only [L, R]
      rw [SG.mat_lift, hi u v, h, SG.mat_par, SG.mat_iden, sub_self, zero_mul, mul_zero]
    · rw [off, ite_eq_right h, mul_comm]
  simpa only [L, R, wash, SG.act_seq, SG.act_par, SG.act_lift, SG.act_iden, tone, row] using
    SG.below_iff _ _ _ _ diff ((Wiring.pack (basePt M) (x j))) y

theorem dist_blend_dial (x : J → X A) (s : J → ℝ) (g : (GateSystem.Gate M M))
    (he : ∀ᶠ i in w.U, g.mat i =
      Matrix.diagonal (fun k => fac w i (s (p.color i k)))) :
    dist (p.blend x) (run ((GateSystem.par g idG)) (p.blend x)) ^ 2 =
      p.avg (fun j => s j ^ 2) := by
  rw [dist_comm, p.run_blend x ((GateSystem.par g ((idG : (GateSystem.Gate A A)))))
    (fun j => (SG.iden _).add (s j)), blend_dist_sq]
  · simp only [SG.act_add, SG.act_iden, dist_shift_self, sq_abs]
  apply he.mono
  intro i hi u v
  rw [mat_par, hi, mat_idG, SG.mat_add, SG.mat_iden,
    Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply (n := M i)]
  split
  · rename_i h
    rw [one_mul, Matrix.smul_apply, smul_eq_mul, h]
  · rw [zero_mul, zero_mul]

end Panel

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Leakage.Existence
section

/-!
# Construction of palettes

`exists_rowMaps` supplies the palette with its tail-control law,
on the balanced component of an appropriately equipped system
of wires.

This last step adds the W-center compatibility (a submean
inequality allows integrating our asymptotic order comparisons),
the shear estimate (first on bounded strips, then by clipping),
and the passage to the balanced component (packing and testing by
squared distances).
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open Circuit Presentation ShiftedLattice Filter

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A M : ThermalReg w} {J : Type}

open CAT LatticeAction MatrixIso ProjectionLaws MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ## Integrating the comparisons -/

private theorem below_wCenter {Y : Type*} [Lattice Y] [Book Y] [MetricSpace Y]
    [Priced Y] [WSpace Y] [WOrder Y]
    (u v : ℝ → C(Circle, Y))
    (h : ∀ z, Below (fun r => u r z) (fun r => v r z))
    (hu : ∀ z, Antitone (fun r => u r z))
    (hv : ∀ z, Monotone (fun r => v r z)) :
    Below (fun r => wCenter (u r)) (fun r => wCenter (v r)) := by
  let G r z := gap (u r z) (v r z)
  have hG (r) : Continuous (G r) :=
    continuous_gap_comp (u r).continuous (v r).continuous
  unfold Below
  refine squeeze_zero (fun _ => gap_nonneg ..) (fun r => gap_wCenter_le (u r) (v r)) ?_
  rw [← integral_zero (α := Circle) (μ := circleMeasure) ℝ]
  apply tendsto_integral_filter_of_dominated_convergence (G 0)
  · exact .of_forall fun r => (loop_integrable (hG r)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with r hr
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (gap_nonneg ..)]
    exact (gap_mono_left (hu z hr) _).trans (gap_anti_right _ (hv z hr))
  · exact loop_integrable (hG 0)
  · exact .of_forall h

section Raw

variable {X : ThermalReg w → Type u}
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]

section

variable [Gallery X] [LatticeAction X]
variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]
variable [∀ A, WSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

private theorem blend_wCenter [Finite J] (p : Panel M J)
    (u : J → C(Circle, X A)) (v : C(Circle, X ((GateSystem.pair M A))))
    (h : ∀ z, p.blend (fun j => u j z) = v z) :
    p.blend (fun j => wCenter (u j)) = wCenter v := by
  have loop (z) : p.RowInterpolation (fun j => u j z) (v z) := by
    rw [← h]
    exact p.paint_blend _
  let wash j r : C(Circle, X ((GateSystem.pair M A))) :=
    ⟨_, (isometry_pack_left (p.tone X j r)).continuous.comp (u j).continuous⟩
  have c j r :
      (Wiring.pack (p.tone X j r) (wCenter (u j))) = wCenter (wash j r) := by
    rw [← wCenter_const (p.tone X j r)]
    exact PreservesInterpolation.wMap_pack.map _ _ _ (fun _ => rfl)
  have hm j z : Monotone (fun r => wash j r z) :=
    fun _ _ e => le_pack (p.tone_mono X j e) le_rfl
  symm
  apply Panel.RowInterpolation.eq
  constructor
  · intro j
    simp only [c]
    exact below_wCenter _ _ (fun z => (loop z).low j)
      (fun z _ _ e => hm j z (neg_le_neg e)) (fun _ => monotone_const)
  · intro j
    simp only [c]
    exact below_wCenter _ _ (fun z => (loop z).high j)
      (fun _ => antitone_const) (hm j)

variable (X)

/-- Complete palette before centering. -/
private def rawRowMaps : RowMaps (basePt (X := X)) where
  paint {M A J} _ p x := (⟨p⟩ : Panel M J).blend x
  dist_paint_sq p x y := by
    rw [Panel.blend_dist_sq]
    exact Panel.tendsto _ (fun j => dist (x j) (y j) ^ 2)
  paint_const _ _ := Panel.blend_const _ _
  paint_comp _ _ _ := Panel.blend_comp _ _ _
  paint_pack _ _ _ := Panel.blend_pack _ _ _
  paint_paint _ _ _ := Panel.blend_blend _ _ _
  run_perm_paint _ e _ := Panel.run_perm_blend _ _ e
  run_block_paint p f g hg x := by
    rw [Panel.run_blend _ _ g (fun j => SG.lift (f j))]
    · simp only [SG.act_lift]
    · filter_upwards [hg] with i hi
      intro a b
      rw [hi, rowBlockDiagonal_apply, Matrix.kroneckerMap_apply, SG.mat_lift,
        Matrix.one_apply]
      split_ifs with e
      · rw [one_mul, e]
      · rw [zero_mul]
  dist_dial_paint_sq _ s _ hg _ := by
    rw [Panel.dist_blend_dial _ _ s _ hg]
    exact Panel.tendsto _ (fun j => s j ^ 2)
  paint_wCenter _ _ _ h := blend_wCenter _ _ _ h

end

/-! ## Shear estimate -/

private def pairPanel (w : ThermalScale ι) : Panel (double w) (Fin 2) :=
  ⟨fun _ k => k⟩

private def shearMat (w : ThermalScale ι) (i : ι) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; fac w i u, 1]

private theorem shearMat_bound {u : ℝ} (hu : u ≤ 0) :
    Bound w (fun i => shearMat w i u) 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have e (i) : shearMat w i u = 1 + fac w i u • L := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [shearMat, L]
  simp only [e]
  refine (bound_const w 1).add ?_
  exact ((bound_rate w u).smul (bound_const w L)).mono (by simpa)

private theorem shearMat_dial (i : ι) (u : ℝ) (s : Fin 2 → ℝ) (c : ℝ) :
    let d := Matrix.diagonal (fun k => fac w i (s k - c))
    shearMat w i u * d = d * shearMat w i (u + s 0 - s 1) := by
  dsimp only
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> simp [shearMat]
  rw [← fac_add, ← fac_add]
  congr 1
  ring

variable [Gallery X] [LatticeAction X]

private theorem cheap_fixed
    {t : ℝ} (ht : 0 ≤ t) (g : (GateSystem.Gate (double w) (double w)))
    (hg : ∀ᶠ i in w.U, g.mat i = shearMat w i (-t)) (j : Fin 2) :
    run g ((pairPanel w).tone X j (-t)) = (pairPanel w).tone X j (-t) := by
  let p := pairPanel w
  let s := Panel.off j (-t)
  let d := (p.keys s).d
  have bound : -t + s 0 - s 1 ≤ 0 := by
    simp only [s, Panel.off]
    split_ifs <;> linarith
  change run g (shift (run d _) _) = shift (run d _) _
  rw [run_shift]
  congr 1
  apply run_injective (invG d)
  rw [run_inv, ← run_seq d, ← run_seq]
  apply run_base_of_tight
  rw [← bound_zero_iff_tight]
  refine (shearMat_bound bound).congr ?_
  filter_upwards [hg] with i hi
  have h : g.mat i * d.mat i = d.mat i * shearMat w i (-t + s 0 - s 1) := by
    rw [hi]
    exact shearMat_dial i (-t) s (p.avg s)
  change _ = (((GateSystem.seq (((GateSystem.seq d g))) (invG d))).mat i)
  rw [mat_seq, mat_seq, h, ← Matrix.mul_assoc, mat_invG, d.backward,
    Matrix.one_mul]

variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]
variable [∀ A, WSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

private theorem fixed_of_strip {t : ℝ} (ht : 0 ≤ t)
    (g : (GateSystem.Gate (double w) (double w)))
    (hg : ∀ᶠ i in w.U, g.mat i = shearMat w i (-t))
    {x y : X A} (h : Strip x y t) :
    run ((GateSystem.par g idG)) ((rawRowMaps X).paste x y) =
      (rawRowMaps X).paste x y := by
  let z j := (pairPanel w).tone X j (-t)
  have join : (Wiring.pack (z 0) x) ⊔ (Wiring.pack (z 1) y) = (rawRowMaps X).paste x y := by
    change _ = (pairPanel w).blend ![x, y]
    apply Panel.RowInterpolation.eq
    apply Panel.paint_of_join _ ht
    · intro j k
      fin_cases j <;> fin_cases k
      · exact .refl x ht
      · exact h
      · exact h.symm
      · exact .refl y ht
    · intro j
      fin_cases j
      · exact le_sup_left
      · exact le_sup_right
    · intro a ha
      exact sup_le (ha 0) (ha 1)
  have f j : run g (z j) = z j := cheap_fixed ht g hg j
  rw [← join, run_sup, run_par, run_par, f, f, run_id, run_id]

private theorem rawTailed :
    (rawRowMaps X).Tailed (fun x y t => dist x (clip x y t)) where
  shear {A} x y {t} ht g hg := by
    let c := clip x y t
    let p := (rawRowMaps X).paste x y
    let q := (rawRowMaps X).paste c y
    let d := (GateSystem.par g ((idG : (GateSystem.Gate A A))))
    have hfix : run d q = q :=
      fixed_of_strip ht g hg (clip_strip _ _ ht)
    have hd : dist p q ≤ dist x c := by
      simpa [dist_nonneg] using (rawRowMaps X).dist_paste_le x y c y
    refine (dist_triangle4 p q (run d q) _).trans ?_
    rw [dist_run, hfix, dist_self, add_zero, two_mul, dist_comm q]
    exact add_le_add hd hd

end Raw

/-! ## Passage to the balanced component -/

section

open CoreState

variable {X : ThermalReg w → Type u} [Wires X] [∀ A, MetricSpace (X A)]
  [∀ A, WSpace (X A)] [∀ A, Space (X A)] [IsometricGates X] [Anchor X]

variable (P : RowMaps (basePt (X := X)))

private theorem balanced_paint [Finite J] (p : ∀ i, M i → J)
    (x y : J → X A) (h : ∀ j, Circuit.Balanced (x j) (y j)) :
    Circuit.Balanced (P.paint p x) (P.paint p y) := by
  let a := P.paint p x
  let b := P.paint p y
  have sq : dist ((Wiring.pack (P.paint p x) a)) ((Wiring.pack (P.paint p y) b)) ^ 2 =
      dist (P.paint p x) (P.paint p y) ^ 2 + dist a b ^ 2 := by
    rw [← dist_run assocG, ← P.paint_pack, ← P.paint_pack]
    refine tendsto_nhds_unique (P.dist_paint_sq _ _ _) ?_
    refine ((P.dist_paint_sq p x y).add_const (dist a b ^ 2)).congr fun i => ?_
    simp only [(h _).sq_pack_left, Finset.expect_add_distrib]
    simp
  rw [Circuit.Balanced, two_mul]
  exact sq

private theorem core_paint [Finite J] (p : ∀ i, M i → J)
    (x : J → CoreState X A) :
    Circuit.Balanced (basePt _) (P.paint p (fun j => (x j).val)) := by
  rw [Anchor.base_pair, ← P.paint_const p]
  exact balanced_paint P _ _ _ fun j => (x j).balanced

variable [PreservesInterpolation X]

private def centeredRowMaps : RowMaps (origin X) where
  paint p x := ⟨_, core_paint P p x⟩
  dist_paint_sq p x y :=
    P.dist_paint_sq p (fun j => (x j).val) (fun j => (y j).val)
  paint_const p x :=
    val_injective (P.paint_const p x.val)
  paint_comp p f x :=
    val_injective (P.paint_comp p f (fun j => (x j).val))
  paint_pack p x y :=
    val_injective (P.paint_pack p (fun j => (x j).val) y.val)
  paint_paint p q x :=
    val_injective (P.paint_paint p q (fun j k => (x j k).val))
  run_perm_paint p e x :=
    val_injective (P.run_perm_paint p e (fun j => (x j).val))
  run_block_paint p f g hg x :=
    val_injective (P.run_block_paint p f g hg (fun j => (x j).val))
  dist_dial_paint_sq p s g hg x :=
    P.dist_dial_paint_sq p s g hg (fun j => (x j).val)
  paint_wCenter p u v hv :=
    val_injective (P.paint_wCenter p
      (fun j => loopVal (u j)) (loopVal v)
      (fun z => congrArg val (hv z)))

private theorem val_paste (x y : CoreState X A) :
    ((centeredRowMaps P).paste x y).val = P.paste x.val y.val :=
  P.paint_two (fun i => (![x, y] i).val)

private theorem centeredTailed {fee : ∀ {A}, X A → X A → ℝ → ℝ}
    (h : P.Tailed fee) :
    (centeredRowMaps P).Tailed (fun x y => fee x.val y.val) where
  shear {A} x y {t} ht g hg := by
    rw [← dist_val, val_run, val_paste]
    exact h.shear x.val y.val ht g hg

end

variable (X : ThermalReg w → Type u)
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]
variable [Gallery X] [LatticeAction X]
variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]
variable [∀ A, WSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

/-- Construction of palettes with tail control (fee by clipping
in the ambient space of states). -/
theorem exists_rowMaps :
    ∃ P : RowMaps (CoreState.origin X),
      P.Tailed (fun x y t => dist x.val (clip x.val y.val t)) :=
  ⟨_, centeredTailed (rawRowMaps X) rawTailed⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.CoreTail
section

/-!
# Tail estimates on the balanced core

Restrict clip-distance fees despite the loss of lattice structure.
Includes quantitative run displacement and palette.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit.CoreState
open CAT
open scoped unitInterval

open Presentation ShiftedLattice Filter
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}
    {X : ThermalReg w → Type*}
    [Wires X] [∀ A, MetricSpace (X A)] [Anchor X] [IsometricGates X] [∀ A, CAT.Space (X A)]
    [∀ A, Lattice (X A)] [∀ A, Book (X A)] [∀ A, Priced (X A)]

local instance fieldsch19773p0 : OAI.schProjectionType (@clipTail) := @clipTail

abbrev coreFee {A : ThermalReg w} : Tail (CoreState X A) :=
  .ofIsometry val isometry_val

-- Register only for the proofs in this section.
local instance fieldsch19773p1 : OAI.schProjectionType (@coreFee) := @coreFee

variable [LatticeAction X]

lemma massFee : MassTail (CoreState X) := by
  have := clipMassTail X
  exact {
    tailNorm_run g x y s := tailNorm_run g x.val y.val s
    tailNorm_pack_right x y z s := tailNorm_pack_right x.val y.val z.val s
  }

variable [MatrixIso.Gallery X]

lemma dist_run_close {A : ThermalReg w} (d : (GateSystem.Gate A A)) {s : ℝ} (hs : 0 < s)
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-3 * s / w.temp i))
    (x : CoreState X A) :
    dist (run d x) x ≤ 2 * tailNorm (origin X A) x s := by
  rw [tailNorm_comm]
  change dist (run d x.val) x.val ≤
    2 * dist x.val (clip x.val (basePt A) (max s 0))
  rw [max_eq_left hs.le]
  have hfix := MatrixIso.run_of_close d
    (h.mono fun i hi => hi.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) (w.temp_pos i).le)))
    (clip_strip x.val (basePt A) hs.le)
  apply (dist_triangle _ (run d (clip x.val (basePt A) s)) _).trans
  rw [dist_run, hfix, two_mul, dist_comm x.val]

variable [∀ A, WSpace (X A)] [∀ A, CompleteSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

omit [LatticeAction X] [MatrixIso.Gallery X] in
lemma wFee {A : ThermalReg w} : WTail (CoreState X A) :=
  haveI : WTail (X A) := clipWTail
  WTail.ofIsometry val isometry_val wMap_val

lemma rowMapFee :
    ∃ P : Leakage.RowMaps (origin X), P.Tailed (fun x y t => tailNorm x y t) := by
  obtain ⟨P,h⟩ := Leakage.exists_rowMaps X
  refine ⟨P, ⟨fun x y t ht g hg => ?_⟩⟩
  change _ ≤ 2 * dist x.val (clip x.val y.val (max t 0))
  rw [max_eq_left ht]
  exact h.shear x y ht g hg

end OAI.NumberTheory.Transcendence.Schanuel.Circuit.CoreState

end
end
end
