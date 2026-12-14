import Conjectures.Goldbach.OaiDec12B19Schanuel.Part000Arcs
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.Entropy
section

/-!
# Entropy and transport under a quasi-additive relabelling

A quotient construction supplies a bounded representative. The difference
between the directed defects is controlled by the lengths.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z : ι → Type}
variable [StateSpace.Facts]

def run (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) : StateFamily B Y :=
  fun i => Circuit.run (e i) (x i)

/-- Scaled entropy. For StateFamily, not claiming descent to objects. -/
def entropy (x : StateFamily B X) (f : ∀ i, X i → Y i) : RealGerm B.U :=
  B.eval fun i => StateSpace.entropy (x i) (f i)

omit [StateSpace.Facts] in
theorem length_run (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) :
    length (run e x) = length x := by
  simp [run, length]

omit [StateSpace.Facts] in
theorem run_swap (x : StateFamily B X) (y : StateFamily B Y) :
    run (fun _ => Equiv.prodComm ..) (pack x y) = pack y x :=
  funext fun i => Circuit.run_swap (x i) (y i)

theorem entropy_id (x : StateFamily B X) :
    entropy x (fun _ => id) = - length x := by
  simp only [entropy, StateSpace.entropy_id, length, Scale.eval_neg]

theorem entropy_snd (x : StateFamily B X) (y : StateFamily B Y) :
    entropy (pack x y) (fun _ => Prod.snd) = - length y := by
  rw [← entropy_id]
  exact B.eval_congr (Eventually.of_forall fun i => StateSpace.entropy_pack_right (x i) (y i) id)

theorem entropy_fst (x : StateFamily B X) (y : StateFamily B Y) :
    entropy (pack x y) (fun _ => Prod.fst) = - length x := by
  rw [← entropy_id]
  exact B.eval_congr (Eventually.of_forall fun i => StateSpace.entropy_pack_left (x i) (y i) id)

theorem entropy_run (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) (f : ∀ i, Y i → Z i) :
    entropy (run e x) f = entropy x (fun i p => f i (e i p)) := by
  simp only [entropy, run, StateSpace.entropy_run]

theorem entropy_axes (x : StateFamily B X) (e : ∀ i, X i ≃ Y i × Z i) :
    - length x ≤ entropy x (fun i p => (e i p).1) +
      entropy x (fun i p => (e i p).2) := by
  simp only [entropy, length, ← Scale.eval_neg, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.entropy_axes ..)

theorem gradeQuotient_length (x : StateFamily B X) (e : ∀ i, X i ≃ Y i × Z i) :
    length (gradeQuotient e x) = - entropy x (fun i p => (e i p).1) := by
  simp only [entropy, length, gradeQuotient, StateSpace.gradeQuotient_length, Scale.eval_neg]

variable [∀ i, AddCommGroup (Y i)]

omit [StateSpace.Facts] in
theorem defect_entropy (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    defect f x y = entropy (pack x y) (fun i p => p.2 - f i p.1) + length y := by
  simp only [defect, StateSpace.defect, entropy, length, pack, Scale.eval_add]; rfl

theorem defect_run (e : ∀ i, X i ≃ Z i) (f : ∀ i, Z i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    defect f (run e x) y = defect (fun i p => f i (e i p)) x y := by
  simp only [defect, run, StateSpace.defect_run]

/-- Quotient (lower output) of the graph comparator. -/
def graphQuotient (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :=
  gradeQuotient (fun i => mixQuot (f i)) (pack x y)

theorem length_graphQuotient (f : ∀ i, X i → Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    length (graphQuotient f x y) = length y - defect (fun i p => -f i p) x y := by
  rw [graphQuotient, gradeQuotient_length, defect_entropy, ← sub_sub, sub_right_comm, sub_self, zero_sub]
  simp [add_comm]

private def plusGate {X Y : Type} [AddCommGroup Y] (e : X ≃ Y) :
    X × Y ≃ Y × Y where
  toFun p := (e p.1 + p.2, p.2)
  invFun p := (e.symm (p.1 - p.2), p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem length_graphQuotient_of_equiv (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) (y : StateFamily B Y) :
    length (graphQuotient (fun i p => e i p) x y) ≤ length x := by
  rw [graphQuotient, gradeQuotient_length]
  have h : - length (pack x y) ≤
      entropy (pack x y) (fun i p => (mixQuot (e i) p).1) +
      entropy (pack x y) (fun _ => Prod.snd) :=
    entropy_axes (pack x y) (fun i => plusGate (e i))
  rw [entropy_snd, length_pack, neg_add] at h
  exact neg_le.mp ((add_le_add_iff_right _).mp h)

variable {x : StateFamily B X} {y : StateFamily B Y} {l u : ℝ}

theorem caps_graphQuotient (f : ∀ i, X i → Y i) (hx : ∀ᶠ i in B.U, StateSpace.Lower l (x i))
    (hy : Caps l u y) :
    Caps l u (graphQuotient f x y) :=
  (hx.and hy).mono fun _ h =>
    ⟨h.2.ordered, StateSpace.Lower.gradeQuotient (StateSpace.Lower.pack h.1 h.2.lower) _,
      StateSpace.upper_gradeQuotient_mix _ _ h.2.upper⟩

theorem defect_graphQuotient_out [∀ i, AddCommGroup (Z i)]
    (f : ∀ i, X i → Y i) (g : ∀ i, Y i → Z i)
    (x : StateFamily B X) (y : StateFamily B Y) (z : StateFamily B Z) :
    defect g (graphQuotient f x y) z ≤ defect (fun i p => g i (f i p.1 + p.2)) (pack x y) z :=
  defect_gradeQuotient_out (fun i => mixQuot (f i)) g _ _

variable [∀ i, AddCommGroup (X i)]

theorem Bounded.graphQuotient (hx : x.Bounded) (hy : y.Bounded) (f : ∀ i, X i → Y i) :
    (graphQuotient f x y).Bounded := by
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  exact ⟨_, _, caps_graphQuotient f hx.lower hy⟩

theorem entropy_le_perturb (d : ∀ i, X i × Y i ≃ Y i × Z i)
    (f : ∀ i, X i → Y i) (hx : x.Bounded) (hy : y.Bounded)
    (h : B.Near (fun i p => (d i p).1) (fun i p => p.2 - f i p.1)) :
    entropy (pack x y) (fun i p => (d i p).1) ≤
      entropy (pack x y) (fun i p => p.2 - f i p.1) := by
  let := x.alphabet
  let := y.alphabet
  obtain ⟨l, u, hx, hy⟩ := hx.pair hy
  rw [← add_zero (entropy (pack x y) (fun i p => p.2 - f i p.1)),
    ← mul_zero (algebraMap ℝ (RealGerm B.U) (8 * (u-l))), ← h.thin_sub.eval_shannon]
  simp only [entropy, ← Scale.eval_const_mul, ← Scale.eval_add]
  exact B.eval_mono ((hx.and hy).mono fun i hc =>
    StateSpace.entropy_le_perturb (d i) (f i) hc.1.lower hc.2)

private def mirrorGate {X Y : Type} [AddCommGroup X] (e : X ≃ Y) :
    X × Y ≃ Y × Y where
  toFun p := (e (-(p.1 - e.symm p.2)), p.2)
  invFun p := (-(e.symm p.1) + e.symm p.2, p.2)
  left_inv p := by simp only [Equiv.symm_apply_apply, neg_neg, sub_add_cancel, Prod.mk.eta]
  right_inv p := by simp only [add_sub_cancel_right, neg_neg, Equiv.apply_symm_apply, Prod.mk.eta]

variable {e : ∀ i, X i ≃ Y i}

private theorem reciprocity_le (he : B.QuasiAdditive (fun i p => e i p))
    (hx : x.Bounded) (hy : y.Bounded) :
    defect (fun i p => (e i).symm p) y x - length x ≤
      defect (fun i p => e i p) x y - length y := by
  rw [defect_entropy, defect_entropy, add_sub_cancel_right, add_sub_cancel_right,
    ← run_swap x y, entropy_run]
  have eq :
      entropy (pack x y) (fun i p => p.1 - (e i).symm p.2) =
      entropy (pack x y) (fun i p => (mirrorGate (e i) p).1) := by
    apply B.eval_congr
    filter_upwards with i
    exact StateSpace.entropy_congr _
      (fun _ _ h => congrArg (e i) (congrArg Neg.neg h))
      (fun _ _ h => neg_injective ((e i).injective h))
  refine eq.le.trans (entropy_le_perturb _ _ hx hy ?_)
  change B.Near (fun i (p : X i × Y i) => e i (-(p.1 - (e i).symm p.2))) _
  simp only [neg_sub]
  exact (he.map_sub _ _).congr_right fun _ _ => by simp

/-- Reciprocity of defect for a quasi-additive equivalence and its inverse. -/
theorem reciprocity (he : B.QuasiAdditive (fun i p => e i p))
    (hx : x.Bounded) (hy : y.Bounded) :
    defect (fun i p => e i p) x y - length y =
      defect (fun i p => (e i).symm p) y x - length x :=
  le_antisymm (reciprocity_le (e := fun i => (e i).symm) he.symm hy hx) (reciprocity_le he hx hy)

variable [∀ i, AddCommGroup (Z i)]

theorem defect_zero_comp {z : StateFamily B Z} {f : ∀ i, X i → Y i} {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded)
    (hf : defect f x y = 0) (hg' : defect g y z = 0) :
    defect (fun i p => g i (f i p)) x z = 0 :=
  le_antisymm (by simpa [hf, hg'] using defect_comp f hg hx hy hz) (defect_nonneg ..)

theorem Admissible.retract {f : ∀ i, X i → Y i} {g : ∀ i, Y i → X i}
    (hx : x.Admissible) (hy : y.Bounded)
    (hf : B.QuasiAdditive f) (hfg : B.Near (fun i p => f i (g i p)) (fun _ => id))
    (hf' : defect f x y = 0) (hg' : defect g y x = 0) : y.Admissible := by
  refine ⟨hy, ?_, ?_⟩
  · rw [← defect_near hfg hy hy]
    exact defect_zero_comp hf hy hx.bounded hy hg' hf'
  · refine (defect_near ((hf.map_neg g).trans hfg.neg) hy hy).symm.trans ?_
    exact defect_zero_comp hf hy hx.bounded hy
      (defect_zero_comp Scale.QuasiAdditive.id.neg hy hx.bounded hx.bounded hg' hx.self_neg) hf'

variable [∀ i, Alphabet (Y i)]

/-- Capped image candidate: comparator with spectator at u. -/
def forward (f : ∀ i, X i → Y i) (u : ℝ) (x : StateFamily B X) :=
  graphQuotient f x (anchor B Y u)

omit [∀ i, AddCommGroup (X i)] in
theorem caps_forward (f : ∀ i, X i → Y i)
    (hx : ∀ᶠ i in B.U, StateSpace.Lower l (x i)) (h : l ≤ u) :
    Caps l u (forward f u x) :=
  caps_graphQuotient f hx (caps_anchor B Y h le_rfl)

theorem Caps.forward (hx : Caps l u x) (f : ∀ i, X i → Y i) :
    Caps l u (forward f u x) :=
  caps_forward f hx.lower hx.ordered

theorem Bounded.forward (hx : x.Bounded) (f : ∀ i, X i → Y i) (u : ℝ) :
    (forward f u x).Bounded :=
  hx.graphQuotient (live_anchor B Y u).bounded f

theorem Admissible.transit (hx : x.Admissible) (hc : Caps l u x)
    (he : B.QuasiAdditive (fun i p => e i p)) :
    let y := forward (fun i p => e i p) u x
    y.Admissible ∧ defect (fun i p => e i p) x y = 0 ∧ defect (fun i p => (e i).symm p) y x = 0 := by
  intro y
  have hy : y.Bounded := hx.bounded.forward _ _
  let g := fun i p => (e i).symm p
  let z := anchor B Y u
  have hz : z.Bounded := (live_anchor B Y u).bounded
  have hg : defect g y x = 0 := by
    apply le_antisymm _ (defect_nonneg ..)
    refine (defect_graphQuotient_out (fun i p => e i p) g x z x).trans ?_
    have near : B.Near (fun i (p : X i × Y i) => g i (e i p.1 + p.2))
        (fun i p => p.1 + g i p.2) :=
      (he.symm.map_add _ _).congr_right fun _ _ => by simp [g]
    rw [defect_near near (hx.bounded.pack hz) hx.bounded]
    refine (defect_row (fun _ => id) g x z x).trans ?_
    have zg : defect g z x = 0 :=
      defect_eq_zero_of_caps g (caps_anchor B Y le_rfl le_rfl).lower hc.upper
    rw [hx.self_id, zg, add_zero]
  have hf : defect (fun i p => e i p) x y = 0 := by
    apply le_antisymm _ (defect_nonneg ..)
    have hlen : y.length ≤ x.length := length_graphQuotient_of_equiv e x z
    have hr := reciprocity he hx.bounded hy
    dsimp only [g] at hg
    rw [hg] at hr
    exact (sub_le_sub_iff_right y.length).mp
      (by rw [hr]; exact sub_le_sub le_rfl hlen)
  exact ⟨hx.retract hy he (.of_forall fun _ _ => Equiv.apply_symm_apply ..) hf hg, hf, hg⟩

omit [∀ i, Alphabet (Y i)] in
theorem Admissible.move (hx : x.Admissible) (he : B.QuasiAdditive (fun i p => e i p))
    (h : (run e x).Bounded) :
    (run e x).Admissible ∧ defect (fun i p => e i p) x (run e x) = 0 ∧
      defect (fun i p => (e i).symm p) (run e x) x = 0 := by
  have hg : defect (fun i p => (e i).symm p) (run e x) x = 0 := by
    rw [defect_run]
    simp only [Equiv.symm_apply_apply]
    exact hx.self_id
  have hf : defect (fun i p => e i p) x (run e x) = 0 := by
    have hr := reciprocity he hx.bounded h
    rw [hg, length_run] at hr
    exact sub_left_inj.mp hr
  exact ⟨hx.retract h he (.of_forall fun _ _ => Equiv.apply_symm_apply ..) hf hg, hf, hg⟩

variable (e : ∀ i, X i ≃+ Y i)
omit [∀ i, Alphabet (Y i)]

theorem Caps.run (hx : Caps l u x) : Caps l u (run (fun i => (e i).toEquiv) x) :=
  hx.mono fun i h => h.run (e i)

theorem Bounded.run (hx : x.Bounded) : (run (fun i => (e i).toEquiv) x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.run e⟩

theorem Admissible.run (hx : x.Admissible) : (run (fun i => (e i).toEquiv) x).Admissible :=
  (hx.move (e := fun i => (e i).toEquiv) (.addEquiv e) (hx.bounded.run e)).1

end StateFamily

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Basic
section

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Filter
open scoped Alphabet Matrix

/-! ## Scales -/

/-- Macro scale for the digital calculus: `k=K.height ≥ 2` tends to infinity,
`r=log k`; recalling Growth normalization, quantities are divided by `r`
(hence multiplied by `weight = r⁻¹`). Also `N/k` tends to infinity. -/
structure DigitScale (ι : Type) extends ScaledFamily ι where
  K : LogScale U
  two_le : ∀ i, 2 ≤ K.height i
  weight_eq : ∀ i, weight i = (K.log.height i)⁻¹
  N : ι → ℕ
  deep : ∀ c : ℝ, ∀ᶠ i in U, c * K.height i ≤ N i

variable {ι α β γ : Type}

namespace DigitScale

variable (M : DigitScale ι)

abbrev k : ι → ℝ := M.K.height

abbrev r : ι → ℝ := M.K.log.height

def width (i : ι) : ℕ := M.N i + M.N i

lemma k_pos (i) : 0 < M.k i := lt_of_lt_of_le (by norm_num) (M.two_le i)

lemma r_pos (i) : 0 < M.r i := Real.log_pos (lt_of_lt_of_le (by norm_num) (M.two_le i))

lemma weight_pos (i) : 0 < M.weight i := M.weight_eq i ▸ inv_pos.mpr (M.r_pos i)

lemma weight_mul_r (i) : M.weight i * M.r i = 1 :=
  M.weight_eq i ▸ inv_mul_cancel₀ (M.r_pos i).ne'

open Topology

lemma weight_tendsto : Tendsto M.weight M.U (𝓝 0) := by
  rw [funext M.weight_eq]
  exact tendsto_inv_atTop_zero.comp M.K.log.grows

lemma eval_r : M.eval M.r = 1 := by
  rw [← map_one (algebraMap ℝ (RealGerm M.U)), Scale.eval_tendsto_iff]
  simp_rw [weight_mul_r]
  exact tendsto_const_nhds

lemma eval_const (c : ℝ) : M.eval (fun _ => c) = 0 := by
  rw [Scale.eval_eq_zero_iff]
  simpa using M.weight_tendsto.mul_const c

def abyss : LogScale M.U where
  height i := M.N i
  grows := tendsto_atTop_mono' _ (by simpa [EventuallyLE] using M.deep 1) M.K.grows

lemma N_tendsto : Tendsto M.N M.U atTop :=
  tendsto_natCast_atTop_iff.mp M.abyss.grows

lemma width_tendsto : Tendsto M.width M.U atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right ..) M.N_tendsto

variable {F : Type*} [Norm F]

/-- `k^o(1)` -/
abbrev Small : Matrix α β (UltraGerm M.U F) → Prop := M.K.log.All .sub

/-- `exp(O(k))` -/
abbrev Slim : Matrix α β (UltraGerm M.U F) → Prop := M.K.All .mild

/-- `exp(o(N))` -/
abbrev Wide : Matrix α β (UltraGerm M.U F) → Prop := M.abyss.All .sub

lemma sep (c : ℝ) : ∀ᶠ i in M.U, c * M.r i ≤ M.k i := by
  have t : Tendsto (fun i ↦ (c * M.r i) / M.k i) M.U (𝓝 0) :=
    (((Real.isLittleO_log_id_atTop.const_mul_left c).tendsto_div_nhds_zero).comp M.K.grows)
  filter_upwards [t.eventually (ge_mem_nhds one_pos)] with i hi
  exact (div_le_one (M.k_pos i)).mp hi

lemma r_le_k (i) : M.r i ≤ M.k i :=
  (Real.log_le_sub_one_of_pos (M.k_pos i)).trans (sub_le_self _ zero_le_one)

lemma deep_log (c : ℝ) : ∀ᶠ i in M.U, c * M.r i ≤ M.N i := by
  filter_upwards [M.sep c, M.deep 1] with i hi hk
  rw [one_mul] at hk
  exact hi.trans hk

variable {M} {g : Matrix α β (UltraGerm M.U F)}

lemma Small.slim (h : M.Small g) : M.Slim g :=
  fun i j ↦ ((h i j).toMild.stepUp M.sep).toMild

lemma Slim.wide (h : M.Slim g) : M.Wide g :=
  fun i j ↦ (h i j).stepUp M.deep

lemma Small.wide (h : M.Small g) : M.Wide g := h.slim.wide

end DigitScale

/-! ## Registers -/

abbrev Register [StateSpace.Facts] (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] :=
  LimitState B (fun i ↦ ComplexDigits (n i) α)

/-- A full-width register on M. -/
abbrev FullRegister [StateSpace.Facts] (M : DigitScale ι) (α : Type) [Finite α] :=
  Register M.toScaledFamily M.width α

namespace Register

variable {u : Ultrafilter ι}

/-- Rounded action on complex digit tuples. **Transpose**: g operates in the wire direction;
q operates in the label direction. -/
def q [Finite β] (n : ι → ℕ) (g : Matrix β α (UltraGerm u ℂ)) (i : ι) :
    ComplexDigits (n i) β → ComplexDigits (n i) α :=
  letI := Fintype.ofFinite β
  ComplexDigits.round ((matrixGerm_surjective u g).choose i)ᵀ

lemma q_flicker [Finite α] [Fintype β] (u : Ultrafilter ι) (n : ι → ℕ)
    (g : ι → Matrix β α ℂ) :
    ∀ᶠ i in u, q n (matrixGerm u g) i = ComplexDigits.round (g i)ᵀ := by
  filter_upwards [matrixGerm_eq.mp (matrixGerm_surjective u (matrixGerm u g)).choose_spec] with i hi
  unfold q
  rw [hi]
  rw [Subsingleton.elim (Fintype.ofFinite β) (inferInstance : Fintype β)]

lemma q_zero [Finite α] [Finite β] (u : Ultrafilter ι) (n : ι → ℕ) :
    ∀ᶠ i in u, q n (0 : Matrix β α (UltraGerm u ℂ)) i = fun _ => 0 := by
  let := Fintype.ofFinite β
  rw [← matrixGerm_zero]
  filter_upwards [q_flicker u n (fun _ => (0 : Matrix β α ℂ))] with i hi
  rw [hi]; funext; simp

lemma q_one [Finite α] [DecidableEq α] (u : Ultrafilter ι) (n : ι → ℕ) :
    ∀ᶠ i in u, q n (1 : Matrix α α (UltraGerm u ℂ)) i = id := by
  let := Fintype.ofFinite α
  rw [← matrixGerm_one]
  filter_upwards [q_flicker u n (fun _ => (1 : Matrix α α ℂ))] with i hi
  rw [hi]; funext; simp

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} [Finite α]

section

variable [Finite β]

/-- Matrix arrow on registers, in wire direction: for identity this is ≤. -/
def Arrow (g : Matrix β α (UltraGerm B.U ℂ)) (x : Register B n α) (y : Register B n β) : Prop :=
  LimitState.Map (q n g) y x

variable {x x' : Register B n α} {y y' : Register B n β} {g : Matrix β α (UltraGerm B.U ℂ)}

lemma Arrow.map (h : Arrow g x y) : LimitState.Map (q n g) y x := h

lemma Arrow.weaken (h : Arrow g x y) (hx : x' ≤ x) (hy : y ≤ y') :
    Arrow g x' y' :=
  h.map.weaken hy hx

lemma Arrow.inf (h : Arrow g x y) (h' : Arrow g x' y') :
    Arrow g (x ⊓ x') (y ⊓ y') :=
  h.map.inf h'.map

lemma Arrow.sup (h : Arrow g x y) (h' : Arrow g x' y') :
    Arrow g (x ⊔ x') (y ⊔ y') :=
  h.map.sup h'.map

lemma Arrow.shift (h : Arrow g x y) (s : ℝ) :
    Arrow g (x.shift s) (y.shift s) :=
  h.map.shift _

lemma Arrow.geo (h : Arrow g x y) (h' : Arrow g x' y') (t) :
    Arrow g (x.geo x' t) (y.geo y' t) :=
  h.map.geo h'.map _

@[simp] lemma Arrow.zero (x : Register B n α) (y : Register B n β) : Arrow 0 x y :=
  (LimitState.Map.zero y x).congr_eventually ((q_zero ..).mono fun _ h => congrFun h.symm)

@[simp] lemma arrow_one [DecidableEq α] : Arrow 1 x x' ↔ x ≤ x' :=
  by rw [← LimitState.map_id_iff]; exact LimitState.map_near (.of_eventually ((q_one ..).mono fun _ h => congrFun h))

lemma Arrow.one [DecidableEq α] (x : Register B n α) : Arrow 1 x x := arrow_one.mpr le_rfl

end

lemma arrow_flicker [Fintype β] (g : ι → Matrix β α ℂ) (x : Register B n α) (y : Register B n β) :
    Arrow (matrixGerm B.U g) x y ↔ LimitState.Map (fun i ↦ ComplexDigits.round (g i)ᵀ) y x :=
  LimitState.map_near (.of_eventually ((q_flicker ..).mono fun _ h => congrFun h))

/-! ### Maxwell condition -/

def Maxwell (M : DigitScale ι) (x : Register M.toScaledFamily n α) : Prop :=
  ∀ (z : UltraGerm M.U ℂ), M.K.log.Sub z → ∀ [DecidableEq α],
    Arrow (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x x

variable {M : DigitScale ι} {x x' : Register M.toScaledFamily n α}

lemma maxwell_iff [d : DecidableEq α] :
    Maxwell M x ↔ ∀ z : UltraGerm M.U ℂ, M.K.log.Sub z →
      Arrow (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x x := by
  refine ⟨fun h z hz => h z hz, fun h z hz inst => ?_⟩
  have : inst = d := Subsingleton.elim ..
  subst inst
  exact h z hz

lemma Maxwell.inf (h : Maxwell M x) (h' : Maxwell M x') : Maxwell M (x ⊓ x') :=
  fun z hz _ ↦ (h z hz).inf (h' z hz)

lemma Maxwell.sup (h : Maxwell M x) (h' : Maxwell M x') : Maxwell M (x ⊔ x') :=
  fun z hz _ ↦ (h z hz).sup (h' z hz)

lemma Maxwell.shift (h : Maxwell M x) (s : ℝ) : Maxwell M (x.shift s) :=
  fun z hz _ ↦ (h z hz).shift _

lemma Maxwell.geo (h : Maxwell M x) (h' : Maxwell M x') (t) :
    Maxwell M (x.geo x' t) :=
  fun z hz _ ↦ (h z hz).geo (h' z hz) _

end Register

/-! ## Slicing complex digits -/

namespace Line

variable {n : ℕ}

def place (a m : ℕ) (x : Line n) : Line m :=
  (Bits.place a m x.1, Bits.place a m x.2)

lemma place_apply (a m) (x : Line n) :
    place a m x = (Bits.place a m x.1, Bits.place a m x.2) := rfl

lemma cut_place {a m} (h : a + n ≤ m) (x : Line n) :
    cut a n (place a m x) = x :=
  Prod.ext (Bits.cut_place h _) (Bits.cut_place h _)

end Line

namespace ComplexDigits

variable {n : ℕ}

/-- Like cut, but start bits can vary by slot. -/
def slice (s : α → ℕ) (m : ℕ) (x : ComplexDigits n α) : ComplexDigits m α :=
  fun a => Line.cut (s a) m (x a)

/-- Insert bits (truncating if necessary), at slot-varying starts. -/
def injectAt (s : α → ℕ) (m : ℕ) (x : ComplexDigits n α) : ComplexDigits m α :=
  fun a => Line.place (s a) m (x a)

def place (a m : ℕ) (x : ComplexDigits n α) : ComplexDigits m α :=
  injectAt (fun _ => a) m x

lemma slice_const (a m) (x : ComplexDigits n α) :
    slice (fun _ => a) m x = cut a m x := rfl

lemma place_apply (a m) (x : ComplexDigits n α) (i) :
    place a m x i = Line.place a m (x i) := rfl

lemma slice_apply (s m) (x : ComplexDigits n α) (i) :
    slice s m x i = Line.cut (s i) m (x i) := rfl

lemma injectAt_apply (s m) (x : ComplexDigits n α) (i) :
    injectAt s m x i = Line.place (s i) m (x i) := rfl

lemma slice_injectAt {s : α → ℕ} {m} (h : ∀ i, s i + n ≤ m) (x : ComplexDigits n α) :
    slice s n (injectAt s m x) = x :=
  funext fun i => Line.cut_place (h i) _

lemma cut_place {a m} (h : a + n ≤ m) (x : ComplexDigits n α) :
    cut a n (place a m x) = x :=
  slice_injectAt (s := fun _ => a) (fun _ => h) _

lemma slice_slice (s t : α → ℕ) {m p} (x : ComplexDigits n α) (h : ∀ i, t i + p ≤ m) :
    slice t p (slice s m x) = slice (s + t) p x :=
  funext fun i => Prod.ext (Bits.cut_cut _ _ _ (h i)) (Bits.cut_cut _ _ _ (h i))

end ComplexDigits

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Grading
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

section hom

variable {α : Type} {n m : ℕ}

namespace Line

def low (h : m ≤ n) : Line n →+ Line m :=
  AddMonoidHom.prodMap (Bits.low h).toAddMonoidHom (Bits.low h).toAddMonoidHom

def high (h : m ≤ n) : Line m →+ Line n :=
  AddMonoidHom.prodMap (Bits.high h) (Bits.high h)

lemma low_apply (h : m ≤ n) (x : Line n) :
    low h x = (Bits.low h x.1, Bits.low h x.2) := rfl

lemma high_apply (h : m ≤ n) (x : Line m) :
    high h x = (Bits.high h x.1, Bits.high h x.2) := rfl

lemma chart_fst {a b} (e : n = a+b) (x : Line n) :
    (chart a b e x).1 = low (by omega) x := rfl

lemma chart_incl {a b} (e : n = a+b) (x : Line b) :
    (chart a b e).symm (0,x) = high (by omega) x := by
  change ((Bits.chart a b e).symm (0,x.1), (Bits.chart a b e).symm (0,x.2)) = _
  simp [Bits.chart_symm_apply,high_apply]

lemma low_self (x : Line n) : low le_rfl x = x := by simp [low_apply]

lemma high_self (x : Line n) : high le_rfl x = x := by simp [high_apply]

lemma low_low {p} (h : m ≤ n) (k : p ≤ m) (x : Line n) :
    low k (low h x) = low (k.trans h) x := by simp [low_apply]

lemma high_high {p} (h : m ≤ n) (k : p ≤ m) (x : Line p) :
    high h (high k x) = high (k.trans h) x := by simp [high_apply]

lemma low_bar (h : m ≤ n) (x : Line n) :
    low h (bar n x) = bar m (low h x) := by simp [low_apply,bar_apply]

lemma high_bar (h : m ≤ n) (x : Line m) :
    high h (bar m x) = bar n (high h x) := by simp [high_apply,bar_apply]

lemma cut_zero_eq_low (h : m ≤ n) (x : Line n) :
    cut 0 m x = low h x := by simp [cut, Bits.cut_zero_eq_low h, low_apply]

end Line

namespace ComplexDigits

def low (h : m ≤ n) : ComplexDigits n α →+ ComplexDigits m α :=
  AddMonoidHom.pi fun i => (Line.low h).comp (Pi.evalAddMonoidHom _ i)

def high (h : m ≤ n) : ComplexDigits m α →+ ComplexDigits n α :=
  AddMonoidHom.pi fun i => (Line.high h).comp (Pi.evalAddMonoidHom _ i)

lemma low_apply (h : m ≤ n) (x : ComplexDigits n α) (i) : low h x i = Line.low h (x i) := rfl

lemma high_apply (h : m ≤ n) (x : ComplexDigits m α) (i) : high h x i = Line.high h (x i) := rfl

lemma chart_fst {a b} (e : n = a+b) (x : ComplexDigits n α) :
    (chart a b e α x).1 = low (by omega) x := rfl

lemma chart_incl {a b} (e : n = a+b) (x : ComplexDigits b α) :
    (chart a b e α).symm (0,x) = high (by omega) x :=
  funext fun _ => Line.chart_incl e _

lemma low_self (x : ComplexDigits n α) : low le_rfl x = x :=
  funext fun _ => Line.low_self _

lemma high_self (x : ComplexDigits n α) : high le_rfl x = x :=
  funext fun _ => Line.high_self _

lemma low_low {p} (h : m ≤ n) (k : p ≤ m) (x : ComplexDigits n α) :
    low k (low h x) = low (k.trans h) x :=
  funext fun _ => Line.low_low h k _

lemma high_high {p} (h : m ≤ n) (k : p ≤ m) (x : ComplexDigits p α) :
    high h (high k x) = high (k.trans h) x :=
  funext fun _ => Line.high_high h k _

lemma low_bar (h : m ≤ n) (x : ComplexDigits n α) :
    low h (bar n α x) = bar m α (low h x) :=
  funext fun _ => Line.low_bar h _

lemma high_bar (h : m ≤ n) (x : ComplexDigits m α) :
    high h (bar m α x) = bar n α (high h x) :=
  funext fun _ => Line.high_bar h _

lemma cut_zero_eq_low (h : m ≤ n) (x : ComplexDigits n α) :
    cut 0 m x = low h x :=
  funext fun _ => Line.cut_zero_eq_low h _

end ComplexDigits

end hom

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {n m : ι → ℕ} {α : Type} [Finite α]

namespace Register

open Classical

variable {a b : ι → ℕ}

def bitsChart (α : Type) (e : n = a + b) :=
  fun i => ComplexDigits.chart (a i) (b i) (n := n i) (congrFun e i) α

omit [StateSpace.Facts] [Finite α] in
lemma tile_bitsChart (e : n = a + b) : Tile (bitsChart α e) :=
  fun _ => ComplexDigits.goodChart ..

omit [StateSpace.Facts] in
lemma eq_add_sub_bits (h : m ≤ n) : n = m + (n - m) :=
  funext fun i => (Nat.add_sub_of_le (h i)).symm

omit [StateSpace.Facts] in
lemma eq_sub_add_bits (h : m ≤ n) : n = n - m + m :=
  (eq_add_sub_bits h).trans (add_comm ..)

/-- Low-bit quotient. Only specified for `m ≤ n`. -/
def lowBits (m : ι → ℕ) (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState B (fun i => ComplexDigits (m i) α) :=
  if h : m ≤ n then x.gradeQuotient (bitsChart α (eq_add_sub_bits h))
  else LimitState.anchor B _ 0

/-- High-bit kernel. Only specified for `m ≤ n`. -/
def highBits (m : ι → ℕ) (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState B (fun i => ComplexDigits (m i) α) :=
  if h : m ≤ n then x.gradeKernel (bitsChart α (eq_sub_add_bits h))
  else LimitState.anchor B _ 0

-- To protect clients outside this file from depending on implementation
-- choices we rely below on the exact grade lemmas.

lemma lowBits_eq_gradeQuotient (e : n = a + b) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    lowBits a x = x.gradeQuotient (bitsChart α e) := by
  have h : a ≤ n := by rw [e]; exact le_self_add
  obtain rfl : n - a = b := by rw [e]; ext; simp
  exact dite_eq_left h

lemma highBits_eq_gradeKernel (e : n = a + b) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    highBits b x = x.gradeKernel (bitsChart α e) := by
  have h : b ≤ n := by rw [e]; exact le_add_self
  obtain rfl : n - b = a := by rw [e]; ext; simp
  exact dite_eq_left h

lemma length_bits (e : n = a + b) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits a x).length + (highBits b x).length = x.length := by
  rw [lowBits_eq_gradeQuotient e,highBits_eq_gradeKernel e]
  exact LimitState.length_grade (tile_bitsChart _) _

lemma D_bits (e : n = a + b) (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits a x).D (lowBits a y) + (highBits b x).D (highBits b y) ≤ x.D y := by
  simp only [lowBits_eq_gradeQuotient e,highBits_eq_gradeKernel e]
  exact LimitState.D_grade (tile_bitsChart _) _ _

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

section
variable (h : m ≤ n)
include h

lemma lowBits_grade (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    lowBits m x = x.gradeQuotient (bitsChart α (eq_add_sub_bits h)) :=
  lowBits_eq_gradeQuotient _ x

lemma highBits_grade (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    highBits m x = x.gradeKernel (bitsChart α (eq_sub_add_bits h)) :=
  highBits_eq_gradeKernel _ x

lemma lowBits_inf (x y : LimitState B (fun i => ComplexDigits (n i) α)) : lowBits m (x ⊓ y) = lowBits m x ⊓ lowBits m y := by
  simp only [lowBits_grade h]
  exact LimitState.gradeQuotient_inf (tile_bitsChart _) _ _

lemma D_lowBits (x y : LimitState B (fun i => ComplexDigits (n i) α)) : (lowBits m x).D (lowBits m y) ≤ x.D y := by
  simp only [lowBits_grade h]
  exact LimitState.D_gradeQuotient (tile_bitsChart _) _ _

lemma lowBits_mono : Monotone (lowBits m : LimitState B (fun i => ComplexDigits (n i) α) → _) := by
  intro x y le
  simp only [lowBits_grade h]
  exact LimitState.gradeQuotient_mono (tile_bitsChart _) le

lemma lowBits_anchor (t : ℝ) :
    lowBits m (LimitState.anchor B _ t : LimitState B (fun i => ComplexDigits (n i) α)) = LimitState.anchor B _ t := by
  rw [lowBits_grade h]
  exact LimitState.gradeQuotient_anchor _ (tile_bitsChart _) _

lemma band_lowBits {l u} {x : LimitState B (fun i => ComplexDigits (n i) α)}
    (hx : x.Band l u) : (lowBits m x).Band l u := by
  rw [lowBits_grade h]
  exact hx.gradeQuotient (tile_bitsChart _)

lemma highBits_sup (x y : LimitState B (fun i => ComplexDigits (n i) α)) : highBits m (x ⊔ y) = highBits m x ⊔ highBits m y := by
  simp only [highBits_grade h]
  exact LimitState.gradeKernel_sup (tile_bitsChart _) _ _

lemma D_highBits (x y : LimitState B (fun i => ComplexDigits (n i) α)) : (highBits m x).D (highBits m y) ≤ x.D y := by
  simp only [highBits_grade h]
  exact LimitState.D_gradeKernel (tile_bitsChart _) _ _

lemma highBits_mono : Monotone (highBits m : LimitState B (fun i => ComplexDigits (n i) α) → _) := by
  intro x y le
  simp only [highBits_grade h]
  exact LimitState.gradeKernel_mono (tile_bitsChart _) le

lemma highBits_anchor (t : ℝ) :
    highBits m (LimitState.anchor B _ t : LimitState B (fun i => ComplexDigits (n i) α)) = LimitState.anchor B _ t := by
  rw [highBits_grade h]
  exact LimitState.gradeKernel_anchor _ (tile_bitsChart _) _

lemma band_highBits {l u} {x : LimitState B (fun i => ComplexDigits (n i) α)}
    (hx : x.Band l u) : (highBits m x).Band l u := by
  rw [highBits_grade h]
  exact hx.gradeKernel (tile_bitsChart _)

lemma map_lowBits {f : ∀ i, ComplexDigits (m i) α → Y i} {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B Y} :
    LimitState.Map f (lowBits m x) y ↔ LimitState.Map (fun i t => f i (ComplexDigits.low (h i) t)) x y := by
  rw [lowBits_grade h]
  exact LimitState.map_gradeQuotient (tile_bitsChart _)

lemma map_highBits {f : ∀ i, Y i → ComplexDigits (m i) α} {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B Y} :
    LimitState.Map f y (highBits m x) ↔ LimitState.Map (fun i t => ComplexDigits.high (h i) (f i t)) y x := by
  rw [highBits_grade h, LimitState.map_gradeKernel (tile_bitsChart _)]
  simp only [bitsChart,ComplexDigits.chart_incl]

lemma le_lowBits {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B (fun i => ComplexDigits (m i) α)} :
    y ≤ lowBits m x ↔ LimitState.Map (fun i => ComplexDigits.low (h i)) x y :=
  LimitState.map_id_iff.symm.trans (map_lowBits h)

lemma highBits_le {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B (fun i => ComplexDigits (m i) α)} :
    highBits m x ≤ y ↔ LimitState.Map (fun i => ComplexDigits.high (h i)) y x :=
  LimitState.map_id_iff.symm.trans (map_highBits h)

lemma map_low (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState.Map (fun i => ComplexDigits.low (h i)) x (lowBits m x) :=
  (le_lowBits h).mp le_rfl

lemma map_high (x : LimitState B (fun i => ComplexDigits (n i) α)) : LimitState.Map (fun i => ComplexDigits.high (h i)) (highBits m x) x :=
  (highBits_le h).mp le_rfl

end

@[simp] lemma lowBits_self (x : LimitState B (fun i => ComplexDigits (n i) α)) : lowBits n x = x := by
  apply eq_of_forall_le_iff; intro y
  rw [le_lowBits le_rfl, ← LimitState.map_id_iff]
  apply iff_of_eq
  congr 1
  exact funext fun _ => funext ComplexDigits.low_self

@[simp] lemma highBits_self (x : LimitState B (fun i => ComplexDigits (n i) α)) : highBits n x = x := by
  apply eq_of_forall_ge_iff; intro y
  rw [highBits_le le_rfl, ← LimitState.map_id_iff]
  apply iff_of_eq
  congr 1
  exact funext fun _ => funext ComplexDigits.high_self

variable {p : ι → ℕ}

lemma lowBits_lowBits (h : m ≤ n) (k : p ≤ m) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    lowBits p (lowBits m x) = lowBits p x := by
  apply eq_of_forall_le_iff; intro y
  rw [le_lowBits k, map_lowBits h, le_lowBits (k.trans h)]
  simp only [ComplexDigits.low_low]

lemma highBits_highBits (h : m ≤ n) (k : p ≤ m) (x : LimitState B (fun i => ComplexDigits (n i) α)) :
    highBits p (highBits m x) = highBits p x := by
  apply eq_of_forall_ge_iff; intro y
  rw [highBits_le k, map_highBits h, highBits_le (k.trans h)]
  simp only [ComplexDigits.high_high]
open Filter

lemma D_lowBits_congr (hm : m ≤ n) (hp : p ≤ n) (eq : m =ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits m x).D (lowBits m y) = (lowBits p x).D (lowBits p y) := by
  simp only [lowBits_grade hm,lowBits_grade hp]
  rw [← (x.represents.gradeQuotient (tile_bitsChart _)).D_eq (y.represents.gradeQuotient (tile_bitsChart _)),
    ← (x.represents.gradeQuotient (tile_bitsChart _)).D_eq (y.represents.gradeQuotient (tile_bitsChart _))]
  apply B.eval_congr
  filter_upwards [eq] with i hi
  let val (r : {r // r ≤ n i}) :=
    let c := ComplexDigits.chart r (n i-r) (Nat.add_sub_of_le r.2).symm α
    StateSpace.defect id (StateSpace.gradeQuotient c (y.rep i)) (StateSpace.gradeQuotient c (x.rep i))
  have aux := congrArg val (show (⟨m i,hm i⟩ : {r // r ≤ n i}) = ⟨p i,hp i⟩ from Subtype.ext hi)
  simp only [StateFamily.gradeQuotient,bitsChart,Pi.sub_apply]
  dsimp only [val] at aux
  exact aux

lemma D_lowBits_mono (hm : m ≤ n) (hp : p ≤ n) (h : m ≤ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (lowBits m x).D (lowBits m y) ≤ (lowBits p x).D (lowBits p y) := by
  have eq : m =ᶠ[B.U] m ⊓ p := h.mono fun _ le => (inf_eq_left.mpr le).symm
  rw [D_lowBits_congr hm (inf_le_right.trans hp) eq,
    ← lowBits_lowBits hp inf_le_right, ← lowBits_lowBits hp inf_le_right y]
  exact D_lowBits inf_le_right _ _

lemma D_highBits_congr (hm : m ≤ n) (hp : p ≤ n) (eq : m =ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (highBits m x).D (highBits m y) = (highBits p x).D (highBits p y) := by
  simp only [highBits_grade hm,highBits_grade hp]
  rw [← (x.represents.gradeKernel (tile_bitsChart _)).D_eq (y.represents.gradeKernel (tile_bitsChart _)),
    ← (x.represents.gradeKernel (tile_bitsChart _)).D_eq (y.represents.gradeKernel (tile_bitsChart _))]
  apply B.eval_congr
  filter_upwards [eq] with i hi
  let val (r : {r // r ≤ n i}) :=
    let c := ComplexDigits.chart (n i - r) r (Nat.sub_add_cancel r.2).symm α
    StateSpace.defect id (StateSpace.gradeKernel c (y.rep i)) (StateSpace.gradeKernel c (x.rep i))
  have aux := congrArg val (show (⟨m i,hm i⟩ : {r // r ≤ n i}) = ⟨p i,hp i⟩ from Subtype.ext hi)
  simp only [StateFamily.gradeKernel,bitsChart,Pi.sub_apply]
  dsimp only [val] at aux
  exact aux

lemma D_highBits_mono (hm : m ≤ n) (hp : p ≤ n) (h : m ≤ᶠ[B.U] p)
    (x y : LimitState B (fun i => ComplexDigits (n i) α)) :
    (highBits m x).D (highBits m y) ≤ (highBits p x).D (highBits p y) := by
  have eq : m =ᶠ[B.U] m ⊓ p := h.mono fun _ le => (inf_eq_left.mpr le).symm
  rw [D_highBits_congr hm (inf_le_right.trans hp) eq,
    ← highBits_highBits hp inf_le_right, ← highBits_highBits hp inf_le_right y]
  exact D_highBits inf_le_right _ _

end Register

namespace Growth.LimitState

alias Band.lowBits := Register.band_lowBits
alias Band.highBits := Register.band_highBits

open Register

variable {r s : ι → ℕ} {β : Type} [Finite β]
variable {x : LimitState B (fun i => ComplexDigits (n i) α)} {y : LimitState B (fun i => ComplexDigits (r i) β)}
variable {f : ∀ i, ComplexDigits (n i) α → ComplexDigits (r i) β} {g : ∀ i, ComplexDigits (m i) α → ComplexDigits (s i) β}

lemma Map.lowBits (hf : Map f x y) (hm : m ≤ n) (hs : s ≤ r)
    (hne : B.Near (fun i a => ComplexDigits.low (hs i) (f i a))
      (fun i a => g i (ComplexDigits.low (hm i) a))) :
    Map g (lowBits m x) (lowBits s y) :=
  (map_lowBits hm).mpr (((map_low hs y).comp hf).of_near hne)

lemma Map.highBits (hf : Map f x y) (hm : m ≤ n) (hs : s ≤ r)
    (hne : B.Near (fun i a => f i (ComplexDigits.high (hm i) a))
      (fun i a => ComplexDigits.high (hs i) (g i a))) :
    Map g (highBits m x) (highBits s y) :=
  (map_highBits hs).mpr ((hf.comp (map_high hm x)).of_near hne)

end Growth.LimitState

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.ChangeOfLabels
section

/-!
# Action of quasi-additive equivalences on limit states
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence.Schanuel
open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {s : Scale ι}
variable {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*} {W : ι → Type*}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]

variable {e : ∀ i, X i ≃ Y i}

/-- Alias to `QuasiAdditive` for equivalences. -/
abbrev QuasiAdditiveEquiv (s : Scale ι) (e : ∀ i, X i ≃ Y i) : Prop :=
  s.QuasiAdditive (fun i p => e i p)

namespace QuasiAdditiveEquiv

theorem quasi (he : s.QuasiAdditiveEquiv e) : s.QuasiAdditive (fun i p => e i p) := he

theorem refl : s.QuasiAdditiveEquiv (fun i => Equiv.refl (X i)) := QuasiAdditive.id

theorem symm (he : s.QuasiAdditiveEquiv e) : s.QuasiAdditiveEquiv (fun i => (e i).symm) :=
  he.quasi.symm

theorem trans (he : s.QuasiAdditiveEquiv e) {d : ∀ i, Y i ≃ Z i} (hd : s.QuasiAdditiveEquiv d) :
    s.QuasiAdditiveEquiv (fun i => (e i).trans (d i)) :=
  hd.quasi.comp he.quasi

theorem prod (he : s.QuasiAdditiveEquiv e) {d : ∀ i, Z i ≃ W i} (hd : s.QuasiAdditiveEquiv d) :
    s.QuasiAdditiveEquiv (fun i => (e i).prodCongr (d i)) :=
  he.quasi.prod hd.quasi

theorem addEquiv (e : ∀ i, X i ≃+ Y i) : s.QuasiAdditiveEquiv (fun i => (e i).toEquiv) :=
  QuasiAdditive.addEquiv e

theorem swap : s.QuasiAdditiveEquiv (fun i => Equiv.prodComm (X i) (Y i)) :=
  QuasiAdditive.of_additive fun _ _ _ => rfl

theorem assoc : s.QuasiAdditiveEquiv (fun i => Equiv.prodAssoc (X i) (Y i) (Z i)) :=
  QuasiAdditive.of_additive fun _ _ _ => rfl

theorem sign : s.QuasiAdditiveEquiv (fun i => Equiv.neg (X i)) := QuasiAdditive.id.neg

end QuasiAdditiveEquiv

variable {U V : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
variable {f : ∀ i, U i → V i}

theorem QuasiAdditive.shear (hf : s.QuasiAdditive f) : s.QuasiAdditiveEquiv (fun i => shear (f i)) :=
  QuasiAdditive.fst.pair (QuasiAdditive.snd.sub (hf.comp .fst))

theorem QuasiAdditive.mix (hf : s.QuasiAdditive f) : s.QuasiAdditiveEquiv (fun i => mixQuot (f i)) :=
  (hf.row .id).pair .fst
end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

variable {e : ∀ i, X i ≃ Y i}

namespace StateFamily

theorem Represents.map {f : ∀ i, X i → Y i} {x : StateFamily B X} {y : StateFamily B Y}
    {a : LimitState B X} {b : LimitState B Y} (hx : x.Represents a) (hy : y.Represents b) (hf : B.QuasiAdditive f)
    (h : defect f x y = 0) : LimitState.Map f a b :=
  ⟨hf, (hx.defect_eq hy hf).symm.trans h⟩

end StateFamily

namespace LimitState

private theorem exists_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    ∃ b : LimitState B Y, Map (fun i p => e i p) a b ∧ Map (fun i p => (e i).symm p) b a := by
  obtain ⟨l, u, hc⟩ := a.live_rep.bounded
  obtain ⟨hy, h, k⟩ := a.live_rep.transit hc he.quasi
  exact ⟨_, a.represents.map hy.represents he.quasi h, hy.represents.map a.represents he.symm.quasi k⟩

open Classical in
/-- Relabel action via an equivalence (assumed quasi-additive in API). -/
def relabel (e : ∀ i, X i ≃ Y i) (a : LimitState B X) : LimitState B Y :=
  if he : B.QuasiAdditiveEquiv e then (exists_relabel he a).choose else anchor B Y 0

theorem map_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    Map (fun i p => e i p) a (relabel e a) := by
  rw [relabel, dite_eq_left he]
  exact (exists_relabel he a).choose_spec.1

theorem map_relabel_symm (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    Map (fun i p => (e i).symm p) (relabel e a) a := by
  rw [relabel, dite_eq_left he]
  exact (exists_relabel he a).choose_spec.2

variable {a a' : LimitState B X} {b : LimitState B Y} {c : LimitState B Z}

theorem le_relabel (he : B.QuasiAdditiveEquiv e) :
    b ≤ relabel e a ↔ Map (fun i p => e i p) a b :=
  ⟨fun h => (map_relabel he a).anti_right h,
    fun h => le_of_map_id ((h.comp (map_relabel_symm he a)).congr
      fun i => (e i).apply_symm_apply)⟩

theorem relabel_le (he : B.QuasiAdditiveEquiv e) :
    relabel e a ≤ b ↔ Map (fun i p => (e i).symm p) b a :=
  ⟨fun h => (map_relabel_symm he a).mono_left h,
    fun h => le_of_map_id (((map_relabel he a).comp h).congr
      fun i => (e i).apply_symm_apply)⟩

theorem relabel_eq_iff (he : B.QuasiAdditiveEquiv e) :
    relabel e a = b ↔ Map (fun i p => e i p) a b ∧ Map (fun i p => (e i).symm p) b a := by
  rw [le_antisymm_iff, and_comm, le_relabel he, relabel_le he]

theorem reciprocity (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => e i p) a b - length b =
      defect (fun i p => (e i).symm p) b a - length a :=
  StateFamily.reciprocity he.quasi a.live_rep.bounded b.live_rep.bounded

theorem length_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    length (relabel e a) = length a := by
  have h := reciprocity he a (relabel e a)
  rw [(map_relabel he a).vanishes, (map_relabel_symm he a).vanishes] at h
  exact sub_right_inj.mp h

theorem relabel_eq_of_length (he : B.QuasiAdditiveEquiv e)
    (h : Map (fun i p => e i p) a b) (h' : length a ≤ length b) :
    relabel e a = b :=
  (eq_of_length_le ((le_relabel he).mpr h) ((length_relabel he a).le.trans h')).symm

theorem map_from_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Y i → Z i} :
    Map f (relabel e a) c ↔ Map (fun i p => f i (e i p)) a c :=
  ⟨fun h => h.comp (map_relabel he a), fun h =>
    (h.comp (map_relabel_symm he a)).congr fun _ _ => congrArg _ (Equiv.apply_symm_apply ..)⟩

theorem map_to_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Z i → Y i} :
    Map f c (relabel e a) ↔ Map (fun i p => (e i).symm (f i p)) c a :=
  ⟨fun h => (map_relabel_symm he a).comp h, fun h =>
    ((map_relabel he a).comp h).congr fun _ _ => Equiv.apply_symm_apply ..⟩

theorem defect_from_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Y i → Z i} (hf : B.QuasiAdditive f)
    (a : LimitState B X) (c : LimitState B Z) :
    defect f (relabel e a) c = defect (fun i p => f i (e i p)) a c := by
  apply le_antisymm _ ((map_relabel he a).defect_comp_le hf c)
  simpa using (map_relabel_symm he a).defect_comp_le (hf.comp he.quasi) c

theorem defect_to_relabel (he : B.QuasiAdditiveEquiv e) (f : ∀ i, Z i → Y i)
    (c : LimitState B Z) (a : LimitState B X) :
    defect f c (relabel e a) = defect (fun i p => (e i).symm (f i p)) c a := by
  apply le_antisymm _ ((map_relabel_symm he a).defect_precomp_le f c)
  simpa using (map_relabel he a).defect_precomp_le (fun i p => (e i).symm (f i p)) c

theorem defect_via_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => e i p) a b = D b (relabel e a) :=
  (defect_from_relabel he .id a b).symm

theorem D_relabel (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    D (relabel e a) (relabel e a') = D a a' := by
  rw [← defect_via_relabel he, defect_to_relabel he]
  simp only [Equiv.symm_apply_apply]; rfl

theorem relabel_le_relabel (he : B.QuasiAdditiveEquiv e) :
    relabel e a ≤ relabel e a' ↔ a ≤ a' := by
  rw [le_def, D_relabel he, ← le_def]

theorem relabel_mono (he : B.QuasiAdditiveEquiv e) (h : a ≤ a') : relabel e a ≤ relabel e a' :=
  (relabel_le_relabel he).mpr h

theorem relabel_anchor (he : B.QuasiAdditiveEquiv e) (t : ℝ) :
    relabel e (anchor B X t) = anchor B Y t :=
  (relabel_eq_iff he).mpr ⟨map_anchor he.quasi t, map_anchor he.symm.quasi t⟩

theorem Band.relabel {l u : ℝ} (h : Band l u a) (he : B.QuasiAdditiveEquiv e) :
    Band l u (relabel e a) :=
  ⟨h.ordered,
    by rw [← relabel_anchor he]; exact relabel_mono he h.lower,
    by rw [← relabel_anchor he]; exact relabel_mono he h.upper⟩

theorem relabel_symm_cancel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    relabel (fun i => (e i).symm) (relabel e a) = a :=
  (relabel_eq_iff he.symm).mpr ⟨map_relabel_symm he a, map_relabel he a⟩

theorem relabel_symm_cancel' (he : B.QuasiAdditiveEquiv e) (b : LimitState B Y) :
    relabel e (relabel (fun i => (e i).symm) b) = b :=
  relabel_symm_cancel he.symm b

@[simp] theorem relabel_refl (a : LimitState B X) :
    relabel (fun _ => Equiv.refl _) a = a :=
  (relabel_eq_iff .refl).mpr ⟨map_self a, map_self a⟩

theorem relabel_trans {d : ∀ i, Y i ≃ Z i} (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d) (a : LimitState B X) :
    relabel (fun i => (e i).trans (d i)) a = relabel d (relabel e a) :=
  (relabel_eq_iff (he.trans hd)).mpr
    ⟨(map_relabel hd _).comp (map_relabel he _),
      (map_relabel_symm he _).comp (map_relabel_symm hd _)⟩

theorem relabel_near {d : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e)
    (h : B.Near (fun i p => e i p) (fun i p => d i p)) (a : LimitState B X) :
    relabel e a = relabel d a := by
  have hd : B.QuasiAdditiveEquiv d := h.quasi he.quasi
  exact relabel_eq_of_length he ((map_relabel hd a).of_near h.symm) (length_relabel hd a).ge

theorem relabel_prod {d : ∀ i, Z i ≃ W i} (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (a : LimitState B X) (c : LimitState B Z) :
    relabel (fun i => (e i).prodCongr (d i)) (pack a c) =
      pack (relabel e a) (relabel d c) :=
  (relabel_eq_iff (he.prod hd)).mpr
    ⟨(map_relabel he _).prod (map_relabel hd _),
      (map_relabel_symm he _).prod (map_relabel_symm hd _)⟩

theorem relabel_shift (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (s : ℝ) :
    relabel e (shift a s) = shift (relabel e a) s :=
  (relabel_eq_iff he).mpr ⟨(map_relabel he _).shift s, (map_relabel_symm he _).shift s⟩

theorem relabel_geo (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) (t : I) :
    relabel e (geo a a' t) = geo (relabel e a) (relabel e a') t :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).geo (map_relabel he _) t,
      (map_relabel_symm he _).geo (map_relabel_symm he _) t⟩

theorem relabel_inf (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    relabel e (a ⊓ a') = relabel e a ⊓ relabel e a' :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).inf (map_relabel he _),
      (map_relabel_symm he _).inf (map_relabel_symm he _)⟩

theorem relabel_sup (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    relabel e (a ⊔ a') = relabel e a ⊔ relabel e a' :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).sup (map_relabel he _),
      (map_relabel_symm he _).sup (map_relabel_symm he _)⟩

theorem relabel_clip (he : B.QuasiAdditiveEquiv e) (l u : ℝ) (a : LimitState B X) :
    relabel e (clip l u a) = clip l u (relabel e a) :=
  (relabel_eq_iff he).mpr ⟨(map_relabel he _).clip _ _, (map_relabel_symm he _).clip _ _⟩

/-- The relabel action as order isomorphism. -/
def relabelIso (he : B.QuasiAdditiveEquiv e) : LimitState B X ≃o LimitState B Y where
  toFun := relabel e
  invFun := relabel (fun i => (e i).symm)
  left_inv := relabel_symm_cancel he
  right_inv := relabel_symm_cancel' he
  map_rel_iff' := relabel_le_relabel he

end LimitState

namespace StateFamily

variable {x : StateFamily B X} {a : LimitState B X}

theorem Represents.transit {l u : ℝ} (hx : x.Represents a) (hc : Caps l u x) (he : B.QuasiAdditiveEquiv e) :
    (forward (fun i p => e i p) u x).Represents (a.relabel e) := by
  obtain ⟨hy, h, k⟩ := hx.live.transit hc he.quasi
  exact ⟨hy, ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map hy.represents he.quasi h, hy.represents.map hx he.symm.quasi k⟩).symm⟩

theorem Represents.move (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : (run e x).Bounded) :
    (run e x).Represents (a.relabel e) := by
  obtain ⟨hy, h, k⟩ := hx.live.move he.quasi hy
  exact ⟨hy, ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map hy.represents he.quasi h, hy.represents.map hx he.symm.quasi k⟩).symm⟩

theorem Represents.run (hx : x.Represents a) (e : ∀ i, X i ≃+ Y i) :
    (run (fun i => (e i).toEquiv) x).Represents (a.relabel (fun i => (e i).toEquiv)) :=
  hx.move (.addEquiv e) (hx.live.bounded.run e)

end StateFamily

namespace LimitState

@[simp] theorem relabel_swap (a : LimitState B X) (b : LimitState B Y) :
    relabel (fun _ => Equiv.prodComm ..) (pack a b) = pack b a :=
  ((a.represents.pack b.represents).run (fun _ => AddEquiv.prodComm)).unique (b.represents.pack a.represents)
    (funext fun i => Circuit.run_swap (a.rep i) (b.rep i))

@[simp] theorem relabel_assoc (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    relabel (fun _ => Equiv.prodAssoc ..) (pack (pack a b) c) = pack a (pack b c) :=
  (((a.represents.pack b.represents).pack c.represents).run (fun _ => AddEquiv.prodAssoc)).unique
    (a.represents.pack (b.represents.pack c.represents))
    (funext fun i => Circuit.run_assoc (a.rep i) (b.rep i) (c.rep i))

@[simp] theorem relabel_neg (a : LimitState B X) : relabel (fun _ => Equiv.neg _) a = a :=
  relabel_eq_of_length .sign (map_neg_self a) le_rfl

variable {f : ∀ i, X i → Y i} {a : LimitState B X} {b : LimitState B Y}

theorem Map.shear (hf : Map f a b) :
    relabel (fun i => shear (f i)) (pack a b) = pack a b :=
  relabel_eq_of_length hf.quasi.shear
    ((map_fst a b).pair ((map_snd a b).sub (hf.comp (map_fst a b)))) le_rfl

theorem D_shear (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    D (pack a b) (relabel (fun i => shear (f i)) (pack a b)) = defect f a b := by
  rw [← defect_via_relabel hf.shear]
  apply le_antisymm
  · refine (defect_col (map_fst a b).quasi (Scale.QuasiAdditive.snd.sub (hf.comp .fst))
      (pack a b) a b).trans ?_
    rw [(map_fst a b).vanishes, zero_add]
    simp only [sub_eq_add_neg]
    refine (defect_add _ _ _ _).trans ?_
    rw [(map_snd a b).vanishes, zero_add, defect_neg]
    exact (map_fst a b).defect_comp_le hf b
  · refine le_trans ?_ ((map_inl a b).defect_comp_le hf.shear.quasi _)
    refine le_trans ?_ ((map_snd a b).defect_precomp_le _ _)
    simp

theorem map_iff_shear (hf : B.QuasiAdditive f) :
    Map f a b ↔ relabel (fun i => shear (f i)) (pack a b) = pack a b :=
  ⟨Map.shear, fun h => ⟨hf, by rw [← D_shear hf, h, D_self]⟩⟩

end LimitState

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.GraphComparison
section

/-!
# Grading along a graph

The quotient is the largest weakening of the target admitting a map from
the source. Dually, the kernel is the smallest strengthening of the source.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

namespace LimitState

/-- Lower (quotient) output of graph comparator. -/
def graphQuotient (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) : LimitState B Y :=
  gradeQuotient (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b))

/-- Upper (kernel) output of graph comparator. -/
def graphKernel (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) : LimitState B X :=
  gradeKernel (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b))

variable {f : ∀ i, X i → Y i}

theorem graphQuotient_def (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    graphQuotient f a b =
      gradeQuotient (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b)) := by
  rfl

theorem graphKernel_def (f : ∀ i, X i → Y i) (a : LimitState B X) (b : LimitState B Y) :
    graphKernel f a b =
      gradeKernel (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b)) := by
  rfl

variable {a a' : LimitState B X} {b b' : LimitState B Y} {c : LimitState B Z}

theorem le_graphQuotient (hf : B.QuasiAdditive f) :
    b' ≤ graphQuotient f a b ↔ Map f a b' ∧ b' ≤ b := by
  rw [graphQuotient, le_gradeQuotient Tile.refl, map_from_relabel hf.mix, ← map_id_iff]
  exact map_row_iff (f := f) (g := fun _ => id)

theorem graphKernel_le (hf : B.QuasiAdditive f) :
    graphKernel f a b ≤ a' ↔ a ≤ a' ∧ Map f a' b := by
  rw [graphKernel, gradeKernel_le Tile.refl, map_to_relabel hf.mix]
  simp only [Equiv.refl_symm, Equiv.refl_apply, mixQuot_symm_apply, add_zero,
    map_to_pack, map_neg_iff, map_id_iff']

theorem graphQuotient_le (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) : graphQuotient f a b ≤ b :=
  ((le_graphQuotient hf).mp le_rfl).2

theorem le_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) : a ≤ graphKernel f a b :=
  ((graphKernel_le hf).mp le_rfl).1

theorem map_graphQuotient (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    Map f a (graphQuotient f a b) :=
  ((le_graphQuotient hf).mp le_rfl).1

theorem map_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    Map f (graphKernel f a b) b :=
  ((graphKernel_le hf).mp le_rfl).2

theorem map_from_graphQuotient (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} :
    Map g (graphQuotient f a b) c ↔ Map (fun i p => g i (f i p)) a c ∧ Map g b c := by
  refine ⟨fun h => ⟨h.comp (map_graphQuotient hf ..), h.mono_left (graphQuotient_le hf ..)⟩, ?_⟩
  rintro ⟨h, k⟩
  rw [graphQuotient, map_gradeQuotient Tile.refl, map_from_relabel hf.mix]
  exact (h.row k).of_near
    ((k.quasi.map_add (fun i (p : X i × Y i) => f i p.1) (fun _ p => p.2)).symm)

theorem map_to_graphKernel (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} :
    Map g c (graphKernel f a b) ↔ Map g c a ∧ Map (fun i p => f i (g i p)) c b := by
  rw [graphKernel, map_gradeKernel Tile.refl, map_to_relabel hf.mix]
  simp only [Equiv.refl_symm, Equiv.refl_apply, mixQuot_symm_apply, add_zero,
    map_to_pack, map_neg_iff]

theorem defect_from_graphQuotient (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g (graphQuotient f a b) c = defect (fun i p => g i (f i p.1) + g i p.2) (pack a b) c := by
  rw [graphQuotient, defect_gradeQuotient Tile.refl hg]
  simp only [Equiv.refl_apply]
  rw [defect_from_relabel hf.mix (hg.comp .fst)]
  simp only [mixQuot_apply]
  exact defect_near (hg.map_add _ _) _ _

theorem graphQuotient_neg (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    graphQuotient (fun i p => -f i p) a b = graphQuotient f a b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_graphQuotient hf.neg, le_graphQuotient hf, map_neg_iff]

theorem graphKernel_neg (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    graphKernel (fun i p => -f i p) a b = graphKernel f a b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [graphKernel_le hf.neg, graphKernel_le hf, map_neg_iff]

theorem defect_to_graphKernel (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g c (graphKernel f a b) = defect (fun i p => (g i p, f i (g i p))) c (pack a b) := by
  rw [← graphKernel_neg hf, graphKernel, defect_gradeKernel Tile.refl hg, defect_to_relabel hf.neg.mix]
  simp

theorem defect_from_graphQuotient_le (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g (graphQuotient f a b) c ≤ defect (fun i p => g i (f i p)) a c + defect g b c := by
  rw [defect_from_graphQuotient hf hg]
  exact defect_row (hg.comp hf) hg ..

theorem defect_to_graphKernel_le (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i}
    (hg : B.QuasiAdditive g) (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    defect g c (graphKernel f a b) ≤ defect g c a + defect (fun i p => f i (g i p)) c b := by
  rw [defect_to_graphKernel hf hg]
  exact defect_col hg (hf.comp hg) ..

theorem defect_via_graphQuotient (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f a b = D b (graphQuotient f a b) := by
  apply le_antisymm ((map_graphQuotient hf a b).defect_comp_le .id b)
  simpa only [(map_id_iff'.mpr (le_refl b)).vanishes, add_zero]
    using defect_from_graphQuotient_le hf Scale.QuasiAdditive.id a b b

theorem defect_via_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f a b = D (graphKernel f a b) a := by
  apply le_antisymm ((map_graphKernel hf a b).defect_precomp_le (fun _ p => p) a)
  simpa only [(map_id_iff'.mpr (le_refl a)).vanishes, zero_add]
    using defect_to_graphKernel_le hf Scale.QuasiAdditive.id a b a

theorem length_graphQuotient (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    length (graphQuotient f a b) = length b - defect f a b := by
  rw [defect_via_graphQuotient hf, D_of_le (graphQuotient_le hf a b), sub_sub_cancel]

theorem length_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    length (graphKernel f a b) = length a + defect f a b := by
  rw [defect_via_graphKernel hf, D_of_le (le_graphKernel hf a b), add_sub_cancel]

theorem Map.graphQuotient_eq (h : Map f a b) : graphQuotient f a b = b :=
  le_antisymm (graphQuotient_le h.quasi ..) ((le_graphQuotient h.quasi).mpr ⟨h, le_rfl⟩)

theorem Map.graphKernel_eq (h : Map f a b) : graphKernel f a b = a :=
  le_antisymm ((graphKernel_le h.quasi).mpr ⟨le_rfl, h⟩) (le_graphKernel h.quasi ..)

theorem D_box (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (graphQuotient f a b) (graphQuotient f a' b') + D (graphKernel f a b) (graphKernel f a' b') ≤
      D a a' + D b b' :=
  (D_grade Tile.refl _ _).trans_eq ((D_relabel hf.mix ..).trans (D_pack ..))

theorem D_graphQuotient (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (graphQuotient f a b) (graphQuotient f a' b') ≤ D a a' + D b b' :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_box hf ..)

theorem graphQuotient_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (hb : b ≤ b') :
    graphQuotient f a b ≤ graphQuotient f a' b' :=
  gradeQuotient_mono Tile.refl (relabel_mono hf.mix (pack_mono ha hb))

theorem graphQuotient_shift (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) (s : ℝ) :
    graphQuotient f (shift a s) (shift b s) = shift (graphQuotient f a b) s := by
  rw [graphQuotient, graphQuotient, ← shift_pack, relabel_shift hf.mix, gradeQuotient_shift Tile.refl]

theorem Band.graphQuotient {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (graphQuotient f a b) :=
  ((ha.pack hb).relabel hf.mix).gradeQuotient Tile.refl

theorem D_graphKernel (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    D (graphKernel f a b) (graphKernel f a' b') ≤ D a a' + D b b' :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_box hf ..)

theorem graphKernel_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (hb : b ≤ b') :
    graphKernel f a b ≤ graphKernel f a' b' :=
  gradeKernel_mono Tile.refl (relabel_mono hf.mix (pack_mono ha hb))

theorem graphKernel_shift (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) (s : ℝ) :
    graphKernel f (shift a s) (shift b s) = shift (graphKernel f a b) s := by
  rw [graphKernel, graphKernel, ← shift_pack, relabel_shift hf.mix, gradeKernel_shift Tile.refl]

theorem Band.graphKernel {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (graphKernel f a b) :=
  ((ha.pack hb).relabel hf.mix).gradeKernel Tile.refl

theorem graphQuotient_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (a : LimitState B X) (b : LimitState B Y) :
    graphQuotient f a b = graphQuotient g a b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_graphQuotient hf, le_graphQuotient (h.quasi hf), map_near h]

theorem graphQuotient_inf (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    graphQuotient f (a ⊓ a') (b ⊓ b') = graphQuotient f a b ⊓ graphQuotient f a' b' := by
  rw [graphQuotient, pack_inf, relabel_inf hf.mix, gradeQuotient_inf Tile.refl]; rfl

@[simp] theorem graphQuotient_id (a b : LimitState B X) :
    graphQuotient (fun _ => id) a b = a ⊓ b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_graphQuotient (f := fun _ => id) .id, map_id_iff, le_inf_iff]

theorem graphKernel_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (a : LimitState B X) (b : LimitState B Y) :
    graphKernel f a b = graphKernel g a b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [graphKernel_le hf, graphKernel_le (h.quasi hf), map_near h]

theorem graphKernel_sup (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    graphKernel f (a ⊔ a') (b ⊔ b') = graphKernel f a b ⊔ graphKernel f a' b' := by
  rw [graphKernel, pack_sup, relabel_sup hf.mix, gradeKernel_sup Tile.refl]; rfl

@[simp] theorem graphKernel_id (a b : LimitState B X) :
    graphKernel (fun _ => id) a b = a ⊔ b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [graphKernel_le (f := fun _ => id) .id, map_id_iff, sup_le_iff]

theorem graphQuotient_restrict (hf : B.QuasiAdditive f) (a : LimitState B X) (b b' : LimitState B Y) :
    graphQuotient f a (b ⊓ b') = graphQuotient f a b ⊓ b' := by
  apply eq_of_forall_le_iff
  intro z
  simp only [le_graphQuotient hf, le_inf_iff, and_assoc]

theorem graphKernel_restrict (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b : LimitState B Y) :
    graphKernel f (a ⊔ a') b = graphKernel f a b ⊔ a' := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [graphKernel_le hf, sup_le_iff]
  tauto

variable {g : ∀ i, Z i → W i} {d : LimitState B W}
variable {p : ∀ i, X i → Z i} {q : ∀ i, Y i → W i}

theorem map_graphQuotient_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : Map q b d) :
    Map q (graphQuotient f a b) (graphQuotient g c d) :=
  (map_from_graphQuotient hf).mpr
    ⟨((map_graphQuotient hg c d).comp hp).of_near square.symm, hq.anti_right (graphQuotient_le hg ..)⟩

theorem map_graphKernel_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : Map q b d) :
    Map p (graphKernel f a b) (graphKernel g c d) :=
  (map_to_graphKernel hg).mpr
    ⟨hp.mono_left (le_graphKernel hf ..), (hq.comp (map_graphKernel hf a b)).of_near square⟩

theorem graphQuotient_pack (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) (d : LimitState B W) :
    graphQuotient (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) =
      pack (graphQuotient f a b) (graphQuotient g c d) := by
  symm
  apply eq_of_length_le
  · exact (le_graphQuotient (hf.prod hg)).mpr
      ⟨(map_graphQuotient hf a b).prod (map_graphQuotient hg c d),
        pack_mono (graphQuotient_le hf ..) (graphQuotient_le hg ..)⟩
  · rw [length_graphQuotient (hf.prod hg), length_pack, defect_pack hf hg,
      length_pack, length_graphQuotient hf, length_graphQuotient hg]
    exact le_of_eq (by abel)

theorem graphKernel_pack (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) (d : LimitState B W) :
    graphKernel (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) =
      pack (graphKernel f a b) (graphKernel g c d) := by
  apply eq_of_length_le
  · exact (graphKernel_le (hf.prod hg)).mpr
      ⟨pack_mono (le_graphKernel hf ..) (le_graphKernel hg ..),
        (map_graphKernel hf a b).prod (map_graphKernel hg c d)⟩
  · rw [length_graphKernel (hf.prod hg), length_pack, length_pack, defect_pack hf hg,
      length_graphKernel hf, length_graphKernel hg]
    exact le_of_eq (by abel)

end LimitState

/-! In the additive case both outputs directly grade in the mixed chart. -/

variable {f : ∀ i, X i → Y i}

omit [StateSpace.Facts] [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] in
theorem Tile.mix (hf : ∀ i p r, f i (p + r) = f i p + f i r) :
    Tile (fun i => mixQuot (f i)) := by
  intro i
  have hf0 : f i 0 = 0 := by
    simpa using (hf i 0 0).symm
  exact {
    zero := by simp [hf0]
    add := by simp [hf]; intros; abel
    translate := fun _ _ => rfl }

namespace LimitState

theorem graphQuotient_of_additive (hf : ∀ i p r, f i (p + r) = f i p + f i r)
    (a : LimitState B X) (b : LimitState B Y) :
    graphQuotient f a b = gradeQuotient (fun i => mixQuot (f i)) (pack a b) := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_graphQuotient (.of_additive hf), le_gradeQuotient (Tile.mix hf), ← map_id_iff]
  exact (map_row_iff (f := f) (g := fun _ => id)).symm

theorem graphKernel_of_additive (hf : ∀ i p r, f i (p + r) = f i p + f i r)
    (a : LimitState B X) (b : LimitState B Y) :
    graphKernel f a b = gradeKernel (fun i => mixQuot (f i)) (pack a b) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [graphKernel_le (.of_additive hf), gradeKernel_le (Tile.mix hf)]
  simp only [mixQuot_symm_apply, add_zero, map_to_pack, map_id_iff', map_neg_iff]

end LimitState

namespace StateFamily

omit [∀ i, Alphabet (X i)] in
theorem Equivalent.of_length {x y : StateFamily B X} (h : D x y = 0) (hle : length y ≤ length x) :
    x.Equivalent y :=
  ⟨h, by linarith [D_sub x y, D_nonneg y x]⟩

variable {x : StateFamily B X} {y : StateFamily B Y} {a : LimitState B X} {b : LimitState B Y}

/-- For Q output don't need actual additivity or an extra spectator: can
just grade. -/
theorem Represents.graphQuotient (hx : x.Represents a) (hy : y.Represents b) (hf : B.QuasiAdditive f) :
    (graphQuotient f x y).Represents (LimitState.graphQuotient f a b) := by
  let c := LimitState.graphQuotient f a b
  refine c.represents.of_equivalent (hx.live.bounded.graphQuotient hy.live.bounded f) (Equivalent.symm ?_)
  apply Equivalent.of_length
  · apply le_antisymm _ (D_nonneg ..)
    refine (defect_graphQuotient_out f (fun _ p => p) x y c.rep).trans ?_
    rw [(hx.pack hy).defect_eq c.represents (hf.row .id)]
    exact ((LimitState.map_graphQuotient hf a b).row
      (LimitState.map_of_le (LimitState.graphQuotient_le hf a b))).vanishes.le
  · rw [length_graphQuotient, hy.length_eq, hx.defect_eq hy hf.neg, LimitState.defect_neg,
      ← LimitState.length_graphQuotient hf]
    rfl

end StateFamily

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull
section

/-!
# Pushforward and pullback of limit states
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]

namespace LimitState

/-- Greatest target at most anchor u. -/
def forward (f : ∀ i, X i → Y i) (u : ℝ) (a : LimitState B X) : LimitState B Y :=
  graphQuotient f a (anchor B Y u)

/-- Least source at least anchor l. -/
def back (f : ∀ i, X i → Y i) (l : ℝ) (b : LimitState B Y) : LimitState B X :=
  graphKernel f (anchor B X l) b

theorem forward_def (f : ∀ i, X i → Y i) (u : ℝ) (a : LimitState B X) :
    forward f u a = graphQuotient f a (anchor B Y u) := by rfl

theorem back_def (f : ∀ i, X i → Y i) (l : ℝ) (b : LimitState B Y) :
    back f l b = graphKernel f (anchor B X l) b := by rfl

variable {a a' : LimitState B X} {b b' : LimitState B Y} {c : LimitState B Z}
variable {l u : ℝ} {f : ∀ i, X i → Y i}

theorem le_forward (hf : B.QuasiAdditive f) :
    b ≤ forward f u a ↔ Map f a b ∧ b ≤ anchor B Y u :=
  le_graphQuotient hf

theorem back_le (hf : B.QuasiAdditive f) :
    back f l b ≤ a ↔ anchor B X l ≤ a ∧ Map f a b :=
  graphKernel_le hf

theorem map_forward (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    Map f a (forward f u a) :=
  map_graphQuotient hf ..

theorem map_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    Map f (back f l b) b :=
  map_graphKernel hf ..

theorem forward_le (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    forward f u a ≤ anchor B Y u :=
  graphQuotient_le hf ..

theorem le_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    anchor B X l ≤ back f l b :=
  le_graphKernel hf ..

theorem Map.le_forward (h : Map f a b) (hb : b ≤ anchor B Y u) :
    b ≤ forward f u a :=
  (LimitState.le_forward h.quasi).mpr ⟨h, hb⟩

theorem Map.back_le (h : Map f a b) (ha : anchor B X l ≤ a) :
    back f l b ≤ a :=
  (LimitState.back_le h.quasi).mpr ⟨ha, h⟩

theorem map_from_forward (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} :
    Map g (forward f u a) c ↔
      Map (fun i p => g i (f i p)) a c ∧ Map g (anchor B Y u) c :=
  map_from_graphQuotient hf

theorem map_to_back (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} :
    Map g c (back f l b) ↔
      Map g c (anchor B X l) ∧ Map (fun i p => f i (g i p)) c b :=
  map_to_graphKernel hf

theorem Band.forward (ha : Band l u a) (hf : B.QuasiAdditive f) :
    Band l u (forward f u a) :=
  ha.graphQuotient (band_anchor B Y ha.ordered le_rfl) hf

theorem Band.back (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (back f l b) :=
  (band_anchor B X le_rfl hb.ordered).graphKernel hb hf

theorem forward_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (u : ℝ) :
    forward f u a ≤ forward f u a' :=
  graphQuotient_mono hf ha le_rfl

theorem back_mono (hf : B.QuasiAdditive f) (hb : b ≤ b') (l : ℝ) :
    back f l b ≤ back f l b' :=
  graphKernel_mono hf le_rfl hb

theorem D_forward (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    D (forward f u a) (forward f u a') ≤ D a a' :=
  (D_graphQuotient hf ..).trans_eq (by rw [D_self, add_zero])

theorem D_back (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    D (back f l b) (back f l b') ≤ D b b' :=
  (D_graphKernel hf ..).trans_eq (by rw [D_self, zero_add])

end LimitState

theorem StateFamily.Represents.forward {x : StateFamily B X} {a : LimitState B X} {f : ∀ i, X i → Y i}
    (hx : x.Represents a) (hf : B.QuasiAdditive f) (u : ℝ) :
    (forward f u x).Represents (LimitState.forward f u a) :=
  hx.graphQuotient (represents_anchor B Y u) hf

end OAI.NumberTheory.Transcendence.Schanuel.Growth
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
section

/-!
# Digital registers: operations
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace Register

variable [StateSpace.Facts]

variable {B : ScaledFamily ι} {n : ι → ℕ}

variable [Finite α] [Finite β]

/-- Put two registers side by side. -/
def pair (x : Register B n α) (y : Register B n β) : Register B n (α ⊕ β) :=
  LimitState.relabel (fun _ => (ComplexDigits.binary ..).symm.toEquiv) (x.pack y)

/-- Reindex slots. -/
def reindex (e : α ≃ β) (x : Register B n α) : Register B n β :=
  LimitState.relabel (fun _ => (ComplexDigits.reindex _ e).toEquiv) x

/-- Complex conjugate register. -/
def conj (x : Register B n α) : Register B n α :=
  LimitState.relabel (fun _ => (ComplexDigits.bar ..).toEquiv) x

/-- Wire pushforward for the band [0,1]. -/
def push (g : Matrix β α (UltraGerm B.U ℂ)) (x : Register B n α) : Register B n β :=
  LimitState.back (q n g) 0 x

/-- Wire pullback. -/
def pull (g : Matrix β α (UltraGerm B.U ℂ)) (y : Register B n β) : Register B n α :=
  LimitState.forward (q n g) 1 y

/-- Read off a window of digits, at slot-varying offsets. -/
def strip (s : α → ι → ℕ) (b : ι → ℕ) (x : Register B n α) : Register B b α :=
  LimitState.forward (fun i ↦ ComplexDigits.slice (fun j => s j i) (b i)) 1 x

/-- Cold on the first s low bits, hot on the rest. -/
def step (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] (s : ι → ℕ) : Register B n α :=
  LimitState.forward (fun i ↦ ComplexDigits.place 0 (n i)) 1 (LimitState.anchor B (fun i ↦ ComplexDigits (s i) α) 0)

end Register

namespace DigitScale

variable (M : DigitScale ι)

/-- A radius of O(k) bits. -/
def Slack (d : ι → ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in M.U, d i ≤ c * M.k i

/-- A radius of o(N) bits. -/
def Fringe (d : ι → ℕ) : Prop := ∀ c : ℝ, ∀ᶠ i in M.U, c * d i ≤ M.N i

def half (i : ι) : ℕ := M.N i / 2

end DigitScale

namespace FullRegister

open Register
variable [StateSpace.Facts]

/-- The central thermometer step. -/
def marker (M : DigitScale ι) (α : Type) [Finite α] : FullRegister M α :=
  step M.toScaledFamily M.width α M.N

variable {M : DigitScale ι} [Finite α]

/-- Between two step bounds. -/
def Boxed (d : ι → ℕ) (x : FullRegister M α) : Prop :=
  step M.toScaledFamily M.width α (M.N + d) ≤ x ∧
  x ≤ step M.toScaledFamily M.width α (M.N - d)

/-- Localized to an interval of O(k) bits about the center. -/
def Tight (x : FullRegister M α) : Prop := ∃ d, M.Slack d ∧ Boxed d x

/-- Localized to an interval of o(N) bits about the center. -/
def Padded (x : FullRegister M α) : Prop := ∃ d, M.Fringe d ∧ Boxed d x

/-- Wide GL action on padded plates. -/
def turn [Finite β] (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) : FullRegister M β :=
  push g x ⊔ step M.toScaledFamily M.width β (M.N + M.half)

end FullRegister

/-! ### Growth-bounded GL convenience -/

section

variable {F : Type*} [SeminormedRing F]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

namespace MovingFlags.LogScale

variable {u : Ultrafilter ι}

/-- Mutually inverse, bounds both ways. -/
structure TwoWay (r : LogScale u) (q : Regime)
    (g : Matrix β α (UltraGerm u F)) (h : Matrix α β (UltraGerm u F)) : Prop extends InversePair g h where
  fwd : r.All q g
  bwd : r.All q h

variable {r : LogScale u} {q : Regime}
variable {g : Matrix β α (UltraGerm u F)} {h : Matrix α β (UltraGerm u F)}

lemma TwoWay.symm (e : r.TwoWay q g h) : r.TwoWay q h g :=
  ⟨e.toInversePair.symm, e.bwd, e.fwd⟩

lemma TwoWay.mul {g' : Matrix α γ (UltraGerm u F)} {h' : Matrix γ α (UltraGerm u F)}
    (e : r.TwoWay q g h) (e' : r.TwoWay q g' h') : r.TwoWay q (g * g') (h' * h) :=
  ⟨e.toInversePair.mul e'.toInversePair, e.fwd.mul e'.fwd, e'.bwd.mul e.bwd⟩

lemma TwoWay.sub_one : r.TwoWay .sub (1 : Matrix α α (UltraGerm u F)) 1 :=
  ⟨.one, .sub_one, .sub_one⟩

lemma TwoWay.toMild (e : r.TwoWay q g h) : r.TwoWay .mild g h :=
  ⟨e.toInversePair, e.fwd.toMild, e.bwd.toMild⟩

lemma TwoWay.constGerm {g : Matrix β α F} {h : Matrix α β F} (e : InversePair g h) :
    r.TwoWay .sub (g.map (constGerm u)) (h.map (constGerm u)) :=
  ⟨e.map _, .constGerm _, .constGerm _⟩

end MovingFlags.LogScale

namespace DigitScale

variable (M : DigitScale ι)
variable (g : Matrix β α (UltraGerm M.U F)) (h : Matrix α β (UltraGerm M.U F))

abbrev SmallGL := M.K.log.TwoWay .sub g h

abbrev SlimGL := M.K.TwoWay .mild g h

abbrev WideGL := M.abyss.TwoWay .sub g h

variable {M g h}

lemma SmallGL.slim (e : M.SmallGL g h) : M.SlimGL g h :=
  ⟨e.toInversePair, Small.slim e.fwd, Small.slim e.bwd⟩

lemma SlimGL.wide (e : M.SlimGL g h) : M.WideGL g h :=
  ⟨e.toInversePair, Slim.wide e.fwd, Slim.wide e.bwd⟩

lemma SmallGL.wide (e : M.SmallGL g h) : M.WideGL g h := e.slim.wide

end DigitScale

end

/-! ### Complex conjugation -/

namespace Register

open Growth.LimitState

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} [Finite α]

lemma map_conj (x : Register B n α) :
    Map (fun _ a => ComplexDigits.bar _ _ a) x (conj x) :=
  map_relabel (.addEquiv _) _

@[simp] lemma conj_conj (x : Register B n α) : conj (conj x) = x :=
  relabel_symm_cancel (.addEquiv (fun _ => ComplexDigits.bar _ _)) x

@[simp] lemma conj_le_conj {x y : Register B n α} : conj x ≤ conj y ↔ x ≤ y :=
  relabel_le_relabel (.addEquiv _)

lemma conj_mono {x y : Register B n α} (h : x ≤ y) : conj x ≤ conj y :=
  conj_le_conj.mpr h

@[simp] lemma length_conj (x : Register B n α) : (conj x).length = x.length :=
  length_relabel (.addEquiv _) _

@[simp] lemma D_conj (x y : Register B n α) : D (conj x) (conj y) = D x y :=
  D_relabel (.addEquiv _) _ _

@[simp] lemma conj_anchor (t : ℝ) :
    conj (anchor B (fun i => ComplexDigits (n i) α) t) = anchor B _ t :=
  relabel_anchor (.addEquiv _) _

lemma band_conj {x : Register B n α} {l u} (h : Band l u x) : Band l u (conj x) :=
  h.relabel (.addEquiv _)

lemma conj_le_iff {x y : Register B n α} : conj x ≤ y ↔ x ≤ conj y := by
  rw [← conj_le_conj, conj_conj]

@[simp] lemma conj_inj {x y : Register B n α} : conj x = conj y ↔ x = y :=
  Function.Involutive.injective conj_conj |>.eq_iff

lemma conj_inf (x y : Register B n α) : conj (x ⊓ y) = conj x ⊓ conj y :=
  relabel_inf (.addEquiv _) _ _

lemma conj_sup (x y : Register B n α) : conj (x ⊔ y) = conj x ⊔ conj y :=
  relabel_sup (.addEquiv _) _ _

lemma conj_shift (x : Register B n α) (t : ℝ) : conj (x.shift t) = (conj x).shift t :=
  relabel_shift (.addEquiv _) _ _

lemma conj_geo (x y : Register B n α) (t) : conj (x.geo y t) = geo (conj x) (conj y) t :=
  relabel_geo (.addEquiv _) _ _ _

lemma represents_conj {x : StateFamily B (fun i => ComplexDigits (n i) α)} {a : Register B n α}
    (h : x.Represents a) : (x.run (fun _ => (ComplexDigits.bar _ _).toEquiv)).Represents (conj a) :=
  h.run _

end Register

/-! ### Bit radius arithmetic -/

namespace DigitScale

variable (M : DigitScale ι)

lemma half_le (i) : M.half i ≤ M.N i := Nat.div_le_self ..

lemma slack_zero : M.Slack 0 :=
  ⟨1, one_pos, .of_forall fun i => by simpa using (M.k_pos i).le⟩

variable {M} {d e : ι → ℕ}

lemma Slack.mono (h : M.Slack d) (he : ∀ᶠ i in M.U, e i ≤ d i) : M.Slack e := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc, ?_⟩
  filter_upwards [he, h] with i he hd
  exact (Nat.cast_le.mpr he).trans hd

lemma Slack.add (h : M.Slack d) (g : M.Slack e) : M.Slack (d+e) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨c+b, add_pos hc hb, ?_⟩
  filter_upwards [h,g] with i hd he
  rw [Pi.add_apply, Nat.cast_add, add_mul]
  exact add_le_add hd he

lemma Slack.fringe (h : M.Slack d) : M.Fringe d := by
  obtain ⟨c,hc,h⟩ := h
  intro b
  filter_upwards [h, M.deep (|b| * c)] with i hd hN
  rw [mul_assoc] at hN
  exact (mul_le_mul (le_abs_self b) hd (by positivity) (abs_nonneg _)).trans hN

lemma fringe_zero (M : DigitScale ι) : M.Fringe 0 := M.slack_zero.fringe

lemma Fringe.mono (h : M.Fringe d) (he : ∀ᶠ i in M.U, e i ≤ d i) : M.Fringe e := by
  intro c
  filter_upwards [he, h |c|] with i he hd
  exact (mul_le_mul (le_abs_self c) (Nat.cast_le.mpr he) (by positivity) (abs_nonneg _)).trans hd

lemma Fringe.add (h : M.Fringe d) (g : M.Fringe e) : M.Fringe (d+e) := by
  intro c
  filter_upwards [h (2*c), g (2*c)] with i hd he
  rw [Pi.add_apply, Nat.cast_add]
  linarith

lemma Fringe.le_half (h : M.Fringe d) : ∀ᶠ i in M.U, d i ≤ M.half i := by
  filter_upwards [h 2] with i hi
  rw [half, Nat.le_div_iff_mul_le (by decide), mul_comm]
  exact_mod_cast hi

lemma Fringe.le_N (h : M.Fringe d) : ∀ᶠ i in M.U, d i ≤ M.N i :=
  h.le_half.mono fun _ hi => hi.trans (M.half_le _)

lemma slack_ceil (M : DigitScale ι) {c : ℝ} (hc : 0 ≤ c) :
    M.Slack (fun i => ⌈c * M.k i⌉₊) := by
  refine ⟨c+1, by positivity, .of_forall fun i => ?_⟩
  refine (Nat.ceil_lt_add_one (mul_nonneg hc (M.k_pos i).le)).le.trans ?_
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (le_trans (by norm_num) (M.two_le i))

end DigitScale

lemma FullRegister.Tight.padded [StateSpace.Facts] {M : DigitScale ι} [Finite α] {x : FullRegister M α}
    (hx : x.Tight) : x.Padded :=
  let ⟨d,hd,h⟩ := hx
  ⟨d,hd.fringe,h⟩

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Defs
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open MovingFlags Growth Register Metric
open scoped Alphabet

variable {ι α : Type}

def rise {R : Type*} [One R] [Zero R] (z : R) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R :=
  Matrix.fromBlocks 1 (Matrix.of fun _ _ => z) 0 1

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}

/-- The graph of an edge, as a function of the slope. -/
def graph (x y : Register B n Unit) (z : UltraGerm B.U ℂ) : Register B n (Unit ⊕ Unit) :=
  push (rise z) (pair x y)

/-- How much of an edge is active for a scalar. -/
def active (x y : Register B n Unit) (z : UltraGerm B.U ℂ) : RealGerm B.U :=
  LimitState.D (push (z • (1 : Matrix Unit Unit (UltraGerm B.U ℂ))) y) x

/-- Positive: the graph takes holomorphic slopes to discs. -/
def Pos (x y : Register B n Unit) : Prop :=
  ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
    (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
    Disc (fun z => graph x y (seqGerm B.U fun i => f i (z i)))

/-- Negative: the graph takes antiholomorphic slopes to discs. -/
def Minus (x y : Register B n Unit) : Prop :=
  ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
    (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
    Disc (fun z => graph x y (seqGerm B.U fun i => star (f i (z i))))

def cut (M : DigitScale ι) (c : ℝ) (i : ι) : ℕ :=
  min (M.width i) (M.N i + ⌈c * M.r i⌉₊)

/-- Edge resolved: the length of the edge detected after throwing away
the tail of the scalar register beyond a finite number of widths r. -/
def Resolved {M : DigitScale ι} [Finite α] (x y : FullRegister M α) : Prop :=
  ∃ c : ℝ, LimitState.D (lowBits (cut M c) y) (lowBits (cut M c) x) = LimitState.D y x

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Basic
section

/-! Elementary lemmas on resolution and rise matrices. -/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open OAI.Analysis.MatrixNorm

open Filter MovingFlags Growth Register
open scoped Alphabet

variable {ι α : Type}

section

variable (M : DigitScale ι)

theorem cut_le (c) : cut M c ≤ M.width := fun _ => min_le_left ..

theorem N_le_cut (c) : M.N ≤ cut M c :=
  fun _ => le_min (Nat.le_add_right ..) (Nat.le_add_right ..)

theorem cut_mono : Monotone (cut M) := by
  intro c d h i
  have := (M.r_pos i).le
  unfold cut
  gcongr

theorem cut_eventually (c) : ∀ᶠ i in M.U, cut M c i = M.N i + ⌈c * M.r i⌉₊ := by
  filter_upwards [M.deep_log c] with i hi
  exact min_eq_right (Nat.add_le_add_left (Nat.ceil_le.mpr hi) _)

end

section
open LimitState
variable [StateSpace.Facts] [Finite α] {M : DigitScale ι} {x y z : FullRegister M α}

theorem Resolved.refl (x : FullRegister M α) : Resolved x x := ⟨0, by simp⟩

theorem Resolved.eventually (h : Resolved x y) :
    ∀ᶠ c : ℝ in atTop, D (lowBits (cut M c) y) (lowBits (cut M c) x) = D y x := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [eventually_ge_atTop c] with d hd
  exact le_antisymm (D_lowBits (cut_le M _) ..) (hc.symm.trans_le
    (D_lowBits_mono (cut_le M _) (cut_le M _) (.of_forall (cut_mono M hd)) y x))

theorem low_high_iff {B : ScaledFamily ι} {a b n : ι → ℕ} (e : n = a + b)
    {x y : Register B n α} (hxy : x ≤ y) :
    D (lowBits a y) (lowBits a x) = D y x ↔ highBits b x = highBits b y := by
  rw [D_of_le (lowBits_mono (by rw [e]; exact le_self_add) hxy), D_of_le hxy,
    ← length_bits e y, ← length_bits e x]
  constructor
  · intro h
    exact eq_of_length_le (highBits_mono (by rw [e]; exact le_add_self) hxy) (by linarith)
  · intro h
    rw [h, add_sub_add_right_eq_sub]

theorem resolved_iff_high (hxy : x ≤ y) : Resolved x y ↔
    ∀ᶠ c : ℝ in atTop,
      highBits (M.width - cut M c) x = highBits (M.width - cut M c) y := by
  simp only [← low_high_iff (eq_add_sub_bits (cut_le M _)) hxy]
  exact ⟨fun h => h.eventually, Eventually.exists⟩

theorem Resolved.trans (h : Resolved x y) (h' : Resolved y z) (hxy : x ≤ y) (hyz : y ≤ z) :
    Resolved x z := by
  rw [resolved_iff_high hxy] at h
  rw [resolved_iff_high hyz] at h'
  rw [resolved_iff_high (hxy.trans hyz)]
  filter_upwards [h, h'] with _ using Eq.trans

theorem Resolved.sub {w : FullRegister M α} (h : Resolved w z)
    (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    Resolved x y := by
  rw [resolved_iff_high (hwx.trans (hxy.trans hyz))] at h
  rw [resolved_iff_high hxy]
  filter_upwards [h] with c hh
  have hm : M.width - cut M c ≤ M.width := fun _ => Nat.sub_le ..
  exact le_antisymm (highBits_mono hm hxy)
    ((highBits_mono hm hyz).trans (hh.ge.trans (highBits_mono hm hwx)))

end

section

variable {R : Type*}

@[simp] theorem rise_zero [One R] [Zero R] : rise (0 : R) = 1 :=
  Matrix.fromBlocks_one

@[simp] theorem rise_mul [Semiring R] (z w : R) :
    rise z * rise w = rise (z+w) := by
  simp only [rise, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add]
  rw [add_comm]
  rfl

theorem inversePair_rise [Ring R] (z : R) : InversePair (rise z) (rise (-z)) :=
  InversePair.upper _

theorem flicker_rise [One R] [Zero R] (u : Ultrafilter ι) (z : ι → R) :
    matrixGerm u (fun i => rise (z i)) = rise (seqGerm u z) := by
  ext (a|a) (b|b) <;> cases a <;> cases b <;> rfl

theorem map_rise [Semiring R] {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (z : R) : (rise z).map f = rise (f z) := by
  ext (a|a) (b|b) <;> simp [rise]

theorem rise_fromBlocks [Semiring R] (z : R) :
    rise z = Matrix.fromBlocks 1 (z • (1 : Matrix Unit Unit R)) 0 1 := by
  ext (a|a) (b|b) <;> simp [rise]

variable {M : DigitScale ι} [SeminormedRing R] {z : UltraGerm M.U R}

theorem small_rise (h : M.K.log.Sub z) : M.Small (rise z) := by
  rintro (_|_) (_|_)
  · exact M.K.log.sub_one
  · exact h
  · exact M.K.log.good_zero
  · exact M.K.log.sub_one

theorem gl_rise (h : M.K.log.Sub z) : M.SmallGL (rise z) (rise (-z)) :=
  ⟨inversePair_rise z, small_rise h, small_rise h.neg⟩

end

theorem continuous_rise : Continuous (rise (R := ℂ)) := by
  apply continuous_matrix
  rintro (a|a) (b|b) <;> simp [rise] <;> fun_prop

theorem small_slope (M : DigitScale ι) {f : ι → ℂ → ℂ}
    (h : ∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) (z : ι → ClosedUnitDisc) :
    M.K.log.Sub (seqGerm M.U fun i => f i (z i)) := by
  obtain ⟨C,h⟩ := h
  exact M.K.log.sub_of_bounded C (.of_forall fun i =>
    h i _ (by simpa only [Metric.mem_closedBall, dist_zero_right] using (z i).property))

theorem small_star_slope (M : DigitScale ι) {f : ι → ℂ → ℂ}
    (h : ∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) (z : ι → ClosedUnitDisc) :
    M.K.log.Sub (seqGerm M.U fun i => star (f i (z i))) :=
  small_slope M (f := fun i w => star (f i w)) (by simpa) z

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end
end
