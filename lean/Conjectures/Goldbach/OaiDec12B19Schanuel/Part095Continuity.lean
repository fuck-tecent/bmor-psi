import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part059Readout
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part060FourthMoment
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part090System

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

section
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

-- OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Transvection
section

/-!
# Generation by transvections near the identity

Finite-dimensional, filters version. Straight row reduction. To set a
pivot to one, write the error as the square of a small number.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace ComplexGL

open Matrix Filter
open scoped Topology

variable {ι : Type*} {Q : Type} [Fintype Q] [DecidableEq Q]

structure TendsToId (l : Filter ι) (g : ι → ComplexGL Q) : Prop where
  entry (a b : Q) : Tendsto (fun i => (g i).val a b) l (𝓝 ((1 : Matrix Q Q ℂ) a b))
  det : ∀ᶠ i in l, (g i).val.det = 1

structure LocalGroup (l : Filter ι) (P : (ι → ComplexGL Q) → Prop) : Prop where
  one : P 1
  mul : ∀ {g h}, P g → P h → P (g * h)
  congr : ∀ {g h}, P g → g =ᶠ[l] h → P h
  add {a b : Q} (ne : a ≠ b) {f : ι → ℂ} (hf : Tendsto f l (𝓝 0)) :
    P (fun i => additive ne (f i))

variable {l : Filter ι} {P : (ι → ComplexGL Q) → Prop} {S : Finset Q}

private structure Fixed (l : Filter ι) (S : Finset Q) (g : ι → ComplexGL Q) : Prop extends TendsToId l g where
  eq : ∀ᶠ i in l, ∀ b ∉ S, ∀ a, (g i).val a b = (1 : Matrix Q Q ℂ) a b

private lemma Fixed.op {g : ι → ComplexGL Q} (hg : Fixed l S g) {a b : Q} (ne : a ≠ b)
    (hb : b ∈ S) {f : ι → ℂ} (hf : Tendsto f l (𝓝 0)) :
    Fixed l S (fun i => additive ne (f i) * g i) where
  entry c d := by
    by_cases e : c = a
    · subst c
      simpa [transvection_mul_apply_same] using (hg.entry a d).add (hf.mul (hg.entry b d))
    · simpa [transvection_mul_apply_of_ne _ _ _ _ e] using hg.entry c d
  det := by simpa [det_mul, det_transvection_of_ne _ _ ne] using hg.det
  eq := by
    filter_upwards [hg.eq] with i hi
    intro d hd c
    rw [Units.val_mul, additive_val]
    by_cases e : c = a
    · subst c
      rw [transvection_mul_apply_same, hi d hd, hi d hd,
        Matrix.one_apply_ne (show b ≠ d from ne_of_mem_of_not_mem hb hd), mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, hi d hd]

private lemma reduce (gp : LocalGroup l P) {g : ι → ComplexGL Q} {a b : Q} (ne : a ≠ b)
    {f : ι → ℂ} (hf : Tendsto f l (𝓝 0))
    (h : P (fun i => additive ne (f i) * g i)) : P g :=
  gp.congr (gp.mul (gp.add ne (f := fun i => -f i) (by simpa using hf.neg)) h)
    (.of_forall fun _ => by rw [Pi.mul_apply, additive_neg, inv_mul_cancel_left])

private lemma sweep (gp : LocalGroup l P) (b : Q)
    (ih : ∀ g, Fixed l S g → P g)
    (r : Finset Q) (hr : b ∉ r) {g : ι → ComplexGL Q} (hg : Fixed l (insert b S) g)
    (hs : ∀ᶠ i in l, ∀ a ∉ r, (g i).val a b = (1 : Matrix Q Q ℂ) a b) :
    P g := by
  induction r using Finset.induction_on generalizing g with
  | empty =>
    refine ih g ⟨hg.toTendsToId, ?_⟩
    filter_upwards [hg.eq, hs] with i h h'
    rintro c hc a
    by_cases e : c = b
    · subst c; exact h' a (by simp)
    · exact h c (by simp [e,hc]) a
  | @insert a r h ihr =>
    have ne : a ≠ b := ne_of_mem_of_not_mem (Finset.mem_insert_self ..) hr
    have hf : Tendsto (fun i => -(g i).val a b) l (𝓝 0) := by
      simpa [one_apply_ne ne] using (hg.entry a b).neg
    apply reduce gp ne hf
    apply ihr (fun h => hr (Finset.mem_insert_of_mem h))
      (hg.op ne (Finset.mem_insert_self ..) hf)
    filter_upwards [hs] with i hi
    intro c hc
    rw [Units.val_mul, additive_val]
    by_cases e : c = a
    · subst c; simp [transvection_mul_apply_same, hi b hr, one_apply_ne ne]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, hi c (by simp [e,hc])]

private lemma square {f : ι → ℂ} (hf : Tendsto f l (𝓝 0)) :
    ∃ g : ι → ℂ, Tendsto g l (𝓝 0) ∧ ∀ i, g i ^ 2 = f i := by
  let g i := f i ^ (1 / 2 : ℂ)
  have h i : g i ^ 2 = f i := by unfold g; rw [← Complex.cpow_mul_nat]; norm_num
  refine ⟨g, tendsto_zero_iff_norm_tendsto_zero.mpr ?_, h⟩
  simpa only [← h, norm_pow, Real.sqrt_sq (norm_nonneg _), norm_zero, Real.sqrt_zero] using hf.norm.sqrt

private lemma pivot (gp : LocalGroup l P) : ∀ g, Fixed l S g → P g := by
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    apply gp.congr gp.one
    filter_upwards [hg.eq] with i h
    exact (Units.ext (Matrix.ext fun a b => h b (by simp) a)).symm
  | @insert b S hb ih =>
    intro g hg
    have hs {G : ι → ComplexGL Q} (hG : Fixed l (insert b S) G)
        (h : ∀ᶠ i in l, (G i).val b b = 1) : P G := by
      apply sweep gp b ih (Finset.univ.erase b) (by simp) hG
      simpa
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · apply hs hg
      filter_upwards [hg.eq, hg.det] with i he hd
      have e := det_updateCol_sum (1 : Matrix Q Q ℂ) b (fun a => (g i).val a b)
      simp [Matrix.one_apply] at e
      rw [← e, ← hd]
      congr 1
      ext x y
      by_cases h : y = b
      · simp [h]
      · rw [he y (by simp [h])]
        simp [h]
    · have ne := ne_of_mem_of_not_mem ha hb
      have h : Tendsto (fun i => (g i).val b b) l (𝓝 1) := by simpa using hg.entry b b
      obtain ⟨r,hr,e⟩ := square (f := fun i => 1 - (g i).val b b) (by simpa using h.const_sub 1)
      have hscrew : Tendsto (fun i => (r i - (g i).val a b) / (g i).val b b) l (𝓝 0) := by
        simpa [one_apply_ne ne] using! (hr.sub (hg.entry a b)).div h one_ne_zero
      apply reduce gp ne hscrew
      apply reduce gp ne.symm hr
      apply hs ((hg.op ne (Finset.mem_insert_self ..) hscrew).op ne.symm
        (Finset.mem_insert_of_mem ha) hr)
      filter_upwards [h.eventually_ne one_ne_zero] with i hi
      rw [Units.val_mul, additive_val, transvection_mul_apply_same,
        Units.val_mul, additive_val, transvection_mul_apply_same,
        transvection_mul_apply_of_ne _ _ _ _ ne.symm, div_mul_cancel₀ _ hi, add_sub_cancel, ← sq, e]

      simp

lemma LocalGroup.of_tendsToId (gp : LocalGroup l P) {g} (hg : TendsToId l g) : P g :=
  pivot (S := Finset.univ) gp g ⟨hg, by simp⟩

variable {X : Type}

open scoped Classical in
def localize (x : X) : ComplexGL Q →* (X → ComplexGL Q) where
  toFun g a := if a = x then g else 1
  map_one' := by ext; simp
  map_mul' := by intro g h; funext a; by_cases h : a=x <;> simp [h]

@[simp] lemma localize_here (x : X) (g : ComplexGL Q) : localize x g x = g := ite_eq_left rfl

lemma localize_there {a x : X} (ne : a ≠ x) (g : ComplexGL Q) :
    localize x g a = 1 := ite_eq_right ne

lemma family_localGroup [Finite X] (P : (ι → X → ComplexGL Q) → Prop)
    (one : P 1)
    (mul : ∀ {g h}, P g → P h → P (g * h))
    (congr : ∀ {g h}, P g → g =ᶠ[l] h → P h)
    (add : ∀ (x : X) {a b : Q} (ne : a ≠ b) {f : ι → ℂ}, Tendsto f l (𝓝 0) →
      P (fun i => localize x (additive ne (f i))))
    {g : ι → X → ComplexGL Q} (hg : ∀ x, TendsToId l (fun i => g i x)) : P g := by
  classical
  have law (x : X) : LocalGroup l (fun h => P (localize x ∘ h)) := {
    one := by simpa [Function.comp_def] using! one
    mul h k := by simpa [Function.comp_def] using! mul h k
    congr h e := congr h (e.fun_comp _)
    add ne _ hf := add x ne hf }
  let := Fintype.ofFinite X
  have h (s : Finset X) : P (fun i a => if a ∈ s then g i a else 1) := by
    induction s using Finset.induction_on with
    | empty => simpa using! one
    | @insert x s hx ih =>
      convert mul ((law x).of_tendsToId (hg x)) ih using 1
      funext i a
      by_cases e : a = x
      · simp [e,hx]
      · simp [e,localize_there e]
  simpa using h Finset.univ

lemma gentle_of_tendsto {gg : ι → ComplexGL Q} {g : ComplexGL Q}
    (hg : g.val.det = 1) (hd : ∀ᶠ i in l, (gg i).val.det = 1)
    (h : ∀ a b, Tendsto (fun i => (gg i).val a b) l (𝓝 (g.val a b))) :
    TendsToId l (fun i => g⁻¹ * gg i) where
  entry a b := by
    have H : Tendsto (fun i => ((g⁻¹).val * (gg i).val) a b) l
        (𝓝 (((g⁻¹).val * g.val) a b)) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul (h _ _)
    simpa only [← Units.val_mul, inv_mul_cancel] using! H
  det := by
    simpa [det_mul, hg] using hd

open scoped Classical in
lemma soft_test {b : (X → ComplexGL Q) → ℝ} (hb : MatrixAction.Soft b) (x : X)
    {a c : Q} (ne : a ≠ c) :
    Tendsto (fun z => b (localize x (additive ne z))) (𝓝 0) (𝓝 0) := by
  convert hb (fun y => if y=x then 1 else 0) a c ne using 2
  rename_i z
  congr 1
  funext y
  by_cases e : y=x
  · simp [e]
  · simp [localize_there e, e]

lemma soft_action [Finite X] {Y : Type*} [MetricSpace Y] (turn : (X → ComplexGL Q) → Y → Y)
    (one : ∀ y, turn 1 y = y) (mul : ∀ g h y, turn (g*h) y = turn g (turn h y))
    (iso : ∀ g, Isometry (turn g))
    (y : Y) (soft : MatrixAction.Soft (fun g => dist (turn g y) y))
    {gg : ι → X → ComplexGL Q} {g : X → ComplexGL Q}
    (hg : ∀ x, (g x).val.det = 1) (hd : ∀ x, ∀ᶠ i in l, (gg i x).val.det = 1)
    (h : ∀ x a b, Tendsto (fun i => (gg i x).val a b) l (𝓝 ((g x).val a b))) :
    Tendsto (fun i => turn (gg i) y) l (𝓝 (turn g y)) := by
  have h0 : Tendsto (fun i => dist (turn (g⁻¹ * gg i) y) y) l (𝓝 0) := by
    refine family_localGroup (fun f => Tendsto (fun i => dist (turn (f i) y) y) l (𝓝 0))
      ?_ ?_ ?_ ?_ (fun x => gentle_of_tendsto (hg x) (hd x) (h x))
    · simpa [one] using (tendsto_const_nhds (x := (0:ℝ)) (f := l))
    · intro u v hu hv
      have a := hv.add hu
      rw [add_zero] at a
      refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) a
      rw [Pi.mul_apply, mul]
      exact (dist_triangle _ (turn (u i) y) _).trans_eq
        (congrArg (· + _) ((iso _).dist_eq ..))
    · intro _ _ hu e
      exact hu.congr' (e.fun_comp (fun a => dist (turn a y) y))
    · exact fun x _ _ ne _ hf => (soft_test soft x ne).comp hf
  rw [← tendsto_iff_dist_tendsto_zero] at h0
  simpa only [Function.comp_def, ← mul, mul_inv_cancel_left] using
    (iso g).continuous.continuousAt.tendsto.comp h0

end ComplexGL

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Intertwining
section

/-!
# Intertwining products of matrix actions

Pushing gates through the wiring identifications of classically- and
quantum-labelled registers gives the coherence identities for their
displacements.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Pattern

open Presentation Circuit Alphabet ComplexGL

variable {ι : Type} {w : ThermalScale ι}

def Intertwines {X Y : ThermalReg w} (t : (GateSystem.Gate X Y)) (a : (GateSystem.Gate X X)) (b : (GateSystem.Gate Y Y)) : Prop :=
  (GateSystem.seq t b) = (GateSystem.seq a t)

namespace Intertwines

variable {X Y : ThermalReg w} {t : (GateSystem.Gate X Y)} {a : (GateSystem.Gate X X)} {b : (GateSystem.Gate Y Y)}

lemma of_perm {e : ∀ i, X i ≃ Y i} (ht : t = MatrixIso.perm e)
    (h : ∀ i p q, b.mat i (e i p) (e i q) = a.mat i p q) :
    Intertwines t a b := by
  subst t
  apply MatrixIso.ext
  funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, Equiv.mul_pmat, Equiv.pmat_mul]
  ext p q
  simpa using (h i ((e i).symm p) q)

variable {E : ThermalSystem w}

lemma act (h : Intertwines t a b) (x : E X) :
    run b (run t x) = run t (run a x) := by
  rw [← run_seq, h, run_seq]

lemma bill (h : Intertwines t a b) {x : E X} {y : E Y} (hy : y = run t x) :
    dist (run b y) y = dist (run a x) x := by
  rw [hy, h.act, dist_run]

end Intertwines

variable (P : Pattern w) (te : w.temp = w.eps) (E : ThermalSystem w)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

lemma gate_embed (f : X ≃ Y) (g : Y → ComplexGL Q) :
    Intertwines ((GateSystem.par (P.embed f) idG)) (P.gateIso te (g ∘ f)) (P.gateIso te g) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_comp]

lemma gate_wire (f : Q ≃ R) (g : X → ComplexGL Q) :
    Intertwines ((GateSystem.par idG (P.embed f))) (P.gateIso te g)
      (P.gateIso te (fun x => wire f (g x))) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_wire]

lemma gate_outer (X : Type) [Alphabet X] (g : Y → ComplexGL Q) :
    Intertwines ((GateSystem.seq (invG assocG) (GateSystem.par (P.zip X Y) idG)))
      ((GateSystem.par idG (P.gateIso te g))) (P.gateIso te (fun z => g z.2)) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  change (P.gateIso te (fun z : X × Y => g z.2)).mat i
    (P.zipEquiv X Y i (p.1,p.2.1), p.2.2) (P.zipEquiv X Y i (q.1,q.2.1), q.2.2) = _
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_spectator', Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma gate_inner (Y : Type) [Alphabet Y] (g : X → ComplexGL Q) :
    Intertwines ((GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG swapG) (GateSystem.seq (invG assocG) (GateSystem.par (P.zip X Y) idG)))))
      ((GateSystem.par (P.gateIso te g) idG)) (P.gateIso te (fun z => g z.1)) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  change (P.gateIso te (fun z : X × Y => g z.1)).mat i
    (P.zipEquiv X Y i (p.1.1,p.2), p.1.2) (P.zipEquiv X Y i (q.1.1,q.2), q.1.2) = _
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, gateIso_mat, gateMatrix_apply]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_spectator, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

lemma gate_duo (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    Intertwines
      ((GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG (((GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par swapG idG) assocG)))))
        (GateSystem.seq (invG assocG) (GateSystem.par (P.zip X Y) (P.zip Q R))))))
      ((GateSystem.par (P.gateIso te g) (P.gateIso te h)))
      (P.gateIso te (fun z => (g z.1).kronecker (h z.2))) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  change (P.gateIso te (fun z : X × Y => (g z.1).kronecker (h z.2))).mat i
    (P.zipEquiv X Y i (p.1.1,p.2.1), fun j => (p.1.2 j,p.2.2 j)) (P.zipEquiv X Y i (q.1.1,q.2.1), fun j => (q.1.2 j,q.2.2 j)) = _
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, gateIso_mat, gateMatrix_apply, gateMatrix_apply]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_kron, Matrix.kroneckerMap_apply, bleach_spectator, bleach_spectator',
    Finset.prod_mul_distrib, ite_and]
  split_ifs <;> rfl

omit [Fintype Q] in
lemma prod_ident (i : ι) (p q : P.block Q i) :
    ∏ j, (1 : Matrix Q Q ℂ) (p j) (q j) = (1 : Matrix (P.block Q i) _ ℂ) p q := by
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h he he <;> try rfl
  · exact (he (funext fun j => h j (Finset.mem_univ _))).elim
  · exact (h (fun _ _ => congrFun he _)).elim

lemma gate_post (R : Type) [Alphabet R] [Fintype R] [DecidableEq R] (g : X → ComplexGL Q) :
    Intertwines ((GateSystem.seq assocG (GateSystem.par idG (P.zip Q R))))
      ((GateSystem.par (P.gateIso te g) idG)) (P.gateIso te (fun x => (g x).kronecker 1)) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  change (P.gateIso te (fun x => (g x).kronecker (1 : ComplexGL R))).mat i
    (p.1.1, fun j => (p.1.2 j,p.2 j)) (q.1.1, fun j => (q.1.2 j,q.2 j)) = _
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL R)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma gate_pre (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q] (g : X → ComplexGL R) :
    Intertwines ((GateSystem.seq assocG (GateSystem.par idG (((GateSystem.seq swapG (P.zip Q R)))))))
      ((GateSystem.par (P.gateIso te g) idG))
      (P.gateIso te (fun x => (1 : ComplexGL Q).kronecker (g x))) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  change (P.gateIso te (fun x => (1 : ComplexGL Q).kronecker (g x))).mat i
    (p.1.1, fun j => (p.2 j,p.1.2 j)) (q.1.1, fun j => (q.2 j,q.1.2 j)) = _
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    gateIso_mat, MatrixIso.mat_idG, gateMatrix_apply]
  rw [mul_comm]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_kron, Matrix.kroneckerMap_apply, show (fun _ : X => (1 : ComplexGL Q)) = 1 from rfl,
    bleach_one, Finset.prod_mul_distrib, prod_ident]

lemma exists_replug {A B : ThermalReg w} (a : (GateSystem.Gate A A)) (e : ∀ i, B i ≃ A i) :
    ∃ b : (GateSystem.Gate B B), ∀ i p q, b.mat i p q = a.mat i (e i p) (e i q) := by
  use (GateSystem.seq (MatrixIso.perm e) (GateSystem.seq a (MatrixIso.perm (fun i => (e i).symm))))
  intro i p q
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_perm, MatrixIso.mat_perm,
    Equiv.pmat_mul, Equiv.mul_pmat]
  simp

def unbox (Q : Type) [Alphabet Q] (i : ι) :
    P.block Q i ≃ P.screenReg Unit Q i where
  toFun q := ((fun _ => ()), q)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := rfl

def ReelIso (g : ComplexGL Q) (d : (GateSystem.Gate (P.block Q) (P.block Q))) : Prop :=
  ∀ i p q, d.mat i p q = ∏ j, g.val (p j) (q j)

include te in
lemma reelIso_exists (g : ComplexGL Q) (h : g.val.det = 1) : ∃ d, P.ReelIso g d := by
  obtain ⟨d,hd⟩ := exists_replug (P.gateIso te (fun _ : Unit => g)) (P.unbox Q)
  use d
  intro i p q
  rw [hd, gateIso_mat, gateMatrix_apply, ite_eq_left (by rfl)]
  exact Finset.prod_congr rfl fun j _ => by
    rw [bleach_single _ (fun _ => h)]
    rfl

lemma gate_byKey (f : X → Equiv.Perm Q) :
    Intertwines (P.zip X Q) (P.gateIso te (fun x => perm (f x)))
      (P.embed (byKey f)) := by
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [embed, MatrixIso.mat_perm, Equiv.pmat_apply', gateIso_mat, gateMatrix_apply]
  have e : P.zipEquiv X Q i p = P.embedEquiv (byKey f) i (P.zipEquiv X Q i q) ↔
      p.1 = q.1 ∧ ∀ j, p.2 j = f (p.1 j) (q.2 j) := by
    constructor
    · intro h
      have h' : ∀ j, (p.1 j, p.2 j) = (q.1 j, f (q.1 j) (q.2 j)) := congrFun h
      simp only [Prod.mk.injEq] at h'
      exact ⟨funext (fun j => (h' j).1), fun j => (by rw [(h' j).1]; exact (h' j).2)⟩
    · rintro ⟨h₁,h₂⟩
      apply P.block_ext
      intro j
      simp [h₂ j,h₁]
  simp only [bleach_uni (fun x => perm (f x)) (fun x => Uni.perm _),
    perm_apply]
  simp only [Finset.prod_ite_zero, Finset.prod_const_one]
  split_ifs with h h₁ h₂ h₁ h₂ <;> try rfl
  · exact (h₂ (fun j _ => (e.mp h).2 j)).elim
  · exact (h₁ (e.mp h).1).elim
  · exact (h (e.mpr ⟨h₁, fun j => h₂ j (Finset.mem_univ _)⟩)).elim

lemma gate_stereo (X : Type) [Alphabet X] (g : ComplexGL (Q × R)) (h : g.val.det = 1) :
    ∃ d : (GateSystem.Gate (GateSystem.pair (P.block Q) (P.block R)) (GateSystem.pair (P.block Q) (P.block R))),
      (∀ i p q, d.mat i p q = ∏ j, g.val (p.1 j, p.2 j) (q.1 j, q.2 j)) ∧
      Intertwines ((GateSystem.par idG (P.zip Q R))) ((GateSystem.par idG d))
        (P.gateIso te (fun _ : X => g)) := by
  obtain ⟨a,ha⟩ := P.reelIso_exists te g h
  obtain ⟨d,hd⟩ := exists_replug (B := (GateSystem.pair (P.block Q) (P.block R))) a (P.zipEquiv Q R)
  refine ⟨d, fun i p q => (hd i p q).trans (ha ..), ?_⟩
  apply Intertwines.of_perm
  · simp only [zip, embed, MatrixIso.perm_idG, MatrixIso.perm_swapG, MatrixIso.perm_assocG,
      MatrixIso.perm_invG, MatrixIso.perm_seq, MatrixIso.perm_par]
    rfl
  intro i p q
  rw [gateIso_mat, gateMatrix_apply, MatrixIso.mat_par, Matrix.kroneckerMap_apply,
    MatrixIso.mat_idG, hd, ha]
  simp [Equiv.prodCongr, Equiv.prodAssoc, Equiv.prodComm, Prod.map_def, bleach_single (fun _ : X => g) (fun _ => h), Matrix.one_apply]

end Pattern

/-! ## ThermalSystem scale statements, before the ancient limit -/

/-- Packaged inputs. -/
structure MatrixAction.Construction where
  ι : Type
  w : Presentation.ThermalScale ι
  E : ThermalSystem w
  P : Pattern w
  C : ℝ
  B : Broadcast
  A : StateSpace
  te : w.temp = w.eps
  flame : E.TwoTempBound C
  ctrl : E.UnitCtrl
  dial : Presentation.MatrixIso.DiagonalLaw E
  gauge : Disk.Gauge E
  tr : Transmission E P B A

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

abbrev Rack (X Q : Type) [Alphabet X] [Alphabet Q] :=
  D.E ((GateSystem.pair (D.P.block X) (D.P.block Q)))

def gate (g : X → ComplexGL Q) := D.P.gateIso D.te g

def amp := √(Real.log D.P.k)
lemma amp_pos : 0 < D.amp := Real.sqrt_pos_of_pos D.P.log_pos
lemma amp_sq : D.amp ^ 2 = Real.log D.P.k := Real.sq_sqrt D.P.log_pos.le

def imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) : D.Rack X Q :=
  (Wiring.pack x (D.P.ghz D.E Q t t))

def invoice (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) : ℝ :=
  dist (run (D.gate g) (D.imageOf Q x t)) (D.imageOf Q x t) * D.amp

lemma invoice_embed (f : X ≃ Y) (x : D.E (D.P.block X)) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run (D.P.embed f) x) t g = D.invoice x t (g ∘ f) := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_embed D.te f g).bill (by rw [imageOf, imageOf, run_par, run_id])

lemma invoice_wire (f : Q ≃ R) (x : D.E (D.P.block X)) (t : ℝ) (g : X → ComplexGL Q) :
    D.invoice x t (fun p => wire f (g p)) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  exact (D.P.gate_wire D.te f g).bill (by
    rw [imageOf, imageOf, run_par, run_id, D.P.run_embed_ghz _ _ le_rfl])

lemma invoice_spectator (x : D.E (D.P.block X)) (y : D.E (D.P.block Y)) (t : ℝ)
    (g : X → ComplexGL Q) :
    D.invoice (run (D.P.zip X Y) ((Wiring.pack x y))) t (fun p => g p.1) = D.invoice x t g := by
  apply congrArg (· * D.amp)
  unfold gate
  rw [(D.P.gate_inner D.te Y g).bill (x := (Wiring.pack (D.imageOf Q x t) y)), run_par, run_id,
    dist_pack_right]
  unfold imageOf
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_seq, run_inv_assoc,
    run_par, run_id]

lemma invoice_duo (x : D.E (D.P.block X)) (y : D.E (D.P.block Y)) (t : ℝ)
    (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    D.invoice (run (D.P.zip X Y) ((Wiring.pack x y))) t (fun p => (g p.1).kronecker (h p.2)) ^ 2 =
      D.invoice x t g ^ 2 + D.invoice y t h ^ 2 := by
  simp only [invoice,gate,mul_pow]
  rw [(D.P.gate_duo D.te g h).bill (x := (Wiring.pack (D.imageOf Q x t) (D.imageOf R y t))), run_par,
    sq_pack, add_mul]
  unfold imageOf
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_seq, run_seq, run_inv_assoc, run_seq,
    run_par, run_id, run_swap, run_assoc, run_inv_assoc, run_par,
    D.P.ghz_prod D.E Q R le_rfl]

private lemma frame_comm {R : Type*} [GateSystem R] [Coherent R]
    {X Y Z Q : R} (p : (GateSystem.Gate (GateSystem.pair X Y) Z)) (b : (GateSystem.Gate X X)) (c : (GateSystem.Gate (GateSystem.pair Y Q) (GateSystem.pair Y Q)))
    (a : (GateSystem.Gate (GateSystem.pair Z Q) (GateSystem.pair Z Q)))
    (h : (GateSystem.seq (((GateSystem.seq (invG assocG) (GateSystem.par p idG)))) a) = (GateSystem.seq (((GateSystem.par idG c))) (((GateSystem.seq (invG assocG) (GateSystem.par p idG)))))) :
    let t := (GateSystem.par (((GateSystem.seq (invG p) (GateSystem.seq (GateSystem.par b idG) p)))) ((idG : (GateSystem.Gate Q Q))))
    (GateSystem.seq t a) = (GateSystem.seq a t) := by
  intro t
  rw [← inv_seq_self_cancel ((GateSystem.seq (invG assocG) (GateSystem.par p idG))) a, h]
  unfold t
  exact Checks.finished_gate _ _ _ (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Checks.seqcongr rfl
      (Checks.seqcongr (Eq.trans (invG_seq _ _) (Checks.seqcongr (invG_par _ _) rfl)) rfl)) (Checks.sewn _ _ _
      (Checks.sewseq _ _ _ _ _ (Checks.sewpar _ _ _ _ _ _ _ _ rfl (Checks.sewseq _ _ _ _ _ (Eq.symm (seq_id _))
      (Checks.sewseq _ _ _ _ _ (Checks.sewpar _ _ _ _ _ _ _ _ (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc
      _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (Eq.symm (seq_id _)))) (seq_assoc _ _ _) (seq_assoc _ _ _)
      (seq_assoc _ _ _)) (Checks.sewseq _ _ _ _ _ (Checks.sewseq _ _ _ _ _ (Checks.sewpar _ _ _ _ _ _ _ _
      (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _
      _ _)) (Checks.sewseq _ _ _ _ _ (Checks.sewpar _ _ _ _ _ _ _ _ (seq_assoc _ _ _) (seq_assoc _ _ _)
      (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _)) (Checks.sewseq _ _ _ _ _ (seq_assoc _ _ _)
      (Checks.sewpar _ _ _ _ _ _ _ _ (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _)
      (seq_assoc _ _ _)))))) (seq_assoc _ _ _))) (Checks.seqcongr (Checks.seqcongr (Checks.seqcongr
      (Checks.seqcongr (Checks.cancelStep _ _ _ _ _ _ _ rfl (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _
      (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richVac
      tk))) (fun _ => (Eq.trans (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (run_id _)
      (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _) (run_id _))
      (run_assoc _ _ _)))) (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _
      _)) (Checks.ev_par (run_swap _ _) (run_id _)))) (run_assoc _ _ _)) (Eq.symm (Checks.ev_par (run_id _)
      (run_id _)))))))) (seq_assoc _ _ _)) rfl) rfl) rfl) rfl)) (Checks.abraid _ _ _ (Checks.compare _ _ _ _ _ _
      _ _ (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _ (Checks.richPair tk (Checks.richLeaf tk _)
      (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richVac tk))) (fun _ => (Eq.trans (Checks.ev_seq
      (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (run_id _) (Checks.ev_seq (Checks.ev_inv
      (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))
      (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par
      (run_swap _ _) (run_id _)))) (run_right _)) (run_id _)) (Eq.symm (Checks.ev_seq (Checks.ev_par (run_id _)
      (run_id _)) (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (run_id _) (Checks.ev_seq
      (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _
      _)))) (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _))
      (Checks.ev_par (run_swap _ _) (run_id _)))) (run_right _))))))))) (Eq.trans (Checks.compare _ _ _ _ _ _ _
      _ (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _ (Checks.richPair tk (Checks.richPair tk
      (Checks.richLeaf tk _) (Checks.richLeaf tk _)) (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richVac
      tk))) (fun _ => (Eq.trans (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (run_id _)
      (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id _))))
      (Checks.ev_par (Checks.ev_inv (run_assoc _ _ _)) (run_id _))) (run_assoc _ _ _)) (Checks.ev_par (run_id _)
      (run_id _))) (Eq.symm (Checks.ev_seq (Checks.ev_par (run_id _) (run_id _)) (Checks.ev_seq (Checks.ev_seq
      (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _
      _))) (Checks.ev_seq (Checks.ev_par (run_id _) (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_seq
      (Checks.ev_seq (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par
      (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_seq
      (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id _))))))))))))) (Checks.compare _ _
      _ _ _ _ _ _ (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _ (Checks.richPair tk (Checks.richLeaf tk _)
      (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richVac
      tk)))) (fun _ => (Eq.trans (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq
      (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _)))) (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_seq (Checks.ev_inv
      (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id _)))) (Checks.ev_seq (Checks.ev_par (run_id _)
      (run_id _)) (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq
      (Checks.ev_seq (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par
      (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (Checks.ev_par (Checks.ev_inv (run_id _)) (run_id _)))
      (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id _))))
      (Checks.ev_par (Checks.ev_inv (Checks.ev_inv (run_assoc _ _ _))) (run_id _))) (run_assoc _ _ _))
      (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq
      (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))))) (Checks.ev_par (run_id _) (run_id _)))
      (Eq.symm (Checks.ev_seq (Checks.ev_par (run_id _) (Checks.ev_seq (Checks.ev_inv (run_right _))
      (Checks.ev_par (Checks.ev_par (run_id _) (run_right _)) (run_id _)))) (Checks.ev_seq (Checks.ev_inv
      (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _))))))))))
      (Checks.compare _ _ _ _ _ _ _ _ (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _ (Checks.richPair tk
      (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richLeaf tk _)) (Checks.richPair tk (Checks.richLeaf tk
      _) (Checks.richVac tk))) (fun _ => (Eq.trans (Checks.ev_seq (Checks.ev_seq (run_id _) (run_assoc _ _ _))
      (Checks.ev_par (run_id _) (Checks.ev_seq (Checks.ev_inv (run_right _)) (Checks.ev_par (Checks.ev_par
      (run_id _) (run_right _)) (run_id _))))) (Eq.symm (Checks.ev_seq (Checks.ev_par (run_id _) (run_id _))
      (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq
      (Checks.ev_seq (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par
      (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (Checks.ev_par (Checks.ev_inv (run_id _)) (run_id _)))
      (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id _))))
      (Checks.ev_par (Checks.ev_inv (Checks.ev_inv (run_assoc _ _ _))) (run_id _))) (run_assoc _ _ _))
      (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq
      (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (Checks.ev_seq (Checks.ev_par (run_id _)
      (run_id _)) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _)
      (run_id _)) (run_assoc _ _ _)))))))))))) (Eq.symm (Eq.trans (Eq.trans (seq_assoc _ _ _) (Checks.seqcongr
      rfl (inv_seq_self _))) (seq_id _)))))) (Checks.seqcongr rfl (Eq.symm (Checks.swapStep _ _ _ _ _ _ _ _
      (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _ (Checks.richPair tk (Checks.richPair tk
      (Checks.richLeaf tk _) (Checks.richLeaf tk _)) (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richVac
      tk))) (fun _ => (Eq.trans (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (run_id _)
      (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id _))))
      (Checks.ev_par (Checks.ev_inv (run_assoc _ _ _)) (run_id _))) (run_assoc _ _ _)) (Checks.ev_seq
      (Checks.ev_par (run_id _) (run_id _)) (Checks.ev_seq (run_id _) (run_assoc _ _ _)))) (Eq.symm
      (Checks.ev_seq (Checks.ev_par (run_id _) (run_id _)) (Checks.ev_seq (Checks.ev_seq (Checks.ev_inv
      (run_assoc _ _ _)) (Checks.ev_seq (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))
      (Checks.ev_par (run_id _) (run_assoc _ _ _)))))))))) (seq_assoc _ _ _)))))))) (Checks.seqcongr rfl
      (Eq.symm (Eq.trans (Eq.trans (Checks.seqcongr (Checks.seqcongr (Eq.trans (invG_seq _ _) (Checks.seqcongr
      (invG_par _ _) rfl)) rfl) rfl) (Checks.sewn _ _ _ (Checks.sewseq _ _ _ _ _ (Checks.sewseq _ _ _ _ _
      (Checks.sewseq _ _ _ _ _ (Checks.sewpar _ _ _ _ _ _ _ _ rfl (Eq.symm (seq_id _)) (seq_assoc _ _ _)
      (seq_assoc _ _ _) (seq_assoc _ _ _)) (seq_assoc _ _ _)) (Checks.sewseq _ _ _ _ _ (Checks.sewpar _ _ _ _ _
      _ _ _ (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _))
      (Checks.sewseq _ _ _ _ _ (seq_assoc _ _ _) (Checks.sewpar _ _ _ _ _ _ _ _ (seq_assoc _ _ _) (Eq.symm
      (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))))) (Checks.sewpar _ _ _ _ _ _ _ _
      (seq_assoc _ _ _) (Checks.sewseq _ _ _ _ _ (Eq.symm (seq_id _)) (Checks.sewseq _ _ _ _ _ (Checks.sewpar _
      _ _ _ _ _ _ _ (seq_assoc _ _ _) (Eq.symm (seq_id _)) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _
      _)) (Eq.symm (seq_id _)))) (seq_assoc _ _ _) (seq_assoc _ _ _) (seq_assoc _ _ _))) (seq_assoc _ _ _)))
      (Checks.seqcongr (Checks.seqcongr (Checks.seqcongr (Checks.seqcongr (Checks.cancelStep _ _ _ _ _ _ _ rfl
      (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _ (Checks.richPair tk (Checks.richLeaf tk _)
      (Checks.richPair tk (Checks.richLeaf tk _) (Checks.richVac tk))) (fun _ => (Eq.trans (Checks.ev_seq
      (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (run_id _) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _))
      (Checks.ev_seq (Checks.ev_par (run_swap _ _) (run_id _)) (run_assoc _ _ _)))) (Checks.ev_par (run_id _)
      (run_id _))) (Checks.ev_seq (Checks.ev_inv (run_assoc _ _ _)) (Checks.ev_par (run_swap _ _) (run_id _))))
      (run_assoc _ _ _)) (Eq.symm (Checks.ev_par (run_id _) (run_id _)))))))) (seq_assoc _ _ _)) rfl) rfl) rfl)
      rfl))))) (Coherent.ext (fun _ _ tk => (Checks.richRun tk _ _ (Checks.richPair tk (Checks.richLeaf tk _)
      (Checks.richLeaf tk _)) (fun _ => (Eq.trans (Checks.ev_seq (Checks.ev_seq (Checks.ev_seq (Checks.ev_inv
      (run_right _)) (run_assoc _ _ _)) (Checks.ev_par (run_id _) (run_id _))) (Checks.ev_inv (Checks.ev_seq
      (Checks.ev_inv (run_right _)) (run_assoc _ _ _)))) (Eq.symm (run_id _)))))))

lemma invoice_flick (b : (GateSystem.Gate (D.P.block X) (D.P.block X)))
    (x : D.E (D.P.block (X × Y))) (t : ℝ) (g : Y → ComplexGL Q) :
    D.invoice (run ((GateSystem.seq (invG (D.P.zip X Y)) (GateSystem.seq (GateSystem.par b idG) (D.P.zip X Y)))) x) t (fun p => g p.2) =
      D.invoice x t (fun p => g p.2) := by
  apply congrArg (· * D.amp)
  apply Pattern.Intertwines.bill (frame_comm _ b _ _ (D.P.gate_outer D.te X g))
  rw [imageOf, imageOf, run_par, run_id]

lemma wMap_snoc {R : Type*} [GateSystem R] {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]
    [IsometricGates X] [∀ A, WSpace (X A)] [PreservesInterpolation X] {A B : R} (y : X B) :
    WMap (fun x : X A => (Wiring.pack x y)) where
  continuous := (isometry_pack_right _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ y) v h

section Caddy

variable (R : Type) [Alphabet R]

def caddy (x : D.Rack X Q) (t : ℝ) : D.Rack X (Q × R) :=
  run ((GateSystem.seq assocG (GateSystem.par idG (D.P.zip Q R)))) ((Wiring.pack x (D.P.ghz D.E R t t)))

omit [Fintype Q] [DecidableEq Q] in
lemma isometry_caddy (t : ℝ) :
    Isometry (fun x : D.Rack X Q => D.caddy R x t) :=
  (isometry_run _).comp (isometry_pack_right _)

omit [Fintype Q] [DecidableEq Q] in
lemma dist_caddy_sq (x y : D.Rack X Q) (u t : ℝ) :
    (dist (D.caddy R x u) (D.caddy R y t) * D.amp) ^ 2 =
      (dist x y * D.amp) ^ 2 + 2 * (u-t)^2 * width R := by
  rw [caddy,caddy,dist_run,mul_pow,mul_pow,amp_sq,sq_pack,add_mul,
    D.P.dist_ghz_sq D.E R le_rfl le_rfl]
  ring

omit [Fintype Q] [DecidableEq Q] in
lemma wMap_caddy (t : ℝ) :
    WMap (fun x : D.Rack X Q => D.caddy R x t) :=
  (PreservesInterpolation.wMap_run _).comp (wMap_snoc _)

lemma caddy_imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) :
    D.caddy R (D.imageOf Q x t) t = D.imageOf (Q × R) x t := by
  rw [caddy,imageOf,imageOf,run_seq,run_assoc,run_par,run_id,D.P.ghz_prod _ _ _ le_rfl]

variable [Fintype R] [DecidableEq R]

lemma caddy_run (x : D.Rack X Q) (t : ℝ) (g : X → ComplexGL Q) :
    D.caddy R (run (D.gate g) x) t =
      run (D.gate (fun p => (g p).kronecker 1)) (D.caddy R x t) := by
  unfold gate caddy
  rw [(D.P.gate_post D.te R g).act, run_par, run_id]

end Caddy

lemma charge_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : D.E (D.P.block X)) (u t : ℝ) (g : X → ComplexGL R) :
    let b := D.caddy R (D.imageOf Q x u) t
    dist (run (D.gate (fun p => (1 : ComplexGL Q).kronecker (g p))) b) b * D.amp =
      D.invoice x t g := by
  dsimp only [invoice,gate,imageOf,caddy]
  rw [(D.P.gate_pre D.te Q g).bill (x := (Wiring.pack (D.imageOf R x t) (D.P.ghz D.E Q u u))),
    run_par, run_id, dist_pack_right, imageOf]
  rw [imageOf, run_seq, run_assoc, run_par, run_seq, run_assoc, run_par, run_seq, run_swap]

lemma charge_flame
    (x : D.E (D.P.block X))
    {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    let g := additive h (Real.exp (-a * D.P.k))
    let b := D.caddy (Fin 2) (D.imageOf Quart x u) t
    dist (run (D.gate (fun _ => g)) b) b * D.amp ≤ D.C * Real.exp (-a / D.C) := by
  intro h g b
  have hg : g.val.det = 1 := Matrix.det_transvection_of_ne _ _ h _
  obtain ⟨d,hd,hg⟩ := D.P.gate_stereo D.te X g hg
  unfold b caddy imageOf gate
  rw [run_seq, run_assoc, hg.act, dist_run, run_par, run_id, dist_pack_left]
  exact D.flame.bound D.te D.P hu ht ha hp hi d hd

section Origin

lemma phaseInvariant (X Q : Type) [Alphabet X] [Alphabet Q] {s t : ℝ} (h : s ≤ t) :
    MatrixIso.PhaseInvariant (D.imageOf Q (D.P.ghz D.E X s t) t) := by
  intro f hf
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [MatrixIso.mat_phase]
    exact mul_eq_one_comm.mp (MatrixIso.phase_rot _ f hf i)
  · intro i p q h
    rw [MatrixIso.mat_phase]
    exact Matrix.diagonal_apply_ne _ (fun e => h (congrArg Prod.fst e))

lemma gate_uni {s t : ℝ} (h : s ≤ t) {g : X → ComplexGL Q} (hg : ∀ p, Uni (g p)) :
    run (D.gate g) (D.imageOf Q (D.P.ghz D.E X s t) t) =
      D.imageOf Q (D.P.ghz D.E X s t) t := by
  apply D.ctrl (D.P.warm_block X) (D.P.warm_block Q) (D.P.kmul h) le_rfl
  · intro i
    rw [gate,D.P.gateIso_mat]
    exact (D.P.gateMatrix_uni g hg i).1
  · intro i p q h
    rw [gate,D.P.gateIso_mat,D.P.gateMatrix_apply,ite_eq_right h]

lemma run_gate_mul (g h : X → ComplexGL Q) (x : D.Rack X Q) :
    run (D.gate (g*h)) x = run (D.gate g) (run (D.gate h) x) := by
  rw [gate,D.P.gateIso_mul,run_seq,gate,gate]

lemma invoice_wave [Fintype X] {s t : ℝ} (h : s ≤ t) (d : X → Q → ℂ) :
    D.invoice (D.P.ghz D.E X s t) t (fun p => wave (d p)) ^ 2 =
      driftSq D.P.k (fun p q => (d p q).re) := by
  let f p q := (d p q).re
  let u p := wave (fun q => d p q - f p q)
  have hu (p) : Uni (u p) := Uni.wave (by intro q; simp [f])
  have e : (fun p => wave (d p)) = (fun p => wave (fun q => f p q)) * u := by
    funext p
    rw [Pi.mul_apply]
    unfold u
    rw [← wave_add]
    congr 1
    funext q
    simp
  rw [e,invoice,run_gate_mul,D.gate_uni h hu,gate,D.P.gateIso_dial,mul_pow,amp_sq,dist_comm]
  rw [← D.P.drift_eq f]
  congr 1
  exact tendsto_nhds_unique
    (D.dial (D.phaseInvariant X Q h) _ (D.P.gateScore_fourth_bdd D.te f))
    (D.P.gateScore_second D.te f)

private lemma invoice_uv (u a v : X → ComplexGL Q)
    {s t : ℝ} (h : s ≤ t) (hu : ∀ p, Uni (u p)) (hv : ∀ p, Uni (v p)) :
    D.invoice (D.P.ghz D.E X s t) t (u * a * v) = D.invoice (D.P.ghz D.E X s t) t a := by
  unfold invoice
  rw [run_gate_mul, D.gate_uni h hv, run_gate_mul]
  exact congrArg (· * D.amp) ((congrArg (dist (run (D.gate u)
    (run (D.gate a) (D.imageOf Q (D.P.ghz D.E X s t) t)))) (D.gate_uni h hu).symm).trans
    (dist_run (D.gate u) _ _))

lemma invoice_bound (g : X → ComplexGL Q) :
    ∃ C, ∀ {s t : ℝ}, s ≤ t → D.invoice (D.P.ghz D.E X s t) t g ≤ C := by
  let := Fintype.ofFinite X
  let u p := stageLeft (g p)
  let v p := stageRight (g p)
  let f p q := (pitch (g p) q : ℂ)
  let a p := wave (f p)
  refine ⟨√(driftSq D.P.k (fun p q => (f p q).re)), ?_⟩
  intro s t h
  apply Real.le_sqrt_of_sq_le
  have hu (p) : Uni (u p) := uni_stageLeft (g p)
  have hv (p) : Uni (v p) := uni_stageRight (g p)
  have hg : g = u * a * v := funext fun p => svd (g p)
  have heq := (congrArg (D.invoice (D.P.ghz D.E X s t) t) hg).trans
    (D.invoice_uv u a v h hu hv)
  exact le_of_eq ((congrArg (· ^ 2) heq).trans (D.invoice_wave h f))

end Origin

end MatrixAction.Construction
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Ultralimit
section

/-!
# Algebraic properties of the limiting action

Rack is the ThermalSystem-scale state room carrying labels and a ghost.
Lift to the ancient limit to get the rooms for matrix actions, and define
the operations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q]
  {R : Type} [Alphabet R]

open Broadcast.Late

abbrev Room (X Q : Type) [Alphabet X] [Alphabet Q] :=
  D.B.Late ((GateSystem.pair (D.B.old X) (D.B.young Q)))

/-- The rack as a broadcast room (pre-ancient). -/
def project : D.Rack X Q ≃ D.B (X × Q) where
  toFun a := D.tr.early.symm (run (D.P.zip X Q) a)
  invFun b := run (invG (D.P.zip X Q)) (D.tr.early b)
  left_inv a := by dsimp only; rw [Equiv.apply_symm_apply, run_inv]
  right_inv b := by dsimp only; rw [run_inv', Equiv.symm_apply_apply]

lemma dist_project (a b : D.Rack X Q) :
    dist (D.project a) (D.project b) = dist a b * D.amp := by
  change dist (D.tr.early.symm _) (D.tr.early.symm _) = _
  rw [D.tr.toLink.dist_early_symm, dist_run, amp]

lemma wMap_project : WMap (D.project (X := X) (Q := Q)) :=
  D.tr.toLink.wMap_early_symm.comp (PreservesInterpolation.wMap_run _)

lemma wMap_back : WMap (D.project (X := X) (Q := Q)).symm :=
  (PreservesInterpolation.wMap_run _).comp D.tr.wMap_early

lemma early_project (a : D.Rack X Q) :
    D.tr.early (D.project a) = run (D.P.zip X Q) a :=
  Equiv.apply_symm_apply ..

lemma project_imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) :
    D.project (D.imageOf Q x t) = (Wiring.pack (D.tr.early.symm x) (D.B.ghz Q t t)) := by
  apply D.tr.early.injective
  rw [early_project, imageOf, D.tr.early_pack, D.tr.early_ghz Q le_rfl, Equiv.apply_symm_apply]

/-- Render a room point as a sequence of rack points. -/
def Renders (u : ℕ → D.Rack X Q) (a : D.Room X Q) : Prop :=
  Lim (fun n => D.project (u n)) a

lemma renders_via {u : ℕ → D.B (X × Q)} {a : D.Room X Q} (h : Lim u a) :
    D.Renders (fun n => D.project.symm (u n)) a :=
  h.congr (.of_forall fun _ => (D.project.apply_symm_apply _).symm)

lemma renders (a : D.Room X Q) : ∃ u, D.Renders u a :=
  ⟨_, D.renders_via (lim_rep a)⟩

namespace Renders

variable {D} {u v : ℕ → D.Rack X Q} {a b : D.Room X Q}

lemma congr (h : D.Renders u a) (h' : ∀ᶠ n in ((Filter.hyperfilter ℕ : Filter ℕ)), u n = v n) : D.Renders v a :=
  Lim.congr h (h'.mono fun _ => congrArg D.project)

lemma unique (h : D.Renders u a) (h' : D.Renders u b) : a = b :=
  Lim.unique h h'

lemma dst (h : D.Renders u a) (h' : D.Renders v b) :
    Tendsto (fun n => dist (u n) (v n) * D.amp) ((Filter.hyperfilter ℕ : Filter ℕ)) (𝓝 (dist a b)) :=
  (Lim.dist h h').congr (fun _ => D.dist_project ..)

end Renders

def black (X Q : Type) [Alphabet X] [Alphabet Q] (n : ℕ) : D.Rack X Q :=
  D.imageOf Q (D.P.ghz D.E X (-(n : ℝ)) 0) 0

lemma project_black (X Q : Type) [Alphabet X] [Alphabet Q] (n : ℕ) :
    D.project (D.black X Q n) = ((GateSystem.pair (D.B.old X) (D.B.young Q))).base n := by
  rw [black,project_imageOf, ← D.tr.early_ghz X (neg_nonpos.mpr <| Nat.cast_nonneg n),
    Equiv.symm_apply_apply]
  rfl

lemma lift_rack (f : D.Rack X Q → D.Rack Y R) (hi : Isometry f) (hw : WMap f)
    (hb : ∃ C, ∀ n, dist (f (D.black X Q n)) (D.black Y R n) * D.amp ≤ C) :
    ∃ g : D.Room X Q → D.Room Y R, Isometry g ∧ WMap g ∧
      ∀ ⦃u a⦄, D.Renders u a → D.Renders (fun n => f (u n)) (g a) := by
  let F := fun x => D.project (f (D.project.symm x))
  have e (x) : F (D.project x) = D.project (f x) := by
    unfold F
    rw [Equiv.symm_apply_apply]
  have Fi : Isometry F := by
    apply Isometry.of_dist_eq
    rintro x y
    obtain ⟨x,rfl⟩ := D.project.surjective x
    obtain ⟨y,rfl⟩ := D.project.surjective y
    rw [e,e,dist_project,dist_project,hi.dist_eq]
  have Fw : WMap F := D.wMap_project.comp (hw.comp D.wMap_back)
  obtain ⟨C,hC⟩ := hb
  have Fb (n) :
      dist (F (((GateSystem.pair (D.B.old X) (D.B.young Q))).base n)) (((GateSystem.pair (D.B.old Y) (D.B.young R))).base n) ≤ C := by
    rw [← project_black, ← project_black, e, dist_project]
    exact hC n
  obtain ⟨g,gi,gw,gl⟩ := Broadcast.Late.lift ((GateSystem.pair (D.B.old X) (D.B.young Q)))
    ((GateSystem.pair (D.B.old Y) (D.B.young R))) (fun _ => F) (fun _ => Fi) (fun _ => Fw)
    ⟨C, .of_forall Fb⟩
  exact ⟨g,gi,gw,fun u _ h => (gl h).congr (.of_forall fun n => e (u n))⟩

/-! ## Screen -/

def screen (Q : Type) [Alphabet Q] (x : D.A X) (t : ℝ) : D.Room X Q :=
  (Wiring.pack (D.tr.put x) (D.B.still (D.B.ghz Q t t)))

lemma dist_screen_sq (Q : Type) [Alphabet Q] (x y : D.A X) (t u : ℝ) :
    dist (D.screen Q x t) (D.screen Q y u) ^ 2 =
      dist x y ^ 2 + 2 * (t - u)^2 * width Q := by
  rw [screen,screen,sq_pack,D.tr.toLimitEmbedding.dist_put,D.B.dist_still,
    D.B.dist_ghz_sq Q le_rfl le_rfl]
  ring

lemma w_screen (X Q : Type) [Alphabet X] [Alphabet Q] (t : ℝ) :
    WMap (fun x : D.A X => D.screen Q x t) :=
  (wMap_snoc _).comp D.tr.wMap_put

/-- Representation at classical registers. -/
def Depicts (u : ℕ → D.E (D.P.block X)) (x : D.A X) : Prop :=
  Lim (fun n => D.tr.early.symm (u n)) (D.tr.put x)

lemma depicts (x : D.A X) : ∃ u, D.Depicts u x := by
  use fun n => D.tr.early ((D.tr.put x).rep n)
  exact (Broadcast.Late.lim_rep _).congr (.of_forall fun _ =>
    (D.tr.early.symm_apply_apply _).symm)

lemma depicts_anchor (X : Type) [Alphabet X] (t : ℝ) :
    D.Depicts (fun n => D.P.ghz D.E X (-n) t) (D.A.anchor X t) := by
  rw [Depicts,D.tr.put_anchor]
  refine (D.B.lim_anc X t).congr ?_
  filter_upwards [Broadcast.eventually_bottom t] with n hn
  rw [← D.tr.early_ghz X hn, Equiv.symm_apply_apply]

lemma depicts_flick (n : ℕ)
    {u : ℕ → D.E (D.P.block (X × Y))} {x : D.A (X × Y)} (h : D.Depicts u x) :
    ∃ b : (GateSystem.Gate (D.P.block X) (D.P.block X)),
      D.Depicts (fun j => run ((GateSystem.seq (invG (D.P.zip X Y)) (GateSystem.seq (GateSystem.par b idG) (D.P.zip X Y)))) (u j))
        (D.A.flipPair n x) := by
  obtain ⟨b,hb⟩ := D.tr.lim_flipPair X n
  use b
  refine (hb Y x _ h).congr (.of_forall fun j => ?_)
  rw [Broadcast.Link.act, Equiv.apply_symm_apply]

namespace Depicts

variable {D} {u : ℕ → D.E (D.P.block X)} {x : D.A X}

lemma image (h : D.Depicts u x) (Q : Type) [Alphabet Q] (t : ℝ) :
    D.Renders (fun n => D.imageOf Q (u n) t) (D.screen Q x t) :=
  (Lim.pack h (D.B.lim_still _)).congr
    (.of_forall fun _ => (D.project_imageOf ..).symm)

lemma embed (h : D.Depicts u x) (e : X ≃ Y) :
    D.Depicts (fun n => run (D.P.embed e) (u n)) (run e x) := by
  rw [Depicts,D.tr.put_run]
  refine (Lim.run h (D.B.oldPerm e)).congr (.of_forall fun n => ?_)
  rw [Broadcast.e_oldPerm]
  apply D.tr.early.injective
  rw [D.tr.early_run, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma zip (h : D.Depicts u x)
    {v : ℕ → D.E (D.P.block Y)} {y : D.A Y} (h' : D.Depicts v y) :
    D.Depicts (fun n => run (D.P.zip X Y) ((Wiring.pack (u n) (v n)))) ((Wiring.pack x y)) := by
  rw [Depicts,D.tr.put_pack]
  refine ((Lim.pack h h').run _).congr (.of_forall fun n => ?_)
  rw [Broadcast.e_oldZip]
  change run idG _ = _
  rw [run_id]
  apply D.tr.early.injective
  rw [D.tr.early_pack, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Depicts

/-! ## Extra ghost -/

section

variable (R : Type) [Alphabet R]

lemma exists_pad (t : ℝ) :
    ∃ f : D.Room X Q → D.Room X (Q × R), Isometry f ∧ WMap f ∧
      ∀ ⦃u a⦄, D.Renders u a → D.Renders (fun n => D.caddy R (u n) t) (f a) := by
  apply D.lift_rack (fun x => D.caddy R x t) (D.isometry_caddy R t) (D.wMap_caddy R t)
  refine ⟨√(2*t^2*width R), fun n => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [black,black,← caddy_imageOf,dist_caddy_sq]
  simp

def pad (a : D.Room X Q) (t : ℝ) : D.Room X (Q × R) :=
  (D.exists_pad R t).choose a

lemma w_pad (t : ℝ) : WMap (fun a : D.Room X Q => D.pad R a t) :=
  (D.exists_pad R t).choose_spec.2.1

lemma Renders.pad {D} {u : ℕ → Rack D X Q} {a : D.Room X Q} (h : D.Renders u a) (t : ℝ) :
    D.Renders (fun n => D.caddy R (u n) t) (D.pad R a t) :=
  (D.exists_pad R t).choose_spec.2.2 h

lemma dist_pad_sq (a b : D.Room X Q) (t u : ℝ) :
    dist (D.pad R a t) (D.pad R b u) ^ 2 =
      dist a b ^ 2 + 2 * (t - u)^2 * width R := by
  obtain ⟨_,ha⟩ := D.renders a
  obtain ⟨_,hb⟩ := D.renders b
  exact tendsto_nhds_unique (((ha.pad R t).dst (hb.pad R u)).pow 2) <|
    (((ha.dst hb).pow 2).add_const _).congr fun _ => (D.dist_caddy_sq ..).symm

lemma pad_screen (Q : Type) [Alphabet Q] (x : D.A X) (t : ℝ) :
    D.pad R (D.screen Q x t) t = D.screen (Q × R) x t := by
  obtain ⟨_,hx⟩ := D.depicts x
  exact (((hx.image Q t).pad R t).congr
    (.of_forall fun _ => D.caddy_imageOf ..)).unique (hx.image (Q × R) t)

end

/-! ## Acting -/

variable [Fintype Q] [DecidableEq Q]

lemma exists_turn (g : X → ComplexGL Q) :
    ∃ f : D.Room X Q → D.Room X Q, Isometry f ∧ WMap f ∧
      ∀ ⦃u a⦄, D.Renders u a → D.Renders (fun n => run (D.gate g) (u n)) (f a) := by
  apply D.lift_rack (run (D.gate g)) (isometry_run _) (PreservesInterpolation.wMap_run _)
  obtain ⟨C,h⟩ := D.invoice_bound g
  exact ⟨C, fun n => h (neg_nonpos.mpr <| Nat.cast_nonneg n)⟩

def turn (g : X → ComplexGL Q) : D.Room X Q → D.Room X Q :=
  (D.exists_turn g).choose

lemma isometry_turn (g : X → ComplexGL Q) : Isometry (D.turn g) :=
  (D.exists_turn g).choose_spec.1

lemma w_turn (g : X → ComplexGL Q) : WMap (D.turn g) :=
  (D.exists_turn g).choose_spec.2.1

lemma Renders.turn {D} {u : ℕ → Rack D X Q} {a : D.Room X Q}
    (h : D.Renders u a) (g : X → ComplexGL Q) :
    D.Renders (fun n => run (D.gate g) (u n)) (D.turn g a) :=
  (D.exists_turn g).choose_spec.2.2 h

lemma turn_one (a : D.Room X Q) : D.turn 1 a = a := by
  obtain ⟨_,h⟩ := D.renders a
  exact (h.turn 1).unique (h.congr (.of_forall fun _ => by rw [gate,D.P.gateIso_one,run_id]))

lemma turn_mul (g h : X → ComplexGL Q) (a : D.Room X Q) :
    D.turn (g*h) a = D.turn g (D.turn h a) := by
  obtain ⟨_,ha⟩ := D.renders a
  exact ((ha.turn (g*h)).congr (.of_forall fun _ => D.run_gate_mul ..)).unique
    ((ha.turn h).turn g)

lemma turn_perm (f : X → Equiv.Perm Q) (a : D.Room X Q) :
    D.turn (fun p => perm (f p)) a = run (D.B.keyG f) a := by
  obtain ⟨_,h⟩ := D.renders a
  apply (h.turn _).unique
  refine (Lim.run h _).congr (.of_forall fun n => ?_)
  apply D.tr.early.injective
  rw [Broadcast.e_keyG, D.tr.early_run, early_project, early_project]
  exact (D.P.gate_byKey D.te f).act _

lemma pad_turn (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (a : D.Room X Q) (t : ℝ) (g : X → ComplexGL Q) :
    D.pad R (D.turn g a) t = D.turn (fun x => (g x).kronecker 1) (D.pad R a t) := by
  obtain ⟨_,h⟩ := D.renders a
  exact (((h.turn g).pad R t).congr (.of_forall fun _ => D.caddy_run ..)).unique
    ((h.pad R t).turn _)

/-! ## Bill coherence -/

def bill (x : D.A X) (t : ℝ) (g : X → ComplexGL Q) : ℝ :=
  dist (D.turn g (D.screen Q x t)) (D.screen Q x t)

lemma Depicts.invoice_limit {D : Construction}
    {u : ℕ → D.E (D.P.block X)} {x : D.A X}
    (h : D.Depicts u x) (t : ℝ) (g : X → ComplexGL Q) :
    Tendsto (fun n => D.invoice (u n) t g) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (D.bill x t g)) :=
  ((h.image Q t).turn g).dst (h.image Q t)

variable [Fintype R] [DecidableEq R]

lemma bill_run (e : X ≃ Y) (x : D.A X) (t : ℝ) (g : Y → ComplexGL Q) :
    D.bill (run e x) t g = D.bill x t (g ∘ e) := by
  obtain ⟨_,h⟩ := D.depicts x
  exact tendsto_nhds_unique (((h.embed e).invoice_limit t g).congr <|
    fun _ => D.invoice_embed ..) (h.invoice_limit ..)

lemma bill_wire (e : Q ≃ R) (x : D.A X) (t : ℝ) (g : X → ComplexGL Q) :
    D.bill x t (fun a => wire e (g a)) = D.bill x t g := by
  obtain ⟨_,h⟩ := D.depicts x
  exact tendsto_nhds_unique ((h.invoice_limit t (fun a => wire e (g a))).congr <|
    fun _ => D.invoice_wire e _ t g) (h.invoice_limit ..)

lemma bill_spectator (x : D.A X) (y : D.A Y) (t : ℝ) (g : X → ComplexGL Q) :
    D.bill ((Wiring.pack x y)) t (fun p => g p.1) = D.bill x t g := by
  obtain ⟨_,h⟩ := D.depicts x
  obtain ⟨_,h'⟩ := D.depicts y
  exact tendsto_nhds_unique (((h.zip h').invoice_limit t (fun p => g p.1)).congr <|
    fun _ => D.invoice_spectator _ _ t g) (h.invoice_limit ..)

lemma bill_pack_sq (x : D.A X) (y : D.A Y) (t : ℝ) (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    D.bill ((Wiring.pack x y)) t (fun p => (g p.1).kronecker (h p.2)) ^ 2 =
      D.bill x t g ^ 2 + D.bill y t h ^ 2 := by
  obtain ⟨_,hx⟩ := D.depicts x
  obtain ⟨_,hy⟩ := D.depicts y
  have i := ((hx.zip hy).invoice_limit t (fun p => (g p.1).kronecker (h p.2))).pow 2
  exact tendsto_nhds_unique (i.congr <| fun _ => D.invoice_duo _ _ t g h)
    (((hx.invoice_limit t g).pow 2).add ((hy.invoice_limit t h).pow 2))

lemma bill_flipPair (n : ℕ) (x : D.A (X × Y)) (t : ℝ) (g : Y → ComplexGL Q) :
    D.bill (D.A.flipPair n x) t (fun p => g p.2) = D.bill x t (fun p => g p.2) := by
  obtain ⟨_,h⟩ := D.depicts x
  obtain ⟨b,h'⟩ := D.depicts_flick n h
  exact tendsto_nhds_unique ((h'.invoice_limit t (fun p => g p.2)).congr <|
    fun _ => D.invoice_flick b _ t g) (h.invoice_limit ..)

lemma bill_anchor_uni (t : ℝ) {g : X → ComplexGL Q} (hg : ∀ a, Uni (g a)) :
    D.bill (D.A.anchor X t) t g = 0 := by
  refine tendsto_nhds_unique ((D.depicts_anchor X t).invoice_limit t g) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Broadcast.eventually_bottom t] with n hn
  rw [invoice, D.gate_uni hn hg, dist_self, zero_mul]

lemma bill_anchor_wave_sq [Fintype X] (t : ℝ) (d : X → Q → ℂ) :
    D.bill (D.A.anchor X t) t (fun a => wave (d a)) ^ 2 =
      driftSq D.P.k (fun a q => (d a q).re) := by
  refine tendsto_nhds_unique (((D.depicts_anchor X t).invoice_limit t (fun a => wave (d a))).pow 2)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [Broadcast.eventually_bottom t] with n hn
  exact (D.invoice_wave hn d).symm

lemma pad_bill_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : D.A X) (u t : ℝ) (g : X → ComplexGL R) :
    dist (D.turn (fun a => (1 : ComplexGL Q).kronecker (g a)) (D.pad R (D.screen Q x u) t))
      (D.pad R (D.screen Q x u) t) = D.bill x t g := by
  obtain ⟨_,hx⟩ := D.depicts x
  have h := (hx.image Q u).pad R t
  have i := (h.turn (fun a => (1 : ComplexGL Q).kronecker (g a))).dst h
  exact tendsto_nhds_unique (i.congr (fun _ => D.charge_right Q _ u t g)) (hx.invoice_limit t g)

lemma thermal (x : D.A X) {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let b := D.pad (Fin 2) (D.screen Quart x u) t
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    dist (D.turn (fun _ => additive h (Real.exp (-a * D.P.k))) b) b ≤
      D.C * Real.exp (-a / D.C) := by
  intro _ h
  obtain ⟨_,hx⟩ := D.depicts x
  have hb := (hx.image Quart u).pad (Fin 2) t
  apply le_of_tendsto' ((hb.turn (fun _ => additive h (Real.exp (-a * D.P.k)))).dst hb)
  exact fun _ => D.charge_flame _ hu ht ha hp hi

end MatrixAction.Construction
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Translation
section

/-!
# Realization of cyclic translations

In a room with one old and one young Q register, consider raising
the top temperature of the old one, with the young one held at t.
Upon crossing t, continue in coordinates
(y,d=q-y), raising the top temperature of d. This is a line by
the GHZ crossing property. Importantly this works on the whole
line, without having to describe a young wire with ancient bottom.

Tensor an extra old X register; one may now translate the line by
a gate that adds f(x) to both y,q. All such lines are parallel since
the gate actually fixes our reference line pointwise (at anchor X
of temperature t): below the crossing both additions are free;
above the crossing the translation, in (y,d) coordinates, just
adds to y, for free again.

For s ≤ t compare positions s and t on the translated line for
general X-register state such that adding to old y at temperature s
is free. At s we see a quantum translation, at t a classical
translation (in (y,d) coordinates). Thus the two types of
translation correspond by parallel shift, which preserves distances,
chords and W centers on the parallel set.

-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction

open CAT

/-- Pull back a shift along a line. -/
def shiftLink {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [Space X] [Space Y] [Space Z] [WSpace X] [WSpace Y] [WSpace Z] [CompleteSpace Z]
    (l : CAT.Line Z) (s : ℝ) {f : X → Z} {g : Y → Z}
    (hf : Isometry f) (hg : Isometry g) (wf : WMap f) (wg : WMap g) : Link X Y where
  Rel x y := f x ∈ l.parallel ∧ l.shift s (f x) = g y
  dist_eq h k := by
    rw [← hf.dist_eq, ← hg.dist_eq, ← h.2, ← k.2, l.dist_shift_shift h.1 k.1]
  chord h k t := by
    rw [hf.map_chord, hg.map_chord, ← h.2, ← k.2]
    have hm := l.geoconvex_parallel h.1 k.1 t
    exact ⟨hm, eq_chord
      (by rw [l.dist_shift_shift hm h.1, l.dist_shift_shift h.1 k.1, dist_chord_left])
      (by rw [l.dist_shift_shift hm k.1, l.dist_shift_shift h.1 k.1, dist_chord_right])⟩
  center {a b} h := by
    let u : C(Circle,Z) := ⟨_, wf.continuous.comp a.continuous⟩
    let v : C(Circle,Z) := ⟨_, wg.continuous.comp b.continuous⟩
    rw [wf.map a u (fun _ => rfl), wg.map b v (fun _ => rfl)]
    have hu : ∀ z, u z ∈ l.parallel := fun z => (h z).1
    refine ⟨l.wClosed_parallel _ hu, ?_⟩
    simpa using (l.shift_wCenter (v := v) (t := fun _ => s) hu continuous_const
      (fun z => (h z).2.symm)).symm

namespace Fork

open Circuit Broadcast Late Filter
open scoped Topology

variable (B : Broadcast) (X Q : Type) [Alphabet X] [Alphabet Q] [AddCommGroup Q]

abbrev tailReg : B.Reg := (GateSystem.pair (B.old Q) (B.young Q))
abbrev tripleReg : B.Reg := (GateSystem.pair (B.old X) (tailReg B Q))

/-- Map (y,d) to (y,d+y). -/
def pivot : (GateSystem.Gate (tailReg B Q) (tailReg B Q)) :=
  B.keyG (fun y => Equiv.addRight y)

def fork (t u : ℝ) : B.Late (tailReg B Q) :=
  if u ≤ t then (Wiring.pack (B.anc Q u) (B.still (B.ghz Q t t)))
  else run (pivot B Q) ((Wiring.pack (B.anc Q t) (B.still (B.ghz Q t u))))

lemma fork_down {t u : ℝ} (h : u ≤ t) :
    fork B Q t u = (Wiring.pack (B.anc Q u) (B.still (B.ghz Q t t))) := ite_eq_left h

lemma fork_up {t u : ℝ} (h : t ≤ u) :
    fork B Q t u = run (pivot B Q) ((Wiring.pack (B.anc Q t) (B.still (B.ghz Q t u)))) := by
  rcases h.eq_or_lt with rfl|h
  · rw [fork_down B Q le_rfl, pivot, B.run_keyG _ le_rfl le_rfl]
  · exact ite_eq_right h.not_ge

lemma jump {s t u : ℝ} (hs : s ≤ t) (hu : t ≤ u) :
    dist (fork B Q t s) (fork B Q t u) ^ 2 = (u-s)^2 * width Q := by
  rw [fork_down B Q hs, fork_up B Q hu]
  have h := (B.lim_anc Q s).pack (B.lim_still (B.ghz Q t t))
  have k := ((B.lim_anc Q t).pack (B.lim_still (B.ghz Q t u))).run (pivot B Q)
  refine tendsto_nhds_unique ((h.dist k).pow 2) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_bottom s] with n hn
  exact (B.dist_cross_sq Q (fun y => Equiv.addRight y)
    (fun p => (Equiv.addLeft p).bijective)
    (hn.trans hs) le_rfl hn hs hu).symm

def branch (t : ℝ) : CAT.Line (B.Late (tailReg B Q)) where
  path := fork B Q t
  speed := √(width Q)
  dist_eq s u := by
    rcases le_total s t with h|h <;> rcases le_total u t with k|k
    · rw [fork_down B Q h, fork_down B Q k, dist_pack_right, B.dist_anc]
    all_goals
      apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (width_nonneg _), Real.dist_eq, sq_abs]
    · rw [jump B Q h k, sub_sq_comm]
    · rw [dist_comm, jump B Q k h]
    · rw [fork_up B Q h, fork_up B Q k, dist_run, dist_pack_left, B.dist_still,
        B.dist_ghz_sq Q h k]
      ring

def rootLine (t : ℝ) : CAT.Line (B.Late (B.old X)) where
  path _ := B.anc X t
  speed := 0
  dist_eq _ _ := by simp

lemma root_shift (t s : ℝ) (x : B.Late (B.old X)) :
    (rootLine B X t).shift s x = x := by
  symm
  apply dist_eq_zero.mp
  rw [CAT.Line.dist_shift]
  exact mul_zero _

def axis (t : ℝ) : CAT.Line (B.Late (tripleReg B X Q)) :=
  (rootLine B X t).pack (branch B Q t)

lemma parallel (x : B.Late (B.old X)) (t s : ℝ) :
    (Wiring.pack x (fork B Q t s)) ∈ (axis B X Q t).parallel := by
  rw [axis,CAT.Line.mem_parallel_pack]
  refine ⟨?_, (branch B Q t).mem_parallel s⟩
  rw [CAT.Line.mem_parallel_iff_return _ zero_lt_one, root_shift, root_shift]

lemma shift (x : B.Late (B.old X)) (t s : ℝ) :
    (axis B X Q t).shift (t-s) ((Wiring.pack x (fork B Q t s))) = (Wiring.pack x (fork B Q t t)) := by
  rw [axis,CAT.Line.shift_pack,root_shift]
  change (Wiring.pack x ((branch B Q t).shift (t-s) (branch B Q t s))) = _
  rw [CAT.Line.shift_line, add_sub_cancel]
  rfl

/-! ## Translation acts on the parallel set -/

def yin : (GateSystem.Gate (((GateSystem.pair (((GateSystem.pair (B.old X) (B.young Q)))) (B.old Q)))) (tripleReg B X Q)) :=
  (GateSystem.seq assocG (GateSystem.par idG swapG))

def yang : (GateSystem.Gate (((GateSystem.pair (((GateSystem.pair (B.old X) (B.old Q)))) (B.young Q)))) (tripleReg B X Q)) :=
  (GateSystem.seq assocG (GateSystem.par idG (pivot B Q)))

variable {X Q} (f : X → Q)

def translateY : (GateSystem.Gate (GateSystem.pair (B.old X) (B.old Q)) (GateSystem.pair (B.old X) (B.old Q))) :=
  (GateSystem.seq (B.oldZip X Q) (GateSystem.seq (B.oldPerm (shear f).symm) (invG (B.oldZip X Q))))

def translateQ : (GateSystem.Gate (GateSystem.pair (B.old X) (B.young Q)) (GateSystem.pair (B.old X) (B.young Q))) :=
  B.keyG (fun p => Equiv.addRight (f p))

def translate : (GateSystem.Gate (tripleReg B X Q) (tripleReg B X Q)) :=
  (GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par (translateY B f) idG) (GateSystem.seq assocG
    (GateSystem.seq (invG (yin B X Q)) (GateSystem.seq (GateSystem.par (translateQ B f) idG) (yin B X Q))))))

lemma yang_seq :
    (GateSystem.seq (yang B X Q) (translate B f)) = (GateSystem.seq (GateSystem.par (translateY B f) idG) (yang B X Q)) := by
  apply Postcard.ext
  apply Equiv.ext
  rintro ⟨⟨x,y⟩,d⟩
  exact Prod.ext rfl (Prod.ext rfl (add_assoc d y (f x)))

omit [AddCommGroup Q] in
lemma run_yin (x : B.Late (B.old X)) (q : B.Late (B.young Q)) (y : B.Late (B.old Q)) :
    run (yin B X Q) ((Wiring.pack (((Wiring.pack x q))) y)) = (Wiring.pack x (Wiring.pack y q)) := by
  rw [yin,run_seq,run_assoc,run_par,run_id,run_swap]

lemma run_yang (x : B.Late (B.old X)) (y : B.Late (B.old Q)) (q : B.Late (B.young Q)) :
    run (yang B X Q) ((Wiring.pack (((Wiring.pack x y))) q)) = (Wiring.pack x (run (pivot B Q) ((Wiring.pack y q)))) := by
  rw [yang,run_seq,run_assoc,run_par,run_id]

lemma translate_down (x : B.Late (B.old X)) {t s : ℝ} (h : s ≤ t)
    (hy : run (translateY B f) ((Wiring.pack x (B.anc Q s))) = (Wiring.pack x (B.anc Q s))) :
    run (translate B f) ((Wiring.pack x (fork B Q t s))) =
      run (yin B X Q) ((Wiring.pack (run (translateQ B f) ((Wiring.pack x (B.still (B.ghz Q t t))))) (B.anc Q s))) := by
  rw [fork_down B Q h,translate,run_seq,run_inv_assoc,run_seq,run_par,run_id,hy,
    run_seq,run_assoc,run_seq,←run_yin,run_inv,run_seq,run_par,run_id]

lemma translate_up (x : B.Late (B.old X)) {t u : ℝ} (h : t ≤ u) :
    run (translate B f) ((Wiring.pack x (fork B Q t u))) =
      run (yang B X Q) ((Wiring.pack (run (translateY B f) ((Wiring.pack x (B.anc Q t)))) (B.still (B.ghz Q t u)))) := by
  rw [fork_up B Q h, ← run_yang, ←run_seq, yang_seq,run_seq,run_par,run_id]

lemma anc_free {t s : ℝ} (h : s ≤ t) :
    run (translateY B f) ((Wiring.pack (B.anc X t) (B.anc Q s))) = (Wiring.pack (B.anc X t) (B.anc Q s)) := by
  have i := (B.lim_anc X t).pack (B.lim_anc Q s)
  refine ((i.run (translateY B f)).congr ?_).unique i
  filter_upwards [eventually_bottom s] with n hn
  have e : (translateY B f).e = byKey (fun p => Equiv.addRight (f p)) :=
    Equiv.ext fun _ => rfl
  rw [e]
  exact B.run_byKey_ghz _ le_rfl hn h

lemma axis_fixed (t : ℝ) :
    (axis B X Q t).map (isometry_run (translate B f)) = axis B X Q t := by
  apply CAT.Line.ext
  intro s
  change run (translate B f) ((Wiring.pack (B.anc X t) (fork B Q t s))) = (Wiring.pack (B.anc X t) (fork B Q t s))
  rcases le_total s t with h|h
  · rw [translate_down B f _ h (anc_free B f h),translateQ,B.run_keyG _ le_rfl le_rfl,
      run_yin,fork_down B Q h]
  · rw [translate_up B f _ h, anc_free B f le_rfl, run_yang,fork_up B Q h]

lemma translate_shift (x : B.Late (B.old X)) (t s : ℝ) :
    run (translate B f) ((Wiring.pack x (fork B Q t s))) ∈ (axis B X Q t).parallel ∧
    (axis B X Q t).shift (t-s) (run (translate B f) ((Wiring.pack x (fork B Q t s)))) =
      run (translate B f) ((Wiring.pack x (fork B Q t t))) := by
  rw [← axis_fixed B f t,CAT.Line.map_mem_parallel,CAT.Line.shift_map,shift]
  exact ⟨parallel .., rfl⟩

end Fork

namespace Construction

open Circuit ComplexGL Fork

variable (D : Construction) {X Q : Type} [Alphabet X] [Alphabet Q] [AddCommGroup Q]

def eastern (s : ℝ) (a : D.Room X Q) : D.B.Late (tripleReg D.B X Q) :=
  run (yin D.B X Q) ((Wiring.pack a (D.B.anc Q s)))

def unwind (a : D.A (X × Q)) : D.B.Late ((GateSystem.pair (D.B.old X) (D.B.old Q))) :=
  run (invG (D.B.oldZip X Q)) (D.tr.put a)

lemma unwind_classic (f : X → Q) (x : D.A X) (t : ℝ) :
    D.unwind (run (shear f).symm ((Wiring.pack x (D.A.anchor Q t)))) =
      run (translateY D.B f) ((Wiring.pack (D.tr.put x) (D.B.anc Q t))) := by
  rw [unwind,D.tr.put_run,D.tr.put_pack,D.tr.put_anchor,translateY,run_seq,run_seq]

def western (t : ℝ) (a : D.A (X × Q)) : D.B.Late (tripleReg D.B X Q) :=
  run (yang D.B X Q) ((Wiring.pack (D.unwind a) (D.B.still (D.B.ghz Q t t))))

def tie (l t : ℝ) : Link (D.Room X Q) (D.A (X × Q)) :=
  shiftLink (axis D.B X Q t) (t-l) (f := D.eastern l) (g := D.western t)
    ((isometry_run _).comp (isometry_pack_right _))
    ((isometry_run _).comp ((isometry_pack_right _).comp
      ((isometry_run _).comp D.tr.isometry_put)))
    ((PreservesInterpolation.wMap_run _).comp (wMap_snoc _))
    ((PreservesInterpolation.wMap_run _).comp ((wMap_snoc _).comp
      ((PreservesInterpolation.wMap_run _).comp D.tr.wMap_put)))

lemma mask [Fintype Q] [DecidableEq Q]
    {l t : ℝ} (h : l ≤ t) :
    ∃ L : Link (D.Room X Q) (D.A (X × Q)),
    ∀ (x : D.A X) (f : X → Q),
      run (shear f).symm ((Wiring.pack x (D.A.anchor Q l))) = (Wiring.pack x (D.A.anchor Q l)) →
      L.Rel
        (D.turn (fun a => perm (Equiv.addRight (f a))) (D.screen Q x t))
        (run (shear f).symm ((Wiring.pack x (D.A.anchor Q t)))) := by
  use D.tie l t
  intro x f hx
  have h' := (D.unwind_classic f x l).symm
  rw [hx,unwind,D.tr.put_pack,D.tr.put_anchor,run_inv] at h'
  rw [turn_perm]
  have ht := translate_shift D.B f (D.tr.put x) t l
  rw [translate_down D.B f _ h h', translate_up D.B f _ (le_refl t)] at ht
  dsimp only [tie,shiftLink,eastern,western]
  rw [unwind_classic]
  exact ht

end Construction
end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Continuity
section

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

/-- Realizability within a cost budget. -/
def Covers (b : D.Rack X Q) (c : ℝ) (g : D.ι → X → ComplexGL Q) : Prop :=
  ∃ d : (GateSystem.Gate (D.P.screenReg X Q) (D.P.screenReg X Q)),
    (∀ᶠ i in D.w.U, d.mat i = D.P.gateMatrix (g i) i) ∧ dist (run d b) b ≤ c

namespace Covers

variable {D} {b : D.Rack X Q} {c c' : ℝ} {g h : D.ι → X → ComplexGL Q}

lemma congr (h₁ : D.Covers b c g) (e : g =ᶠ[D.w.U] h) : D.Covers b c h := by
  obtain ⟨d, hd, c⟩ := h₁
  refine ⟨d, ?_, c⟩
  filter_upwards [hd, e] with i hi e
  rw [hi, e]

lemma mono (h₁ : D.Covers b c g) (e : c ≤ c') : D.Covers b c' g :=
  let ⟨d, hd, h⟩ := h₁
  ⟨d, hd, h.trans e⟩

lemma one : D.Covers b 0 1 :=
  ⟨idG, .of_forall fun i => by simp [Pattern.gateMatrix_one], by rw [run_id, dist_self]⟩

lemma mul (h₁ : D.Covers b c g) (h₂ : D.Covers b c' h) :
    D.Covers b (c+c') (g*h) := by
  obtain ⟨d, hd, c₁⟩ := h₁
  obtain ⟨e, he, c₂⟩ := h₂
  refine ⟨(GateSystem.seq e d), ?_, ?_⟩
  · filter_upwards [hd, he] with i hi hi'
    rw [MatrixIso.mat_seq, hi, hi', Pi.mul_apply, D.P.gateMatrix_mul]
  · rw [run_seq, add_comm]
    apply (dist_triangle _ (run d b) _).trans
    rw [dist_run]
    exact add_le_add c₂ c₁

end Covers

lemma covers_gate (b : D.Rack X Q) (g : X → ComplexGL Q) :
    D.Covers b (dist (run (D.gate g) b) b) (fun _ => g) :=
  ⟨_, .of_forall fun _ => by rw [gate, D.P.gateIso_mat], le_rfl⟩

section Entrywise

variable (u : D.E (D.P.block X)) (t : ℝ)

lemma covers_diag (f : D.ι → Q → ℂˣ) (hf : ∀ i q, ‖(f i q : ℂ)‖ = 1) :
    D.Covers (D.imageOf Q u t) 0 (fun i _ => diag (f i)) := by
  let r i (p : D.P.block Q i) := ∏ j, (f i (p j) : ℂ)
  have hr i p : ‖r i p‖ = 1 := by simp [r, norm_prod, hf]
  let a := MatrixIso.phase (D.P.block Q) r hr
  refine ⟨(GateSystem.par idG a), .of_forall fun i => ?_, ?_⟩
  · ext p q
    rw [MatrixIso.mat_par, MatrixIso.mat_idG, D.P.gateMatrix_apply]
    unfold a
    rw [MatrixIso.mat_phase, Matrix.kroneckerMap_apply]
    simp [Matrix.one_apply, Matrix.diagonal_apply, r, Finset.prod_ite_zero,
      bleach_uni (fun _ : X => diag (f i)) (fun _ => Uni.diag (hf i))]
    split_ifs <;> try rfl
    · rename_i h _ hn
      exact (hn (fun _ _ => congrFun h _)).elim
    · rename_i h _ hn
      exact (h (funext fun j => hn j (Finset.mem_univ _))).elim
  · have e : run a (D.P.ghz D.E Q t t) = D.P.ghz D.E Q t t := by
      apply D.E.ghz_unitary _ _ (D.P.warm_block Q)
      intro i
      unfold a
      rw [MatrixIso.mat_phase]
      exact mul_eq_one_comm.mp (MatrixIso.phase_rot _ r hr i)
    rw [imageOf, run_par, e, run_id, dist_self]

variable {D u t} {x : X} {p q : Q} {ne : p ≠ q} {δ : ℂ} {c : ℝ}

lemma Covers.rotated
    (h : D.Covers (D.imageOf Q u t) c (fun _ => localize x (additive ne δ)))
    (z : D.ι → Circle) :
    D.Covers (D.imageOf Q u t) c (fun i => localize x (additive ne (z i * δ))) := by
  let f i a := if a = p then Circle.toUnits (z i) else 1
  have haf i a : ‖(f i a : ℂ)‖ = 1 := by
    unfold f
    split
    · exact Circle.norm_coe _
    · simp
  have h₁ := (D.covers_diag u t f haf).mul h
  have h₂ := h₁.mul (D.covers_diag u t f⁻¹ (by simp [haf]))
  rw [zero_add, add_zero] at h₂
  refine h₂.congr (.of_forall fun i => ?_)
  funext a
  simp only [Pi.mul_apply, Pi.inv_apply, map_inv]
  by_cases e : a = x
  · subst a
    rw [localize_here, localize_here, diag_additive]
    simp [f, ne.symm]
  · simp [localize_there e]

-- Variant of private split_phase in MatrixAction.Entrywise.
lemma sum_circles (z : ℂ) : ∃ a b : Circle, ‖z‖ ≤ 2 → z = (a : ℂ) + b := by
  let t := Real.arccos (‖z‖ / 2)
  refine ⟨Circle.exp (t + z.arg), Circle.exp (-t + z.arg), fun hz => ?_⟩
  have ht : Real.cos t = ‖z‖ / 2 :=
    Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith)
  simp only [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [← add_mul]
  convert (Complex.norm_mul_exp_arg_mul_I z).symm using 2
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ht]
  push_cast
  ring

lemma Covers.spread
    (h : D.Covers (D.imageOf Q u t) c (fun _ => localize x (additive ne δ)))
    (hδ : δ ≠ 0) (f : D.ι → ℂ) (hf : ∀ᶠ i in D.w.U, ‖f i / δ‖ ≤ 2) :
    D.Covers (D.imageOf Q u t) (c+c) (fun i => localize x (additive ne (f i))) := by
  choose a b e using fun i => sum_circles (f i / δ)
  apply ((h.rotated a).mul (h.rotated b)).congr
  filter_upwards [hf] with i hi
  rw [Pi.mul_apply, ← map_mul, ← additive_add, ← add_mul, ← e i hi, div_mul_cancel₀ _ hδ]

end Entrywise

/-- Joint filter. Both steps are ultrafilters; we won't need that this is one. -/
def both : Filter (ℕ × D.ι) := (((Filter.hyperfilter ℕ : Filter ℕ))).curry D.w.U

section

def Cheap (b : ℕ → D.Rack X Q) (g : ℕ × D.ι → X → ComplexGL Q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in ((Filter.hyperfilter ℕ : Filter ℕ)), D.Covers (b n) ε (fun i => g (n, i))

variable {D} {b : ℕ → D.Rack X Q} {g h : ℕ × D.ι → X → ComplexGL Q}

lemma Cheap.one : D.Cheap b 1 :=
  fun _ h => .of_forall (fun _ => Covers.one.mono h.le)

lemma Cheap.mul (hg : D.Cheap b g) (hh : D.Cheap b h) : D.Cheap b (g*h) := by
  intro ε hε
  filter_upwards [hg (ε/2) (half_pos hε), hh (ε/2) (half_pos hε)] with n h₁ h₂
  exact (h₁.mul h₂).mono (add_halves ε).le

lemma Cheap.congr (hg : D.Cheap b g) (e : g =ᶠ[D.both] h) : D.Cheap b h := by
  intro ε hε
  change ∀ᶠ n in ((Filter.hyperfilter ℕ : Filter ℕ)), ∀ᶠ i in D.w.U, g (n, i) = h (n, i) at e
  filter_upwards [hg ε hε, e] with n h e
  exact h.congr e

variable {u : ℕ → D.E (D.P.block X)} {x : D.A X} {t : ℝ}

lemma Depicts.cheap_additive (hx : D.Depicts u x) (hs : Soft (Q := Q) (D.bill x t))
    (a : X) {p q : Q} (ne : p ≠ q) {f : ℕ × D.ι → ℂ}
    (hf : Tendsto f D.both (𝓝 0)) :
    D.Cheap (fun n => D.imageOf Q (u n) t) (fun i => localize a (additive ne (f i))) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, δ ≠ 0 ∧ D.bill x t (localize a (additive ne δ)) < ε/2 * D.amp :=
    ((eventually_mem_nhdsWithin (s := {0}ᶜ)).and <|
      ((soft_test hs a ne).mono_left nhdsWithin_le_nhds).eventually_lt_const
        (mul_pos (half_pos hε) D.amp_pos)).exists
  have ht := (hf.div_const δ).norm
  rw [zero_div, norm_zero] at ht
  have ef : ∀ᶠ n in ((Filter.hyperfilter ℕ : Filter ℕ)), ∀ᶠ i in D.w.U, ‖f (n, i) / δ‖ < 2 :=
    ht.eventually_lt_const (show (0 : ℝ) < 2 by norm_num)
  filter_upwards [ef, (hx.invoice_limit t _).eventually_lt_const hδ'] with n e h
  have g := (D.covers_gate (D.imageOf Q (u n) t) (localize a (additive ne δ))).mono
    ((mul_lt_mul_iff_left₀ D.amp_pos).mp h).le
  exact (g.spread hδ (fun i => f (n, i)) (e.mono fun _ => le_of_lt)).mono (add_halves ε).le

lemma Depicts.cheap (hx : D.Depicts u x) (hs : Soft (Q := Q) (D.bill x t))
    (hg : ∀ a, TendsToId D.both (fun i => g i a)) :
    D.Cheap (fun n => D.imageOf Q (u n) t) g :=
  family_localGroup _ Cheap.one Cheap.mul Cheap.congr (hx.cheap_additive hs) hg

/-- Boundary affordability. -/
def Plays (D : Construction) (v w : D.Rack X Q) (g : D.ι → X → ComplexGL Q) (c : ℝ) : Prop :=
  ∃ d : (GateSystem.Gate (D.P.screenReg X Q) (D.P.screenReg X Q)),
    (∀ᶠ i in D.w.U, d.mat i = D.P.gateMatrix (g i) i) ∧ dist (run d v) w ≤ c

omit [Fintype Q] [DecidableEq Q] in
lemma Renders.to_zero {b' : ℕ → D.Rack X Q} {a : D.Room X Q}
    (h₁ : D.Renders b a) (h₂ : D.Renders b' a) :
    Tendsto (fun n => dist (b n) (b' n)) ((Filter.hyperfilter ℕ : Filter ℕ)) (𝓝 0) := by
  simpa [D.amp_pos.ne'] using (h₁.dst h₂).div_const D.amp

lemma Renders.plays {b' : ℕ → D.Rack X Q} {f : X → ComplexGL Q}
    (h : D.Renders b (D.screen Q x t))
    (h' : D.Renders b' (D.turn f (D.screen Q x t)))
    (hs : Soft (Q := Q) (D.bill x t))
    (hg : ∀ a, TendsToId D.both (fun i => (f a)⁻¹ * g i a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in ((Filter.hyperfilter ℕ : Filter ℕ)), D.Plays (b n) (b' n) (fun i => g (n, i)) ε := by
  obtain ⟨u, hx⟩ := D.depicts x
  have c := hx.cheap hs (g := fun i => f⁻¹ * g i) hg
  have e := ((h.to_zero (hx.image Q t)).add_const (ε/2)).add
    (((hx.image Q t).turn f).to_zero h')
  filter_upwards [c (ε/2) (half_pos hε), e.eventually_lt_const (u := ε) (by linarith)]
    with n H hn
  obtain ⟨d, hd, L⟩ := H
  refine ⟨(GateSystem.seq d (D.gate f)), ?_, ?_⟩
  · refine hd.mono fun i hi => ?_
    rw [MatrixIso.mat_seq, hi, gate, D.P.gateIso_mat, ← D.P.gateMatrix_mul, mul_inv_cancel_left]
  · rw [run_seq]
    apply (dist_triangle4 _ (run (D.gate f) (run d (D.imageOf Q (u n) t)))
      (run (D.gate f) (D.imageOf Q (u n) t)) _).trans
    rw [dist_run, dist_run, dist_run]
    exact le_trans (by gcongr) hn.le

end

/-! ## Disk inequality on the rack -/

open Metric hiding tendsto_nhds
open scoped Matrix.Norms.L2Operator

lemma reel_holo {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (i : D.ι) :
    ContinuousOn (fun z => D.P.gateMatrix (f z) i) (closedBall 0 1) ∧
    AnalyticOnNhd ℂ (fun z => D.P.gateMatrix (f z) i) (ball 0 1) := by
  -- Same passage as Leakage.analyticAt_l2
  let m := D.P.screenReg X Q i
  let a (z : ℂ) (p q : m) := D.P.gateMatrix (f z) i p q
  let e : (m → m → ℂ) ≃L[ℂ] Matrix m m ℂ :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  have ident (x) (p q) : Set.EqOn (fun z => bleach (f z) x p q)
      (fun z => (f z x).val p q) (closedBall 0 1) :=
    fun z hz => by dsimp only; rw [bleach_single _ (hf.det z hz)]
  constructor
  · refine e.continuous.comp_continuousOn (f := a)
      (continuousOn_pi.mpr fun p => continuousOn_pi.mpr fun q => ?_)
    simp only [a, Pattern.gateMatrix_apply]
    split
    · exact continuousOn_finsetProd _ fun _ _ => (hf.continuousOn _ _ _).congr (ident _ _ _)
    · exact continuousOn_const
  · refine (e.differentiable.comp_differentiableOn (f := a)
      (differentiableOn_pi.mpr fun p => differentiableOn_pi.mpr fun q => ?_)).analyticOnNhd isOpen_ball
    simp only [a, Pattern.gateMatrix_apply]
    split
    · exact .fun_finsetProd fun _ _ =>
        (hf.differentiableOn _ _ _).congr ((ident _ _ _).mono ball_subset_closedBall)
    · exact differentiableOn_const _

def rim (z : D.ι → Circle) : Circle := (D.w.U.map z).lim

lemma tendsto_rim (z : D.ι → Circle) : Tendsto z D.w.U (𝓝 (D.rim z)) :=
  (D.w.U.map z).le_nhds_lim

lemma capped {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (a b : C(Circle, D.Rack X Q))
    (c : ℝ) (h : ∀ z : D.ι → Circle,
      D.Plays (a (D.rim z)) (b (D.rim z)) (fun i => f (z i)) c) :
    dist (run (D.gate (f 0)) (wCenter a)) (wCenter b) ≤ c := by
  classical
  choose d hd hd' using h
  let canon (z : D.ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i : D.ι) : Circle :=
    ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  let all (z : D.ι → ℂ) :=
    if hz : ∀ i, ‖z i‖ = 1 then d (canon z hz) else D.gate (f 0)
  have e : all 0 = D.gate (f 0) := by
    apply dite_eq_right
    intro h
    obtain ⟨i, -⟩ := (eventually_true (f := (D.w.U : Filter D.ι))).exists
    simpa using h i
  rw [← e]
  let := D.gauge
  calc
    _ ≤ ∫ _ : Circle, c ∂circleMeasure := Disk.Gauge.major
      (fun i z => D.P.gateMatrix (f z) i) (.of_forall (D.reel_holo hf)) all ?_ a b
      (ContinuousMap.const _ c) ?_
    _ = c := by simp

  · rintro z (rfl | hz)
    · rw [e, gate, D.P.gateIso_mat]
      exact .of_forall fun _ => rfl
    · rw [show all z = d (canon z hz) from dite_eq_left hz]
      exact hd (canon z hz)
  · intro z p hp
    rw [tendsto_nhds_unique hp (D.tendsto_rim z),
      show all (fun i => z i) = d z from dite_eq_left (fun i => Circle.norm_coe (z i))]
    exact hd' z

/-! ## Lifting to the late level -/

omit [Fintype Q] [DecidableEq Q] in
lemma rolls (a : C(Circle, D.Room X Q)) :
    ∃ v : ℕ → C(Circle, D.Rack X Q),
      (∀ p : ℕ → Circle, ∀ z, Tendsto p (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 z) →
        D.Renders (fun n => v n (p n)) (a z)) ∧
      D.Renders (fun n => wCenter (v n)) (wCenter a) := by
  obtain ⟨u, hu⟩ := UL.exists_limC a
  let v (n) : C(Circle, D.Rack X Q) :=
    ⟨_, D.wMap_back.continuous.comp (u n).continuous⟩
  refine ⟨v, fun _ _ h => D.renders_via (hu h), ?_⟩
  exact (D.renders_via hu.wCenter).congr (.of_forall fun n =>
    D.wMap_back.map (u n) (v n) (fun _ => rfl))

private lemma across {I Z : Type*} [Nonempty Z] {l : Filter I} {p : I → Z → Prop}
    (h : ∀ f : I → Z, ∀ᶠ i in l, p i (f i)) : ∀ᶠ i in l, ∀ z, p i z := by
  filter_upwards [h (fun i => Classical.epsilon (fun z => ¬ p i z))] with i hi z
  by_contra he
  exact Classical.epsilon_spec (p := fun z => ¬ p i z) ⟨z, he⟩ hi

lemma both_circle (z : ℕ → D.ι → Circle) :
    ∃ p, Tendsto (fun n => D.rim (z n)) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 p) ∧
      Tendsto (fun i => z i.1 i.2) D.both (𝓝 p) := by
  let f := (hyperfilter ℕ).map (fun n => D.rim (z n))
  have h : Tendsto (fun n => D.rim (z n)) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 f.lim) := f.le_nhds_lim
  refine ⟨_, h, ?_⟩
  rw [tendsto_nhds]
  intro s hs hp
  change ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ᶠ i in D.w.U, z n i ∈ s
  filter_upwards [h.eventually (hs.eventually_mem hp)] with n hn
  exact (D.tendsto_rim _).eventually (hs.eventually_mem hn)

omit [Alphabet X] [Alphabet Q] in
lemma reel_boundary {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (a i j) :
    Continuous (fun z : Circle => (f z a).val i j) :=
  (hf.continuousOn a i j).comp_continuous continuous_subtype_val
    (by simp [mem_closedBall])

omit [Alphabet X] [Alphabet Q] in
lemma reel_one {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (z : Circle) (a) :
    (f z a).val.det = 1 := hf.det z (by simp [mem_closedBall]) a

lemma late_disk {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (a b : C(Circle, D.Room X Q))
    (ha : ∀ z, ∃ x t, a z = D.screen Q x t ∧ Soft (Q := Q) (D.bill x t))
    (hb : ∀ z : Circle, b z = D.turn (f z) (a z)) :
    D.turn (f 0) (wCenter a) = wCenter b := by
  obtain ⟨v, hv, hv₀⟩ := D.rolls a
  obtain ⟨w, hw, hw₀⟩ := D.rolls b
  rw [← dist_le_zero]
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto ((hv₀.turn _).dst hw₀)
  suffices E : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ z : D.ι → Circle,
      D.Plays (v n (D.rim z)) (w n (D.rim z)) (fun i => f (z i)) (ε/D.amp) by
    filter_upwards [E] with n hn
    rw [zero_add]
    exact (le_div_iff₀ D.amp_pos).mp (D.capped hf _ _ _ hn)
  apply across
  intro z
  obtain ⟨p, hp, hz⟩ := D.both_circle z
  obtain ⟨x, t, e, hs⟩ := ha p
  have v := hv _ _ hp
  have w := hw _ _ hp
  rw [hb] at w
  rw [e] at v w
  refine v.plays (g := fun i => f (z i.1 i.2)) w hs (fun a => ?_) (div_pos hε D.amp_pos)
  exact gentle_of_tendsto (reel_one hf _ _) (.of_forall fun _ => reel_one hf _ _)
    (fun i j => ((reel_boundary hf a i j).tendsto p).comp hz)

lemma diskCenter (t : ℝ) {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f)
    (u : C(Circle, D.A X)) (hu : ∀ z, Soft (Q := Q) (D.bill (u z) t)) :
    ∃ v : C(Circle, D.Room X Q), (∀ z : Circle, v z = D.turn (f z) (D.screen Q (u z) t)) ∧
      wCenter v = D.turn (f 0) (D.screen Q (wCenter u) t) := by
  let m := D.w_screen X Q t
  let a : C(Circle, D.Room X Q) := ⟨_, m.continuous.comp u.continuous⟩
  have cont : Continuous (fun z : Circle => D.turn (f z) (a z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have h : Tendsto (fun p : Circle => D.turn (f p) (a z)) (𝓝 z) (𝓝 (D.turn (f z) (a z))) :=
      soft_action D.turn D.turn_one D.turn_mul D.isometry_turn _ (hu z)
        (reel_one hf _) (fun _ => .of_forall fun _ => reel_one hf _ _)
        (fun x i j => (reel_boundary hf x i j).tendsto z)
    apply h.congr_dist
    simp only [(D.isometry_turn _).dist_eq]
    simpa using tendsto_const_nhds (x := a z) |>.dist (a.continuous.tendsto z)
  refine ⟨⟨_, cont⟩, fun _ => rfl, ?_⟩
  rw [m.map u a (fun _ => rfl)]
  exact (D.late_disk hf a _ (fun z => ⟨_, _, rfl, hu z⟩) (fun _ => rfl)).symm

/-! ## Assembly -/

def matrixAction : MatrixAction D.A D.P.k D.C where
  one_le_k := D.P.one_lt.le
  one_le_C := D.flame.one_le
  Room X _ Q _ _ _ := D.Room X Q
  screen Q _ _ _ x := D.screen Q x
  dist_screen_sq Q _ _ _ x := D.dist_screen_sq Q x
  w_screen X _ Q _ _ _ t := D.w_screen X Q t
  bill_eq _ _ _ := rfl
  turn := D.turn
  turn_one := D.turn_one
  turn_mul := D.turn_mul
  isometry_turn := D.isometry_turn
  w_turn := D.w_turn
  bill := D.bill
  bill_run := D.bill_run
  bill_wire := D.bill_wire
  bill_spectator := D.bill_spectator
  bill_pack_sq := D.bill_pack_sq
  bill_flipPair := D.bill_flipPair
  bill_anchor_uni := D.bill_anchor_uni
  bill_anchor_wave_sq := D.bill_anchor_wave_sq
  diskCenter := D.diskCenter
  thermal := D.thermal
  soft_tendsto _ _ hs _ hg _ hgg :=
    soft_action D.turn D.turn_one D.turn_mul D.isometry_turn _ hs hg
      (fun x => .of_forall fun i => hgg i x)
  pad R _ _ _ a := D.pad R a
  dist_pad_sq R _ _ _ a := D.dist_pad_sq R a
  w_pad _ _ _ _ _ _ R _ _ _ t := D.w_pad R t
  pad_turn := D.pad_turn
  pad_screen Q _ _ _ R _ _ _ x := D.pad_screen R Q x
  pad_bill_right Q _ _ _ _ _ _ _ x := D.pad_bill_right Q x
  mask _ _ _ _ _ _ _ _ _ h := D.mask h

end MatrixAction.Construction

theorem MatrixAction.Realization.of_estimates : MatrixAction.Realization where
  actionFamily te flame ctrl dial gauge tr :=
    ⟨MatrixAction.Construction.matrixAction ⟨_, _, _, _, _, _, _, te, flame, ctrl, dial, gauge, tr⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel

end
end

end
