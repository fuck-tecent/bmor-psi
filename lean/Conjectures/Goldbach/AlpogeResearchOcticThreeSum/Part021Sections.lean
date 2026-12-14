import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part009OrderTheory
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part012SourceFields
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part014Classification

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.SourceModels
section

/-!
# The two source models

Interface giving both (a) models from the classification and (b) realizations
of any specified source by an abstract curve function field.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

/-- A realization of source coordinates in the function field. -/
structure Model (O : Place F) (g : ℕ) (a b : K) where
  source : Source g a b
  genus_eq : genus F = g
  x : F
  y : F
  leading (j : ℕ) : Valid g j → Leading O j (term g j x y)
  reg_x {P} : P ≠ O → P.Reg x
  reg_y {P} : P ≠ O → P.Reg y
  eqn {P} : P ≠ O →
    (if g = 0 then P.res y = 0 else (P.res y)^2 = (P.res x)^3 + a*P.res x + b)
  lift {u v} : (if g = 0 then v = 0 else v^2 = u^3 + a*u + b) →
    ∃ P, P ≠ O ∧ P.res x = u ∧ P.res y = v
  inj {P Q} : P ≠ O → Q ≠ O → P.res x = Q.res x → P.res y = Q.res y → P = Q

variable {O : Place F} {g : ℕ} {a b : K}

section
variable [RiemannRochBounds] [IsCurve F]

private def line (a b : K) {x : F} (h : Leading O 1 x) : Model O 0 a b where
  source := .inl rfl
  genus_eq := h.genus_zero
  x := x
  y := 0
  leading n _ := by simpa [term] using h.pow n
  reg_x := h.reg
  reg_y _ := Place.reg_zero _
  eqn _ := by simp
  lift {u v} e := by
    obtain ⟨P, p, hp⟩ := h.exists_res (by decide) u
    have := (ite_eq_left rfl).mp e
    exact ⟨P, p, hp, by simp [this]⟩
  inj p q e _ := h.injective_one p q e

/-- Model from a cubic chart. -/
def CubicChart.model (s : CubicChart O) : Model O 1 s.a s.b where
  source := .inr ⟨rfl, s.smooth⟩
  genus_eq := s.genus_one
  x := s.x
  y := s.y
  leading _ h := s.leading_term (h.resolve_left (by decide))
  reg_x := s.leading_x.reg
  reg_y := s.leading_y.reg
  eqn p := ite_eq_right (by decide : (1:ℕ) ≠ 0) |>.mpr (s.res_equation p)
  lift h := s.exists_res _ _ ((ite_eq_right (by decide : (1:ℕ) ≠ 0)).mp h)
  inj := s.res_injective

theorem exists_model (h : g ≤ 1) (hg : genus F = g) (O : Place F) :
    ∃ a b, Nonempty (Model O g a b) := by
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · obtain ⟨x, hx⟩ := exists_line hg O
    exact ⟨0, 0, ⟨line _ _ hx⟩⟩
  · obtain ⟨s⟩ := exists_chart hg O
    exact ⟨_, _, ⟨s.model⟩⟩

theorem Model.valid_of_leading (M : Model O g a b) {n : ℕ} {z : F}
    (h : Leading O n z) : Valid g n := by
  by_cases e : n = 1
  · subst n
    exact .inl (M.genus_eq.symm.trans h.genus_zero)
  · exact .inr e

open Polynomial in
private lemma cubic_poles {x y : F} (eq : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b) (P : Place F) :
    2 * poles y P = 3 * poles x P := by
  let p := X^3 + Polynomial.C a * X + Polynomial.C b
  have eq' : y^2 = aeval x p := by simpa [p] using eq
  have deg : p.natDegree = 3 := by
    unfold p
    compute_degree!
  have h := congrArg (fun z => poles z P) eq'
  rw [poles_pow, poles_aeval, deg] at h
  simpa using h

private lemma cubic_model {x y : F}
    (sm : 4*a^3 + 27*b^2 ≠ 0) (eq : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b)
    (hx : Nonconstant x) (deg : fdeg x ≤ 2) :
    ∃ O : Place F, Nonempty (Model O 1 a b) := by
  obtain ⟨O, o⟩ := hx.exists_pole
  have low : O.ord x ≤ -2 := by
    have h := cubic_poles eq O
    rw [poles_apply_of_neg o] at h
    omega
  have px := (Leading.of_degree (n := 2) low deg (by decide)).poles_eq
  have py : poles y = Finsupp.single O 3 := by
    classical
    refine Finsupp.ext fun P => ?_
    have h := cubic_poles eq P
    rw [px, Finsupp.single_apply] at h
    rw [Finsupp.single_apply]
    split_ifs at h ⊢ <;> omega
  let s : CubicChart O := ⟨a, b, sm, x, y, eq, px, py⟩
  exact ⟨O, ⟨s.model⟩⟩

end

open scoped IntermediateField in
private lemma isCurve {x : F} (hx : Nonconstant x) (h : 1 ≤ Module.finrank K⟮x⟯ F) :
    IsCurve F :=
  ⟨x, hx, Module.finite_of_finrank_pos h⟩

theorem Source.realize [RiemannRochBounds] (h : Source g a b) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : IsCurve F)
      (O : Place F), Nonempty (Model O g a b) := by
  rcases h with rfl | ⟨rfl, sm⟩
  · obtain ⟨F, _, _, x, hx, hr⟩ := exists_line_field K
    change Nonconstant x at hx
    have := isCurve hx hr.ge
    obtain ⟨O, o⟩ := hx.exists_pole
    have lead : Leading O 1 x := .of_degree (by omega) (hx.fdeg_eq.trans hr).le (by decide)
    exact ⟨F, _, _, this, O, ⟨line a b lead⟩⟩
  · obtain ⟨F, _, _, x, y, hx, eq, lo, hi⟩ := exists_cubic_field a b
    change Nonconstant x at hx
    have := isCurve hx lo
    exact ⟨F, _, _, this, cubic_model sm eq hx (hx.fdeg_eq.trans_le hi)⟩

namespace Model

open scoped Classical

variable (M : Model O g a b)

/-- The point code corresponding to a place. -/
def point (P : Place F) : Fin 3 → K :=
  if P = O then 0 else ![1, P.res M.x, P.res M.y]

lemma on_iff (q : Fin 3 → K) :
    On g a b q ↔ ∃ P, M.point P = q := by
  constructor
  · rintro (rfl | ⟨q0, eq⟩)
    · exact ⟨O, by simp [point]⟩
    obtain ⟨P, p, x, y⟩ := M.lift eq
    refine ⟨P, ?_⟩
    rw [point, ite_eq_right p]
    funext i
    fin_cases i
    · exact q0.symm
    · exact x
    · exact y
  · rintro ⟨P, rfl⟩
    unfold point
    split
    · exact .inl rfl
    · exact .inr ⟨rfl, M.eqn (by assumption)⟩

lemma point_inj : Function.Injective M.point := by
  intro P Q e
  unfold point at e
  split_ifs at e with p q q
  · exact p.trans q.symm
  · exact (zero_ne_one (α := K) (congrFun e 0)).elim
  · exact (zero_ne_one (α := K) (congrFun e.symm 0)).elim
  · exact M.inj p q (congrFun e 1) (congrFun e 2)

end Model
end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.LocalFrames
section

/-!
# Local frames for a divisor
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

/-- Local equations, used to express section evaluations in local frames. -/
structure Frame (D : Divisor F) where
  u : Place F → F
  ne (P) : u P ≠ 0
  ord (P) : P.ord (u P) = D P

namespace Frame

variable {D : Divisor F} (T : Frame D) {f : F}

theorem exists_frame (D : Divisor F) : Nonempty (Frame D) :=
  ⟨⟨fun P => (P.exists_ord_eq (D P)).choose,
    fun P => (P.exists_ord_eq _).choose_spec.1,
    fun P => (P.exists_ord_eq _).choose_spec.2⟩⟩

theorem ord_mul (P : Place F) (hf : f ≠ 0) :
    P.ord (T.u P * f) = D P + P.ord f := by
  rw [P.ord_mul (T.ne P) hf, T.ord]

theorem reg (P : Place F) (hf : f ∈ space D) : P.Reg (T.u P * f) := by
  by_cases h : f = 0
  · simp [h]
  rw [Place.Reg, T.ord_mul P h]
  have := (mem_space h).mp hf P
  omega

/-- Evaluation (intended for functions in the space). -/
def eval (P : Place F) (f : F) : K := P.res (T.u P * f)

theorem eval_zero (P : Place F) : T.eval P 0 = 0 := by simp [eval]

variable [DivisorTheory] [IsCurve F]

theorem eval_ne_zero (P : Place F) (hf : f ≠ 0) :
    T.eval P f ≠ 0 ↔ -P.ord f = D P := by
  rw [eval, P.res_ne_zero_iff, and_iff_right (mul_ne_zero (T.ne P) hf), T.ord_mul P hf]
  omega

open Filter in
theorem eventually_eval (hf : f ≠ 0) :
    ∀ᶠ P : Place F in cofinite, T.eval P f ≠ 0 := by
  have d : ∀ᶠ P : Place F in cofinite, D P = 0 :=
    (D.support.finite_toSet).subset (fun _ h => Finsupp.mem_support_iff.mpr h)
  filter_upwards [eventually_ord_eq_zero f, d] with P hp hd
  rw [T.eval_ne_zero P hf, hp, hd, neg_zero]

theorem exists_eval_iff :
    (∃ P, T.eval P f ≠ 0) ↔ f ≠ 0 := by
  constructor
  · rintro ⟨P, h⟩ rfl
    exact h (T.eval_zero P)
  · intro h
    exact (T.eventually_eval h).exists

theorem all_zero_iff :
    (∀ P, T.eval P f = 0) ↔ f = 0 := by
  simpa using not_congr (T.exists_eval_iff (f := f))

theorem eval_smul (P : Place F) (c : K) (hf : f ∈ space D) :
    T.eval P (c • f) = c * T.eval P f := by
  unfold eval
  rw [Algebra.smul_def, mul_left_comm, P.res_mul (P.reg_algebraMap _) (T.reg P hf),
    P.res_algebraMap]

theorem eval_sum (P : Place F) {ι : Type*} [Fintype ι] (f : ι → F) (hf : ∀ i, f i ∈ space D) :
    T.eval P (∑ i, f i) = ∑ i, T.eval P (f i) := by
  unfold eval
  rw [Finset.mul_sum]
  exact P.res_sum (fun i _ => T.reg P (hf i))

theorem eval_ratio {P : Place F} {g : F}
    (hf : f ∈ space D) (ne : T.eval P g ≠ 0) :
    P.Reg (f/g) ∧ P.res (f/g) = T.eval P f / T.eval P g := by
  have og := (P.res_ne_zero_iff.mp ne).2
  have r := T.reg P hf
  rw [← mul_div_mul_left _ _ (T.ne P)]
  refine ⟨?_, P.res_div r og.le⟩
  rw [div_eq_mul_inv]
  exact P.reg_mul r (P.reg_inv_iff.mpr og.le)

end Frame
end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Sections
section

/-!
# Section presentations for a model

The terms in the test span the appropriate Riemann space and evaluation in
the test agrees with section evaluation, including at infinity.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

namespace Model

open scoped Classical
open Finsupp (single)

variable {O : Place F} {g : ℕ} {a b : K} (M : Model O g a b) {m : ℕ}

private def basisFn (j : ℕ) : F :=
  if Valid g j then term g j M.x M.y else 0

private lemma basis_mem (j : Fin (m+1)) :
    M.basisFn j ∈ space (single O (m:ℤ)) := by
  unfold basisFn
  split
  · rename_i h
    exact below_iff.mp ((M.leading _ h).toBelow.mono (Nat.le_of_lt_succ j.isLt))
  · exact zero_mem _

/-- Function represented by section coefficients. -/
def sectionFn (s : Fin (m+1) → K) : F :=
  ∑ j, s j • M.basisFn j

lemma section_mem (s : Fin (m+1) → K) :
    M.sectionFn s ∈ space (single O (m:ℤ)) :=
  Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ (s j) (M.basis_mem j))

section
variable [RiemannRochBounds] [IsCurve F]

/-- The Riemann space is spanned by the valid terms. -/
lemma spans (S : Submodule K F)
    (h : ∀ j ≤ m, Valid g j → term g j M.x M.y ∈ S)
    {f : F} (hf : Below O m f) : f ∈ S := by
  induction m generalizing f with
  | zero =>
    obtain ⟨c, rfl⟩ := constant_of_reg hf.reg_all
    have one : (1:F) ∈ S := by
      simpa [term] using h 0 le_rfl (.inr (by decide))
    simpa [Algebra.smul_def] using S.smul_mem c one
  | succ n ih =>
    specialize @ih (fun j l => h j (Nat.le_succ_of_le l))
    by_cases lead : Leading O (n+1) f
    · have v := M.valid_of_leading lead
      obtain ⟨c, hc⟩ := hf.cancel (M.leading _ v)
      rw [← Algebra.smul_def] at hc
      simpa using S.add_mem (ih hc) (S.smul_mem c (h _ le_rfl v))
    · exact ih (hf.drop lead)

lemma exists_section {f : F} (hf : f ∈ space (single O (m:ℤ))) :
    ∃ s : Fin (m+1) → K, M.sectionFn s = f := by
  apply (Submodule.mem_span_range_iff_exists_fun K
    (v := fun j : Fin (m+1) => M.basisFn j)).mp
  refine M.spans _ ?_ (below_iff.mpr hf)
  intro j l v
  exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le l⟩, ite_eq_left v⟩

end

private lemma frame_exists (m : ℕ) :
    ∃ T : Frame (single O (m:ℤ)), (∀ P, P ≠ O → T.u P = 1) ∧
      (Valid g m → T.u O * term g m M.x M.y = 1) := by
  obtain ⟨z, ne, ord, norm⟩ :
      ∃ z, z ≠ 0 ∧ O.ord z = m ∧ (Valid g m → z * term g m M.x M.y = 1) := by
    by_cases v : Valid g m
    · have lead := M.leading _ v
      exact ⟨_, inv_ne_zero lead.ne, by rw [O.ord_inv, lead.ord, neg_neg],
        fun _ => inv_mul_cancel₀ lead.ne⟩
    · obtain ⟨z, z0, zo⟩ := O.exists_ord_eq m
      exact ⟨z, z0, zo, fun h => (v h).elim⟩
  let T : Frame (single O (m:ℤ)) := {
    u P := if O = P then z else 1
    ne P := by split; exact ne; exact one_ne_zero
    ord P := by rw [Finsupp.single_apply]; split; subst P; exact ord; exact P.ord_one }
  exact ⟨T, fun _ p => ite_eq_right (Ne.symm p), by simpa [T]⟩

variable [DivisorTheory] [IsCurve F]

private lemma eval_basis (T : Frame (single O (m:ℤ)))
    (aff : ∀ P, P ≠ O → T.u P = 1)
    (norm : Valid g m → T.u O * term g m M.x M.y = 1)
    (P : Place F) (j : ℕ) :
    T.eval P (M.basisFn j) = wt g m j (M.point P) := by
  by_cases v : Valid g j
  · rw [basisFn, ite_eq_left v, wt, ite_eq_left v]
    by_cases p : P = O
    · subst P
      rw [point, ite_eq_left rfl, ite_eq_left (by rfl)]
      split
      · subst j
        rw [Frame.eval, norm v, O.res_one]
      · have lead := M.leading _ v
        by_contra ne
        have := (T.eval_ne_zero O lead.ne).mp ne
        rw [lead.ord, Finsupp.single_eq_same] at this
        omega
    · rw [point, ite_eq_right p, ite_eq_right (by simp),
        Frame.eval, aff P p, one_mul]
      change _ = term g j (P.res M.x) (P.res M.y)
      unfold term
      split
      · rw [P.res_pow]
      split
      · rw [P.res_pow]
      · rw [P.res_mul (P.reg_pow (M.reg_x p) _) (M.reg_y p), P.res_pow]
  · rw [basisFn, ite_eq_right v, wt, ite_eq_right v, T.eval_zero]

/-- There is a system of frames in which evaluation matches the first-order rule. -/
lemma exists_frame (m : ℕ) :
    ∃ T : Frame (single O (m:ℤ)), ∀ P (s : Fin (m+1) → K),
      T.eval P (M.sectionFn s) = ev g s (M.point P) := by
  obtain ⟨T, aff, norm⟩ := M.frame_exists m
  refine ⟨T, fun P s => ?_⟩
  rw [sectionFn, T.eval_sum, ev]
  · apply Finset.sum_congr rfl
    intro j _
    rw [T.eval_smul P _ (M.basis_mem j), M.eval_basis T aff norm]
  · exact fun j => Submodule.smul_mem _ _ (M.basis_mem j)

end Model
end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end
