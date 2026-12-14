import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part002PumpBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part075MaskCost

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Weyl
section

/-!
# Weyl decomposition on joint clocks

Characterization (over infinite domains) of filtered matrices by ordinary Weyl terms on the
finite masks. A term is a Hasse derivative of multi-order `a`, followed
by multiplication by the monomial of multi-degree `b`.

In this decomposition the coefficient of a term is simply read off
in the symbol's constant row. The flags limit the derivative orders,
and the degree rise condition limits `b-a`; the derivative can be
taken within the input mask. Thus no quotient or boundary corrections
are needed in the calculus.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*} {A B : Clock I C Y} {q : I → ℕ}

open Classical in
/-- Matrix entries: an input monomial `e` contributes only for
`a ≤ e` and then to `e - a + b`.

For well-formed rise this destination always exists. -/
def weyl (R : Type*) [CommSemiring R] (a : A.Idx) (b : B.Idx) :
    Matrix B.Idx A.Idx R :=
  Matrix.of fun d e ↦ if e.val + b.val = d.val + a.val then e.val.choose a.val else 0

/-- The allowed terms. -/
structure WeylOK (q : I → ℕ) (a : A.Idx) (b : B.Idx) : Prop where
  rise : RiseRel b a
  bound i c : flag i c a.val ≤ q i

section
variable [CommSemiring R]

theorem weyl_apply (a : A.Idx) (b : B.Idx) (d : B.Idx) (e : A.Idx)
    [Decidable (e.val + b.val = d.val + a.val)] :
    weyl R a b d e =
      if e.val + b.val = d.val + a.val then (e.val.choose a.val : R) else 0 := by
  simp [weyl]

theorem weyl_map [CommSemiring S] (a : A.Idx) (b : B.Idx) (f : R →+* S) :
    (weyl R a b).map f = weyl S a b := by
  classical
  exact Matrix.ext fun d e ↦ by simp [weyl_apply, apply_ite f]

variable {a : A.Idx} {b : B.Idx}

theorem of_weyl_ne {d : B.Idx} {e : A.Idx} (hne : weyl R a b d e ≠ 0) :
    ∃ m, e.val = a.val + m ∧ d.val = b.val + m := by
  classical
  rw [weyl_apply] at hne
  split at hne
  · rename_i he
    have hle : a.val ≤ e.val := by
      by_contra h
      rw [Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero] at hne
      contradiction
    obtain ⟨m, hm⟩ := exists_add_of_le hle
    refine ⟨m, hm, add_right_cancel (b := a.val) ?_⟩
    rw [← he, hm]
    ac_rfl
  · contradiction

theorem weyl_rise (hr : RiseRel b a) : Routed RiseRel (weyl R a b) := by
  intro d e hne
  obtain ⟨m, he, hd⟩ := of_weyl_ne hne
  rw [RiseRel, hd, he, RiseOK.add_iff]
  exact hr

theorem weyl_drop (h : WeylOK q a b) : Routed (DropRel q) (weyl R a b) := by
  intro d e hne
  obtain ⟨m, he, hd⟩ := of_weyl_ne hne
  intro i c
  rw [hd, he, map_add, map_add]
  have := h.bound i c
  omega

end

/-! ## Polynomial output probes -/

variable [Fintype I] [Fintype C] [Fintype Y]

section
variable [CommSemiring R]

/-- Evaluate the polynomial output at a point. -/
def probe (u : Alphabet I C Y → R) (F : Matrix B.Idx A.Idx R) (e : A.Idx) : R :=
  (B.shift u * F) 0 e

theorem probe_poly (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ d, monomial d.val (F d e) := by
  rw [probe, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [shift_zero_row, monoEval_X, Matrix.map_apply, mul_comm, C_mul_monomial, mul_one]

theorem coeff_probe (F : Matrix B.Idx A.Idx R) (d : B.Idx) (e : A.Idx) :
    coeff d.val (probe X (F.map MvPolynomial.C) e) = F d e := by
  classical
  rw [probe_poly]
  simp [coeff_sum, coeff_monomial, Idx.val_injective.eq_iff]

theorem probe_sum {ι : Type*} (u : Alphabet I C Y → R)
    (s : Finset ι) (F : ι → Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe u (∑ i ∈ s, F i) e = ∑ i ∈ s, probe u (F i) e := by
  simp only [probe, Matrix.mul_sum, Matrix.sum_apply]

theorem probe_smul (u : Alphabet I C Y → R)
    (c : R) (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe u (c • F) e = c * probe u F e := by
  rw [probe, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, probe]

theorem probe_weyl (u : Alphabet I C Y → R) {a : A.Idx} {b : B.Idx}
    (hr : RiseRel b a) (e : A.Idx) :
    probe u (weyl R a b) e = monoEval b.val u * A.shift u a e := by
  classical
  rw [probe, Matrix.mul_apply]
  by_cases hle : a.val ≤ e.val
  · have r : RiseOK B A (b.val + (e.val - a.val)) e.val := by
      simpa only [add_tsub_cancel_of_le hle] using
        (RiseOK.add_iff (f := e.val - a.val)).mpr hr
    let d : B.Idx := ⟨_, r.allows e.mem⟩
    have he : e.val + b.val = d.val + a.val := by
      change _ = b.val + (e.val - a.val) + a.val
      rw [add_assoc, tsub_add_cancel_of_le hle, add_comm]
    rw [Finset.sum_eq_single d]
    · rw [shift_zero_row, weyl_apply, ite_eq_left he, shift_apply,
        show d.val = b.val + (e.val - a.val) from rfl, monoEval_add]
      ac_rfl
    · intro d' _ hne
      have hn : e.val + b.val ≠ d'.val + a.val :=
        fun he' ↦ hne (Idx.val_injective (add_right_cancel (he'.symm.trans he)))
      rw [weyl_apply, ite_eq_right hn, mul_zero]
    · simp
  · rw [shift_eq_zero _ _ hle, mul_zero]
    apply Finset.sum_eq_zero
    intro d _
    rw [weyl_apply, Finsupp.choose_eq_zero_iff.mpr hle, Nat.cast_zero, ite_self, mul_zero]

end

section
variable [CommRing R] {a : A.Idx} {b : B.Idx}

theorem probe_center_weyl (u v : Alphabet I C Y → R)
    (hr : RiseRel b a) (e : A.Idx) :
    probe u (center v (weyl R a b)) e = monoEval b.val (u + v) * A.shift u a e := by
  rw [probe, center, ← Matrix.mul_assoc, ← Matrix.mul_assoc, shift_mul, Matrix.mul_apply]
  calc
    _ = ∑ c, (monoEval b.val (u + v) * A.shift (u + v) a c) * A.shift (-v) c e :=
      Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) (probe_weyl _ hr c)
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, shift_mul, add_neg_cancel_right]

theorem filtered_weyl (h : WeylOK q a b) : Filtered q (weyl R a b) where
  rise := weyl_rise h.rise
  drop v := by
    intro d e hne
    change center v _ d e ≠ 0 at hne
    rw [← coeff_probe (center _ _) d e, center_map, weyl_map, probe_center_weyl _ _ h.rise] at hne
    by_cases hle : a.val ≤ e.val
    · rw [shift_apply, monoEval_X, ← mul_assoc, ← mem_support_iff] at hne
      obtain ⟨c, -, f, hf, hd⟩ := mem_support_mul hne
      rw [eq_of_mem_support_monomial hf] at hd
      have he := tsub_add_cancel_of_le hle
      generalize e.val - a.val = m at hd he
      intro i z
      rw [← hd, ← he, map_add, map_add]
      have := h.bound i z
      omega
    · rw [shift_eq_zero _ _ hle, mul_zero, coeff_zero_apply] at hne
      contradiction

/-! ## Analysis -/

variable {F : Matrix B.Idx A.Idx R}

theorem probe_symbol (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ a, symbol F 0 a * A.shift X a e := by
  rw [← Matrix.mul_apply, symbol, center_mul_shift, probe]

theorem symbol_zero_row (F : Matrix B.Idx A.Idx R) (a : A.Idx) :
    symbol F 0 a =
    ∑ c : A.Idx, ∑ d : B.Idx, monomial d.val (F d c) * A.shift (-X) c a := by
  rw [symbol, center, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun c _ ↦ by rw [← Finset.sum_mul, ← probe_poly, probe])

theorem shift_neg_X (A : Clock I C Y) (c a : A.Idx) :
    A.shift (-X) c a =
      monomial (a.val - c.val) (A.shift (fun _ ↦ (-1 : R)) c a) := by
  let v : Alphabet I C Y → R := fun _ ↦ -1
  have he : -X = (MvPolynomial.C ∘ v) * X := funext fun x ↦ by simp [v]
  rw [he, shift_apply, monoEval_mul, monoEval_X, Function.comp_def,
    ← map_monoEval, C_mul_monomial, mul_one,
    ← map_natCast MvPolynomial.C, C_mul_monomial, shift_apply]

theorem symbol_support_rise (h : Routed RiseRel F) {a : A.Idx} {e : Mon I C Y}
    (he : e ∈ (symbol F 0 a).support) : RiseOK B A e a.val := by
  rw [symbol_zero_row] at he
  obtain ⟨c, -, he⟩ := mem_support_sum he
  obtain ⟨d, -, he⟩ := mem_support_sum he
  have hF : F d c ≠ 0 := by
    intro hn
    rw [hn, map_zero, zero_mul] at he
    simp at he
  have hle : c.val ≤ a.val := by
    by_contra hn
    rw [shift_eq_zero _ _ hn, mul_zero] at he
    simp at he
  rw [shift_neg_X, monomial_mul_monomial] at he
  rw [eq_of_mem_support_monomial he]
  simpa only [add_tsub_cancel_of_le hle] using
    (RiseOK.add_iff (f := a.val - c.val)).mpr (h hF)

def weylCoeff (F : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) : R :=
  coeff b.val (symbol F 0 a)

theorem symbol_weylCoeff (h : Routed RiseRel F) (a : A.Idx) :
    symbol F 0 a = ∑ b : B.Idx, monomial b.val (weylCoeff F a b) :=
  (sum_monomial_coeff_on Idx.val Idx.val_injective _
    (fun _ he ↦ ⟨⟨_, (symbol_support_rise h he).allows a.mem⟩, rfl⟩)).symm

theorem rise_of_weylCoeff (h : Routed RiseRel F) (hne : weylCoeff F a b ≠ 0) :
    RiseRel b a :=
  symbol_support_rise h (mem_support_iff.mpr hne)

theorem Filtered.ok [Infinite R] [IsDomain R] (h : Filtered q F) (hne : weylCoeff F a b ≠ 0) :
    WeylOK q a b where
  rise := rise_of_weylCoeff h.rise hne
  bound i c := by
    have hs : symbol F 0 a ≠ 0 := by
      intro hz
      exact hne (by rw [weylCoeff, hz, coeff_zero_apply])
    simpa using h.drop_symbol hs i c

theorem mapMat_smul {m n : Type*} [CommRing S] (f : R →+* S) (r : R) (M : Matrix m n R) :
    (r • M).map f = f r • M.map f :=
  Matrix.ext fun i j ↦ map_mul f r (M i j)

private theorem probe_term (h : Routed RiseRel F) (a : A.Idx) (b : B.Idx) (e : A.Idx) :
    probe X ((weylCoeff F a b • weyl R a b).map MvPolynomial.C) e =
      monomial b.val (weylCoeff F a b) * A.shift X a e := by
  by_cases hz : weylCoeff F a b = 0
  · rw [hz, zero_smul, Matrix.map_zero _ (map_zero _), probe, Matrix.mul_zero,
      Matrix.zero_apply, map_zero, zero_mul]
  rw [mapMat_smul, probe_smul, weyl_map, probe_weyl _ (rise_of_weylCoeff h hz),
    monoEval_X, ← mul_assoc, C_mul_monomial, mul_one]

/-- Weyl reconstruction. Supporting the coefficients in-mask just
requires degree-rise limits. Drop further limits derivative orders
(`Filtered.ok`). -/
theorem sum_weyl (h : Routed RiseRel F) :
    ∑ a, ∑ b, weylCoeff F a b • weyl R a b = F := by
  apply Matrix.ext
  intro d e
  refine (coeff_probe _ d e).symm.trans (Eq.trans ?_ (coeff_probe F d e))
  simp only [Bridge.mapMat_sum, probe_sum, probe_term h]
  rw [probe_symbol]
  simp only [symbol_weylCoeff h, Finset.sum_mul]

/-! ## A retraction onto the filtered matrices -/

open Classical in
def project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) : Matrix B.Idx A.Idx R :=
  ∑ a, ∑ b, if WeylOK q a b then weylCoeff F a b • weyl R a b else 0

theorem filtered_project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) : Filtered q (project q F) := by
  unfold project
  refine .sum fun a _ ↦ .sum fun b _ ↦ ?_
  split
  · rename_i h
    exact (filtered_weyl h).smul _
  · exact .zero

theorem Filtered.project_eq [Infinite R] [IsDomain R] (h : Filtered q F) :
    project q F = F := by
  refine Eq.trans ?_ (sum_weyl h.rise)
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rfl
  · rename_i hn
    rw [not_ne_iff.mp (mt h.ok hn), zero_smul]

theorem symbol_map [CommRing S] (F : Matrix B.Idx A.Idx R) (f : R →+* S) :
    symbol (F.map f) = (symbol F).map (map f) := by
  rw [symbol, symbol, center_map, show map f ∘ X = (X : Alphabet I C Y → _) from
    funext fun _ ↦ map_X _ _]
  exact congrArg (center X) (Matrix.ext fun i j ↦ (map_C f (F i j)).symm)

theorem weylCoeff_map [CommRing S] (F : Matrix B.Idx A.Idx R)
    (f : R →+* S) (a : A.Idx) (b : B.Idx) :
    weylCoeff (F.map f) a b = f (weylCoeff F a b) := by
  rw [weylCoeff, symbol_map, Matrix.map_apply, coeff_map_apply, weylCoeff]

theorem project_map [CommRing S] (q : I → ℕ) (F : Matrix B.Idx A.Idx R) (f : R →+* S) :
    project q (F.map f) = (project q F).map f := by
  simp only [project, weylCoeff_map, Bridge.mapMat_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [mapMat_smul, weyl_map]
  · rw [Matrix.map_zero _ (map_zero _)]

theorem symbol_sub (F G : Matrix B.Idx A.Idx R) :
    symbol (F - G) = symbol F - symbol G := by
  simp only [symbol, center, Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul]

theorem weylCoeff_sub (F G : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) :
    weylCoeff (F - G) a b = weylCoeff F a b - weylCoeff G a b := by
  simp only [weylCoeff, symbol_sub, Matrix.sub_apply, coeff_sub]

theorem project_sub (q : I → ℕ) (F G : Matrix B.Idx A.Idx R) :
    project q (F - G) = project q F - project q G := by
  simp only [project, weylCoeff_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [sub_smul]
  · rw [sub_zero]

end

/-! ## Norms -/

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- An upper bound on the cost of bounded translations and Weyl terms. -/
def overhead (A : Clock I C Y) : ℝ := Fintype.card A.Idx * 2 ^ A.order

theorem overhead_nonneg (A : Clock I C Y) : 0 ≤ A.overhead := by
  unfold overhead
  positivity

variable [SeminormedCommRing R] [NormOneClass R]

theorem norm_shift_le_overhead (A : Clock I C Y)
    {u : Alphabet I C Y → R} (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖A.shift u‖ ≤ A.overhead := by
  rw [overhead, ← one_add_one_eq_two]
  exact norm_shift_le _ zero_le_one hu

theorem norm_weyl (a : A.Idx) (b : B.Idx) : ‖weyl R a b‖ ≤ A.overhead := by
  classical
  refine Matrix.opNorm_le_card (by positivity) fun d e ↦ ?_
  rw [weyl_apply]
  split
  · rw [← nsmul_one]
    refine norm_nsmul_le.trans ?_
    rw [norm_one, mul_one]
    exact_mod_cast (Finsupp.choose_le_two_pow ..).trans
      (Nat.pow_le_pow_right (by decide) e.degree_le)
  · rw [norm_zero]; positivity

theorem norm_symbol (F : Matrix B.Idx A.Idx R) :
    ‖symbol F‖ ≤ B.overhead * ‖F‖ * A.overhead := by
  have h : ‖F.map (MvPolynomial.C (σ := Alphabet I C Y))‖ ≤ ‖F‖ :=
    Matrix.opNorm_map_le _ _ fun _ ↦ by simp
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul
      ((Matrix.linfty_opNorm_mul ..).trans
        (mul_le_mul (norm_shift_le_overhead _ (by simp)) h
          (norm_nonneg _) (overhead_nonneg _)))
      (norm_shift_le_overhead _ (by simp)) (norm_nonneg _)
      (mul_nonneg (overhead_nonneg _) (norm_nonneg _)))

theorem norm_weylCoeff (F : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) :
    ‖weylCoeff F a b‖ ≤ B.overhead * ‖F‖ * A.overhead :=
  (norm_coeff_le ..).trans (((symbol F).entry_le_opNorm ..).trans (norm_symbol F))

def projectCost (A B : Clock I C Y) : ℝ :=
  Fintype.card A.Idx * (Fintype.card B.Idx * (B.overhead * A.overhead * A.overhead))

theorem projectCost_nonneg (A B : Clock I C Y) : 0 ≤ projectCost A B := by
  unfold projectCost overhead
  positivity

theorem norm_project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) :
    ‖project q F‖ ≤ projectCost A B * ‖F‖ := by
  rw [projectCost, mul_assoc, mul_assoc (Fintype.card B.Idx : ℝ),
    show B.overhead * A.overhead * A.overhead * ‖F‖ =
      B.overhead * ‖F‖ * A.overhead * A.overhead by ac_rfl]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro a _
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro b _
  split
  · exact (norm_smul_le ..).trans (mul_le_mul (norm_weylCoeff F a b)
      (norm_weyl a b) (norm_nonneg _) (by unfold overhead; positivity))
  · rw [norm_zero]; unfold overhead; positivity

/-! ## Comparison with seed operators -/

open Seed

theorem shift_prod {P : Type} [CommSemiring P] (u : Alphabet I C Y → P)
    (d e : A.Idx) :
    A.shift u d e = ∏ x, pascal (u x) (d.val x) (e.val x) := by
  classical
  rw [shift_eq, aff_apply, coeff_monoEval_affine_shift_prod]
  rfl

/-- Weyl term after translation: exact product formula with no truncation. -/
theorem weyl_shift_apply {P : Type} [CommSemiring P] (a : A.Idx) (b : B.Idx)
    (u : Alphabet I C Y → P) (d : B.Idx) (e : A.Idx) :
    (weyl P a b * A.shift u) d e =
      ∏ x, op (u x) (a.val x) (b.val x) (d.val x) (e.val x) := by
  classical
  rw [Matrix.mul_apply]
  by_cases hle : b.val ≤ d.val
  · let m := d.val - b.val + a.val
    have hm : m + b.val = d.val + a.val := by
      rw [show m = d.val - b.val + a.val from rfl, add_right_comm, tsub_add_cancel_of_le hle]
    have hw (f : A.Idx) : weyl P a b d f =
        if f.val = m then (f.val.choose a.val : P) else 0 := by
      simp only [weyl_apply, ← hm, add_left_inj]
    have hop (x) : op (u x) (a.val x) (b.val x) (d.val x) (e.val x) =
        ((m x).choose (a.val x) : P) * pascal (u x) (m x) (e.val x) := by
      rw [op, ite_eq_left (hle x)]
      simp [m]
    simp only [hop]
    by_cases hin : A.Allows m
    · rw [Finset.sum_eq_single (⟨m, hin⟩ : A.Idx)]
      · rw [hw, ite_eq_left rfl, shift_prod, Finsupp.choose_fintype, Nat.cast_prod,
          Finset.prod_mul_distrib]
      · intro f _ hf
        rw [hw, ite_eq_right (fun he ↦ hf (Idx.val_injective he)), zero_mul]
      · simp
    · rw [Finset.sum_eq_zero]
      · obtain ⟨x, hx⟩ := not_forall.mp (mt e.mem.mono hin)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        rw [pascal, Nat.choose_eq_zero_of_lt (lt_of_not_ge hx), Nat.cast_zero, zero_mul, mul_zero]
      intro f _
      have hne : f.val ≠ m := fun he ↦ hin (he ▸ f.mem)
      rw [hw, ite_eq_right hne, zero_mul]
  · rw [Finset.sum_eq_zero]
    · obtain ⟨x, hx⟩ := not_forall.mp hle
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [op, ite_eq_right hx]
    intro f _
    rw [show weyl P a b d f = 0 from by
      by_contra hn
      obtain ⟨m, -, he⟩ := of_weyl_ne hn
      exact hle (he ▸ le_self_add), zero_mul]

end OAI.NumberTheory.Transcendence.CurvePeriods.Clock

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Joint
section

/-!
# Joint clocks on the bend

On the high side of the bridge we must implement a given choice
of scalar and slow-clock operator. We pack both into a joint clock,
forming the desired operator by a Weyl term after translation.

At low, resulting joint operators between particular gauge frames
must be realizable using a resource: the **next** scalar seed,
and some slow-clock space (only slightly larger than the original).
The linear condition `Covered` will let us check such realizability.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Filter MvPolynomial

/-! ## Packing clocks -/

variable {L : ℕ}

section
variable (p : Pace L) (Y : Type)

abbrev K₀ := (aMask p Y).Idx
abbrev K₁ := (cMask p Y).Idx
abbrev Alpha (L : ℕ) (Y : Type) := Alphabet (Samples L) (Cells L) Y
abbrev S₀ := (scalarShape p 0).A
abbrev S₁ := (scalarShape p 0).C
abbrev Key (s : ℕ) := (scalarShape p s).B
abbrev Env [Fintype Y] := (i : Samples L) → Simplex Y ((cMask p Y).total i)
end

variable {p : Pace L} {Y : Type}

def s₀ (k : K₀ p Y) : S₀ p :=
  fun c i ↦ ⟨_, (k.scalar_le i c).trans_lt (Nat.sub_lt (p.D_pos i) Nat.one_pos)⟩

def s₁ (k : K₁ p Y) : S₁ p :=
  fun c i ↦ ⟨_, (k.scalar_le i c).trans_lt (Nat.sub_lt (Dplus_pos p i) Nat.one_pos)⟩

section
variable [Fintype Y]

theorem slow_le {A : StageClock L Y} (k : A.Idx) (i) :
    ∑ y, k.val (.inr y, i) ≤ A.total i := by
  have h := k.total_le i
  rw [totalGrade_eq_sum, Fintype.sum_sum_type] at h
  exact (Nat.le_add_left ..).trans h

def y₀ (k : K₀ p Y) : Env p Y :=
  fun i ↦ ⟨_, (slow_le k i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩

def y₁ (k : K₁ p Y) : Env p Y :=
  fun i ↦ ⟨_, slow_le k i⟩

theorem card_K₀ (p : Pace L) (Y : Type) [Fintype Y] :
    Fintype.card (K₀ p Y) ≤ Fintype.card (S₀ p × Env p Y) := by
  apply Fintype.card_le_of_injective (fun k ↦ (s₀ k, y₀ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y, i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h

theorem card_K₁ (p : Pace L) (Y : Type) [Fintype Y] :
    Fintype.card (K₁ p Y) ≤ Fintype.card (S₁ p × Env p Y) := by
  apply Fintype.card_le_of_injective (fun k ↦ (s₁ k, y₁ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y, i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h

/-- Assemble a joint monomial. -/
def pack (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) : Alpha L Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | (.inl c, i) => x c i
    | (.inr j, i) => y i j

theorem pack_total (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (i) :
    totalGrade i (pack x y) = (∑ c, x c i) + ∑ j, y i j := by
  rw [totalGrade_eq_sum, Fintype.sum_sum_type]; rfl

@[simp] theorem pack_inl (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (c i) :
    pack x y (.inl c, i) = x c i := rfl

@[simp] theorem pack_inr (x : Cells L → Samples L → ℕ) (y : Samples L → Y → ℕ) (j i) :
    pack x y (.inr j, i) = y i j := rfl

def pack₀ (x : S₀ p) (y : SlowMono p Y) : K₀ p Y where
  val := pack (fun c i ↦ x c i) (fun i ↦ (y i).val)
  mem := by
    rintro i (_|c)
    · rw [grade_none, pack_total, add_comm]
      apply Nat.add_le_add (y i).bound
      simpa [Cells] using Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) ↦ (x c i).isLt.le)
    · exact Nat.le_sub_one_of_lt (x c i).isLt

def pack₁ (x : S₁ p) (y : SlowMono p Y) : K₁ p Y where
  val := pack (fun c i ↦ x c i) (fun i ↦ (y i).val)
  mem := by
    rintro i (_|c)
    · rw [grade_none, pack_total, add_comm]
      apply Nat.add_le_add (y i).bound
      have h : Dplus p i ≤ 3 * p.D i :=
        (Dplus_le p i).trans (Nat.mul_le_mul_right _ (by decide))
      rw [mul_comm 3, mul_assoc]
      simpa [Cells] using Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ (x c i).isLt.le.trans h
    · exact Nat.le_sub_one_of_lt (x c i).isLt

end

/-! ## Splitting the translations -/

abbrev Offsets (L s : ℕ) := Cells L → Offset L s

variable {n : Type} {s : ℕ}

def offsets (o : Key p s) : Offsets L s := fun c ↦ (o c).1

def jump (e : n ↪ Lane L) (ω : Offsets L s) : Jump L s n := fun c j ↦ ω c (e j)

variable [Fintype n]

section
variable (e : n ↪ Lane L)

/-- Payment for unboosted lanes. -/
def slip {R : Type} [CommRing R] (ω : Offsets L s) : Alpha L Y → MvPolynomial (Vars L) R
  | (.inl c, i) => ∑ l ∈ (Finset.univ.map e)ᶜ, ((ω c l).val : MvPolynomial _ R) * X (l, i)
  | (.inr _, _) => 0

theorem map_slip {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ω : Offsets L s) :
    MvPolynomial.map f ∘ slip (Y := Y) e ω = slip e ω := by
  funext x; rcases x with ⟨c|y,i⟩ <;> simp [slip]

variable (T : Matrix n n ℂ)

/-- Full translation in base. -/
def jog (ω : Offsets L s) : Alpha L Y → Poly L :=
  slip e ω + vector e T (jump e ω)

theorem jog_inl (ω : Offsets L s) (c i) :
    jog (Y := Y) e T ω (.inl c, i) = step (pump e (fun _ ↦ T) ∘ X) (ω c) i := by
  rw [jog, Pi.add_apply, add_comm, slip, vector, step, sum_eq_block_add_off e]
  simp only [Function.comp_apply, pump_X]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro l hl
  rw [pump_X_off _ _ (by simpa [Set.mem_range] using hl)]

theorem jog_inr (ω : Offsets L s) (y : Y) (i) :
    jog e T ω (.inr y, i) = 0 := zero_add _

theorem replace_jump (ω : Offsets L s) (z : Jump L (s+1) n) :
    ∃ ω' : Offsets L (s+1), slip e ω + vector (Y := Y) e T z = jog e T ω' := by
  let off : Offsets L (s+1) := fun c l ↦ ⟨(ω c l).val, by
    have h : (K L s : ℤ) ≤ K L (s+1) := by exact_mod_cast K_mono L (Nat.le_succ s)
    exact ⟨(neg_le_neg h).trans (ω c l).property.1, (ω c l).property.2.trans h⟩⟩
  let ω' : Offsets L (s+1) := fun c ↦ Function.extend e (z c) (off c)
  have hj : jump e ω' = z := by funext c j; exact e.injective.extend_apply ..
  refine ⟨ω', ?_⟩
  rw [jog, hj, add_left_inj]
  funext x
  rcases x with ⟨c|y,i⟩
  · rw [slip, slip]
    apply Finset.sum_congr rfl
    intro l hl
    have he : ω' c l = off c l := Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hl)
    rw [he]
  · rfl

end

/-! ## Bend orders -/

def fee (p : Pace L) (s : ℕ) (i : Samples L) : ℕ :=
  growth p s i + slowGrowth p i

/-- Room for the operations on both sides of the bridge. -/
structure Room (p : Pace L) (s : ℕ) : Prop where
  scalar (i) : growth p s i < p.D i
  slow (i) : slowGrowth p i ≤ p.D i
  next : fee p s + added p ≤ growth p (s+1)

theorem eventually_room :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s < depth L, Room p s := by
  have hcost : Tendsto (fun L ↦ (lam L)^3 * (m L : ℝ)^100 + (lam L)^2)
      atTop (nhds 0) := by
    simp only [pow_succ _ 2, mul_assoc (lam _ ^ 2)]
    simpa using (((tendsto_lam.pow 2).mul (lam_small 100)).add (tendsto_lam.pow 2))
  filter_upwards [eventually_growth, tendsto_lam.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hcost.eventually (ge_mem_nhds zero_lt_one)] with L hg hl hc
  filter_upwards [hg, rounded L] with p hg hr s hs
  have hd (t) (ht : t ≤ depth L) (i) : growth p t i < p.D i := by
    refine (hg t ht i).trans_lt ?_
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, hr.extra_eq, ← mul_assoc, Nat.cast_ofNat]
    exact mul_lt_of_lt_one_left (by exact_mod_cast p.D_pos i) (by linarith)
  have hn (i) : growth p s i + slowGrowth p i + added p i ≤ growth p (s+1) i := by
    have ha : (added p i : ℝ) ≤ lam L ^ 4 * p.D i :=
      Nat.floor_le (by positivity)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_add,
      hr.growth_eq, hr.growth_eq, hr.slowGrowth_eq, slowLen]
    push_cast
    linarith only [ha, mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ lam L ^ 2 * p.D i)]
  refine ⟨hd s hs.le, fun i ↦ ?_, hn⟩
  exact le_trans (le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
    ((hn i).trans (hd (s+1) hs i).le)

variable [Fintype Y]

namespace Room

variable (h : Room p s) (o : Key p s) (d : SlowOps p Y)

/-- Combined derivative index. -/
def diff (h : Room p s) (o : Key p s) (d : SlowOps p Y) : K₀ p Y :=
  pack₀ (fun c i ↦ ⟨_, ((o c).2 i).deriv_le.trans_lt (h.scalar i)⟩)
    (fun i ↦ ⟨_, (d i).1.bound.trans (slowGrowth_le ..)⟩)

/-- Combined multiplication index. -/
def mon (h : Room p s) (o : Key p s) (d : SlowOps p Y) : K₁ p Y :=
  pack₁ (fun c i ↦ ⟨_, ((o c).2 i).mul_le.trans_lt
    (Nat.add_lt_add_right (((o c).2 i).deriv_le.trans_lt (h.scalar i)) _)⟩)
    (fun i ↦ ⟨_, (d i).2.bound.trans (slowGrowth_le ..)⟩)

theorem ok : WeylOK (fee p s) (h.diff o d) (h.mon o d) where
  bound i c := by
    rw [flag_eq_sum, fee]
    exact Nat.add_le_add ((o c).2 i).deriv_le (d i).1.bound
  rise := by
    rintro i (_|c)
    · simp only [grade_none, diff, mon, pack₀, pack₁, pack_total, cap, aMask, cMask]
      have hs : ∑ c, ((o c).2 i).mul ≤ (∑ c, ((o c).2 i).deriv) + m L * p.D i := by
        have he c := ((o c).2 i).mul_le.trans (Nat.add_le_add_left (extra_le ..) _)
        simpa [Cells, Finset.sum_add_distrib] using Finset.sum_le_sum
          (fun c (_ : c ∈ Finset.univ) ↦ he c)
      have hy : ∑ y, (d i).2.val y ≤ m L * p.D i :=
        (d i).2.bound.trans ((h.slow i).trans (Nat.le_mul_of_pos_left _ (m_pos L)))
      rw [mul_assoc 3]
      omega
    · change ((o c).2 i).mul + (p.D i - 1) ≤
        ((o c).2 i).deriv + (p.D i + extra p i - 1)
      have := ((o c).2 i).mul_le
      have := p.D_pos i
      omega

def knee (h : Room p s) (o : Key p s) (d : SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  weyl _ (h.diff o d) (h.mon o d)

theorem filtered : Filtered (fee p s) (h.knee o d) :=
  filtered_weyl (h.ok o d)

end Room

variable (e : n ↪ Lane L) (T : Matrix n n ℂ)

/-- Pumped scalar seed. -/
def raw (p : Pace L) (s : ℕ) (e : n ↪ Lane L) (T : Matrix n n ℂ) :=
  pump e (fun _ ↦ T) ∘ scalar p s

theorem raw_apply (i) :
    raw p s e T i = scalarAt p s (pump e (fun _ ↦ T) ∘ X) i :=
  map_scalarAt (pump e (fun _ ↦ T)).toRingHom p s X i

namespace Room

def swing (h : Room p s) (e : n ↪ Lane L) (T : Matrix n n ℂ) (o : Key p s) (d : SlowOps p Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  h.knee o d * (aMask p Y).shift (jog e T (offsets o))

theorem high (h : Room p s) (o : Key p s) (d : SlowOps p Y) (a c y z) :
    h.swing e T o d (pack₁ c z) (pack₀ a y) = raw p s e T ((), a, o, c) * Seed.slow d z y := by
  rw [swing, knee, weyl_shift_apply, Fintype.prod_prod_type, Fintype.prod_sum_type, raw_apply]
  simp only [jog_inl, jog_inr]
  exact congrArg (_ * ·) Finset.prod_comm

end Room

/-! ## Recovering with the next scalar register -/

/-- Obtainable from the scalar seed in the indicated stage and free
maps indexed by enlarged slow clocks. -/
def Covered (e : n ↪ Lane L) (T : Matrix n n ℂ) (s : ℕ)
    (F : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) : Prop :=
  ∃ u : Env p Y → Env p Y → Key p s → Poly L,
    ∀ k' k, F k' k = ∑ o, u (y₁ k') (y₀ k) o * raw p s e T ((), s₀ k, o, s₁ k')

namespace Covered

variable {e T} {F G : Matrix (K₁ p Y) (K₀ p Y) (Poly L)}

theorem zero : Covered e T s (0 : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :=
  ⟨fun _ _ _ ↦ 0, by simp⟩

theorem add (h : Covered e T s F) (h' : Covered e T s G) : Covered e T s (F + G) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact ⟨u + v, by simp [hu, hv, add_mul, Finset.sum_add_distrib]⟩

theorem sum {ι : Type*} {w : Finset ι} {f : ι → Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    (h : ∀ i ∈ w, Covered e T s (f i)) : Covered e T s (∑ i ∈ w, f i) :=
  Finset.sum_induction _ (Covered e T s) (fun _ _ ↦ add) zero h

theorem smul (h : Covered e T s F) (c : Poly L) : Covered e T s (c • F) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨c • u, by simp [hu, Finset.mul_sum, mul_assoc]⟩

variable (e T)

theorem single (o : Key p s) (d : Env p Y → Env p Y → Poly L)
    (h : ∀ k' k, F k' k = raw p s e T ((), s₀ k, o, s₁ k') * d (y₁ k') (y₀ k)) :
    Covered e T s F := by
  classical
  refine ⟨fun y z j ↦ if j = o then d y z else 0, fun k' k ↦ ?_⟩
  rw [h, mul_comm]
  simp [ite_mul]

theorem term {a : K₀ p Y} {b : K₁ p Y} (h : WeylOK (growth p s) a b) (ω : Offsets L s) :
    Covered e T s (weyl _ a b * (aMask p Y).shift (jog e T ω)) := by
  let ord (c i) : Orders (growth p s i) (extra p i) :=
    { deriv := a.val (.inl c, i)
      mul := b.val (.inl c, i)
      deriv_le := by
        apply le_trans _ (h.bound i c)
        rw [flag_eq_sum]
        exact Nat.le_add_right ..
      mul_le := by
        have hr : b.val (.inl c, i) + (p.D i - 1) ≤
            a.val (.inl c, i) + (p.D i + extra p i - 1) := h.rise i (some c)
        omega }
  apply single _ _ (fun c ↦ (ω c, ord c)) (fun y z ↦ ∏ j, ∏ i,
    op 0 (a.val (.inr j, i)) (b.val (.inr j, i)) ((y i).val j) ((z i).val j))
  intro k' k
  rw [weyl_shift_apply, Fintype.prod_prod_type, Fintype.prod_sum_type, raw_apply]
  simp only [jog_inl, jog_inr]
  rfl

theorem of_filtered (h : Filtered (growth p s) F) (ω : Offsets L s) :
    Covered e T s (F * (aMask p Y).shift (jog e T ω)) := by
  rw [← sum_weyl h.rise]
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  refine sum fun a _ ↦ sum fun b _ ↦ ?_
  by_cases hz : weylCoeff F a b = 0
  · rw [hz, zero_smul]; exact zero
  · exact (term _ _ (h.ok hz) ω).smul _

end Covered

/-! ## Local gauge alignment

We pay a fixed toll for unboosted lanes in any embedded protocol.
After this translation apply a filtered operator, ending the bend on
the output mask. Express this transition `cross` between the gauge
frames selected before and after the move.

At high, the filtered operator is chosen to recover the target
exactly between frames. At low we only need filteredness and obtain
coverage, including the extra operator from low exchange.
-/

/-- Fixed toll within a protocol. -/
def toll (R : Type) [CommRing R] (p : Pace L) (Y : Type) [Fintype Y]
    (e : n ↪ Lane L) (ω : Offsets L s) :
    Matrix (K₀ p Y) (K₀ p Y) (MvPolynomial (Vars L) R) :=
  (aMask p Y).shift (slip e ω)

theorem toll_map {R S : Type} [CommRing R] [CommRing S] (p : Pace L) (Y : Type) [Fintype Y]
    (e : n ↪ Lane L) (ω : Offsets L s) (f : R →+* S) :
    (toll R p Y e ω).map (MvPolynomial.map f) = toll S p Y e ω := by
  rw [toll, shift_map, map_slip, toll]

variable [DecidableEq Y]

def cross (e : n ↪ Lane L) (ω : Offsets L s) (W : Matrix (K₁ p Y) (K₀ p Y) (Poly L))
    (G' G : StageGauge L Y) : Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G'.back (cMask p Y) * W * toll ℂ p Y e ω * G.g (aMask p Y)

variable {e T} {t : Tiles} {G : t.Pos → StageGauge L Y} {x x' : t.Pos}

theorem Displaces.cross_eq {s' : ℕ} {z : Jump L s' n}
    (h : Displaces t p G x x' e T z) (ω : Offsets L s) (W : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :
    cross e ω W (G x') (G x) =
      ((G x').back (cMask p Y) * W * (G x').g (aMask p Y)) *
        (aMask p Y).shift (slip e ω + vector e T z) := by
  have hc := ((G x).comm_shift (aMask p Y) (v := slip e ω) (fun _ _ ↦ rfl))
  rw [cross, Matrix.mul_assoc, toll, ← hc, h]
  simp only [Matrix.mul_assoc, shift_mul]
  rw [add_comm]

namespace Room

def coat (h : Room p s) (o : Key p s) (d : SlowOps p Y) (G : StageGauge L Y) :
    Matrix (K₁ p Y) (K₀ p Y) (Poly L) :=
  G.g (cMask p Y) * h.knee o d * G.back (aMask p Y)

theorem filtered_coat (h : Room p s) (o : Key p s) (d : SlowOps p Y) (G : StageGauge L Y) :
    Filtered (fee p s) (h.coat o d G) :=
  G.conj (h.filtered o d)

theorem high_cross (h : Room p s) {o : Key p s} (d : SlowOps p Y)
    (hmove : Displaces t p G x x' e T (jump e (offsets o))) :
    cross e (offsets o) (h.coat o d (G x')) (G x') (G x) = h.swing e T o d := by
  rw [hmove.cross_eq, coat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Gauge.back_g, Matrix.one_mul,
    Matrix.mul_assoc (h.knee o d), Gauge.back_g, Matrix.mul_one]
  rfl

theorem low_cross (h : Room p s) (ω : Offsets L s) {W : Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    {F : Matrix (K₀ p Y) (K₀ p Y) (Poly L)}
    (hW : Filtered (fee p s) W) (hF : Filtered (added p) F)
    (hmove : ∃ z : Jump L (s+1) n, Displaces t p G x x' e T z) :
    Covered e T (s+1) (cross e ω W (G x') (G x) * F) := by
  obtain ⟨z, hz⟩ := hmove
  obtain ⟨ω', he⟩ := replace_jump (Y := Y) e T ω z
  rw [hz.cross_eq, he, Matrix.mul_assoc, ← center_mul_shift, ← Matrix.mul_assoc]
  exact Covered.of_filtered _ _ ((((G x').back_conj hW).mul (hF.center _)).mono h.next) ω'

end Room
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end
end
