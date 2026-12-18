import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR01

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module TwoAdicResidueFields.ZeroTwo -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

structure submoduleCompletion (κ : Type) [Field κ] where
  D : Type
  v : D → Valuation κ Γ
  C : Subfield κ
  two : (2 : κ) = 0
  const : ∀ d, ∀ c ∈ C, v d c ≤ 1
  reg : ∀ x, (∀ d, v d x ≤ 1) → x ∈ C
  aevalEqPolynomial : κ → κ
  addIdentity_315 : ∀ x y, aevalEqPolynomial (x + y) = aevalEqPolynomial x + aevalEqPolynomial y
  hPowIdentity_6 : ∀ x y, aevalEqPolynomial (x ^ 2 * y) = x ^ 2 * aevalEqPolynomial y
  valueEqZero_379 : aevalEqPolynomial 1 = 0
  ker : ∀ x, aevalEqPolynomial x = 0 → ∃ y, x = y ^ 2
  evalLeAevalIdentity : ∀ d x, v d x ≤ 1 → v d (aevalEqPolynomial x) ≤ 1

namespace submoduleCompletion
variable {κ : Type} [Field κ] (G : submoduleCompletion κ) (t : κ)
def H (k : ℕ) (x : κ) : Prop := ∀ d, G.v d x ≤ max 1 (G.v d t) ^ k
def Top (n : ℕ) (p : κ) : Prop := ∀ d, 1 < G.v d t → G.v d p = G.v d t ^ n
variable {G t} {x y p c : κ} {j k n : ℕ}
theorem H.comapIdentity (h : c ∈ G.C) : G.H t 0 c := fun d => by simpa using G.const d c h
theorem H.ackMembership : G.H t 0 1 := H.comapIdentity G.C.one_mem
theorem H.sumIffAeval : G.H t 1 t := fun _ => by simp
theorem H.mono (a : G.H t j x) (e : j ≤ k) : G.H t k x :=
  fun d => (a d).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem H.mul (a : G.H t j x) (b : G.H t k y) : G.H t (j + k) (x * y) :=
  fun d => by rw [map_mul, pow_add]; exact mul_le_mul' (a d) (b d)
theorem H.pow (a : G.H t j x) (n : ℕ) : G.H t (j * n) (x ^ n) :=
  fun d => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a d) n
theorem H.add (a : G.H t j x) (b : G.H t k y) : G.H t (max j k) (x + y) :=
  fun d => (G.v d).map_add_le (a.mono (le_max_left _ _) d) (b.mono (le_max_right _ _) d)
theorem H.toC (a : G.H t 0 x) : x ∈ G.C := G.reg x fun d => by simpa using a d
theorem H.pNeNatDegree (a : G.H t (j * 2) (x ^ 2)) : G.H t j x := fun d => by
  have := a d
  rw [map_pow, pow_mul] at this
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 this
theorem H.algebraMapIdentity (a : G.H (t ^ 2) j x) : G.H t (2 * j) x := fun d => by
  refine (a d).trans ?_
  rw [pow_mul, map_pow]
  exact pow_le_pow_left' (max_le (one_le_pow_of_one_le' (le_max_left _ _) 2) (pow_le_pow_left' (le_max_right _ _) 2)) j
theorem mvPolynomialIdentity (h : c ∈ G.C) (h0 : c ≠ 0) (d : G.D) : G.v d c = 1 := by
  refine le_antisymm (G.const d c h) ?_
  have := G.const d _ (G.C.inv_mem h)
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 h0))] at this
theorem topInProof_8 (n : ℕ) : G.Top t n (t ^ n) := fun _d _ => map_pow _ _ _
theorem topInProof_45 (n : ℕ) : G.Top t n ((1 + t) ^ n) := fun d h => by
  rw [map_pow, (G.v d).map_add_eq_of_lt_right (by simpa using h)]
theorem equivEqZero (hp : G.Top t n p) (hx : G.H t k x) (hy : G.H t (n + j) y) (e : y = p * x) : G.H t j x := fun d => by
  rcases le_or_gt (G.v d t) 1 with a | a
  · simpa [max_eq_left a] using hx d
  · have := hy d
    rw [e, map_mul, hp d a, max_eq_right a.le, pow_add] at this
    rw [max_eq_right a.le]
    exact le_of_mul_le_mul_left this (pow_pos (zero_lt_one.trans a) n)
variable (ht : t ∉ G.C)
include ht
theorem detLogNeZero : t ≠ 0 := fun e => ht (e ▸ G.C.zero_mem)
theorem inrNeZero_2 : 1 + t ≠ 0 := fun e => ht (by
  rw [show t = -1 by linear_combination e]; exact G.C.neg_mem G.C.one_mem)
theorem aevalIff (hp : G.Top t n p) (hx : G.H t k x) (hy : G.H t j y) (e : y = p * x) (hj : j < n) : x = 0 := by
  by_contra h0
  have hc := (equivEqZero (j := 0) hp hx (hy.mono hj.le) e).toC
  refine ht (G.reg t fun d => le_of_not_gt fun a => ?_)
  have := hy d
  rw [e, map_mul, hp d a, max_eq_right a.le, mvPolynomialIdentity hc h0, mul_one] at this
  exact (pow_lt_pow_right₀ a hj).not_ge this
theorem zero' (hc : c ∈ G.C) (hx : G.H t k x) (e : c = t * x) : c = 0 ∧ x = 0 := by
  have := aevalIff ht (topInProof_8 1) hx (H.comapIdentity hc) (by simpa using e) one_pos
  exact ⟨by rw [e, this, mul_zero], this⟩
omit ht in
theorem H.aevalEqPolynomial (a : G.H t (j * 2) x) : G.H t (j * 2) (G.aevalEqPolynomial x) := fun d => by
  rcases le_or_gt (G.v d t) 1 with b | b
  · simpa [max_eq_left b] using G.evalLeAevalIdentity d x (by simpa [max_eq_left b] using a d)
  · have h0 : 0 < G.v d t ^ (j * 2) := pow_pos (zero_lt_one.trans b) _
    have e : ∀ z, G.v d ((t ^ j)⁻¹ ^ 2 * z) ≤ 1 ↔ G.v d z ≤ max 1 (G.v d t) ^ (j * 2) := fun z => by
      rw [inv_pow, ← pow_mul, map_mul, map_inv₀, map_pow, inv_mul_le_iff₀ h0, mul_one, max_eq_right b.le]
    rw [← e, ← G.hPowIdentity_6]; exact G.evalLeAevalIdentity d _ ((e x).2 (a d))

omit ht in
theorem xEqY_15 (G : submoduleCompletion κ) (e : x ^ 2 = y ^ 2) : x = y := by
  have : (x - y) ^ 2 = 0 := by linear_combination e + (y ^ 2 - x * y) * G.two
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem split {g : κ} (hx : G.H t 2 x) (hy : G.H t 2 y) (e : g ^ 2 = t ^ 6 * x + y) :
    ∃ a b, G.H t 1 a ∧ G.H t 1 b ∧ x = a ^ 2 ∧ y = b ^ 2 ∧ g = t ^ 3 * a + b := by
  have e1 : G.aevalEqPolynomial y = t ^ 6 * G.aevalEqPolynomial x := by
    have := G.hPowIdentity_6 g 1
    rw [mul_one, G.valueEqZero_379, mul_zero, e, G.addIdentity_315, show t ^ 6 = (t ^ 3) ^ 2 by ring, G.hPowIdentity_6] at this
    linear_combination this - t ^ 6 * G.aevalEqPolynomial x * G.two
  have e2 := aevalIff ht (topInProof_8 6) (H.aevalEqPolynomial (j := 1) hx) (H.aevalEqPolynomial (j := 1) hy) e1 (by decide)
  obtain ⟨a, rfl⟩ := G.ker x e2
  obtain ⟨b, rfl⟩ := G.ker y (by rw [e1, e2, mul_zero])
  exact ⟨a, b, H.pNeNatDegree hx, H.pNeNatDegree hy, rfl, rfl, G.xEqY_15 (by linear_combination e - t ^ 3 * a * b * G.two)⟩
omit ht in
theorem low {g y' : κ} (hg : G.H t 8 g) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : g * t = t ^ 7 * y + y') :
    G.H t 2 y ∧ G.H t 2 (g + t ^ 6 * y) ∧ y' = t * (g + t ^ 6 * y) := by
  have e1 : y' = t ^ 1 * (g + t ^ 6 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have h1 : G.H t 2 (g + t ^ 6 * y) := equivEqZero (k := 9) (topInProof_8 1) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) hy' e1
  exact ⟨equivEqZero (y := g + (g + t ^ 6 * y)) (topInProof_8 6) hy (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add)); decide)) (by linear_combination g * G.two), h1, by simpa using e1⟩
theorem l2Impl {g y' : κ} (hg : G.H t 2 g) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : g ^ 4 * t = t ^ 7 * y + y') :
    ∃ a b, G.H t 1 a ∧ G.H t 1 b ∧ y = a ^ 2 ∧ y' = t * b ^ 2 ∧ g ^ 2 = t ^ 3 * a + b := by
  obtain ⟨h1, h2, h3⟩ := low (hg.pow 4) hy hy' e
  obtain ⟨a, b, ha, hb, e1, e2, e3Impl⟩ := split (g := g ^ 2) ht h1 h2 (by linear_combination -t ^ 6 * y * G.two)
  exact ⟨a, b, ha, hb, e1, by rw [h3, e2], e3Impl⟩
theorem expLeNorm {y' : κ} (hx : G.H t 2 x) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 4 * x = t ^ 7 * y + y') : x = 0 := by
  have e1 : x + t ^ 3 * y = 0 := aevalIff (k := 6) ht (topInProof_8 4) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) hy'
    (by linear_combination -e - t ^ 7 * y * G.two) (by decide)
  have e2 := aevalIff ht (topInProof_8 3) hy hx (by linear_combination e1 - t ^ 3 * y * G.two) (by decide)
  simpa [e2] using e1
theorem expLeY {y' n : κ} (hn : n ∈ G.C) (hx : G.H t 4 x) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (e : (1 + t) ^ 4 * x * (t + n * (1 + t) ^ 2) = t ^ 7 * y + y') : ∃ k ∈ G.C, ∃ k' ∈ G.C,
      x = k * t * (t + n * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + n ^ 2 * t ^ 2) + k' * t * (t + n * (1 + t) ^ 2) := by
  have two := G.two
  obtain ⟨N, hN⟩ : ∃ N, N = t + n * (1 + t) ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (1 + t) ^ 4 := ⟨_, rfl⟩
  have constInProof : G.H t 2 N := by rw [hN]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have continuousLinearMapProj_3 : G.H t 4 L := by rw [hL]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.pow)); decide)
  have hEvalEqBy : G.Top t 4 L := hL ▸ topInProof_45 4
  have e4 : L = 1 + t ^ 4 := by rw [hL]; linear_combination (2 * t + 3 * t ^ 2 + 2 * t ^ 3) * two
  have e5 : N ^ 2 = t ^ 2 + n ^ 2 * L := by rw [hN, hL]; linear_combination t * n * (1 + t) ^ 2 * two
  rw [← hN, ← hL] at e ⊢
  have hk : x * N * t + L * y ∈ G.C := (equivEqZero (k := 7) (j := 0) (y := y + t * y') hEvalEqBy (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) t * e + (L + 1 + t ^ 4) * y * e4)).toC
  obtain ⟨k, algebraMapIdentity_6⟩ : ∃ k, k = x * N * t + L * y := ⟨_, rfl⟩
  rw [← algebraMapIdentity_6] at hk
  have e6 : x + k * t * N = L * ((1 + n ^ 2 * t ^ 2) * x + y * t * N) := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) t * N * algebraMapIdentity_6 + x * t ^ 2 * e5 + x * e4
  have hk' := (equivEqZero (k := 6) (j := 0) hEvalEqBy (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | exact submoduleCompletion.H.ackMembership | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) e6).toC
  obtain ⟨k', hNcardCardEqNNReal⟩ : ∃ k', k' = (1 + n ^ 2 * t ^ 2) * x + y * t * N := ⟨_, rfl⟩
  rw [← hNcardCardEqNNReal] at hk' e6
  refine ⟨k, hk, k', hk', by linear_combination e6 - k * t * N * two, ?_⟩
  apply mul_left_cancel₀ (hL ▸ pow_ne_zero 4 (inrNeZero_2 ht) : L ≠ 0)
  linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) algebraMapIdentity_6 + t * N * e6 + k * t ^ 2 * e5 + k * e4
theorem adjoinEqTop {a b : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C) (e : a + b * t + c * t ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 1) (x := b + c * t) ht ha (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) (by linear_combination e - (b * t + c * t ^ 2) * G.two)
  exact ⟨h1, zero' ht hb (H.comapIdentity hc) (by linear_combination h2 - c * t * G.two)⟩
omit ht in
theorem natDegreeNeEval {a b i₀ i₁ i₂ : κ} (ha : G.H t 1 a) (hb : G.H t 1 b) (h0 : i₀ ∈ G.C) (h1 : i₁ ∈ G.C) (h2 : i₂ ∈ G.C)
    (e : a + t * b + i₀ + i₁ * t + i₂ * t ^ 2 = 0) : ∃ c ∈ G.C, a = i₀ + c * t ∧ b = c + i₁ + i₂ * t := by
  have e1 : a + i₀ = t ^ 1 * (b + i₁ + i₂ * t) := by linear_combination e - t * (b + i₁ + i₂ * t) * G.two
  refine ⟨_, (equivEqZero (k := 1) (j := 0) (topInProof_8 1) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add)); decide)) e1).toC, ?_, ?_⟩
  · linear_combination e1 - i₀ * G.two
  · linear_combination -(i₁ + i₂ * t) * G.two
end submoduleCompletion

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.MulLeOfLeOneRightLastc -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.LastcLtIffLtOfLeIffLeTheory
open Arithmetic.FourTermSeventhPowers

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def endInProof_3 (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem matrixEqZero_19 (ap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le)

theorem subSelfValuation (f : F) (r : Γ) : endInProof_3 w δ f (δ f) r := by
  simp only [endInProof_3, sub_self, Valuation.map_zero]; exact zero_le

theorem arithmeticInProof_99 {f f' : F} {r r' : Γ} (h : endInProof_3 w δ f f' r) (hr : r ≤ r') : endInProof_3 w δ f f' r' := h.trans hr

theorem toDegLexIdentity (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f g f' g' : F} {r : Γ} (h1 : endInProof_3 w δ f f' r) (h2 : endInProof_3 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : endInProof_3 w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold endInProof_3; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem matrixIdentityEqAeval (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : endInProof_3 w δ f f' r1) (h2 : endInProof_3 w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    endInProof_3 w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold endInProof_3; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem castOfNatAddNegCancel (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f f' : F} {r : Γ} (h1 : endInProof_3 w δ f f' r) (hf : w 2 * w f ≤ r) :
    endInProof_3 w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, matrixEqZero_19 ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold endInProof_3; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem matrixIdentityIdentity_12 (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f g f' g' : F} {r : Γ} (h1 : endInProof_3 w δ f f' r) (h2 : endInProof_3 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : endInProof_3 w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact toDegLexIdentity ap h1 (castOfNatAddNegCancel ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem detIdentity_8 {f g f' g' : F} {r : Γ} (h : endInProof_3 w δ f f' r) (e : f = g) (e' : f' = g') : endInProof_3 w δ g g' r := by
  subst e e'; exact h

section normLeEval
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

omit hε in
theorem powBoundInProof_1912 : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
omit hε in
theorem powLeOne_18 : μ ^ 2 ≤ 1 := (powBoundInProof_1912 hμ).trans hμ
theorem overLtTranscendental : w 2 ≤ μ := hε.trans (powBoundInProof_1912 hμ)

theorem powBoundInProof_1048 (ap : IsHomogeneousSubalgebraCondition 2 w δ) {x b : F} (hx : w x ≤ 1) (hb : w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      endInProof_3 w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := overLtTranscendental hε hμ
  have f2 := powBoundInProof_1912 hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have hAddEqBy_102 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have hPowEqBy_591 : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hAddEqBy_102 hPowEqBy_591).trans (mul_le_of_le_one_left' hμ)
  have matrixInProof_86 : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ matrixInProof_86, ?_⟩
  have d1 : endInProof_3 w δ (x - b) (δ x - δ b) (w 2) :=
    matrixIdentityIdentity_12 ap (subSelfValuation _ _) (subSelfValuation _ _) (e1 _ hx) (e1 _ hb)
  have d2 : endInProof_3 w δ (x + b) (δ x + δ b) (w 2) :=
    toDegLexIdentity ap (subSelfValuation _ _) (subSelfValuation _ _) (e1 _ hx) (e1 _ hb)
  have inrIdentity_37 : ∀ y : F, w y ≤ 1 → endInProof_3 w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    matrixIdentityEqAeval ap (subSelfValuation _ 0) (subSelfValuation _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le) (by rw [mul_zero]; exact zero_le)
  have mulLePow : endInProof_3 w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    toDegLexIdentity ap (inrIdentity_37 x hx) (inrIdentity_37 b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have valuationIdentity_8 := matrixIdentityEqAeval ap d2 mulLePow (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' hAddEqBy_102 (hPowEqBy_591.trans (powLeOne_18 hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right hAddEqBy_102 _)
    (by rw [mul_comm]; exact mul_le_mul_right (hPowEqBy_591.trans f2) _)
  have valueEqZero_18 := matrixIdentityEqAeval ap d1 valuationIdentity_8 (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact matrixInProof_86) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact detIdentity_8 valueEqZero_18 ex.symm (by ring)
end normLeEval

theorem matrixIdentityEqZero_3 (ap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

omit hε in
theorem derivationSubmoduleLePow (ap : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : (2 : F) ≠ 0) {b P P' derivationSubmodule derivationSubmodule_6 : F} (hb : w b ≤ 1)
    (matrixInProof_86 : w P ≤ μ ^ 2) (hPowBound_133 : w P' ≤ μ ^ 2) (hP : endInProof_3 w δ P derivationSubmodule (w 2 * μ ^ 2))
    (hP' : endInProof_3 w δ P' derivationSubmodule_6 (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (derivationSubmodule - derivationSubmodule_6) + ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := powLeOne_18 hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have hPowEqMulLeOfLeOneRight : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have contDiffAtInProof : endInProof_3 w δ (P - P') (derivationSubmodule - derivationSubmodule_6) (w 2 * μ ^ 2) := matrixIdentityIdentity_12 ap hP hP' (e1 matrixInProof_86) (e1 hPowBound_133)
  have cardFactorial_2 : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le matrixInProof_86 hPowBound_133)
  have hDerivationSubmoduleIdentity : endInProof_3 w δ (P - P' - 1) ((derivationSubmodule - derivationSubmodule_6) - δ 1) (w 2) :=
    matrixIdentityIdentity_12 ap (arithmeticInProof_99 contDiffAtInProof hPowEqMulLeOfLeOneRight) (subSelfValuation 1 _) (mul_le_of_le_one_right' (cardFactorial_2.trans one))
      (by rw [Valuation.map_one, mul_one])
  have hSubEqMapSub : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (cardFactorial_2.trans one) w.map_one.le)
  have dA : endInProof_3 w δ ((P - P' - 1) * P') ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1)) (w 2 * μ ^ 2) :=
    matrixIdentityEqAeval ap hDerivationSubmoduleIdentity hP' (mul_le_mul_right ((mul_le_of_le_one_left' hSubEqMapSub).trans hPowBound_133) _)
      (mul_le_of_le_one_left' hSubEqMapSub) (by rw [mul_comm]; exact e1 hPowBound_133)
  have inrIdentity_37 : endInProof_3 w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    matrixIdentityEqAeval ap (subSelfValuation _ 0) (subSelfValuation _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le) (by rw [mul_zero]; exact zero_le)
  have bbImpl : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have s4Impl := matrixIdentityEqAeval ap inrIdentity_37 inrIdentity_37 (mul_le_of_le_one_right' (mul_le_one' bbImpl bbImpl))
    (mul_le_of_le_one_left' bbImpl) (mul_le_of_le_one_left' bbImpl)
  have mulLePow : endInProof_3 w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := detIdentity_8 s4Impl (by ring) (by ring)
  have hPowEqValuation_3 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have dBImpl : endInProof_3 w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule) (w 2 * μ ^ 2) :=
    matrixIdentityEqAeval ap hP mulLePow (mul_le_mul_right ((mul_le_of_le_one_right' hPowEqValuation_3).trans matrixInProof_86) _)
      (by rw [mul_comm]; exact e1 matrixInProof_86) (mul_le_of_le_one_left' hPowEqValuation_3)
  have bAImpl : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' hSubEqMapSub).trans hPowBound_133
  have addBound_13 : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hPowEqValuation_3).trans matrixInProof_86
  have instLogDetMax := toDegLexIdentity ap dA dBImpl (e1 bAImpl) (e1 addBound_13)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le bAImpl addBound_13)
  have hMulEqLinearCombination_3 : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have hMulEqPow_10 : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [hMulEqLinearCombination_3, Valuation.map_neg, w.map_mul]
  have hMulLeOfLeOneRight : endInProof_3 w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    matrixIdentityEqAeval ap (subSelfValuation _ 0) (subSelfValuation _ 0) (by rw [← w.map_mul, hMulEqPow_10])
      (by rw [mul_zero]; exact zero_le) (by rw [mul_zero]; exact zero_le)
  have d2 : endInProof_3 w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have hPowIdentity_894 := matrixIdentityEqAeval ap d2 (subSelfValuation ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le) (le_of_eq (by rw [mul_comm, mul_assoc]))
  have zMod_16 := toDegLexIdentity ap hMulLeOfLeOneRight hPowIdentity_894 (le_of_eq (by rw [hMulEqPow_10])) (le_of_eq (by rw [w.map_mul]))
  unfold endInProof_3 at zMod_16
  rw [key, matrixEqZero_19 ap, zero_sub, Valuation.map_neg] at zMod_16
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 memComplSingletonIff
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at zMod_16
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right zMod_16 _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (derivationSubmodule - derivationSubmodule_6) + ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (derivationSubmodule - derivationSubmodule_6)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) instLogDetMax)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (cardFactorial_2.trans one)).trans contDiffAtInProof
end core

theorem arithmeticEqPow (q : ℝ) (n m : ℕ) (h : q * n = m) : Arithmetic.TwoAdicEighthPowers.mvPolynomialInProof_3 q ^ n = (1 / 2) ^ m := by
  rw [Arithmetic.TwoAdicEighthPowers.mvPolynomialInProof_3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem arithmeticPos_6 (q : ℝ) : 0 < Arithmetic.TwoAdicEighthPowers.mvPolynomialInProof_3 q := Real.rpow_pos_of_pos two_pos _

section star
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
theorem powBoundInProof_1835 (ap : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : (2 : F) ≠ 0) {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (siImpl a) ≤ μ) (h1Impl : w (indepConditionFlow a) ≤ μ) : w (eeImpl a ^ 2 / 2 - prodMemF δ a) ≤ w 2 * μ ^ 2 := by
  have e8 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨matrixInProof_86, derivationSubmodule⟩ := powBoundInProof_1048 hε hμ ap (le 0) (le 1) h1Impl
  obtain ⟨hPowBound_133, derivationSubmodule_6⟩ := powBoundInProof_1048 hε hμ ap (le 2) w.map_one.le h1
  have core := derivationSubmoduleLePow hμ ap memComplSingletonIff (le 1) matrixInProof_86 hPowBound_133 derivationSubmodule derivationSubmodule_6 (by linear_combination e8)
  have hh' : prodMemF δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have n2Impl := ne 2
    simp only [SubgroupMemPtsMulActionEquivMapOf.prodMemF, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, one]
    field_simp
  have hMulEqMulInvCancel_3 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ memComplSingletonIff
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : eeImpl a ^ 2 / 2 - prodMemF δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', eeImpl]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * e8 - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * hMulEqMulInvCancel_3
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have submoduleExpSym : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (powLeOne_18 hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' submoduleExpSym (matrixIdentityEqZero_3 ap)) hPowBound_133
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem powBoundInProof_1327 {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1))
    (hs : IndepCondition D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : mvPolynomialInProof_3 (1 / 4) ≤ μ) (_hμ1 : μ ≤ 1) (h1 : Le K (a 1) (siImpl a) μ) (h1Impl : Le K (a 1) (indepConditionFlow a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.finsuppStrictBound (eeImpl a ^ 2 / 2 - prodMemF S.δ0 a) ≤ S.finsuppStrictBound ((algebraMap K F) (2 * c ^ 2)) := by
  have nm := hw.1
  have i2Impl : (algebraMap K F) 2 = (2 : F) := map_ofNat (algebraMap K F) 2
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← i2Impl]; exact (map_ne_zero (algebraMap K F)).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.finsuppStrictBound (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have logLeMul : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (arithmeticPos_6 _).le hμ 4
    rwa [arithmeticEqPow _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (arithmeticPos_6 _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have hByIdentity_814 : S.finsuppStrictBound ((algebraMap K F) c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have hPowEqBy_699 : S.finsuppStrictBound 2 ≤ S.finsuppStrictBound ((algebraMap K F) c) ^ 2 := by
      rw [← i2Impl, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := powBoundInProof_1835 S.subgroupEquivIdentity memComplSingletonIff hPowEqBy_699 hByIdentity_814 hs.bindEqAdd.eq hs.one hs.bindEqAdd.ne le (h1 _ hw c hc) (h1Impl _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, i2Impl]
  ·
    have hCardIdentity_87 : S.finsuppStrictBound 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← i2Impl]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.finsuppStrictBound (siImpl a) ≤ 1 := (S.finsuppStrictBound.map_sub _ _).trans (max_le (le 2) S.finsuppStrictBound.map_one.le)
    have s1' : S.finsuppStrictBound (indepConditionFlow a) ≤ 1 := (S.finsuppStrictBound.map_sub _ _).trans (max_le (le 0) (le 1))
    have := powBoundInProof_1835 S.subgroupEquivIdentity memComplSingletonIff hCardIdentity_87 le_rfl hs.bindEqAdd.eq hs.one hs.bindEqAdd.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, i2Impl]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section hidImpl
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]

theorem addIdentity_1073 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 0 2 1 2) = _
  simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10]
  field_simp
  ring

theorem addIdentity_1221 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 2 3 0 3) = _
  simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10]
  field_simp
  ring

theorem subgroupEquivIdentity_2 (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    SubgroupMemPtsMulActionEquivMapOf.prodMemF δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [SubgroupMemPtsMulActionEquivMapOf.prodMemF, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio]
  field_simp

theorem mulEqPow_77 {D : Derivation K F F} {a : Fin 4 → F} (hs : FourTermEighthPowers.SubMatrixRelEqCases D a) (δ : F → F) :
    SubgroupMemPtsMulActionEquivMapOf.prodMemF δ a * coordinateWronskian D a 2 0 = a 1 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / a 3 - a 3 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have ofNatCond : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [addIdentity_1073 D δ n, addIdentity_1221 D δ    n, subgroupEquivIdentity_2 δ n, ofNatCond]; simp
  have totalDegreeIdentity := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at totalDegreeIdentity
  have htFinrankBound : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ htFinrankBound; linear_combination totalDegreeIdentity
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), addIdentity_1073 D δ n, addIdentity_1221 D δ n, subgroupEquivIdentity_2 δ n, coordinateWronskian]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end hidImpl

section permSign
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
theorem addIdentity_1127 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a i = 4 * a i * ![
      δ (a 1) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 1 + δ (a 3) * coordinateWronskian D a 1 2,
      δ (a 0) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 0 + δ (a 3) * coordinateWronskian D a 0 2,
      δ (a 0) * coordinateWronskian D a 3 1 + δ (a 1) * coordinateWronskian D a 0 3 + δ (a 3) * coordinateWronskian D a 1 0,
      δ (a 0) * coordinateWronskian D a 2 1 + δ (a 1) * coordinateWronskian D a 0 2 + δ (a 2) * coordinateWronskian D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 2 3 1 3) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 2 3 0 3) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 0 1 1 3) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 0 2 1 2) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring

theorem addLeMul_20 {x e1 e2 e3Impl p1 p2 p3Impl : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 : w e2 ≤ r) (h3 : w e3Impl ≤ r)
    (q1Impl : w p1 ≤ s) (q2Impl : w p2 ≤ s) (q3Impl : w p3Impl ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + e3Impl * p3Impl)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 q1Impl) (t h2 q2Impl))) (t h3 q3Impl))

theorem sumMemSubmodule {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have totalDegreeIdentity := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at totalDegreeIdentity
  have htFinrankBound : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ htFinrankBound; linear_combination totalDegreeIdentity

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem oneBound_170 (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (i : Fin 4) :
    S.finsuppStrictBound (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem mulIdentity_99 (hs : IndepCondition D a la) (i j : Fin 4) : coordinateWronskian D a i j = (algebraMap K F) la * natDegreeEqEval D a la j i := by
  have : (algebraMap K F) la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [natDegreeEqEval]; field_simp

theorem mulIdentityMapMulLe (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (i j : Fin 4) :
    S.finsuppStrictBound (coordinateWronskian D a i j) ≤ S.finsuppStrictBound ((algebraMap K F) la) := by
  rw [mulIdentity_99 hs, S.finsuppStrictBound.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem subBound_73 (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (d : S.Dir) :
    S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.prodMemF (S.δ d) a - SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a) ≤ S.finsuppStrictBound ((algebraMap K F) 8) := by
  have n := hs.bindEqAdd.ne
  rw [subgroupEquivIdentity_2 _ n, subgroupEquivIdentity_2 _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have ofNatCond : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [ofNatCond]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have mvPowerSeries_3 := sumMemSubmodule (D := D) hs.bindEqAdd.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * mvPowerSeries_3
  rw [e]
  have le := oneBound_170 S hw hs
  have t : ∀ k, S.finsuppStrictBound (a k ^ 7 * E k) ≤ S.finsuppStrictBound 2 := fun k => by
    rw [S.finsuppStrictBound.map_mul, Valuation.map_pow]
    calc S.finsuppStrictBound (a k) ^ 7 * S.finsuppStrictBound (E k) ≤ 1 * S.finsuppStrictBound 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.finsuppStrictBound 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.finsuppStrictBound.map_sub _ _).trans (max_le ((S.finsuppStrictBound.map_sub _ _).trans (max_le ((S.finsuppStrictBound.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem subLeMul_9 (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (d : S.Dir) (i : Fin 4) :
    S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a i - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a i) ≤ S.finsuppStrictBound ((algebraMap K F) (8 * la)) := by
  have n := hs.bindEqAdd.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := oneBound_170 S hw hs
  have hE : ∀ k, S.finsuppStrictBound (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.finsuppStrictBound 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := mulIdentityMapMulLe S hw hs
  rw [addIdentity_1127 D _ n, addIdentity_1127 D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, S.finsuppStrictBound.map_mul,
    S.finsuppStrictBound.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * coordinateWronskian D a 2 3 + S.δ d (a 2) * coordinateWronskian D a 3 1 + S.δ d (a 3) * coordinateWronskian D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * coordinateWronskian D a 2 3 + S.δ0 (a 2) * coordinateWronskian D a 3 1 + S.δ0 (a 3) * coordinateWronskian D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 1 2) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (addLeMul_20 (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * coordinateWronskian D a 2 3 + S.δ d (a 2) * coordinateWronskian D a 3 0 + S.δ d (a 3) * coordinateWronskian D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * coordinateWronskian D a 2 3 + S.δ0 (a 2) * coordinateWronskian D a 3 0 + S.δ0 (a 3) * coordinateWronskian D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 0 2) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e]
    exact (addLeMul_20 (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * coordinateWronskian D a 3 1 + S.δ d (a 1) * coordinateWronskian D a 0 3 + S.δ d (a 3) * coordinateWronskian D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * coordinateWronskian D a 3 1 + S.δ0 (a 1) * coordinateWronskian D a 0 3 + S.δ0 (a 3) * coordinateWronskian D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 1 0) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (addLeMul_20 (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * coordinateWronskian D a 2 1 + S.δ d (a 1) * coordinateWronskian D a 0 2 + S.δ d (a 2) * coordinateWronskian D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * coordinateWronskian D a 2 1 + S.δ0 (a 1) * coordinateWronskian D a 0 2 + S.δ0 (a 2) * coordinateWronskian D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 1 0) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (addLeMul_20 (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end permSign

section ring
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf Arithmetic.PadicValuationGraphs
variable {K : Type} [NormedField K] [Algebra K F]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem divEqMulInvMulMemMem (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a i ∈ R ∧ SubgroupMemPtsMulActionEquivMapOf.prodMemF δ a ∈ R := by
  have hep : ∀ i, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio δ a i ∈ R := fun i => by
    rw [SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10 D a i ∈ R := fun i => by
    rw [SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem placeMaxMembership (h : IndepCondition D a la) (i : Fin 4) : a i ∈ placeMax K (a 1) 1 := fun u hu => by
  have := h.filterInProof_10 u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem maxLeTotalMem (h : IndepCondition D a la) (i j : Fin 4) : natDegreeEqEval D a la i j ∈ placeMax K (a 1) 2 := placeMax.evalLePow (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.bindEqAdd.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using placeMaxMembership h i u hu
  have e : coordinateWronskian D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [coordinateWronskian, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem maxBound_51 (hs : IndepCondition D a la) (δ : F → F) (u : Valuation F Γ) (hu : PlaceImpl K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3) ≤ u ((algebraMap K F) la) * max 1 (u (a 1)) ^ 3 ∧
      u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1) ≤ u ((algebraMap K F) la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.bindEqAdd.ne
  have arithmeticActionDistBound : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using placeMaxMembership hs k u hu
  have isUnitDet : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (arithmeticActionDistBound k)
  have up : ∀ i j, u (coordinateWronskian D a i j) ≤ u ((algebraMap K F) la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [mulIdentity_99 hs, u.map_mul]; exact mul_le_mul_right (maxLeTotalMem hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := placeMax.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u ((algebraMap K F) la) * max 1 (u (a 1)) ^ 2)) ≤ u ((algebraMap K F) la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have maxLeMaxRightMap : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 = 4 * a 3 * (δ (a 0) * coordinateWronskian D a 2 1 + δ (a 1) * coordinateWronskian D a 0 2 + δ (a 2) * coordinateWronskian D a 1 0) :=
      addIdentity_1127 D δ n 3
    rw [maxLeMaxRightMap]
    refine (addLeMul_20 (by rw [hs.one, u.map_one]) (isUnitDet 0) (isUnitDet 1) (isUnitDet 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 = 4 * a 1 * (δ (a 0) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 0 + δ (a 3) * coordinateWronskian D a 0 2) :=
      addIdentity_1127 D δ n 1
    have e : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 0 + δ (a 3) * coordinateWronskian D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (addLeMul_20 u.map_one.le (isUnitDet 0) (isUnitDet 2) (isUnitDet 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem ltIffLtOfLeIffLeLt {w : Valuation F Γ} (nm : InfDetFinDimData K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w ((algebraMap K F) c) < w ((algebraMap K F) c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem addLePow_5 [IsAlgClosed K] (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.finsuppStrictBound g ≤ S.finsuppStrictBound ((algebraMap K F) c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, primrecGtUnpair⟩ := unitMapOne h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem comapEqValuation (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem algebraMapMemEval [IsAlgClosed K] (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : mvPolynomialInProof_3 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (siImpl a) μ)
    (h1Impl : Le K (a 1) (indepConditionFlow a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (y0Impl y1Impl : F) :
    S.finsuppStrictBound (((algebraMap K F) κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / (algebraMap K F) π -
      a 1 ^ 7 * (((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π) -
      (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π) < 1 := by
  have nm := hw.1
  have n := hs.bindEqAdd.ne
  have hla : (algebraMap K F) la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : (algebraMap K F) π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (arithmeticPos_6 _).le.trans hμ
  have hidImpl := mulEqPow_77 hs.bindEqAdd S.δ0
  have hMulIdentity_187 : SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a * natDegreeEqEval D a la 0 2 =
      a 1 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / (algebraMap K F) la - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / (a 1 * (algebraMap K F) la) := by
    calc SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a * natDegreeEqEval D a la 0 2 = SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a * coordinateWronskian D a 2 0 / (algebraMap K F) la := by rw [natDegreeEqEval, mul_div_assoc]
      _ = (a 1 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / a 3 - a 3 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / a 1)           / (algebraMap K F) la := by rw [hidImpl]
      _ = _ := by rw [hs.one]; ring
  have e : ((algebraMap K F) κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / (algebraMap K F) π -
      a 1 ^ 7 * (((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / (algebraMap K F) la - y0Impl) / (algebraMap K F) π) -
      (-((algebraMap K F) κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1) / (a 1 * (algebraMap K F) la) - y1Impl) / (algebraMap K F) π =
      (algebraMap K F) κ * natDegreeEqEval D a la 0 2 * (eeImpl a ^ 2 / 2 - SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a) / (algebraMap K F) π := by
    linear_combination ((algebraMap K F) κ / (algebraMap K F) π) * hMulIdentity_187
  rw [e]
  obtain ⟨c1, s1, n1⟩ := addLePow_5 S hw h2 m0 h1
  obtain ⟨c2, s2, n2Impl⟩ := addLePow_5 S hw h2 m0 h1Impl
  obtain ⟨c3Impl, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have toNNRealSubmodule : ‖c3Impl‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨ofNatCond, l1, l2Impl, mulBoundInProof_4⟩ := comapEqValuation c1 c2
  obtain ⟨c, expLeNorm, logLeMul, o⟩ := comapEqValuation ofNatCond c3Impl
  have twoInProof : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases mulBoundInProof_4 with rfl | rfl <;> assumption
    · have : mvPolynomialInProof_3 (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (arithmeticPos_6 _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [arithmeticEqPow _ 4 1 (by norm_num), toNNRealSubmodule, pow_one]
      exact this ▸ hμ
  have hCardEqGcongr : ‖c‖ ≤ 1 := twoInProof.trans hμ1
  have w1Impl : S.finsuppStrictBound ((algebraMap K F) c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact hCardEqGcongr); rwa [map_one, Valuation.map_one] at this
  have i2Impl : (algebraMap K F) 2 = (2 : F) := map_ofNat (algebraMap K F) 2
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← i2Impl]; exact (map_ne_zero (algebraMap K F)).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have hPowEqBy_699 : S.finsuppStrictBound 2 ≤ S.finsuppStrictBound ((algebraMap K F) c) ^ 2 := by
    rw [← i2Impl, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← toNNRealSubmodule]
    have a1 : ‖c3Impl‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) logLeMul 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hCardEqGcongr (by norm_num)
    linarith
  have mulBoundInProof : S.finsuppStrictBound (siImpl a) ≤ S.finsuppStrictBound ((algebraMap K F) c) := s1.trans ((nm _ _).2 (l1.trans expLeNorm))
  have constantCoeffEqAdd : S.finsuppStrictBound (indepConditionFlow a) ≤ S.finsuppStrictBound ((algebraMap K F) c) := s2.trans ((nm _ _).2 (l2Impl.trans expLeNorm))
  have H := powBoundInProof_1835 S.subgroupEquivIdentity memComplSingletonIff hPowEqBy_699 w1Impl hs.bindEqAdd.eq hs.one n (oneBound_170 S hw hs) mulBoundInProof constantCoeffEqAdd
  have q1Impl : S.finsuppStrictBound (natDegreeEqEval D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.finsuppStrictBound ((algebraMap K F) (κ * (2 * c ^ 2))) < S.finsuppStrictBound ((algebraMap K F) π) := by
    refine ltIffLtOfLeIffLeLt nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) twoInProof 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.finsuppStrictBound.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, map_mul, S.finsuppStrictBound.map_mul, map_mul, map_pow, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, i2Impl]
  exact mul_le_mul' (mul_le_of_le_one_right' q1Impl) H
end lastc

section mulLeOfLeOneRight
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem subLePow_3 (S : DualNumberInProof 2 K F D) (hs : IndepCondition D a la) (W : Γ) (_hW : 1 ≤ W) (ha : ∀ i, S.finsuppStrictBound (a i) ≤ W)
    (hp : ∀ i j, S.finsuppStrictBound (natDegreeEqEval D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 3 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3) ≤ S.finsuppStrictBound ((algebraMap K F) (8 * la)) * W ^ 3 ∧
      S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 1 / a 1 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / a 1) ≤ S.finsuppStrictBound ((algebraMap K F) (8 * la)) * W ^ 3 := by
  have n := hs.bindEqAdd.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.finsuppStrictBound (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.finsuppStrictBound 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ S.finsuppStrictBound ((algebraMap K F) la) * W ^ 2 := fun i j => by
    rw [mulIdentity_99 hs, S.finsuppStrictBound.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.finsuppStrictBound 4 * (S.finsuppStrictBound 2 * W * (S.finsuppStrictBound ((algebraMap K F) la) * W ^ 2)) = S.finsuppStrictBound ((algebraMap K F) (8 * la)) * W ^ 3 := by
    rw [map_mul (algebraMap K F), map_ofNat (algebraMap K F) 8, show (8 : F) = 4 * 2 by norm_num, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have hAddIdentity_238 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * coordinateWronskian D a 2 1 + S.δ d (a 1) * coordinateWronskian D a 0 2 +
        S.δ d (a 2) * coordinateWronskian D a 1 0) := addIdentity_1127 D _ n 3
    have hAddIdentity_266 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * coordinateWronskian D a 2 1 + S.δ0 (a 1) * coordinateWronskian D a 0 2 +
        S.δ0 (a 2) * coordinateWronskian D a 1 0) := addIdentity_1127 D _ n 3
    have e : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 3 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 = 4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 1 0) := by
      rw [hAddIdentity_238, hAddIdentity_266]; simp only [coordinateWronskian]; ring
    rw [e, ← fin]
    exact addLeMul_20 (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have coreInProof_54 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * coordinateWronskian D a 2 3 + S.δ d (a 2) * coordinateWronskian D a 3 0 +
        S.δ d (a 3) * coordinateWronskian D a 0 2) := addIdentity_1127 D _ n 1
    have modelInProof_8 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * coordinateWronskian D a 2 3 + S.δ0 (a 2) * coordinateWronskian D a 3 0 +
        S.δ0 (a 3) * coordinateWronskian D a 0 2) := addIdentity_1127 D _ n 1
    have e : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 1 / a 1 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / a 1 = 4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 0 2) := by
      rw [coreInProof_54, modelInProof_8, ← sub_div, div_eq_iff (n 1)]; simp only [coordinateWronskian]; ring
    rw [e, ← fin]
    exact addLeMul_20 S.finsuppStrictBound.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end mulLeOfLeOneRight

end Arithmetic.TwoAdicEighthPowers.LastcLtIffLtOfLeIffLeTheory
end
end

/- Source module TwoAdicResidueFields.SeventhPowerLevelAndCompletion -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers

theorem multiplicativeIff {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [logLeNatAbs, primrecSucc]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
theorem lamLeB {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.finsuppStrictBound g ≤ S.finsuppStrictBound h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [multiplicativeIff (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem ltOfNotGeNotGeLt {g h : F} (d : S.Dir) (a : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (lamLeB S d b)
theorem oneStrictBound_2 {g : F} (d : S.Dir) (a : S.finsuppStrictBound g < 1) : S.w d g < 1 := by
  simpa using ltOfNotGeNotGeLt S (h := 1) d (by simpa using a)
theorem primrecSuccIff_61 {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.finsuppStrictBound g = S.finsuppStrictBound ((algebraMap K F) c)) :
    S.w d g ≤ S.w d ((algebraMap K F) c) ↔ 0 ≤ primrecSucc (S.w d g) := by
  have hc : (algebraMap K F) c ≠ 0 := fun e => by simp [e, hg] at a
  rw [multiplicativeIff (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev ZetaCarrier : Type := IsLocalRing.ResidueField S.finsuppStrictBound.valuationSubring
def submoduleInProof_2 (f : F) : ZetaCarrier S := if h : S.finsuppStrictBound f ≤ 1 then IsLocalRing.residue S.finsuppStrictBound.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem submoduleEqIsLocalRing (a : S.finsuppStrictBound f ≤ 1) : submoduleInProof_2 S f = IsLocalRing.residue S.finsuppStrictBound.valuationSubring ⟨f, a⟩ := dite_eq_left a
theorem submoduleIdentity_15 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S (f + g) = submoduleInProof_2 S f + submoduleInProof_2 S g := by
  rw [submoduleEqIsLocalRing a, submoduleEqIsLocalRing b, submoduleEqIsLocalRing (S.finsuppStrictBound.map_add_le a b), ← map_add]; rfl
theorem eNNRealBound_2 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : S.finsuppStrictBound (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem submoduleIdentity_6 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S (f * g) = submoduleInProof_2 S f * submoduleInProof_2 S g := by
  rw [submoduleEqIsLocalRing a, submoduleEqIsLocalRing b, submoduleEqIsLocalRing (eNNRealBound_2 a b), ← map_mul]; rfl
theorem submoduleEqW : submoduleInProof_2 S 1 = 1 := by rw [submoduleEqIsLocalRing (by simp)]; exact map_one _
theorem submoduleEqZero (a : S.finsuppStrictBound f ≤ 1) : submoduleInProof_2 S f = 0 ↔ S.finsuppStrictBound f < 1 := by
  rw [submoduleEqIsLocalRing a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem submoduleEqZero_8 (a : S.finsuppStrictBound f < 1) : submoduleInProof_2 S f = 0 := (submoduleEqZero a.le).2 a
theorem submoduleIdentity_22 (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S (f - g) = submoduleInProof_2 S f - submoduleInProof_2 S g := by
  rw [eq_sub_iff_add_eq, ← submoduleIdentity_15 (S.finsuppStrictBound.map_sub_le a b) b, sub_add_cancel]
theorem submoduleIffToR (a : S.finsuppStrictBound f ≤ 1) (b : S.finsuppStrictBound g ≤ 1) : submoduleInProof_2 S f = submoduleInProof_2 S g ↔ S.finsuppStrictBound (f - g) < 1 := by
  rw [← submoduleEqZero (S.finsuppStrictBound.map_sub_le a b), submoduleIdentity_22 a b, sub_eq_zero]
theorem surjectiveSubmodule (x : ZetaCarrier S) : ∃ f, S.finsuppStrictBound f ≤ 1 ∧ submoduleInProof_2 S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, submoduleEqIsLocalRing f.2⟩
def up (x : ZetaCarrier S) : F := (surjectiveSubmodule x).choose
theorem powBoundInProof_196 (x : ZetaCarrier S) : S.finsuppStrictBound (up x) ≤ 1 := (surjectiveSubmodule x).choose_spec.1
theorem submoduleLtOne (a : S.finsuppStrictBound f ≤ 1) : S.finsuppStrictBound (up (submoduleInProof_2 S f) - f) < 1 := (submoduleIffToR (powBoundInProof_196 _) a).1 (surjectiveSubmodule _).choose_spec.2
def morGt (d : S.Dir) (x : ZetaCarrier S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem morGtIdentity_2 (d : S.Dir) (a : S.finsuppStrictBound f = 1) : morGt d (submoduleInProof_2 S f) = S.w d f := by
  rw [morGt, ite_eq_right (fun e => ((submoduleEqZero a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (ltOfNotGeNotGeLt S d (a ▸ submoduleLtOne a.le))
theorem morGtEqZero (d : S.Dir) : morGt d 0 = 0 := ite_eq_left rfl
theorem morGtBound_2 (d : S.Dir) (a : S.finsuppStrictBound f ≤ 1) : morGt d (submoduleInProof_2 S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [submoduleEqZero_8 b, morGtEqZero]; exact zero_le
  · exact (morGtIdentity_2 d b).le
theorem xEqSubmodule_2 (x : ZetaCarrier S) : x = 0 ∨ ∃ f, S.finsuppStrictBound f = 1 ∧ submoduleInProof_2 S f = x := by
  obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
  exact a.lt_or_eq.imp submoduleEqZero_8 fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (ZetaCarrier S) Γ where
  toFun := morGt d
  map_zero' := morGtEqZero d
  map_one' := by rw [← submoduleEqW, morGtIdentity_2 d (by simp), map_one]
  map_mul' x y := by
    rcases xEqSubmodule_2 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, morGtEqZero, zero_mul]
    rcases xEqSubmodule_2 y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, morGtEqZero, mul_zero]
    rw [← submoduleIdentity_6 a.le b.le, morGtIdentity_2 d a, morGtIdentity_2 d b, morGtIdentity_2 d (by rw [map_mul, a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show morGt d (x + y) ≤ max (morGt d x) (morGt d y)
    rcases xEqSubmodule_2 x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases xEqSubmodule_2 y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← submoduleIdentity_15 a.le b.le, morGtIdentity_2 d a, morGtIdentity_2 d b]
    exact (morGtBound_2 d (S.finsuppStrictBound.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem morGtIdentity_4 (d : S.Dir) (x : ZetaCarrier S) : val d x = morGt d x := rfl
variable (S) in
def coeffEqSupport : Subfield (ZetaCarrier S) := {
  carrier := {x | ∃ c : K, S.finsuppStrictBound ((algebraMap K F) c) ≤ 1 ∧ submoduleInProof_2 S ((algebraMap K F) c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact eNNRealBound_2 ha hb, by rw [map_mul, submoduleIdentity_6 ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, submoduleEqW]⟩, add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.finsuppStrictBound.map_add_le ha hb, by rw [map_add, submoduleIdentity_15 ha hb]⟩
  zero_mem' := ⟨0, by simp, submoduleEqZero_8 (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, submoduleIdentity_22 (by simp) ha, submoduleEqZero_8 (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [submoduleEqZero_8 b, inv_zero, submoduleEqZero_8 (by simp)]⟩
    · have h0 : (algebraMap K F) a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.finsuppStrictBound ((algebraMap K F) a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← submoduleIdentity_6 h1 ha, map_inv₀, inv_mul_cancel₀ h0, submoduleEqW] }

theorem normBoundInProof_5 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
theorem valuationLtOne_16 (a : S.finsuppStrictBound f < 1) (b : S.finsuppStrictBound g ≤ 1) : S.finsuppStrictBound (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem oneBound_462 (h : LevelSeven.PrimrecSuccBaseCondition S ∅) : ∃ c : K, c ≠ 0 ∧ (∀ g, S.finsuppStrictBound (D g / (algebraMap K F) c) ≤ S.finsuppStrictBound g) ∧
    (∀ g, S.finsuppStrictBound g ≤ 1 → S.finsuppStrictBound (D g / (algebraMap K F) c) < 1 → ∃ a, S.finsuppStrictBound a ≤ 1 ∧ S.finsuppStrictBound (g - a * a) < 1) ∧
    ∀ g d, S.finsuppStrictBound g = 1 → S.finsuppStrictBound (D g / (algebraMap K F) c) = 1 → S.w d g ≤ 1 → S.w d (D g / (algebraMap K F) c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : (algebraMap K F) c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.finsuppStrictBound ((algebraMap K F) c) := zero_lt_iff.2 (S.finsuppStrictBound.ne_zero_iff.2 c0)
  have p2 : 0 < S.finsuppStrictBound τ := zero_lt_iff.2 (S.finsuppStrictBound.ne_zero_iff.2 h0)
  have e : S.finsuppStrictBound (D τ) = S.finsuppStrictBound ((algebraMap K F) c) * S.finsuppStrictBound τ := by rw [← hc, ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.finsuppStrictBound (D g / (algebraMap K F) c) ≤ S.finsuppStrictBound g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.finsuppStrictBound (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le normBoundInProof_5 hg)
    have r2 : S.finsuppStrictBound (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.finsuppStrictBound.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.finsuppStrictBound a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 r2.1
    have hb : S.finsuppStrictBound (τ * b * (D b / (algebraMap K F) c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have addBound : S.finsuppStrictBound (D τ / (algebraMap K F) c * b ^ 2) < 1 := by
      have := S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt (S.finsuppStrictBound.map_sub_lt hD ((hE _).trans_lt r1))
        (valuationLtOne_16 normBoundInProof_5 (eNNRealBound_2 ha ((hE a).trans ha)))) (valuationLtOne_16 normBoundInProof_5 hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at addBound
    refine ⟨a, ha, ?_⟩
    have := S.finsuppStrictBound.map_add_lt r1 addBound
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have g0Impl : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g g0Impl (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((primrecSuccIff_61 S (c := 1) d g0Impl (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (primrecSuccIff_61 S d d0 hD).2 this

theorem submoduleIdentity_257 {c : K} (hE : ∀ g, S.finsuppStrictBound (D g / (algebraMap K F) c) ≤ S.finsuppStrictBound g) (a : S.finsuppStrictBound f ≤ 1) :
    submoduleInProof_2 S (D (up (submoduleInProof_2 S f)) / (algebraMap K F) c) = submoduleInProof_2 S (D f / (algebraMap K F) c) := by
  rw [submoduleIffToR ((hE _).trans (powBoundInProof_196 _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (submoduleLtOne a)

def tosubmoduleCompletion (h : LevelSeven.PrimrecSuccBaseCondition S ∅) : submoduleCompletion (ZetaCarrier S) where
  D := S.Dir
  v := val
  C := coeffEqSupport S
  two := by rw [← one_add_one_eq_two, ← submoduleEqW, ← submoduleIdentity_15 (by simp) (by simp), one_add_one_eq_two, submoduleEqZero_8 normBoundInProof_5]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (morGtBound_2 d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (oneStrictBound_2 S d b).le
    · simpa using (primrecSuccIff_61 S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases xEqSubmodule_2 x with rfl | ⟨f, a, rfl⟩
    · exact (coeffEqSupport S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => morGtIdentity_2 d a ▸ hx d
    have h1 : S.finsuppStrictBound ((algebraMap K F) c) ≤ 1 := by simpa using S.finsuppStrictBound.map_sub_le a.le hc.le
    exact ⟨c, h1, ((submoduleIffToR a.le h1).2 hc).symm⟩
  aevalEqPolynomial x := submoduleInProof_2 S (D (up x) / (algebraMap K F) (oneBound_462 h).choose)
  addIdentity_315 x y := by
    have hE := (oneBound_462 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    obtain ⟨g, b, rfl⟩ := surjectiveSubmodule y
    rw [← submoduleIdentity_15 a b, submoduleIdentity_257 hE a, submoduleIdentity_257 hE b, submoduleIdentity_257 hE (S.finsuppStrictBound.map_add_le a b), map_add, add_div,
      submoduleIdentity_15 ((hE _).trans a) ((hE _).trans b)]
  hPowIdentity_6 x y := by
    have hE := (oneBound_462 h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    obtain ⟨g, b, rfl⟩ := surjectiveSubmodule y
    have a2 := eNNRealBound_2 a a
    rw [pow_two, ← submoduleIdentity_6 a a, ← submoduleIdentity_6 a2 b, submoduleIdentity_257 hE b, submoduleIdentity_257 hE (eNNRealBound_2 a2 b), ← submoduleIdentity_6 a2 ((hE _).trans b),
      submoduleIffToR ((hE _).trans (eNNRealBound_2 a2 b)) (eNNRealBound_2 a2 ((hE _).trans b))]
    convert valuationLtOne_16 normBoundInProof_5 (eNNRealBound_2 (eNNRealBound_2 a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  valueEqZero_379 := by
    rw [← submoduleEqW, submoduleIdentity_257 (oneBound_462 h).choose_spec.2.1 (by simp)]; exact submoduleEqZero_8 (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (oneBound_462 h).choose_spec
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    rw [submoduleIdentity_257 hE a, submoduleEqZero ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨submoduleInProof_2 S b, by rw [pow_two, ← submoduleIdentity_6 hb hb, submoduleIffToR a (eNNRealBound_2 hb hb)]; exact e⟩
  evalLeAevalIdentity d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (oneBound_462 h).choose_spec
    obtain ⟨f, a, rfl⟩ := surjectiveSubmodule x
    rw [submoduleIdentity_257 hE a]
    refine (morGtBound_2 d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (oneStrictBound_2 S d b).le
    · have a1 : S.finsuppStrictBound f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (morGtIdentity_2 d a1 ▸ hx)

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicResidueFields.Term3 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial IntermediateField

theorem cNeValuation {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {y : L}
    (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) : ∀ P : k[X], P ≠ 0 → P.natDegree = n → v (aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [aeval_C]; exact hk _ (C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [natDegree_mul (X_sub_C_ne_zero c) q0, natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem algebraMapLtOne_2 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {t : L} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) : ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => cNeValuation v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ g0Impl
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => g0Impl (Subtype.ext (by simp [e]))
  have h6Impl : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := h6Impl
  obtain ⟨Q, hQ, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C] at e
  have h7 : v (aeval t Q.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have h8Impl := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h8Impl
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h8Impl

theorem pointsInProof_6 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : IsCurveFunctionField k L) :
    (pointsImpl k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (aeval t : k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X * P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => algebraMapLtOne_2 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((octic_map_nonzero _).2 hc)))] at this

theorem padicAlgClEquiv : Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1 : Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
omit [CharZero K] in
theorem xIdentity_223 {x : F} {c : K} {n : ℕ} (hn : n ≠ 0) (e : x ^ n = (algebraMap K F) c) : ∃ r, x = (algebraMap K F) r := by
  have : IsIntegral K x := IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (e ▸ isIntegral_algebraMap)
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible this))
  exact ⟨r, hr.symm⟩
omit [IsAlgClosed K] in
theorem aevalIdentity_8 (h : PairSpaceCondition D) {x y : F} (_hy : y ≠ 0) (e : x ^ 8 + y ^ 8 = 1) : D x = 0 := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have e1 : x ^ 7 * D x + y ^ 7 * D y = 0 := by
    have := congrArg D e
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    linear_combination (1 / 8) * this
  have e2 : D x = y ^ 7 * (y * D x - x * D y) := by linear_combination x * e1 - D x * e
  have key : ∀ n ≤ 1, ∃ c, x ^ n * (y * D x - x * D y) = (algebraMap K F) c := fun n hn => h.const _ fun u hu => by
    rcases le_or_gt (u x) 1 with b | b
    · have b' : u y ≤ 1 := (pow_le_one_iff_of_nonneg zero_le (by norm_num : 8 ≠ 0)).1 (by
        rw [← map_pow, show y ^ 8 = 1 - x ^ 8 by linear_combination e]
        exact u.map_sub_le (map_one u).le (by rw [map_pow]; exact pow_le_one' b 8))
      rw [map_mul, map_pow]
      refine mul_le_one' (pow_le_one' b n) (u.map_sub_le ?_ ?_) <;> rw [map_mul]
      exacts [mul_le_one' b' (h.reg u hu _ b), mul_le_one' b (h.reg u hu _ b')]
    · have p : 0 < u x := zero_lt_one.trans b
      have x0 : x ≠ 0 := u.ne_zero_iff.1 p.ne'
      have b' : u y = u x := (pow_left_inj₀ zero_le zero_le (by norm_num : 8 ≠ 0)).1 (by
        rw [← map_pow, ← map_pow, show y ^ 8 = 1 - x ^ 8 by linear_combination e]
        exact u.map_sub_eq_of_lt_right (by rw [map_one, map_pow]; exact one_lt_pow₀ b (by norm_num)))
      have b2Impl := h.reg u hu x⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ b.le)
      rw [D.leibniz_inv, smul_eq_mul, e2, neg_mul, Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, map_inv₀, b',
        ← mul_assoc, show (u x)⁻¹ ^ 2 * u x ^ 7 = u x ^ 5 by
          rw [inv_pow, show 7 = 2 + 5 from rfl, pow_add, inv_mul_cancel_left₀ (pow_ne_zero 2 p.ne')]] at b2Impl
      rw [map_mul, map_pow]
      exact (mul_le_mul' (pow_le_pow_right' b.le (by omega)) le_rfl).trans b2Impl
  obtain ⟨c, hc⟩ := key 0 zero_le_one
  obtain ⟨c', hc'⟩ := key 1 le_rfl
  rw [pow_zero, one_mul] at hc
  rcases eq_or_ne c 0 with rfl | c0
  · rw [e2, hc, map_zero, mul_zero]
  · rw [hc, pow_one, ← eq_div_iff ((octic_map_nonzero _).2 c0), ← map_div₀] at hc'
    rw [hc', Derivation.map_algebraMap]
omit [IsAlgClosed K] in
theorem mulIdentity_1143 (h : PairSpaceCondition D) {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (e : x ^ 8 + y ^ 8 = z ^ 8) :
    (∃ c, x = (algebraMap K F) c * z) ∧ ∃ c, y = (algebraMap K F) c * z := by
  have e' : (x / z) ^ 8 + (y / z) ^ 8 = 1 := by rw [div_pow, div_pow, ← add_div, e, div_self (pow_ne_zero 8 hz)]
  obtain ⟨c, hc⟩ := h.ker _ (aevalIdentity_8 h (div_ne_zero hy hz) e')
  obtain ⟨d, hd⟩ := h.ker _ (aevalIdentity_8 h (div_ne_zero hx hz) ((add_comm _ _).trans e'))
  exact ⟨⟨c, (div_eq_iff hz).1 hc⟩, d, (div_eq_iff hz).1 hd⟩
omit [IsAlgClosed K] in
theorem oneIdentity_289 (W : FourTermEighthPowers.FrameGenusCondition) (h : PairSpaceCondition D) {a : Fin 4 → F} (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hc : ∀ j, ¬ ∀ i, ∃ c, a i = (algebraMap K F) c * a j) (h1 : a 0 ^ 8 ≠ a 1 ^ 8) (h2 : a 0 ^ 8 ≠ a 2 ^ 8)
    (h3 : a 0 ^ 8 + a 3 ^ 8 ≠ 0) : FourTermEighthPowers.SubMatrixRelEqCases D a ∧ ∀ u, PlaceImpl K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1 := by
  have four : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := fun a b c d i => by
    fin_cases i
    exacts [a, b, c, d]
  have z : ∀ {x y : F}, x = 0 → ∃ c, x = (algebraMap K F) c * y := fun e => ⟨0, by simp [e]⟩
  have o : ∀ x : F, ∃ c, x = (algebraMap K F) c * x := fun x => ⟨1, by simp⟩
  have h4 : a 3 ^ 8 ≠ a 2 ^ 8 := fun b => h1 (by linear_combination e - b)
  have h5 : a 3 ^ 8 ≠ a 1 ^ 8 := fun b => h2 (by linear_combination e - b)
  have h6Impl : a 1 ^ 8 + a 2 ^ 8 ≠ 0 := e ▸ h3
  have ne : ∀ i, a i ≠ 0 := by
    refine four (fun b => ?_) (fun b => ?_) (fun b => ?_) fun b => ?_
    · obtain ⟨c1, c2⟩ := mulIdentity_1143 h (x := a 1) (y := a 2) (z := a 3) (fun c => h1 (by rw [b, c])) (fun c => h2 (by rw [b, c]))
        (fun c => h3 (by simp [b, c])) (by simpa [b] using e.symm)
      exact hc 3 (four (z b) c1 c2 (o _))
    · obtain ⟨c1, c2⟩ := mulIdentity_1143 h (x := a 0) (y := a 3) (z := a 2) (fun c => h1 (by rw [b, c])) (fun c => h5 (by rw [b, c]))
        (fun c => h6Impl (by simp [b, c])) (by simpa [b] using e)
      exact hc 2 (four c1 (z b) (o _) c2)
    · obtain ⟨c1, c2⟩ := mulIdentity_1143 h (x := a 0) (y := a 3) (z := a 1) (fun c => h2 (by rw [b, c])) (fun c => h4 (by rw [b, c]))
        (fun c => h6Impl (by simp [b, c])) (by simpa [b] using e)
      exact hc 1 (four c1 (o _) (z b) c2)
    · obtain ⟨c1, c2⟩ := mulIdentity_1143 h (x := a 1) (y := a 2) (z := a 0) (fun c => h5 (by rw [b, c])) (fun c => h4 (by rw [b, c]))
        (fun c => h3 (by simp [b, c])) (by simpa [b] using e.symm)
      exact hc 0 (four (o _) c1 c2 (z b))
  obtain ⟨w1Impl, -, submoduleExpSym⟩ := W K F D ![1, -1, -1, 1] a h (fun i => ⟨by fin_cases i <;> simp, ne i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e) (fun i j hij b => by
      fin_cases i <;> fin_cases j <;> try exact hij rfl
      all_goals simp at b
      all_goals first | exact h1 (by linear_combination b) | exact h2 (by linear_combination b) | exact h3 (by linear_combination b) | exact h4 (by linear_combination b) | exact h5 (by linear_combination b) | exact h6Impl (by linear_combination -b))
    (by_contra fun b => hc 0 fun i => by
      have b1Impl : a 0 * D (a i) - a i * D (a 0) = 0 := by_contra fun c => b ⟨0, i, c⟩
      obtain ⟨c, hc⟩ := h.ker (a i / a 0) (by rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, b1Impl, mul_zero])
      exact ⟨c, (div_eq_iff (ne 0)).1 hc⟩)
  exact ⟨⟨e, ne, ⟨h1, h2, h3⟩, w1Impl⟩, submoduleExpSym⟩
end

theorem notOrHc : ArithmeticCondition_168 := by
  intro hG hW W hL hO L _ _ a hC hg e hc
  by_contra h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc' : ∀ j, ¬ ∀ i, ∃ c, a i = algebraMap ℂ L c * a j := fun j b => by
    choose c hc' using b
    exact hc ⟨a j, c, hc'⟩
  rcases hG ℂ L hC hg (pointsInProof_6 hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, f3Impl⟩
  · obtain ⟨D, u, hD, hu, b⟩ := hL ℂ L t hC ht
    obtain ⟨g, g1, g2⟩ := (oneIdentity_289 W hD e hc' h1 h2 h3).2 u hu
    exact (b g g1).ne g2
  obtain ⟨φ⟩ := padicAlgClEquiv
  obtain ⟨F, _, _, D, j, -, -, q, hj, -⟩ := hW 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 f3Impl
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := q rfl
  have inj := j.injective
  have totalDegreeIffEval : ∀ c, ∃ r, algebraMap (PadicAlgCl 2) F c = j (algebraMap ℂ L r) := fun c =>
    ⟨φ.symm c, by rw [hj]; simp⟩
  have S := (oneIdentity_289 W q1Impl (a := fun i => j (a i)) (by simpa using congrArg j e) (fun k b => hc' k fun i => by
      obtain ⟨c, hc⟩ := b i
      obtain ⟨r, hr⟩ := totalDegreeIffEval c
      exact ⟨r, inj (by rw [map_mul, ← hr]; exact hc)⟩)
    (fun b => h1 (inj (by simpa using b))) (fun b => h2 (inj (by simpa using b)))
    fun b => h3 (inj (by simpa using b))).1
  have n2Impl : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := by
    have := PadicAlgCl.norm_extends 2 (2 : ℚ_[2])
    have b := Padic.norm_p (p := 2)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at b
    rw [b] at this
    rw [one_div, ← this]; congr 1
  obtain ⟨σ, α, A, B, C, E, e0, e1, e2, e3Impl, e4, e5, e6⟩ := hO _ F D _ 1 n2Impl q1Impl q2Impl q3Impl S
  have tm : ∀ i, algebraMapIff (fun i => j (a i)) i = j (algebraMapIff a i) := fun i => by fin_cases i <;> simp [algebraMapIff]
  have sq : ∀ i, algebraMapIff a i ^ 2 = a i ^ 16 := fun i => by fin_cases i <;> simp [algebraMapIff] <;> ring
  have rtImpl : ∀ {X : F} (i), (X ^ 8) ^ 2 = j (algebraMapIff a i) ^ 2 → ∃ r, X = j r := fun {X} i b => by
    obtain ⟨c, hc⟩ := xIdentity_223 (K := PadicAlgCl 2) (x := X / j (a i)) (c := 1) (n := 16) (by norm_num) (by
      rw [div_pow, map_one, div_eq_one_iff_eq (pow_ne_zero _ (S.ne i)), ← map_pow, ← sq, map_pow, ← b]; ring)
    obtain ⟨r, hr⟩ := totalDegreeIffEval c
    exact ⟨algebraMap ℂ L r * a i, by rw [map_mul, ← hr, ← hc, div_mul_cancel₀ _ (S.ne i)]⟩
  rw [tm] at e1 e2 e3Impl e4
  obtain ⟨A, rfl⟩ := rtImpl (X := A) (σ 0) (by rw [e1])
  obtain ⟨B, rfl⟩ := rtImpl (X := B) (σ 1) (by rw [e2])
  obtain ⟨C, rfl⟩ := rtImpl (X := C) (σ 2) (by rw [e3Impl, neg_sq])
  obtain ⟨E, rfl⟩ := rtImpl (X := E) (σ 3) (by rw [e4, neg_sq])
  obtain ⟨c, rfl⟩ := xIdentity_223 (K := PadicAlgCl 2) (c := 2) four_ne_zero (e0.trans (map_ofNat _ 2).symm)
  obtain ⟨r, hr⟩ := totalDegreeIffEval c
  rw [hr] at e0 e5 e6
  refine h4 ⟨σ, algebraMap ℂ L r, A, B, C, E, inj ?_, inj ?_, inj ?_, inj ?_, inj ?_, inj ?_, inj ?_⟩ <;>
    simp only [map_pow, map_add, map_mul, map_neg, map_ofNat] <;> assumption

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.Hstep -/
section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ} {t S x : κ} {k : ℕ}

theorem maxIdentity_22 (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem mulIff_59 (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, maxIdentity_22, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem sNotMem_4 (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem powIdentity_1192 (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (sNotMem_4 ht hS) ((mulIff_59 hS).1 hα) ((mulIff_59 hS).1 hβ) (by rw [e, ← hS]; ring)

theorem reprIff (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.comapIdentity hm).mul H.sumIffAeval)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := l2Impl ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := powIdentity_1192 ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem hstepImpl (hS : S ^ 2 = t) {q₁ q₂ m1 prodEqMul a1 b1Impl a2 b2Impl MatrixIffCondition Y epsilonEpsilonSpec : κ} (h1 : G.H S 1 a1) (h1Impl : G.H S 1 b1Impl)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 b2Impl) (c1 : m1 ∈ G.C) (c2 : prodEqMul ∈ G.C) (continuousGtFderiv : MatrixIffCondition ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 epsilonEpsilonSpec)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + b1Impl) (e2 : q₂ = prodEqMul * S ^ 2 + S ^ 3 * a2 + b2Impl)
    (e : t * (MatrixIffCondition * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + epsilonEpsilonSpec) :
    ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, MatrixIffCondition * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1Impl + prodEqMul * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2Impl +
      S ^ 4 * b1Impl ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + n2Impl := by
  have mvPolynomialInl_2 : G.H S 6 Y := (mulIff_59 hS).1 hY
  have hMulIffIdentity : G.H S 6 epsilonEpsilonSpec := (mulIff_59 hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = MatrixIffCondition * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1Impl + prodEqMul * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2Impl +
      S ^ 4 * b1Impl ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = epsilonEpsilonSpec + prodEqMul ^ 2 * S ^ 6 + S ^ 2 * b2Impl ^ 2 := ⟨_, rfl⟩
  have constInProof_2 : G.H S 8 P := by rw [hP]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have hMemOfMemNhdsWithinIdentity : G.H S 6 U := by rw [hU]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have gVImpl : G.H S 6 V := by rw [hV]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * b1Impl + S ^ 12 * b1Impl * m1 + S ^ 7 * a2 * prodEqMul + S ^ 5 * a2 * b2Impl + S ^ 4 * b2Impl * prodEqMul - epsilonEpsilonSpec) * G.two
  have hn1 : U ∈ G.C := (equivEqZero (n := 14) (j := 0) (topInProof_8 14) hMemOfMemNhdsWithinIdentity (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) key.symm).toC
  have eVImpl : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have matrixGeneralLinearGroup_3 : G.H S 8 (P + S ^ 8 * U) := (constInProof_2.add ((H.sumIffAeval.pow 8).mul (H.comapIdentity hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (equivEqZero (n := 6) (j := 0) (topInProof_8 6) matrixGeneralLinearGroup_3 gVImpl eVImpl).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem cardIffValuationIdentity (ht : S ∉ G.C) {m1 prodEqMul a1 b1Impl a2 b2Impl MatrixIffCondition n1 n2Impl : κ} (h1 : G.H S 1 a1) (h1Impl : G.H S 1 b1Impl)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 b2Impl) (c1 : m1 ∈ G.C) (c2 : prodEqMul ∈ G.C) (continuousGtFderiv : MatrixIffCondition ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : n2Impl ∈ G.C)
    (e : MatrixIffCondition * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + b1Impl + prodEqMul * S ^ 6 + S ^ 7 * a2 + S ^ 4 * b2Impl +
      S ^ 4 * b1Impl ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + n2Impl) :
    b1Impl = n2Impl ∧ a2 = n1 * S ∧ m1 = 0 ∧ prodEqMul = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ b2Impl = j + MatrixIffCondition + n1 ^ 2 + n2Impl ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 5 * a2 + S ^ 2 * b2Impl + S ^ 2 * b1Impl ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have matrixGeneralLinearGroup_2 : G.H S 6 R := by rw [hR]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have eRImpl : b1Impl + n2Impl = S ^ 2 * R := by rw [hR]; linear_combination -e + (b1Impl - n1 * S ^ 8) * two
  have gb : G.H S 1 (b1Impl + n2Impl) := by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add)); decide)
  have intermediateFieldFrame := aevalIff ht (topInProof_8 2) matrixGeneralLinearGroup_2 gb eRImpl (by norm_num)
  have hb1 : b1Impl = n2Impl := by linear_combination eRImpl + S ^ 2 * intermediateFieldFrame - n2Impl * two
  have toFunInvFun_2 : MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 5 * a2 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact intermediateFieldFrame
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have hFacts_3 : G.H S 1 g := by rw [hg]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)
  have e2 : MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination toFunInvFun_2 + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have hTwo : G.H S 4 (MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have g0Impl := aevalIff ht (topInProof_8 5) hFacts_3 hTwo e2 (by norm_num)
  have ha2Impl : a2 = n1 * S := by linear_combination -hg + g0Impl - n1 * S * two
  have evalElimGt : MatrixIffCondition * S ^ 2 + m1 + S * a1 + prodEqMul * S ^ 4 + S ^ 2 * b2Impl + S ^ 2 * n2Impl ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * g0Impl
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + prodEqMul * S ^ 3 + S * (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have mvPolynomialInl : G.H S 4 X := by rw [hX]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have e3Impl : m1 = S * X := by
    rw [hX]; linear_combination evalElimGt - (S * a1 + prodEqMul * S ^ 4 + S ^ 2 * (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, xNeZeroIsHomogeneousXNotMem⟩ := zero' ht c1 mvPolynomialInl e3Impl
  obtain ⟨Z, hZIdentity⟩ : ∃ Z, Z = prodEqMul * S ^ 2 + MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have dualNumberModel_2 : G.H S 2 Z := by rw [hZIdentity]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have eZ : a1 = S ^ 1 * Z := by
    rw [hZIdentity]; linear_combination xNeZeroIsHomogeneousXNotMem - hX - (prodEqMul * S ^ 3 + S * (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2)) * two
  have hZImpl : Z ∈ G.C := (equivEqZero (n := 1) (j := 0) (topInProof_8 1) dualNumberModel_2 h1 eZ).toC
  have eW : Z + MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2 = S ^ 2 * prodEqMul := by
    linear_combination hZIdentity + (MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2) * two
  have subalgebraEqTop : G.H S 1 (Z + MatrixIffCondition + b2Impl + n2Impl ^ 2 + n1 ^ 2) :=
    ((((H.comapIdentity hZImpl).add (H.comapIdentity continuousGtFderiv)).add h2').add ((H.comapIdentity d2).pow 2) |>.add ((H.comapIdentity d1).pow 2)).mono (by norm_num)
  have hm2Impl := aevalIff ht (topInProof_8 2) (H.comapIdentity c2) subalgebraEqTop eW (by norm_num)
  exact ⟨hb1, ha2Impl, hm1, hm2Impl, Z, hZImpl, by linear_combination eZ,
    by linear_combination -hZIdentity - S ^ 2 * hm2Impl - (MatrixIffCondition + n1 ^ 2 + n2Impl ^ 2) * two⟩

theorem powIdentity_232 (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 prodEqMul MatrixIffCondition y₁ famZMod_33 y₂ y₂' Y epsilonEpsilonSpec : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : prodEqMul ∈ G.C) (continuousGtFderiv : MatrixIffCondition ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 famZMod_33) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 epsilonEpsilonSpec)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + famZMod_33) (b₂ : (q₂ + prodEqMul * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (MatrixIffCondition * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + epsilonEpsilonSpec) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, q₁ = j * t ^ 2 + n2Impl ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, b1Impl, h1, h1Impl, e1⟩ := reprIff ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, b2Impl, h2, h2', e2⟩ := reprIff ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, n2Impl, d2, E⟩ := hstepImpl hS h1 h1Impl h2 h2' c1 c2 continuousGtFderiv hY hY' e1 e2 e
  obtain ⟨hb1, ha2Impl, hm1, hm2Impl, j, hj, ha1Impl, hb2⟩ := cardIffValuationIdentity (sNotMem_4 ht hS) h1 h1Impl h2 h2' c1 c2 continuousGtFderiv d1 d2 E
  refine ⟨j, hj, j + MatrixIffCondition + n1 ^ 2 + n2Impl ^ 2, ?_, n1, d1, n2Impl, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj continuousGtFderiv) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, ha1Impl, hb1]; ring
  · rw [e2, ← hS, hm2Impl, ha2Impl, hb2]; ring
end submoduleCompletion

end Arithmetic.TwoAdicEighthPowers
end
