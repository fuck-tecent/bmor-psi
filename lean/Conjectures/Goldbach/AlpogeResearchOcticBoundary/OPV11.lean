import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.PadicAlgClIsUltrametricDist -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace uniformPointsCard

section Helpers


def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valueNeZero_93 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mulEqAdd_5 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem lieEqFinrank {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, logLeNatAbs, primrecSucc]

theorem sizeCarrier {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : IsHomogeneousSubalgebraCondition p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : IsHomogeneousSubalgebraCondition p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp


variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem algebraMapBound (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [multiplicativeIdentity h0, hn, hr, neg_zero]

theorem valuationLeMax_2 (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have hpF : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [hpF, algebraMapBound v hr hn hx, algebraMapBound v hr hn hp0, algebraMapBound v hr hn ht, mulEqAdd_5, lieEqFinrank]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

end Helpers

section NormedFieldValuationMaxPadicAlgCl

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]

structure NormedFieldValuationMaxPadicAlgCl (K : Type) [NormedField K] [Algebra K F] (w : Valuation F Γ) (π : Γ) (e : F → F) :
    Prop where
  add : ∀ g h, w (e (g + h) - e g - e h) ≤ π * max (w g) (w h)
  mul : ∀ g h, w (e (g * h) - g * e h - h * e g) ≤ π * (w g * w h)
  coeffEqSupport : ∀ t : K, e (algebraMap K F t) = 0

variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem NormedFieldValuationMaxPadicAlgCl.aevalIff (h : NormedFieldValuationMaxPadicAlgCl K w π e) : e 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem NormedFieldValuationMaxPadicAlgCl.mprInProof (h : NormedFieldValuationMaxPadicAlgCl K w π e) {ι : Type} (s : Finset ι) (f : ι → F) (r : Γ)
    (h1 : ∀ i ∈ s, w (f i) ≤ r) (h2 : ∀ i ∈ s, w (e (f i)) ≤ π * r) :
    w (e (∑ i ∈ s, f i)) ≤ π * r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.aevalIff, Valuation.map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ r :=
      w.map_sum_le (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have e1 := h.add (f a) (∑ i ∈ s, f i)
    have hidImpl : e (f a + ∑ i ∈ s, f i) = (e (f a + ∑ i ∈ s, f i) - e (f a) - e (∑ i ∈ s, f i))
        + e (f a) + e (∑ i ∈ s, f i) := by ring
    rw [hidImpl]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) (h2 a (Finset.mem_insert_self a s)))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul_right (max_le (h1 a (Finset.mem_insert_self a s)) hs) π

theorem NormedFieldValuationMaxPadicAlgCl.pow (h : NormedFieldValuationMaxPadicAlgCl K w π e) {z : F} (hz : w z ≤ 1) (hValueEqZero_24 : e z = 0) (n : ℕ) :
    w (e (z ^ n)) ≤ π := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap K F), h.coeffEqSupport, Valuation.map_zero]; exact zero_le
  | succ n ih =>
    have e1 := h.mul (z ^ n) z
    rw [hValueEqZero_24, mul_zero, sub_zero] at e1
    have hidImpl : e (z ^ (n + 1)) = (e (z ^ n * z) - z * e (z ^ n)) + z * e (z ^ n) := by
      rw [pow_succ]; ring
    rw [hidImpl]
    refine w.map_add_le (e1.trans ?_) ?_
    · calc π * (w (z ^ n) * w z) ≤ π * 1 :=
            mul_le_mul_right (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz n) hz) π
        _ = π := mul_one π
    · rw [map_mul]
      calc w z * w (e (z ^ n)) ≤ 1 * π := mul_le_mul' hz ih
        _ = π := one_mul π

theorem NormedFieldValuationMaxPadicAlgCl.starRingEndEqPadicAlgCl (h : NormedFieldValuationMaxPadicAlgCl K w π e) {z : F} (hz : w z ≤ 1) (hValueEqZero_24 : e z = 0) (P : K[X]) :
    w (e (aeval z P)) ≤ π * P.support.sup fun n => w (algebraMap K F (P.coeff n)) := by
  set r := P.support.sup fun n => w (algebraMap K F (P.coeff n)) with hr
  have hle : ∀ i ∈ P.support, w (algebraMap K F (P.coeff i)) ≤ r := fun i hi =>
    Finset.le_sup (f := fun n => w (algebraMap K F (P.coeff n))) hi
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  refine h.mprInProof _ _ r (fun i hi => ?_) (fun i hi => ?_)
  · rw [map_mul, map_pow]
    calc w (algebraMap K F (P.coeff i)) * w z ^ i ≤ r * 1 :=
          mul_le_mul' (hle i hi) (pow_le_one' hz i)
      _ = r := mul_one r
  · have e1 := h.mul (algebraMap K F (P.coeff i)) (z ^ i)
    rw [h.coeffEqSupport, mul_zero, sub_zero] at e1
    have hidImpl : e (algebraMap K F (P.coeff i) * z ^ i) =
        (e (algebraMap K F (P.coeff i) * z ^ i) - algebraMap K F (P.coeff i) * e (z ^ i)) +
          algebraMap K F (P.coeff i) * e (z ^ i) := by ring
    rw [hidImpl]
    refine w.map_add_le (e1.trans ?_) ?_
    · refine mul_le_mul_right ?_ π
      calc w (algebraMap K F (P.coeff i)) * w (z ^ i) ≤ r * 1 :=
            mul_le_mul' (hle i hi) (by rw [map_pow]; exact pow_le_one' hz i)
        _ = r := mul_one r
    · rw [map_mul, mul_comm]
      exact mul_le_mul' (h.pow hz hValueEqZero_24 i) (hle i hi)

theorem NormedFieldValuationMaxPadicAlgCl.evalLePow (h : NormedFieldValuationMaxPadicAlgCl K w π e) {g k : F} (hk : k ≠ 0) (hg : w (e g) ≤ π * w g)
    (hk' : w (e k) ≤ π * w k) : w (e (g / k)) ≤ π * w (g / k) := by
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hwk : w k ≠ 0 := (Valuation.ne_zero_iff w).2 hk
  have key : w (k * e (g / k)) ≤ w k * (π * w (g / k)) := by
    have hidImpl : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
    rw [hidImpl]
    refine w.map_sub_le (w.map_sub_le ?_ ?_) ?_
    · calc w (e g) ≤ π * w g := hg
        _ = w k * (π * w (g / k)) := by rw [hgq, map_mul, mul_left_comm, ← hgq]
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ w (g / k) * (π * w k) := mul_le_mul_right hk' _
        _ = w k * (π * w (g / k)) := by ac_rfl
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ = w k * (π * w (g / k)) := mul_left_comm _ _ _
  rw [map_mul] at key
  calc w (e (g / k)) = (w k)⁻¹ * (w k * w (e (g / k))) := (inv_mul_cancel_left₀ hwk _).symm
    _ ≤ (w k)⁻¹ * (w k * (π * w (g / k))) := mul_le_mul_right key _
    _ = π * w (g / k) := inv_mul_cancel_left₀ hwk _


end NormedFieldValuationMaxPadicAlgCl

section Defs

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

def E (l : PadicAlgCl p → PadicAlgCl p) (t : PadicAlgCl p) : PadicAlgCl p := t * l t

def ev (z : F) (c : PadicAlgCl p) (η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : F :=
  MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A

def sumIdentity_78 (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    (PadicAlgCl p)[X] :=
  ∑ n ∈ (P.comp (X + C a)).support, C (E l ((P.comp (X + C a)).coeff n)) * (X - C a) ^ n

def mvPolynomialPadicAlgCl_2 (l : PadicAlgCl p → PadicAlgCl p) (q : Fin 3 → PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  ∑ m ∈ (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support,
    MvPolynomial.C (E l ((MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i))
      A).coeff m)) * ∏ i : Fin 3, (MvPolynomial.X i - MvPolynomial.C (q i)) ^ m i

def fderivEqAdd {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (η : F)
    (a : PadicAlgCl p) : PadicAlgCl p :=
  if h : subalgebraInProof c a ∧ ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ H.u a (η - algebraMap (PadicAlgCl p) F t) < 1
  then Classical.choose h.2 else 0

def mvPolynomialEqAeval {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (η : F)
    (a : PadicAlgCl p) : Fin 3 → PadicAlgCl p :=
  ![a, c / a, fderivEqAdd H η a]

def expIdentity_5 (l : PadicAlgCl p → PadicAlgCl p) (z : F) (c a : PadicAlgCl p) : F :=
  algebraMap (PadicAlgCl p) F c / z *
      (algebraMap (PadicAlgCl p) F (l c) - algebraMap (PadicAlgCl p) F (E l a) / z) -
    algebraMap (PadicAlgCl p) F (E l (c / a))

def e2 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) : F :=
  (ev z c η (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) Φ) - ev z c η (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) (MvPolynomial.X 2)) +
      ev z c η (MvPolynomial.pderiv 1 Φ) * expIdentity_5 l z c a) /
    (1 - ev z c η (MvPolynomial.pderiv 2 Φ))

def derivationInProof_11 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : F :=
  ev z c η (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) A) + ev z c η (MvPolynomial.pderiv 1 A) * expIdentity_5 l z c a +
    ev z c η (MvPolynomial.pderiv 2 A) * e2 l H η Φ a

end Defs

structure InlCondition (p : ℕ) [Fact p.Prime] where
  P : (PadicAlgCl p)[X]
  Q : (PadicAlgCl p)[X]
  A : MvPolynomial (Fin 3) (PadicAlgCl p)
  B : MvPolynomial (Fin 3) (PadicAlgCl p)

section padicAlgCl_36

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

structure InlCondition.ValuationCondition (R : InlCondition p) (z : F) (c : PadicAlgCl p) (η g : F) : Prop where
  isRelPrimeBind : IsCoprime R.P R.Q
  P0 : R.P ≠ 0
  LatticeSubmoduleCondition : R.Q ≠ 0
  hCoeffLeOne_2 : ∀ m, ‖R.A.coeff m‖ ≤ 1
  hCoeffLeOne : ∀ m, ‖R.B.coeff m‖ ≤ 1
  constantZeroImpl : ‖R.B.coeff 0‖ = 1
  eq : g * aeval z R.Q / aeval z R.P = ev z c η R.A / ev z c η R.B
  inv : aeval z R.P / (g * aeval z R.Q) ∈ detLog z c η

def comapEqValuation (z : F) (c : PadicAlgCl p) (η g : F) : InlCondition p :=
  if h : ∃ R : InlCondition p, R.ValuationCondition z c η g then Classical.choose h else ⟨1, 1, 1, 1⟩

def matrixIdentity_10 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) (g : F) : F :=
  if h : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t then
    algebraMap (PadicAlgCl p) F (E l (Classical.choose h))
  else
    ev z c η (comapEqValuation z c η g).A / ev z c η (comapEqValuation z c η g).B *
        (aeval z (sumIdentity_78 l a (comapEqValuation z c η g).P) * aeval z (comapEqValuation z c η g).Q -
          aeval z (comapEqValuation z c η g).P * aeval z (sumIdentity_78 l a (comapEqValuation z c η g).Q)) /
        aeval z (comapEqValuation z c η g).Q ^ 2 +
      aeval z (comapEqValuation z c η g).P / aeval z (comapEqValuation z c η g).Q *
        (derivationInProof_11 l H η Φ a (comapEqValuation z c η g).A * ev z c η (comapEqValuation z c η g).B -
          ev z c η (comapEqValuation z c η g).A * derivationInProof_11 l H η Φ a (comapEqValuation z c η g).B) /
        ev z c η (comapEqValuation z c η g).B ^ 2

theorem jLeFinrank {z : F} {c : PadicAlgCl p} {η : F} (hP : SubElimCondition z c η) {g : F} (hg : g ≠ 0) :
    ∃ R : InlCondition p, R.ValuationCondition z c η g := by
  obtain ⟨P, Q, hcop, hP0, hAevalGtElim, ⟨A, B, hA, hB, hB0, heq⟩, hinv⟩ := hP g hg
  exact ⟨⟨P, Q, A, B⟩, hcop, hP0, hAevalGtElim, hA, hB, hB0, heq, hinv⟩

theorem valuationCondition_67 {z : F} {c : PadicAlgCl p} {η : F} (hP : SubElimCondition z c η) {g : F} (hg : g ≠ 0) :
    (comapEqValuation z c η g).ValuationCondition z c η g := by
  have h := jLeFinrank hP hg
  unfold comapEqValuation
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem matrixIdentityEqAlgebraMap_3 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a t : PadicAlgCl p) :
    matrixIdentity_10 l H η Φ a (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t) := by
  have h : ∃ s : PadicAlgCl p, algebraMap (PadicAlgCl p) F t = algebraMap (PadicAlgCl p) F s :=
    ⟨t, rfl⟩
  unfold matrixIdentity_10
  rw [dite_eq_left h]
  have hs := (algebraMap (PadicAlgCl p) F).injective (Classical.choose_spec h)
  rw [← hs]
  rfl

end padicAlgCl_36

theorem padicAlgClIdentity_9 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l) :
    E l 0 = 0 ∧
    (∀ x y : PadicAlgCl p, ‖E l (x + y) - E l x - E l y‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖x‖ ‖y‖) ∧
    (∀ x : PadicAlgCl p, ‖E l (-x) + E l x‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x‖) ∧
    (∀ x y : PadicAlgCl p,
      ‖E l (x * y) - x * E l y - y * E l x‖ ≤ ‖(p : PadicAlgCl p)‖ * (‖x‖ * ‖y‖)) ∧
    (∀ x y : PadicAlgCl p, y ≠ 0 →
      ‖E l (x / y) - (E l x * y - x * E l y) / y ^ 2‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x / y‖) ∧
    ‖E l 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
    ‖E l (p : PadicAlgCl p) - (p : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨h1, h2, h3⟩ := hl
  have hp0 : (0 : ℝ) ≤ ‖(p : PadicAlgCl p)‖ := norm_nonneg _
  refine ⟨by simp [E], fun x y => by simpa [E] using h2 x y, fun x => ?_, fun x y => ?_,
    fun x y hy => ?_, ?_, ?_⟩
  · have h := h2 x (-x)
    have e : (x + -x) * l (x + -x) - x * l x - -x * l (-x) = -(E l (-x) + E l x) := by
      simp only [E]; ring
    rw [e, norm_neg, norm_neg, max_self] at h
    exact h
  · by_cases hx : x = 0
    · subst hx; simp [E]
    by_cases hy : y = 0
    · subst hy; simp [E]
    have e : E l (x * y) - x * E l y - y * E l x = x * y * (l (x * y) - l x - l y) := by
      simp only [E]; ring
    rw [e, norm_mul, norm_mul, mul_comm ‖(p : PadicAlgCl p)‖]
    exact mul_le_mul_of_nonneg_left (h1 x y hx hy) (by positivity)
  · by_cases hx : x = 0
    · subst hx; simp [E]
    have hxy : x / y ≠ 0 := div_ne_zero hx hy
    have e : E l (x / y) - (E l x * y - x * E l y) / y ^ 2
        = -(x / y * (l (x / y * y) - l (x / y) - l y)) := by
      rw [div_mul_cancel₀ x hy]
      simp only [E]; field_simp; ring
    rw [e, norm_neg, norm_mul, mul_comm ‖(p : PadicAlgCl p)‖]
    exact mul_le_mul_of_nonneg_left (h1 (x / y) y hxy hy) (norm_nonneg _)
  · have h := h1 1 1 one_ne_zero one_ne_zero
    have e : l (1 * 1) - l 1 - l 1 = -E l 1 := by
      simp only [E, mul_one]; ring
    rw [e, norm_neg] at h
    exact h
  · have e : E l (p : PadicAlgCl p) - (p : PadicAlgCl p) = (p : PadicAlgCl p) * (l p - 1) := by
      simp only [E]; ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left h3 hp0

theorem algebraMapStrictBound_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ < ‖t‖) : v (algebraMap _ F s) < v (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, Valuation.map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      ((map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht))
  rw [algebraMapBound v hr hn hs, algebraMapBound v hr hn ht, ← not_le, lieEqFinrank]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, _⟩) <;> linarith

theorem algebraMapLtOne_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ < 1) : v (algebraMap _ F t) < 1 := by
  have := algebraMapStrictBound_8 v hr hn (s := t) (t := 1) (by rwa [norm_one])
  rwa [map_one, Valuation.map_one] at this

theorem algebraMapEqOne_35 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ = 1) : v (algebraMap _ F t) = 1 := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  have h1 : (1 : PadicAlgCl p) ≠ 0 := one_ne_zero
  have e1 := algebraMapBound v hr hn h1
  rw [map_one, Valuation.map_one] at e1
  rw [algebraMapBound v hr hn ht, h, e1, norm_one]

theorem algebraMapLeOne_42 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ ≤ 1) : v (algebraMap _ F t) ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (algebraMapLtOne_21 v hr hn h).le
  · exact (algebraMapEqOne_35 v hr hn h).le

theorem prodStrictBound_4 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (m : Fin 3 →₀ ℕ) :
    v (∏ i, x i ^ m i) ≤ 1 ∧ (m ≠ 0 → v (∏ i, x i ^ m i) < 1) := by
  rw [map_prod]
  simp only [map_pow]
  refine ⟨Finset.prod_le_one fun i _ => pow_le_one' (hx i).le _, fun hm => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    exact hm (Finsupp.ext fun j => by simpa using not_exists.mp h j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_lt_one_of_lt_of_le (pow_lt_one' (hx i) hi)
    (Finset.prod_le_one fun j _ => pow_le_one' (hx j).le _)

theorem mvPolynomialLeOne_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : v (MvPolynomial.aeval x A) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_le fun m _ => ?_
  rw [map_mul]
  exact mul_le_one' (algebraMapLeOne_42 v hr hn (hA m)) (prodStrictBound_4 v x hx m).1

theorem mvPolynomialLtOne_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (h0 : ‖A.coeff 0‖ < 1) : v (MvPolynomial.aeval x A) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_lt one_ne_zero fun m _ => ?_
  rw [map_mul]
  by_cases hm : m = 0
  · subst hm
    exact mul_lt_one_of_lt_of_le (algebraMapLtOne_21 v hr hn h0) (prodStrictBound_4 v x hx 0).1
  · exact Right.mul_lt_one_of_le_of_lt (algebraMapLeOne_42 v hr hn (hA m))
      ((prodStrictBound_4 v x hx m).2 hm)

theorem supportEqSup_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (P : (PadicAlgCl p)[X]) (s : Finset ℕ) (hs : P.support ⊆ s) :
    (P.support.sup fun n => v (algebraMap _ F (P.coeff n))) =
      s.sup fun n => v (algebraMap _ F (P.coeff n)) := by
  refine le_antisymm (Finset.sup_mono hs) (Finset.sup_le fun n _ => ?_)
  by_cases h : P.coeff n = 0
  · rw [h, map_zero, Valuation.map_zero]
    exact zero_le
  · exact Finset.le_sup (f := fun n => v (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr h)

theorem algebraMapPadicAlgCl_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) :
    H.v a ρ (z - algebraMap (PadicAlgCl p) F a) = H.v a ρ (algebraMap (PadicAlgCl p) F ρ) ∧
    H.v a ρ z = max (H.v a ρ (algebraMap (PadicAlgCl p) F a)) (H.v a ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 ∧
    (∀ i, ‖mvPolynomialEqAeval H η a i‖ < 1) ∧
    (∀ i, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] i - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a i)) < 1) ∧
    (∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (ev z c η A) ≤ 1) ∧
    (∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) → ‖B.coeff 0‖ = 1 →
      H.v a ρ (ev z c η B) = 1) ∧
    H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 ∧
    (∀ g ∈ detLog z c η, H.v a ρ g ≤ 1) := by
  have hr := H.real a ρ
  have hn := H.norm a ρ
  have ha' := ha
  obtain ⟨hIn, kInProof, algebraMapInProof_148, hc⟩ := ha'
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr kInProof
  have ha1Impl : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · rw [h, norm_zero]
      exact one_pos
  have hca : ‖c / a‖ < 1 := by
    rcases hIn with ⟨_, h | h⟩ | h
    · rw [h, zero_div, norm_zero]
      exact one_pos
    · rw [norm_div, div_lt_one ((norm_nonneg c).trans_lt h)]
      exact h
    · rw [h, div_zero, norm_zero]
      exact one_pos
  have htv : ‖fderivEqAdd H η a‖ < 1 := by
    unfold fderivEqAdd
    split_ifs with h
    · exact (Classical.choose_spec h.2).1
    · rw [norm_zero]
      exact one_pos
  have h1 : H.v a ρ (z - algebraMap (PadicAlgCl p) F a) =
      H.v a ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have g1 := H.algebraicIndependentIdentity a ρ ha X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
      Valuation.map_one] at g1
    have e : z - algebraMap (PadicAlgCl p) F a =
        (z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ *
          algebraMap (PadicAlgCl p) F ρ := (div_mul_cancel₀ _ hAlgebraMapNeRoot_3).symm
    rw [e, map_mul, g1, one_mul]
  have h2 : H.v a ρ z = max (H.v a ρ (algebraMap (PadicAlgCl p) F a))
      (H.v a ρ (algebraMap (PadicAlgCl p) F ρ)) := by
    have g2 := H.algebraicIndependentIdentity a ρ ha (C ρ * X + C a)
    have hs : (C ρ * X + C a).support ⊆ {0, 1} := by
      intro n hn'
      rw [Polynomial.mem_support_iff] at hn'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      obtain ⟨h0, h1⟩ := not_or.mp h
      apply hn'
      simp [coeff_X, coeff_C, h0, Ne.symm h1]
    rw [supportEqSup_2 _ _ _ hs, Finset.sup_insert, Finset.sup_singleton] at g2
    have e : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X + C a) = z := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      field_simp
      ring
    rw [e] at g2
    rw [g2]
    simp
  have hva : H.v a ρ (algebraMap (PadicAlgCl p) F a) < 1 := algebraMapLtOne_21 _ hr hn ha1Impl
  have shiftInProof_7 : H.v a ρ (algebraMap (PadicAlgCl p) F ρ) < 1 := algebraMapLtOne_21 _ hr hn algebraMapInProof_148
  have h3 : H.v a ρ z < 1 := by
    rw [h2]
    exact max_lt hva shiftInProof_7
  have h4 : H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have hz0Impl : 0 < H.v a ρ z := by
      rw [h2]
      exact lt_max_of_lt_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hAlgebraMapNeRoot_3))
    rw [Valuation.map_div, div_lt_one₀ hz0Impl, h2]
    rcases lt_max_iff.mp hc with h | h
    · exact lt_max_of_lt_left (algebraMapStrictBound_8 _ hr hn h)
    · exact lt_max_of_lt_right (algebraMapStrictBound_8 _ hr hn h)
  have hx : ∀ i, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] i) < 1 := by
    intro i
    fin_cases i
    · exact h3
    · exact h4
    · exact hF.small a ρ ha
  have h7 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (ev z c η A) ≤ 1 := fun A hA => mvPolynomialLeOne_28 _ hr hn _ hx A hA
  have h8Impl : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) →
      ‖B.coeff 0‖ = 1 → H.v a ρ (ev z c η B) = 1 := by
    intro B hB hB0
    have hb := algebraMapEqOne_35 _ hr hn hB0
    have hsub : H.v a ρ (ev z c η B - algebraMap (PadicAlgCl p) F (B.coeff 0)) <
        H.v a ρ (algebraMap (PadicAlgCl p) F (B.coeff 0)) := by
      rw [hb]
      have hs := mvPolynomialLtOne_6 _ hr hn _ hx (B - MvPolynomial.C (B.coeff 0)) (fun m => ?_)
        (by simp)
      · simpa [ev] using hs
      · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
        split_ifs with h
        · subst h
          simp
        · simpa using hB m
    rw [Valuation.map_eq_of_sub_lt _ hsub, hb]
  have h9Impl : H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := by
    have hd : H.v a ρ (ev z c η (MvPolynomial.pderiv 2 Φ)) < 1 := by
      refine mvPolynomialLtOne_6 _ hr hn _ hx _ (fun m => ?_) ?_
      · rw [MvPolynomial.coeff_pderiv, norm_mul]
        have hm := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
        push_cast at hm
        exact (mul_le_mul (hE.int _) hm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [MvPolynomial.coeff_pderiv]
        simpa using hE.one
    have e := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1)
      (y := 1 - ev z c η (MvPolynomial.pderiv 2 Φ))
      (by rw [sub_sub_cancel_left, Valuation.map_neg, Valuation.map_one]; exact hd)
    rwa [Valuation.map_one] at e
  refine ⟨h1, h2, h3, h4, fun i => ?_, fun i => ?_, h7, h8Impl, h9Impl, ?_⟩
  · fin_cases i
    · exact ha1Impl
    · exact hca
    · exact htv
  · fin_cases i
    · show H.v a ρ (z - algebraMap (PadicAlgCl p) F a) < 1
      rw [h1]
      exact shiftInProof_7
    · show H.v a ρ (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) < 1
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt h4 (algebraMapLtOne_21 _ hr hn hca))
    · show H.v a ρ (η - algebraMap (PadicAlgCl p) F (fderivEqAdd H η a)) < 1
      exact (Valuation.map_sub _ _ _).trans_lt
        (max_lt (hF.small a ρ ha) (algebraMapLtOne_21 _ hr hn htv))
  · rintro g ⟨A, B, hA, hB, hB0, rfl⟩
    show H.v a ρ (ev z c η A / ev z c η B) ≤ 1
    rw [Valuation.map_div, h8Impl B hB hB0, div_one]
    exact h7 A hA

theorem valueEqZero_1285 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition p w δ) : δ 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem mulOneOneMulLe_6 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition p w δ) : w (δ 1) ≤ w p := by
  have h1 := h.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one] at h1
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h1

theorem powBoundInProof_1531 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition p w δ) {y : F} (hy : δ y = 0) (n : ℕ) : w (δ (y ^ n)) ≤ w p * w y ^ n := by
  induction n with
  | zero => simp only [pow_zero, mul_one]; exact mulOneOneMulLe_6 h
  | succ n ih =>
    have e1 := h.mul (y ^ n) y
    rw [hy, mul_zero, sub_zero] at e1
    have hidImpl : δ (y ^ (n + 1)) = (δ (y ^ n * y) - y * δ (y ^ n)) + y * δ (y ^ n) := by
      rw [pow_succ]; ring
    rw [hidImpl]
    refine w.map_add_le (e1.trans (le_of_eq ?_)) ?_
    · rw [map_pow, pow_succ]
    · rw [map_mul, pow_succ]
      calc w y * w (δ (y ^ n)) ≤ w y * (w p * w y ^ n) := mul_le_mul_right ih _
        _ = w p * (w y ^ n * w y) := by ac_rfl

theorem algebraMapBound_34 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) {w : Valuation F Γ}
    {δ : F → F} (h : IsHomogeneousSubalgebraCondition p w δ) {y : F} (hy : δ y = 0)
    (hc : ∀ t, δ (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : PadicAlgCl p) (n : ℕ) :
    w (algebraMap (PadicAlgCl p) F (E l b) * y ^ n -
      δ (algebraMap (PadicAlgCl p) F b * y ^ n)) ≤
      w p * w (algebraMap (PadicAlgCl p) F b * y ^ n) := by
  have e1 := h.mul (algebraMap (PadicAlgCl p) F b) (y ^ n)
  rw [hc] at e1
  have hidImpl : algebraMap (PadicAlgCl p) F (E l b) * y ^ n -
      δ (algebraMap (PadicAlgCl p) F b * y ^ n) =
      -(δ (algebraMap (PadicAlgCl p) F b * y ^ n) -
        algebraMap (PadicAlgCl p) F b * δ (y ^ n) -
        y ^ n * algebraMap (PadicAlgCl p) F (b * l b)) -
        algebraMap (PadicAlgCl p) F b * δ (y ^ n) := by
    unfold E; ring
  rw [hidImpl, map_mul w (algebraMap (PadicAlgCl p) F b) (y ^ n)]
  refine w.map_sub_le (by rw [Valuation.map_neg]; exact e1) ?_
  rw [map_mul]
  calc w (algebraMap (PadicAlgCl p) F b) * w (δ (y ^ n))
      ≤ w (algebraMap (PadicAlgCl p) F b) * (w p * w y ^ n) :=
        mul_le_mul_right (powBoundInProof_1531 h hy n) _
    _ = w p * (w (algebraMap (PadicAlgCl p) F b) * w (y ^ n)) := by rw [map_pow]; ac_rfl

theorem algebraMapLeMul_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) {w : Valuation F Γ}
    {δ : F → F} (h : IsHomogeneousSubalgebraCondition p w δ) {y : F} (hy : δ y = 0)
    (hc : ∀ t, δ (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : ℕ → PadicAlgCl p) (r : Γ) (s : Finset ℕ)
    (hr : ∀ n ∈ s, w (algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r) :
    w (∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
      δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) ≤ w p * r := by
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_1285 h]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    have hs : ∀ n ∈ s, w (algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r :=
      fun n hn => hr n (Finset.mem_insert_of_mem hn)
    have hm' := hr m (Finset.mem_insert_self m s)
    have hR : w (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r := w.map_sum_le hs
    have e1 := h.add (algebraMap (PadicAlgCl p) F (b m) * y ^ m)
      (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)
    have hidImpl : algebraMap (PadicAlgCl p) F (E l (b m)) * y ^ m +
        ∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
        δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m +
          ∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) =
        (algebraMap (PadicAlgCl p) F (E l (b m)) * y ^ m -
          δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m)) +
        (∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
          δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) -
        (δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m +
          ∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) -
          δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m) -
          δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) := by ring
    rw [hidImpl]
    refine w.map_sub_le (w.map_add_le ?_ (ih hs)) (e1.trans (mul_le_mul_right (max_le hm' hR) _))
    exact (algebraMapBound_34 l h hy hc (b m) m).trans (mul_le_mul_right hm' _)

theorem algebraMapLeAeval_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : submoduleInProof_22 D z c) (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) (Q : (PadicAlgCl p)[X]) (n : ℕ) :
    H.v a ρ (algebraMap (PadicAlgCl p) F (Q.coeff n) *
      (z - algebraMap (PadicAlgCl p) F a) ^ n) ≤
      H.v a ρ (aeval (z - algebraMap (PadicAlgCl p) F a) Q) := by
  have hρ : ρ ≠ 0 := ha.2.1
  have toWInProof : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set y := z - algebraMap (PadicAlgCl p) F a with hy
  have hX := H.algebraicIndependentIdentity a ρ ha X
  rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
    Valuation.map_one] at hX
  have hvy : H.v a ρ y = H.v a ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have e : y = y / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ :=
      (div_mul_cancel₀ y toWInProof).symm
    rw [e, map_mul, hX, one_mul]
  have hG := H.algebraicIndependentIdentity a ρ ha (Q.comp (C ρ * X))
  rw [aeval_comp, map_mul, aeval_C, aeval_X, mul_div_cancel₀ y toWInProof] at hG
  by_cases hq : Q.coeff n = 0
  · rw [hq, map_zero, zero_mul, Valuation.map_zero]; exact zero_le
  rw [hG, map_mul, map_pow, hvy, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
    ← comp_C_mul_X_coeff]
  refine Finset.le_sup (f := fun n => H.v a ρ (algebraMap (PadicAlgCl p) F
    ((Q.comp (C ρ * X)).coeff n))) ?_
  rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff]
  exact mul_ne_zero hq (pow_ne_zero n hρ)

theorem aevalBound_17 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z _η : F} {c : PadicAlgCl p}
    {_Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (_hl : MaxCondition_5 p l) (H : submoduleInProof_22 D z c)
    (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z (sumIdentity_78 l a P) - δ' (aeval z P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval z P) := by
  set y := z - algebraMap (PadicAlgCl p) F a with hy
  set Q := P.comp (X + C a) with hQ
  have hPQ : P = Q.comp (X - C a) := by
    rw [hQ, comp_assoc]; simp
  have hP : aeval z P = ∑ n ∈ Q.support, algebraMap (PadicAlgCl p) F (Q.coeff n) * y ^ n := by
    conv_lhs => rw [hPQ, aeval_comp]
    rw [map_sub, aeval_X, aeval_C, ← hy, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hT : aeval z (sumIdentity_78 l a P) =
      ∑ n ∈ Q.support, algebraMap (PadicAlgCl p) F (E l (Q.coeff n)) * y ^ n := by
    simp only [sumIdentity_78, ← hQ, map_sum, map_mul, aeval_C, map_pow, map_sub, aeval_X, ← hy]
  have hr : ∀ n ∈ Q.support,
      H.v a ρ (algebraMap (PadicAlgCl p) F (Q.coeff n) * y ^ n) ≤ H.v a ρ (aeval z P) := by
    intro n _
    have hz : aeval z P = aeval y Q := by
      rw [hPQ, aeval_comp, map_sub, aeval_X, aeval_C]
    rw [hz]
    exact algebraMapLeAeval_3 H a ρ ha Q n
  rw [hT, hP]
  rw [hP] at hr
  exact algebraMapLeMul_4 l hδ h0 hc (fun n => Q.coeff n) _ Q.support hr

theorem valuedIffNorm {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) :
    b ∈ (Valued.v : Valuation (PadicAlgCl p) NNReal).integer ↔ ‖b‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_one]

theorem mvPolynomialLeOne_40 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ ≤ 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff m‖ ≤ 1 := by
  obtain ⟨A0Impl, rfl⟩ : A ∈ Set.range (MvPolynomial.map
      (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hb
    exact ⟨⟨_, (valuedIffNorm _).2 (hA n)⟩, rfl⟩
  have key : MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i))
      (MvPolynomial.map (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype A0Impl) =
      MvPolynomial.map (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype
        (MvPolynomial.aeval (fun i => MvPolynomial.X i +
          MvPolynomial.C (⟨q i, (valuedIffNorm _).2 (hq i)⟩ :
            (Valued.v : Valuation (PadicAlgCl p) NNReal).integer)) A0Impl) := by
    clear hA
    induction A0Impl using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f n hf =>
      simp only [map_mul, hf, MvPolynomial.map_X, MvPolynomial.aeval_X, map_add,
        MvPolynomial.map_C]
      rfl
  rw [key, MvPolynomial.coeff_map]
  exact (valuedIffNorm _).1 (SetLike.coe_mem _)

theorem mvPolynomialEqA_6 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i))
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A) = A := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i))
      (MvPolynomial.X i + MvPolynomial.C (q i) : MvPolynomial (Fin 3) (PadicAlgCl p))) =
      MvPolynomial.X := by
    funext i
    simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      sub_add_cancel]
  rw [h, MvPolynomial.aeval_X_left_apply]

theorem mvPolynomialIdentity_417 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p) (i : Fin 3)
    (B : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.pderiv i (MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j)) B)
      = MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j))
        (MvPolynomial.pderiv i B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n hf =>
    have hx : MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j))
        (MvPolynomial.pderiv i (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p))) =
        MvPolynomial.pderiv i (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
      rcases eq_or_ne n i with rfl | h
      · simp only [MvPolynomial.pderiv_X_self, map_one]
      · simp only [MvPolynomial.pderiv_X_of_ne h, map_zero]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hf, hx, MvPolynomial.aeval_X,
      map_sub, MvPolynomial.pderiv_C, sub_zero]

theorem algebraMapLeOne_55 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (hr : ∀ g, primrecSucc (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) : w (algebraMap (PadicAlgCl p) F b) ≤ 1 := by
  by_cases h : b = 0
  · rw [h, map_zero, Valuation.map_zero]
    exact zero_le
  rw [algebraMapBound w hr hn h]
  have h1 : (1 : Γ) = mk 0 0 := rfl
  rw [h1, lieEqFinrank]
  rcases (Real.log_nonpos (norm_nonneg b) hb).lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_rfl⟩

theorem addBound_596 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ')
    (a b uniformPointsSucc dbImpl : F) (ha : w a ≤ 1) (hb : w b ≤ 1) (h1 : w (δ' a - uniformPointsSucc) ≤ w (p : F))
    (h2 : w (δ' b - dbImpl) ≤ w (p : F)) : w (δ' (a * b) - (a * dbImpl + b * uniformPointsSucc)) ≤ w (p : F) := by
  have e : δ' (a * b) - (a * dbImpl + b * uniformPointsSucc) =
      (δ' (a * b) - a * δ' b - b * δ' a) + a * (δ' b - dbImpl) + b * (δ' a - uniformPointsSucc) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le ((hδ.mul a b).trans ?_) ?_) ?_
  · calc w (p : F) * (w a * w b) ≤ w (p : F) * 1 := mul_le_mul' le_rfl (mul_le_one' ha hb)
      _ = w (p : F) := mul_one _
  · rw [Valuation.map_mul]
    calc w a * w (δ' b - dbImpl) ≤ 1 * w (p : F) := mul_le_mul' ha h2
      _ = w (p : F) := one_mul _
  · rw [Valuation.map_mul]
    calc w b * w (δ' a - uniformPointsSucc) ≤ 1 * w (p : F) := mul_le_mul' hb h1
      _ = w (p : F) := one_mul _

theorem mvPolynomialBound_44 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ')
    (Y : Fin 3 → F) (M N : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hM : w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F))
    (hN : w (MvPolynomial.aeval Y N) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y N) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i N) * δ' (Y i)) ≤ w (p : F)) :
    w (MvPolynomial.aeval Y (M * N)) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y (M * N)) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (M * N)) * δ' (Y i)) ≤ w (p : F) := by
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hN1, hN2⟩ := hN
  have hsum : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (M * N)) * δ' (Y i) =
      MvPolynomial.aeval Y M * ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i N) * δ' (Y i) +
      MvPolynomial.aeval Y N * ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨?_, ?_⟩
  · rw [map_mul, Valuation.map_mul]
    exact mul_le_one' hM1 hN1
  · rw [hsum, map_mul]
    exact addBound_596 w δ' hδ _ _ _ _ hM1 hN1 hM2 hN2

theorem mvPolynomialBound_61 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ')
    (Y : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM1 : M = 1) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst hM1
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one] at h
  rw [sub_self, zero_sub, Valuation.map_neg] at h
  simp only [map_one, MvPolynomial.pderiv_one, map_zero, zero_mul,
    Finset.sum_const_zero, sub_zero]
  exact ⟨le_rfl, h⟩

theorem mvPolynomialBound_39 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F)
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (j : Fin 3)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (extInProof_17 : M = MvPolynomial.X j) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst extInProof_17
  refine ⟨by rw [MvPolynomial.aeval_X]; exact hY j, ?_⟩
  rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hi), map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [MvPolynomial.pderiv_X_self, map_one, one_mul, MvPolynomial.aeval_X, sub_self,
    Valuation.map_zero]
  exact zero_le

theorem mvPolynomialBound_64 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ')
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (m : Fin 3 →₀ ℕ)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (monicInProof_38 : M = ∏ i, MvPolynomial.X i ^ m i) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst monicInProof_38
  refine Finset.prod_induction _ (fun M => w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F))
    (fun a b ha hb => mvPolynomialBound_44 w δ' hδ Y a b ha hb)
    (mvPolynomialBound_61 w δ' hδ Y 1 rfl) (fun i _ => ?_)
  induction m i with
  | zero => rw [pow_zero]; exact mvPolynomialBound_61 w δ' hδ Y 1 rfl
  | succ k ih =>
    rw [pow_succ]
    exact mvPolynomialBound_44 w δ' hδ Y _ _ ih (mvPolynomialBound_39 w δ' Y hY i _ rfl)

theorem mvPolynomialBound_37 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ')
    (Y : Fin 3 → F) (l : PadicAlgCl p → PadicAlgCl p)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : PadicAlgCl p) (hb : w (algebraMap (PadicAlgCl p) F b) ≤ 1)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F)) :
    w (MvPolynomial.aeval Y (MvPolynomial.C b * M)) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y (MvPolynomial.C b * M)) -
      algebraMap (PadicAlgCl p) F (E l b) * MvPolynomial.aeval Y M -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C b * M)) * δ' (Y i)) ≤
      w (p : F) := by
  obtain ⟨hM1, hM2⟩ := hM
  have hs : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C b * M)) * δ' (Y i) =
      algebraMap (PadicAlgCl p) F b *
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) := by
    simp only [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, Finset.mul_sum, mul_assoc]
  rw [hs, map_mul, MvPolynomial.aeval_C]
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_mul]
    exact mul_le_one' hb hM1
  · have e : δ' (algebraMap (PadicAlgCl p) F b * MvPolynomial.aeval Y M) -
        algebraMap (PadicAlgCl p) F (E l b) * MvPolynomial.aeval Y M -
        algebraMap (PadicAlgCl p) F b *
          ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) =
        (δ' (algebraMap (PadicAlgCl p) F b * MvPolynomial.aeval Y M) -
          algebraMap (PadicAlgCl p) F b * δ' (MvPolynomial.aeval Y M) -
          MvPolynomial.aeval Y M * δ' (algebraMap (PadicAlgCl p) F b)) +
        algebraMap (PadicAlgCl p) F b * (δ' (MvPolynomial.aeval Y M) -
          ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) := by
      rw [hc]
      unfold E
      ring
    rw [e]
    refine w.map_add_le ((hδ.mul _ _).trans ?_) ?_
    · calc w (p : F) * (w (algebraMap (PadicAlgCl p) F b) * w (MvPolynomial.aeval Y M)) ≤
            w (p : F) * 1 := mul_le_mul' le_rfl (mul_le_one' hb hM1)
        _ = w (p : F) := mul_one _
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * w (p : F) := mul_le_mul' hb hM2
        _ = w (p : F) := one_mul _

theorem sumBound_146 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ') {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ i ∈ s, w (f i) ≤ 1) : w (δ' (∑ i ∈ s, f i) - ∑ i ∈ s, δ' (f i)) ≤ w (p : F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hδ.add 0 0
    rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
      mul_zero] at h0
    rw [Finset.sum_empty, Finset.sum_empty, sub_zero]
    exact h0.trans zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ 1 := w.map_sum_le (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : δ' (f a + ∑ i ∈ s, f i) - (δ' (f a) + ∑ i ∈ s, δ' (f i)) =
        (δ' (f a + ∑ i ∈ s, f i) - δ' (f a) - δ' (∑ i ∈ s, f i)) +
          (δ' (∑ i ∈ s, f i) - ∑ i ∈ s, δ' (f i)) := by ring
    rw [e]
    refine w.map_add_le ((hδ.add _ _).trans ?_)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc w (p : F) * max (w (f a)) (w (∑ i ∈ s, f i)) ≤ w (p : F) * 1 :=
          mul_le_mul' le_rfl (max_le (hf a (Finset.mem_insert_self a s)) hs)
      _ = w (p : F) := mul_one _

theorem mvPolynomialBound_30 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) (w : Valuation F Γ)
    (hr : ∀ g, primrecSucc (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ')
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    w (δ' (MvPolynomial.aeval Y B) -
      ∑ m ∈ B.support, algebraMap (PadicAlgCl p) F (E l (B.coeff m)) * ∏ i, Y i ^ m i -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i B) * δ' (Y i)) ≤ w (p : F) := by
  have hT : B = ∑ m ∈ B.support, MvPolynomial.C (B.coeff m) *
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i := by
    conv_lhs => rw [B.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hmono : ∀ m : Fin 3 →₀ ℕ, MvPolynomial.aeval Y
      (∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i) = ∏ i, Y i ^ m i :=
    fun m => by simp only [map_prod, map_pow, MvPolynomial.aeval_X]
  have htermImpl : ∀ m : Fin 3 →₀ ℕ,
      w (MvPolynomial.aeval Y (MvPolynomial.C (B.coeff m) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) -
        algebraMap (PadicAlgCl p) F (E l (B.coeff m)) * ∏ i, Y i ^ m i -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) * δ' (Y i)) ≤
        w (p : F) := by
    intro m
    have h := mvPolynomialBound_37 w δ' hδ Y l hc (B.coeff m)
      (algebraMapLeOne_55 w hr hn _ (hB m)) _ (mvPolynomialBound_64 w δ' hδ Y hY m _ rfl)
    rwa [hmono] at h
  have e1 : MvPolynomial.aeval Y B = ∑ m ∈ B.support, MvPolynomial.aeval Y
      (MvPolynomial.C (B.coeff m) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i) := by
    conv_lhs => rw [hT]
    rw [map_sum]
  have e2 : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i B) * δ' (Y i) =
      ∑ m ∈ B.support, ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i
        (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) * δ' (Y i) := by
    conv_lhs => rw [hT]
    simp only [map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [e1, e2]
  have e : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f g : (Fin 3 →₀ ℕ) → F) (h : (Fin 3 →₀ ℕ) → F),
      δ' (∑ m ∈ s, f m) - ∑ m ∈ s, g m - ∑ m ∈ s, h m =
        (δ' (∑ m ∈ s, f m) - ∑ m ∈ s, δ' (f m)) + ∑ m ∈ s, (δ' (f m) - g m - h m) := by
    intro s f g h
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  exact w.map_add_le (sumBound_146 w δ' hδ _ _ fun m _ => (htermImpl m).1)
    (w.map_sum_le fun m _ => (htermImpl m).2)

theorem mvPolynomialBound_49 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (_hl : MaxCondition_5 p l) (w : Valuation F Γ)
    (hr : ∀ g, primrecSucc (w g) = 0) (hn : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p w δ') (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ ≤ 1)
    (hx : ∀ i, w (x i - algebraMap (PadicAlgCl p) F (q i)) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (δ' (MvPolynomial.aeval x A) - MvPolynomial.aeval x (mvPolynomialPadicAlgCl_2 l q A) -
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) * δ' (x i - algebraMap (PadicAlgCl p) F (q i))) ≤ w (p : F) := by
  have hB := mvPolynomialLeOne_40 q hq A hA
  have logHeightLeFinrank : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval x
      (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i)) P) =
      MvPolynomial.aeval (fun i => x i - algebraMap (PadicAlgCl p) F (q i)) P := by
    intro P
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => MvPolynomial.aeval x
        (MvPolynomial.X i - MvPolynomial.C (q i) : MvPolynomial (Fin 3) (PadicAlgCl p))) =
        fun i => x i - algebraMap (PadicAlgCl p) F (q i) := by
      funext i
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [hf]
  have h1 : MvPolynomial.aeval x A = MvPolynomial.aeval
      (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A) := by
    rw [← logHeightLeFinrank, mvPolynomialEqA_6]
  have h2 : ∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) = MvPolynomial.aeval
      (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
      (MvPolynomial.pderiv i (MvPolynomial.aeval
        (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A)) := by
    intro i
    rw [← logHeightLeFinrank, ← mvPolynomialIdentity_417, mvPolynomialEqA_6]
  have h3 : MvPolynomial.aeval x (mvPolynomialPadicAlgCl_2 l q A) =
      ∑ m ∈ (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support,
        algebraMap (PadicAlgCl p) F (E l ((MvPolynomial.aeval
          (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff m)) *
        ∏ i, (x i - algebraMap (PadicAlgCl p) F (q i)) ^ m i := by
    unfold mvPolynomialPadicAlgCl_2
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, map_prod, map_pow, map_sub,
      MvPolynomial.aeval_X]
  rw [h1, h3]
  simp only [h2]
  exact mvPolynomialBound_30 l w hr hn δ' hδ hc (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
    hx _ hB

theorem mvPolynomialLeOne_67 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h1 : ‖((m i : PadicAlgCl p) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
    simpa using this
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem mvPolynomialLeOne_59 {p : ℕ} [Fact p.Prime] (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem algebraMapLeOne_49 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, primrecSucc (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : ‖t‖ ≤ 1) : v (algebraMap _ F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [algebraMapBound v hr hn h0]
  have h1 : (1 : Γ) = mk 0 0 := rfl
  rw [h1, lieEqFinrank]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem expIdentityBound_13 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η : F}
    {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l) (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) (δ' : F → F)
    (hδ : IsHomogeneousSubalgebraCondition p (H.v a ρ) δ') (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) :
    H.v a ρ (expIdentity_5 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (c / a))) ≤
      H.v a ρ (p : F) := by
  obtain ⟨hza, hzmImpl, -, hcz, hptImpl, -⟩ := algebraMapPadicAlgCl_5 hE H hF a ρ ha
  obtain ⟨-, -, hneg, -, -, hE1, -⟩ := padicAlgClIdentity_9 l hl
  have hz0Impl : z ≠ 0 := hE.free.ne_zero
  have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0Impl
  have hMulEqMapMul_8 : H.v a ρ z * H.v a ρ z⁻¹ = 1 := by rw [← map_mul (H.v a ρ), hzw, map_one]
  have hca : ‖c / a‖ < 1 := hptImpl 1
  have hX : H.v a ρ (algebraMap _ F c * z⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv]; exact hcz.le
  have hY : H.v a ρ (algebraMap _ F (-(c / a))) ≤ 1 :=
    algebraMapLeOne_49 _ (H.real a ρ) (H.norm a ρ) (by rw [norm_neg]; exact hca.le)
  have hMaxEqLeMaxRight_9 : H.v a ρ (algebraMap _ F (c / a)) ≤ 1 :=
    algebraMapLeOne_49 _ (H.real a ρ) (H.norm a ρ) hca.le
  have hd1Impl : H.v a ρ (δ' 1) ≤ H.v a ρ (p : F) := by
    have e : δ' 1 = algebraMap _ F (E l 1) := by
      have h := hc 1
      rw [map_one] at h
      exact h
    rw [e]
    have h := valuationLeMax_2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) (E l 1) 1
      (by rw [norm_one, mul_one]; exact hE1)
    rwa [map_one, map_one, mul_one] at h
  have hDistStrictBound : H.v a ρ (δ' z - algebraMap _ F (a * l a)) ≤ H.v a ρ (p : F) * H.v a ρ z := by
    have e : δ' z - algebraMap _ F (a * l a) = δ' ((z - algebraMap _ F a) + algebraMap _ F a) -
        δ' (z - algebraMap _ F a) - δ' (algebraMap _ F a) := by
      rw [h0, hc, sub_add_cancel, sub_zero]
    rw [e]
    refine (hδ.add _ _).trans (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [hza, hzmImpl]; exact le_max_right _ _
    · rw [hzmImpl]; exact le_max_left _ _
  have hS : H.v a ρ (z * δ' z⁻¹ + z⁻¹ * δ' z) ≤ H.v a ρ (p : F) := by
    have hm := hδ.mul z z⁻¹
    rw [hzw, hMulEqMapMul_8, mul_one] at hm
    have e : z * δ' z⁻¹ + z⁻¹ * δ' z = δ' 1 - (δ' 1 - z * δ' z⁻¹ - z⁻¹ * δ' z) := by ring
    rw [e]
    exact Valuation.map_sub_le _ hd1Impl hm
  have e3Impl : algebraMap _ F c / z - algebraMap _ F (c / a) =
      algebraMap _ F c * z⁻¹ + algebraMap (PadicAlgCl p) F (-(c / a)) := by
    rw [map_neg, div_eq_mul_inv, ← sub_eq_add_neg]
  have key : expIdentity_5 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (c / a)) =
      -(δ' (algebraMap _ F c * z⁻¹ + algebraMap _ F (-(c / a))) -
        δ' (algebraMap _ F c * z⁻¹) - δ' (algebraMap _ F (-(c / a)))) -
      (δ' (algebraMap _ F c * z⁻¹) - algebraMap _ F c * δ' z⁻¹ -
        z⁻¹ * δ' (algebraMap _ F c)) -
      algebraMap _ F c * z⁻¹ * (z * δ' z⁻¹ + z⁻¹ * δ' z) +
      algebraMap _ F c * z⁻¹ * z⁻¹ * (δ' z - algebraMap _ F (a * l a)) -
      algebraMap _ F (-(c / a) * l (-(c / a)) + c / a * l (c / a)) := by
    rw [e3Impl, hc (-(c / a)), hc c]
    simp only [expIdentity_5, E, map_add, map_mul, map_neg]
    linear_combination (algebraMap (PadicAlgCl p) F c * δ' z⁻¹) * hzw
  rw [key]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg]
    refine (hδ.add _ _).trans ?_
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl (max_le hX hY)
      _ = _ := mul_one _
  · refine (hδ.mul _ _).trans ?_
    rw [← map_mul (H.v a ρ)]
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl hX
      _ = _ := mul_one _
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' hX hS
      _ = _ := one_mul _
  · rw [map_mul, map_mul]
    calc _ ≤ 1 * H.v a ρ z⁻¹ * (H.v a ρ (p : F) * H.v a ρ z) :=
          mul_le_mul' (mul_le_mul' hX le_rfl) hDistStrictBound
      _ = H.v a ρ (p : F) * (H.v a ρ z * H.v a ρ z⁻¹) := by rw [one_mul]; ac_rfl
      _ = _ := by rw [hMulEqMapMul_8, mul_one]
  · have h := valuationLeMax_2 (H.v a ρ) (H.real a ρ) (H.norm a ρ) _ (c / a) (hneg (c / a))
    refine h.trans ?_
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl hMaxEqLeMaxRight_9
      _ = _ := mul_one _

theorem expIdentityLeAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l)
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) :
    H.v a ρ (expIdentity_5 l z c a - δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 1))) ≤ H.v a ρ (p : F) ∧
    H.v a ρ (e2 l H η Φ a - δ' (η - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 2))) ≤ H.v a ρ (p : F) := by
  have h1 : H.v a ρ (expIdentity_5 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (mvPolynomialEqAeval H η a 1))) ≤
      H.v a ρ (p : F) := expIdentityBound_13 l hl hE H hF a ρ ha δ' hδ h0 hc
  refine ⟨h1, ?_⟩
  obtain ⟨-, -, -, -, hptImpl, hx, hint, -, hs1, -⟩ := algebraMapPadicAlgCl_5 hE H hF a ρ ha
  have hq : ∀ i, ‖mvPolynomialEqAeval H η a i‖ ≤ 1 := fun i => (hptImpl i).le
  have hxq : ∀ i, H.v a ρ (![z, algebraMap _ F c / z, η] i - algebraMap _ F (mvPolynomialEqAeval H η a i)) ≤ 1 :=
    fun i => (hx i).le
  have hRealIdentity_4 := mvPolynomialBound_49 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap _ F c / z, η] (mvPolynomialEqAeval H η a) hq hxq Φ hE.int
  have hDX := mvPolynomialBound_49 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap _ F c / z, η] (mvPolynomialEqAeval H η a) hq hxq (MvPolynomial.X 2) mvPolynomialLeOne_59
  have hMvPolynomialAeval : (∑ i, MvPolynomial.aeval ![z, algebraMap _ F c / z, η] (MvPolynomial.pderiv i Φ) *
      δ' (![z, algebraMap _ F c / z, η] i - algebraMap _ F (mvPolynomialEqAeval H η a i))) =
      ev z c η (MvPolynomial.pderiv 1 Φ) *
        δ' (algebraMap _ F c / z - algebraMap _ F (mvPolynomialEqAeval H η a 1)) +
      ev z c η (MvPolynomial.pderiv 2 Φ) * δ' (η - algebraMap _ F (mvPolynomialEqAeval H η a 2)) := by
    rw [Fin.sum_univ_three]
    show _ * δ' (z - algebraMap _ F a) + _ + _ = _
    rw [h0, mul_zero, zero_add]
    rfl
  have nonnegativeStarIdentity : (∑ i, MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
      (MvPolynomial.pderiv i (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p))) *
      δ' (![z, algebraMap _ F c / z, η] i - algebraMap _ F (mvPolynomialEqAeval H η a i))) =
      δ' (η - algebraMap _ F (mvPolynomialEqAeval H η a 2)) := by
    rw [Fin.sum_univ_three, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), MvPolynomial.pderiv_X_self,
      map_zero, map_one]
    simp only [zero_mul, zero_add, one_mul]
    rfl
  rw [hMvPolynomialAeval, ← hE.root] at hRealIdentity_4
  rw [nonnegativeStarIdentity, MvPolynomial.aeval_X] at hDX
  change H.v a ρ (δ' η - _ - _) ≤ _ at hDX
  have hs : H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := hs1
  have hs0 : 1 - ev z c η (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h; rw [h, map_zero] at hs; exact zero_ne_one hs
  have hd1Impl : H.v a ρ (ev z c η (MvPolynomial.pderiv 1 Φ)) ≤ 1 :=
    hint _ (mvPolynomialLeOne_67 Φ hE.int 1)
  have key : e2 l H η Φ a - δ' (η - algebraMap _ F (mvPolynomialEqAeval H η a 2)) =
      ((δ' η - ev z c η (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) (MvPolynomial.X 2)) -
          δ' (η - algebraMap _ F (mvPolynomialEqAeval H η a 2))) -
        (δ' η - ev z c η (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) Φ) -
          (ev z c η (MvPolynomial.pderiv 1 Φ) *
              δ' (algebraMap _ F c / z - algebraMap _ F (mvPolynomialEqAeval H η a 1)) +
            ev z c η (MvPolynomial.pderiv 2 Φ) * δ' (η - algebraMap _ F (mvPolynomialEqAeval H η a 2)))) +
        ev z c η (MvPolynomial.pderiv 1 Φ) *
          (expIdentity_5 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (mvPolynomialEqAeval H η a 1)))) /
      (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) := by
    unfold e2
    rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0]
    ring
  rw [key, map_div₀, hs, div_one]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ hDX hRealIdentity_4) ?_
  rw [map_mul]
  calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' hd1Impl h1
    _ = _ := one_mul _

theorem mvPolynomialLeOne_63 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h : ‖((m i : PadicAlgCl p) + 1)‖ ≤ 1 := by
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) h (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem powLeMul_54 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ' : F → F}
    (hδ : IsHomogeneousSubalgebraCondition p w δ') {x y derivationRatFunc_2 valueEqZero_14 : F} (hy : y ≠ 0) (hx : w (derivationRatFunc_2 - δ' x) ≤ w p * w x)
    (hy' : w (valueEqZero_14 - δ' y) ≤ w p * w y) :
    w ((derivationRatFunc_2 * y - x * valueEqZero_14) / y ^ 2 - δ' (x / y)) ≤ w p * w (x / y) := by
  obtain ⟨q, rfl⟩ : ∃ q, x = q * y := ⟨x / y, (div_mul_cancel₀ x hy).symm⟩
  rw [mul_div_cancel_right₀ q hy]
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  have e : (derivationRatFunc_2 * y - q * y * valueEqZero_14) / y ^ 2 - δ' q =
      ((derivationRatFunc_2 - δ' (q * y)) - q * (valueEqZero_14 - δ' y) + (δ' (q * y) - q * δ' y - y * δ' q)) * y⁻¹ := by
    field_simp
    ring
  have hnum : w ((derivationRatFunc_2 - δ' (q * y)) - q * (valueEqZero_14 - δ' y) + (δ' (q * y) - q * δ' y - y * δ' q)) ≤
      w p * w q * w y := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · rw [map_mul, ← mul_assoc] at hx
      exact hx
    · rw [map_mul]
      calc w q * w (valueEqZero_14 - δ' y) ≤ w q * (w p * w y) := mul_le_mul' le_rfl hy'
        _ = w p * w q * w y := by ac_rfl
    · exact (hδ.mul q y).trans (le_of_eq (mul_assoc _ _ _).symm)
  rw [e, map_mul, map_inv₀]
  calc _ ≤ w p * w q * w y * (w y)⁻¹ := mul_le_mul' hnum le_rfl
    _ = w p * w q := mul_inv_cancel_right₀ hwy _

theorem derivationBound_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η : F}
    {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l) (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c)
    (hF : H.SignIdentityWittVectorCondition η) (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) (δ' : F → F)
    (hδ : IsHomogeneousSubalgebraCondition p (H.v a ρ) δ') (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v a ρ (derivationInProof_11 l H η Φ a A - δ' (ev z c η A)) ≤ H.v a ρ (p : F) := by
  obtain ⟨-, -, -, -, hptImpl, hxq, hint, -, -, -⟩ := algebraMapPadicAlgCl_5 hE H hF a ρ ha
  obtain ⟨h1, h2⟩ := expIdentityLeAlgebraMap l hl hE H hF a ρ ha δ' hδ h0 hc
  have hD := mvPolynomialBound_49 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap (PadicAlgCl p) F c / z, η] (mvPolynomialEqAeval H η a) (fun i => (hptImpl i).le)
    (fun i => (hxq i).le) A hA
  rw [Fin.sum_univ_three] at hD
  have hD' : H.v a ρ (δ' (ev z c η A) - ev z c η (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) A) -
      (ev z c η (MvPolynomial.pderiv 0 A) *
          δ' (z - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 0)) +
        ev z c η (MvPolynomial.pderiv 1 A) *
          δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 1)) +
        ev z c η (MvPolynomial.pderiv 2 A) *
          δ' (η - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 2)))) ≤ H.v a ρ (p : F) := hD
  have h0Impl : δ' (z - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 0)) = 0 := h0
  have hpd : ∀ i, H.v a ρ (ev z c η (MvPolynomial.pderiv i A)) ≤ 1 :=
    fun i => hint _ (mvPolynomialLeOne_63 A hA i)
  rw [h0Impl, mul_zero, zero_add] at hD'
  have key : derivationInProof_11 l H η Φ a A - δ' (ev z c η A) =
      -(δ' (ev z c η A) - ev z c η (mvPolynomialPadicAlgCl_2 l (mvPolynomialEqAeval H η a) A) -
        (ev z c η (MvPolynomial.pderiv 1 A) *
            δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 1)) +
          ev z c η (MvPolynomial.pderiv 2 A) *
            δ' (η - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 2)))) +
      ev z c η (MvPolynomial.pderiv 1 A) *
        (expIdentity_5 l z c a -
          δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 1))) +
      ev z c η (MvPolynomial.pderiv 2 A) *
        (e2 l H η Φ a - δ' (η - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η a 2))) := by
    unfold derivationInProof_11
    ring
  rw [key]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]
    exact hD'
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' (hpd 1) h1
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' (hpd 2) h2
      _ = _ := one_mul _

theorem matrixIdentityLeMul_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : MaxCondition_5 p l)
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) (hP : SubElimCondition z c η)
    (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) (δ' : F → F) (hδ : IsHomogeneousSubalgebraCondition p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) (g : F) :
    H.v a ρ (matrixIdentity_10 l H η Φ a g - δ' g) ≤ H.v a ρ (p : F) * H.v a ρ g := by
  by_cases hg : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t
  · obtain ⟨t, rfl⟩ := hg
    rw [matrixIdentityEqAlgebraMap_3, hc, sub_self, Valuation.map_zero]
    exact zero_le
  have hg0 : g ≠ 0 := fun h => hg ⟨0, by rw [h, map_zero]⟩
  have hR := valuationCondition_67 hP hg0
  unfold matrixIdentity_10
  rw [dite_eq_right hg]
  generalize comapEqValuation z c η g = R at hR ⊢
  obtain ⟨-, -, -, -, -, -, -, hunit, -, hloc⟩ := algebraMapPadicAlgCl_5 hE H hF a ρ ha
  have transcendentalAlgebraMap_9 : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 :=
    fun P hP h => hE.free ⟨P, hP, h⟩
  have hP0 := transcendentalAlgebraMap_9 _ hR.P0
  have hAevalGtElim := transcendentalAlgebraMap_9 _ hR.LatticeSubmoduleCondition
  have hwB : H.v a ρ (ev z c η R.B) = 1 := hunit R.B hR.hCoeffLeOne hR.constantZeroImpl
  have hB0 : ev z c η R.B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hwB
    exact zero_ne_one hwB
  have hPQ := powLeMul_54 hδ hAevalGtElim
    (aevalBound_17 (_η := η) (_Φ := Φ) l hl H a ρ ha δ' hδ h0 hc R.P)
    (aevalBound_17 (_η := η) (_Φ := Φ) l hl H a ρ ha δ' hδ h0 hc R.Q)
  have hLogGt : ev z c η R.A / ev z c η R.B ∈ detLog z c η :=
    ⟨R.A, R.B, hR.hCoeffLeOne_2, hR.hCoeffLeOne, hR.constantZeroImpl, rfl⟩
  have hu : ev z c η R.A / ev z c η R.B = g * aeval z R.Q / aeval z R.P := hR.eq.symm
  have hinv : (ev z c η R.A / ev z c η R.B)⁻¹ ∈ detLog z c η := by
    rw [hu, inv_div]
    exact hR.inv
  have hgeqImpl : g = ev z c η R.A / ev z c η R.B * (aeval z R.P / aeval z R.Q) := by
    rw [hu]
    field_simp
  set u := ev z c η R.A / ev z c η R.B with hudef
  set r := aeval z R.P / aeval z R.Q with maxInProof_116
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero (mul_ne_zero hg0 hAevalGtElim) hP0
  have hwu : H.v a ρ u = 1 := by
    refine le_antisymm (hloc _ hLogGt) ?_
    calc (1 : Γ) = H.v a ρ (u * u⁻¹) := by rw [mul_inv_cancel₀ hu0, map_one]
      _ = H.v a ρ u * H.v a ρ u⁻¹ := map_mul _ _ _
      _ ≤ H.v a ρ u * 1 := mul_le_mul' le_rfl (hloc _ hinv)
      _ = H.v a ρ u := mul_one _
  have hwA : H.v a ρ (ev z c η R.A) = 1 := by
    rw [← div_mul_cancel₀ (ev z c η R.A) hB0, map_mul, ← hudef, hwu, hwB, one_mul]
  have hAB := powLeMul_54 hδ hB0
    ((derivationBound_2 l hl hE H hF a ρ ha δ' hδ h0 hc R.A hR.hCoeffLeOne_2).trans
      (le_of_eq (by rw [hwA, mul_one])))
    ((derivationBound_2 l hl hE H hF a ρ ha δ' hδ h0 hc R.B hR.hCoeffLeOne).trans
      (le_of_eq (by rw [hwB, mul_one])))
  rw [← hudef, hwu, mul_one] at hAB
  have hMem_25 : H.v a ρ g = H.v a ρ r := by
    rw [hgeqImpl, map_mul, hwu, one_mul]
  have hm := hδ.mul u r
  rw [← hgeqImpl, hwu, one_mul] at hm
  have key : ∀ submoduleMatrix N2 : F, u * submoduleMatrix / aeval z R.Q ^ 2 + r * N2 / ev z c η R.B ^ 2 - δ' g =
      u * (submoduleMatrix / aeval z R.Q ^ 2 - δ' r) + r * (N2 / ev z c η R.B ^ 2 - δ' u) -
        (δ' g - u * δ' r - r * δ' u) := by
    intro submoduleMatrix N2
    ring
  rw [hMem_25, key]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) hm
  · rw [map_mul, hwu, one_mul]
    exact hPQ
  · rw [map_mul]
    calc _ ≤ H.v a ρ r * H.v a ρ (p : F) := mul_le_mul' le_rfl hAB
      _ = _ := mul_comm _ _

theorem mvPolynomialBound_50 {K F : Type} [NormedField K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (π : Γ) (e : F → F) (h : NormedFieldValuationMaxPadicAlgCl K w π e)
    (hK : ∀ k : K, ‖k‖ ≤ 1 → w (algebraMap K F k) ≤ 1) (x : Fin 3 → F) (hxw : ∀ n, w (x n) ≤ 1)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (e (MvPolynomial.aeval x A) -
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) * e (x i)) ≤ π := by
  have key : ∀ B : MvPolynomial (Fin 3) K, (∀ m, ‖B.coeff m‖ ≤ 1) →
      w (MvPolynomial.aeval x B) ≤ 1 ∧
      w (e (MvPolynomial.aeval x B) -
        ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i B) * e (x i)) ≤ π := by
    intro B
    induction B using MvPolynomial.induction_on'' with
    | C k =>
      intro hB
      have hk : ‖k‖ ≤ 1 := by
        have := hB 0
        rwa [MvPolynomial.coeff_C, ite_eq_left rfl] at this
      refine ⟨by rw [MvPolynomial.aeval_C]; exact hK k hk, ?_⟩
      simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
        Finset.sum_const_zero, sub_zero, h.coeffEqSupport]
      exact zero_le
    | monomial_add a b f ha _ hf hm =>
      intro hB
      have hfaImpl : f.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
      have hf' : ∀ m, ‖f.coeff m‖ ≤ 1 := by
        intro m
        by_cases charZeroSubEqZero : a = m
        · subst charZeroSubEqZero
          rw [hfaImpl, norm_zero]
          exact zero_le_one
        · have := hB m
          rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial, ite_eq_right charZeroSubEqZero, zero_add] at this
      have hm' : ∀ m, ‖(MvPolynomial.monomial a b).coeff m‖ ≤ 1 := by
        intro m
        rw [MvPolynomial.coeff_monomial]
        split_ifs with charZeroSubEqZero
        · subst charZeroSubEqZero
          have := hB a
          rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl, hfaImpl, add_zero] at this
        · rw [norm_zero]
          exact zero_le_one
      obtain ⟨h1, h2⟩ := hm hm'
      obtain ⟨h3, h4⟩ := hf hf'
      set intermediateFieldInProof_7 := MvPolynomial.aeval x (MvPolynomial.monomial a b)
      set subInProof_11 := MvPolynomial.aeval x f
      refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le h1 h3), ?_⟩
      have e3Impl : e (MvPolynomial.aeval x (MvPolynomial.monomial a b + f)) -
          ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (MvPolynomial.monomial a b + f)) *
            e (x i) =
          (e (intermediateFieldInProof_7 + subInProof_11) - e intermediateFieldInProof_7 - e subInProof_11) +
            (e intermediateFieldInProof_7 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i
              (MvPolynomial.monomial a b)) * e (x i)) +
            (e subInProof_11 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * e (x i)) := by
        simp only [intermediateFieldInProof_7, subInProof_11, map_add, add_mul, Finset.sum_add_distrib]
        ring
      rw [e3Impl]
      refine w.map_add_le (w.map_add_le ((h.add intermediateFieldInProof_7 subInProof_11).trans ?_) h2) h4
      calc π * max (w intermediateFieldInProof_7) (w subInProof_11) ≤ π * 1 := mul_le_mul_right (max_le h1 h3) π
        _ = π := mul_one π
    | mul_X Q n hQ =>
      intro hB
      have hQ' : ∀ m, ‖Q.coeff m‖ ≤ 1 := fun m => by
        have := hB (m + Finsupp.single n 1)
        rwa [MvPolynomial.coeff_mul_X] at this
      obtain ⟨h1, h2⟩ := hQ hQ'
      set matrixGeneralLinearGroup_3 := MvPolynomial.aeval x Q
      have hX : MvPolynomial.aeval x (MvPolynomial.X n : MvPolynomial (Fin 3) K) = x n :=
        MvPolynomial.aeval_X x n
      refine ⟨by rw [map_mul, hX, map_mul]; exact mul_le_one' h1 (hxw n), ?_⟩
      have hs : ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (Q * MvPolynomial.X n)) *
            e (x i) =
          x n * ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i Q) * e (x i) +
            matrixGeneralLinearGroup_3 * e (x n) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
          hX, Fin.sum_univ_three, matrixGeneralLinearGroup_3]
        fin_cases n <;> simp <;> ring
      have e3Impl : e (MvPolynomial.aeval x (Q * MvPolynomial.X n)) -
          ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (Q * MvPolynomial.X n)) * e (x i) =
          (e (matrixGeneralLinearGroup_3 * x n) - matrixGeneralLinearGroup_3 * e (x n) - x n * e matrixGeneralLinearGroup_3) +
            x n * (e matrixGeneralLinearGroup_3 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i Q) * e (x i)) := by
        rw [hs, map_mul, hX]
        ring
      rw [e3Impl]
      refine w.map_add_le ((h.mul matrixGeneralLinearGroup_3 (x n)).trans ?_) ?_
      · calc π * (w matrixGeneralLinearGroup_3 * w (x n)) ≤ π * 1 := mul_le_mul_right (mul_le_one' h1 (hxw n)) π
          _ = π := mul_one π
      · rw [map_mul]
        calc w (x n) * w _ ≤ 1 * π := mul_le_mul' (hxw n) h2
          _ = π := one_mul π
  exact (key A hA).2

theorem valuationMapZeroLe_2 {K F : Type} [NormedField K] [Field F] [Algebra K F]
    {w : Valuation F Γ} {π : Γ} {e : F → F} (h : NormedFieldValuationMaxPadicAlgCl K w π e) {g k : F} (hk : w k = 1)
    (hq : w (g / k) ≤ 1) (hg : w (e g) ≤ π) (hk' : w (e k) ≤ π) : w (e (g / k)) ≤ π := by
  have hk0Impl : k ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hk
    exact zero_ne_one hk
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk0Impl).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hidImpl : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
  have key : w (k * e (g / k)) ≤ π := by
    rw [hidImpl]
    refine w.map_sub_le (w.map_sub_le hg ?_) ?_
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ 1 * π := mul_le_mul' hq hk'
        _ = π := one_mul π
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ ≤ π * (1 * 1) := mul_le_mul' le_rfl (mul_le_mul' hk.le hq)
        _ = π := by rw [mul_one, mul_one]
  rwa [map_mul, hk, one_mul] at key

theorem mulBoundInProof_414 {K F : Type} [NormedField K] [Field F] [Algebra K F]
    {w : Valuation F Γ} {π : Γ} {e : F → F} (h : NormedFieldValuationMaxPadicAlgCl K w π e) {u R : F} (hu : w u = 1)
    (hu' : w (e u) ≤ π) (hR : w (e R) ≤ π * w R) : w (e (u * R)) ≤ π * w (u * R) := by
  have e1 := h.mul u R
  rw [hu, one_mul] at e1
  have hw : w (u * R) = w R := by rw [map_mul, hu, one_mul]
  have hidImpl : e (u * R) = (e (u * R) - u * e R - R * e u) + u * e R + R * e u := by ring
  rw [hw, hidImpl]
  refine w.map_add_le (w.map_add_le e1 ?_) ?_
  · rw [map_mul, hu, one_mul]
    exact hR
  · rw [map_mul, mul_comm]
    exact mul_le_mul' hu' le_rfl

theorem mulBoundInProof_513 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) (hP : SubElimCondition z c η)
    (hDz : D z ≠ 0) (a ρ : PadicAlgCl p) (ha : IntegralIdentityLogCondition c a ρ) (δ δ' : F → F)
    (hδ : IsHomogeneousSubalgebraCondition p (H.v a ρ) δ) (hLe_2 : IsHomogeneousSubalgebraCondition p (H.v a ρ) δ')
    (hc : ∀ t : PadicAlgCl p, δ (algebraMap (PadicAlgCl p) F t) = δ' (algebraMap (PadicAlgCl p) F t)) :
    ∃ φ : F, ∀ g, H.v a ρ (δ' g - δ g - φ * D g) ≤ H.v a ρ (p : F) * H.v a ρ g := by
  obtain ⟨-, -, hz, hcz, -, -, coeffInProof_62, hBi, hΦ, hloc⟩ := algebraMapPadicAlgCl_5 hE H hF a ρ ha
  have hρ : ρ ≠ 0 := ha.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  obtain ⟨y, hy⟩ : ∃ y : F,
      y = (z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ := ⟨_, rfl⟩
  have hDy : D y ≠ 0 := by
    have hy' : y = algebraMap (PadicAlgCl p) F ρ⁻¹ * (z - algebraMap (PadicAlgCl p) F a) := by
      rw [hy, map_inv₀, div_eq_inv_mul]
    rw [hy', Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, map_sub,
      Derivation.map_algebraMap, sub_zero, smul_eq_mul]
    exact mul_ne_zero (by rw [map_inv₀]; exact inv_ne_zero hAlgebraMapNeRoot_3) hDz
  obtain ⟨φ, hφ⟩ : ∃ φ : F, φ = (δ' y - δ y) / D y := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : F → F, e = fun g => δ' g - δ g - φ * D g := ⟨_, rfl⟩
  suffices key : ∀ g, H.v a ρ (e g) ≤ H.v a ρ (p : F) * H.v a ρ g by
    refine ⟨φ, fun g => ?_⟩
    have := key g
    rwa [he] at this
  have realInProof_64 : NormedFieldValuationMaxPadicAlgCl (PadicAlgCl p) (H.v a ρ) (H.v a ρ (p : F)) e := by
    refine ⟨fun g h => ?_, fun g h => ?_, fun t => ?_⟩
    · have hidImpl : e (g + h) - e g - e h =
          (δ' (g + h) - δ' g - δ' h) - (δ (g + h) - δ g - δ h) := by
        simp only [he, map_add]
        ring
      rw [hidImpl]
      exact (H.v a ρ).map_sub_le (hLe_2.add g h) (hδ.add g h)
    · have hidImpl : e (g * h) - g * e h - h * e g =
          (δ' (g * h) - g * δ' h - h * δ' g) - (δ (g * h) - g * δ h - h * δ g) := by
        simp only [he, Derivation.leibniz, smul_eq_mul]
        ring
      rw [hidImpl]
      exact (H.v a ρ).map_sub_le (hLe_2.mul g h) (hδ.mul g h)
    · simp only [he, hc, Derivation.map_algebraMap, mul_zero, sub_self]
  have hValueNonneg_46 : e y = 0 := by
    simp only [he]
    rw [hφ, div_mul_cancel₀ _ hDy, sub_self]
  have hy1 : H.v a ρ y ≤ 1 := by
    have h1 := H.algebraicIndependentIdentity a ρ ha X
    rw [← hy, aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
      Valuation.map_one] at h1
    exact h1.le
  have hpy : ∀ P : (PadicAlgCl p)[X],
      H.v a ρ (e (aeval y P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval y P) := by
    intro P
    have h1 := realInProof_64.starRingEndEqPadicAlgCl hy1 hValueNonneg_46 P
    have h2 := H.algebraicIndependentIdentity a ρ ha P
    rw [← hy] at h2
    rw [h2]
    exact h1
  have hyz : aeval y (C a + C ρ * X) = z := by
    rw [hy]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring
  have hpz : ∀ P : (PadicAlgCl p)[X],
      H.v a ρ (e (aeval z P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval z P) := by
    intro P
    have h1 := hpy (P.comp (C a + C ρ * X))
    rwa [aeval_comp, hyz] at h1
  have hz0Impl : z ≠ 0 := fun h0 => hE.free ⟨X, X_ne_zero, by rw [aeval_X, h0]⟩
  have hMulEqBy_67 : H.v a ρ (e z) ≤ H.v a ρ (p : F) * H.v a ρ z := by
    have h1 := hpz X
    rwa [aeval_X] at h1
  have hValueEqZero_24 : H.v a ρ (e z) ≤ H.v a ρ (p : F) := hMulEqBy_67.trans (mul_le_of_le_one_right' hz.le)
  have hAlgebraMapEqBy_48 : H.v a ρ (e (algebraMap (PadicAlgCl p) F c / z)) ≤ H.v a ρ (p : F) := by
    have h1 : H.v a ρ (e (algebraMap (PadicAlgCl p) F c / z)) ≤
        H.v a ρ (p : F) * H.v a ρ (algebraMap (PadicAlgCl p) F c / z) :=
      realInProof_64.evalLePow hz0Impl (by rw [realInProof_64.coeffEqSupport, Valuation.map_zero]; exact zero_le) hMulEqBy_67
    exact h1.trans (mul_le_of_le_one_right' hcz.le)
  have hK : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F k) ≤ 1 := by
    intro k hk
    have h1 := coeffInProof_62 (MvPolynomial.C k) (fun m => by
      rw [MvPolynomial.coeff_C]
      split_ifs <;> simp [hk])
    simpa [ev] using h1
  have hxw : ∀ n, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] n) ≤ 1 := by
    intro n
    fin_cases n
    exacts [hz.le, hcz.le, (hF.small a ρ ha).le]
  have hint : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      ∀ i m, ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
    intro A hA i m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have h1 : ((m i : PadicAlgCl p) + 1) = ((m i + 1 : ℕ) : PadicAlgCl p) := by push_cast; ring
    rw [h1]
    calc _ ≤ 1 * 1 :=
          mul_le_mul (hA _) (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm : ∀ s t : F, H.v a ρ s ≤ 1 → H.v a ρ t ≤ H.v a ρ (p : F) →
      H.v a ρ (s * t) ≤ H.v a ρ (p : F) := by
    intro s t hs ht
    rw [map_mul]
    exact (mul_le_mul' hs ht).trans (one_mul _).le
  have hExpEqExpLeExp_5 : H.v a ρ (e η) ≤ H.v a ρ (p : F) := by
    have hG := mvPolynomialBound_50 (H.v a ρ) (H.v a ρ (p : F)) e realInProof_64 hK
      ![z, algebraMap (PadicAlgCl p) F c / z, η] hxw Φ hE.int
    rw [← hE.root, Fin.sum_univ_three] at hG
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hG
    have hd : ∀ i, H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.pderiv i Φ)) ≤ 1 := fun i => coeffInProof_62 _ (hint Φ hE.int i)
    have hidImpl : e η * (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) =
        (e η - (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 0 Φ) * e z +
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 1 Φ) * e (algebraMap (PadicAlgCl p) F c / z) +
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 2 Φ) * e η)) +
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 0 Φ) * e z +
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 1 Φ) * e (algebraMap (PadicAlgCl p) F c / z) := by
      simp only [ev]
      ring
    calc H.v a ρ (e η) = H.v a ρ (e η * (1 - ev z c η (MvPolynomial.pderiv 2 Φ))) := by
          rw [map_mul, hΦ, mul_one]
      _ ≤ H.v a ρ (p : F) := by
          rw [hidImpl]
          exact (H.v a ρ).map_add_le ((H.v a ρ).map_add_le hG (hm _ _ (hd 0) hValueEqZero_24))
            (hm _ _ (hd 1) hAlgebraMapEqBy_48)
  have hex : ∀ i, H.v a ρ (e (![z, algebraMap (PadicAlgCl p) F c / z, η] i)) ≤
      H.v a ρ (p : F) := by
    intro i
    fin_cases i
    exacts [hValueEqZero_24, hAlgebraMapEqBy_48, hExpEqExpLeExp_5]
  have hCoeffBound_2 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (e (ev z c η A)) ≤ H.v a ρ (p : F) := by
    intro A hA
    have hG := mvPolynomialBound_50 (H.v a ρ) (H.v a ρ (p : F)) e realInProof_64 hK
      ![z, algebraMap (PadicAlgCl p) F c / z, η] hxw A hA
    have hS := (H.v a ρ).map_sum_le (s := Finset.univ)
      (f := fun i => MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.pderiv i A) * e (![z, algebraMap (PadicAlgCl p) F c / z, η] i))
      (fun i _ => hm _ _ (coeffInProof_62 _ (hint A hA i)) (hex i))
    have h1 := (H.v a ρ).map_add_le hG hS
    rwa [sub_add_cancel] at h1
  intro g
  by_cases hg : g = 0
  · rw [hg, realInProof_64.aevalIff, Valuation.map_zero]
    exact zero_le
  obtain ⟨P, Q, -, hP0, hAevalGtElim, hmem, hmemImpl⟩ := hP g hg
  have hPz : aeval z P ≠ 0 := fun h0 => hE.free ⟨P, hP0, h0⟩
  have hQz : aeval z Q ≠ 0 := fun h0 => hE.free ⟨Q, hAevalGtElim, h0⟩
  have h1 := hloc _ hmem
  have h2 := hloc _ hmemImpl
  have hvu : H.v a ρ (g * aeval z Q / aeval z P) = 1 := by
    have h3 : H.v a ρ (g * aeval z Q / aeval z P) * H.v a ρ (aeval z P / (g * aeval z Q)) = 1 := by
      rw [← map_mul, show g * aeval z Q / aeval z P * (aeval z P / (g * aeval z Q)) = 1 by
        field_simp, Valuation.map_one]
    refine le_antisymm h1 ?_
    calc (1 : Γ) = _ := h3.symm
      _ ≤ H.v a ρ (g * aeval z Q / aeval z P) * 1 := mul_le_mul' le_rfl h2
      _ = _ := mul_one _
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hmem
  have heuImpl : H.v a ρ (e (g * aeval z Q / aeval z P)) ≤ H.v a ρ (p : F) := by
    rw [hu]
    have hq : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) ≤ 1 := by
      rw [← hu]
      exact h1
    exact valuationMapZeroLe_2 realInProof_64 (hBi B hB hB0) hq (hCoeffBound_2 A hA) (hCoeffBound_2 B hB)
  have hgeqImpl : g = g * aeval z Q / aeval z P * (aeval z P / aeval z Q) := by
    field_simp
  rw [hgeqImpl]
  exact mulBoundInProof_414 realInProof_64 hvu heuImpl (realInProof_64.evalLePow hQz (hpz P) (hpz Q))

theorem oneIdentity_280 : mk 0 0 = 1 := rfl

theorem algebraMapEqOne_23 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {t : K} (ht : t ≠ 0) : u (algebraMap K F t) = 1 := by
  have h0 : u (algebraMap K F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr ht
  rw [multiplicativeIdentity h0, hu.1, hu.2, neg_zero, oneIdentity_280]

theorem algebraMapLeOne_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : PlaceImpl K u) (t : K) : u (algebraMap K F t) ≤ 1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, Valuation.map_zero]
    exact zero_le
  · exact (algebraMapEqOne_23 hu ht).le

theorem oneBound_269 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {f : F} {s : K} (h : u (f - algebraMap K F s) < 1) : u f ≤ 1 := by
  rw [← sub_add_cancel f (algebraMap K F s)]
  exact (u.map_add _ _).trans (max_le h.le (algebraMapLeOne_45 hu s))

theorem algebraMapLtOne_18 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    {f g : F} {s r : K} (hf : u (f - algebraMap K F s) < 1) (hg : u (g - algebraMap K F r) < 1) :
    u (f + g - algebraMap K F (s + r)) < 1 := by
  have e : f + g - algebraMap K F (s + r) =
      (f - algebraMap K F s) + (g - algebraMap K F r) := by
    rw [map_add]; ring
  rw [e]
  exact u.map_add_lt hf hg

theorem algebraMapLtOne_35 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {f g : F} {s r : K} (hf : u (f - algebraMap K F s) < 1)
    (hg : u (g - algebraMap K F r) < 1) : u (f * g - algebraMap K F (s * r)) < 1 := by
  have e : f * g - algebraMap K F (s * r) =
      f * (g - algebraMap K F r) + algebraMap K F r * (f - algebraMap K F s) := by
    rw [map_mul]; ring
  rw [e]
  refine u.map_add_lt ?_ ?_
  · rw [u.map_mul]
    refine lt_of_le_of_lt (mul_le_mul' (oneBound_269 hu hf) le_rfl) ?_
    rw [one_mul]
    exact hg
  · rw [u.map_mul]
    refine lt_of_le_of_lt (mul_le_mul' (algebraMapLeOne_45 hu r) le_rfl) ?_
    rw [one_mul]
    exact hf

theorem algebraMapLtOne_33 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {f : F} {s : K} (hs : s ≠ 0) (h : u (f - algebraMap K F s) < 1) :
    u (f⁻¹ - algebraMap K F s⁻¹) < 1 := by
  have h1 : u (algebraMap K F s) = 1 := algebraMapEqOne_23 hu hs
  have hf : u f = 1 := by
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt u (by rw [h1]; exact h)
  have rEqZero : f ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hf
    exact zero_ne_one hf
  have hs0 : algebraMap K F s ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hs
  rw [map_inv₀, inv_sub_inv rEqZero hs0, map_div₀, u.map_mul, hf, h1, mul_one, div_one,
    Valuation.map_sub_swap]
  exact h

theorem sEqR {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) {s r : K} (h : u (algebraMap K F s - algebraMap K F r) < 1) : s = r := by
  by_contra hNeInProof
  rw [← map_sub, algebraMapEqOne_23 hu (sub_ne_zero.mpr hNeInProof)] at h
  exact lt_irrefl _ h

theorem mvPolynomialLtOne_15 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (x : Fin 3 → F) (q : Fin 3 → K)
    (hx : ∀ i, u (x i - algebraMap K F (q i)) < 1) (A : MvPolynomial (Fin 3) K) :
    u (MvPolynomial.aeval x A - algebraMap K F (MvPolynomial.eval q A)) < 1 := by
  induction A using MvPolynomial.induction_on with
  | C t =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, sub_self, Valuation.map_zero]
    exact zero_lt_one
  | add A B hA hB =>
    rw [map_add, MvPolynomial.eval_add]
    exact algebraMapLtOne_18 hA hB
  | mul_X A i hA =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact algebraMapLtOne_35 hu hA (hx i)

theorem aevalLtOne_5 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : PlaceImpl K u) (x : F) (b : K) (hx : u (x - algebraMap K F b) < 1) (P : K[X]) :
    u (aeval x P - algebraMap K F (P.eval b)) < 1 := by
  induction P using Polynomial.induction_on with
  | C t =>
    rw [aeval_C, eval_C, sub_self, Valuation.map_zero]
    exact zero_lt_one
  | add P Q hP hQ =>
    rw [map_add, eval_add]
    exact algebraMapLtOne_18 hP hQ
  | monomial n t h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact algebraMapLtOne_35 hu h hx

theorem padicAlgClBound_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (b : PadicAlgCl p) (hb : subalgebraInProof c b) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u b (algebraMap (PadicAlgCl p) F t) = 1) ∧
    (∀ (f g : F) (s r : PadicAlgCl p), H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b (g - algebraMap (PadicAlgCl p) F r) < 1 →
      H.u b (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 ∧ H.u b (f * g - algebraMap (PadicAlgCl p) F (s * r)) < 1) ∧
    (∀ (f : F) (s : PadicAlgCl p), s ≠ 0 → H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b (f⁻¹ - algebraMap (PadicAlgCl p) F s⁻¹) < 1) ∧
    (∀ (f : F) (s : PadicAlgCl p), H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b f ≤ 1) ∧
    (∀ s r : PadicAlgCl p, H.u b (algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F r) < 1 → s = r) ∧
    (∀ i, ‖mvPolynomialEqAeval H η b i‖ < 1) ∧
    H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 ∧
    (∀ A : MvPolynomial (Fin 3) (PadicAlgCl p),
      H.u b (ev z c η A - algebraMap (PadicAlgCl p) F (MvPolynomial.eval (mvPolynomialEqAeval H η b) A)) < 1) ∧
    (∀ P : (PadicAlgCl p)[X], H.u b (aeval z P - algebraMap (PadicAlgCl p) F (P.eval b)) < 1) ∧
    MvPolynomial.eval (mvPolynomialEqAeval H η b) Φ = mvPolynomialEqAeval H η b 2 := by
  have hu : PlaceImpl (PadicAlgCl p) (H.u b) := (H.place b hb).1
  have subgroupZMod_3 : primrecSucc (H.u b (z - algebraMap (PadicAlgCl p) F b)) = 1 := (H.place b hb).2
  have h0 : H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 := by
    have hNeInProof : H.u b (z - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
      intro h
      rw [h] at subgroupZMod_3
      simp [primrecSucc] at subgroupZMod_3
    rw [multiplicativeIdentity hNeInProof, hu.1 _, subgroupZMod_3, ← oneIdentity_280]
    refine lt_of_le_of_ne (lieEqFinrank.mpr (Or.inr ⟨rfl, by norm_num⟩)) ?_
    intro h
    have := lieEqFinrank.mp h.symm.le
    norm_num at this
  have hbnImpl : ‖b‖ < 1 := hb.1
  have hc1 : ‖c / b‖ < 1 := by
    rcases hb.2 with hc | hc
    · rw [hc, zero_div, norm_zero]
      exact zero_lt_one
    · have hNormEqLtOfLeOfLt_2 : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg c) hc
      rw [norm_div]
      exact (div_lt_one hNormEqLtOfLeOfLt_2).mpr hc
  have h1 : H.u b (algebraMap (PadicAlgCl p) F c / z -
      algebraMap (PadicAlgCl p) F (c / b)) < 1 := by
    by_cases hc : c = 0
    · have e : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / b) = 0 := by
        rw [hc, zero_div, map_zero, zero_div, sub_zero]
      rw [e, Valuation.map_zero]
      exact zero_lt_one
    · have hb0Impl : b ≠ 0 := by
        rintro rfl
        rcases hb.2 with h | h
        · exact hc h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine algebraMapLtOne_35 hu ?_ (algebraMapLtOne_33 hu hb0Impl h0)
      rw [sub_self, Valuation.map_zero]
      exact zero_lt_one
  have hcondImpl : subalgebraInProof c b ∧ ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
      H.u b (η - algebraMap (PadicAlgCl p) F t) < 1 := ⟨hb, hF.value b hb⟩
  have htv : fderivEqAdd H η b = Classical.choose hcondImpl.2 := by
    unfold fderivEqAdd
    rw [dite_eq_left hcondImpl]
  have hspec := Classical.choose_spec hcondImpl.2
  have h2 : H.u b (η - algebraMap (PadicAlgCl p) F (fderivEqAdd H η b)) < 1 := by
    rw [htv]
    exact hspec.2
  have hx : ∀ i, H.u b (![z, algebraMap (PadicAlgCl p) F c / z, η] i -
      algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η b i)) < 1 := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have algebraMapInProof_147 := mvPolynomialLtOne_15 hu ![z, algebraMap (PadicAlgCl p) F c / z, η] (mvPolynomialEqAeval H η b) hx
  refine ⟨fun t ht => algebraMapEqOne_23 hu ht,
    fun f g s r hf hg => ⟨algebraMapLtOne_18 hf hg, algebraMapLtOne_35 hu hf hg⟩,
    fun f s hs h => algebraMapLtOne_33 hu hs h,
    fun f s h => oneBound_269 hu h,
    fun s r h => sEqR hu h, ?_, h0, fun A => algebraMapInProof_147 A,
    fun P => aevalLtOne_5 hu z b h0 P, ?_⟩
  · intro i
    fin_cases i
    · exact hbnImpl
    · exact hc1
    · show ‖fderivEqAdd H η b‖ < 1
      rw [htv]
      exact hspec.1
  · have hΦ := algebraMapInProof_147 Φ
    rw [← hE.root] at hΦ
    apply sEqR hu
    have e : algebraMap (PadicAlgCl p) F (MvPolynomial.eval (mvPolynomialEqAeval H η b) Φ) -
        algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η b 2) =
        (η - algebraMap (PadicAlgCl p) F (mvPolynomialEqAeval H η b 2)) -
          (η - algebraMap (PadicAlgCl p) F (MvPolynomial.eval (mvPolynomialEqAeval H η b) Φ)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 hΦ)

theorem mvPolynomialLtOne_3 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q A - A.coeff 0‖ < 1 := by
  have hc : A.coeff 0 = ∑ m ∈ A.support, A.coeff m * (if m = 0 then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact MvPolynomial.notMem_support_iff.mp h
  rw [MvPolynomial.eval_eq', hc, ← Finset.sum_sub_distrib]
  obtain ⟨m, -, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le A.support
    (fun m => A.coeff m * ∏ i, q i ^ m i - A.coeff m * (if m = 0 then 1 else 0))
  refine hle.trans_lt ?_
  rw [← mul_sub, norm_mul]
  have hd : ‖∏ i, q i ^ m i - (if m = 0 then (1 : PadicAlgCl p) else 0)‖ < 1 := by
    by_cases h0 : m = 0
    · subst h0
      simp
    · simp only [h0, ↓reduceIte, sub_zero, norm_prod]
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by simpa using Finsupp.ne_iff.mp h0
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hlt : ‖q j ^ m j‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (hq j) hj
      have hle : ∏ k ∈ Finset.univ.erase j, ‖q k ^ m k‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun k _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hq k).le)
      exact (mul_le_of_le_one_right (norm_nonneg _) hle).trans_lt hlt
  calc ‖A.coeff m‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hA m) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hd

theorem mvPolynomialNeZero_53 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : MvPolynomial.eval q B ≠ 0 := by
  intro h
  have he := mvPolynomialLtOne_3 B hB q hq
  rw [h, zero_sub, norm_neg, hB0] at he
  exact lt_irrefl _ he

theorem mvPolynomialNeZero_76 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    1 - MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have hc : ∀ m, ‖(MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have e : ((m 2 : PadicAlgCl p) + 1) = ((m 2 + 1 : ℕ) : PadicAlgCl p) := by push_cast; ring
    rw [e]
    exact (mul_le_mul (hint _) (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have h0 : (MvPolynomial.pderiv 2 Φ).coeff 0 = Φ.coeff (Finsupp.single 2 1) := by
    rw [MvPolynomial.coeff_pderiv]
    simp
  have he := mvPolynomialLtOne_3 _ hc q hq
  rw [h0] at he
  intro h
  rw [← sub_eq_zero.mp h] at he
  have hm := IsUltrametricDist.norm_add_le_max (1 - Φ.coeff (Finsupp.single 2 1))
    (Φ.coeff (Finsupp.single 2 1))
  rw [sub_add_cancel, norm_one] at hm
  exact absurd hm (not_le.mpr (max_lt he honeImpl))
end uniformPointsCard
end Arithmetic.PadicValuationGraphs
end
end
