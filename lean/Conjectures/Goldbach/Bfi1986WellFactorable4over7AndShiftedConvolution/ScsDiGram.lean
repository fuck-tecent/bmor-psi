import Mathlib
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part053

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`):
Exact signed Poincaré Gram unfolding on `Γ₀(N)` and uniform small-`q` Cauchy-Schwarz bound (`ScsDiGram`).

Proves:
1. `scs_cost_eq_signed`: exact complex unfolding of `R15Spec.cost N ε F S c` into the diagonal
   `∫ z in cuspStrip, ‖s z‖^2` plus the signed Kloosterman-type sum over `q ∈ moduli N a` and
   `u : (ZMod q.val)ˣ` (preserving the `e(ε m x + ε n x / D)` oscillation).
2. `scs_small_q_bound`: for any `q ≥ 1` and `b ≤ 16 * a`, the `q`-th off-diagonal block has
   norm `≤ 9 * ∫ z in cuspStrip, ‖s z‖^2` (uniform in `q` via `inversion q` involution + periodic folding).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped UpperHalfPlane BigOperators Classical ComplexConjugate MatrixGroups Pointwise Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.R15Gram
open Goldbach.Dyadic2k.HighModulus.R13Mass
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson (levelMeasure periodize periodize_summable unique_translate)

/-! ### 1. Signed orbital kernel and exact complex unfolding on `Γ₀(N)` -/

/-- Signed Bruhat kernel `s(x - u/q, y) * conj(s(u⁻¹/q - x/D, y/D))`. -/
def signedKernel (s : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) : ℂ :=
  let D := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
  s (point (x - shift q u) y) * conj (s (point (shift q u⁻¹ - x / D) (y / D)))

theorem norm_signedKernel (s : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) :
    ‖signedKernel s q u y x‖ = kernel s q u y x := by
  unfold signedKernel kernel
  rw [norm_mul, Complex.norm_conj]

private theorem isPeriodic_invariant {N : ℕ} {s : ℍ → ℂ} (ht : IsPeriodic s)
    (h : gamma0Infinity N) (z : ℍ) : s (h • z) = s z := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.property
  change s ((h : Gamma0Perm N) • z) = _
  rw [← hk]
  change s (((gamma0Translation N ^ k : Gamma0Perm N) : ModularPermGroup) • z) = _
  rw [Subgroup.coe_zpow]
  change s ((modularPerm ModularGroup.T ^ k) • z) = _
  rw [modularPerm_zpow, modularPerm_smul, ht k]

private theorem isPeriodic_rep {N : ℕ} {s : ℍ → ℂ} (ht : IsPeriodic s)
    (g : Gamma0Perm N) (z : ℍ) :
    s (rightCosetRep (gamma0Infinity N) (Quotient.mk _ g) • z) = s (g • z) := by
  let r := rightCosetRep (gamma0Infinity N) (Quotient.mk _ g)
  have he : Quotient.mk (QuotientGroup.rightRel (gamma0Infinity N)) r = Quotient.mk _ g :=
    Quotient.out_eq _
  let h : gamma0Infinity N := ⟨r * g⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact he.symm)⟩
  have hu := isPeriodic_invariant ht h (g • z)
  change s ((r * g⁻¹) • (g • z)) = _ at hu
  rwa [← mul_smul, inv_mul_cancel_right] at hu

private theorem isPeriodic_point_add {s : ℍ → ℂ} (ht : IsPeriodic s)
    (x : ℝ) {y : ℝ} (hy : 0 < y) (k : ℤ) :
    s (point (x + (k : ℝ)) y) = s (point x y) := by
  have he : ModularGroup.T ^ k • point x y = point (x + (k : ℝ)) y := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (ModularGroup.T ^ k • point x y).re = (point (x + (k : ℝ)) y).re
      rw [ModularGroup.re_T_zpow_smul, point_re _ hy, point_re _ hy]
    · change (ModularGroup.T ^ k • point x y).im = (point (x + (k : ℝ)) y).im
      rw [ModularGroup.im_T_zpow_smul, point_im _ hy, point_im _ hy]
  rw [← he, ht k]

private theorem periodize_invariant {N : ℕ} (s : ℍ → ℂ) (g : Gamma0Perm N) (z : ℍ) :
    periodize N (cuspStrip.indicator s) (g • z) = periodize N (cuspStrip.indicator s) z := by
  simp only [periodize, ← mul_smul]
  exact (Equiv.mulRight g).tsum_eq (fun k : Gamma0Perm N => cuspStrip.indicator s (k • z))

private def signedRow (N : ℕ) (s : ℍ → ℂ) (z : ℍ) (r : Option (EisensteinPrimitiveRow N)) : ℂ :=
  s ((normalizedCuspRepresentative N r).val • z)

private theorem periodize_rows (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a)
    {s : ℍ → ℂ} (ht : IsPeriodic s) (hb : Supported s a b) (z : ℍ) :
    Summable (signedRow N s z) ∧ periodize N (cuspStrip.indicator s) z = ∑' r, signedRow N s z r := by
  let Q := Quotient (QuotientGroup.rightRel (gamma0Infinity N))
  let e : Q × gamma0Infinity N ≃ Gamma0Perm N :=
    (Equiv.prodComm _ _).trans (Equiv.ofBijective _ (rightCosetRep_bijective _))
  let F := fun g : Gamma0Perm N => cuspStrip.indicator s (g • z)
  have hf : Summable F := periodize_summable N ha hb.strip z
  have hcomp : Summable (fun q => F (e q)) := hf.comp_injective e.injective
  let G (q : Q) := ∑' g : gamma0Infinity N, F (e (q, g))
  let E := normalizedCuspClassEquiv N
  have heq (q : Q) : G q = s (rightCosetRep (gamma0Infinity N) q • z) := by
    let w := rightCosetRep (gamma0Infinity N) q • z
    have he (g : gamma0Infinity N) : F (e (q, g)) = cuspStrip.indicator s (g • w) := by
      change cuspStrip.indicator s (((g : Gamma0Perm N) * rightCosetRep (gamma0Infinity N) q) • z) = _
      rw [mul_smul]; rfl
    obtain ⟨g, hg, hu⟩ := unique_translate N w
    rw [show G q = _ from tsum_eq_single g (f := fun t => F (e (q, t))) (by
      intro t ht'
      rw [he t, indicator_of_notMem (show t • w ∉ cuspStrip from fun hm => ht' (hu t hm))])]
    rw [he g]; exact (Set.indicator_of_mem (show g • w ∈ cuspStrip from hg) s).trans (isPeriodic_invariant ht g w)
  have hw : signedRow N s z = G ∘ E := by
    funext r
    rw [Function.comp_apply, heq]
    exact (isPeriodic_rep ht (gamma0PermHom N (normalizedCuspRepresentative N r)) z).symm
  rw [hw]
  refine ⟨hcomp.prod.comp_injective E.injective, ?_⟩
  change (∑' g, F g) = ∑' r, G (E r)
  rw [E.tsum_eq G, ← e.tsum_eq F, hcomp.tsum_prod]

private theorem signed_row_product {N : ℕ} {s : ℍ → ℂ} (ht : IsPeriodic s)
    (x : ℝ) {y : ℝ} (hy : 0 < y)
    (q : EisensteinDenominator N) (u : (ZMod q.val)ˣ) (k : ℤ) :
    s (point x y) * conj (signedRow N s (point x y) (some (eisensteinRowEquiv N ⟨q, u, k⟩))) =
      signedKernel s q.val u y (x + (shift q.val u + (k : ℝ))) := by
  let p := eisensteinRowOfFiber N ⟨q, u, k⟩
  let g := (normalizedCuspRepresentative N (some p)).val
  let z := point x y
  let X := x + (shift q.val u + (k : ℝ))
  let D := (q.val : ℝ) ^ 2 * (X ^ 2 + y ^ 2)
  obtain ⟨hc, hd⟩ := normalizedCuspRepresentative_bottom N p
  change g 1 0 = (q.val : ℤ) at hc
  change g 1 1 = eisensteinUnitRepresentative q.val u k at hd
  have hq : 0 < (q.val : ℝ) := Nat.cast_pos.mpr q.property.1
  have hd' : 0 < D := by unfold D; positivity
  have hshift : (g 1 1 : ℝ) / (g 1 0 : ℝ) = shift q.val u + (k : ℝ) := by
    rw [hc, hd, eisensteinUnitRepresentative, shift]; push_cast; field_simp
  have ht₀ : (g 0 0 : ZMod q.val) = (↑u⁻¹ : ZMod q.val) := by
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = (1 : ℤ) :=
      (Matrix.det_fin_two g.val).symm.trans g.property
    rw [hc, hd] at hdet
    have h : (g 0 0 : ZMod q.val) * (u : ZMod q.val) = 1 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_self, mul_zero, sub_zero, cast_eisensteinUnitRepresentative] using
        congrArg (Int.cast : ℤ → ZMod q.val) hdet
    change (g 0 0 : ZMod q.val) = (↑u⁻¹ : ZMod q.val)
    simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] using
      congrArg (fun w : ZMod q.val => w * (↑u⁻¹ : ZMod q.val)) h
  obtain ⟨l, hl⟩ := exists_eisensteinUnitRepresentative q.val u⁻¹ ht₀
  have htop : (g 0 0 : ℝ) / q.val = shift q.val u⁻¹ + (l : ℝ) := by
    rw [← hl, eisensteinUnitRepresentative, shift]; push_cast; field_simp
  obtain ⟨hRe, hIm⟩ := sl_smul_cusp_coordinates g z (by rw [hc]; exact_mod_cast q.property.1.ne')
  have hr : z.re = x := point_re _ hy
  have hi : z.im = y := point_im _ hy
  rw [hshift, hc, Int.cast_natCast, hr, hi, htop] at hRe
  rw [hshift, hc, Int.cast_natCast, hr, hi] at hIm
  have he : g • z = point ((shift q.val u⁻¹ - X / D) + l) (y / D) := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (g • z).re = (point _ _).re
      rw [point_re _ (div_pos hy hd'), hRe]; unfold D X; ring
    · change (g • z).im = (point _ _).im
      rw [point_im _ (div_pos hy hd'), hIm]
  change s (point x y) * conj (s (g • z)) =
    s (point (X - shift q.val u) y) * conj (s (point (shift q.val u⁻¹ - X / D) (y / D)))
  rw [he, isPeriodic_point_add ht _ (div_pos hy hd') l,
    show X - shift q.val u = x + k by unfold X; ring, isPeriodic_point_add ht x hy k]

private theorem signedKernel_integrable {a b : ℝ} (ha : 0 < a) {s : ℍ → ℂ}
    (hs : Continuous s) (hb : Supported s a b) {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) {y : ℝ} (hy : 0 < y) : Integrable (signedKernel s q u y) := by
  have hcont : Continuous (signedKernel s q u y) := by
    have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    let D (x : ℝ) := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    have hDc : Continuous D := by unfold D; fun_prop
    have hDpos : ∀ x, 0 < D x := fun x => by unfold D; positivity
    have hp1 : Continuous (fun x : ℝ => point (x - shift q u) y) :=
      continuous_iff_continuousAt.mpr fun x =>
        point_cont (X := fun r => r - shift q u) (Y := fun _ => y) (by fun_prop) continuousAt_const hy
    have hp2 : Continuous (fun x : ℝ => point (shift q u⁻¹ - x / D x) (y / D x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        point_cont (X := fun r => shift q u⁻¹ - r / D r) (Y := fun r => y / D r)
          (continuousAt_const.sub (continuousAt_id.div hDc.continuousAt (hDpos x).ne'))
          (continuousAt_const.div hDc.continuousAt (hDpos x).ne') (div_pos hy (hDpos x))
    exact (hs.comp hp1).mul (Complex.continuous_conj.comp (hs.comp hp2))
  refine (kernel_integrable ha hs hb u hy).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_signedKernel]

private theorem signedOrbital_integrable {a b : ℝ} (ha : 0 < a) {s : ℍ → ℂ}
    (hs : Continuous s) (hb : Supported s a b) {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    IntegrableOn (fun y : ℝ => (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel s q u y x) (Icc a b) := by
  have hmeas : Measurable (Function.uncurry (signedKernel s q u)) := by
    have hp {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
        Measurable (fun p => point (f p) (g p)) :=
      measurable_upperFromCoordinates.comp (hf.prodMk hg)
    let D (p : ℝ × ℝ) := (q : ℝ) ^ 2 * (p.2 ^ 2 + p.1 ^ 2)
    have hd : Measurable D := by unfold D; fun_prop
    exact (hs.measurable.comp (hp (measurable_snd.sub measurable_const) measurable_fst)).mul
      (Complex.continuous_conj.measurable.comp (hs.measurable.comp
        (hp (measurable_const.sub (measurable_snd.div hd)) (measurable_fst.div hd))))
  have hm := hmeas.stronglyMeasurable.integral_prod_right (ν := volume)
  refine (orbital_integrable ha hs hb u).mono'
    (((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const (2 : ℕ)).inv).mul
      hm.measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg y))]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x => norm_signedKernel s q u y x))) (by positivity)

private theorem tsum_option_split_C {A : Type*} (f : Option A → ℂ)
    (hSum : Summable (fun p => f (some p))) :
    (∑' p, f p) = f none + ∑' p, f (some p) := by
  let e : PUnit.{1} ⊕ A ≃ Option A :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := fun | none => Sum.inl PUnit.unit | some p => Sum.inr p
      left_inv := fun | Sum.inl PUnit.unit => rfl | Sum.inr _ => rfl
      right_inv := fun | none => rfl | some _ => rfl }
  let G (_ : PUnit.{1}) := f none
  let H (p : A) := f (some p)
  have hG : Summable G := (hasSum_fintype G).summable
  calc (∑' p, f p) = ∑' v : PUnit.{1} ⊕ A, f (e v) := (e.tsum_eq f).symm
    _ = ∑' v : PUnit.{1} ⊕ A, Sum.elim G H v := tsum_congr fun v => by cases v <;> rfl
    _ = (∑' v, G v) + ∑' p, H p := Summable.tsum_sum hG hSum
    _ = f none + ∑' p, f (some p) := by rw [tsum_fintype (f := G)]; simp [G, H]

private def signedSectionTerm (s : ℍ → ℂ) (q : ℕ) (u : (ZMod q)ˣ) (y x : ℝ) : ℂ :=
  ∑' k : ℤ, signedKernel s q u y (x + (shift q u + (k : ℝ)))

private theorem signed_orbit_fiber (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a)
    {s : ℍ → ℂ} (ht : IsPeriodic s) (x : ℝ) {y : ℝ} (hy : a ≤ y)
    (q : EisensteinDenominator N)
    (hsq : Summable (fun p : (ZMod q.val)ˣ × ℤ => conj (signedRow N s (point x y) (some (eisensteinRowEquiv N ⟨q, p⟩))))) :
    s (point x y) * (∑' p : (ZMod q.val)ˣ × ℤ, conj (signedRow N s (point x y) (some (eisensteinRowEquiv N ⟨q, p⟩)))) =
      ∑ u : (ZMod q.val)ˣ, signedSectionTerm s q.val u y x := by
  rw [hsq.tsum_prod, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun k => signed_row_product ht x (ha.trans_le hy) q u k

private theorem conj_summable {α : Type*} {f : α → ℂ} (hf : Summable f) :
    Summable (fun i => conj (f i)) :=
  (hf.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).summable

private theorem conj_tsum_eq {α : Type*} {f : α → ℂ} (hf : Summable f) :
    conj (∑' i, f i) = ∑' i, conj (f i) :=
  (hf.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq.symm

private theorem signed_orbit_identity (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a)
    {s : ℍ → ℂ} (ht : IsPeriodic s) (hb : Supported s a b) (x : ℝ) {y : ℝ} (hy : a ≤ y) :
    s (point x y) * conj (periodize N (cuspStrip.indicator s) (point x y)) =
      ((‖s (point x y)‖ ^ 2 : ℝ) : ℂ) +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ, signedSectionTerm s q.val u y x := by
  let z := point x y
  let E := eisensteinRowEquiv N
  let G (p : Σ q : EisensteinDenominator N, (ZMod q.val)ˣ × ℤ) :=
    conj (signedRow N s z (some (E p)))
  obtain ⟨hR, he⟩ := periodize_rows N ha ht hb z
  have hRc : Summable (fun r => conj (signedRow N s z r)) := conj_summable hR
  have hi : Summable (fun p => conj (signedRow N s z (some p))) := hRc.comp_injective (Option.some_injective _)
  have hg : Summable G := hi.comp_injective E.injective
  have hconj_tsum : conj (∑' r, signedRow N s z r) = ∑' r, conj (signedRow N s z r) :=
    conj_tsum_eq hR
  have h₀ : s z * conj (signedRow N s z none) = ((‖s z‖ ^ 2 : ℝ) : ℂ) := by
    change s z * conj (s ((1 : SL(2, ℤ)) • z)) = _
    rw [one_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change s z * conj (periodize N (cuspStrip.indicator s) z) = _
  rw [he, hconj_tsum, tsum_option_split_C _ hi, mul_add, h₀,
    ← E.tsum_eq (fun p => conj (signedRow N s z (some p)))]
  congr 1
  change s z * (∑' p, G p) = _
  rw [hg.tsum_sigma, ← tsum_mul_left]
  have hf (q : EisensteinDenominator N) :
      s z * (∑' p, G ⟨q, p⟩) = ∑ u : (ZMod q.val)ˣ, signedSectionTerm s q.val u y x := by
    rw [(hg.sigma_factor q).tsum_prod, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun k => signed_row_product ht x (ha.trans_le hy) q u k
  simp_rw [hf]
  refine tsum_eq_sum fun q hq => Finset.sum_eq_zero fun u _ => by
    have hq' := lt_of_not_ge (mt (mem_moduli q).mpr hq)
    have hz : ∀ k : ℤ, signedKernel s q.val u y (x + (shift q.val u + (k : ℝ))) = 0 := fun k => by
      have h0 := kernel_modulus ha hb u hy hq' (x + (shift q.val u + (k : ℝ)))
      rw [← norm_signedKernel] at h0; exact norm_eq_zero.mp h0
    simp [signedSectionTerm, hz]

set_option maxHeartbeats 800000 in
/-- Exact signed Poincaré Gram identity on `Γ₀(N)` for any continuous periodic compact-height function `s`. -/
theorem scs_gram_eq_signed (N : ℕ) [NeZero N] {a b : ℝ} (ha : 0 < a)
    {s : ℍ → ℂ} (hs : Continuous s) (ht : IsPeriodic s) (hb : Supported s a b) :
    ((∫ z, ‖periodize N (cuspStrip.indicator s) z‖ ^ 2 ∂levelMeasure N : ℝ) : ℂ) =
      ((∫ z in cuspStrip, ‖s z‖ ^ 2 : ℝ) : ℂ) +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ,
        ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel s q.val u y x := by
  let P := periodize N (cuspStrip.indicator s)
  let G : ℍ → ℂ := fun z => cuspStrip.indicator s z * conj (P z)
  have hP_meas : Measurable P := by
    unfold P periodize
    exact Measurable.tsum fun g : Gamma0Perm N =>
      (hs.measurable.indicator strip_meas).comp (continuous_const_smul g.val).measurable
  have hG_eq : G = (slab a b).indicator (fun z => s z * conj (P z)) := by
    funext z
    by_cases hz : z ∈ cuspStrip
    · by_cases hy : z.im ∈ Icc a b
      · simp [G, indicator_of_mem hz, indicator_of_mem (show z ∈ slab a b from ⟨hz, hy⟩)]
      · have hu : z ∉ slab a b := fun h => hy h.2
        simp [G, hz, hb z hy, hu]
    · have hu : z ∉ slab a b := fun h => hz h.1
      simp [G, hz, hu]
  have hslab_int : IntegrableOn (fun z => s z * conj (P z)) (slab a b) := by
    refine (slab_integrable N ha hs hb).mono'
      (hs.measurable.mul (Complex.continuous_conj.measurable.comp hP_meas)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (orbit_bound N ha hb z) (norm_nonneg _)
  have hG_int : Integrable G := hG_eq.symm ▸ hslab_int.integrable_indicator (slab_meas a b)
  have hfin : (∑' g : Gamma0Perm N, ∫⁻ z, ‖G (g • z)‖ₑ ∂levelMeasure N) < (⊤ : ENNReal) := by
    erw [levelMeasure, ← (gamma0_isFundamentalDomain N).lintegral_eq_tsum'' (fun z => ‖G z‖ₑ)]
    exact hG_int.hasFiniteIntegral
  have hm (g : Gamma0Perm N) : AEStronglyMeasurable (fun z => G (g • z)) (levelMeasure N) :=
    (hG_int.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul g volume)).restrict
  have hunfold : ((∫ z, ‖P z‖ ^ 2 ∂levelMeasure N : ℝ) : ℂ) = ∫ z in slab a b, s z * conj (P z) := by
    rw [← integral_complex_ofReal]
    have hL : (∫ z, ((‖P z‖ ^ 2 : ℝ) : ℂ) ∂levelMeasure N) = ∫ z, (∑' g : Gamma0Perm N, G (g • z)) ∂levelMeasure N := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      have hts : (∑' g : Gamma0Perm N, G (g • z)) = P z * conj (P z) := by
        simp only [G, P, periodize_invariant, tsum_mul_right]; rfl
      dsimp only; rw [hts, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hL, integral_tsum hm hfin.ne]
    unfold levelMeasure
    erw [← (gamma0_isFundamentalDomain N).integral_eq_tsum'' G hG_int]
    rw [hG_eq, integral_indicator (slab_meas a b)]
  rw [hunfold]
  -- Convert `∫ z in slab a b` to iterated `(y, x)` integral via `hyperbolic_setIntegral_coordinates`!
  have hi_coord := (integrableOn_hyperbolic_iff (slab_meas a b) (fun z => s z * conj (P z))).mp hslab_int
  have he_coord := hyperbolic_setIntegral_coordinates (slab_meas a b) (fun z => s z * conj (P z))
  have himg : upperCoordinates '' slab a b = Ico (0 : ℝ) 1 ×ˢ Icc a b :=
    box_image (fun _ hy => ha.trans_le hy.1)
  unfold IntegrableOn at hi_coord
  rw [himg, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi_coord he_coord
  rw [he_coord, integral_prod_symm _ hi_coord]
  -- Compare with `strip_diagonal` + `∑ q ∈ moduli N a, ∑ u, ∫ y in Icc a b, ...`!
  obtain ⟨hdiag_int, hdiag_eq⟩ := strip_diagonal ha hs hb
  rw [hdiag_eq, ← integral_complex_ofReal]
  have hq_int (q : EisensteinDenominator N) :
      IntegrableOn (fun y : ℝ => ∑ u : (ZMod q.val)ˣ, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel s q.val u y x) (Icc a b) :=
    integrable_finsetSum _ fun u _ => signedOrbital_integrable ha hs hb u
  have hu_eq (q : EisensteinDenominator N) :
      (∑ u : (ZMod q.val)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel s q.val u y x) =
      ∫ y in Icc a b, ∑ u : (ZMod q.val)ˣ, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel s q.val u y x :=
    (integral_finsetSum _ fun u _ => signedOrbital_integrable ha hs hb u).symm
  simp_rw [hu_eq]
  have hdiag_C : Integrable (fun y : ℝ => (((y ^ 2)⁻¹ * ∫ x in Ico (0 : ℝ) 1, ‖s (point x y)‖ ^ 2 : ℝ) : ℂ))
      (volume.restrict (Icc a b)) := hdiag_int.ofReal
  rw [← integral_finsetSum _ fun q _ => hq_int q,
    ← integral_add hdiag_C (integrable_finsetSum _ fun q _ => hq_int q)]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hy' := ha.trans_le hy.1
  have hcoord_y : (∫ x in Ico (0 : ℝ) 1, coordinateIntegrand (fun z => s z * conj (P z)) (x, y)) =
      (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x in Ico (0 : ℝ) 1, s (point x y) * conj (P (point x y)) := by
    unfold coordinateIntegrand; simp only [Complex.real_smul, integral_const_mul]; rfl
  rw [hcoord_y]
  have hhc : Continuous (fun x => ((‖s (point x y)‖ ^ 2 : ℝ) : ℂ)) := by
    have hp : Continuous (fun x => point x y) :=
      continuous_iff_continuousAt.mpr fun x =>
        point_cont (X := id) (Y := fun _ => y) continuousAt_id continuousAt_const hy'
    exact Complex.continuous_ofReal.comp ((hs.comp hp).norm.pow 2)
  have hper (q : EisensteinDenominator N) (u : (ZMod q.val)ˣ) :=
    periodized_shift_integrable_integral (signedKernel s q.val u y)
      (signedKernel_integrable ha hs hb u hy') (shift q.val u)
  have hqu (q : EisensteinDenominator N) :
      IntegrableOn (fun x => ∑ u : (ZMod q.val)ˣ, signedSectionTerm s q.val u y x) (Ico (0 : ℝ) 1) :=
    integrable_finsetSum _ fun u _ => (hper q u).1
  have hcongr_x : (∫ x in Ico (0 : ℝ) 1, s (point x y) * conj (P (point x y))) =
      ∫ x in Ico (0 : ℝ) 1, (((‖s (point x y)‖ ^ 2 : ℝ) : ℂ) +
        ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ, signedSectionTerm s q.val u y x) :=
    setIntegral_congr_fun measurableSet_Ico fun x _ => signed_orbit_identity N ha ht hb x hy.1
  rw [hcongr_x,
    integral_add (hhc.integrableOn_Icc.mono_set Ico_subset_Icc_self) (integrable_finsetSum _ fun q _ => hqu q),
    integral_finsetSum _ fun q _ => hqu q, mul_add, integral_complex_ofReal, Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [signedSectionTerm]
  rw [integral_finsetSum _ fun u _ => (hper q u).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => by rw [(hper q u).2]

/-- Exact signed unfolding of `R15Spec.cost N ε F S c`. -/
theorem scs_cost_eq_signed (N : ℕ) [NeZero N] (ε : ℤ) {a b : ℝ} (ha : 0 < a)
    {F : ℝ → ℂ} (hF : Continuous F) {S : Finset ℕ} (h : ScaledSupport F S a b) (c : ℕ → ℂ) :
    ((R15Spec.cost N ε F S c : ℝ) : ℂ) =
      ((∫ z in cuspStrip, ‖R15Gram.packet ε F S c z‖ ^ 2 : ℝ) : ℂ) +
      ∑ q ∈ moduli N a, ∑ u : (ZMod q.val)ˣ,
        ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel (R15Gram.packet ε F S c) q.val u y x := by
  rw [cost_eq N ε ha h c]
  exact scs_gram_eq_signed N ha (packet_continuous ε hF S c) (packet_periodic ε F S c) (packet_supported ε h c)

/-! ### 2. Uniform small-`q` Cauchy-Schwarz + `inversion q` bound -/

private theorem periodic_interval_sum_le (K : ℕ) {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι]
    (m : ι → ZMod q) (hm : Function.Injective m)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_per : ∀ (k : ℤ) (x : ℝ), φ (x + (k : ℝ)) = φ x) :
    (∑ u : ι, ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), φ (x + ((m u).val : ℝ) / (q : ℝ))) ≤
      (2 * (K : ℝ) + 1) * ∫ x in Ico (0 : ℝ) 1, φ x := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let W (u : ι) : Set ℝ :=
    Icc (((m u).val : ℝ) / (q : ℝ) - (K : ℝ) / (q : ℝ)) (((m u).val : ℝ) / (q : ℝ) + (K : ℝ) / (q : ℝ))
  have hstep (u : ι) :
      (∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), φ (x + ((m u).val : ℝ) / (q : ℝ))) =
        ∫ t in Ico (0 : ℝ) 1, φ t * ∑' k : ℤ, (W u).indicator (fun _ => (1 : ℝ)) (t + (k : ℝ)) := by
    have hshift : (∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), φ (x + ((m u).val : ℝ) / (q : ℝ))) =
        ∫ x, (W u).indicator φ x := by
      rw [← integral_indicator measurableSet_Icc]
      have hch := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun x : ℝ => (W u).indicator φ x) (((m u).val : ℝ) / (q : ℝ))
      rw [← hch]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hmem : x + ((m u).val : ℝ) / (q : ℝ) ∈ W u ↔ x ∈ Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)) := by
        simp only [W, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      dsimp only
      by_cases hx : x ∈ Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))
      · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]
    rw [hshift]
    have hintW : Integrable ((W u).indicator φ) :=
      (hφ_cont.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    have hper := (periodized_real ((W u).indicator φ) hintW 0).2
    rw [← hper]
    refine setIntegral_congr_fun measurableSet_Ico fun t _ => ?_
    simp only [zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases hk : t + (k : ℝ) ∈ W u
    · rw [indicator_of_mem hk, indicator_of_mem hk, mul_one, hφ_per k t]
    · rw [indicator_of_notMem hk, indicator_of_notMem hk, mul_zero]
  simp_rw [hstep]
  have hint_u (u : ι) : IntegrableOn (fun t : ℝ => φ t * ∑' k : ℤ, (W u).indicator (fun _ => (1 : ℝ)) (t + (k : ℝ)))
      (Ico (0 : ℝ) 1) := by
    have hintW : Integrable ((W u).indicator φ) :=
      (hφ_cont.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    have h1 := (periodized_real ((W u).indicator φ) hintW 0).1
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ico
    simp only [zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases hk : t + (k : ℝ) ∈ W u
    · rw [indicator_of_mem hk, indicator_of_mem hk, mul_one, hφ_per k t]
    · rw [indicator_of_notMem hk, indicator_of_notMem hk, mul_zero]
  rw [← integral_finsetSum _ fun u _ => hint_u u, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum _ fun u _ => hint_u u)
    ((hφ_cont.const_mul (2 * (K : ℝ) + 1)).integrableOn_Icc.mono_set Ico_subset_Icc_self) measurableSet_Ico fun t _ => ?_
  rw [← Finset.mul_sum, mul_comm (2 * (K : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (hφ_nn t)
  set A : ℤ := ⌈-(K : ℝ) - (q : ℝ) * t⌉
  set B : ℤ := ⌊(K : ℝ) - (q : ℝ) * t⌋
  let n_of (u : ι) (k : ℤ) : ℤ := (q : ℤ) * k - ((m u).val : ℤ)
  have hmem_iff (u : ι) (k : ℤ) : t + (k : ℝ) ∈ W u → n_of u k ∈ Finset.Icc A B := fun h => by
    have h1 : (q : ℝ) * (((m u).val : ℝ) / (q : ℝ) - (K : ℝ) / (q : ℝ)) ≤ (q : ℝ) * (t + (k : ℝ)) :=
      mul_le_mul_of_nonneg_left h.1 hq_pos.le
    have h2 : (q : ℝ) * (t + (k : ℝ)) ≤ (q : ℝ) * (((m u).val : ℝ) / (q : ℝ) + (K : ℝ) / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left h.2 hq_pos.le
    have hlo : -(K : ℝ) - (q : ℝ) * t ≤ (n_of u k : ℝ) := by
      dsimp only [n_of]; push_cast
      have hq' : (q : ℝ) * (((m u).val : ℝ) / (q : ℝ) - (K : ℝ) / (q : ℝ)) = ((m u).val : ℝ) - (K : ℝ) := by
        field_simp [hq_pos.ne']
      linarith
    have hhi : (n_of u k : ℝ) ≤ (K : ℝ) - (q : ℝ) * t := by
      dsimp only [n_of]; push_cast
      have hq' : (q : ℝ) * (((m u).val : ℝ) / (q : ℝ) + (K : ℝ) / (q : ℝ)) = ((m u).val : ℝ) + (K : ℝ) := by
        field_simp [hq_pos.ne']
      linarith
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩
  let Kset : Finset ℤ := Finset.Icc (-(|A| + |B| + (q : ℤ) + 2)) (|A| + |B| + (q : ℤ) + 2)
  have hKmem (u : ι) (k : ℤ) (hk : t + (k : ℝ) ∈ W u) : k ∈ Kset := by
    have hn := Finset.mem_Icc.mp (hmem_iff u k hk)
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast NeZero.pos q
    have hmv0 : (0 : ℤ) ≤ ((m u).val : ℤ) := Nat.cast_nonneg _
    have hmvq : ((m u).val : ℤ) < (q : ℤ) := by exact_mod_cast ZMod.val_lt (m u)
    have hlo_qk : A ≤ (q : ℤ) * k := by dsimp only [n_of] at hn; linarith
    have hhi_qk : (q : ℤ) * k ≤ B + (q : ℤ) := by dsimp only [n_of] at hn; linarith
    have habs_qk : |(q : ℤ) * k| ≤ |A| + |B| + (q : ℤ) := by
      rw [abs_le]
      constructor
      · have := neg_abs_le A; linarith [abs_nonneg B, hq1]
      · have := le_abs_self B; linarith [abs_nonneg A, hq1]
    have habs_k : |k| ≤ |A| + |B| + (q : ℤ) := by
      calc |k| = 1 * |k| := (one_mul _).symm
        _ ≤ |(q : ℤ)| * |k| := mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (by omega)]; exact hq1) (abs_nonneg k)
        _ = |(q : ℤ) * k| := (abs_mul _ _).symm
        _ ≤ |A| + |B| + (q : ℤ) := habs_qk
    rw [Finset.mem_Icc]
    have := abs_le.mp habs_k
    constructor <;> linarith
  have htsum_eq (u : ι) : (∑' k : ℤ, (W u).indicator (fun _ => (1 : ℝ)) (t + (k : ℝ))) =
      ∑ k ∈ Kset, (W u).indicator (fun _ => (1 : ℝ)) (t + (k : ℝ)) :=
    tsum_eq_sum fun k hk => indicator_of_notMem (fun h => hk (hKmem u k h)) _
  simp_rw [htsum_eq]
  rw [← Finset.sum_product']
  set S_hit := (Finset.univ ×ˢ Kset).filter (fun p : ι × ℤ => t + (p.2 : ℝ) ∈ W p.1)
  have hsum_card : (∑ p ∈ Finset.univ ×ˢ Kset, (W p.1).indicator (fun _ => (1 : ℝ)) (t + (p.2 : ℝ))) =
      (S_hit.card : ℝ) := by
    have hite : ∀ p : ι × ℤ, (W p.1).indicator (fun _ => (1 : ℝ)) (t + (p.2 : ℝ)) =
        if t + (p.2 : ℝ) ∈ W p.1 then (1 : ℝ) else 0 := fun p => by
      by_cases hp : t + (p.2 : ℝ) ∈ W p.1 <;> simp [Set.indicator, hp]
    simp_rw [hite, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_card]
  have hinj : Set.InjOn (fun p : ι × ℤ => n_of p.1 p.2) (S_hit : Set (ι × ℤ)) := by
    intro p _ p' _ heq
    dsimp only [n_of] at heq
    have hmod : -((m p.1).val : ZMod q) = -((m p'.1).val : ZMod q) := by
      have hc := congrArg (Int.cast : ℤ → ZMod q) heq
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_sub] at hc
      exact hc
    have hmu : m p.1 = m p'.1 := by
      have h1 := neg_inj.mp hmod
      simpa only [ZMod.natCast_zmod_val] using h1
    have hu_eq : p.1 = p'.1 := hm hmu
    have hk_eq : p.2 = p'.2 := by
      have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
      have hmul : (q : ℤ) * p.2 = (q : ℤ) * p'.2 := by rw [hu_eq] at heq; linarith
      exact mul_left_cancel₀ hq_ne hmul
    exact Prod.ext hu_eq hk_eq
  have himg : S_hit.image (fun p : ι × ℤ => n_of p.1 p.2) ⊆ Finset.Icc A B := fun n hn => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact hmem_iff p.1 p.2 (Finset.mem_filter.mp hp).2
  have hcard_le : S_hit.card ≤ (Finset.Icc A B).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
  have hAB_card : (Finset.Icc A B).card ≤ 2 * K + 1 := by
    rw [Int.card_Icc]
    have hA_ge : -(K : ℝ) - (q : ℝ) * t ≤ (A : ℝ) := Int.le_ceil _
    have hB_le : (B : ℝ) ≤ (K : ℝ) - (q : ℝ) * t := Int.floor_le _
    have hdiff : ((B - A : ℤ) : ℝ) ≤ ((2 * (K : ℤ) : ℤ) : ℝ) := by push_cast; linarith only [hA_ge, hB_le]
    have hdiffZ : B - A ≤ 2 * (K : ℤ) := by exact_mod_cast hdiff
    omega
  exact_mod_cast hcard_le.trans hAB_card

set_option maxHeartbeats 800000 in
private theorem scs_small_q_amgm (K : ℕ) {a b : ℝ} (ha : 0 < a) (hba : b ≤ (K : ℝ) ^ 2 * a)
    {s : ℍ → ℂ} (hs : Continuous s) (hb : Supported s a b) (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) :
    let Bq : Set ℍ := box (Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))) (Icc a b)
    (∫ y in Icc a b, (y ^ 2)⁻¹ * ∫ x, kernel s q u y x) ≤
      (1 / 2 : ℝ) * (∫ z in Bq, ‖s (point (z.re - shift q u) z.im)‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ z in Bq, ‖s (point (shift q u⁻¹ - z.re) z.im)‖ ^ 2) := by
  intro Bq
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hBq_comp : IsCompact Bq := box_compact isCompact_Icc isCompact_Icc (fun _ hy => ha.trans_le hy.1)
  have hBq_meas : MeasurableSet Bq := box_meas measurableSet_Icc measurableSet_Icc
  let fL (z : ℍ) : ℝ := Bq.indicator (fun w => ‖s (point (w.re - shift q u) w.im)‖ ^ 2) z
  let fR (z : ℍ) : ℝ := Bq.indicator (fun w => ‖s (point (shift q u⁻¹ - w.re) w.im)‖ ^ 2) z
  have hfL_int : Integrable fL := by
    have hc : Continuous (fun w : ℍ => ‖s (point (w.re - shift q u) w.im)‖ ^ 2) :=
      (hs.comp (continuous_iff_continuousAt.mpr fun w =>
        point_cont (X := fun r : ℍ => r.re - shift q u) (Y := UpperHalfPlane.im)
          (UpperHalfPlane.continuous_re.continuousAt.sub continuousAt_const)
          UpperHalfPlane.continuous_im.continuousAt w.im_pos)).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact hBq_comp).integrable_indicator hBq_meas
  have hfR_int : Integrable fR := by
    have hc : Continuous (fun w : ℍ => ‖s (point (shift q u⁻¹ - w.re) w.im)‖ ^ 2) :=
      (hs.comp (continuous_iff_continuousAt.mpr fun w =>
        point_cont (X := fun r : ℍ => shift q u⁻¹ - r.re) (Y := UpperHalfPlane.im)
          (continuousAt_const.sub UpperHalfPlane.continuous_re.continuousAt)
          UpperHalfPlane.continuous_im.continuousAt w.im_pos)).norm.pow 2
    exact (hc.continuousOn.integrableOn_compact hBq_comp).integrable_indicator hBq_meas
  have hfR_inv_int : Integrable (fun z : ℍ => fR (inversion q • z)) :=
    ((measurePreserving_smul (inversion q) volume).integrable_comp_emb
      (measurableEmbedding_const_smul _)).mpr hfR_int
  have hfR_inv_eq : (∫ z, fR (inversion q • z)) = ∫ z, fR z :=
    (measurePreserving_smul (inversion q) volume).integral_comp (measurableEmbedding_const_smul _) fR
  let H : ℍ → ℝ := fun z => (1 / 2 : ℝ) * fL z + (1 / 2 : ℝ) * fR (inversion q • z)
  have hH_int : Integrable H := (hfL_int.const_mul _).add (hfR_inv_int.const_mul _)
  have hH_intOn : IntegrableOn H (box univ (Icc a b)) := hH_int.integrableOn
  have hH_box := integrate_box MeasurableSet.univ measurableSet_Icc (fun _ hy => ha.trans_le hy.1) H hH_intOn
  have hH_nn : ∀ z, 0 ≤ H z := fun z => by
    exact add_nonneg (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => sq_nonneg _) _))
      (mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => sq_nonneg _) _))
  have hH_le : (∫ z in box univ (Icc a b), H z) ≤
      (1 / 2 : ℝ) * (∫ z in Bq, ‖s (point (z.re - shift q u) z.im)‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ z in Bq, ‖s (point (shift q u⁻¹ - z.re) z.im)‖ ^ 2) := by
    refine (setIntegral_le_integral hH_int (Eventually.of_forall hH_nn)).trans_eq ?_
    dsimp only [H]
    rw [integral_add (hfL_int.const_mul _) (hfR_inv_int.const_mul _),
      integral_const_mul, integral_const_mul, hfR_inv_eq,
      integral_indicator hBq_meas, integral_indicator hBq_meas]
  refine le_trans ?_ (hH_box.2.symm.trans_le hH_le)
  refine setIntegral_mono_on (orbital_integrable ha hs hb u) hH_box.1 measurableSet_Icc fun y hy => ?_
  have hy' := ha.trans_le hy.1
  rw [setIntegral_univ]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg y))
  have hH_x_int : Integrable (fun x : ℝ => H (point x y)) := by
    have h1 : Integrable (fun x : ℝ => fL (point x y)) := by
      have hcont : ContinuousOn (fun x : ℝ => ‖s (point (x - shift q u) y)‖ ^ 2)
          (Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))) :=
        ((hs.comp (continuous_iff_continuousAt.mpr fun x =>
          point_cont (X := fun r => r - shift q u) (Y := fun _ => y) (by fun_prop) continuousAt_const hy')).norm.pow 2).continuousOn
      refine (hcont.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc |>.congr
        (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))
      · have hmem : point x y ∈ Bq := ⟨by rwa [point_re x hy'], by rwa [point_im x hy']⟩
        rw [indicator_of_mem hx, show fL (point x y) = _ from indicator_of_mem hmem _, point_re x hy', point_im x hy']
      · have hnmem : point x y ∉ Bq := fun h => hx (by have := h.1; rwa [point_re x hy'] at this)
        rw [indicator_of_notMem hx, show fL (point x y) = 0 from indicator_of_notMem hnmem _]
    have h2 : Integrable (fun x : ℝ => fR (inversion q • point x y)) := by
      obtain ⟨C, hC⟩ := hBq_comp.exists_bound_of_continuousOn
        ((hs.comp (continuous_iff_continuousAt.mpr fun w : ℍ =>
          point_cont (X := fun r : ℍ => shift q u⁻¹ - r.re) (Y := UpperHalfPlane.im)
            (continuousAt_const.sub UpperHalfPlane.continuous_re.continuousAt)
            UpperHalfPlane.continuous_im.continuousAt w.im_pos)).norm.pow 2).continuousOn
      have hdom : Integrable (fun x : ℝ => max C 0 * (window q a b 0 ((K : ℝ) / (q : ℝ)) y).indicator (fun _ => (1 : ℝ)) x) :=
        (window_integrable q ha b 0 ((K : ℝ) / (q : ℝ)) hy').const_mul _
      have hmeas : Measurable (fun x : ℝ => fR (inversion q • point x y)) := by
        have hp : Continuous (fun x : ℝ => inversion q • point x y) :=
          (continuous_iff_continuousAt.mpr fun x =>
            point_cont (X := id) (Y := fun _ => y) continuousAt_id continuousAt_const hy').const_smul (inversion q)
        have hfm : Measurable fR := Measurable.indicator
          ((hs.measurable.comp (measurable_upperFromCoordinates.comp
            ((measurable_const.sub UpperHalfPlane.continuous_re.measurable).prodMk
              UpperHalfPlane.continuous_im.measurable))).norm.pow_const 2) hBq_meas
        exact hfm.comp hp.measurable
      refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      by_cases hmem : inversion q • point x y ∈ Bq
      · have hw : x ∈ window q a b 0 ((K : ℝ) / (q : ℝ)) y := by
          have hv := inversion_value q x hy'
          refine ⟨by rw [← hv.2]; exact hmem.2, ?_⟩
          rw [sub_zero, abs_le, ← hv.1]; exact hmem.1
        dsimp only [fR]
        rw [indicator_of_mem hw, mul_one, Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _),
          indicator_of_mem hmem]
        have hbd := hC (inversion q • point x y) hmem
        dsimp only [Pi.pow_apply, Function.comp_apply] at hbd
        rw [Real.norm_of_nonneg (sq_nonneg _)] at hbd
        exact hbd.trans (le_max_left C 0)
      · rw [show fR (inversion q • point x y) = 0 from indicator_of_notMem hmem _, norm_zero]
        exact mul_nonneg (le_max_right C 0) (indicator_nonneg (fun _ _ => zero_le_one) _)
    exact (h1.const_mul _).add (h2.const_mul _)
  refine integral_mono (kernel_integrable ha hs hb u hy') hH_x_int fun x => ?_
  by_cases hkz : kernel s q u y x = 0
  · rw [hkz]; exact hH_nn _
  · set D := (q : ℝ) ^ 2 * (x ^ 2 + y ^ 2)
    have hD_pos : 0 < D := by positivity
    have hyD : y / D ∈ Icc a b := by
      by_contra hnot
      have hs0 : s (point (shift q u⁻¹ - x / D) (y / D)) = 0 := hb _ (by rwa [point_im _ (div_pos hy' hD_pos)])
      exact hkz (by unfold kernel; dsimp only; rw [hs0, norm_zero, mul_zero])
    have hx_bd : |x| ≤ (K : ℝ) / (q : ℝ) := by
      have h1 : a * D ≤ y := (le_div_iff₀ hD_pos).mp hyD.1
      have h2 : (q : ℝ) ^ 2 * x ^ 2 ≤ (K : ℝ) ^ 2 := by
        have hax : a * ((q : ℝ) ^ 2 * x ^ 2) ≤ (K : ℝ) ^ 2 * a :=
          (mul_le_mul_of_nonneg_left (by dsimp only [D]; nlinarith [sq_nonneg y]) ha.le).trans (h1.trans (hy.2.trans hba))
        nlinarith only [hax, ha]
      have h3 : ((q : ℝ) * |x|) ^ 2 ≤ (K : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; linarith only [h2]
      have h4 : (q : ℝ) * |x| ≤ (K : ℝ) := by nlinarith [mul_nonneg hq_pos.le (abs_nonneg x), Nat.cast_nonneg (α := ℝ) K]
      exact (le_div_iff₀' hq_pos).mpr h4
    have hxD_bd : |x / D| ≤ (K : ℝ) / (q : ℝ) := by
      have hq2 : (q : ℝ) ^ 2 * (x / D) ^ 2 ≤ (K : ℝ) ^ 2 := by
        have h1' : (q : ℝ) ^ 2 * (x / D) ^ 2 ≤ 1 / D := by
          have hle : (q : ℝ) ^ 2 * x ^ 2 ≤ D := by dsimp only [D]; nlinarith [sq_nonneg y]
          rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hD_pos 2) hD_pos]
          nlinarith
        have h2' : 1 / D ≤ (K : ℝ) ^ 2 := by
          have hyD_le : y / D ≤ (K : ℝ) ^ 2 * a := hyD.2.trans hba
          have : a / D ≤ (K : ℝ) ^ 2 * a := (div_le_div_of_nonneg_right hy.1 hD_pos.le).trans hyD_le
          rw [div_le_iff₀ hD_pos] at this ⊢; nlinarith only [this, ha]
        linarith only [h1', h2']
      have h3 : ((q : ℝ) * |x / D|) ^ 2 ≤ (K : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; linarith only [hq2]
      have h4 : (q : ℝ) * |x / D| ≤ (K : ℝ) := by nlinarith [mul_nonneg hq_pos.le (abs_nonneg (x / D)), Nat.cast_nonneg (α := ℝ) K]
      exact (le_div_iff₀' hq_pos).mpr h4
    have hmem1 : point x y ∈ Bq := ⟨by rw [point_re x hy']; exact abs_le.mp hx_bd, by rw [point_im x hy']; exact hy⟩
    have hmem2 : inversion q • point x y ∈ Bq := by
      have hv := inversion_value q x hy'
      exact ⟨by rw [hv.1]; exact abs_le.mp hxD_bd, by rw [hv.2]; exact hyD⟩
    dsimp only [H, fL, fR]
    rw [indicator_of_mem hmem1, indicator_of_mem hmem2, point_re x hy', point_im x hy',
      (inversion_value q x hy').1, (inversion_value q x hy').2]
    unfold kernel; dsimp only
    nlinarith [sq_nonneg (‖s (point (x - shift q u) y)‖ - ‖s (point (shift q u⁻¹ - x / D) (y / D))‖)]

set_option maxHeartbeats 800000 in
private theorem scs_small_q_fold_L (K : ℕ) {a b : ℝ} (ha : 0 < a)
    {s : ℍ → ℂ} (hs : Continuous s) (ht : IsPeriodic s) (hb : Supported s a b) (q : ℕ) [NeZero q] :
    let Bq : Set ℍ := box (Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))) (Icc a b)
    (∑ u : (ZMod q)ˣ, ∫ z in Bq, ‖s (point (z.re - shift q u) z.im)‖ ^ 2) ≤
      (2 * (K : ℝ) + 1) * ∫ z in cuspStrip, ‖s z‖ ^ 2 := by
  intro Bq
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hBq_comp : IsCompact Bq := box_compact isCompact_Icc isCompact_Icc (fun _ hy => ha.trans_le hy.1)
  obtain ⟨hdiag_int, hdiag_eq⟩ := strip_diagonal ha hs hb
  rw [hdiag_eq, ← integral_const_mul]
  have hint_fn (u : (ZMod q)ˣ) : IntegrableOn (fun w : ℍ => ‖s (point (w.re - shift q u) w.im)‖ ^ 2) Bq :=
    ((hs.comp (continuous_iff_continuousAt.mpr fun w =>
      point_cont (X := fun r : ℍ => r.re - shift q u) (Y := UpperHalfPlane.im)
        (UpperHalfPlane.continuous_re.continuousAt.sub continuousAt_const)
        UpperHalfPlane.continuous_im.continuousAt w.im_pos)).norm.pow 2).continuousOn.integrableOn_compact hBq_comp
  have hbox_u (u : (ZMod q)ˣ) := integrate_box measurableSet_Icc measurableSet_Icc
    (fun _ hy => ha.trans_le hy.1) (fun w => ‖s (point (w.re - shift q u) w.im)‖ ^ 2) (hint_fn u)
  have heq_u (u : (ZMod q)ˣ) : (∫ z in Bq, ‖s (point (z.re - shift q u) z.im)‖ ^ 2) =
      ∫ y in Icc a b, (y ^ 2)⁻¹ * ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), ‖s (point (x - shift q u) y)‖ ^ 2 := by
    rw [(hbox_u u).2]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    congr 1; refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [point_re x (ha.trans_le hy.1), point_im x (ha.trans_le hy.1)]
  have hint_u (u : (ZMod q)ˣ) : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹ *
      ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), ‖s (point (x - shift q u) y)‖ ^ 2) (Icc a b) := by
    refine (hbox_u u).1.congr_fun (fun y hy => ?_) measurableSet_Icc
    dsimp only; congr 1; refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    rw [point_re x (ha.trans_le hy.1), point_im x (ha.trans_le hy.1)]
  simp_rw [heq_u]
  rw [← integral_finsetSum _ fun u _ => hint_u u]
  refine setIntegral_mono_on (integrable_finsetSum _ fun u _ => hint_u u) (hdiag_int.const_mul (2 * (K : ℝ) + 1))
    measurableSet_Icc fun y hy => ?_
  have hy' := ha.trans_le hy.1
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (2 * (K : ℝ) + 1), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg y))
  have hcongr_u (u : (ZMod q)ˣ) :
      (∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), ‖s (point (x - shift q u) y)‖ ^ 2) =
      ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), ‖s (point (x + (((-(u : ZMod q)).val : ℝ) / (q : ℝ))) y)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    have hmod : ((-(u : ZMod q)).val : ℤ) + ((u : ZMod q).val : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      have h0 : (((-(u : ZMod q)).val + (u : ZMod q).val : ℕ) : ZMod q) = 0 := by push_cast; simp
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mp h0
    obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp hmod
    have hdiff : x + (((-(u : ZMod q)).val : ℝ) / (q : ℝ)) = (x - shift q u) + (k : ℝ) := by
      unfold shift
      have hkR : (((-(u : ZMod q)).val : ℝ) + ((u : ZMod q).val : ℝ)) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      field_simp [hq_pos.ne']; linarith
    rw [hdiff, isPeriodic_point_add ht (x - shift q u) hy' k]
  simp_rw [hcongr_u]
  have hφ_cont : Continuous (fun x : ℝ => ‖s (point x y)‖ ^ 2) :=
    ((hs.comp (continuous_iff_continuousAt.mpr fun x =>
      point_cont (X := id) (Y := fun _ => y) continuousAt_id continuousAt_const hy')).norm).pow 2
  exact periodic_interval_sum_le K (fun u : (ZMod q)ˣ => -(u : ZMod q))
    (fun u v h => Units.ext (neg_inj.mp h)) hφ_cont (fun _ => sq_nonneg _)
    (fun k x => by rw [isPeriodic_point_add ht x hy' k])

set_option maxHeartbeats 800000 in
private theorem scs_small_q_fold_R (K : ℕ) {a b : ℝ} (ha : 0 < a)
    {s : ℍ → ℂ} (hs : Continuous s) (ht : IsPeriodic s) (hb : Supported s a b) (q : ℕ) [NeZero q] :
    let Bq : Set ℍ := box (Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))) (Icc a b)
    (∑ u : (ZMod q)ˣ, ∫ z in Bq, ‖s (point (shift q u⁻¹ - z.re) z.im)‖ ^ 2) ≤
      (2 * (K : ℝ) + 1) * ∫ z in cuspStrip, ‖s z‖ ^ 2 := by
  intro Bq
  have hBq_comp : IsCompact Bq := box_compact isCompact_Icc isCompact_Icc (fun _ hy => ha.trans_le hy.1)
  obtain ⟨hdiag_int, hdiag_eq⟩ := strip_diagonal ha hs hb
  rw [hdiag_eq, ← integral_const_mul]
  have hint_fn (u : (ZMod q)ˣ) : IntegrableOn (fun w : ℍ => ‖s (point (shift q u⁻¹ - w.re) w.im)‖ ^ 2) Bq :=
    ((hs.comp (continuous_iff_continuousAt.mpr fun w =>
      point_cont (X := fun r : ℍ => shift q u⁻¹ - r.re) (Y := UpperHalfPlane.im)
        (continuousAt_const.sub UpperHalfPlane.continuous_re.continuousAt)
        UpperHalfPlane.continuous_im.continuousAt w.im_pos)).norm.pow 2).continuousOn.integrableOn_compact hBq_comp
  have hbox_u (u : (ZMod q)ˣ) := integrate_box measurableSet_Icc measurableSet_Icc
    (fun _ hy => ha.trans_le hy.1) (fun w => ‖s (point (shift q u⁻¹ - w.re) w.im)‖ ^ 2) (hint_fn u)
  have hinner_eq (u : (ZMod q)ˣ) (y : ℝ) (hy' : 0 < y) :
      (∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), ‖s (point (shift q u⁻¹ - (point x y).re) (point x y).im)‖ ^ 2) =
      ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)),
        ‖s (point (x + (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) y)‖ ^ 2 := by
    have hcongr : (∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)),
          ‖s (point (shift q u⁻¹ - (point x y).re) (point x y).im)‖ ^ 2) =
        ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)), ‖s (point (shift q u⁻¹ - x) y)‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc fun x _ => by rw [point_re x hy', point_im x hy']
    rw [hcongr, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun x : ℝ => (Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))).indicator (fun t => ‖s (point (shift q u⁻¹ - t) y)‖ ^ 2) x)
      volume
    rw [← hneg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hmem : -x ∈ Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)) ↔
        x ∈ Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)) := by
      simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    dsimp only
    by_cases hx : x ∈ Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))
    · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]; unfold shift; rw [sub_neg_eq_add, add_comm]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]
  have heq_u (u : (ZMod q)ˣ) : (∫ z in Bq, ‖s (point (shift q u⁻¹ - z.re) z.im)‖ ^ 2) =
      ∫ y in Icc a b, (y ^ 2)⁻¹ * ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)),
        ‖s (point (x + (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) y)‖ ^ 2 := by
    rw [(hbox_u u).2]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [hinner_eq u y (ha.trans_le hy.1)]
  have hint_u (u : (ZMod q)ˣ) : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹ *
      ∫ x in Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ)),
        ‖s (point (x + (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ) / (q : ℝ)) y)‖ ^ 2) (Icc a b) :=
    (hbox_u u).1.congr_fun (fun y hy => by dsimp only; rw [hinner_eq u y (ha.trans_le hy.1)]) measurableSet_Icc
  simp_rw [heq_u]
  rw [← integral_finsetSum _ fun u _ => hint_u u]
  refine setIntegral_mono_on (integrable_finsetSum _ fun u _ => hint_u u) (hdiag_int.const_mul (2 * (K : ℝ) + 1))
    measurableSet_Icc fun y hy => ?_
  have hy' := ha.trans_le hy.1
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (2 * (K : ℝ) + 1), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg y))
  have hφ_cont : Continuous (fun x : ℝ => ‖s (point x y)‖ ^ 2) :=
    ((hs.comp (continuous_iff_continuousAt.mpr fun x =>
      point_cont (X := id) (Y := fun _ => y) continuousAt_id continuousAt_const hy')).norm).pow 2
  exact periodic_interval_sum_le K (fun u : (ZMod q)ˣ => ((u⁻¹ : (ZMod q)ˣ) : ZMod q))
    (fun u v h => inv_injective (Units.ext h)) hφ_cont (fun _ => sq_nonneg _)
    (fun k x => by rw [isPeriodic_point_add ht x hy' k])

/-- Uniform small-`q` off-diagonal bound: for every `K : ℕ`, `q ≥ 1`, and `b ≤ K^2 * a`,
the `q`-th block has norm `≤ (2 * K + 1) * ∫ z in cuspStrip, ‖s z‖^2` (ZERO `q`-loss!). -/
theorem scs_small_q_bound (K : ℕ) {a b : ℝ} (ha : 0 < a) (hba : b ≤ (K : ℝ) ^ 2 * a)
    {s : ℍ → ℂ} (hs : Continuous s) (ht : IsPeriodic s) (hb : Supported s a b)
    (q : ℕ) [NeZero q] :
    ‖∑ u : (ZMod q)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel s q u y x‖ ≤
      (2 * (K : ℝ) + 1) * ∫ z in cuspStrip, ‖s z‖ ^ 2 := by
  have htri : ‖∑ u : (ZMod q)ˣ, ∫ y in Icc a b, (((y ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x, signedKernel s q u y x‖ ≤
      ∑ u : (ZMod q)ˣ, ∫ y in Icc a b, (y ^ 2)⁻¹ * ∫ x, kernel s q u y x := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (signedOrbital_integrable ha hs hb u).norm (orbital_integrable ha hs hb u)
      measurableSet_Icc fun y _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg y))]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun x => norm_signedKernel s q u y x))) (by positivity)
  refine htri.trans ?_
  let Bq : Set ℍ := box (Icc (-((K : ℝ) / (q : ℝ))) ((K : ℝ) / (q : ℝ))) (Icc a b)
  have hL := scs_small_q_fold_L K ha hs ht hb q
  have hR := scs_small_q_fold_R K ha hs ht hb q
  calc (∑ u : (ZMod q)ˣ, ∫ y in Icc a b, (y ^ 2)⁻¹ * ∫ x, kernel s q u y x)
      ≤ ∑ u : (ZMod q)ˣ, ((1 / 2 : ℝ) * (∫ z in Bq, ‖s (point (z.re - shift q u) z.im)‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ z in Bq, ‖s (point (shift q u⁻¹ - z.re) z.im)‖ ^ 2)) :=
        Finset.sum_le_sum fun u _ => scs_small_q_amgm K ha hba hs hb q u
    _ = (1 / 2 : ℝ) * (∑ u : (ZMod q)ˣ, ∫ z in Bq, ‖s (point (z.re - shift q u) z.im)‖ ^ 2) +
        (1 / 2 : ℝ) * (∑ u : (ZMod q)ˣ, ∫ z in Bq, ‖s (point (shift q u⁻¹ - z.re) z.im)‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * ((2 * (K : ℝ) + 1) * ∫ z in cuspStrip, ‖s z‖ ^ 2) +
        (1 / 2 : ℝ) * ((2 * (K : ℝ) + 1) * ∫ z in cuspStrip, ‖s z‖ ^ 2) := by linarith only [hL, hR]
    _ = (2 * (K : ℝ) + 1) * ∫ z in cuspStrip, ‖s z‖ ^ 2 := by ring

end Bfi47Scs
