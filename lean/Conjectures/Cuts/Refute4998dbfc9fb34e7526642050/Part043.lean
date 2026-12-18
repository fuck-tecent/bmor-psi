import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part042

open IntermediateField
open Matrix
open MvPolynomial

namespace Port322
section Source518
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]
section
variable {K : Type} [Field K] [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def diffMatrix (D : I → Derivation ℚ K K) (y : I → K) : Matrix I I K :=
  Matrix.of fun i j => D i (y j)
variable {D : I → Derivation ℚ K K} {x y : I → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma det_diffMatrix (h : jac D y ≠ 0) :
    (diffMatrix D y).det = (∏ i, y i) * jac D y := by
  rw [jac, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact (mul_div_cancel₀ _ (ne_zero_of_jac h j)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma det_diffMatrix_ne (h : jac D y ≠ 0) : (diffMatrix D y).det ≠ 0 := by
  rw [det_diffMatrix h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne_zero_of_jac h i) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent ℤ y := by
  suffices hy : AlgebraicIndependent ℚ y from hy.restrictScalars (Int.cast_injective)
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  have he : L ∘ ((KaehlerDifferential.D ℚ K) ∘ y) = (diffMatrix D y).col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diffMatrix_ne h)
omit [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma chain_rule (δ : Derivation ℚ K K) (x : I → K) (p : MvPolynomial I ℤ) :
    δ (aeval x p) = ∑ j, aeval x (pderiv j p) * δ (x j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp,
      (add_mul), mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]
variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ}
omit [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma chain_step (δ : Derivation ℚ K K) (z : K) (P : MvPolynomial I ℤ)
    (he : aeval x P = aeval x Z * z) :
    (∑ k, aeval x (Z * pderiv k P - P * pderiv k Z) * δ (x k)) =
      (aeval x Z)^2 * δ z := by
  simp only [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← chain_rule]
  rw [he, δ.leibniz, smul_eq_mul, smul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma eval_clearedJac (hx : jac D x ≠ 0) (hy : jac D y ≠ 0)
    (h : ∀ i, aeval x (N i) = aeval x Z * y i) :
    aeval x (Jacobian.clearedJacobian Z N) =
      ((aeval x Z ^ 2) ^ Fintype.card I / (diffMatrix D x).det) * jac D y * ∏ i, y i := by
  let J := (aeval x).mapMatrix (Matrix.of fun i j =>
    Z * pderiv j (N i) - N i * pderiv j Z)
  have he : J * (diffMatrix D x).transpose =
      (aeval x Z ^ 2) • (diffMatrix D y).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    exact chain_step (D j) _ _ (h i)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_transpose,
    det_diffMatrix hy] at he'
  rw [Jacobian.clearedJacobian, AlgHom.map_det, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (det_diffMatrix_ne hx)]
  exact he'.trans (by ring)
end
namespace Menu
variable {A S : Type} {μ : Scale S} (M : Menu μ I A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def x : I → μ.K := fun i => μ.q (M.y M.base i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def specialize (P : MvPolynomial I ℤ) (s : S) : ℚ := aeval (M.values s M.base) P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma q_specialize (P : MvPolynomial I ℤ) :
    letI := @Scale.scaleField
    letI := @Scale.scaleCharZero
    μ.q (M.specialize P) = aeval M.x P := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  have he : M.specialize P = aeval (M.y M.base) P := funext fun s =>
    (comp_aeval_apply _ ((Pi.evalRingHom (fun _ => ℚ) s).toIntAlgHom) P).symm
  rw [he]
  exact comp_aeval_apply _ μ.q.toIntAlgHom P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma specializes_ne {P : MvPolynomial I ℤ} (h : P ≠ 0) :
    ∀ᶠ s in μ.l, M.specialize P s ≠ 0 := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  have hi : AlgebraicIndependent ℤ M.x := independent (M.jac_ne M.base)
  apply Scale.q_ne_zero.mp
  rw [M.q_specialize, ← map_zero (aeval (R := ℤ) M.x)]
  exact fun he => h (hi he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cast_eval {t : I → ℤ} {s : S} (h : ∀ i, (t i : ℚ) = M.y M.base i s)
    (P : MvPolynomial I ℤ) : (eval t P : ℚ) = M.specialize P s := by
  have he : (fun i => (t i : ℚ)) = M.values s M.base := funext h
  rw [← aeval_eq_eval, specialize, ← he]
  exact comp_aeval_apply _ (algebraMap ℤ ℚ).toIntAlgHom P
open OAI.NumberTheory.Transcendence.Exponential.Displacement (clear_of_rat_adjoin)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma presentation [Fintype A] :
    ∃ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (r : S → ℚ),
      Z ≠ 0 ∧ (∀ a i, N a i ≠ 0) ∧ (∀ a, Jacobian.clearedJacobian Z (N a) ≠ 0) ∧
      ∀ᶠ s in μ.l,
        (∀ a i, M.specialize (N a i) s = M.specialize Z s * M.y a i s) ∧
        (∀ a, M.specialize (Jacobian.clearedJacobian Z (N a)) s =
          r s * M.j a s * ∏ i, M.y a i s) := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  obtain ⟨Z, hZ, N', he⟩ := clear_of_rat_adjoin
    (x := M.x) (z := fun p : A × I => μ.q (M.y p.1 p.2))
    (fun p => M.generates p.1 p.2)
  let N a i := N' (a, i)
  have hN (a i) :
      aeval M.x (N a i) = aeval M.x Z * μ.q (M.y a i) := (he (a, i)).symm
  have hx : jac M.D M.x ≠ 0 := M.jac_ne M.base
  obtain ⟨r, hr⟩ := μ.q_surjective
    ((aeval M.x Z ^ 2) ^ Fintype.card I / (diffMatrix M.D M.x).det)
  have hr0 : μ.q r ≠ 0 := by
    rw [hr]
    exact div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hZ)) (det_diffMatrix_ne hx)
  have hdet (a) :
      aeval M.x (Jacobian.clearedJacobian Z (N a)) = μ.q r * μ.q (M.j a) * ∏ i, μ.q (M.y a i) := by
    rw [hr, M.jacobian]
    exact eval_clearedJac hx (M.jac_ne a) (hN a)
  have nz {P : MvPolynomial I ℤ} (h : aeval M.x P ≠ 0) : P ≠ 0 := by
    rintro rfl
    exact h (map_zero _)
  refine ⟨Z, N, r, nz hZ, fun a i => nz ?_, fun a => nz ?_, eventually_and.mpr ⟨?_, ?_⟩⟩
  · rw [hN]
    exact mul_ne_zero hZ (M.y_ne a i)
  · rw [hdet]
    exact mul_ne_zero (mul_ne_zero hr0 (M.j_ne a))
      (Finset.prod_ne_zero_iff.mpr fun i _ => M.y_ne a i)
  · refine eventually_all.mpr fun a => eventually_all.mpr fun i =>
      (Scale.q_eq (y := M.specialize Z * M.y a i)).mp ?_
    rw [map_mul, M.q_specialize, M.q_specialize, hN]
  · refine eventually_all.mpr fun a => ?_
    have h : μ.q (M.specialize (Jacobian.clearedJacobian Z (N a))) = μ.q (r * M.j a * ∏ i, M.y a i) := by
      rw [map_mul, map_mul, map_prod, M.q_specialize, hdet]
    simpa only [Pi.mul_apply, Finset.prod_apply] using Scale.q_eq.mp h
omit [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    letI := @Gauge.placeSystem.{0}
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  let _locals := @Gauge.placeSystem.{0}
  let _localw := @Gauge.placeLaws.{0}
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq (v := Place.inf v) rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bound_integral [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) (hM : M.Integral) : M.Bound full := by
  classical
  let _locals := @Gauge.placeSystem.{0}
  let _localw := @Gauge.placeLaws.{0}
  intro c ε hε
  obtain ⟨B, hB, hB'⟩ := Scale.big_bound M.total_big
  obtain ⟨Z, N, r, hZ, hN, hd, he⟩ := M.presentation
  obtain ⟨P, H₀, hP, h⟩ := hInt I A Z N hZ hN hd _ (div_pos hε hB)
  have hH₀ : ∀ᶠ s in μ.l, H₀ ≤ B * μ.H s :=
    (μ.tends.const_mul_atTop hB).eventually (eventually_ge_atTop H₀)
  filter_upwards [hM, M.eventually_ne, he, hB', hH₀, M.specializes_ne hP,
    M.specializes_ne hZ, eventually_all.mpr (fun a => M.specializes_ne (hd a))]
    with s hi hy he' htotal hH hP' hZ' hd'
  choose t ht using fun a i => exists_int (hi a i)
  let x := t M.base
  have ht0 a i : t a i ≠ 0 :=
    Int.cast_ne_zero.mp (by rw [ht]; exact hy a i)
  have htH a i : |(t a i : ℝ)| ≤ Real.exp (B * μ.H s) := by
    apply (abs_le_exp_height _).trans
    rw [ht]
    exact Real.exp_le_exp.mpr ((M.height_le_total ..).trans htotal)
  have hcast (Q) : (eval x Q : ℚ) = M.specialize Q s := M.cast_eval (ht M.base) Q
  have nz {Q} (hQ : M.specialize Q s ≠ 0) : eval x Q ≠ 0 := by
    rwa [← hcast, Int.cast_ne_zero] at hQ
  have heval a i : eval x (N a i) = eval x Z * t a i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, hcast, hcast, ht, he'.1]
  have loc (v : Place ℚ) :
      Real.log (v.abv (eval x (Jacobian.clearedJacobian Z (N (c s v))))) -
        arch v (∑ i, Real.log |(t (c s v) i : ℝ)|) =
      logv v (r s) + M.gain full s (c s) v := by
    rw [hcast]
    exact local_identity v (ht _) (hd' _) (he'.2 _)
  have est := h x t (nz hP') (ht0 _) ht0 (nz hZ') (fun a => nz (hd' a)) heval
    _ hH (htH _) htH (c s)
  rw [funext loc, ((hasMean_logv _).add (M.light_gain_full _ _).hasMean).eq,
    zero_add, ← mul_assoc, div_mul_cancel₀ _ hB.ne'] at est
  exact est
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end Source518
section Source520
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter Asymptotics
variable {S : Type} {μ : Scale S}
variable (μ) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def noise (a : ℝ) (s : S) : ℕ := ⌊Real.exp a * μ.H s⌋₊ + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma noise_little (μ : Scale S) (a : ℝ) :
    (fun s => height (noise μ a s : ℚ)) =o[μ.l] μ.H := by
  have hlog : (fun s => Real.log (μ.H s)) =o[μ.l] μ.H :=
    Real.isLittleO_log_id_atTop.comp_tendsto μ.tends
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨2, ?_⟩) hlog
  filter_upwards [μ.tends.eventually (eventually_ge_atTop (Real.exp a + 1))] with s hs
  have h1 : 1 ≤ μ.H s := (le_add_of_nonneg_left (Real.exp_pos a).le).trans hs
  have h0 : 0 < μ.H s := zero_lt_one.trans_le h1
  have hn : (noise μ a s : ℝ) ≤ μ.H s ^ 2 := by
    rw [noise, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.exp a * μ.H s + μ.H s :=
        (add_le_add) (Nat.floor_le (by positivity)) h1
      _ ≤ _ := by
        rw [← add_one_mul, sq]
        gcongr
  rw [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg (Real.log_nonneg h1),
    ← Int.cast_natCast, height_intCast, Int.norm_eq_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), ← Real.log_rpow h0, Real.rpow_two]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h1) hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma noise_uncountable (μ : Scale S) :
    ¬ (Set.range fun a => μ.q (fun s => noise μ a s)).Countable := by
  suffices h : Function.Injective (fun a => μ.q (fun s => noise μ a s)) by
    intro hc
    exact Set.not_countable_univ (by simpa using hc.preimage h)
  apply Function.Injective.of_lt_imp_ne
  intro a b hab he
  have he' := Scale.q_eq.mp he
  have hpos : 0 < Real.exp b - Real.exp a := sub_pos.mpr (Real.exp_lt_exp.mpr hab)
  obtain ⟨s, heq, h0, h⟩ := (he'.and (μ.nonneg.and
    ((μ.tends.const_mul_atTop hpos).eventually (eventually_ge_atTop 1)))).exists
  have heq' : ⌊Real.exp a * μ.H s⌋₊ = ⌊Real.exp b * μ.H s⌋₊ :=
    Nat.add_right_cancel (Nat.cast_injective heq)
  have hl := Nat.lt_floor_add_one (Real.exp b * μ.H s)
  rw [← heq'] at hl
  rw [sub_mul] at h
  exact lt_irrefl _ (lt_of_lt_of_le hl
    ((add_le_add (Nat.floor_le (by positivity)) h).trans (add_sub_cancel _ _).le))
section
open Cardinal IntermediateField Port322.IntermediateField
variable {E : Type} [Field E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F E]
    {s : Set E} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem countableOverField322 (K L : Type) [Field K] [Field L] [Algebra K L] [Countable K] : Set.Countable {x : L | IsAlgebraic K x} := Algebraic.countable K L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F E]
    (I : Type) [Countable I] {s : Set E} (hs : ¬ s.Countable) :
    ∃ a : I → E, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((countableOverField322 (adjoin F t) E).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < (Cardinal.mk t) := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show (Cardinal.mk I) ≤ (Cardinal.mk t) from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩
end
variable {I A J : Type} [Fintype I] [DecidableEq I]
section
variable {K : Type} [Field K] [Algebra ℚ K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ld_mul (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ld D (x * y) = ld D x + ld D y := by
  unfold ld
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ld_zpow (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    ld D (x ^ n) = ld D x * n := by
  unfold ld
  rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma jac_expand [Fintype J] [DecidableEq J]
    (D : I → Derivation ℚ K K) {E : J → Derivation ℚ K K}
    {y : I → K} {z : J → K} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j k, ld (E j) (z k) = if j = k then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let A := Matrix.of fun i k => ld (D i) (y k)
  let B := Matrix.of fun i j => ld (D i) (z j)
  let C := Matrix.of fun j i => if j = key i then (n i : K) else 0
  let z' (i) := y i * z (key i) ^ n i
  have hld (δ : Derivation ℚ K K) i :
      ld δ (z' i) = ld δ (y i) + ld δ (z (key i)) * n i := by
    rw [ld_mul _ (hy _) (zpow_ne_zero _ (hz _)), ld_zpow _ (hz _)]
  have he :
      (Matrix.of fun a b => ld (Sum.elim D E a) (Sum.elim z' z b)) =
        Matrix.fromBlocks (A + B * C) B C 1 := by
    ext (i|j) (k|k)
    · simp [hld, Matrix.mul_apply, A, B, C, mul_ite]
    · rfl
    · simp [hld, hzero, hid, C, ite_mul]
    · simp [hid, Matrix.one_apply]
  rw [jac, he, Matrix.det_fromBlocks_one₂₂, add_sub_cancel_right]
  rfl
end
namespace Menu
variable {M : Menu μ I A}
section
variable [DecidableEq J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private structure GoodAux (M : Menu μ I A) (t : J → S → ℚ) (E : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; J → Derivation ℚ μ.K μ.K) :
    Prop where
  ne (j) : letI := @Scale.scaleField; μ.q (t j) ≠ 0
  moderate (j) : μ.Moderate (t j)
  zero (j) {x} : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; x ∈ M.ground → ld (E j) x = 0
  identity (j k) : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; ld (E j) (μ.q (t k)) = if j = k then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exists_aux [Finite J] (M : Menu μ I A) (r : J → S → ℚ)
    (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0) :
    ∃ (u : J → S → ℚ), ∃ E,
      (∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) ∧
      (∀ j s, IsIntegral ℤ (u j s)) ∧ GoodAux M (r * u) E := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  let U := Set.range (fun i => μ.q (M.y M.base i)) ∪ Set.range (fun j => μ.q (r j))
  let F := IntermediateField.adjoin ℚ U
  have hF : M.ground ≤ F := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have : Countable F := countable_field_adjoin ℚ
    ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨x, hx, hi⟩ := exists_indep_in F J (noise_uncountable μ)
  choose a ha using hx
  let u (j) (s) : ℚ := noise μ (a j) s
  have hx0 j : x j ≠ 0 := hi.ne_zero j
  choose d hd using fun j =>
    OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun k => if j = k then x k else 0)
  let E j := (d j).restrictScalars ℚ
  have hz j {z} (hz : z ∈ F) : ld (E j) z = 0 := by
    have hdz : E j z = 0 := (d j).map_algebraMap ⟨z, hz⟩
    rw [ld, hdz, zero_div]
  have hu j : (fun s => height (u j s)) =o[μ.l] μ.H := noise_little _ _
  have he j : μ.q ((r * u) j) = μ.q (r j) * x j := by
    rw [← ha j]
    exact map_mul μ.q (r j) (u j)
  have hr' j : μ.q (r j) ≠ 0 := Scale.q_ne_zero.mpr (.of_forall (hr0 j))
  refine ⟨u, E, hu, fun _ _ => isIntegral_natCast _,
    ⟨fun j => ?_, fun j => (hr j).mul (hu j).isBigO, fun j _ h => hz j (hF h), fun j k => ?_⟩⟩
  · rw [he]; exact mul_ne_zero (hr' j) (hx0 j)
  · have hm : μ.q (r k) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
    have hed : E j (x k) = _ := hd j k
    rw [he, ld_mul _ (hr' k) (hx0 k), hz j hm, zero_add, ld, hed]
    split
    · exact div_self (hx0 k)
    · exact zero_div _
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Expansion (M : Menu μ I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → S → ℚ
  w_ne (p j) : letI := @Scale.scaleField; μ.q (w p j) ≠ 0
  w_mem (p j) : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; μ.q (w p j) ∈ M.ground
  w_mod (p j) : μ.Moderate (w p j)
variable {B : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Expansion.z (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) (j : J) : S → ℚ :=
  e.w p j * t j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Expansion.coords (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) :
    I ⊕ J → S → ℚ :=
  Sum.elim (fun i => M.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)
end
namespace Expansion
variable {B : Type} (e : Expansion M J B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma coords_left (t p i) :
    letI := @Scale.scaleField
    μ.q (e.coords t p (.inl i)) =
      μ.q (M.y p.1 i) * μ.q (e.z t p (e.key p i)) ^ e.n p i := by
  let _localf := @Scale.scaleField
  rw [coords, Sum.elim_inl, map_mul, Scale.q_zpow]
section
variable [DecidableEq J] {t : J → S → ℚ} {E : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; J → Derivation ℚ μ.K μ.K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma z_ne (ht : GoodAux M t E) (p j) : letI := @Scale.scaleField; μ.q (e.z t p j) ≠ 0 := by
  let _localf := @Scale.scaleField
  rw [z, map_mul]
  exact mul_ne_zero (e.w_ne _ _) (ht.ne j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma generates (ht : GoodAux M t E) (b : B) (p k) :
    letI := @Scale.scaleField
    letI := @Scale.scaleCharZero
    μ.q (e.coords t p k) ∈ IntermediateField.adjoin ℚ
      (Set.range fun k' => μ.q (e.coords t (M.base, b) k')) := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  let a := (M.base, b)
  let F := IntermediateField.adjoin ℚ (Set.range fun k' => μ.q (e.coords t a k'))
  have mem k' : μ.q (e.coords t a k') ∈ F := IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : μ.q (e.z t a j) ∈ F := mem (.inr j)
  have hF : M.ground ≤ F := by
    rw [ground, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords_left, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at h
    exact h
  have ht' j : μ.q (t j) ∈ F := by
    have h := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, map_mul, mul_div_cancel_left₀ _ (e.w_ne a j)] at h
    exact h
  have hz' j : μ.q (e.z t p j) ∈ F := by
    rw [z, map_mul]
    exact F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inr j => exact hz' j
  | inl i =>
    rw [coords_left]
    exact F.mul_mem (hF (M.y_mem _ _)) (zpow_mem (hz' _) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def expand [Fintype J] [Nonempty B] (ht : GoodAux M t E) : Menu μ (I ⊕ J) (A × B) where
  D := Sum.elim M.D E
  y := e.coords t
  j p := M.j p.1
  base := (M.base, Classical.ofNonempty)
  generates := e.generates ht _
  moderate p k := by
    have hz j : μ.Moderate (e.z t p j) := (e.w_mod p j).mul (ht.moderate j)
    cases k with
    | inr j => exact hz j
    | inl i => exact (M.moderate _ _).mul ((hz _).zpow _)
  j_ne p := M.j_ne p.1
  jacobian p := by
    let _localf := @Scale.scaleField
    let _localc := @Scale.scaleCharZero
    let z' j := μ.q (e.z t p j)
    have he : (fun k => μ.q (e.coords t p k)) =
        Sum.elim (fun i => μ.q (M.y p.1 i) * z' (e.key p i) ^ e.n p i) z' := by
      funext k
      cases k with
      | inl i => exact e.coords_left t p i
      | inr => rfl
    rw [M.jacobian, he]
    symm
    apply jac_expand _ (M.y_ne _) (e.z_ne ht p)
    · exact fun j i => ht.zero j (M.y_mem _ i)
    · intro j k
      rw [z, map_mul, ld_mul _ (e.w_ne _ _) (ht.ne _),
        ht.zero j (e.w_mem p k), zero_add, ht.identity]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def factor (u : J → S → ℚ) (s : S) (p : A × B) : I ⊕ J → ℚ :=
  Sum.elim (fun i => u (e.key p i) s ^ e.n p i) (fun j => u j s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma coords_mul (r u : J → S → ℚ) (p k s) :
    e.coords (r * u) p k s = e.coords r p k s * e.factor u s p k := by
  cases k with
  | inr j => exact (mul_assoc (e.w p j s) _ _).symm
  | inl i =>
    simp only [coords, factor, Sum.elim_inl, z, Pi.mul_apply, Pi.pow_apply]
    rw [← mul_assoc (e.w _ _ _), mul_zpow, mul_assoc]
variable {u : J → S → ℚ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma factor_integral (hu : ∀ j s, IsIntegral ℤ (u j s)) (hn : ∀ p i, 0 ≤ e.n p i) (s p k) :
    IsIntegral ℤ (e.factor u s p k) := by
  cases k with
  | inr j => exact hu j s
  | inl i =>
    rw [factor, Sum.elim_inl, ← Int.toNat_of_nonneg (hn p i), zpow_natCast]
    exact (hu _ s).pow _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma factor_little (hu : ∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) (p k) :
    (fun s => height (e.factor u s p k)) =o[μ.l] μ.H := by
  cases k with
  | inr j => exact hu j
  | inl i =>
    have hz (x : ℚ) (n : ℤ) : height (x ^ n) = n.natAbs * height x := by
      cases n with
      | ofNat n => exact height_pow x n
      | negSucc n => exact (height_inv _).trans (height_pow x n.succ)
    simp only [factor, Sum.elim_inl, hz]
    exact (hu _).const_mul_left _
variable [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma full_subadd (r u : J → S → ℚ) (s p v) :
    full v (fun k => e.coords (r * u) p k s) ≤
      full v (fun k => e.coords r p k s) + full v (e.factor u s p) := by
  have h (x y : ℚ) : |logv v (x * y)| ≤ |logv v x| + |logv v y| := by
    by_cases h : x * y = 0
    · simp only [h, logv, map_zero, Real.log_zero, abs_zero]; positivity
    have h := mul_ne_zero_iff.mp h
    rw [logv_mul v h.1 h.2]
    exact abs_add_le _ _
  cases v with
  | inf => simp [full]
  | fin =>
    simp only [full, coords_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => h _ _)
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma choose_place {B : Type} [Nonempty B] {P : S → Place ℚ → B → Prop}
    (h : ∀ᶠ s in μ.l, ∀ v, ∃ b, P s v b) :
    ∃ b : S → Place ℚ → B, ∀ᶠ s in μ.l, ∀ v, P s v (b s v) :=
  ⟨fun s v => Classical.epsilon (P s v),
    h.mono (fun _ hs v => Classical.epsilon_spec (hs v))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer [Fintype A] [Fintype B] [Nonempty B] [DecidableEq J]
    (integral : Prop)
    (hstep : ∀ M' : Menu μ (I ⊕ J) (A × B), (integral → M'.Integral) → M'.Bound full)
    (r : J → S → ℚ) (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0)
    (hi : integral → (∀ p i, 0 ≤ e.n p i) ∧ ∀ p k s, IsIntegral ℤ (e.coords r p k s))
    (c : S → Place ℚ → A) {cost : Place ℚ → (I → ℚ) → ℝ}
    (hc : letI := @Gauge.placeSystem.{0}; ∀ᶠ s in μ.l, Light (M.gain cost s (c s))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hloc : ∀ᶠ s in μ.l, ∀ v, ∃ b, full v (fun k => e.coords r (c s v, b) k s) ≤
      cost v (M.values s (c s v)) + δ * full v (M.values s (c s v)))
    {ε : ℝ} (hε : 0 < ε) :
    letI := @Gauge.placeSystem.{0}
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s + δ * M.total s := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  let _locals := @Gauge.placeSystem.{0}
  let _localw := @Gauge.placeLaws.{0}
  obtain ⟨b, hb⟩ := choose_place hloc
  let c' s v := (c s v, b s v)
  obtain ⟨u, E, hu, hui, ht⟩ := M.exists_aux r hr hr0
  let M' := e.expand ht
  have hbound : M'.Bound full := by
    apply hstep
    intro h
    refine .of_forall fun s p k => ?_
    change IsIntegral ℤ (e.coords (r * u) p k s)
    rw [e.coords_mul]
    exact ((hi h).2 p k s).mul (e.factor_integral hui (hi h).1 s p k)
  have hlittle :
      (fun s => ∑ p, ∑ k, 2 * height (e.factor u s p k)) =o[μ.l] μ.H :=
    .fun_sum fun p _ => .fun_sum fun k _ => (e.factor_little hu p k).const_mul_left _
  filter_upwards [hc, hb, hbound c' (half_pos hε), Scale.little_bound hlittle (half_pos hε)]
    with s hL hb' hM' hsmall
  have hnoise := (mean_full_le (e.factor u s) (c' s)).trans hsmall
  have hfull := mean_full_le (M.values s) (c s)
  have hm := ((M'.light_gain_full s (c' s)).hasMean.add
    (light_choice (c' s) (fun p => light_full (e.factor u s p))).hasMean).add
    ((light_choice (c s) (fun a => light_full (M.values s a))).hasMean.const_mul δ)
  conv_rhs => lhs; rw [← add_halves ε, add_mul]
  refine (hL.hasMean.le hm (fun v => ?_)).trans
    (add_le_add (add_le_add hM' hnoise) (mul_le_mul_of_nonneg_left hfull hδ))
  have h : full v (M'.values s (c' s v)) ≤ cost v (M.values s (c s v)) +
      δ * full v (M.values s (c s v)) + full v (e.factor u s (c' s v)) :=
    (e.full_subadd r u s _ v).trans (add_le_add_left (hb' v) _)
  unfold gain
  rw [show M'.j (c' s v) = M.j (c s v) from rfl]
  linarith only [h]
end Expansion
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end Source520
section Source521
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu
open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
variable {S I A : Type} [Fintype I] [DecidableEq I] {μ : Scale S} (M : Menu μ I A)
namespace Denominator
variable [DecidableEq A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def expand : M.Expansion (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1
  w_ne p j := by
    let _localf := @Scale.scaleField
    split
    · exact M.y_ne _ _
    · rw [map_one]; exact one_ne_zero
  w_mem p j := by
    let _localf := @Scale.scaleField
    let _localc := @Scale.scaleCharZero
    split
    · exact M.y_mem _ _
    · rw [map_one]; exact M.ground.one_mem
  w_mod p j := by
    split
    · exact M.moderate _ _
    · exact Scale.moderate_one
variable (r : A × I → S → ℚ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma right (p j s) :
    (expand M).coords r p (.inr j) s =
      if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 s * r j s else r j s := by
  change ((if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1) * r j) s = _
  split
  · rfl
  · rw [one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma own (p i s) : (expand M).coords r p (.inr (p.1, i)) s = r (p.1, i) s := by
  simp [right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma left (p i s) :
    (expand M).coords r p (.inl i) s = M.y p.1 i s * r (p.1, i) s := by
  change (M.y p.1 i * (expand M).coords r p (.inr (p.1, i)) ^ (1 : ℤ)) s = _
  rw [zpow_one, Pi.mul_apply, own]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pair (v : Place ℚ) {x d : ℚ} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : logv v d = -max (logv v x) 0) :
    |logv v (x * d)| + |logv v d| = |logv v x| := by
  rw [logv_mul v hx hd, he]
  rcases le_total (logv v x) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma choice [Fintype A] {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (hr : ∀ j, r j s ≠ 0)
    (he : ∀ j (v : FinPlace ℚ), logv (.fin v) (r j s) =
      -max (logv (.fin v) (M.y j.1 j.2 s)) 0)
    (v : Place ℚ) (a : A) :
    ∃ b, full v (fun k => (expand M).coords r (a, b) k s) = full v (M.values s a) := by
  cases v with
  | inf => exact ⟨default, rfl⟩
  | fin w =>
    let v := Place.fin w
    let b (j : A × I) := decide (0 ≤ logv v (M.y j.1 j.2 s))
    have hz (j : A × I) (hj : j.1 ≠ a) :
        logv v ((expand M).coords r (a, b) (.inr j) s) = 0 := by
      rw [right]
      dsimp only
      by_cases h : 0 ≤ logv v (M.y j.1 j.2 s)
      · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, logv_mul v (hy _ _) (hr _), he, max_eq_left h,
          (add_neg_cancel)]
      · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he,
          max_eq_right (not_le.mp h).le, neg_zero]
    use b
    rw [full, full, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [left, own]
      exact pair v (hy _ _) (hr _) (he (a, i) w)
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')
end Denominator
open Denominator in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bound_full [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound full := by
  let _locals := @Gauge.placeSystem.{0}
  let _localw := @Gauge.placeLaws.{0}
  classical
  intro c ε hε
  choose r hr0 hi hh hnum he using fun (j : A × I) s => exists_den (M.y j.1 j.2 s)
  have hr j : μ.Moderate (r j) :=
    Scale.moderate_of_le (M.moderate j.1 j.2) (hh j)
  have hint p k s : IsIntegral ℤ ((expand M).coords r p k s) := by
    cases k with
    | inl i =>
      rw [left]
      exact hnum (p.1, i) s
    | inr j =>
      rw [right]
      split
      · exact hnum j s
      · exact hi j s
  simpa only [zero_mul, add_zero] using
    (expand M).transfer True (fun M' hi' => M'.bound_integral hInt (hi' trivial)) r hr hr0
      (fun _ => ⟨fun _ _ => zero_le_one, hint⟩) c
      (.of_forall (fun s => M.light_gain_full s _)) 0 le_rfl (by
        filter_upwards [M.eventually_ne] with s hy v
        obtain ⟨b, hb⟩ := choice M r hy (fun j => hr0 j s) (fun j => he j s) v (c s v)
        exact ⟨b, by rw [zero_mul, add_zero, hb]⟩)
      hε
namespace Truncate
variable {N : ℤ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma shift (hN : 0 < N) {d m : ℤ} (hd : |d| ≤ m) :
    ∃ n : Set.Icc (-N) N, (|d + n.val * ⌈(m : ℝ) / N⌉| : ℤ) ≤ (m : ℝ) / N := by
  rcases ((abs_nonneg d).trans hd).eq_or_lt with h | hm
  · subst m
    have hd' : d = 0 := abs_nonpos_iff.mp hd
    exact ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩, by simp [hd']⟩
  let k := ⌈(m : ℝ) / N⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have hmk : m ≤ N * k := by
    have h : (m : ℝ) ≤ N * (k : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < (N : ℝ))).mp (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨⟨-(d / k), neg_le_neg ?_, neg_le.mp ?_⟩, ?_⟩
  · exact Int.ediv_le_of_le_mul hk ((abs_le.mp hd).2.trans hmk)
  · exact Int.le_ediv_of_mul_le hk (by rw [neg_mul]; exact (neg_le_neg hmk).trans (abs_le.mp hd).1)
  · apply le_of_lt
    rw [← Int.lt_ceil]
    change |d + -(d / k) * k| < k
    rw [neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _),
      abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
    exact Int.emod_lt_of_pos _ hk
section
omit [DecidableEq I]
variable (v : FinPlace ℚ) (y : I → ℚ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def mass : ℤ := ∑ i, |ord v (y i)|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mass_nonneg : 0 ≤ mass v y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma full_mass : full (.fin v) y = mass v y * step v := by
  simp only [full, logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v),
    mass, Int.cast_sum, Int.cast_abs, Finset.sum_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def k (N : ℤ) (v : FinPlace ℚ) (y : I → ℚ) : ℤ := ⌈(mass v y : ℝ) / N⌉
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def fee (N : ℤ) (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin v => k N v y * step v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fee_nonneg (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : 0 ≤ fee N v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : 0 ≤ k N v y := Int.ceil_nonneg (by positivity)
    rw [fee]
    exact mul_nonneg (by positivity) (step_pos v).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fee_le_full (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : fee N v y ≤ full v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : k N v y ≤ mass v y :=
      Int.ceil_le.mpr (div_le_self (by positivity)
        (by exact_mod_cast (show 1 ≤ N from hN)))
    rw [fee, full_mass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (step_pos v).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fee_le_charge_add :
    fee N (.fin v) y ≤ charge (.fin v) y + full (.fin v) y / N := by
  rw [charge]
  split
  · rename_i h
    have hf : full (.fin v) y = 0 := by simp [full, logv, Place.abv_fin, h]
    have hm : mass v y = 0 := by
      simpa [full_mass, (step_pos v).ne'] using hf
    simp [fee, k, hm, hf]
  · rw [fee, full_mass]
    refine (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (step_pos v).le).trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm]; exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exists_shift (hN : 0 < N) {d : ℚ} (hd : d ≠ 0)
    (he : logv (.fin v) d = - fee N (.fin v) y) (i : I) (hi : y i ≠ 0) :
    ∃ n : Set.Icc (-N) N, |logv (.fin v) (y i * d ^ n.val)| ≤ full (.fin v) y / N := by
  have hm : |ord v (y i)| ≤ mass v y :=
    Finset.single_le_sum (f := fun i => |ord v (y i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := shift hN hm
  use n
  push_cast at hn
  rw [logv_mul _ hi (zpow_ne_zero _ hd), logv_zpow, he, logv_fin, fee, mul_neg,
    ← mul_assoc, ← neg_add, abs_neg, ← add_mul, abs_mul, abs_of_pos (step_pos v),
    full_mass, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hn (step_pos v).le
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def expand (N : ℤ) : M.Expansion Unit (I → Set.Icc (-N) N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := by
    let _localf := @Scale.scaleField
    rw [map_one]; exact one_ne_zero
  w_mem _ _ := by
    let _localf := @Scale.scaleField
    let _localc := @Scale.scaleCharZero
    rw [map_one]; exact M.ground.one_mem
  w_mod _ _ := Scale.moderate_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma choice (hN : 0 < N) {r : S → ℚ} {s : S} {a : A} (hy : ∀ i, M.y a i s ≠ 0)
    (hr : r s ≠ 0) (v : Place ℚ)
    (he : ∀ w : FinPlace ℚ, v = .fin w → logv v (r s) = - fee N v (M.values s a)) :
    ∃ b, full v (fun k => (expand M N).coords (fun _ => r) (a, b) k s) ≤
      charge v (M.values s a) + ((Fintype.card I + 1 : ℝ)/N) * full v (M.values s a) := by
  cases v with
  | inf =>
    refine ⟨fun _ => ⟨0, neg_nonpos.mpr hN.le, hN.le⟩, ?_⟩
    simp [full, charge]
  | fin w =>
    let v := Place.fin w
    let y := M.values s a
    choose b hb using fun i => exists_shift w y hN hr (he w rfl) i (hy i)
    use b
    have hb' :
        (∑ i, |logv v (y i * r s ^ (b i).val)|) ≤ Fintype.card I * (full v y / N) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    have hd : |logv v (r s)| ≤ charge v y + full v y / N := by
      rw [he w rfl, abs_neg, abs_of_nonneg (fee_nonneg hN ..)]
      exact fee_le_charge_add _ _
    rw [full, Fintype.sum_sum_type]
    simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
      Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Fintype.sum_unique]
    refine (add_le_add hb' hd).trans ?_
    change _ ≤ charge v y + _ * full v y
    exact le_of_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma auxiliary [Fintype A] (hN : 0 < N) (s : S) (c : Place ℚ → A) :
    ∃ d : ℚ, d ≠ 0 ∧ height d ≤ M.total s ∧
      ∀ v : FinPlace ℚ, logv (.fin v) d = - fee N (.fin v) (M.values s (c (.fin v))) := by
  let _locals := @Gauge.placeSystem.{0}
  let _localw := @Gauge.placeLaws.{0}
  let f v := fee N v (M.values s (c v))
  have hf0 v : 0 ≤ f v := fee_nonneg hN _ _
  have hf v : f v ≤ full v (M.values s (c v)) := fee_le_full hN _ _
  have hL := light_choice c (fun a => light_full (M.values s a))
  have hl : Light f := light_squeeze light_zero hL hf0 hf
  obtain ⟨d, hd, -, hh, he⟩ := exists_prescribed hl hf0
    (fun v => ⟨k N v (M.values s (c (.fin v))), rfl⟩)
  exact ⟨d, hd, (hh.trans (hl.hasMean.le hL.hasMean hf)).trans (mean_full_le _ c), he⟩
end Truncate
open Truncate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bound_charge [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound charge := by
  let _locals := @Gauge.placeSystem.{0}
  let _localw := @Gauge.placeLaws.{0}
  intro c ε hε
  obtain ⟨C, hC, htot⟩ := Scale.big_bound M.total_big
  obtain ⟨N, h⟩ := exists_int_gt (((Fintype.card I : ℝ) + 1) * C / (ε / 2))
  have hN' : 0 < (N : ℝ) := lt_trans (by positivity) h
  have hN : 0 < N := by exact_mod_cast hN'
  let δ := ((Fintype.card I : ℝ) + 1) / N
  have hδ : δ * C ≤ ε / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hN').mpr ((div_le_iff₀ (half_pos hε)).mp h.le)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  choose r hr0 hh he using fun s => auxiliary M hN s (c s)
  have hr := Scale.moderate_of_le M.total_big hh
  have hL : ∀ᶠ s in μ.l, Light (M.gain charge s (c s)) :=
    M.eventually_ne.mono fun _ hy => M.light_gain_charge hy _
  have : Nonempty (Set.Icc (-N) N) := ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩⟩
  have hbound := (expand M N).transfer False (fun M' _ => M'.bound_full hInt)
    (fun _ => r) (fun _ => hr) (fun _ => hr0) False.elim c hL δ hδ0 (by
      filter_upwards [M.eventually_ne] with s hy v
      exact choice M hN (hy _) (hr0 s) v (by rintro w rfl; exact he s w)) (half_pos hε)
  filter_upwards [hbound, htot, μ.nonneg] with s hb hs h0
  have hloss : δ * M.total s ≤ ε / 2 * μ.H s := by
    refine (mul_le_mul_of_nonneg_left hs hδ0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ h0
  exact hb.trans ((add_le_add le_rfl hloss).trans (by rw [← add_mul, add_halves]))
end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open Filter OAI.NumberTheory.Transcendence.Arith
variable {S E I : Type} {μ : Scale S}
    [Field E] [Algebra ℚ E] [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma det_ne (b : Module.Basis I E Ω[E⁄ℚ]) {x : I → E} (hx : AlgebraicIndependent ℚ x) :
    b.det (fun i => dlog ℚ (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have h : LinearIndependent E (fun i => dlog ℚ (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma det_directions (φ : letI := @Scale.scaleField; E →+* μ.K) (b : Module.Basis I E Ω[E⁄ℚ]) :
    letI := @Scale.scaleField
    letI := @Scale.scaleCharZero
    ∃ D : I → Derivation ℚ μ.K μ.K, ∀ y : I → E,
      φ (b.det (fun i => dlog ℚ (y i))) = jac D (fun i => φ (y i)) := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  let := φ.toAlgebra
  have : IsScalarTower ℚ E μ.K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let d i := (b.coord i).compDer (KaehlerDifferential.D ℚ E)
  have h : AlgebraicIndependent E (0 : Empty → μ.K) := algebraicIndependent_empty_type
  choose D hd _ using fun i =>
    OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation h (d i) 0
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog ℚ (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D ℚ E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Menu.Bound.uniform {A : Type} [Nonempty A] {M : Menu μ I A}
    {cost} (hb : M.Bound cost) {ε : ℝ} (hε : 0 < ε) :
    letI := @Gauge.placeSystem.{0}
    ∀ᶠ s in μ.l, ∀ c, Gauge.mean (M.gain cost s c) ≤ ε * μ.H s := by
  let _locals := @Gauge.placeSystem.{0}
  let P s c := Gauge.mean (M.gain cost s c) ≤ ε * μ.H s
  let c s := Classical.epsilon (fun d => ¬ P s d)
  filter_upwards [hb c hε] with s hs d
  by_contra hd
  exact Classical.epsilon_spec (p := fun d => ¬ P s d) ⟨d, hd⟩ hs
omit [Fintype I] [DecidableEq I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma generated (φ : letI := @Scale.scaleField; E →+* μ.K) {x : I → E}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (z : E) :
    letI := @Scale.scaleField
    letI := @Scale.scaleCharZero
    φ z ∈ IntermediateField.adjoin ℚ (Set.range fun i => φ (x i)) := by
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  let F := IntermediateField.adjoin ℚ (Set.range fun i => φ (x i))
  have h : ⊤ ≤ F.comap φ.toRatAlgHom := by
    rw [← hx, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change φ (x i) ∈ F
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  exact h (show z ∈ (⊤ : IntermediateField ℚ E) from trivial)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational (hInt : Jacobian.IntegerJacobianBound) : RationalLogJacobianBound := by
  intro S u H hH E _ _ φ ev hφ hmod I _ _ x hx hgen b A _ _ y j hj hj0 ε hε
  have heq : j = _ := funext hj
  subst j
  let μ : Scale S := ⟨u, H, hH⟩
  let _localf := @Scale.scaleField
  let _localc := @Scale.scaleCharZero
  let _locals := @Gauge.placeSystem.{0}
  let _localw := @Gauge.placeLaws.{0}
  let f : E →+* μ.K := φ
  have hf z : μ.q (ev z) = f z := (hφ z).symm
  obtain ⟨D, hd⟩ := det_directions f b
  let y' (a : Option A) := a.elim x y
  let M : Menu μ I (Option A) := {
    D := D
    y := fun a i => ev (y' a i)
    j := fun a => ev (b.det (fun i => dlog ℚ (y' a i)))
    jacobian a := by simp only [hf]; exact hd (y' a)
    j_ne a := by
      rw [hf]
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hj0 a
    moderate _ _ := Scale.moderate_of_bound (hmod _)
    base := none
    generates a i := by simp only [hf]; exact generated f hgen _
  }
  filter_upwards [(M.bound_charge hInt).uniform hε] with s hs c
  have h := hs (fun v => some (c v))
  simp only [Gauge.mean_place, Place.rat_weight, one_mul] at h
  exact h
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end Source521
end Port322
namespace Port322
section Source411
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker
variable {K L X Y : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K
namespace Tape
variable (t : Tape K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl
variable [Ring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages
end Tape
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)
variable [Ring K] [Ring L] (f : K →+* L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]
namespace Tape
variable (t : Tape K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end Source411
section Source412
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)] (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :=
  MumfordTate.L.msteps A s
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_zero : msteps A 0 = 1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end Source412
section Source413
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Port322.Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm_mat : G.symm.mat = G.inv := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm_inv : G.symm.inv = G.mat := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm_symm : G.symm.symm = G := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp [basisMap_id]
  inv_mat := by intro; rw [← basisMap_comp]; simp [basisMap_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perm_mat (e : n ≃ m) :
    (perm K e).mat = basisMap K e := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perm_inv (e : n ≃ m) :
    (perm K e).inv = basisMap K e.symm := rfl
variable (K m) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def refl : Coord m m K := perm K (.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl_symm : (refl K m).symm = refl K m := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change, refl_mat, refl_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor
  · rintro rfl
    exact (G.symm_change_change H A).symm
  · rintro rfl
    exact G.change_symm_change H B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change, mat_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp [change_one]
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_zero : G.change H 0 = 0 := by simp [change]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_mat (G : Coord m n K) (H : Coord p q K) :
    (G.kronecker H).mat = G.mat ⊗ₖ H.mat := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_inv (G : Coord m n K) (H : Coord p q K) :
    (G.kronecker H).inv = G.inv ⊗ₖ H.inv := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_mat (G : ι → Coord m n K) :
    (blockDiagonal G).mat = Matrix.blockDiagonal (fun i => (G i).mat) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_inv (G : ι → Coord m n K) :
    (blockDiagonal G).inv = Matrix.blockDiagonal (fun i => (G i).inv) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal'_mat (G : ∀ i, Coord (μ i) (ν i) K) :
    (blockDiagonal' G).mat = Matrix.blockDiagonal' (fun i => (G i).mat) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal'_inv (G : ∀ i, Coord (μ i) (ν i) K) :
    (blockDiagonal' G).inv = Matrix.blockDiagonal' (fun i => (G i).inv) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_mat [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    (diagonal f hf).mat = Matrix.diagonal f := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_inv [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    (diagonal f hf).inv = Matrix.diagonal (fun i => (f i)⁻¹) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex_mat (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).mat = Matrix.reindex e f G.mat := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex_inv (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).inv = Matrix.reindex f e G.inv := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end Source413
section Source414
section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end Source414
section Source415
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Port322.Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap (RingHom.id K) M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, ite_eq_left rfl]; exact h i
  · rw [ite_eq_right hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_mat (G : ∀ i, Coord (m i) (n i) K) :
    (piKronecker G).mat = MatrixApprox.piKronecker (fun i => (G i).mat) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_inv (G : ∀ i, Coord (m i) (n i) K) :
    (piKronecker G).inv = MatrixApprox.piKronecker (fun i => (G i).inv) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end Source415
end Port322
namespace Port322
section Source416
namespace OAI.NumberTheory.ABC.Cost
open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp)
variable {I X Y F : Type} [Field F] {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem vcat_sum {K : Type} (s : Finset K) (A : I → K → Matrix Y X F) :
    vcat (fun i => ∑ k ∈ s, A i k) = ∑ k ∈ s, vcat (fun i => A i k) := by
  ext
  simp only [vcat, Matrix.of_apply, Matrix.sum_apply]
variable [Fintype X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rank_sum_sets {s : Finset (Finset (Fin n))}
    {A : Finset (Fin n) → Matrix Y X F} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ K ∈ s, LowRank r (A K)) :
    LowRank (2 ^ n * r) (∑ K ∈ s, A K) := by
  apply (LowRank.finset_sum (r := fun _ => r) h).mono
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr
  exact_mod_cast (show s.card ≤ 2 ^ n from by simpa using s.card_le_univ)
variable [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rank_vcat [Fintype I] {A : I → Matrix Y X F} {r : ℝ}
    (h : ∀ i, LowRank r (A i)) :
    LowRank (Fintype.card I * r) (vcat A) := by
  classical
  let D : Matrix (X × I) X F := .of fun p x => if p.1 = x then 1 else 0
  have hv : vcat A = (Matrix.blockDiagonal A * D).submatrix Prod.swap id := by
    ext ⟨i, y⟩ x
    simp [vcat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, D]
  rw [hv]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    ((LowRank.blockDiagonal (r := fun _ => r) h).mul_right D).submatrix Prod.swap id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rank_prod {r d : ℝ} (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (A j)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n) (piKronecker A) := by
  have ha (j : Fin n) :
      LowRank ((if j ∈ J then exp d else 1) * Fintype.card X) (A j) := by
    split
    · exact h j ‹_›
    · rw [one_mul]; exact LowRank.width _
  apply (LowRank.piKronecker ha).mono
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hJ hd)) (by positivity)
variable [Fintype I] {r d d' : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rank_vcat_prod (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : I → Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => A i j))) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (A i))) := by
  have eqn : vcat (fun i => piKronecker (A i)) =
      (piKronecker (fun j => vcat (fun i => A i j))).submatrix (fun p j => (p.1, p.2 j)) id :=
    rfl
  rw [eqn]
  exact (rank_prod hd hJ h).submatrix _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rank_piece (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (C T : I → Fin n → Matrix Y X F)
    (hC : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)))
    (hT : ∀ i j, LowRank (exp d' * Fintype.card X) (T i j)) (K : Finset (Fin n)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (K.piecewise (T i) (C i)))) := by
  by_cases hK : r ≤ K.card
  ·
    have each (i : I) : LowRank (exp (r * d') * (Fintype.card X : ℝ) ^ n)
        (piKronecker (K.piecewise (T i) (C i))) := by
      apply rank_prod hd' hK
      intro j hj
      simpa [hj] using hT i j
    apply (rank_vcat each).mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (by positivity)
  ·
    have large : r ≤ (J \ K).card := by
      have : (J.card : ℝ) ≤ (J \ K).card + (K.card : ℝ) := by
        exact_mod_cast (J.card_sdiff_add_card_inter K).symm.le.trans
          (Nat.add_le_add (le_refl _) (card_le_card inter_subset_right))
      linarith only [hJ, this, hK]
    apply rank_vcat_prod hd large
    intro j hj
    simpa [(mem_sdiff.mp hj).2] using hC j (mem_sdiff.mp hj).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rank_outer (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (Δ G : I → Fin n → Matrix Y X F)
    (hsplit : ∀ j, ∃ E E' : I → Matrix Y X F, (∀ i, Δ i j = E i + E' i) ∧
      LowRank (exp d * Fintype.card X) (vcat E) ∧
      ∀ i, LowRank (exp d' * Fintype.card X) (E' i)) :
    LowRank (2 ^ n * (exp (r * d) * (Fintype.card X : ℝ) ^ n))
      (vcat (fun i => piKronecker (J.piecewise (Δ i) (G i)))) := by
  choose E E' hΔ hE hE' using hsplit
  let C i := J.piecewise (fun j => E j i) (G i)
  let T i := J.piecewise (fun j => E' j i) 0
  have hC (j) (hj : j ∈ J) :
      LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)) := by
    simpa [C, hj] using hE j
  have hT (i j) : LowRank (exp d' * Fintype.card X) (T i j) := by
    by_cases hj : j ∈ J
    · simpa [T, hj] using hE' j i
    · simp only [T, piecewise_eq_of_notMem J _ _ hj, Pi.zero_apply]
      exact LowRank.zero.mono (by positivity)
  have eqn (i) : piKronecker (J.piecewise (Δ i) (G i)) =
      ∑ K : Finset (Fin n), piKronecker (K.piecewise (T i) (C i)) := by
    have : J.piecewise (Δ i) (G i) = T i + C i := by
      funext j
      by_cases hj : j ∈ J <;> simp [hj, C, T, hΔ, add_comm]
    rw [this]
    exact piKroneckerMulti.map_add_univ (T i) (C i)
  rw [funext eqn, vcat_sum]
  exact rank_sum_sets (by positivity)
    (fun K _ => rank_piece hd hd' hcost hJ C T hC hT K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasSplit.rank_stack_tail {β lam κ B : ℝ} (P Q : I → Fin n → Matrix Y X F)
    (hsplit : HasSplit lam κ B (fun i j => P i j - Q i j))
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : Fintype.card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => tail β (P i) (Q i))) := by
  unfold tail
  rw [vcat_sum]
  refine (rank_sum_sets ?_ (fun J hj =>
    rank_outer hd hd' hcost (hr.trans (mem_filter.mp hj).2.le)
      (fun i => P i - Q i) Q hsplit)).mono ?_
  · positivity
  · rw [← mul_assoc, ← mul_assoc, Real.exp_add]
    have h2 : (2 : ℝ)^n ≤ exp n := by
      simpa [← Real.exp_nat_mul] using
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
          (by linarith only [Real.add_one_le_exp 1] : (2 : ℝ) ≤ exp 1) n)
    rw [two_mul (n : ℝ), Real.exp_add]
    gcongr
end OAI.NumberTheory.ABC.Cost
end Source416
section Source417
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
section
variable {A L M T F : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hcut (Z : A × L × M × T → F) : Matrix (M × T) (A × L) F :=
  Matrix.of fun mt al => Z (al.1, al.2, mt.1, mt.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def vcut (Z : A × L × M × T → F) : Matrix (L × M) (A × T) F :=
  Matrix.of fun lm at' => Z (at'.1, lm.1, lm.2, at'.2)
end
open OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open Real (exp)
variable {I D b V A C F : Type} [Field F] {n : ℕ}
variable (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    [Fintype I] [Fintype D] [Fintype b] [Fintype V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_hcut_tail {lam κ B r : ℝ}
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B)))
    (hsplit : HasSplit lam κ B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (card (D × b) : ℝ) ^ n)
      (hcut (tailTensor β m l R f g)) := by
  let P (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * f (m x) v a
  let Q (i : I) (j : Fin n) : Matrix (D × V) (D × b) F :=
    .of fun (y, v) (x, a) => R i j y x * g i j (l y) v a
  have hpq (i : I) (j : Fin n) :
      Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j := by
    ext
    exact mul_sub ..
  simp only [hpq] at hsplit
  have stack := hsplit.rank_stack_tail P Q hd hd' hr hcost
  have eqn : hcut (tailTensor β m l R f g) =
      (vcat (fun i => tail β (P i) (Q i))).submatrix
        (fun ((i, y), v) => (i, fun j => (y j, v j)))
        (fun (a, x) j => (x j, a j)) := by
    ext ⟨⟨i, y⟩, v⟩ ⟨a, x⟩
    simp only [hcut, tailTensor, Matrix.of_apply, Matrix.submatrix_apply, vcat, tail,
      Matrix.sum_apply, Finset.mul_sum, piKronecker_apply, ← Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl (fun J _ => Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ J <;> simp [hj, P, Q, mul_sub]
  rw [eqn]
  exact stack.submatrix _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rank_of_rows {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    {Z : Matrix S T F} (r : S → F) (s : S → U) (Y : Matrix U T F)
    (h : ∀ x y, Z x y = r x * Y (s x) y) : LowRank (card U) Z := by
  classical
  have : Z = Matrix.diagonal r * Y.submatrix s id := by
    ext x y
    simpa using h x y
  rw [this]
  exact ((LowRank.height Y).submatrix s id).mul_left _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_vcut_tail [Fintype A] [Fintype C] :
    LowRank (card (I × (Fin n → A) × (Fin n → C)))
      (vcut (tailTensor β m l R f g)) :=
  rank_of_rows
    (fun (x, i, y) => ∏ j, R i j (y j) (x j))
    (fun (x, i, y) => (i, m ∘ x, l ∘ y))
    (.of fun (i, α, δ) (a, v) => tail β (f ∘ α) (fun j => g i j (δ j)) v a)
    (fun _ _ => rfl)
end OAI.NumberTheory.ABC.Cost
end
end Source417

end Port322
