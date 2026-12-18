import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Topology Filter
open scoped ContDiff

-- Statement source: OpenAI NavierStokesAndEuler, FourierAlias.lean L307
-- f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
-- Independent proof using local differentiation and translation invariance.
private theorem day_slab_jet : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], let P := ℝ × ℝ
    let periodic := fun g : P → E => ∀ Y : P, ∀ k : ℤ × ℤ, g (Y+((k.1:ℝ),(k.2:ℝ))) = g Y
    let Z := ℝ × P
    ∀ g : Z → E, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g → (∀ u : ℝ, periodic (fun Y => g (u,Y))) → ∀ a b : ℝ, ∀ m : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ u ∈ Set.Icc a b, ∀ Y : P,
        ‖iteratedFDeriv ℝ j g (u,Y)‖ ≤ C) := by
  intro E _ _
  dsimp only
  intro g hg hper a b m
  let K := Set.Icc a b ×ˢ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have key (i : ℕ) : ∃ C : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ i g z‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (mod_cast le_top)).continuousOn
  choose A hA using key
  let R := Finset.range (m+1)
  have hR : R.Nonempty := ⟨0, by simp [R]⟩
  refine ⟨max 0 (R.sup' hR A), le_max_left _ _, ?_⟩
  intro j hj u hu Y
  let z : ℝ × ℝ × ℝ := (u, Int.fract Y.1, Int.fract Y.2)
  let w : ℝ × ℝ × ℝ := (0, (⌊Y.1⌋ : ℝ), (⌊Y.2⌋ : ℝ))
  have hz : z ∈ K :=
    ⟨hu, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  have hgw : (fun p => g (p + w)) = g := by
    funext p
    change g (p.1 + 0, p.2 + ((⌊Y.1⌋ : ℝ), (⌊Y.2⌋ : ℝ))) = g p
    rw [add_zero]
    exact hper p.1 p.2 (⌊Y.1⌋, ⌊Y.2⌋)
  have he : z + w = (u, Y) := by
    change (u + 0, Int.fract Y.1 + ↑⌊Y.1⌋, Int.fract Y.2 + ↑⌊Y.2⌋) = (u, Y)
    rw [add_zero, Int.fract_add_floor, Int.fract_add_floor]
  rw [← he, ← iteratedFDeriv_comp_add_right, hgw]
  exact (hA j z hz).trans ((Finset.le_sup' A (show j ∈ R from
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))


namespace AliasUniform
private abbrev Z := ℝ × ℝ × ℝ
private abbrev P := ℝ × ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private def slab (a b : ℝ) : Set Z := Prod.fst ⁻¹' (Set.Icc a b)
private def per (g : Z → E) : Prop :=
  ∀ (u : ℝ) (Y : P) (k : ℤ × ℤ), g (u,Y+((k.1:ℝ),(k.2:ℝ))) = g (u,Y)
private noncomputable def total (M : ℝ) (v : P) (g : Z → E) (z : Z) :=
  ∫ t : ℝ, g (z + (t,(M*t) • v))

private theorem deriv_support {a b : ℝ} {g : Z → E} (hs : Function.support g ⊆ slab a b) :
    Function.support (fderiv ℝ g) ⊆ slab a b :=
  (support_fderiv_subset ℝ).trans (closure_minimal hs (isClosed_Icc.preimage continuous_fst))

private theorem deriv_per {g : Z → E} (hp : per g) : per (fderiv ℝ g) := by
  intro u Y k
  let w : Z := (0, ((k.1:ℝ),(k.2:ℝ)))
  have hgw : (fun p => g (p + w)) = g := by
    funext p
    change g (p.1 + 0, p.2 + ((k.1:ℝ), (k.2:ℝ))) = g p
    rw [add_zero]
    exact hp p.1 p.2 k
  have he : (u,Y) + w = (u,Y+((k.1:ℝ),(k.2:ℝ))) := by
    simp [w, Prod.mk_add_mk]
  rw [← he, ← fderiv_comp_add_right, hgw]

private theorem total_local {a b : ℝ} {g : Z → E} (hs : Function.support g ⊆ slab a b)
    (M : ℝ) (v : P) (z : Z) (A B : ℝ) (hu : A ≤ a - z.1) (hv : b - z.1 ≤ B) :
    total M v g z = ∫ t in Set.Icc A B, g (z + (t,(M*t) • v)) := by
  apply Eq.symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  by_contra h
  have hu' : a ≤ z.1 + t ∧ z.1 + t ≤ b := hs (show z + (t,(M*t) • v) ∈ Function.support g from h)
  exact ht ⟨by linarith, by linarith⟩
private theorem total_diff {a b : ℝ} {g : Z → E} (hs : Function.support g ⊆ slab a b)
    (hg : ContDiff ℝ ∞ g) (M : ℝ) (v : P) (z : Z) :
    HasFDerivAt (total M v g) (total M v (fderiv ℝ g) z) z := by
  let A := a - z.1 - 1
  let B := b - z.1 + 1
  let K := Set.Icc A B
  let F := fun (w : Z) (t : ℝ) => g (w + (t,(M*t) • v))
  have hf : HasFDerivAt (fun w => ∫ t in K, F w t)
      (∫ t in K, fderiv ℝ (fun w => F w t) z) z := by
    apply hasFDerivAt_integral_of_continuousOn_fderiv (F := F) (u := Set.univ)
      (k := K) univ_mem isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne (Set.Subset.refl _)
    · have hg' := hg.continuous
      unfold Function.uncurry F
      fun_prop
    · intro t _
      exact fun x _ => ((differentiableAt_comp_add_right _).mpr
        (hg.differentiable (by simp) _)).differentiableWithinAt
    · unfold F
      simp_rw [fderiv_comp_add_right]
      have hgd := hg.continuous_fderiv (by simp)
      fun_prop
  unfold F at hf
  simp_rw [fderiv_comp_add_right] at hf
  rw [total_local (deriv_support hs) M v z A B (by unfold A; linarith) (by unfold B; linarith)]
  refine hf.congr_of_eventuallyEq ?_
  have hN : {w : Z | w.1 ∈ Set.Ioo (z.1-1) (z.1+1)} ∈ 𝓝 z :=
    continuous_fst.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hN] with w hw
  change z.1-1 < w.1 ∧ w.1 < z.1+1 at hw
  exact total_local hs M v w A B (by unfold A; linarith) (by unfold B; linarith)

private theorem total_smooth {a b : ℝ} {g : Z → E} (hs : Function.support g ⊆ slab a b)
    (hg : ContDiff ℝ ∞ g) (M : ℝ) (v : P) :
    ContDiff ℝ ∞ (total M v g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (total M v g) from fun z =>
      (total_diff hs hg M v z).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (total_diff hs hg M v z).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (total M v g) = total M v (fderiv ℝ g) :=
      funext fun z => (total_diff hs hg M v z).fderiv
    rw [he]
    exact ih (deriv_support hs) (contDiff_infty_iff_fderiv.mp hg).2
private theorem total_bound {a b : ℝ} {g : Z → E} (hab : a ≤ b)
    (hs : Function.support g ⊆ slab a b) (hg : ContDiff ℝ ∞ g) (hp : per g) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ v : P, ∀ z : Z, ‖iteratedFDeriv ℝ n (total M v g) z‖ ≤ C := by
  induction n generalizing E with
  | zero =>
    obtain ⟨C,hC,h⟩ := day_slab_jet E g hg hp a b 0
    refine ⟨C * (b-a), mul_nonneg hC (sub_nonneg.mpr hab), ?_⟩
    intro M v z
    rw [norm_iteratedFDeriv_zero, total_local hs M v z _ _ le_rfl le_rfl]
    have hb : ∀ t ∈ Set.Icc (a-z.1) (b-z.1), ‖g (z + (t,(M*t) • v))‖ ≤ C := by
      intro t ht
      have hi : z.1+t ∈ Set.Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa only [norm_iteratedFDeriv_zero] using! h 0 le_rfl (z.1+t) hi (z.2+(M*t) • v)
    refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hb).trans ?_
    rw [Real.volume_real_Icc_of_le (show a-z.1 ≤ b-z.1 by linarith), sub_sub_sub_cancel_right]
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih (deriv_support hs) (contDiff_infty_iff_fderiv.mp hg).2 (deriv_per hp)
    refine ⟨C,hC,?_⟩
    intro M v z
    have he : fderiv ℝ (total M v g) = total M v (fderiv ℝ g) :=
      funext fun z => (total_diff hs hg M v z).fderiv
    rw [← norm_iteratedFDeriv_fderiv, he]
    exact h M v z

private theorem cutoff_support {a b : ℝ} {χ : ℝ → ℝ}
    (h₁ : ∀ u ≤ a, χ u = 0) (h₂ : ∀ u, b ≤ u → χ u = 1) :
    Function.support (fun z : Z => deriv χ z.1) ⊆ slab a b := by
  intro z hz
  change deriv χ z.1 ≠ 0 at hz
  constructor
  · by_contra! h
    have h' : χ =ᶠ[𝓝 z.1] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun u hu => h₁ u (show u < a from hu).le
    exact hz (h'.deriv_eq.trans (deriv_const _ _))
  · by_contra! h
    have h' : χ =ᶠ[𝓝 z.1] fun _ => 1 :=
      (eventually_gt_nhds h).mono fun u hu => h₂ u (show b < u from hu).le
    exact hz (h'.deriv_eq.trans (deriv_const _ _))

end AliasUniform
open AliasUniform

theorem Conjectures.Millennium.TransportAliasUniformJets : (by
  classical
  exact
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ [CompleteSpace E], let P := ℝ × ℝ
    let periodic := fun g : P → E => ∀ Y : P, ∀ k : ℤ × ℤ, g (Y+((k.1:ℝ),(k.2:ℝ))) = g Y
    let Z := ℝ × P
    let total := fun (M : ℝ) (v : P) (g : Z → E) (z : Z) =>
      ∫ t : ℝ, g (z + (t,(M*t) • v))
    ∀ a b : ℝ, ∀ g : Z → E, ∀ χ : ℝ → ℝ,
      a ≤ b → ContDiff ℝ ((⊤ : ENat) : WithTop ENat) χ → ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g →
      (∀ u : ℝ, periodic (fun Y => g (u,Y))) → Function.support g ⊆ Prod.fst ⁻¹' (Set.Icc a b) → 
      (∀ u ≤ a, χ u = 0) → (∀ u, b ≤ u → χ u = 1) → ∀ m : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ v : P, ∀ j ≤ m, ∀ z : Z,
        ‖iteratedFDeriv ℝ j (fun w : Z => deriv χ w.1 • total M v g w) z‖ ≤ C) := by
  intro E _ _ _
  dsimp only
  intro a b g χ hab hχ hg hp hs h₁ h₂ m
  let f : Z → ℝ := fun z => deriv χ z.1
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_infty_iff_deriv.mp hχ).2.comp contDiff_fst
  have hpf : per f := by intro u Y k; rfl
  obtain ⟨A,hA,hA'⟩ := day_slab_jet ℝ f hf hpf a b m
  have hsup : tsupport f ⊆ slab a b :=
    closure_minimal (cutoff_support h₁ h₂) (isClosed_Icc.preimage continuous_fst)
  have hAf (j : ℕ) (hj : j ≤ m) (z : Z) : ‖iteratedFDeriv ℝ j f z‖ ≤ A := by
    by_cases hz : z ∈ slab a b
    · exact hA' j hj z.1 hz z.2
    · have he : iteratedFDeriv ℝ j f z = 0 := by
        by_contra hn
        exact hz (hsup (support_iteratedFDeriv_subset j
          (show z ∈ Function.support (iteratedFDeriv ℝ j f) from hn)))
      rw [he, norm_zero]
      exact hA
  choose D hD hD' using (fun j => total_bound hab hs hg hp j)
  let B := fun j : ℕ => ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * D (j-i)
  let R := Finset.range (m+1)
  have hR : R.Nonempty := ⟨0, by simp [R]⟩
  refine ⟨max 0 (R.sup' hR B), le_max_left _ _, ?_⟩
  intro M v j hj z
  refine (norm_iteratedFDeriv_smul_le hf (total_smooth hs hg M v) z
    (n := j) (mod_cast le_top)).trans ?_
  refine le_trans (b := B j) ?_ ((Finset.le_sup' B (show j ∈ R from
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _))
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hAf i hi' z) (Nat.cast_nonneg _))
    (hD' (j-i) M v z) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hA)
