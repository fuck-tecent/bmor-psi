import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount

/- The rectangular argument principle below is from wdffdw07, goldbach-proofs
commit 1605cd7886489edb632714eac54445e747682373, file
AlpogeRouteRatiosSqrtRectangularArgumentPrincipleCount.lean, theorem
Conjectures.Goldbach.AlpogeRouteRatiosSqrtRectangularArgumentPrincipleCount.
The log-derivative reflection uses the DirichletBasics and DirichletCountIdentity
declarations in GmDirichletZeroCount.lean. The right-edge series comparison
adapts half_le_norm_LFunction_of_re_eq_three in
AlpogeRoutePostGrhPrimitiveMixedProjection/Proof.lean at f1816511. -/

section

/- The factorization and rectangular integrals adapt the work of lixiang90 in
RiemannZetaZeroCountingA, goldbach-proofs commit 4ad64638b. -/

open Complex Filter Topology Metric Set Real MeasureTheory

namespace RectangularArgumentCount

private lemma extract_zeros_from_finset (U : Set ℂ) (K : Set ℂ)
    (Z : Finset ℂ) (hZK : (Z : Set ℂ) ⊆ K) (n : ℕ) :
    ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f U →
      (∀ ρ ∈ K, f ρ = 0 → ρ ∈ Z) →
      (∀ ρ ∈ Z, ρ ∈ U ∧ analyticOrderAt f ρ ≠ ⊤) →
      (∑ ρ ∈ Z, analyticOrderNatAt f ρ) = n →
      ∃ (zs : List ℂ) (g : ℂ → ℂ),
        (∀ ρ ∈ zs, ρ ∈ K ∧ f ρ = 0) ∧
        zs.length = n ∧
        AnalyticOnNhd ℂ g U ∧
        (∀ ρ ∈ K, g ρ ≠ 0) ∧
        (∀ z : ℂ, f z = (zs.map (fun ρ ↦ z - ρ)).prod * g z) := by
  classical
  induction n with
  | zero =>
    intro f hf hKZ _ hsum
    refine ⟨[], f, fun _ h ↦ by simp at h, rfl, hf, fun ρ hρK h0 ↦ ?_, fun z ↦ by simp⟩
    have hρZ : ρ ∈ Z := hKZ ρ hρK h0
    have hord0 : analyticOrderNatAt f ρ = 0 := by
      have hle : analyticOrderNatAt f ρ ≤ ∑ u ∈ Z, analyticOrderNatAt f u :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hρZ
      omega
    have htop := (by assumption : ∀ u ∈ Z, u ∈ U ∧ analyticOrderAt f u ≠ ⊤) ρ hρZ
    have hord_eq0 : analyticOrderAt f ρ = 0 := by
      rw [← Nat.cast_analyticOrderNatAt htop.2, hord0]; rfl
    exact ((hf ρ htop.1).analyticOrderAt_eq_zero.mp hord_eq0) h0
  | succ n ih =>
    intro f hf hKZ hU hsum
    have hpos_sum : 0 < ∑ ρ ∈ Z, analyticOrderNatAt f ρ := by omega
    obtain ⟨a, haZ, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
    have haK : a ∈ K := hZK haZ
    have ha0 : f a = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero ha_pos
    let g₁ : ℂ → ℂ := dslope f a
    have hg₁_an : AnalyticOnNhd ℂ g₁ U := hf.dslope a
    have hfac : ∀ z : ℂ, f z = (z - a) * g₁ z := fun z ↦ by
      simpa [smul_eq_mul] using (sub_smul_dslope_of_zero ha0 z).symm
    have hg₁_KZ : ∀ ρ ∈ K, g₁ ρ = 0 → ρ ∈ Z := fun ρ hρK h0 ↦
      hKZ ρ hρK (by rw [hfac ρ, h0, mul_zero])
    have hg₁_ord_all : ∀ ρ ∈ Z,
        ρ ∈ U ∧ analyticOrderAt g₁ ρ ≠ ⊤ ∧
          (ρ = a → analyticOrderNatAt f ρ = analyticOrderNatAt g₁ ρ + 1) ∧
          (ρ ≠ a → analyticOrderNatAt f ρ = analyticOrderNatAt g₁ ρ) := by
      intro ρ hρZ
      obtain ⟨hρU, htop⟩ := hU ρ hρZ
      have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - a) ρ := by fun_prop
      have hg₁_at : AnalyticAt ℂ g₁ ρ := hg₁_an ρ hρU
      have hfeq : f = (fun z : ℂ ↦ z - a) * g₁ := funext hfac
      have hord_mul : analyticOrderAt f ρ =
          analyticOrderAt (fun z : ℂ ↦ z - a) ρ + analyticOrderAt g₁ ρ := by
        rw [hfeq]; exact analyticOrderAt_mul hlin_an hg₁_at
      have hg₁_top : analyticOrderAt g₁ ρ ≠ ⊤ := by
        intro h
        rw [h, add_top] at hord_mul
        exact htop hord_mul
      refine ⟨hρU, hg₁_top, fun hEq ↦ ?_, fun hNe ↦ ?_⟩
      · subst hEq
        have hlin_ord : analyticOrderAt (fun z : ℂ ↦ z - ρ) ρ = 1 := by
          have h1 : AnalyticAt ℂ (fun z : ℂ ↦ z - ρ) ρ := by fun_prop
          exact h1.analyticOrderAt_eq_natCast.mpr
            ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
              Filter.Eventually.of_forall fun z ↦ by simp⟩
        rw [hlin_ord] at hord_mul
        have hcast : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) =
            ((analyticOrderNatAt g₁ ρ + 1 : ℕ) : ℕ∞) := by
          push_cast
          rw [Nat.cast_analyticOrderNatAt htop, Nat.cast_analyticOrderNatAt hg₁_top, hord_mul, add_comm]
        exact Nat.cast_injective hcast
      · have hlin_ord : analyticOrderAt (fun z : ℂ ↦ z - a) ρ = 0 :=
          hlin_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hNe)
        rw [hlin_ord, zero_add] at hord_mul
        have hcast : ((analyticOrderNatAt f ρ : ℕ) : ℕ∞) = ((analyticOrderNatAt g₁ ρ : ℕ) : ℕ∞) := by
          rw [Nat.cast_analyticOrderNatAt htop, Nat.cast_analyticOrderNatAt hg₁_top, hord_mul]
        exact Nat.cast_injective hcast
    have hg₁_sum : ∑ ρ ∈ Z, analyticOrderNatAt g₁ ρ = n := by
      have hsplit : ∑ ρ ∈ Z, analyticOrderNatAt f ρ =
          ∑ ρ ∈ Z, (analyticOrderNatAt g₁ ρ + if ρ = a then 1 else 0) := by
        refine Finset.sum_congr rfl fun ρ hρZ ↦ ?_
        split_ifs with hEq
        · rw [(hg₁_ord_all ρ hρZ).2.2.1 hEq]
        · rw [(hg₁_ord_all ρ hρZ).2.2.2 hEq, add_zero]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsplit
      split_ifs at hsplit
      omega
    obtain ⟨zs', g, hzs'_prop, hzs'_len, hg_an, hg_ne, hprod'⟩ :=
      ih g₁ hg₁_an hg₁_KZ (fun ρ hρZ ↦ ⟨(hg₁_ord_all ρ hρZ).1, (hg₁_ord_all ρ hρZ).2.1⟩) hg₁_sum
    refine ⟨a :: zs', g, fun ρ hρ ↦ ?_, by simp [hzs'_len], hg_an, hg_ne, fun z ↦ ?_⟩
    · rcases List.mem_cons.mp hρ with rfl | hmem
      · exact ⟨haK, ha0⟩
      · obtain ⟨hK, hg10⟩ := hzs'_prop ρ hmem
        exact ⟨hK, by rw [hfac ρ, hg10, mul_zero]⟩
    · rw [List.map_cons, List.prod_cons, hfac z, hprod' z]
      ring

private lemma continuousOn_one_div_horiz (y₀ : ℝ) (ρ : ℂ) (hne : y₀ - ρ.im ≠ 0) (s : Set ℝ) :
    ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (y₀ : ℂ) * I - ρ)) s := by
  have hden : Continuous fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I - ρ :=
    (Complex.continuous_ofReal.add continuous_const).sub continuous_const
  have hne' : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I - ρ ≠ 0 := fun x h0 ↦ by
    have := congrArg Complex.im (sub_eq_zero.mp h0)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add] at this
    exact hne (sub_eq_zero.mpr this)
  exact (continuous_const.div hden hne').continuousOn

private lemma continuousOn_one_div_vert (x₀ : ℝ) (ρ : ℂ) (hne : x₀ - ρ.re ≠ 0) (s : Set ℝ) :
    ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((x₀ : ℂ) + (y : ℂ) * I - ρ)) s := by
  have hden : Continuous fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * I - ρ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
  have hne' : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I - ρ ≠ 0 := fun y h0 ↦ by
    have := congrArg Complex.re (sub_eq_zero.mp h0)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at this
    exact hne (sub_eq_zero.mpr this)
  exact (continuous_const.div hden hne').continuousOn

private noncomputable def rectEdgeHorizAnti (y₀ : ℝ) (u : ℝ) : ℂ :=
  ((1 / 2 * Real.log (u ^ 2 + y₀ ^ 2) : ℝ) : ℂ) - I * ((Real.arctan (u / y₀) : ℝ) : ℂ)

private noncomputable def rectEdgeVertAnti (u₀ : ℝ) (v : ℝ) : ℂ :=
  ((1 / 2 * Real.log (u₀ ^ 2 + v ^ 2) : ℝ) : ℂ) + I * ((Real.arctan (v / u₀) : ℝ) : ℂ)

private lemma hasDerivAt_rectEdgeHorizAnti {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (u : ℝ) :
    HasDerivAt (rectEdgeHorizAnti y₀) (1 / ((u : ℂ) + (y₀ : ℂ) * I)) u := by
  have hden_pos : 0 < u ^ 2 + y₀ ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (t ^ 2 + y₀ ^ 2))
      (u / (u ^ 2 + y₀ ^ 2)) u := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y₀ ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).add_const (y₀ ^ 2))
    have hlog := hsq.log hden_pos.ne'
    exact (hlog.const_mul (1 / 2 : ℝ)).congr_deriv (by
      field_simp [hden_pos.ne'])
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y₀)) (y₀ / (u ^ 2 + y₀ ^ 2)) u := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / y₀) (1 / y₀) u := by
      simpa using (hasDerivAt_id u).div_const y₀
    have harc := (Real.hasDerivAt_arctan (u / y₀)).comp u hdiv
    refine harc.congr_deriv ?_
    field_simp [hy₀, hden_pos.ne']
    ring
  have hc : HasDerivAt (rectEdgeHorizAnti y₀)
      (((u / (u ^ 2 + y₀ ^ 2) : ℝ) : ℂ) - I * ((y₀ / (u ^ 2 + y₀ ^ 2) : ℝ) : ℂ)) u :=
    (h1.ofReal_comp).sub ((h2.ofReal_comp).const_mul I)
  refine hc.congr_deriv ?_
  have hden_c : ((u : ℂ) + (y₀ : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hy₀ this
  have hden2_c : ((u : ℂ) ^ 2 + (y₀ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_pos.ne'
  push_cast
  field_simp [hden_c, hden2_c]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma hasDerivAt_rectEdgeVertAnti {u₀ : ℝ} (hu₀ : u₀ ≠ 0) (v : ℝ) :
    HasDerivAt (rectEdgeVertAnti u₀) (I / ((u₀ : ℂ) + (v : ℂ) * I)) v := by
  have hden_pos : 0 < u₀ ^ 2 + v ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (u₀ ^ 2 + t ^ 2))
      (v / (u₀ ^ 2 + v ^ 2)) v := by
    have hsq : HasDerivAt (fun t : ℝ ↦ u₀ ^ 2 + t ^ 2) (2 * v) v := by
      simpa using ((hasDerivAt_pow 2 v).const_add (u₀ ^ 2))
    have hlog := hsq.log hden_pos.ne'
    exact (hlog.const_mul (1 / 2 : ℝ)).congr_deriv (by
      field_simp [hden_pos.ne'])
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / u₀)) (u₀ / (u₀ ^ 2 + v ^ 2)) v := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / u₀) (1 / u₀) v := by
      simpa using (hasDerivAt_id v).div_const u₀
    have harc := (Real.hasDerivAt_arctan (v / u₀)).comp v hdiv
    refine harc.congr_deriv ?_
    field_simp [hu₀, hden_pos.ne']
  have hc : HasDerivAt (rectEdgeVertAnti u₀)
      (((v / (u₀ ^ 2 + v ^ 2) : ℝ) : ℂ) + I * ((u₀ / (u₀ ^ 2 + v ^ 2) : ℝ) : ℂ)) v :=
    (h1.ofReal_comp).add ((h2.ofReal_comp).const_mul I)
  refine hc.congr_deriv ?_
  have hden_c : ((u₀ : ℂ) + (v : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hu₀ this
  have hden2_c : ((u₀ : ℂ) ^ 2 + (v : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden_pos.ne'
  push_cast
  field_simp [hden_c, hden2_c]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma arctan_div_add_arctan_div_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.arctan (p / q) + Real.arctan (q / p) = Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (div_pos hq hp)
  rw [inv_div] at h
  linarith

private lemma integral_boundary_rect_inv_sub {a b c d : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ)) -
      (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ)) +
      I * (∫ y in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ)) -
      I * (∫ y in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ)) =
      2 * Real.pi * I := by
  let x₀ := ρ.re
  let y₀ := ρ.im
  have hc_ne : c - y₀ ≠ 0 := sub_ne_zero.mpr hc.ne
  have hd_ne : d - y₀ ≠ 0 := sub_ne_zero.mpr hd.ne'
  have ha_ne : a - x₀ ≠ 0 := sub_ne_zero.mpr ha.ne
  have hb_ne : b - x₀ ≠ 0 := sub_ne_zero.mpr hb.ne'
  have heval_bot : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ) =
      rectEdgeHorizAnti (c - y₀) (b - x₀) - rectEdgeHorizAnti (c - y₀) (a - x₀) := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ rectEdgeHorizAnti (c - y₀) (t - x₀))
          ((1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ)) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hc' := (hasDerivAt_rectEdgeHorizAnti hc_ne (x - x₀)).scomp x hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((x - x₀ : ℝ) : ℂ) + ((c - y₀ : ℝ) : ℂ) * I =
          (x : ℂ) + (c : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq]
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))
        (Set.uIcc a b) :=
      continuousOn_one_div_horiz c ρ hc_ne (Set.uIcc a b)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have heval_top : ∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ) =
      rectEdgeHorizAnti (d - y₀) (b - x₀) - rectEdgeHorizAnti (d - y₀) (a - x₀) := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ rectEdgeHorizAnti (d - y₀) (t - x₀))
          ((1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ)) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
      have hc' := (hasDerivAt_rectEdgeHorizAnti hd_ne (x - x₀)).scomp x hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((x - x₀ : ℝ) : ℂ) + ((d - y₀ : ℝ) : ℂ) * I =
          (x : ℂ) + (d : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq]
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))
        (Set.uIcc a b) :=
      continuousOn_one_div_horiz d ρ hd_ne (Set.uIcc a b)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have heval_right : I * ∫ y in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ) =
      rectEdgeVertAnti (b - x₀) (d - y₀) - rectEdgeVertAnti (b - x₀) (c - y₀) := by
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ ↦ rectEdgeVertAnti (b - x₀) (t - y₀))
          (I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))) y := by
      intro y _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - y₀) 1 y := (hasDerivAt_id y).sub_const y₀
      have hc' := (hasDerivAt_rectEdgeVertAnti hb_ne (y - y₀)).scomp y hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((b - x₀ : ℝ) : ℂ) + ((y - y₀ : ℝ) : ℂ) * I =
          (b : ℂ) + (y : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq, mul_one_div]
    have hcont : ContinuousOn (fun y : ℝ ↦ I * ((1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ)))
        (Set.uIcc c d) :=
      continuousOn_const.mul (continuousOn_one_div_vert b ρ hb_ne (Set.uIcc c d))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rwa [intervalIntegral.integral_const_mul] at hint
  have heval_left : I * ∫ y in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ) =
      rectEdgeVertAnti (a - x₀) (d - y₀) - rectEdgeVertAnti (a - x₀) (c - y₀) := by
    have hderiv : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun t : ℝ ↦ rectEdgeVertAnti (a - x₀) (t - y₀))
          (I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))) y := by
      intro y _
      have hsub : HasDerivAt (fun t : ℝ ↦ t - y₀) 1 y := (hasDerivAt_id y).sub_const y₀
      have hc' := (hasDerivAt_rectEdgeVertAnti ha_ne (y - y₀)).scomp y hsub
      refine hc'.congr_deriv ?_
      have hz_eq : ((a - x₀ : ℝ) : ℂ) + ((y - y₀ : ℝ) : ℂ) * I =
          (a : ℂ) + (y : ℂ) * I - ρ := by
        apply Complex.ext <;> simp [x₀, y₀]
      rw [one_smul, hz_eq, mul_one_div]
    have hcont : ContinuousOn (fun y : ℝ ↦ I * ((1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ)))
        (Set.uIcc c d) :=
      continuousOn_const.mul (continuousOn_one_div_vert a ρ ha_ne (Set.uIcc c d))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rwa [intervalIntegral.integral_const_mul] at hint
  rw [heval_bot, heval_top, heval_right, heval_left]
  unfold rectEdgeHorizAnti rectEdgeVertAnti
  have hreal_sq : ∀ p q : ℝ, p ^ 2 + q ^ 2 = q ^ 2 + p ^ 2 := fun p q ↦ add_comm _ _
  have hc1 : Real.arctan ((b - x₀) / (y₀ - c)) + Real.arctan ((y₀ - c) / (b - x₀)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr hb) (sub_pos.mpr hc)
  have hc2 : Real.arctan ((d - y₀) / (b - x₀)) + Real.arctan ((b - x₀) / (d - y₀)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr hd) (sub_pos.mpr hb)
  have hc3 : Real.arctan ((x₀ - a) / (d - y₀)) + Real.arctan ((d - y₀) / (x₀ - a)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr ha) (sub_pos.mpr hd)
  have hc4 : Real.arctan ((y₀ - c) / (x₀ - a)) + Real.arctan ((x₀ - a) / (y₀ - c)) = Real.pi / 2 :=
    arctan_div_add_arctan_div_inv (sub_pos.mpr hc) (sub_pos.mpr ha)
  have harc_sum :
      -Real.arctan ((b - x₀) / (c - y₀)) + Real.arctan ((a - x₀) / (c - y₀)) +
        Real.arctan ((b - x₀) / (d - y₀)) - Real.arctan ((a - x₀) / (d - y₀)) +
        Real.arctan ((d - y₀) / (b - x₀)) - Real.arctan ((c - y₀) / (b - x₀)) -
        Real.arctan ((d - y₀) / (a - x₀)) + Real.arctan ((c - y₀) / (a - x₀)) =
      2 * Real.pi := by
    rw [show c - y₀ = -(y₀ - c) by ring, show a - x₀ = -(x₀ - a) by ring]
    simp only [div_neg, neg_div, neg_neg, Real.arctan_neg]
    linarith [hc1, hc2, hc3, hc4]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, mul_one, sub_zero, add_zero]
    rw [hreal_sq (b - x₀) (d - y₀), hreal_sq (b - x₀) (c - y₀),
      hreal_sq (a - x₀) (d - y₀), hreal_sq (a - x₀) (c - y₀)]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat,
      one_mul, mul_zero, add_zero, mul_one, zero_add, sub_zero, zero_mul]
    linarith [harc_sum]

private lemma continuousOn_list_sum_inv_sub (s : Set ℝ) (l : List ℂ) (p : ℝ → ℂ)
    (hp : ContinuousOn p s) (hp_ne : ∀ t ∈ s, ∀ r ∈ l, p t ≠ r) :
    ContinuousOn (fun t : ℝ ↦ (l.map (fun r ↦ (1 : ℂ) / (p t - r))).sum) s := by
  induction l with
  | nil => simp; exact continuousOn_const
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuousOn_const.div (hp.sub continuousOn_const) fun t ht h0 ↦
      hp_ne t ht r List.mem_cons_self (sub_eq_zero.mp h0)).add
      (ih fun t ht r' hr' ↦ hp_ne t ht r' (List.mem_cons_of_mem _ hr'))

private lemma rectangle_log_derivative {f : ℂ → ℂ}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : AnalyticOnNhd ℂ f (Set.Icc a b ×ℂ Set.Icc c d))
    (horder : ∀ w ∈ Set.Icc a b ×ℂ Set.Icc c d, analyticOrderAt f w ≠ ⊤)
    (Z : Finset ℂ) (hZ_int : ∀ ρ ∈ Z, ρ.re ∈ Set.Ioo a b ∧ ρ.im ∈ Set.Ioo c d)
    (hZ_all : ∀ w ∈ Set.Icc a b ×ℂ Set.Icc c d, f w = 0 → w ∈ Z) :
    (∫ x in a..b, deriv f ((x : ℂ) + (c : ℂ) * I) / f ((x : ℂ) + (c : ℂ) * I)) -
      (∫ x in a..b, deriv f ((x : ℂ) + (d : ℂ) * I) / f ((x : ℂ) + (d : ℂ) * I)) +
      I * (∫ y in c..d, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in c..d, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I)) =
      2 * Real.pi * I * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) := by
  let K : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
  have hZK : (Z : Set ℂ) ⊆ K := fun ρ hρ ↦ by
    have hi := hZ_int ρ hρ
    exact ⟨Set.Ioo_subset_Icc_self hi.1, Set.Ioo_subset_Icc_self hi.2⟩
  obtain ⟨zs, g, hzs_prop, hzs_len, hg_an, hg_ne, hprod⟩ :=
    extract_zeros_from_finset K K Z hZK (∑ ρ ∈ Z, analyticOrderNatAt f ρ) f hf
      hZ_all (fun ρ hρ ↦ ⟨hZK hρ, horder ρ (hZK hρ)⟩) rfl
  have hK_eq : Set.uIcc a b ×ℂ Set.uIcc c d = K := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le hcd.le]
  have hg_ld_diff : DifferentiableOn ℂ (fun w : ℂ ↦ deriv g w / g w) K := by
    intro w hw
    have hg_deriv_diff : DifferentiableAt ℂ (deriv g) w :=
      ((hg_an w hw).deriv).differentiableAt
    exact (hg_deriv_diff.div (hg_an w hw).differentiableAt (hg_ne w hw)).differentiableWithinAt
  have hg_rect_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w ↦ deriv g w / g w) ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
    (by simpa [hK_eq] using hg_ld_diff)
  have hrect_g :
      (∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I)) = 0 := by
    simpa [smul_eq_mul] using hg_rect_zero
  have hld_split : ∀ w ∈ K, (∀ ρ ∈ zs, w ≠ ρ) → g w ≠ 0 →
      deriv f w / f w = (zs.map (fun ρ ↦ (1 : ℂ) / (w - ρ))).sum + deriv g w / g w := by
    intro w hw hw_ne hgw
    have hf_eq : f = fun z ↦ (zs.map (fun ρ ↦ z - ρ)).prod * g z := funext hprod
    have hP_ld : ∀ (l : List ℂ), (∀ ρ ∈ l, w ≠ ρ) →
        HasDerivAt (fun z : ℂ ↦ (l.map (fun ρ ↦ z - ρ)).prod)
          ((l.map (fun ρ ↦ w - ρ)).prod * (l.map (fun ρ ↦ (1 : ℂ) / (w - ρ))).sum) w ∧
          (l.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
      intro l hl
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.sum_nil, mul_zero, ne_eq, one_ne_zero,
          not_false_eq_true, and_true]
        exact hasDerivAt_const w (1 : ℂ)
      | cons ρ l ih =>
        obtain ⟨ih_d, ih_ne⟩ := ih fun r hr ↦ hl r (List.mem_cons_of_mem ρ hr)
        have hwρ : w - ρ ≠ 0 := sub_ne_zero.mpr (hl ρ (List.mem_cons_self))
        have hd1 : HasDerivAt (fun z : ℂ ↦ z - ρ) 1 w := (hasDerivAt_id w).sub_const ρ
        have hmul := hd1.mul ih_d
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        refine ⟨hmul.congr_deriv ?_, mul_ne_zero hwρ ih_ne⟩
        field_simp [hwρ, ih_ne]
    obtain ⟨hPd, hPne⟩ := hP_ld zs hw_ne
    have hfg := hPd.mul (hg_an w hw).differentiableAt.hasDerivAt
    have hf_deriv : deriv f w =
        ((zs.map (fun ρ ↦ w - ρ)).prod * (zs.map (fun ρ ↦ (1 : ℂ) / (w - ρ))).sum) * g w +
          (zs.map (fun ρ ↦ w - ρ)).prod * deriv g w := by
      rw [hf_eq]
      exact hfg.deriv
    rw [hf_deriv, hprod w]
    field_simp [hPne, hgw]
  have hzs_int : ∀ ρ ∈ zs, ρ.re ∈ Set.Ioo a b ∧ ρ.im ∈ Set.Ioo c d := by
    intro ρ hρ
    obtain ⟨hK, hf0⟩ := hzs_prop ρ hρ
    exact hZ_int ρ (hZ_all ρ hK hf0)
  have hzs_avoid : ∀ w : ℂ, ¬ (w.re ∈ Set.Ioo a b ∧ w.im ∈ Set.Ioo c d) →
      ∀ ρ ∈ zs, w ≠ ρ := by
    intro w hw ρ hρ heq
    subst heq
    exact hw (hzs_int w hρ)
  have hbot_avoid : ∀ x ∈ Set.uIcc a b, ∀ ρ ∈ zs, (x : ℂ) + (c : ℂ) * I ≠ ρ := by
    intro x _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have htop_avoid : ∀ x ∈ Set.uIcc a b, ∀ ρ ∈ zs, (x : ℂ) + (d : ℂ) * I ≠ ρ := by
    intro x _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have hright_avoid : ∀ y ∈ Set.uIcc c d, ∀ ρ ∈ zs, (b : ℂ) + (y : ℂ) * I ≠ ρ := by
    intro y _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have hleft_avoid : ∀ y ∈ Set.uIcc c d, ∀ ρ ∈ zs, (a : ℂ) + (y : ℂ) * I ≠ ρ := by
    intro y _ ρ hρ
    exact hzs_avoid _ (fun h ↦ by simp at h) ρ hρ
  have hbot_K : ∀ x ∈ Set.uIcc a b, ((x : ℂ) + (c : ℂ) * I) ∈ K := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact ⟨by simpa using hx, by simpa using hcd.le⟩
  have htop_K : ∀ x ∈ Set.uIcc a b, ((x : ℂ) + (d : ℂ) * I) ∈ K := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact ⟨by simpa using hx, by simpa using hcd.le⟩
  have hright_K : ∀ y ∈ Set.uIcc c d, ((b : ℂ) + (y : ℂ) * I) ∈ K := by
    intro y hy
    rw [Set.uIcc_of_le hcd.le] at hy
    exact ⟨by simpa using hab.le, by simpa using hy⟩
  have hleft_K : ∀ y ∈ Set.uIcc c d, ((a : ℂ) + (y : ℂ) * I) ∈ K := by
    intro y hy
    rw [Set.uIcc_of_le hcd.le] at hy
    exact ⟨by simpa using hab.le, by simpa using hy⟩
  have hsum_rect : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ.re ∈ Set.Ioo a b ∧ ρ.im ∈ Set.Ioo c d) →
      (∫ x in a..b, (l.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) -
        (∫ x in a..b, (l.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
        I * (∫ y in c..d, (l.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) -
        I * (∫ y in c..d, (l.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum) =
        2 * Real.pi * I * (l.length : ℂ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons ρ l ih =>
      have hρ := hl ρ (List.mem_cons_self)
      have ihl := ih fun r hr ↦ hl r (List.mem_cons_of_mem ρ hr)
      have hc_term : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))
          (Set.uIcc a b) :=
        continuousOn_one_div_horiz c ρ (sub_ne_zero.mpr hρ.2.1.ne) (Set.uIcc a b)
      have hd_term : ContinuousOn (fun x : ℝ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))
          (Set.uIcc a b) :=
        continuousOn_one_div_horiz d ρ (sub_ne_zero.mpr hρ.2.2.ne') (Set.uIcc a b)
      have hb_term : ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))
          (Set.uIcc c d) :=
        continuousOn_one_div_vert b ρ (sub_ne_zero.mpr hρ.1.2.ne') (Set.uIcc c d)
      have ha_term : ContinuousOn (fun y : ℝ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))
          (Set.uIcc c d) :=
        continuousOn_one_div_vert a ρ (sub_ne_zero.mpr hρ.1.1.ne) (Set.uIcc c d)
      have hlist_cont : ∀ (s : Set ℝ) (m : List ℂ) (g1 : ℂ → ℝ → ℂ),
          (∀ r ∈ m, ContinuousOn (fun t : ℝ ↦ (1 : ℂ) / (g1 r t)) s) →
          ContinuousOn (fun t : ℝ ↦ (m.map (fun r ↦ (1 : ℂ) / (g1 r t))).sum) s := by
        intro s m g1 hg1
        induction m with
        | nil => simp; exact continuousOn_const
        | cons r' l' ihl' =>
          simp only [List.map_cons, List.sum_cons]
          exact (hg1 r' List.mem_cons_self).add
            (ihl' fun u hu ↦ hg1 u (List.mem_cons_of_mem r' hu))
      have hcl_bot : ContinuousOn (fun x : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - r))).sum) (Set.uIcc a b) :=
        hlist_cont (Set.uIcc a b) l (fun r x ↦ (x : ℂ) + (c : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_horiz c r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).2.1.ne)
            (Set.uIcc a b)
      have hcl_top : ContinuousOn (fun x : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - r))).sum) (Set.uIcc a b) :=
        hlist_cont (Set.uIcc a b) l (fun r x ↦ (x : ℂ) + (d : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_horiz d r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).2.2.ne')
            (Set.uIcc a b)
      have hcl_right : ContinuousOn (fun y : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - r))).sum) (Set.uIcc c d) :=
        hlist_cont (Set.uIcc c d) l (fun r y ↦ (b : ℂ) + (y : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_vert b r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).1.2.ne')
            (Set.uIcc c d)
      have hcl_left : ContinuousOn (fun y : ℝ ↦
          (l.map (fun r ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - r))).sum) (Set.uIcc c d) :=
        hlist_cont (Set.uIcc c d) l (fun r y ↦ (a : ℂ) + (y : ℂ) * I - r) fun r hr ↦
          continuousOn_one_div_vert a r (sub_ne_zero.mpr (hl r (List.mem_cons_of_mem ρ hr)).1.1.ne)
            (Set.uIcc c d)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [intervalIntegral.integral_add hc_term.intervalIntegrable hcl_bot.intervalIntegrable,
        intervalIntegral.integral_add hd_term.intervalIntegrable hcl_top.intervalIntegrable,
        intervalIntegral.integral_add hb_term.intervalIntegrable hcl_right.intervalIntegrable,
        intervalIntegral.integral_add ha_term.intervalIntegrable hcl_left.intervalIntegrable]
      have hρ_rect := integral_boundary_rect_inv_sub hρ.1.1 hρ.1.2 hρ.2.1 hρ.2.2
      calc
        _ = ((∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ)) -
              (∫ x in a..b, (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ)) +
              I * (∫ y in c..d, (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ)) -
              I * (∫ y in c..d, (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))) +
            ((∫ x in a..b, (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - r))).sum) -
              (∫ x in a..b, (l.map (fun r ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - r))).sum) +
              I * (∫ y in c..d, (l.map (fun r ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - r))).sum) -
              I * (∫ y in c..d, (l.map (fun r ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - r))).sum)) := by
          ring
        _ = 2 * Real.pi * I + 2 * Real.pi * I * (l.length : ℂ) := by rw [hρ_rect, ihl]
        _ = 2 * Real.pi * I * ((l.length : ℂ) + 1) := by ring
  have hcont_sum_edge : ∀ (p : ℝ → ℂ) (t₁ t₂ : ℝ), ContinuousOn p (Set.uIcc t₁ t₂) →
      (∀ t ∈ Set.uIcc t₁ t₂, ∀ ρ ∈ zs, p t ≠ ρ) →
      IntervalIntegrable (fun t : ℝ ↦ (zs.map (fun ρ ↦ (1 : ℂ) / (p t - ρ))).sum) volume t₁ t₂ :=
    fun p t₁ t₂ hp hp_ne ↦ (continuousOn_list_sum_inv_sub (Set.uIcc t₁ t₂) zs p hp hp_ne).intervalIntegrable
  have hg_cont_edge : ∀ (p : ℝ → ℂ) (t₁ t₂ : ℝ), ContinuousOn p (Set.uIcc t₁ t₂) →
      Set.MapsTo p (Set.uIcc t₁ t₂) K →
      IntervalIntegrable (fun t : ℝ ↦ deriv g (p t) / g (p t)) volume t₁ t₂ := by
    intro p t₁ t₂ hp hmaps
    have hdg_cont : ContinuousOn (deriv g) K := fun w hw ↦
      (hg_an w hw).deriv.continuousAt.continuousWithinAt
    exact ((hdg_cont.comp hp hmaps).div (hg_an.continuousOn.comp hp hmaps)
      (fun t ht ↦ hg_ne _ (hmaps ht))).intervalIntegrable
  have hp_bot : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * I) (Set.uIcc a b) :=
    Complex.continuous_ofReal.continuousOn.add continuousOn_const
  have hp_top : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (d : ℂ) * I) (Set.uIcc a b) :=
    Complex.continuous_ofReal.continuousOn.add continuousOn_const
  have hp_right : ContinuousOn (fun y : ℝ ↦ (b : ℂ) + (y : ℂ) * I) (Set.uIcc c d) :=
    continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hp_left : ContinuousOn (fun y : ℝ ↦ (a : ℂ) + (y : ℂ) * I) (Set.uIcc c d) :=
    continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hbot_eq : ∫ x in a..b, deriv f ((x : ℂ) + (c : ℂ) * I) / f ((x : ℂ) + (c : ℂ) * I) =
      (∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) +
        (∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ a b hp_bot hbot_avoid) (hg_cont_edge _ a b hp_bot hbot_K)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact hld_split _ (hbot_K x hx) (hbot_avoid x hx) (hg_ne _ (hbot_K x hx))
  have htop_eq : ∫ x in a..b, deriv f ((x : ℂ) + (d : ℂ) * I) / f ((x : ℂ) + (d : ℂ) * I) =
      (∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
        (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ a b hp_top htop_avoid) (hg_cont_edge _ a b hp_top htop_K)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact hld_split _ (htop_K x hx) (htop_avoid x hx) (hg_ne _ (htop_K x hx))
  have hright_eq : ∫ y in c..d, deriv f ((b : ℂ) + (y : ℂ) * I) / f ((b : ℂ) + (y : ℂ) * I) =
      (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) +
        (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ c d hp_right hright_avoid) (hg_cont_edge _ c d hp_right hright_K)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    exact hld_split _ (hright_K y hy) (hright_avoid y hy) (hg_ne _ (hright_K y hy))
  have hleft_eq : ∫ y in c..d, deriv f ((a : ℂ) + (y : ℂ) * I) / f ((a : ℂ) + (y : ℂ) * I) =
      (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum) +
        (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add
      (hcont_sum_edge _ c d hp_left hleft_avoid) (hg_cont_edge _ c d hp_left hleft_K)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    exact hld_split _ (hleft_K y hy) (hleft_avoid y hy) (hg_ne _ (hleft_K y hy))
  rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
  have hcombine :
      ((∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) +
          (∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I))) -
        ((∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
          (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I))) +
        I * ((∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) +
          (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I))) -
        I * ((∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum) +
          (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I))) =
      ((∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (c : ℂ) * I - ρ))).sum) -
        (∫ x in a..b, (zs.map (fun ρ ↦ (1 : ℂ) / ((x : ℂ) + (d : ℂ) * I - ρ))).sum) +
        I * (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((b : ℂ) + (y : ℂ) * I - ρ))).sum) -
        I * (∫ y in c..d, (zs.map (fun ρ ↦ (1 : ℂ) / ((a : ℂ) + (y : ℂ) * I - ρ))).sum)) +
      ((∫ x in a..b, deriv g ((x : ℂ) + (c : ℂ) * I) / g ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x in a..b, deriv g ((x : ℂ) + (d : ℂ) * I) / g ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y in c..d, deriv g ((b : ℂ) + (y : ℂ) * I) / g ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y in c..d, deriv g ((a : ℂ) + (y : ℂ) * I) / g ((a : ℂ) + (y : ℂ) * I))) := by
    ring
  rw [hcombine, hsum_rect zs hzs_int, hrect_g, add_zero, hzs_len, Nat.cast_sum]


end RectangularArgumentCount

theorem GoldbachParity.Rectangle.count : (by
  classical
  exact
    let z := fun (x y : ℝ) => (x : ℂ)+(y : ℂ)*Complex.I
    let closed := fun (a b l h : ℝ) =>
      {w : ℂ | w.re ∈ Set.Icc a b ∧ w.im ∈ Set.Icc l h}
    let inside := fun (a b l h : ℝ) =>
      {w : ℂ | w.re ∈ Set.Ioo a b ∧ w.im ∈ Set.Ioo l h}
    let logDer := fun (f : ℂ → ℂ) (w : ℂ) => deriv f w/f w
    let countIntegral := fun (f : ℂ → ℂ) (a b l h : ℝ) =>
      ((∫ x in a..b, logDer f (z x l))+
       Complex.I*(∫ y in l..h, logDer f (z b y))-
       (∫ x in a..b, logDer f (z x h))-
       Complex.I*(∫ y in l..h, logDer f (z a y)))/(2*(Real.pi : ℂ)*Complex.I)
    ∀ (f : ℂ → ℂ) (a b l h : ℝ), a < b → l < h →
      AnalyticOnNhd ℂ f (closed a b l h) →
      (∀ w ∈ closed a b l h, w ∉ inside a b l h → f w ≠ 0) →
      let zeros := {w ∈ inside a b l h | f w = 0}
      ∃ ws : Finset ℂ, (↑ws : Set ℂ) = zeros ∧
        countIntegral f a b l h =
          ∑ w ∈ ws, ((analyticOrderAt f w).toNat : ℂ)) := by
  classical
  dsimp only
  intro f a b l h hab hlh hf hbdy
  let K : Set ℂ := Set.Icc a b ×ℂ Set.Icc l h
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo l h
  let w₀ : ℂ := (a : ℂ) + (l : ℂ) * I
  change AnalyticOnNhd ℂ f K at hf
  change ∀ w ∈ K, w ∉ U → f w ≠ 0 at hbdy
  have hcorner : w₀ ∈ K := ⟨by simp [w₀, hab.le], by simp [w₀, hlh.le]⟩
  have hcorner_edge : w₀ ∉ U := by
    intro hw
    have ha : a ∈ Ioo a b := by simpa [w₀] using hw.1
    exact (lt_irrefl a) ha.1
  have hconv : Convex ℝ K :=
    ((convex_halfSpace_re_ge a).inter (convex_halfSpace_re_le b)).inter
      ((convex_halfSpace_im_ge l).inter (convex_halfSpace_im_le h))
  have horder : ∀ w ∈ K, analyticOrderAt f w ≠ ⊤ := by
    intro w hw
    apply hf.analyticOrderAt_ne_top_of_isPreconnected hconv.isPreconnected hcorner hw
    rw [(hf w₀ hcorner).analyticOrderAt_eq_zero.mpr (hbdy w₀ hcorner hcorner_edge)]
    simp
  have hcompact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hfinite : {w ∈ U | f w = 0}.Finite := by
    apply (hcompact.finite_sdiff_of_mem_codiscreteWithin
      hf.codiscreteWithin_setOfPred_analyticOrderAt_eq_zero_or_top).subset
    rintro w ⟨hw, hz⟩
    have hwK : w ∈ K := ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    exact ⟨hwK, fun he ↦ he.elim (fun he0 ↦ ((hf w hwK).analyticOrderAt_eq_zero.mp he0) hz)
      (horder w hwK)⟩
  let ws := hfinite.toFinset
  have hws : (↑ws : Set ℂ) = {w ∈ U | f w = 0} := hfinite.coe_toFinset
  refine ⟨ws, hws, ?_⟩
  have hws_int : ∀ w ∈ ws, w ∈ U := fun w hw ↦ (hfinite.mem_toFinset.mp hw).1
  have hws_all : ∀ w ∈ K, f w = 0 → w ∈ ws := by
    intro w hw hz
    exact hfinite.mem_toFinset.mpr ⟨by by_contra hwu; exact hbdy w hw hwu hz, hz⟩
  have hcount := RectangularArgumentCount.rectangle_log_derivative hab hlh hf horder ws hws_int hws_all
  have hden : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  apply (div_eq_iff hden).2
  simp only [analyticOrderNatAt] at hcount
  linear_combination hcount

end

section

open Complex Set
namespace ParityZeros

def z (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

abbrev GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

noncomputable def ZCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (l h : ℝ) : ℝ := by
  classical
  exact ∑' t : ℝ, if t ∈ Ioo l h then
    (if χ.completedLFunction (z (1/2) t) = 0 then
      ((analyticOrderAt χ.completedLFunction (z (1/2) t)).toNat : ℝ) else 0) else 0

noncomputable def rect (F : ℂ → ℂ) (l h : ℝ) : ℂ :=
  let D := fun w => deriv F w / F w
  (∫ x in (-1 : ℝ)..2, D (z x l)) + I * (∫ y in l..h, D (z 2 y)) -
    (∫ x in (-1 : ℝ)..2, D (z x h)) - I * (∫ y in l..h, D (z (-1) y))

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {l h : ℝ}

theorem nonprincipal (hq : 3 ≤ q) (hp : χ.IsPrimitive) : χ ≠ 1 := by
  intro he
  have : q = 1 := by simpa only [he, DirichletCharacter.conductor_one] using hp.symm
  omega

theorem completed_zero_re (hg : GRH) (hq : 3 ≤ q) (hp : χ.IsPrimitive)
    {w : ℂ} (hw : χ.completedLFunction w = 0) : w.re = 1/2 := by
  have hn := nonprincipal hq hp
  have h1 : w.re < 1 := lt_of_not_ge fun h' =>
    χ.completedLFunction_ne_zero_of_one_le_re (.inl hn) h' hw
  have h0 : 0 < w.re := by
    by_contra! he
    have href := hp.completedLFunction_one_sub (1 - w)
    rw [show (1 : ℂ) - (1 - w) = w by ring, hw] at href
    have hcp : (q : ℂ) ^ (1 - w - 1/2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    have hr : χ.rootNumber ≠ 0 := by
      intro hh
      simpa [hh] using DirichletCharacter.rootNumber_mul_rootNumber_inv hp
    have hi : χ⁻¹.completedLFunction (1 - w) ≠ 0 :=
      DirichletCharacter.completedLFunction_ne_zero_of_one_le_re _ (.inl (inv_ne_one.mpr hn))
        (by simp [he])
    exact mul_ne_zero (mul_ne_zero hcp hr) hi href.symm
  apply hg q χ w h0 h1
  rw [χ.LFunction_eq_completed_div_gammaFactor w (.inl (by intro he; simp [he] at h0)), hw, zero_div]

theorem of_line {w : ℂ} (hw : w.re = 1/2) : z (1/2) w.im = w := by
  apply Complex.ext <;> simp [z, hw]

theorem endpoint_ne {t : ℝ} (ht : χ.LFunction (z (1/2) t) ≠ 0) :
    χ.completedLFunction (z (1/2) t) ≠ 0 := by
  intro h0
  apply ht
  rw [χ.LFunction_eq_completed_div_gammaFactor _ (.inl (by
    intro h
    have := congrArg Complex.re h
    norm_num [z] at this)), h0, zero_div]

theorem boundary_ne (hg : GRH) (hq : 3 ≤ q) (hp : χ.IsPrimitive)
    (hl : χ.LFunction (z (1/2) l) ≠ 0) (hh : χ.LFunction (z (1/2) h) ≠ 0)
    (w : ℂ) (hw : w.re ∈ Icc (-1 : ℝ) 2 ∧ w.im ∈ Icc l h)
    (hn : ¬ (w.re ∈ Ioo (-1 : ℝ) 2 ∧ w.im ∈ Ioo l h)) : χ.completedLFunction w ≠ 0 := by
  intro hz
  have he := completed_zero_re hg hq hp hz
  have hi : w.im = l ∨ w.im = h := by
    by_contra! hn'
    exact hn ⟨by rw [he]; constructor <;> norm_num,
      lt_of_le_of_ne hw.2.1 hn'.1.symm, lt_of_le_of_ne hw.2.2 hn'.2⟩
  have hz' := of_line he
  rcases hi with he' | he'
  · rw [he'] at hz'
    exact endpoint_ne hl (hz' ▸ hz)
  · rw [he'] at hz'
    exact endpoint_ne hh (hz' ▸ hz)

theorem rect_count (hg : GRH) (hq : 3 ≤ q) (hp : χ.IsPrimitive) (hlh : l < h)
    (hl : χ.LFunction (z (1/2) l) ≠ 0) (hh : χ.LFunction (z (1/2) h) ≠ 0) :
    rect χ.completedLFunction l h / (2*(Real.pi : ℂ)*I) = (ZCount χ l h : ℂ) := by
  classical
  obtain ⟨ws, hws, hi⟩ :=
    GoldbachParity.Rectangle.count
      χ.completedLFunction (-1) 2 l h (by norm_num) hlh
      (fun w _ => (DirichletCharacter.differentiable_completedLFunction (nonprincipal hq hp)).analyticAt w)
      (boundary_ne hg hq hp hl hh)
  have hwmem (w : ℂ) : w ∈ ws ↔
      (w.re ∈ Ioo (-1 : ℝ) 2 ∧ w.im ∈ Ioo l h) ∧ χ.completedLFunction w = 0 := by
    change w ∈ (ws : Set ℂ) ↔ _
    rw [hws]
    rfl
  let m (t : ℝ) : ℝ := if t ∈ Ioo l h then
    (if χ.completedLFunction (z (1/2) t) = 0 then
      ((analyticOrderAt χ.completedLFunction (z (1/2) t)).toNat : ℝ) else 0) else 0
  have hm (w : ℂ) (hw : w ∈ ws) : m w.im = ((analyticOrderAt χ.completedLFunction w).toNat : ℝ) := by
    obtain ⟨⟨_, hwim⟩, hzero⟩ := (hwmem w).mp hw
    simp only [m, ite_eq_left hwim, of_line (completed_zero_re hg hq hp hzero), ite_eq_left hzero]
  have hts : ZCount χ l h = ∑ w ∈ ws, ((analyticOrderAt χ.completedLFunction w).toNat : ℝ) := by
    change (∑' t, m t) = _
    rw [tsum_eq_sum (s := ws.image Complex.im)]
    · rw [Finset.sum_image]
      · exact Finset.sum_congr rfl hm
      · intro w hw v hv he
        rw [← of_line (completed_zero_re hg hq hp ((hwmem w).mp hw).2),
          ← of_line (completed_zero_re hg hq hp ((hwmem v).mp hv).2)]
        exact congrArg (z (1/2)) he
    · intro t ht
      by_cases hb : t ∈ Ioo l h
      · have hn : χ.completedLFunction (z (1/2) t) ≠ 0 := by
          intro hzero
          apply ht
          apply Finset.mem_image.mpr
          refine ⟨z (1/2) t, (hwmem _).mpr ⟨⟨?_, ?_⟩,hzero⟩, ?_⟩
          · norm_num [z]
          · simpa [z] using hb
          · simp [z]
        simp only [m, ite_eq_left hb, ite_eq_right hn]
      · simp only [m, ite_eq_right hb]
  rw [hts]
  push_cast
  exact hi

end ParityZeros

end

section

open Complex Filter
open scoped Topology

namespace GoldbachParity

theorem gamma_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [ho.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_re_pos
    simpa only [add_re, one_re] using (show 0 < s.re + 1 by linarith)

theorem completed_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) (hn : χ.LFunction s ≠ 0) : χ.completedLFunction s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hs0)] at hn
  exact fun h ↦ hn (by simp [h])

theorem logDeriv_diff {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hψ : ψ ≠ 1) (hp : χ (-1 : ZMod q) = ψ (-1 : ZMod q)) {s : ℂ} (hs : 0 < s.re)
    (hnχ : χ.LFunction s ≠ 0) (hnψ : ψ.LFunction s ≠ 0) :
    deriv χ.completedLFunction s / χ.completedLFunction s -
      deriv ψ.completedLFunction s / ψ.completedLFunction s =
    deriv χ.LFunction s / χ.LFunction s - deriv ψ.LFunction s / ψ.LFunction s := by
  have parity : χ.Even ↔ ψ.Even := by simp only [DirichletCharacter.Even, hp]
  have gamma (w : ℂ) : χ.gammaFactor w = ψ.gammaFactor w := by
    by_cases hc : χ.Even
    · simp [DirichletCharacter.gammaFactor, hc, parity.mp hc]
    · have hψe : ¬ψ.Even := fun hpψ ↦ hc (parity.mpr hpψ)
      simp [DirichletCharacter.gammaFactor, hc, hψe]
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have heq : (fun w ↦ χ.completedLFunction w * ψ.LFunction w) =ᶠ[𝓝 s]
      fun w ↦ ψ.completedLFunction w * χ.LFunction w := by
    filter_upwards [eventually_ne_nhds hs0] with w hw
    rw [ψ.LFunction_eq_completed_div_gammaFactor w (Or.inl hw),
      χ.LFunction_eq_completed_div_gammaFactor w (Or.inl hw), gamma]
    ring
  have hLdχ := DirichletCharacter.differentiable_LFunction hχ s
  have hLdψ := DirichletCharacter.differentiable_LFunction hψ s
  have hCdχ := DirichletCharacter.differentiable_completedLFunction hχ s
  have hCdψ := DirichletCharacter.differentiable_completedLFunction hψ s
  have hl : logDeriv (fun w ↦ χ.completedLFunction w * ψ.LFunction w) s =
      logDeriv (fun w ↦ ψ.completedLFunction w * χ.LFunction w) s :=
    (logDeriv_congr_nhds heq).self_of_nhds
  rw [logDeriv_fun_mul s (completed_ne_zero χ hs hnχ) hnψ hCdχ hLdψ,
    logDeriv_fun_mul s (completed_ne_zero ψ hs hnψ) hnχ hCdψ hLdχ] at hl
  simp only [logDeriv_apply] at hl
  linear_combination hl

end GoldbachParity

end

section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace GoldbachParity

noncomputable def pt (x t : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I

noncomputable def fullContour (F : ℂ → ℂ) (l h : ℝ) : ℂ :=
  (∫ x in (-1 : ℝ)..2, F (pt x l)) + I * (∫ y in l..h, F (pt 2 y)) -
    (∫ x in (-1 : ℝ)..2, F (pt x h)) - I * (∫ y in l..h, F (pt (-1) y))

noncomputable def rightContour (F : ℂ → ℂ) (l h : ℝ) : ℂ :=
  (∫ x in (1/2 : ℝ)..2, F (pt x l)) + I * (∫ y in l..h, F (pt 2 y)) -
    (∫ x in (1/2 : ℝ)..2, F (pt x h))

private theorem horizontal_im {F : ℂ → ℂ} {t : ℝ}
    (hc : ContinuousOn (fun x => F (pt x t)) (Icc (-1 : ℝ) 2))
    (hr : ∀ x ∈ Icc (-1 : ℝ) (1/2), (F (pt x t)).im = (F (pt (1-x) t)).im) :
    (∫ x in (-1 : ℝ)..2, F (pt x t)).im = 2 * (∫ x in (1/2 : ℝ)..2, F (pt x t)).im := by
  let g := fun x => (F (pt x t)).im
  have h1 : ContinuousOn (fun x => F (pt x t)) (Icc (-1 : ℝ) (1/2)) :=
    hc.mono (Icc_subset_Icc le_rfl (by norm_num))
  have h2 : ContinuousOn (fun x => F (pt x t)) (Icc (1/2 : ℝ) 2) :=
    hc.mono (Icc_subset_Icc (by norm_num) le_rfl)
  have i₁ := h1.intervalIntegrable_of_Icc (by norm_num : (-1:ℝ) ≤ 1/2) (μ := volume)
  have i₂ := h2.intervalIntegrable_of_Icc (by norm_num : (1/2:ℝ) ≤ 2) (μ := volume)
  have hs : (∫ x in (-1:ℝ)..(1/2), g x) = ∫ x in (1/2:ℝ)..2, g x := calc
    _ = ∫ x in (-1:ℝ)..(1/2), g (1-x) := intervalIntegral.integral_congr (fun x hx => hr x (by rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1/2)] at hx; exact hx))
    _ = _ := by convert intervalIntegral.integral_comp_sub_left g (a := (-1:ℝ)) (b := 1/2) 1 using 1; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂, Complex.add_im]
  have ei {a b : ℝ} (hf : IntervalIntegrable (fun x => F (pt x t)) volume a b) :
      (∫ x in a..b, F (pt x t)).im = ∫ x in a..b, g x := (Complex.imCLM.intervalIntegral_comp_comm hf).symm
  rw [ei i₁, ei i₂, hs, two_mul]

theorem fullContour_im_of_reflection {F : ℂ → ℂ} {l h k : ℝ} (hlh : l ≤ h)
    (hH : ∀ t ∈ ({l,h} : Set ℝ), ContinuousOn (fun x => F (pt x t)) (Icc (-1:ℝ) 2))
    (hV : ∀ x ∈ ({(-1:ℝ),2} : Set ℝ), ContinuousOn (fun y => F (pt x y)) (Icc l h))
    (sH : ∀ t ∈ ({l,h} : Set ℝ), ∀ x ∈ Icc (-1:ℝ) (1/2), (F (pt x t)).im = (F (pt (1-x) t)).im)
    (sV : ∀ y ∈ Icc l h, (F (pt (-1) y)).re = -k - (F (pt 2 y)).re) :
    (fullContour F l h).im = 2 * (rightContour F l h).im + (h-l)*k := by
  have eb := horizontal_im (hH l (by simp)) (sH l (by simp))
  have et := horizontal_im (hH h (by simp)) (sH h (by simp))
  have ev {x : ℝ} (hx : x ∈ ({(-1:ℝ),2} : Set ℝ)) :
      (∫ y in l..h, F (pt x y)).re = ∫ y in l..h, (F (pt x y)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm ((hV x hx).intervalIntegrable_of_Icc hlh)).symm
  have eV : (∫ y in l..h, (F (pt (-1) y)).re) = -(h-l)*k - (∫ y in l..h, (F (pt 2 y)).re) := calc
    _ = ∫ y in l..h, -k - (F (pt 2 y)).re :=
      intervalIntegral.integral_congr (fun y hy => sV y (by simpa [uIcc_of_le hlh] using hy))
    _ = _ := by
      have hi : IntervalIntegrable (fun y => (F (pt 2 y)).re) volume l h := ((Complex.continuous_re.comp_continuousOn (hV 2 (by simp))).intervalIntegrable_of_Icc hlh)
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => -k) (g := fun y => (F (pt 2 y)).re) (continuous_const.intervalIntegrable _ _)
        hi,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
  simp only [fullContour, rightContour, Complex.add_im, Complex.sub_im, Complex.mul_im, I_re,
    I_im, zero_mul, one_mul, zero_add]
  rw [eb, et, ev (x := -1) (by simp), ev (x := 2) (by simp), eV]
  ring

end GoldbachParity

open Conjectures.Goldbach.GmDirichletZeroCountAux

namespace GoldbachParity

theorem completed_reflect {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) (x t : ℝ)
    (hn : χ.completedLFunction (pt (1-x) t) ≠ 0) :
    logDeriv χ.completedLFunction (pt x t) =
      -(Real.log q : ℂ) - conj (logDeriv χ.completedLFunction (pt (1-x) t)) := by
  have hi : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have he : 1 - pt x t = conj (pt (1-x) t) := by apply Complex.ext <;> simp [pt]
  have hn' : (χ⁻¹).completedLFunction (1 - pt x t) ≠ 0 := by
    rw [he, DirichletBasics.completedLFunction_conj χ⁻¹ hi, inv_inv]
    exact (map_ne_zero _).mpr hn
  rw [DirichletCountIdentity.logDeriv_completedLFunction_one_sub hχ hχ1 hn', he,
    DirichletCountIdentity.logDeriv_completedLFunction_conj χ⁻¹ hi, inv_inv]

theorem completed_fullContour_im {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {l h : ℝ} (hlh : l ≤ h)
    (hl : ∀ x ∈ Icc (-1:ℝ) 2, χ.completedLFunction (pt x l) ≠ 0)
    (hh : ∀ x ∈ Icc (-1:ℝ) 2, χ.completedLFunction (pt x h) ≠ 0) :
    (fullContour (logDeriv χ.completedLFunction) l h).im =
      2 * (rightContour (logDeriv χ.completedLFunction) l h).im + (h-l) * Real.log q := by
  have hn (t : ℝ) (ht : t ∈ ({l,h} : Set ℝ)) : ∀ x ∈ Icc (-1:ℝ) 2, χ.completedLFunction (pt x t) ≠ 0 := by
    rcases ht with rfl | ht
    · exact hl
    · obtain rfl := mem_singleton_iff.mp ht
      exact hh
  have hv (y : ℝ) : χ.completedLFunction (pt 2 y) ≠ 0 :=
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by norm_num [pt])
  have ct {p : ℝ → ℂ} (cp : Continuous p) {s : Set ℝ}
      (hnz : ∀ x ∈ s, χ.completedLFunction (p x) ≠ 0) :
      ContinuousOn (fun x => logDeriv χ.completedLFunction (p x)) s := by
    intro x hx
    have ha := (DirichletCharacter.differentiable_completedLFunction hχ1).analyticAt (p x)
    exact (((ha.deriv.div ha (hnz x hx)).continuousAt).comp cp.continuousAt).continuousWithinAt
  apply fullContour_im_of_reflection hlh
  · intro t ht
    exact ct (by unfold pt; fun_prop) (hn t ht)
  · intro x hx
    apply ct (by unfold pt; fun_prop)
    intro y _
    rcases hx with rfl | hx
    · exact DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero hχ hχ1 (by norm_num [pt])
    · obtain rfl := mem_singleton_iff.mp hx
      exact hv y
  · intro t ht x hx
    have hxr : 1-x ∈ Icc (-1:ℝ) 2 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [completed_reflect hχ hχ1 x t (hn t ht _ hxr)]
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.conj_im]
    ring
  · intro y _
    have he := completed_reflect hχ hχ1 (-1) y (by rw [show (1:ℝ)-(-1) = 2 by norm_num]; exact hv y)
    rw [show (1:ℝ)-(-1) = 2 by norm_num] at he
    rw [he]
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.conj_re]

end GoldbachParity

end

section

open Complex MeasureTheory Set

namespace GoldbachParity

private theorem transfer_interval {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hp : χ (-1 : ZMod q) = ψ (-1 : ZMod q))
    {a b : ℝ} (hab : a ≤ b) (p : ℝ → ℂ) (hcont : Continuous p)
    (hn : ∀ x ∈ Icc a b, 0 < (p x).re ∧ χ.LFunction (p x) ≠ 0 ∧ ψ.LFunction (p x) ≠ 0) :
    (∫ x in a..b, logDeriv χ.completedLFunction (p x)) -
      (∫ x in a..b, logDeriv ψ.completedLFunction (p x)) =
    (∫ x in a..b, logDeriv χ.LFunction (p x)) -
      (∫ x in a..b, logDeriv ψ.LFunction (p x)) := by
  have hint {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : ∀ x ∈ Icc a b, F (p x) ≠ 0) :
      IntervalIntegrable (fun x ↦ logDeriv F (p x)) volume a b := by
    have hc : ContinuousOn (fun x ↦ logDeriv F (p x)) (Icc a b) := by
      intro x hx
      exact (((hF.analyticAt (p x)).deriv.div (hF.analyticAt (p x)) (h0 x hx)).continuousAt.comp
        hcont.continuousAt).continuousWithinAt
    exact hc.intervalIntegrable_of_Icc hab
  have hχL := hint (DirichletCharacter.differentiable_LFunction hχ) (fun x hx ↦ (hn x hx).2.1)
  have hψL := hint (DirichletCharacter.differentiable_LFunction hψ) (fun x hx ↦ (hn x hx).2.2)
  have hχC := hint (DirichletCharacter.differentiable_completedLFunction hχ)
    (fun x hx ↦ completed_ne_zero χ (hn x hx).1 (hn x hx).2.1)
  have hψC := hint (DirichletCharacter.differentiable_completedLFunction hψ)
    (fun x hx ↦ completed_ne_zero ψ (hn x hx).1 (hn x hx).2.2)
  rw [← intervalIntegral.integral_sub hχC hψC, ← intervalIntegral.integral_sub hχL hψL]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact logDeriv_diff hχ hψ hp (hn x hx).1 (hn x hx).2.1 (hn x hx).2.2

theorem rightContour_diff {q : ℕ} [NeZero q] {χ ψ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hp : χ (-1 : ZMod q) = ψ (-1 : ZMod q))
    {l h : ℝ} (hlh : l ≤ h)
    (hH : ∀ t ∈ ({l,h} : Set ℝ), ∀ x ∈ Icc (1/2 : ℝ) 2,
      χ.LFunction (pt x t) ≠ 0 ∧ ψ.LFunction (pt x t) ≠ 0)
    (hV : ∀ y ∈ Icc l h, χ.LFunction (pt 2 y) ≠ 0 ∧ ψ.LFunction (pt 2 y) ≠ 0) :
    rightContour (logDeriv χ.completedLFunction) l h - rightContour (logDeriv ψ.completedLFunction) l h =
      rightContour (logDeriv χ.LFunction) l h - rightContour (logDeriv ψ.LFunction) l h := by
  have hh (t : ℝ) (ht : t ∈ ({l,h} : Set ℝ)) :=
    transfer_interval hχ hψ hp (by norm_num : (1/2:ℝ) ≤ 2) (fun x ↦ pt x t)
      (by unfold pt; fun_prop) (fun x hx ↦ ⟨by simpa only [pt, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] using (show 0 < x by linarith [hx.1]), hH t ht x hx⟩)
  have hv := transfer_interval hχ hψ hp hlh (fun y ↦ pt 2 y)
    (by unfold pt; fun_prop) (fun y hy ↦ ⟨by norm_num [pt], hV y hy⟩)
  unfold rightContour
  linear_combination (hh l (by simp)) + I * hv - (hh h (by simp))

end GoldbachParity

end

section

namespace GoldbachParity

open Complex Filter MeasureTheory

/-- On the right edge the Dirichlet series lies in the principal logarithm's domain. -/
theorem right_slit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) : χ.LFunction s ∈ slitPlane := by
  have htwo : 1 < s.re := by rw [hs]; norm_num
  let f := LSeries.term (fun n : ℕ => χ (n : ZMod q)) s
  let u (k : ℕ) : ℝ := 1 / (k + 3/2 : ℝ)
  have hf : Summable f := χ.LSeriesSummable_of_one_lt_re htwo
  have hterm (k : ℕ) : ‖f (k + 2)‖ ≤ u k - u (k + 1) := by
    have hk : k + 2 ≠ 0 := by omega
    have hnorm : ‖f (k + 2)‖ =
        ‖χ ((k + 2 : ℕ) : ZMod q)‖ / (((k : ℝ) + 2) ^ 2) := by
      simp only [f, LSeries.norm_term_eq, ite_eq_right hk, hs]
      norm_cast
    rw [hnorm]
    calc
      _ ≤ 1 / (((k : ℝ) + 2) ^ 2) :=
        div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
      _ ≤ _ := by
        simp only [u, Nat.cast_add_one]
        have ha : 0 < (k : ℝ) + 3/2 := by positivity
        have hb : 0 < (k : ℝ) + 1 + 3/2 := by positivity
        have hc : 0 < (k : ℝ) + 2 := by positivity
        field_simp
        nlinarith
  have htail : ‖∑' k : ℕ, f (k + 2)‖ ≤ 2/3 := by
    have hshift := (summable_nat_add_iff (f := f) 2).mpr hf
    apply le_of_tendsto hshift.hasSum.tendsto_sum_nat.norm
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ ∑ k ∈ Finset.range n, (u k - u (k + 1)) :=
        norm_sum_le_of_le _ (fun k _ => hterm k)
      _ = u 0 - u n := Finset.sum_range_sub' u n
      _ ≤ u 0 := sub_le_self _ (by dsimp [u]; positivity)
      _ = 2/3 := by norm_num [u]
  have hfirst : (∑ k ∈ Finset.range 2, f k) = 1 := by
    simp [Finset.sum_range_succ, f]
  have hsplit : (1 : ℂ) + (∑' k : ℕ, f (k + 2)) = χ.LFunction s := by
    rw [χ.LFunction_eq_LSeries htwo, ← hfirst]
    exact hf.sum_add_tsum_nat_add 2
  rw [← hsplit]
  exact mem_slitPlane_of_norm_lt_one (htail.trans_lt (by norm_num))

/-- Variation of the principal argument on the vertical line of real part two. -/
theorem vertical_arg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) (l h : ℝ) :
    (I * (∫ t in l..h,
      logDeriv χ.LFunction (2 + (t : ℂ)*I))).im =
    arg (χ.LFunction (2 + (h : ℂ)*I)) - arg (χ.LFunction (2 + (l : ℂ)*I)) := by
  let p (t : ℂ) := 2 + t * I
  have hp (t : ℂ) : HasDerivAt p I t := by
    simpa [p] using (((hasDerivAt_id t).mul_const I).const_add 2)
  have hd := χ.differentiable_LFunction hn
  have hs (t : ℝ) : χ.LFunction (p t) ∈ slitPlane :=
    right_slit χ (by simp [p])
  have hder (t : ℝ) : HasDerivAt (fun x : ℝ => log (χ.LFunction (p x)))
      (I * logDeriv χ.LFunction (p t)) t := by
    have hx := (((hd (p t)).hasDerivAt.comp (t : ℂ) (hp t)).comp_ofReal).clog_real (hs t)
    simpa [Function.comp_def, logDeriv_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hx
  have hc : Continuous (fun t : ℝ => I * logDeriv χ.LFunction (p t)) := by
    have hp' : Continuous (fun t : ℝ => p t) := by dsimp [p]; fun_prop
    apply continuous_const.mul
    apply ((hd.contDiff (n := 1)).continuous_deriv_one.comp hp').div (hd.continuous.comp hp')
    exact fun t he => zero_notMem_slitPlane (he ▸ hs t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := l) (b := h) (fun t _ => hder t) (hc.intervalIntegrable l h)
  rw [intervalIntegral.integral_const_mul] at he
  simpa [p, sub_im, log_im] using congrArg Complex.im he

end GoldbachParity

end

section

open Complex Set

namespace GoldbachParity

private noncomputable def phase {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  arg (χ.LFunction (pt 2 t)) -
    (∫ x in (1/2 : ℝ)..2, logDeriv χ.LFunction (pt x t)).im

private theorem right_L_im {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ ≠ 1) (l h : ℝ) :
    (rightContour (logDeriv χ.LFunction) l h).im = phase χ h - phase χ l := by
  have hv : (I * (∫ y in l..h, logDeriv χ.LFunction (pt 2 y))).im =
      arg (χ.LFunction (pt 2 h)) - arg (χ.LFunction (pt 2 l)) := by
    simpa [pt] using vertical_arg χ hn l h
  simp only [rightContour, add_im, sub_im, hv, phase]
  ring

private theorem horizontal_L_ne {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hg : ParityZeros.GRH) (hn : χ ≠ 1) {t : ℝ} (ht : χ.LFunction (pt (1/2) t) ≠ 0)
    {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) 2) : χ.LFunction (pt x t) ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ x
  · exact χ.LFunction_ne_zero_of_one_le_re (.inl hn) (by simpa [pt] using h1) hz
  have hr := hg q χ (pt x t) (by simp [pt]; linarith [hx.1])
    (by simpa [pt] using lt_of_not_ge h1) hz
  have he : x = 1/2 := by simpa [pt] using hr
  exact ht (he ▸ hz)

private theorem count_right {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hg : ParityZeros.GRH) (hq : 3 ≤ q) (hχ : χ.IsPrimitive) {l h : ℝ}
    (hlh : l < h) (hl : χ.LFunction (pt (1/2) l) ≠ 0) (hh : χ.LFunction (pt (1/2) h) ≠ 0) :
    2 * (rightContour (logDeriv χ.completedLFunction) l h).im + (h-l) * Real.log q =
    ParityZeros.ZCount χ l h * (2 * Real.pi) := by
  have hH {t : ℝ} (ht : χ.LFunction (pt (1/2) t) ≠ 0) (x : ℝ) (_ : x ∈ Icc (-1 : ℝ) 2) :
      χ.completedLFunction (pt x t) ≠ 0 := by
    intro hz
    have hx : x = 1/2 := by simpa [pt] using ParityZeros.completed_zero_re hg hq hχ hz
    subst x
    exact ParityZeros.endpoint_ne ht hz
  have he := completed_fullContour_im hχ (ParityZeros.nonprincipal hq hχ) hlh.le (hH hl) (hH hh)
  have hn : 2 * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hr := (div_eq_iff hn).mp (ParityZeros.rect_count hg hq hχ hlh hl hh)
  have hi := congrArg Complex.im hr
  change (fullContour (logDeriv χ.completedLFunction) l h).im = _ at hi
  rw [he] at hi
  simpa [mul_im, mul_re] using hi

theorem sameParityCount (hg : ParityZeros.GRH) (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive)
    (hp : χ (-1 : ZMod q) = ψ (-1 : ZMod q)) (l h : ℝ) (hlh : l < h)
    (hχl : χ.LFunction (pt (1/2) l) ≠ 0) (hχh : χ.LFunction (pt (1/2) h) ≠ 0)
    (hψl : ψ.LFunction (pt (1/2) l) ≠ 0) (hψh : ψ.LFunction (pt (1/2) h) ≠ 0) :
    ParityZeros.ZCount χ l h - ParityZeros.ZCount ψ l h =
      (phase χ h / Real.pi - phase χ l / Real.pi) -
      (phase ψ h / Real.pi - phase ψ l / Real.pi) := by
  have hnχ := ParityZeros.nonprincipal hq hχ
  have hnψ := ParityZeros.nonprincipal hq hψ
  have hf := rightContour_diff hnχ hnψ hp hlh.le (by
    intro t ht x hx
    rcases ht with hm | hm
    · subst t
      exact ⟨horizontal_L_ne hg hnχ hχl hx, horizontal_L_ne hg hnψ hψl hx⟩
    · have ht' : t = h := hm
      subst t
      exact ⟨horizontal_L_ne hg hnχ hχh hx, horizontal_L_ne hg hnψ hψh hx⟩) (by
    intro t _
    exact ⟨χ.LFunction_ne_zero_of_one_le_re (.inl hnχ) (by norm_num [pt]),
      ψ.LFunction_ne_zero_of_one_le_re (.inl hnψ) (by norm_num [pt])⟩)
  have hi := congrArg Complex.im hf
  simp only [sub_im, right_L_im χ hnχ, right_L_im ψ hnψ] at hi
  have hc := count_right hg hq hχ hlh hχl hχh
  have hd := count_right hg hq hψ hlh hψl hψh
  apply mul_right_cancel₀ Real.pi_ne_zero
  simp only [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero]
  linarith only [hc, hd, hi]

end GoldbachParity

end

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletSameParityHeightCount : (by
  classical
  exact
    let z := fun (x t : ℝ) => (x : ℂ)+(t : ℂ)*Complex.I
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2
    let S := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) =>
      (Complex.arg (χ.LFunction (z 2 t))-
        (∫ x in (1/2 : ℝ)..2, deriv χ.LFunction (z x t)/χ.LFunction (z x t)).im)/Real.pi
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) =>
      if χ.completedLFunction (z (1/2) t) = 0
      then ((analyticOrderAt χ.completedLFunction (z (1/2) t)).toNat : ℝ)
      else 0
    let count := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (l h : ℝ) =>
      ∑' t : ℝ, if t ∈ Set.Ioo l h then m q χ t else 0
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ ψ : DirichletCharacter ℂ q), χ.IsPrimitive → ψ.IsPrimitive →
      χ (-1 : ZMod q) = ψ (-1 : ZMod q) →
      ∀ (l h : ℝ), l < h →
        χ.LFunction (z (1/2) l) ≠ 0 → χ.LFunction (z (1/2) h) ≠ 0 →
        ψ.LFunction (z (1/2) l) ≠ 0 → ψ.LFunction (z (1/2) h) ≠ 0 →
        count q χ l h-count q ψ l h = (S q χ h-S q χ l)-(S q ψ h-S q ψ l)) := by
  exact GoldbachParity.sameParityCount
