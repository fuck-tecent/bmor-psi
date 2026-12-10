import Mathlib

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

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRectangularArgumentPrincipleCount : (by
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
