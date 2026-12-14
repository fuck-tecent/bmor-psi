import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part002Level
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part012MCurveDisks

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weierstrass
section

/-!
# Elliptic function uniqueness; ℘ uniformization

We build on Mathlib's `PeriodPair` and Weierstrass functions, writing
`℘[L]` for the function and `℘'[L]` for its derivative.
Away from the lattice these give a point on the nonsingular cubic with
coefficients `L.g₂` and `L.g₃`. Here we show that all finite points occur
(`cubic_surj`), uniquely modulo the lattice (`cubic_inj`), and that
the coefficients recover the lattice (`lattice_ext`). We also give the
homothety formulas.

For this and later use we give a convenient form of the elliptic Liouville
principle, tolerant of junk values at removable singularities.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Filter Topology PeriodPair

variable {f g : ℂ → ℂ} {x y z : ℂ} {L M : PeriodPair}

/-- Extends holomorphically across `x`. -/
def ExtHol (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[𝓝[≠] x] g

def fill (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (𝓝[≠] x) f

lemma fill_of_eq (hg : ContinuousAt g x) (h : f =ᶠ[𝓝[≠] x] g) :
    fill f x = g x :=
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm).limUnder_eq

lemma fill_apply (h : ContinuousAt f x) : fill f x = f x :=
  fill_of_eq h .rfl

namespace ExtHol

lemma analytic (h : AnalyticAt ℂ f x) : ExtHol f x := ⟨_, h, .rfl⟩

lemma congr (hf : ExtHol f x) (h : f =ᶠ[𝓝[≠] x] g) : ExtHol g x :=
  let ⟨_, ha, he⟩ := hf; ⟨_, ha, h.symm.trans he⟩

lemma fill_eq (hf : ExtHol f x) : fill f =ᶠ[𝓝[≠] x] f := by
  obtain ⟨g, hg, e⟩ := hf
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr e, e,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with y ey hy hay
  rw [hy]
  exact fill_of_eq hay.continuousAt (ey.filter_mono nhdsWithin_le_nhds)

lemma hol (hf : ExtHol f x) : AnalyticAt ℂ (fill f) x := by
  obtain ⟨g, hg, e⟩ := id hf
  exact hg.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hf.fill_eq.trans e)
    (fill_of_eq hg.continuousAt e)).symm

lemma add (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t + g t) x :=
  ⟨_, hf.hol.add hg.hol, hf.fill_eq.symm.add hg.fill_eq.symm⟩

lemma sub (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t - g t) x :=
  ⟨_, hf.hol.sub hg.hol, hf.fill_eq.symm.sub hg.fill_eq.symm⟩

lemma mul (hf : ExtHol f x) (hg : ExtHol g x) : ExtHol (fun t => f t * g t) x :=
  ⟨_, hf.hol.mul hg.hol, hf.fill_eq.symm.mul hg.fill_eq.symm⟩

lemma comp (hf : ExtHol f (g x)) (hg : AnalyticAt ℂ g x)
    (h : Tendsto g (𝓝[≠] x) (𝓝[≠] g x)) :
    ExtHol (fun t => f (g t)) x :=
  ⟨_, hf.hol.comp hg, hf.fill_eq.symm.comp_tendsto h⟩

end ExtHol

lemma punct_inj (hf : ContinuousAt f x) (hi : Function.Injective f) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) :=
  hf.continuousWithinAt.tendsto_nhdsWithin fun _ h => hi.ne h

lemma punct_add (x y : ℂ) : Tendsto (· + y) (𝓝[≠] x) (𝓝[≠] (x+y)) :=
  punct_inj (by fun_prop) (add_left_injective y)

lemma punct_sub (x y : ℂ) : Tendsto (· - y) (𝓝[≠] x) (𝓝[≠] (x-y)) :=
  punct_add x (-y)

/-- Period equation holds up to discrete failures. -/
def Per (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∀ x, (fun y => f (y + z)) =ᶠ[𝓝[≠] x] f

namespace Per

lemma of_periodic (h : Function.Periodic f z) : Per f z := fun _ => .of_forall h

lemma add (hx : Per f x) (hy : Per f y) : Per f (x+y) := by
  intro t
  simp_rw [← add_assoc]
  exact ((hy _).comp_tendsto (punct_add t x)).trans (hx t)

lemma neg (hz : Per f z) : Per f (-z) := by
  intro t
  filter_upwards [(punct_add t (-z)).eventually (hz _)] with u hu
  simpa using hu.symm

lemma lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) {w} (hw : w ∈ L.lattice) : Per f w :=
  let S : AddSubgroup ℂ := {
    carrier := {w | Per f w}
    zero_mem' := of_periodic (by simp [Function.Periodic])
    , add_mem' := add
    neg_mem' := neg
  }
  have h : L.lattice ≤ S.toIntSubmodule :=
    Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨h₁,h₂⟩)
  h hw

lemma translate (h : Per f z) (hx : ExtHol f (x+z)) : ExtHol f x :=
  (hx.comp (g := (· + z)) (by fun_prop) (punct_add x z)).congr (h x)

lemma fill_periodic (h : Per f z) (hf : ∀ x, ExtHol f x) : Function.Periodic (fill f) z :=
  fun t => (fill_of_eq ((hf _).hol.continuousAt.comp (by fun_prop))
    ((h t).symm.trans ((hf _).fill_eq.symm.comp_tendsto (punct_add t z)))).symm

end Per

/-- An entire elliptic function is constant (removable singularities allowed). -/
lemma elliptic_const (L : PeriodPair) (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂)
    (hf : ∀ x, ExtHol f x) (x y) : fill f x = fill f y := by
  have hd : Differentiable ℂ (fill f) := fun z => (hf z).hol.differentiableAt
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous fun t _ hz =>
      (Per.lattice h₁ h₂ hz).fill_periodic hf t).isBounded x y

lemma ext_lattice (h₁ : Per f L.ω₁) (h₂ : Per f L.ω₂) (h0 : ExtHol f 0)
    (h : ∀ x, x ∉ L.lattice → ExtHol f x) (x) : ExtHol f x := by
  by_cases hx : x ∈ L.lattice
  · exact (Per.lattice h₁ h₂ hx).neg.translate (by simpa using h0)
  · exact h x hx

/-! ### The Weierstrass function -/

lemma off_lat (h : x ∉ L.lattice) : ∀ᶠ t in 𝓝 x, t ∉ L.lattice :=
  L.isClosed_lattice.isOpen_compl.mem_nhds h

lemma punct_off (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, t ∉ L.lattice := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds x] with y hy hne hmem
  exact hy ⟨hmem,hne⟩

lemma ana_X (h : x ∉ L.lattice) : AnalyticAt ℂ ℘[L] x :=
  L.analyticOnNhd_weierstrassP x h

lemma ana_Y (h : x ∉ L.lattice) : AnalyticAt ℂ ℘'[L] x :=
  L.analyticOnNhd_derivWeierstrassP x h

lemma deriv_X (h : x ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] x) x := by
  simpa using (ana_X h).differentiableAt.hasDerivAt

lemma expand_X (L : PeriodPair) (z : ℂ) : ℘[L] z = L.weierstrassPExcept 0 z + 1 / z^2 := by
  simpa using (L.weierstrassPExcept_add 0 z).symm

lemma expand_Y (L : PeriodPair) (z : ℂ) : ℘'[L] z = L.derivWeierstrassPExcept 0 z - 2 / z^3 := by
  simpa using (L.derivWeierstrassPExcept_sub 0 z).symm

lemma per_X (h : z ∈ L.lattice) : Function.Periodic ℘[L] z :=
  L.periodic_weierstrassP ⟨_, h⟩

lemma per_Y (h : z ∈ L.lattice) : Function.Periodic ℘'[L] z :=
  L.periodic_derivWeierstrassP ⟨_, h⟩

lemma meromorphic_id (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[𝓝[≠] x] g) (z) : f =ᶠ[𝓝[≠] z] g := by
  rw [eventuallyEq_iff_sub] at h ⊢
  have h := (meromorphicOrderAt_eq_top_iff (f := f - g)).mpr h
  exact (meromorphicOrderAt_eq_top_iff (f := f - g)).mp <|
    not_not.mp fun hn => (hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ x) hn h

lemma pole_X (h : x ∈ L.lattice) : ¬ ExtHol ℘[L] x := by
  rintro ⟨g,hg,e⟩
  have : 0 ≤ meromorphicOrderAt ℘[L] x := by
    rw [meromorphicOrderAt_congr e]
    exact hg.meromorphicOrderAt_nonneg
  rw [L.order_weierstrassP x h] at this
  exact (by decide : ¬ (0 : WithTop ℤ) ≤ -2) this

set_option maxHeartbeats 1200000 in
lemma surj_X (L : PeriodPair) (c : ℂ) : ∃ z, z ∉ L.lattice ∧ ℘[L] z = c := by
  by_contra! h
  let f z := 1 / (℘[L] z - c)
  have hp z (hz : z ∈ L.lattice) : Per f z :=
    .of_periodic fun t => by simp only [f, per_X hz t]
  have h₁ := hp _ L.ω₁_mem_lattice
  have h₂ := hp _ L.ω₂_mem_lattice
  have hf z (hz : z ∉ L.lattice) : AnalyticAt ℂ f z :=
    analyticAt_const.div ((ana_X hz).sub analyticAt_const) (sub_ne_zero.mpr (h z hz))
  let g z := z^2 / (1 + z^2 * (L.weierstrassPExcept 0 z - c))
  have hg : AnalyticAt ℂ g 0 := by
    unfold g
    have := L.analyticAt_weierstrassPExcept 0
    fun_prop (disch := simp)
  have e : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    have he : 1 + z^2 * (L.weierstrassPExcept 0 z - c) = z^2 * (℘[L] z - c) := by
      rw [expand_X]; field_simp; ring
    rw [show f z = 1 / (℘[L] z - c) from rfl,
      ← mul_div_mul_left _ _ (pow_ne_zero 2 hz), ← he, mul_one]
  obtain ⟨z,hz⟩ := (punct_off L 0).exists
  have he := elliptic_const L h₁ h₂
    (ext_lattice (L:=L) h₁ h₂ ⟨g,hg,e⟩ fun t ht => .analytic (hf t ht)) z 0
  rw [fill_of_eq hg.continuousAt e, fill_apply (hf z hz).continuousAt] at he
  simp [f,g,sub_ne_zero.mpr (h z hz)] at he

lemma cubic_surj (L : PeriodPair) (h : y^2 = 4*x^3 - L.g₂*x - L.g₃) :
    ∃ z, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z,hz,rfl⟩ := surj_X L x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((L.derivWeierstrassP_sq z hz).trans h.symm)
      with he | he
  · exact ⟨z, hz, rfl, he⟩
  · exact ⟨-z, by simpa, L.weierstrassP_neg z, by rw [derivWeierstrassP_neg, he, neg_neg]⟩

lemma punct_Y (L : PeriodPair) (x : ℂ) : ∀ᶠ t in 𝓝[≠] x, ℘'[L] t ≠ 0 := by
  refine (L.meromorphic_derivWeierstrassP x).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  have hc c : 0 = 4*c^3 - L.g₂*c - L.g₃ := by
    obtain ⟨z,hz,rfl⟩ := surj_X L c
    rw [← L.derivWeierstrassP_sq z hz, ← fill_apply (ana_Y hz).continuousAt]
    have e := meromorphic_id L.meromorphic_derivWeierstrassP
      (hg := show Meromorphic (fun _ => (0 : ℂ)) from fun _ => analyticAt_const.meromorphicAt) h z
    rw [fill_of_eq continuousAt_const e]; norm_num
  have : (0 : ℂ) = 24 := by linear_combination hc 2 - 2 * hc 1 + hc 0
  norm_num at this

lemma deriv_Y (h : x ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] x ^ 2 - L.g₂ / 2) x := by
  suffices e : deriv ℘'[L] x = 6 * ℘[L] x ^ 2 - L.g₂ / 2 by
    rw [← e]
    exact (ana_Y h).differentiableAt.hasDerivAt
  rw [← fill_apply (ana_Y h).deriv.continuousAt]
  refine fill_of_eq (g := fun z => 6 * ℘[L] z ^ 2 - L.g₂ / 2) ?_ ?_
  · have := (ana_X h).continuousAt; fun_prop
  filter_upwards [punct_off L x, punct_Y L x] with z hz hn
  have dx := deriv_X hz
  have hc := (((dx.pow 3).const_mul 4).sub (dx.const_mul L.g₂)).sub_const L.g₃
  have e := ((ana_Y hz).differentiableAt.hasDerivAt.pow 2).unique
    (hc.congr_of_eventuallyEq ((off_lat hz).mono (fun t ht => L.derivWeierstrassP_sq t ht)))
  norm_num at e
  apply mul_left_cancel₀ hn
  linear_combination e / 2

private lemma linear_ode {h : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (hh : AnalyticAt ℂ h x) (ef : f x = 0) (eg : g x = 0)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t ∧ HasDerivAt g (f t * h t) t) :
    f =ᶠ[𝓝 x] 0 := by
  have df : deriv f =ᶠ[𝓝 x] g := hd.mono fun _ ht => ht.1.deriv
  have dg : deriv g =ᶠ[𝓝 x] f * h := hd.mono fun _ ht => ht.2.deriv
  have af := hf.analyticOrderAt_deriv_add_one
  have ag := hg.analyticOrderAt_deriv_add_one
  simp only [ef, eg, sub_zero] at af ag
  rw [analyticOrderAt_congr df] at af
  rw [analyticOrderAt_congr dg, analyticOrderAt_mul hf hh] at ag
  have e : analyticOrderAt f x + (analyticOrderAt h x + 1 + 1) =
      analyticOrderAt f x + 0 := by rw [← add_assoc, ← add_assoc, ag, af, add_zero]
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have := ENat.add_right_injective_of_ne_top hn e
  simp at this

private lemma compare_lat (he : L.g₂ = M.g₂) (hx : x ∉ L.lattice) (hy : y ∉ M.lattice)
    (e : ℘[L] x = ℘[M] y) (d : ℘'[L] x = ℘'[M] y)
    (hz : z ∈ L.lattice) : z + (y-x) ∈ M.lattice := by
  obtain ⟨a,rfl⟩ : ∃ a, y = x+a := ⟨y-x, by abel⟩
  rw [add_sub_cancel_left]
  have add (t : ℂ) : AnalyticAt ℂ (· + a) t := by fun_prop
  have eq : ℘[L] =ᶠ[𝓝 x] fun t => ℘[M] (t+a) := by
    rw [eventuallyEq_iff_sub]
    have h := (ana_X hy).fun_comp (f := (· + a)) (add x)
    refine linear_ode ((ana_X hx).sub h)
      ((ana_Y hx).sub ((ana_Y hy).fun_comp (f := (· + a)) (add x)))
      (((ana_X hx).add h).mul (analyticAt_const (v := (6 : ℂ))))
      (sub_eq_zero.mpr e) (sub_eq_zero.mpr d) ?_
    filter_upwards [off_lat hx, (add x).continuousAt.eventually (off_lat hy)] with t ht ha
    refine ⟨(deriv_X ht).sub ((deriv_X ha).comp_add_const t a), ?_⟩
    convert! (deriv_Y ht).sub ((deriv_Y ha).comp_add_const t a) using 1
    simp [he]
    ring
  have hm : Meromorphic (fun t => ℘[M] (t+a)) :=
    fun _ => (M.meromorphic_weierstrassP _).comp_analyticAt (add _)
  by_contra hn
  exact pole_X hz ⟨_, (ana_X hn).fun_comp (f := (· + a)) (add z),
    meromorphic_id L.meromorphic_weierstrassP hm (eq.filter_mono nhdsWithin_le_nhds) z⟩

lemma lattice_ext (he : L.g₂ = M.g₂) (hd : L.g₃ = M.g₃) : L.lattice = M.lattice := by
  suffices ∀ {L M : PeriodPair}, L.g₂ = M.g₂ → L.g₃ = M.g₃ → L.lattice ≤ M.lattice from
    le_antisymm (this he hd) (this he.symm hd.symm)
  intro L M he hd z hz
  obtain ⟨x,hx⟩ := (punct_off L 0).exists
  have h := L.derivWeierstrassP_sq _ hx
  rw [he, hd] at h
  obtain ⟨y,hy,e,d⟩ := cubic_surj M h
  simpa using M.lattice.sub_mem (compare_lat he hx hy e.symm d.symm hz)
    (compare_lat he hx hy e.symm d.symm L.lattice.zero_mem)

lemma cubic_inj (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (e : ℘[L] x = ℘[L] y) (d : ℘'[L] x = ℘'[L] y) :
    x - y ∈ L.lattice := by
  simpa using compare_lat rfl hy hx e.symm d.symm L.lattice.zero_mem

lemma X_eq (h : x-y ∈ L.lattice) : ℘[L] x = ℘[L] y := by
  simpa using (per_X h).sub_eq x |>.symm

lemma Y_eq (h : x-y ∈ L.lattice) : ℘'[L] x = ℘'[L] y := by
  simpa using (per_Y h).sub_eq x |>.symm

lemma X_eq_iff (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) :
    ℘[L] x = ℘[L] y ↔ x-y ∈ L.lattice ∨ x+y ∈ L.lattice := by
  refine ⟨fun e => ?_, ?_⟩
  · have he : ℘'[L] x ^ 2 = ℘'[L] y ^ 2 := by
      rw [L.derivWeierstrassP_sq _ hx, L.derivWeierstrassP_sq _ hy, e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with d | d
    · exact .inl (cubic_inj hx hy e d)
    · right
      rw [← sub_neg_eq_add]
      exact cubic_inj hx (by simpa) (by rw [L.weierstrassP_neg, e])
        (by rw [L.derivWeierstrassP_neg, d])
  · rintro (h | h)
    · exact X_eq h
    · rw [← L.weierstrassP_neg y]
      exact X_eq (by simpa)

lemma Y_zero (L : PeriodPair) (z : ℂ) : ℘'[L] z = 0 ↔ 2*z ∈ L.lattice := by
  rw [two_mul, ← sub_neg_eq_add, ← CharZero.eq_neg_self_iff, ← L.derivWeierstrassP_neg]
  refine ⟨fun d => ?_, Y_eq⟩
  by_cases h : z ∈ L.lattice
  · exact sub_mem h (neg_mem h)
  · exact cubic_inj h (by simpa) (L.weierstrassP_neg z).symm d

/-! ### Scaling lattices -/

/-- Multiplication by `a` identifies the lattices of `L` and `M`. -/
structure LatticeScale (L M : PeriodPair) (a : ℂ) : Prop where
  ne : a ≠ 0
  mem (z : ℂ) : a*z ∈ M.lattice ↔ z ∈ L.lattice

variable {a : ℂ}

def scalePair (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) : PeriodPair where
  ω₁ := a*L.ω₁
  ω₂ := a*L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro r s h
    refine LinearIndependent.pair_iff.mp L.indep r s ?_
    simp only [Complex.real_smul] at h ⊢
    apply mul_left_cancel₀ ha
    linear_combination h

lemma scalePair_scale (L : PeriodPair) (a : ℂ) (ha : a ≠ 0) :
    LatticeScale L (scalePair L a ha) a where
  ne := ha
  mem z := by
    rw [mem_lattice, mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ?_
    simpa only [scalePair, mul_add, mul_left_comm a] using
      (mul_right_inj' ha (b := (m:ℂ)*L.ω₁ + n*L.ω₂) (c := z))

namespace LatticeScale

lemma of_eq (h : L.lattice = M.lattice) : LatticeScale L M 1 :=
  ⟨one_ne_zero, fun _ => by rw [one_mul,h]⟩

lemma inv (s : LatticeScale L M a) : LatticeScale M L a⁻¹ :=
  ⟨inv_ne_zero s.ne, fun z => by rw [← s.mem, mul_inv_cancel_left₀ s.ne]⟩

lemma trans {N b} (s : LatticeScale L M a) (t : LatticeScale M N b) :
    LatticeScale L N (b*a) :=
  ⟨mul_ne_zero t.ne s.ne, fun z => by rw [mul_assoc, t.mem, s.mem]⟩

def equiv (s : LatticeScale L M a) : L.lattice ≃ M.lattice :=
  (Equiv.mulLeft₀ a s.ne).subtypeEquiv (fun z => (s.mem z).symm)

lemma equiv_coe (s : LatticeScale L M a) (z : L.lattice) :
    (s.equiv z : ℂ) = a*z := rfl

lemma X (s : LatticeScale L M a) (z : ℂ) : ℘[M] (a*z) = ℘[L] z / a^2 := by
  unfold weierstrassP
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, ← mul_sub]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma Y (s : LatticeScale L M a) (z : ℂ) : ℘'[M] (a*z) = ℘'[L] z / a^3 := by
  unfold derivWeierstrassP
  rw [← s.equiv.tsum_eq, neg_div, ← tsum_div_const]
  refine congrArg Neg.neg (tsum_congr fun w => ?_)
  rw [s.equiv_coe, ← mul_sub, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

lemma G (s : LatticeScale L M a) (n : ℕ) : M.G n = L.G n / a^n := by
  unfold PeriodPair.G
  rw [← s.equiv.tsum_eq, ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [s.equiv_coe, mul_pow, mul_inv_rev, div_eq_mul_inv]

lemma g₂ (s : LatticeScale L M a) : M.g₂ = L.g₂ / a^4 := by
  rw [PeriodPair.g₂, s.G, PeriodPair.g₂, mul_div_assoc]

lemma g₃ (s : LatticeScale L M a) : M.g₃ = L.g₃ / a^6 := by
  rw [PeriodPair.g₃, s.G, PeriodPair.g₃, mul_div_assoc]

lemma of_coeffs (ha : a ≠ 0) (h₂ : M.g₂ = L.g₂ / a^4) (h₃ : M.g₃ = L.g₃ / a^6) :
    LatticeScale L M a := by
  have s := scalePair_scale L a ha
  simpa using s.trans (of_eq (lattice_ext (s.g₂.trans h₂.symm) (s.g₃.trans h₃.symm)))

end LatticeScale

/-! ### Discriminant and invariant -/

variable {K : Type*} [Field K]

/-- Discriminant in (g₂,g₃) coordinates. -/
def disc (p q : K) : K := p^3 - 27*q^2

def invariant (p q : K) : K := 1728 * p^3 / disc p q

def pairJ (L : PeriodPair) : ℂ := invariant L.g₂ L.g₃

variable {p q r s : K}

lemma disc_scale (t : K) : disc (p / t^4) (q / t^6) = disc p q / t^12 := by
  unfold disc; ring

lemma invariant_scale {t : K} (ht : t ≠ 0) :
    invariant (p / t^4) (q / t^6) = invariant p q := by
  rw [invariant, disc_scale, invariant, div_pow, ← pow_mul, ← mul_div_assoc]
  exact div_div_div_cancel_right₀ (pow_ne_zero 12 ht) _ _

variable [CharZero K]

lemma nonsingular (h : disc p q ≠ 0) {u : K} (hu : 4*u^3 - p*u - q = 0) :
    6*u^2 - p / 2 ≠ 0 := by
  intro e
  have hp : p = 12*u^2 := by linear_combination -2*e
  rw [hp] at h hu
  have hq : q = -8*u^3 := by linear_combination -hu
  exact h (by rw [hq, disc]; ring)

lemma singular (h : disc p q = 0) :
    ∃ u : K, 4*u^3 - p*u - q = 0 ∧ 6*u^2 - p / 2 = 0 := by
  unfold disc at h
  by_cases hp : p = 0
  · simp [hp] at h
    exact ⟨0, by simp [h], by simp [hp]⟩
  let u := -(3*q)/(2*p)
  have hu : (2*p)*u = -(3*q) := by unfold u; field_simp
  have e : 6*u^2 - p / 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination 3/2 * (2*p*u - 3*q) * hu - h/2
  refine ⟨u, ?_, e⟩
  linear_combination (2*u/3)*e - hu/3

lemma disc_ne (L : PeriodPair) : disc L.g₂ L.g₃ ≠ 0 := by
  intro h
  obtain ⟨u, hu,e⟩ := singular h
  obtain ⟨z,hz,rfl,d⟩ := cubic_surj L (x := u) (y := 0) (by rw [hu]; norm_num)
  have he : ℘[L] =ᶠ[𝓝 z] fun _ => ℘[L] z := by
    rw [eventuallyEq_iff_sub]
    refine linear_ode ((ana_X hz).sub analyticAt_const) (ana_Y hz)
      (((ana_X hz).add (analyticAt_const (v := ℘[L] z))).mul
        (analyticAt_const (v := (6 : ℂ)))) (sub_self _) d ?_
    filter_upwards [off_lat hz] with t ht
    refine ⟨(deriv_X ht).sub_const _, ?_⟩
    convert! deriv_Y ht using 1
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    linear_combination -e
  exact pole_X L.lattice.zero_mem ⟨_, analyticAt_const,
    meromorphic_id L.meromorphic_weierstrassP (fun _ => analyticAt_const.meromorphicAt)
      (he.filter_mono nhdsWithin_le_nhds) 0⟩

lemma invariant_zero (h : disc p q ≠ 0) : invariant p q = 0 ↔ p = 0 := by
  simp [invariant, h]

lemma invariant_special (h : disc p q ≠ 0) : invariant p q = 1728 ↔ q = 0 := by
  rw [invariant, div_eq_iff h, mul_right_inj' (by norm_num : (1728:K) ≠ 0)]
  simp [disc, sub_eq_add_neg]

lemma inv_inj_right (hp : p ≠ 0) (h : invariant p q = invariant p s) : q^2 = s^2 := by
  have hd : disc p q = disc p s := by
    rw [invariant, invariant, div_eq_mul_inv, div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp)) h)
  rw [disc, disc] at hd
  linear_combination -hd/27

variable [IsAlgClosed K]

lemma invariant_surj (c : K) : ∃ p q, disc p q ≠ 0 ∧ invariant p q = c := by
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_pow_nat_eq (c / 1728) (by decide : 0 < 3)
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq ((p^3-1) / 27) (by decide : 0 < 2)
  have h : disc p q = 1 := by rw [disc,hq]; ring
  exact ⟨p,q,by rw [h]; simp,by rw [invariant,h,hp]; ring⟩

lemma scale_of_invariant (hpq : disc p q ≠ 0) (hrs : disc r s ≠ 0)
    (h : invariant p q = invariant r s) :
    ∃ t : K, t ≠ 0 ∧ r = p / t^4 ∧ s = q / t^6 := by
  have step {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n) :
      ∃ t, t ≠ 0 ∧ y = x / t^n := by
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) hn
    refine ⟨t,fun e => div_ne_zero hx hy ?_, ?_⟩
    · rw [← ht, e, zero_pow hn.ne']
    · rw [ht]; field_simp
  have iff : p = 0 ↔ r = 0 := by rw [← invariant_zero hpq, h, invariant_zero hrs]
  by_cases hp : p = 0
  · subst p
    obtain rfl := iff.mp rfl
    simp [disc] at hpq hrs
    obtain ⟨t,ht,e⟩ := step hpq hrs (by decide : 0 < 6)
    exact ⟨t,ht,by simp,e⟩
  have hr := iff.not.mp hp
  obtain ⟨t,ht,rfl⟩ := step hp hr (by decide : 0 < 4)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (inv_inj_right hr
    (h.symm.trans (invariant_scale ht).symm)) with e | e
  · exact ⟨t,ht,rfl,e⟩
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  have i4 : i^4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, hi]; ring
  have i6 : i^6 = -1 := by rw [show 6 = 4+2 from rfl, pow_add, i4, hi, one_mul]
  exact ⟨t*i, mul_ne_zero ht (by rintro rfl; simp at i4),
    by rw [mul_pow, i4, mul_one], by rw [mul_pow, i6, mul_neg_one, div_neg, ← e]⟩

lemma LatticeScale.pairJ_eq (s : LatticeScale L M a) : pairJ M = pairJ L := by
  rw [pairJ, s.g₂, s.g₃, invariant_scale s.ne, pairJ]

lemma pairJ_eq : pairJ L = pairJ M ↔ ∃ a, LatticeScale L M a := by
  refine ⟨fun e => ?_, fun ⟨_,s⟩ => s.pairJ_eq.symm⟩
  obtain ⟨a,ha,hp,hq⟩ := scale_of_invariant (disc_ne L) (disc_ne M) e
  exact ⟨a,.of_coeffs ha hp hq⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J
section

/-!
# The modular j function

The normalization used here is the modular invariant with Fourier expansion
`q⁻¹ + 744 + ...`, not `j/1728`. Derivatives use the upper half-plane coordinate:
ordinary `d/dτ`, not divided by `2πi`.

`JTheory` exposes the basic uniformizing properties, for use e.g. in
constructing modular curves.
-/

open UpperHalfPlane ModularForm MatrixGroups

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Klein's modular invariant. -/
def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

def j' (τ : ℍ) : ℂ := deriv (j ∘ ofComplex) τ
def j'' (τ : ℍ) : ℂ := deriv (j' ∘ ofComplex) τ

open scoped Manifold in
/-- Basic uniformization properties. -/
class JTheory : Prop where
  holomorphic : MDiff j
  eq_iff {τ τ' : ℍ} : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ'
  surjective : Function.Surjective j

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
section

/-!
# Lattices on the upper half-plane; j uniformization

We relate homothety of the standard lattices to SL₂(ℤ) equivalence,
compute their invariants as modular forms, and deduce `JTheory`.
In particular every nonsingular complex short cubic is uniformized by ℘.
-/

section
noncomputable section

open UpperHalfPlane MatrixGroups PeriodPair Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {τ τ' : ℍ} {z t : ℂ}

lemma indep_real (τ : ℍ) {a b c d : ℝ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have e₁ := congrArg Complex.im e
  simp [τ.im_ne_zero] at e₁
  subst c
  simpa using e

def stdPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    exact indep_real τ (by simpa [Complex.real_smul] using e)

@[simp] lemma std_fst (τ : ℍ) : (stdPair τ).ω₁ = τ := rfl
@[simp] lemma std_snd (τ : ℍ) : (stdPair τ).ω₂ = 1 := rfl

/-- Standard lattice. -/
abbrev lat (τ : ℍ) : Submodule ℤ ℂ := (stdPair τ).lattice

lemma mem_lat : z ∈ lat τ ↔ ∃ a b : ℤ, a*(τ:ℂ) + b = z := by
  simp [lat, mem_lattice]

lemma tau_mem (τ : ℍ) : (τ : ℂ) ∈ lat τ := (stdPair τ).ω₁_mem_lattice

lemma one_lat (τ : ℍ) : (1 : ℂ) ∈ lat τ := (stdPair τ).ω₂_mem_lattice

lemma indep_int (τ : ℍ) {a b c d : ℤ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

lemma indep_rat (τ : ℍ) {a b c d : ℚ}
    (e : a*(τ:ℂ) + b = c*(τ:ℂ) + d) : a = c ∧ b = d := by
  have h : (a : ℝ) = c ∧ (b : ℝ) = d := indep_real τ (by simpa)
  exact_mod_cast h

def latEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ lat τ :=
  (finTwoArrowEquiv ℤ).trans (stdPair τ).latticeEquivProd.symm.toEquiv

lemma latEquiv_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    (latEquiv τ v : ℂ) = v 0 * (τ:ℂ) + v 1 := by
  simpa using! (stdPair τ).latticeEquiv_symm_apply (v 0, v 1)

lemma tors_mem (τ : ℍ) (a b n : ℤ) (hn : n ≠ 0) :
    (a*(τ:ℂ) + b) / n ∈ lat τ ↔ n ∣ a ∧ n ∣ b := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [mem_lat]
  constructor
  · rintro ⟨u,v,e⟩
    have : a = n*u ∧ b = n*v := by
      apply indep_int τ
      push_cast
      linear_combination (div_eq_iff h).mp e.symm
    exact ⟨⟨_,this.1⟩,⟨_,this.2⟩⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨u,v,(eq_div_iff h).mpr (by push_cast; ring)⟩

variable (γ : SL(2, ℤ))

lemma denom_SL (τ : ℍ) : denom γ τ = (γ 1 0 : ℂ)*τ + γ 1 1 := by
  simpa using ModularGroup.denom_apply γ τ

lemma denom_mul (τ : ℍ) :
    denom γ τ * ((γ • τ : ℍ):ℂ) = (γ 0 0 : ℂ)*τ + γ 0 1 := by
  rw [coe_specialLinearGroup_apply]
  have e : _ := mul_div_cancel₀ ((γ 0 0 : ℂ)*τ + γ 0 1) (denom_ne_zero γ τ)
  simpa [denom_SL] using e

open Matrix in
lemma denom_linv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (v 0 * ((γ • τ : ℍ):ℂ) + v 1) =
      (v ᵥ* γ.val) 0 * (τ:ℂ) + (v ᵥ* γ.val) 1 := by
  rw [mul_add, mul_left_comm _ (v 0 : ℂ), denom_mul, denom_SL]
  simp only [vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  ring

open Matrix in
lemma denom_latEquiv (τ : ℍ) (v : Fin 2 → ℤ) :
    denom γ τ * (latEquiv (γ • τ) v : ℂ) = (latEquiv τ (v ᵥ* γ.val) : ℂ) := by
  rw [latEquiv_apply, denom_linv, latEquiv_apply]

open Matrix in
lemma std_scale (τ : ℍ) :
    LatticeScale (stdPair (γ • τ)) (stdPair τ) (denom γ τ) where
  ne := denom_ne_zero _ _
  mem z := by
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv τ).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) (v ᵥ* γ⁻¹.val) : ℂ) = z := by
        apply mul_left_cancel₀ (denom_ne_zero γ τ)
        rw [denom_latEquiv, vecMul_vecMul]
        have hi : γ⁻¹.val * γ.val = 1 :=
          congrArg (fun δ : SL(2, ℤ) => δ.val) (inv_mul_cancel γ)
        rw [hi, vecMul_one, hv]
      exact e ▸ (latEquiv _ _).property
    · intro h
      obtain ⟨v,hv⟩ := (latEquiv (γ • τ)).surjective ⟨_,h⟩
      have e : (latEquiv (γ • τ) v : ℂ) = z := congrArg Subtype.val hv
      rw [← e, denom_latEquiv]
      exact (latEquiv _ _).property

private lemma det_scale {a b c d : ℤ}
    (h : a*(τ:ℂ) + b = t*τ') (j : c*(τ:ℂ) + d = t) :
    ((a*d - b*c : ℤ):ℝ) * τ.im = Complex.normSq t * τ'.im := by
  have e : (a*(τ:ℂ) + b) * starRingEnd ℂ (c*(τ:ℂ) + d) =
      (Complex.normSq t:ℂ) * τ' := by
    rw [h, j, mul_right_comm, Complex.mul_conj]
  have g := congrArg Complex.im e
  simp [-map_add, -map_mul] at g
  push_cast
  linear_combination g

private lemma scale_im_le (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im ≤ Complex.normSq t * τ'.im := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have hpos : 0 < ((a*d - b*c : ℤ):ℝ) :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos (Complex.normSq_pos.mpr s.ne) τ'.im_pos)
      τ.im_pos.le
  have hp : 0 < a*d - b*c := by exact_mod_cast hpos
  rw [← e]
  exact le_mul_of_one_le_left τ.im_pos.le (by exact_mod_cast (show 1 ≤ a*d - b*c by omega))

lemma LatticeScale.im_eq (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    τ.im = Complex.normSq t * τ'.im := by
  refine le_antisymm (scale_im_le s) ?_
  have h := scale_im_le s.inv
  rwa [map_inv₀, le_inv_mul_iff₀ (Complex.normSq_pos.mpr s.ne)] at h

lemma LatticeScale.modular (s : LatticeScale (stdPair τ') (stdPair τ) t) :
    ∃ γ : SL(2, ℤ), γ • τ = τ' ∧ denom γ τ = t := by
  obtain ⟨a,b,h⟩ := mem_lat.mp ((s.mem _).mpr (tau_mem τ'))
  obtain ⟨c,d,j⟩ := mem_lat.mp ((s.mem _).mpr (one_lat τ'))
  rw [mul_one] at j
  have e := det_scale h j
  have ed : ((a*d - b*c : ℤ):ℝ) = 1 :=
    mul_right_cancel₀ τ.im_ne_zero (by rw [e, one_mul, ← s.im_eq])
  have ed' : a*d - b*c = 1 := by exact_mod_cast ed
  let γ : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two]⟩
  have hd : denom γ τ = t := by rw [denom_SL]; exact j
  refine ⟨γ, UpperHalfPlane.ext (mul_left_cancel₀ (denom_ne_zero γ τ) ?_), hd⟩
  rw [denom_mul, hd]
  exact h

/-! ### Eisenstein series and j -/

open ModularForm EisensteinSeries

lemma std_G (τ : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (stdPair τ).G k = 2 * riemannZeta k * E hk τ := by
  calc
    _ = ∑' v, eisSummand k v τ := by
      unfold PeriodPair.G
      rw [← (latEquiv τ).tsum_eq]
      refine tsum_congr fun v => ?_
      rw [latEquiv_apply, eisSummand, zpow_neg, zpow_natCast]
    _ = _ := by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
        show E hk τ = 1/2 * eisensteinSeries (N:=1) 0 k τ from rfl]
      ring

lemma tate_sq : (tatePeriod)^2 = -4*(Real.pi:ℂ)^2 := by
  rw [tatePeriod, mul_pow, Complex.I_sq]
  ring

lemma std_g₂ (τ : ℍ) : (stdPair τ).g₂ = (tatePeriod)^4 * E₄ τ / 12 := by
  rw [g₂, std_G τ (by decide), show (tatePeriod)^4 = ((tatePeriod)^2)^2 from by ring, tate_sq]
  norm_num [riemannZeta_four, E₄]; ring

lemma zeta_six : riemannZeta 6 = (Real.pi:ℂ)^6 / 945 := by
  have h := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
  norm_num [show bernoulli 6 = 1/42 by decide +kernel] at h
  rw [h]; ring

lemma std_g₃ (τ : ℍ) : (stdPair τ).g₃ = -((tatePeriod)^6) * E₆ τ / 216 := by
  rw [g₃, std_G τ (by decide), show (tatePeriod)^6 = ((tatePeriod)^2)^3 from by ring, tate_sq]
  norm_num [zeta_six, E₆]; ring

lemma std_disc (τ : ℍ) :
    disc (stdPair τ).g₂ (stdPair τ).g₃ = (tatePeriod)^12 * ModularForm.discriminant τ := by
  rw [disc, std_g₂, std_g₃, discriminant_eq_E₄_cube_sub_E₆_sq]; ring

lemma j_pairJ (τ : ℍ) : j τ = pairJ (stdPair τ) := by
  rw [j, pairJ, invariant, std_disc, std_g₂,
    show 1728 * ((tatePeriod)^4 * E₄ τ / 12)^3 = (tatePeriod)^12 * (E₄ τ)^3 by ring,
    mul_div_mul_left _ _ (pow_ne_zero 12 tatePeriod_ne_zero)]

lemma j_eq_iff : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' := by
  rw [j_pairJ, j_pairJ, eq_comm, pairJ_eq]
  constructor
  · rintro ⟨_,s⟩; obtain ⟨g,h,_⟩ := s.modular; exact ⟨g,h⟩
  · rintro ⟨g,rfl⟩; exact ⟨_,std_scale g τ⟩

lemma j_smul (τ : ℍ) : j (γ • τ) = j τ := (j_eq_iff.mpr ⟨γ,rfl⟩).symm

open scoped Manifold

lemma holo_j : MDiff j :=
  (E₄.holo'.pow _).div CuspForm.discriminant.holo' discriminant_ne_zero

lemma limit_q {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F Γ k] (f : F) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    Tendsto (⇑f) atImInfty (𝓝 ((qExpansion h f).coeff 0)) := by
  simpa [qExpansion_coeff] using
    (((ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).congr
        (fun z => SlashInvariantFormClass.eq_cuspFunction f z hΓ hh.ne'))

lemma limit_E₄ : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  simpa only [E₄, E_qExpansion_coeff_zero _ (by decide : Even 4)] using
    limit_q E₄ one_pos one_mem_strictPeriods_SL

lemma limit_E₆ : Tendsto (⇑E₆) atImInfty (𝓝 1) := by
  simpa only [E₆, E_qExpansion_coeff_zero _ (by decide : Even 6)] using
    limit_q E₆ one_pos one_mem_strictPeriods_SL

lemma limit_j_inv (c : ℂ) : Tendsto (fun z => 1 / (j z - c)) atImInfty (𝓝 0) := by
  have d : Tendsto (ModularForm.discriminant) atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have h : Tendsto (fun z => (ModularForm.discriminant) z / (E₄ z ^ 3 - c * (ModularForm.discriminant) z)) atImInfty (𝓝 0) := by
    simpa using! d.div ((limit_E₄.pow 3).sub (d.const_mul c)) (by simp)
  refine h.congr fun z => ?_
  rw [j, div_sub' (discriminant_ne_zero z), mul_comm c]
  simp

open scoped ModularForm

lemma surj_j : Function.Surjective j := by
  intro c
  by_contra! h
  let f z := 1 / (j z - c)
  have hs (γ : SL(2, ℤ)) : f ∣[(0 : ℤ)] γ = f := by
    funext z
    rw [SL_slash_apply, show f (γ • z) = f z by simp only [f,j_smul]]
    simp
  let F : CuspForm 𝒮ℒ 0 := {
    toFun := f
    holo' := mdifferentiable_const.div (holo_j.sub mdifferentiable_const)
      (fun z => sub_ne_zero.mpr (h z))
    slash_action_eq' := by rintro _ ⟨γ,rfl⟩; exact hs γ
    zero_at_cusps' := by
      intro c' hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      change IsZeroAtImInfty (f ∣[(0:ℤ)] γ)
      rw [hs]
      exact limit_j_inv c
  }
  obtain ⟨a,ha⟩ := ModularFormClass.levelOne_weight_zero_const F
  change f = _ at ha
  have : a = 0 := tendsto_nhds_unique (show Tendsto f atImInfty (𝓝 a) by
    rw [ha]; exact tendsto_const_nhds) (limit_j_inv c)
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr (h UpperHalfPlane.I))
    ((congrFun ha _).trans this)

theorem JTheory.assemblyStep : JTheory := ⟨holo_j, j_eq_iff, surj_j⟩

lemma exists_scale_of_j {L : PeriodPair} (h : j τ = pairJ L) :
    ∃ a, LatticeScale (stdPair τ) L a :=
  pairJ_eq.mp ((j_pairJ _).symm.trans h)

lemma exists_scale_std (L : PeriodPair) : ∃ τ a, LatticeScale (stdPair τ) L a := by
  obtain ⟨τ,h⟩ := surj_j (pairJ L)
  exact ⟨τ,exists_scale_of_j h⟩

lemma uniformizing_pair (p q : ℂ) (h : disc p q ≠ 0) :
    ∃ L : PeriodPair, L.g₂ = p ∧ L.g₃ = q := by
  obtain ⟨τ,hτ⟩ := surj_j (invariant p q)
  rw [j_pairJ] at hτ
  obtain ⟨t,ht,hp,hq⟩ := scale_of_invariant (disc_ne _) h hτ
  have s := scalePair_scale (stdPair τ) t ht
  exact ⟨_,s.g₂.trans hp.symm,s.g₃.trans hq.symm⟩

/-! ### Exponential symbol -/

def ex (z : ℂ) : ℂ := Complex.exp ((tatePeriod)*z)

lemma ex_add (z t : ℂ) : ex (z+t) = ex z * ex t := by
  rw [ex, mul_add, Complex.exp_add]; rfl

lemma ex_sub (z t : ℂ) : ex (z-t) = ex z / ex t := by
  rw [ex, mul_sub, Complex.exp_sub]; rfl

@[simp] lemma ex_neg (z : ℂ) : ex (-z) = (ex z)⁻¹ := by simp [ex, Complex.exp_neg]
@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]
@[simp] lemma ex_one : ex 1 = 1 := by simp [ex]
@[simp] lemma ex_ne (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _

lemma ex_nat (n : ℕ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm (tatePeriod), Complex.exp_nat_mul]

lemma ex_int (n : ℤ) (z : ℂ) : ex (n*z) = ex z ^ n := by
  simp [ex, mul_left_comm (tatePeriod), Complex.exp_int_mul]

@[simp] lemma ex_ic (n : ℤ) : ex n = 1 := by simpa using ex_int n 1
@[simp] lemma ex_nc (n : ℕ) : ex n = 1 := by simpa using ex_nat n 1

lemma ex_eq_one : ex z = 1 ↔ ∃ n : ℤ, z = n := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm (tatePeriod)]
  exact mul_left_inj' tatePeriod_ne_zero

lemma ex_half : ex (1/2) = -1 := by
  rw [ex, tatePeriod, show 2*(Real.pi:ℂ)*Complex.I*(1/2)=Real.pi*Complex.I by ring,
    Complex.exp_pi_mul_I]

lemma ex_q (h : ℝ) (z : ℂ) : ex (z/h) = Function.Periodic.qParam h z := by
  rw [ex, tatePeriod, Function.Periodic.qParam, ← mul_div_assoc]

lemma ex_lt (τ : ℍ) : ‖ex τ‖ < 1 := norm_exp_two_pi_I_lt_one τ

lemma ex_lt' (h : 0 < z.im) : ‖ex z‖ < 1 := ex_lt ⟨_,h⟩

lemma ex_deriv (z : ℂ) : HasDerivAt ex ((tatePeriod) * ex z) z := by
  rw [mul_comm]
  simpa [ex] using! ((hasDerivAt_id' z).const_mul (tatePeriod)).cexp

lemma ex_ana (z : ℂ) : AnalyticAt ℂ ex z := by unfold ex; fun_prop

lemma ex_ana_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun t => ex (f t)) x := (ex_ana _).comp h

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveWeak
section

/-!
# Weakly holomorphic modular forms

We use the principal congruence subgroup and impose Laurent expansion
after slashing by each element of SL₂(ℤ); i.e. at each cusp.
The finite-level slash action is written `act k γ f`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups Modular
open scoped Manifold

structure Weak (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  fixed : InvAt k Γ(N) f
  holo : MDiff f
  expansions (γ : SL(2, ℤ)) : Expands N (f ∣[k] γ)

variable {N M : ℕ} {Γ : Subgroup SL(2, ℤ)} {k l : ℤ} {f g : ℍ → ℂ}

def slashBundle (h : InvAt k Γ f) : SlashInvariantForm Γ k :=
  ⟨f, by
    rintro _ ⟨γ, hγ, rfl⟩
    exact h γ hγ⟩

lemma period_of_gamma (h : InvAt k Γ(N) f) : Period N f :=
  SlashInvariantFormClass.periodic_comp_ofComplex (slashBundle h)
    (by rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _)

lemma period_of_gamma1 (h : InvAt k (Gamma1 N) f) : Period 1 f :=
  SlashInvariantFormClass.periodic_comp_ofComplex (slashBundle h)
    (by rw [strictPeriods_Gamma1, Nat.cast_one]; exact AddSubgroup.mem_zmultiples _)

lemma slash_weight_zero (f : ℍ → ℂ) (γ : SL(2, ℤ)) (z : ℍ) :
    (f ∣[(0 : ℤ)] γ) z = f (γ • z) := by simp [SL_slash_apply]

lemma one_slash (γ : SL(2, ℤ)) : (1 : ℍ → ℂ) ∣[(0 : ℤ)] γ = 1 := by
  funext z; rw [slash_weight_zero]; rfl

lemma inv_slash (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) :
    f⁻¹ ∣[-k] γ = (f ∣[k] γ)⁻¹ := by
  simpa only [zero_sub, one_div, one_slash] using div_slash_SL2 0 k γ 1 f

namespace Weak

lemma period (hf : Weak N k f) : Period N f := period_of_gamma hf.fixed

lemma slash (hf : Weak N k f) (γ : SL(2, ℤ)) : Weak N k (f ∣[k] γ) where
  fixed := hf.fixed.slash_SL γ
  holo := hf.holo.slash k γ
  expansions δ := by rw [← SlashAction.slash_mul]; exact hf.expansions _

lemma expands (hf : Weak N k f) : Expands N f := by
  simpa only [SlashAction.slash_one] using hf.expansions 1

lemma has (hf : Weak N k f) : HasExpansion N f (expansion N f) := hf.expands.has

lemma hasSum [NeZero N] (hf : Weak N k f) (z : ℍ) :
    LaurentSeries.HasSumAt (expansion N f) (q N z) (f z) :=
  hf.has.hasSum hf.period hf.holo z

lemma ext [NeZero N] (hf : Weak N k f) (hg : Weak N l g) (e : expansion N f = expansion N g) :
    f = g := by
  funext z
  exact (hf.hasSum z).unique (e.symm ▸ hg.hasSum z)

lemma zero : Weak N k 0 where
  fixed := .zero
  holo := mdifferentiable_const
  expansions _ := by rw [SlashAction.zero_slash]; exact HasExpansion.zero.expands

lemma one : Weak N 0 1 where
  fixed γ _ := one_slash γ
  holo := mdifferentiable_const
  expansions _ := by rw [one_slash]; exact HasExpansion.one.expands

lemma add (hf : Weak N k f) (hg : Weak N k g) : Weak N k (f + g) where
  fixed := hf.fixed.add hg.fixed
  holo := hf.holo.add hg.holo
  expansions γ := by rw [SlashAction.add_slash]; exact (hf.expansions γ).add (hg.expansions γ)

lemma smul (hf : Weak N k f) (c : ℂ) : Weak N k (c • f) where
  fixed := hf.fixed.smul c
  holo := mdifferentiable_const.mul hf.holo
  expansions γ := by rw [SL_smul_slash]; exact (hf.expansions γ).smul _

lemma neg (hf : Weak N k f) : Weak N k (-f) := by simpa using hf.smul (-1)

lemma const (c : ℂ) : Weak N 0 (fun _ => c) := by
  convert! one.smul c
  simp

lemma sub (hf : Weak N k f) (hg : Weak N k g) : Weak N k (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : Weak N k f) (hg : Weak N l g) : Weak N (k + l) (f * g) where
  fixed γ hγ := by rw [mul_slash_SL2, hf.fixed γ hγ, hg.fixed γ hγ]
  holo := hf.holo.mul hg.holo
  expansions γ := by rw [mul_slash_SL2]; exact (hf.expansions γ).mul (hg.expansions γ)

lemma pow (hf : Weak N k f) (n : ℕ) : Weak N (k * n) (f ^ n) := by
  induction n with
  | zero => simpa using (one (N := N))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hf

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, Weak N k (f i)) :
    Weak N k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma cast (hf : Weak N k f) (e : k = l) : Weak N l f := e ▸ hf

lemma slash_level_one (hf : Weak 1 k f) (γ : SL(2, ℤ)) : f ∣[k] γ = f :=
  hf.fixed γ (mem_Gamma_one γ)

variable [NeZero N]

lemma inv (hf : Weak N k f) (hne : ∀ z, f z ≠ 0) : Weak N (-k) f⁻¹ where
  fixed γ hγ := by rw [inv_slash, hf.fixed γ hγ]
  holo := hf.holo.inv hne
  expansions γ := by rw [inv_slash]; exact (hf.expansions γ).inv

lemma div (hf : Weak N k f) (hg : Weak N l g) (hne : ∀ z, g z ≠ 0) :
    Weak N (k - l) (f / g) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul (hg.inv hne)

lemma zpow (hf : Weak N k f) (n : ℤ) (hne : ∀ z, f z ≠ 0) :
    Weak N (k * n) (f ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    convert! (hf.pow (n+1)).inv (fun z => pow_ne_zero _ (hne z)) using 1
    exact mul_neg k ((n+1 : ℕ) : ℤ)

lemma mkSlow (h : InvAt k Γ(N) f) (hd : MDiff f)
    (hs : ∀ γ : SL(2, ℤ), Slow (f ∣[k] γ)) : Weak N k f :=
  ⟨h, hd, fun γ => (hs γ).expands (period_of_gamma (h.slash_SL γ)) (hd.slash k γ)⟩

lemma level [NeZero M] (hf : Weak N k f) (h : InvAt k Γ(M) f) : Weak M k f :=
  mkSlow h hf.holo fun γ => (hf.expansions γ).slow

lemma mono [NeZero M] (hf : Weak N k f) (h : N ∣ M) : Weak M k f :=
  hf.level (hf.fixed.mono (gamma_le h))

lemma of_one (hf : Weak 1 k f) : Weak N k f := hf.mono (one_dvd N)

end Weak

/-! ## Matching Mathlib forms -/

def Bounded (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] γ)

def Decays (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), IsZeroAtImInfty (f ∣[k] γ)

open scoped ModularGroup

lemma leSL (Γ : Subgroup SL(2, ℤ)) : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ := by
  rintro _ ⟨γ, -, rfl⟩; exact ⟨γ, rfl⟩

def bundle (h : InvAt k Γ f) (hd : MDiff f) (hb : Bounded k f) : ModularForm Γ k :=
  ⟨slashBundle h, hd, fun hc => (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (leSL Γ))).mpr
    fun γ _ => hb γ⟩

def bundleCusp (h : InvAt k Γ f) (hd : MDiff f) (hb : Decays k f) : CuspForm Γ k :=
  ⟨slashBundle h, hd, fun hc => (OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (leSL Γ))).mpr
    fun γ _ => hb γ⟩

lemma Bounded.infty (hb : Bounded k f) : IsBoundedAtImInfty f := by
  simpa only [SlashAction.slash_one] using hb 1

lemma Decays.bounded (hb : Decays k f) : Bounded k f :=
  fun γ => (hb γ).isBoundedAtImInfty

lemma Bounded.weak [NeZero N] (hb : Bounded k f) (h : InvAt k Γ(N) f) (hd : MDiff f) :
    Weak N k f where
  fixed := h
  holo := hd
  expansions γ := (hasExpansion_qExpansion (period_of_gamma (h.slash_SL γ))
    (hd.slash k γ) (hb γ)).expands

section forms

variable {F : Type*} [FunLike F ℍ ℂ] {H : Subgroup (GL (Fin 2) ℝ)}

lemma fixed [SlashInvariantFormClass F Γ k] (f : F) : InvAt k Γ f :=
  fun γ hγ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

lemma bounded [ModularFormClass F H k] [H.IsArithmetic] (f : F) : Bounded k f :=
  fun γ => ModularFormClass.bdd_at_infty_slash f γ

lemma decays [CuspFormClass F H k] [H.IsArithmetic] (f : F) : Decays k f :=
  fun γ => CuspFormClass.zero_at_infty_slash f γ

lemma weak_level_one [ModularFormClass F 𝒮ℒ k] (f : F) : Weak 1 k f :=
  (bounded f).weak (fun γ _ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, rfl⟩)
    (ModularFormClass.holo f)

lemma has_level_one [ModularFormClass F 𝒮ℒ k] (f : F) :
    HasExpansion 1 f (qExpansion 1 f) :=
  hasExpansion_one (weak_level_one f).period (ModularFormClass.holo f) (bounded f).infty

variable [NeZero N]

lemma weak_gamma [ModularFormClass F Γ(N) k] (f : F) : Weak N k f :=
  (bounded f).weak (fixed f) (ModularFormClass.holo f)

lemma weak_gamma1 [ModularFormClass F (Gamma1 N) k] (f : F) : Weak N k f :=
  (bounded f).weak ((fixed f).mono (gamma_le_gamma1 N)) (ModularFormClass.holo f)

lemma has_gamma [ModularFormClass F Γ(N) k] (f : F) :
    HasExpansion N f (qExpansion N f) :=
  hasExpansion_qExpansion (weak_gamma f).period (ModularFormClass.holo f) (bounded f).infty

lemma has_gamma1 [ModularFormClass F (Gamma1 N) k] (f : F) :
    HasExpansion 1 f (qExpansion 1 f) :=
  hasExpansion_one (period_of_gamma1 (fixed f)) (ModularFormClass.holo f) (bounded f).infty

end forms

def Weak.bundleOne (hf : Weak 1 k f) (hb : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ k :=
  (bundle hf.fixed hf.holo (fun γ => by rw [hf.slash_level_one]; exact hb)).copy f rfl
    Gamma_one_coe_eq_SL.symm

def Weak.bundleOneCusp (hf : Weak 1 k f) (hb : IsZeroAtImInfty f) : CuspForm 𝒮ℒ k :=
  (bundleCusp hf.fixed hf.holo (fun γ => by rw [hf.slash_level_one]; exact hb)).copy f rfl
    Gamma_one_coe_eq_SL.symm

/-! ## Finite-level action -/

abbrev Deck (N : ℕ) := SL(2, ZMod N)

def rep (α : Deck N) : SL(2, ℤ) :=
  Classical.epsilon fun γ => red N γ = α

lemma red_rep (α : Deck N) : red N (rep α) = α :=
  Classical.epsilon_spec (SL2_surjective_mod _ _)

def act (k : ℤ) (α : Deck N) (f : ℍ → ℂ) : ℍ → ℂ :=
  f ∣[k] rep α

lemma act_mul (k l : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act (k + l) α (f * g) = act k α f * act l α g := mul_slash_SL2 ..

lemma act_div (k l : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act (k - l) α (f / g) = act k α f / act l α g := div_slash_SL2 ..

lemma act_add (k : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act k α (f + g) = act k α f + act k α g := SlashAction.add_slash ..

lemma act_sub (k : ℤ) (α : Deck N) (f g : ℍ → ℂ) :
    act k α (f - g) = act k α f - act k α g := by
  unfold act; rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, sub_eq_add_neg]

lemma act_ne_zero (hf : ∀ z, f z ≠ 0) (k : ℤ) (α : Deck N) (z : ℍ) :
    act k α f z ≠ 0 := by
  rw [act, SL_slash_apply]
  exact mul_ne_zero (hf _) (zpow_ne_zero _ (denom_ne_zero _ z))

namespace Weak

lemma acted (hf : Weak N k f) (α : Deck N) : Weak N k (act k α f) :=
  hf.slash _

lemma act_red (hf : Weak N k f) (γ : SL(2, ℤ)) :
    act k (red N γ) f = f ∣[k] γ :=
  hf.fixed.congr_red (red_rep _)

lemma act_act (hf : Weak N k f) (α β : Deck N) :
    act k β (act k α f) = act k (α * β) f := by
  simpa only [map_mul, red_rep, SlashAction.slash_mul] using! (hf.act_red (rep α * rep β)).symm

lemma act_one (hf : Weak N k f) : act k (1 : Deck N) f = f := by
  simpa only [map_one, SlashAction.slash_one] using hf.act_red 1

end Weak

lemma Weak.trace [NeZero N] (hf : Weak N k f) :
    Weak 1 k (∑ α : Deck N, act k α f) := by
  apply (sum fun α _ => hf.acted α).level
  intro γ _
  rw [SlashAction.sum_slash]
  simp_rw [← (hf.acted _).act_red, hf.act_act]
  exact Equiv.sum_comp (Equiv.mulRight (red N γ)) (fun α => act k α f)

/-! ## Generation by separating forms -/

structure Closed (P : ℤ → (ℍ → ℂ) → Prop) : Prop where
  zero {k : ℤ} : P k 0
  sub {k : ℤ} {f g : ℍ → ℂ} : P k f → P k g → P k (f - g)
  mul {k l : ℤ} {f g : ℍ → ℂ} : P k f → P l g → P (k + l) (f * g)
  const (c : ℂ) : P 0 (fun _ => c)

namespace Closed

variable {P : ℤ → (ℍ → ℂ) → Prop}

lemma one (h : Closed P) : P 0 1 := h.const 1

lemma add (h : Closed P) (hf : P k f) (hg : P k g) : P k (f + g) := by
  simpa using h.sub hf (h.sub h.zero hg)

lemma smul (h : Closed P) (c : ℂ) (hf : P k f) : P k (c • f) :=
  zero_add k ▸ h.mul (h.const c) hf

lemma pow (h : Closed P) (hf : P k f) (n : ℕ) : P (k * n) (f ^ n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact h.mul ih hf

set_option maxHeartbeats 1200000 in
/-- If a putative generating family separates nonidentity deck transformations
(with invertible differences), generation follows from level one. -/
theorem generate (h : Closed P) [NeZero N]
    (base : ∀ k f, Weak 1 k f → P k f)
    (sep : ∀ α : Deck N, α ≠ 1 → ∃ l g, Weak N l g ∧ P l g ∧
      ∀ z, g z ≠ act l α g z)
    (hf : Weak N k f) : P k f := by
  -- Build a mask that still lets us use level-one traces.
  have mask (S : Finset (Deck N)) (hne : 1 ∉ S) :
      ∃ w : Deck N → ℍ → ℂ, w 1 = 1 ∧ (∀ α ∈ S, w α = 0) ∧
        ∀ k f, Weak N k f → P k (∑ β, w β * act k β f) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, rfl, by simp, fun k f hf => ?_⟩
      simpa only [one_mul] using base _ _ hf.trace
    | @insert α S _ ih =>
      simp only [Finset.mem_insert, not_or] at hne
      obtain ⟨w, one, zero, hw⟩ := ih hne.2
      obtain ⟨l, g, hg, pg, nz⟩ := sep α⁻¹ (by simpa using Ne.symm hne.1)
      let g' := act l α⁻¹ g
      let d := g - g'
      have hg' : Weak N l g' := hg.acted _
      have hd : Weak N l d := hg.sub hg'
      have dn : ∀ z, d z ≠ 0 := fun z => sub_ne_zero.mpr (nz z)
      refine ⟨fun β => w β * ((g - act l β g') / act l β d), ?_, ?_, fun k f hf => ?_⟩
      · dsimp only
        rw [one, hg'.act_one, hd.act_one, one_mul]
        exact funext fun z => div_self (dn z)
      · intro β hβ
        dsimp only
        rcases Finset.mem_insert.mp hβ with rfl | hβ
        · dsimp only [g']
          rw [hg.act_act, inv_mul_cancel, hg.act_one, sub_self, div_eq_mul_inv, zero_mul, mul_zero]
        · rw [zero β hβ, zero_mul]
      · -- Split using f/d and g' f/d.
        have h₁ := hf.div hd dn
        have p := h.sub (h.mul pg (hw _ _ h₁)) (hw _ _ (hg'.mul h₁))
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at p
        convert! p using 1
        · omega
        refine Finset.sum_congr rfl fun β _ => ?_
        dsimp only
        rw [act_mul, act_div]
        simp only [div_eq_mul_inv]
        ring
  obtain ⟨w, one, zero, hw⟩ := mask (Finset.univ.erase 1) (by simp)
  have p := hw _ _ hf
  rw [Finset.sum_eq_single 1] at p
  · simpa only [one, one_mul, hf.act_one] using p
  · intro β _ hβ
    rw [zero β (by simp [hβ]), zero_mul]
  · simp

end Closed

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveLevel
section

/-!
# Level one

* Weak level-one forms are generated (in each weight) by E₄, E₆, Δ and 1/Δ.
  In particular generated by forms with ℤ coefficients.
* Weak level-one functions (weight zero) with rational q-expansion are
  polynomials in j over ℚ.

These follow quickly by clearing with Δ and applying
`OAI.NumberTheory.Transcendence.Exponential.ME.Modular.level_poly`, which works over any subring.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane ModularForm LaurentSeries

/-- Coefficients in a subring. -/
def Over (R : Subring ℂ) (s : ℂ⸨X⸩) : Prop := ∀ n, s.coeff n ∈ R

/-- Rationals in ℂ. -/
def rats : Subring ℂ := (algebraMap ℚ ℂ).range

lemma mem_rats {z : ℂ} : z ∈ rats ↔ ∃ q : ℚ, (q : ℂ) = z := by
  simp [rats]

variable {R : Subring ℂ} {s t : ℂ⸨X⸩}

lemma over_iff : Over R s ↔ s ∈ (mapHom R.subtype).range := by
  change _ ↔ s ∈ Set.range (mapHom R.subtype)
  rw [mem_range_mapHom]
  simp [Over]

lemma Over.add (hs : Over R s) (ht : Over R t) : Over R (s + t) :=
  over_iff.mpr (add_mem (over_iff.mp hs) (over_iff.mp ht))

lemma Over.mul (hs : Over R s) (ht : Over R t) : Over R (s * t) :=
  over_iff.mpr (mul_mem (over_iff.mp hs) (over_iff.mp ht))

lemma Over.pow (hs : Over R s) (n : ℕ) : Over R (s ^ n) :=
  over_iff.mpr (pow_mem (over_iff.mp hs) n)

lemma Over.expand (hs : Over R s) (d : ℕ+) : Over R (LaurentSeries.expand d s) := by
  intro i
  rw [coeff_expand]
  split
  · exact hs _
  · exact R.zero_mem

lemma over_coe {p : PowerSeries ℂ} :
    Over R p ↔ ∀ n, p.coeff n ∈ R := by
  refine ⟨fun h n => ?_, fun h n => ?_⟩
  · rw [← coeff_coe_powerSeries]; exact h _
  · rcases lt_or_ge n 0 with hn | hn
    · rw [(hasOrder_coe p).coeff_eq_zero hn]
      exact R.zero_mem
    · lift n to ℕ using hn
      rw [coeff_coe_powerSeries]
      exact h _

lemma Over.inv_monic (hs : Over R s) {n : ℤ} (ho : s.HasOrder n) (h : s.coeff n = 1) :
    Over R s⁻¹ := by
  rw [over_iff] at hs ⊢
  obtain ⟨x, rfl⟩ := hs
  have ho' := (hasOrder_mapHom_iff (show Function.Injective R.subtype from
    Subtype.val_injective)).mp ho
  rw [coeff_mapHom] at h
  have hx : x.coeff n = 1 := Subtype.ext h
  obtain ⟨u, rfl⟩ := ho'.isUnit (hx ▸ isUnit_one)
  exact ⟨↑(u⁻¹), eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])⟩

variable {k : ℤ} {f : ℍ → ℂ}

open scoped MatrixGroups

lemma weakE4 : Weak 1 4 E₄ := weak_level_one _
lemma weakE6 : Weak 1 6 E₆ := weak_level_one _

lemma weakD : Weak 1 12 discriminant := weak_level_one CuspForm.discriminant

lemma weakDinv : Weak 1 (-12) discriminant⁻¹ := weakD.inv discriminant_ne_zero

lemma j_eq : j = (⇑E₄)^3 * discriminant⁻¹ := by
  funext z
  rw [j, div_eq_mul_inv]; rfl

lemma weakJ : Weak 1 0 j := by
  rw [j_eq]
  exact (weakE4.pow 3).mul weakDinv

lemma zeroD : IsZeroAtImInfty discriminant := by
  simpa only [SlashAction.slash_one] using! decays CuspForm.discriminant 1

lemma Weak.clear (hf : Weak 1 k f) : ∃ (n : ℕ) (g : ModularForm 𝒮ℒ (k + 12 * n)),
    ⇑g = f * discriminant ^ n := by
  obtain ⟨n, hn⟩ := hf.expands.mul_pow weakD.expands zeroD
  exact ⟨n, (hf.mul (weakD.pow n)).bundleOne hn, rfl⟩

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular

private lemma over_iff_q (f : ModularForm 𝒮ℒ k) :
    Over R (expansion 1 f) ↔ QOver R f := by
  rw [(has_level_one f).eq, over_coe, QOver.iff_coeff]

section
variable (R)

lemma overE4 : Over R (expansion 1 E₄) :=
  (over_iff_q E₄).mpr (.eisen4 R)

lemma overE6 : Over R (expansion 1 E₆) :=
  (over_iff_q E₆).mpr (.eisen6 R)

lemma overD : Over R (expansion 1 discriminant) :=
  (over_iff_q (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).mpr (QOver.discr R)

lemma overDinv : Over R (expansion 1 discriminant⁻¹) := by
  rw [weakD.has.inv.eq]
  refine (overD R).inv_monic (n := 1) ?_ ?_
  · have h := weakD.has.zero_iff.mp zeroD
    unfold HasOrder
    generalize (expansion 1 discriminant).orderTop = m at h ⊢
    induction m with
    | top => simp
    | coe m =>
      rw [WithTop.coe_le_coe]
      rw [WithTop.coe_pos] at h
      omega
  · rw [show expansion 1 discriminant = qExpansion 1 discriminant
        from (has_level_one CuspForm.discriminant).eq,
      show (1:ℤ) = ↑(1:ℕ) by rfl, coeff_coe_powerSeries, discriminant_qExpansion_coeff_one]

lemma overJ : Over R (expansion 1 j) := by
  rw [j_eq, ((weakE4.has.pow 3).mul weakDinv.has).eq]
  exact ((overE4 R).pow 3).mul (overDinv R)

end

private lemma Weak.clear_level (hf : Weak 1 k f) (hr : Over R (expansion 1 f)) :
    ∃ n : ℕ, LevelPoly R (k + 12 * n) (f * discriminant ^ n) := by
  obtain ⟨n, g, hg⟩ := hf.clear
  use n
  rw [← hg]
  apply level_poly
  rw [← over_iff_q, hg, (hf.has.mul (weakD.has.pow n)).eq]
  exact hr.mul ((overD R).pow n)

theorem Closed.base {P : ℤ → (ℍ → ℂ) → Prop} (h : Closed P)
    (h4 : P 4 E₄) (h6 : P 6 E₆) (hd : P 12 discriminant) (hi : P (-12) discriminant⁻¹)
    (k : ℤ) (f : ℍ → ℂ) (hf : Weak 1 k f) :
    P k f := by
  have key (k) (g : ℍ → ℂ) (p : LevelPoly ⊤ k g) : P k g := by
    induction p with
    | zero => exact h.zero
    | add _ _ ih ih' => exact h.add ih ih'
    | term a b c _ hw t _ =>
      rw [hw]
      exact h.mul (h.mul (h.smul t (h.pow h4 a)) (h.pow h6 b)) (h.pow hd c)
  obtain ⟨n, p⟩ := hf.clear_level (R := ⊤) (by intro; trivial)
  convert! h.mul (key _ _ p) (h.pow hi n) using 1
  · omega
  · funext z
    change f z = f z * _ * (discriminant z)⁻¹ ^ n
    rw [inv_pow, mul_assoc]
    simp [discriminant_ne_zero]

theorem Closed.base_int {P : ℤ → (ℍ → ℂ) → Prop} (h : Closed P)
    (p : ∀ k f, Weak 1 k f → Over ⊥ (expansion 1 f) → P k f)
    (k : ℤ) (f : ℍ → ℂ) (hf : Weak 1 k f) :
    P k f :=
  h.base (p _ _ weakE4 (overE4 _)) (p _ _ weakE6 (overE6 _)) (p _ _ weakD (overD _))
    (p _ _ weakDinv (overDinv _)) k f hf

open Polynomial

private lemma rational_poly {w : ℕ} (hf : LevelPoly rats (12 * w) f) :
    ∃ p : ℚ[X], f = aeval j p * discriminant ^ w := by
  induction hf with
  | zero => exact ⟨0, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨p', hp'⟩ := ih'
    exact ⟨p+p', by rw [hp, hp', map_add, add_mul]⟩
  | term a b c hb hw t ht =>
    obtain rfl : b = 0 := by omega
    obtain ⟨m, rfl, rfl⟩ : ∃ m : ℕ, a = 3 * m ∧ w = m+c := ⟨a/3, by omega⟩
    obtain ⟨t, rfl⟩ := mem_rats.mp ht
    refine ⟨C t * X ^ m, ?_⟩
    rw [map_mul, aeval_C, map_pow, aeval_X]
    funext z
    simp [j, div_pow, pow_add, pow_mul]
    field_simp [discriminant_ne_zero]

theorem Weak.polynomial_j (hf : Weak 1 0 f) (hr : Over rats (expansion 1 f)) :
    ∃ p : ℚ[X], f = aeval j p := by
  obtain ⟨n, hn⟩ := hf.clear_level hr
  rw [zero_add] at hn
  obtain ⟨p, hp⟩ := rational_poly hn
  exact ⟨p, funext fun z =>
    mul_right_cancel₀ (pow_ne_zero n (discriminant_ne_zero z)) (congrFun hp z)⟩

lemma Over.level {N : ℕ} [NeZero N] (hf : Weak 1 k f) (hr : Over R (expansion 1 f)) :
    Over R (expansion N f) := by
  rw [(hf.has.expand_one N).eq]; exact hr.expand _

lemma Over.of_level {N : ℕ} [NeZero N] (hf : Weak 1 k f) (hr : Over R (expansion N f)) :
    Over R (expansion 1 f) := by
  intro i
  rw [← hf.has.expand_coeff N]
  exact hr _

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

end
end
end
