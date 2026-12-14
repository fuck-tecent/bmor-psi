import Conjectures.Tfc.Remark11ExplicitOptimizer.JacobiTransport

/-!
# Lower bound for the sum of coordinate energies

The trace of the coordinate conjugates is diagonal on spherical harmonics.
The high degrees give a nonnegative remainder after subtracting a multiple
of the original energy. Keep the exact contributions of the constant and
axial modes. Two one-sided moment bounds suffice for the low modes.

Uses the finite expansion and integration lemmas from SphericalTests,
including local versions of its private L² helpers.
-/

noncomputable section
namespace RemarkTrace
open TfcTf000.SphericalTests TfcRemark11SphereAux

def traceEig (N : ℕ) (α : ℝ) (k : ℕ) :=
  if k = 0 then eig N α 1 else
  ((k:ℝ)*eig N α (k-1)+((k:ℝ)+N-1)*eig N α (k+1))/(2*(k:ℝ)+N-1)

def cut (N : ℕ) (α : ℝ) := min 1 (traceEig N α 1 / eig N α 1)

def bonus (N : ℕ) (α : ℝ) := traceEig N α 1 - cut N α * eig N α 1

def upper (N : ℕ) (α : ℝ) :=
  ((N:ℝ)-α)/(N+α+2)+2*((N:ℝ)-α+2)/(N+α+2)^2

variable {N : ℕ} {α : ℝ}

theorem bonus_nonneg (ha : 0 < α) (han : α < (N:ℝ)) : 0 ≤ bonus N α := by
  have hp : 0 < eig N α 1 := (k_pos_and_strictAnti ha han 1).1
  exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (min_le_right _ _))

end RemarkTrace
end

noncomputable section
namespace RemarkTrace
open MeasureTheory TfcTf000.SphericalTests MvPolynomial TfcRemark11SphereAux
open scoped RealInnerProductSpace
variable {d k N : ℕ} {α : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem diag_sum (s : Finset ℕ) (e : ℕ → V)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪e i,e j⟫ = 0) :
    ‖∑ i ∈ s, e i‖^2 = ∑ i ∈ s, ‖e i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j hj hji => ho i hi j hj hji.symm),
    real_inner_self_eq_norm_sq]

private theorem finite_bound (s : Finset ℕ) (e : ℕ → V)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪e i,e j⟫ = 0)
    (u y : V) {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hc : ∀ i ∈ s, |c i| ≤ 1)
    (hy : ∀ i ∈ s, ⟪y,e i⟫ = r*c i*⟪u,e i⟫) :
    ⟪y,∑ i ∈ s, e i⟫ ≤ r*‖u‖*‖∑ i ∈ s, e i‖ := by
  let z := fun i => c i • e i
  have hz : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪z i,z j⟫ = 0 := by
    intro i hi j hj hij
    simp only [z,real_inner_smul_left,real_inner_smul_right,ho i hi j hj hij,mul_zero]
  have hn : ‖∑ i ∈ s, z i‖ ≤ ‖∑ i ∈ s, e i‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [diag_sum s z hz,diag_sum s e ho]
    refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [show z i = c i • e i from rfl,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc i hi)
  have he : ⟪y,∑ i ∈ s, e i⟫ = r*⟪u,∑ i ∈ s, z i⟫ := by
    rw [inner_sum,inner_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hy i hi,show z i = c i • e i from rfl,real_inner_smul_right,mul_assoc]
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) hr.le
variable {Ω : Type} [TopologicalSpace Ω]
variable [CompactSpace Ω]

private theorem restrictPoly_dense (z : Fin d → C(Ω,ℝ))
    (hs : ∀ x y : Ω, x ≠ y → ∃ i, z i x ≠ z i y) :
    DenseRange (restrictPoly z) := by
  have h : (restrictPoly z).range.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hs x y hxy
    exact ⟨_,⟨z i,⟨X i,aeval_X z i⟩,rfl⟩,hi⟩
  intro f
  exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ h f

variable [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

private theorem polyL2_dense [T2Space Ω] [μ.WeaklyRegular] (z : Fin d → C(Ω,ℝ))
    (hs : ∀ x y : Ω, x ≠ y → ∃ i, z i x ≠ z i y) :
    DenseRange (polyL2 μ z) :=
  (ContinuousMap.toLp_denseRange ℝ μ ℝ (p := 2) (by simp)).comp
    (restrictPoly_dense z hs) (ContinuousMap.toLp 2 μ ℝ).continuous

private theorem polyL2_sum (z : Fin d → C(Ω,ℝ)) (hz : ∀ x, (∑ i, z i x^2) = 1)
    (p : TfcTf000.SphericalTests.Poly d) (s : Finset ℕ) (H : ℕ → TfcTf000.SphericalTests.Poly d)
    (he : ∀ w : Fin d → ℝ, (∑ i, w i^2) = 1 → eval w p = ∑ i ∈ s, eval w (H i)) :
    polyL2 μ z p = ∑ i ∈ s, polyL2 μ z (H i) := by
  have h : restrictPoly z p = ∑ i ∈ s, restrictPoly z (H i) := by
    ext x
    simp only [ContinuousMap.sum_apply,restrictPoly_apply]
    exact he _ (hz x)
  unfold polyL2
  rw [h,map_sum]
omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
private theorem bounded_L2 (f : Ω → ℝ) (hf : Measurable f) {A : ℝ} (ha : ∀ x, |f x| ≤ A) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable A (ae_of_all _ fun x => ha x)
omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
private theorem symmetry (K : Ω → Ω → ℝ) (hm : Measurable (Function.uncurry K))
    (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, (∫ y, K x y ∂μ) = 1)
    (hs : ∀ x y, K x y = K y x)
    (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g) {A B : ℝ}
    (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |g x| ≤ B) :
    (∫ x, act μ K f x*g x ∂μ) = ∫ x, f x*act μ K g x ∂μ := by
  have hi : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x => Integrable.of_integral_ne_zero ?_,?_⟩
    · change (∫ y, K x y ∂μ) ≠ 0
      rw [hr]
      norm_num
    · simp only [Function.uncurry,Real.norm_of_nonneg (hn _ _),hr]
      exact integrable_const _
  have hj : Integrable (Function.uncurry (fun x y => K x y*f y*g x)) (μ.prod μ) := by
    apply (hi.mul_const (A*B)).mono' ((hm.mul (hf.comp measurable_snd)).mul
      (hg.comp measurable_fst)).aestronglyMeasurable
    filter_upwards with z
    change ‖K z.1 z.2*f z.2*g z.1‖ ≤ K z.1 z.2*(A*B)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha _) (hb _) (abs_nonneg _)
      ((abs_nonneg _).trans (ha z.2))) (hn _ _)
  simp_rw [act,← integral_mul_const]
  rw [integral_integral_swap hj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hs x y]; ring)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] in
private theorem pair_L2 {F G : Lp ℝ 2 μ} {f g : Ω → ℝ}
    (hF : (F : Ω → ℝ) =ᵐ[μ] f) (hG : (G : Ω → ℝ) =ᵐ[μ] g) :
    ⟪F,G⟫ = ∫ x, f x*g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF,hG] with x hx hy
  simp only [hx,hy,Real.inner_apply]

private theorem polyL2_coe (z : Fin d → C(Ω,ℝ)) (p : TfcTf000.SphericalTests.Poly d) :
    (polyL2 μ z p : Ω → ℝ) =ᵐ[μ] restrictPoly z p :=
  (restrictPoly z p).coeFn_toLp (p := 2) (𝕜 := ℝ) μ

omit [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem test_bound (g : C(Ω,ℝ)) (x : Ω) : |g x| ≤ ‖g‖ :=
  g.norm_coe_le_norm x

private theorem coord_sq (x : Sphere N) : (∑ i, coord N i x^2) = 1 := by
  have hx : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.2
  change (∑ i, x.val i^2) = 1
  rw [← norm_sq_euc,hx,one_pow]

private theorem coord_sep (x y : Sphere N) (hxy : x ≠ y) : ∃ i, coord N i x ≠ coord N i y := by
  by_contra! h
  apply hxy
  apply Subtype.ext
  ext i
  exact h i

end RemarkTrace
end

noncomputable section

namespace RemarkTrace

open TfcTf000.SphericalTests TfcRemark11SphereAux MvPolynomial MeasureTheory

variable {d N l : ℕ} {α : ℝ}

private lemma lap_X_mul (p : TfcTf000.SphericalTests.Poly d) (i : Fin d) :
    lap (X i * p) = 2 * pderiv i p + X i * lap p := by
  have h (j : Fin d) : pderiv j (pderiv j (X i*p)) =
      (if i = j then 2 * pderiv i p else 0) + X i * pderiv j (pderiv j p) := by
    by_cases e : i = j
    · subst j
      rw [pderiv_mul, pderiv_X_self, one_mul, map_add, pderiv_mul, pderiv_X_self,
        ite_eq_left rfl]
      ring
    · simp only [pderiv_mul, pderiv_X_of_ne e, zero_mul, zero_add, ite_eq_right e]
  simp only [lap,h,Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private lemma harmonic_pd {p : TfcTf000.SphericalTests.Poly d} (hl : lap p = 0) (i : Fin d) :
    lap (pderiv i p) = 0 := by
  have h (j : Fin d) : pderiv j (pderiv j (pderiv i p)) =
      pderiv i (pderiv j (pderiv j p)) := by
    rw [pderiv_comm j i, pderiv_comm j i]
  rw [lap]
  simp_rw [h, ← map_sum]
  change pderiv i (lap p) = 0
  rw [hl, map_zero]

-- Product rule for the homogeneous harmonic component, as in SphericalTests.
private lemma harmonic_radSq {p : TfcTf000.SphericalTests.Poly d} (hp : p.IsHomogeneous l) (hl : lap p = 0) :
    lap (radSq d * p) = C (2*(d:ℝ)+4*l)*p := by
  have hr (j : Fin d) : pderiv j (radSq d) = 2 * X j := by
    simp [radSq,map_sum,pderiv_X,Pi.single_apply]
  have h (i : Fin d) : pderiv i (pderiv i (radSq d*p)) =
      2*p+4*(X i*pderiv i p)+radSq d*pderiv i (pderiv i p) := by
    rw [pderiv_mul,hr,map_add,pderiv_mul,pderiv_mul,pderiv_mul,hr,pderiv_X_self,
      show pderiv i (2 : TfcTf000.SphericalTests.Poly d) = 0 by rw [show (2 : TfcTf000.SphericalTests.Poly d) = 1+1 by ring,map_add,pderiv_one,add_zero]]
    ring
  unfold lap at *
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.mul_sum,hp.sum_X_mul_pderiv,nsmul_eq_mul,map_add,map_mul,map_natCast,map_ofNat,hl]
  ring

private def lowering (l : ℕ) (p : TfcTf000.SphericalTests.Poly (N+1)) (i : Fin (N+1)) :=
  C ((2*(l:ℝ)+N-1)⁻¹) * pderiv i p

private lemma coord_split {p : TfcTf000.SphericalTests.Poly (N+1)} (hp : p.IsHomogeneous l) (hl : lap p = 0)
    (h : 0 < l) (i : Fin (N+1)) :
    let R := lowering l p i
    let H := X i * p - radSq (N+1) * R
    R.IsHomogeneous (l-1) ∧ lap R = 0 ∧ H.IsHomogeneous (l+1) ∧ lap H = 0 := by
  intro R H
  have hr : R.IsHomogeneous (l-1) := (hp.pderiv (i := i)).C_mul _
  have hr' : lap R = 0 := by
    have hh := harmonic_pd hl i
    unfold lap at hh
    simp only [R,lowering,lap,pderiv_C_mul,← Finset.mul_sum,hh,mul_zero]
  refine ⟨hr, hr', ?_, ?_⟩
  · have hd : (radSq (N+1)).IsHomogeneous 2 :=
      IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_X_pow (R := ℝ) j 2
    have hh := hd.mul hr
    rw [show 2 + (l-1) = l+1 by omega] at hh
    have hi : (X i * p).IsHomogeneous (l+1) := by
      rw [Nat.add_comm l 1]; exact (isHomogeneous_X _ _).mul hp
    exact hi.sub hh
  · have hsub (u v : TfcTf000.SphericalTests.Poly (N+1)) : lap (u-v) = lap u - lap v := by
      simp only [lap,map_sub,Finset.sum_sub_distrib]
    have hd : 0 < 2*(l:ℝ)+N-1 := by
      have : 1 ≤ (l:ℝ) := by exact_mod_cast h
      linarith
    have hc : (2*((N+1:ℕ):ℝ)+4*((l-1:ℕ):ℝ)) * (2*(l:ℝ)+N-1)⁻¹ = 2 := by
      rw [Nat.cast_sub h]
      push_cast
      field_simp
      ring
    unfold H
    rw [hsub, lap_X_mul, hl, mul_zero, add_zero, harmonic_radSq hr hr']
    unfold R lowering
    rw [← mul_assoc, ← map_mul, hc, map_ofNat, sub_self]


private lemma coord_norm (x : Sphere N) :
    restrictPoly (coord N) (radSq (N+1)) x = 1 := by
  rw [restrictPoly_apply]
  simp [radSq,coord_sq]

private lemma lower_sum {p : TfcTf000.SphericalTests.Poly (N+1)} (hp : p.IsHomogeneous l) (x : Sphere N) :
    (∑ i, coord N i x * restrictPoly (coord N) (lowering l p i) x) =
      (2*(l:ℝ)+N-1)⁻¹ * ((l:ℝ) * restrictPoly (coord N) p x) := by
  have he := congrArg (eval (fun i => coord N i x)) hp.sum_X_mul_pderiv
  simp [nsmul_eq_mul] at he
  simp [restrictPoly_apply, lowering]
  simp_rw [mul_left_comm (coord N _ x) ((2*(l:ℝ)+N-1)⁻¹)]
  rw [← Finset.mul_sum, he]

private lemma act_add_cont (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f g : C(Sphere N,ℝ)) (x : Sphere N) :
    act (prob N) (normalized α) (fun y => f y + g y) x =
      act (prob N) (normalized α) f x + act (prob N) (normalized α) g x := by
  have hi : Integrable (normalized α x) (prob N) :=
    Integrable.of_integral_ne_zero (by rw [rows_one hn ha han]; norm_num)
  have hc (u : C(Sphere N,ℝ)) :
      Integrable (fun y => normalized α x y * u y) (prob N) := by
    have hu (y) : ‖u y‖ ≤ ‖u‖ := u.norm_coe_le_norm y
    simp_rw [mul_comm (normalized α x _)]
    exact hi.bdd_mul u.continuous.aestronglyMeasurable (ae_of_all _ hu)
  simp only [act,mul_add]
  exact integral_add (hc f) (hc g)

private lemma act_coord (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (p : TfcTf000.SphericalTests.Poly (N+1)) (hp : p.IsHomogeneous l) (hl : lap p = 0)
    (h : 0 < l) (x : Sphere N) (i : Fin (N+1)) :
    act (prob N) (normalized α) (fun y => coord N i y * restrictPoly (coord N) p y) x =
      eig N α (l+1) * (coord N i x * restrictPoly (coord N) p x) +
      (eig N α (l-1) - eig N α (l+1)) * restrictPoly (coord N) (lowering l p i) x := by
  let R := lowering l p i
  let H := X i * p - radSq (N+1) * R
  obtain ⟨hr,hr',hh,hh'⟩ := coord_split hp hl h i
  have he (y : Sphere N) : restrictPoly (coord N) H y =
      coord N i y * restrictPoly (coord N) p y - restrictPoly (coord N) R y := by
    have hx : restrictPoly (coord N) (X i) = coord N i := aeval_X _ _
    simp only [H,map_sub,map_mul,hx,ContinuousMap.sub_apply,ContinuousMap.mul_apply,coord_norm,one_mul]
  have hf : (fun y => coord N i y * restrictPoly (coord N) p y) =
      fun y => restrictPoly (coord N) H y + restrictPoly (coord N) R y := by
    funext y
    rw [he,sub_add_cancel]
  rw [hf,act_add_cont hn ha han,
    (spherical_eigen hn ha han).2 _ H hh hh' x,(spherical_eigen hn ha han).2 _ R hr hr' x,he]
  unfold R
  ring

/-- Multiplication by a coordinate takes degree ℓ to degrees ℓ ± 1.
Summing their contributions over the coordinates gives the trace multiplier. -/
theorem trace_eigen (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (l : ℕ) (p : TfcTf000.SphericalTests.Poly (N+1)) (hp : p.IsHomogeneous l) (hl : lap p = 0) (x : Sphere N) :
    (∑ i, coord N i x * act (prob N) (normalized α)
      (fun y => coord N i y * restrictPoly (coord N) p y) x) =
      traceEig N α l * restrictPoly (coord N) p x := by
  by_cases hz : l = 0
  · subst l
    have he : p = C (p.coeff 0) :=
      (homogeneousComponent_eq_self hp).symm.trans (homogeneousComponent_zero _)
    have hh (i : Fin (N+1)) :
        act (prob N) (normalized α) (fun y => coord N i y * restrictPoly (coord N) p y) x =
        eig N α 1 * (coord N i x * restrictPoly (coord N) p x) := by
      have ht : lap (X i * p) = 0 := by rw [lap_X_mul,hl]; nth_rw 1 [he]; simp
      have h' := (spherical_eigen hn ha han).2 1 (X i * p) ((isHomogeneous_X _ _).mul hp) ht x
      have hx : restrictPoly (coord N) (X i) = coord N i := aeval_X _ _
      simpa only [map_mul,hx,ContinuousMap.mul_apply,ContinuousMap.coe_mul,Pi.mul_def] using h'
    simp_rw [hh]
    rw [traceEig, ite_eq_left rfl]
    calc
      _ = ∑ i, (coord N i x)^2 * (eig N α 1 * restrictPoly (coord N) p x) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.sum_mul, coord_sq, one_mul]
  · have h := Nat.pos_of_ne_zero hz
    have hden : 0 < 2*(l:ℝ)+N-1 := by
      have : 1 ≤ (l:ℝ) := by exact_mod_cast h
      linarith
    simp_rw [act_coord hn ha han p hp hl h x]
    calc
      _ = ∑ i, ((coord N i x)^2 * (eig N α (l+1) * restrictPoly (coord N) p x) +
          (eig N α (l-1) - eig N α (l+1)) *
            (coord N i x * restrictPoly (coord N) (lowering l p i) x)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, coord_sq, ← Finset.mul_sum,
          lower_sum hp, traceEig, ite_eq_right hz]
        field_simp
        ring

end RemarkTrace
end

noncomputable section
namespace RemarkTrace
open TfcTf000.SphericalTests TfcRemark11SphereAux

variable {N : ℕ} {α : ℝ}

theorem eig_succ (N : ℕ) (α : ℝ) (k : ℕ) :
    eig N α (k+1) =
      eig N α k * (((k:ℝ)+((N:ℝ)-α)/2)/((k:ℝ)+((N:ℝ)+α)/2)) := by
  have h : (k:ℝ)+N-((N:ℝ)-α)/2 = (k:ℝ)+((N:ℝ)+α)/2 := by ring
  simp only [eig, Finset.prod_range_succ, h]

theorem eig_one (N : ℕ) (α : ℝ) : eig N α 1 = ((N:ℝ)-α)/(N+α) := by
  rw [eig_succ N α 0]
  simp [eig, div_div_div_cancel_right₀ (two_ne_zero : (2:ℝ) ≠ 0)]

theorem traceEig_one (N : ℕ) (α : ℝ) :
    traceEig N α 1 = (1 + (N:ℝ) * eig N α 2)/(N + 1) := by
  have he : eig N α 0 = 1 := by simp [eig]
  norm_num [traceEig, he]
  ring

theorem eig_two (N : ℕ) (α : ℝ) :
    eig N α 2 = eig N α 1 * (((N:ℝ)-α+2)/(N+α+2)) := by
  rw [eig_succ N α 1, Nat.cast_one,
    show 1+((N:ℝ)-α)/2 = (N-α+2)/2 by ring,
    show 1+((N:ℝ)+α)/2 = (N+α+2)/2 by ring]
  rw [div_div_div_cancel_right₀ (two_ne_zero : (2:ℝ) ≠ 0)]

/-- The trace of the second variation at the reference profile. -/
theorem upper_identity (ha : 0 < α) (han : α < (N:ℝ)) :
    upper N α * (1 + eig N α 1/((N:ℝ)+1)) =
    eig N α 1 + traceEig N α 1/((N:ℝ)+1) := by
  have hn := ha.trans han
  rw [traceEig_one, eig_two, eig_one, upper]
  field_simp
  ring

theorem cut_bounds (ha : 0 < α) (han : α < (N:ℝ)) :
    eig N α 1 < cut N α ∧ bonus N α ≤ cut N α - eig N α 1 := by
  have hn := ha.trans han
  have hk := k_pos_and_strictAnti ha han
  have hk0 : 0 < eig N α 1 := (hk 1).1
  have hk1 : eig N α 1 < 1 := by
    simpa [eig] using (hk 0).2
  have hk2 : eig N α 1 ^ 2 < eig N α 2 := by
    rw [eig_two, sq]
    apply mul_lt_mul_of_pos_left _ hk0
    rw [eig_one, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h2 : eig N α 2 < 1 := lt_trans (hk 1).2 hk1
  have hs : eig N α 1 ^ 2 < traceEig N α 1 := by
    rw [traceEig_one, lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hk2 hn]
  have ht : traceEig N α 1 < 1 := by
    rw [traceEig_one, div_lt_iff₀ (by positivity)]
    nlinarith
  have hcut : eig N α 1 < cut N α :=
    lt_min hk1 ((lt_div_iff₀ hk0).mpr (by rwa [← sq]))
  refine ⟨hcut, ?_⟩
  rcases le_total 1 (traceEig N α 1 / eig N α 1) with h | h
  · unfold bonus cut
    rw [min_eq_left h]
    linarith
  · have he : bonus N α = 0 := by
      unfold bonus cut
      rw [min_eq_right h, div_mul_cancel₀ _ hk0.ne', sub_self]
    rw [he]
    exact sub_nonneg.mpr hcut.le

theorem trace_reference (ha : 0 < α) (han : α < (N:ℝ)) :
    (cut N α - upper N α) * (1 + eig N α 1/((N:ℝ)+1)) =
      cut N α - eig N α 1 - bonus N α / ((N:ℝ)+1) := by
  rw [sub_mul, upper_identity ha han, bonus]
  ring

theorem cut_gt_upper (ha : 0 < α) (han : α < (N:ℝ)) :
    upper N α < cut N α := by
  obtain ⟨hg, hb⟩ := cut_bounds ha han
  have hp : 0 < eig N α 1 := (k_pos_and_strictAnti ha han 1).1
  have hn := ha.trans han
  have hx : bonus N α / ((N:ℝ)+1) < cut N α - eig N α 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr hg) hn]
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0 ≤ 1 + eig N α 1/((N:ℝ)+1) by positivity)
  rw [trace_reference ha han]
  exact sub_pos.mpr hx

theorem trace_offset (ha : 0 < α) (han : α < (N:ℝ)) {m z : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hz : m-z ≤ 1-1/((N:ℝ)+1)) :
    (cut N α - eig N α 1) * m^2 - bonus N α * ((N:ℝ)+1) * z^2 ≤
      (cut N α - upper N α) * (1 + eig N α 1/((N:ℝ)+1)) := by
  rw [trace_reference ha han]
  have hn := ha.trans han
  have hnp : 0 < (N:ℝ)+1 := by positivity
  let t := 1/((N:ℝ)+1)
  have ht : ((N:ℝ)+1) * t = 1 := by
    unfold t
    field_simp
  have h1 : m ≤ z + 1 - t := by unfold t; linarith
  have h2 : m^2 ≤ ((N:ℝ)+1)*z^2 + 1 - t := by
    apply (pow_le_pow_left₀ hm h1 2).trans
    have he : (1-t) = N * t := by linarith
    nlinarith only [mul_nonneg hn.le (sq_nonneg (z-t)), he,
      congrArg (fun x : ℝ => x*z) he, congrArg (fun x : ℝ => x*t) he]
  obtain ⟨_, hb⟩ := cut_bounds ha han
  have hu : m^2 ≤ 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu)
  have h4 := mul_le_mul_of_nonneg_left h2 (bonus_nonneg ha han)
  unfold t at h4
  rw [div_eq_mul_inv (bonus N α)]
  rw [one_div] at h4
  linarith only [h3, h4]

/-- The correction to the Riesz multiplier has one sign on all degrees ≥ 1. -/
private theorem traceEig_succ (ha : 0 < α) (han : α < (N:ℝ)) (k : ℕ) :
    traceEig N α (k+1) = eig N α (k+1) *
      (1 - α * (((N:ℝ)-α)/2-1) /
       (((k:ℝ)+((N:ℝ)-α)/2) * ((k:ℝ)+1+((N:ℝ)+α)/2))) := by
  have hn := ha.trans han
  have ha' := sub_pos.mpr han
  have hd : 0 < 2*((k:ℝ)+1)+N-1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [traceEig, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    eig_succ N α (k+1), eig_succ N α k, Nat.cast_add, Nat.cast_one]
  rw [div_eq_iff hd.ne']
  field_simp
  ring

theorem traceEig_ge (ha : 0 < α) (han : α < (N:ℝ))
    {k : ℕ} (hk : 2 ≤ k) : cut N α * eig N α k ≤ traceEig N α k := by
  cases k with
  | zero => omega
  | succ j =>
    rw [traceEig_succ ha han j, mul_comm (cut N α)]
    apply mul_le_mul_of_nonneg_left _ (k_pos_and_strictAnti ha han (j+1)).1.le
    have hj : 0 ≤ (j:ℝ) := by positivity
    have hb := sub_pos.mpr han
    have hn := ha.trans han
    by_cases ht : 0 ≤ ((N:ℝ)-α)/2 - 1
    · apply (min_le_right _ _).trans
      have hp : 0 < eig N α 1 := (k_pos_and_strictAnti ha han 1).1
      rw [traceEig_succ ha han 0]
      simp only [Nat.cast_zero, zero_add, mul_div_cancel_left₀ _ hp.ne']
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_left (mul_nonneg ha.le ht) (by positivity)
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    · apply (min_le_left _ _).trans
      apply le_sub_iff_add_le.mpr
      exact add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_ge ht))
          (by positivity))

end RemarkTrace
end

noncomputable section
namespace RemarkTrace
open MeasureTheory TfcTf000.SphericalTests MvPolynomial TfcRemark11SphereAux
open scoped RealInnerProductSpace
variable {N : ℕ} {α : ℝ}

section
variable [IsFiniteMeasure (prob N)]

private theorem harmonic_orth (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (i j : ℕ) (p q : TfcTf000.SphericalTests.Poly (N+1)) (hij : i ≠ j) (hp : p.IsHomogeneous i)
    (hp' : lap p = 0) (hq : q.IsHomogeneous j) (hq' : lap q = 0) :
    ⟪polyL2 (prob N) (coord N) p,polyL2 (prob N) (coord N) q⟫ = 0 := by
  have he := (spherical_eigen hn ha han).2
  have hdec : StrictAnti (eig N α) := strictAnti_nat_of_succ_lt
    fun l => (k_pos_and_strictAnti ha han l).2
  rw [pair_L2 (prob N) (polyL2_coe _ _ p) (polyL2_coe _ _ q)]
  have h := symmetry (prob N) _ (chord_meas N α) (normalized_nonneg hn ha han)
    (rows_one hn ha han) (sphere_symm α) _ _ (restrictPoly (coord N) p).continuous.measurable
    (restrictPoly (coord N) q).continuous.measurable (test_bound _) (test_bound _)
  simp_rw [he i p hp hp',he j q hq hq',mul_assoc (eig N α i),mul_left_comm _ (eig N α j),
    integral_const_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (fun h => hij (hdec.injective h))

/-- On a dense sum of eigenspaces, nonnegative multipliers are equivalent
to a contraction from u+y to u-y. No uniform lower spectral gap is needed. -/
private theorem positive_spectrum (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (u y : Lp ℝ 2 (prob N)) (k : ℕ → ℝ) (hk : ∀ i, 0 < i → 0 ≤ k i)
    (h0 : ∀ p : TfcTf000.SphericalTests.Poly (N+1), p.IsHomogeneous 0 → ⟪u,polyL2 (prob N) (coord N) p⟫ = 0)
    (he : ∀ i (p : TfcTf000.SphericalTests.Poly (N+1)), p.IsHomogeneous i → lap p = 0 →
      ⟪y,polyL2 (prob N) (coord N) p⟫ = k i*⟪u,polyL2 (prob N) (coord N) p⟫) : 0 ≤ ⟪y,u⟫ := by
  let S := {v : Lp ℝ 2 (prob N) | ⟪u-y,v⟫ ≤ 1 * ‖u+y‖ * ‖v‖}
  have hs : IsClosed S := isClosed_le (continuous_const.inner continuous_id)
    (continuous_const.mul continuous_norm)
  have hsub : Set.range (polyL2 (prob N) (coord N)) ⊆ S := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨s,H,hh,h⟩ := expand_on_sphere (Nat.succ_pos N) p
    rw [polyL2_sum (prob N) (coord N) coord_sq p s H h]
    apply finite_bound s (fun i => polyL2 (prob N) (coord N) (H i)) _ (u+y) (u-y) one_pos
      (fun i => if i = 0 then 0 else (1-k i)/(1+k i))
    · intro i _
      split
      · simp
      · next hi =>
        have hnn := hk i (Nat.pos_of_ne_zero hi)
        rw [abs_div,abs_of_pos (by positivity : 0 < 1+k i),div_le_one (by positivity)]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro i hi
      rw [inner_sub_left,inner_add_left,he i (H i) (hh i hi).1 (hh i hi).2]
      split
      · next hzero =>
        subst i
        simp [h0 _ (hh 0 hi).1]
      · next hi' =>
        have hnn := hk i (Nat.pos_of_ne_zero hi')
        field_simp
    · intro i hi j hj hij
      exact harmonic_orth hn ha han i j _ _ hij (hh i hi).1 (hh i hi).2 (hh j hj).1 (hh j hj).2
  have h : ⟪u-y,u-y⟫ ≤ 1 * ‖u+y‖ * ‖u-y‖ :=
    closure_minimal hsub hs (polyL2_dense (prob N) (coord N) coord_sep (u-y))
  rw [real_inner_self_eq_norm_sq,one_mul] at h
  have h' : ‖u-y‖ ≤ ‖u+y‖ := by
    rcases (norm_nonneg (u-y)).eq_or_lt with he | hu
    · rw [← he]; exact norm_nonneg _
    exact (mul_le_mul_iff_left₀ hu).mp (by simpa only [sq] using h)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_add_left,
    inner_sub_left,inner_sub_right,inner_sub_right,inner_add_right,inner_add_right,
    real_inner_comm u y] at hh
  linarith only [hh, real_inner_comm y u]

private theorem projection_calc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u y j t : V) {m z a b n : ℝ} (_hn : 0 < n)
    (hj : ⟪j,j⟫ = 1) (ht : ⟪t,t⟫ = 1/n) (hjt : ⟪j,t⟫ = 0)
    (hu : ⟪u,j⟫ = m) (hv : ⟪u,t⟫ = z)
    (hy : ⟪y,j⟫ = a*m) (hw : ⟪y,t⟫ = b*z)
    (h : 0 ≤ ⟪y-(a*m) • j - (b*(n*z)) • t,u-m • j-(n*z) • t⟫) :
    a*m^2 + b*n*z^2 ≤ ⟪y,u⟫ := by
  have hju : ⟪j,u⟫ = m := (real_inner_comm _ _).trans hu
  have htu : ⟪t,u⟫ = z := (real_inner_comm _ _).trans hv
  have htj : ⟪t,j⟫ = 0 := (real_inner_comm _ _).trans hjt
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hju,htu,htj,hj,ht,hjt,hy,hw] at h
  field_simp at h
  linarith only [h]

theorem low_projection (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (u y : Lp ℝ 2 (prob N)) (k : ℕ → ℝ) (hk : ∀ i, 0 < i → 0 ≤ k i)
    (he : ∀ i (p : TfcTf000.SphericalTests.Poly (N+1)), p.IsHomogeneous i → lap p = 0 →
      ⟪y,polyL2 (prob N) (coord N) p⟫ = k i*⟪u,polyL2 (prob N) (coord N) p⟫)
    (j : Fin (N+1)) {m z : ℝ} (hm : ⟪u,polyL2 (prob N) (coord N) 1⟫ = m) (hz : ⟪u,polyL2 (prob N) (coord N) (X j)⟫ = z) :
    k 0*m^2 + k 1*((N:ℝ)+1)*z^2 ≤ ⟪y,u⟫ := by
  let J := polyL2 (prob N) (coord N) 1
  let T := polyL2 (prob N) (coord N) (X j)
  have hj : (1 : TfcTf000.SphericalTests.Poly (N+1)).IsHomogeneous 0 := isHomogeneous_one _ _
  have ht : (X j : TfcTf000.SphericalTests.Poly (N+1)).IsHomogeneous 1 := isHomogeneous_X _ _
  have hjl : lap (1 : TfcTf000.SphericalTests.Poly (N+1)) = 0 := by simp [lap]
  have htl : lap (X j : TfcTf000.SphericalTests.Poly (N+1)) = 0 := by
    unfold lap
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : j = i
    · subst j; simp
    · rw [pderiv_X_of_ne hi, map_zero]
  have j1 : (J : Sphere N → ℝ) =ᵐ[prob N] fun _ => 1 := by
    filter_upwards [polyL2_coe (prob N) (coord N) 1] with x hx
    exact hx.trans (by simp)
  have t1 : (T : Sphere N → ℝ) =ᵐ[prob N] coord N j := by
    simpa only [restrictPoly,aeval_X] using polyL2_coe (prob N) (coord N) (X j)
  have hJ : ⟪J,J⟫ = 1 := by
    let := probability N
    rw [pair_L2 _ j1 j1]
    simp
  have hT : ⟪T,T⟫ = 1/((N:ℝ)+1) := by
    rw [pair_L2 _ t1 t1,coord_product hn,ite_eq_left rfl]
  have hJT : ⟪J,T⟫ = 0 := harmonic_orth hn ha han 0 1 _ _ (by decide) hj hjl ht htl
  have hY : ⟪y,J⟫ = k 0*m := (he 0 _ hj hjl).trans (by rw [hm])
  have hZ : ⟪y,T⟫ = k 1*z := (he 1 _ ht htl).trans (by rw [hz])
  apply projection_calc u y J T (by positivity) hJ hT hJT hm hz hY hZ
  apply positive_spectrum hn ha han _ _ k hk
  · intro p hp
    have hconst : p = C (p.coeff 0) :=
      (homogeneousComponent_eq_self hp).symm.trans (homogeneousComponent_zero _)
    have hP : polyL2 (prob N) (coord N) p = p.coeff 0 • J := by
      unfold J polyL2
      rw [← map_smul, ← map_smul, smul_eq_C_mul, mul_one]
      rw [← hconst]
    rw [hP,real_inner_smul_right,inner_sub_left,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_comm J T,hJT,hJ]
    change ⟪u,J⟫ = m at hm
    rw [hm]; ring
  · intro i p hp hl
    have hx : k 0*⟪J,polyL2 (prob N) (coord N) p⟫ = k i*⟪J,polyL2 (prob N) (coord N) p⟫ := by
      by_cases hi : 0 = i
      · rw [← hi]
      · have h : ⟪J,polyL2 (prob N) (coord N) p⟫ = 0 := harmonic_orth hn ha han 0 i _ _ hi hj hjl hp hl
        rw [h,mul_zero,mul_zero]
    have hy : k 1*⟪T,polyL2 (prob N) (coord N) p⟫ = k i*⟪T,polyL2 (prob N) (coord N) p⟫ := by
      by_cases hi : 1 = i
      · rw [← hi]
      · have h : ⟪T,polyL2 (prob N) (coord N) p⟫ = 0 := harmonic_orth hn ha han 1 i _ _ hi ht htl hp hl
        rw [h,mul_zero,mul_zero]
    simp only [inner_sub_left,real_inner_smul_left,he i p hp hl]
    linear_combination -m * hx - (((N:ℝ)+1)*z) * hy

end
end RemarkTrace
end

noncomputable section
namespace RemarkTrace

open MeasureTheory TfcTf000.SphericalTests
open scoped RealInnerProductSpace

variable {N : ℕ} {α : ℝ}

def E {N : ℕ} (α : ℝ) (f : Sphere N → ℝ) :=
  ∫ y, f y * act (prob N) (normalized α) f y ∂prob N

private lemma product_bound (c : C(Sphere N,ℝ)) (f : Sphere N → ℝ)
    {A : ℝ} (hb : ∀ x, |f x| ≤ A) (x : Sphere N) :
    |c x * f x| ≤ ‖c‖ * A := by
  rw [abs_mul]
  exact mul_le_mul (test_bound c x) (hb x) (abs_nonneg _) (norm_nonneg _)

variable [IsFiniteMeasure (prob N)]

/-- Transfer a coordinate-weighted potential onto a continuous test. -/
private theorem weighted_pair (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (u : Lp ℝ 2 (prob N)) (hu : (u : Sphere N → ℝ) =ᵐ[prob N] f)
    (c : C(Sphere N,ℝ)) :
    ∃ y : Lp ℝ 2 (prob N), ⟪y,u⟫ = E α (fun x => c x * f x) ∧
      ∀ p : TfcTf000.SphericalTests.Poly (N+1),
        let h := fun x => f x * (c x * act (prob N) (normalized α)
          (fun z => c z * restrictPoly (coord N) p z) x)
        Integrable h (prob N) ∧
        ⟪y,polyL2 (prob N) (coord N) p⟫ = ∫ x, h x ∂prob N := by
  let K := normalized (N := N) α
  have hbounded := act_bounded (prob N) K (chord_meas N α)
    (normalized_nonneg hn ha han) (rows_one hn ha han)
  let cf := fun x => c x * f x
  have hcf : Measurable cf := c.continuous.measurable.mul hf
  obtain ⟨hm,ht⟩ := hbounded cf hcf (product_bound c f hb)
  let v := fun x => c x * act (prob N) K cf x
  have hv : MemLp v 2 (prob N) := bounded_L2 (prob N) v
    (c.continuous.measurable.mul hm) (product_bound c _ ht)
  refine ⟨hv.toLp v, ?_, ?_⟩
  · rw [pair_L2 (prob N) hv.coeFn_toLp hu, E]
    apply integral_congr_ae
    filter_upwards with x
    change c x * act (prob N) K cf x * f x = c x * f x * act (prob N) K cf x
    ring
  intro p h
  let g := restrictPoly (coord N) p
  let cg := fun x => c x * g x
  have hcg : Measurable cg := c.continuous.measurable.mul g.continuous.measurable
  have hgb := product_bound c g (test_bound g)
  constructor
  · obtain ⟨hm', ht'⟩ := hbounded cg hcg hgb
    have h1 := (bounded_L2 (prob N) f hf hb).integrable (by norm_num)
    have h2 := h1.bdd_mul (c.continuous.measurable.mul hm').aestronglyMeasurable
      (ae_of_all _ (product_bound c _ ht'))
    exact h2.congr (ae_of_all _ fun x => mul_comm _ _)
  · rw [pair_L2 (prob N) hv.coeFn_toLp (polyL2_coe (prob N) (coord N) p)]
    have hs := symmetry (prob N) K (chord_meas N α) (normalized_nonneg hn ha han)
      (rows_one hn ha han) (sphere_symm α) cf cg hcf hcg (product_bound c f hb) hgb
    refine Eq.trans ?_ (hs.trans ?_)
    · apply integral_congr_ae
      filter_upwards with x
      change c x * act (prob N) K cf x * g x = act (prob N) K cf x * (c x * g x)
      ring
    · apply integral_congr_ae
      filter_upwards with x
      change c x * f x * act (prob N) K cg x = f x * (c x * act (prob N) K cg x)
      ring

theorem trace_pair (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (u : Lp ℝ 2 (prob N)) (hu : (u : Sphere N → ℝ) =ᵐ[prob N] f) :
    ∃ y : Lp ℝ 2 (prob N),
      (∀ i (p : TfcTf000.SphericalTests.Poly (N+1)), p.IsHomogeneous i → lap p = 0 →
        ⟪y,polyL2 (prob N) (coord N) p⟫ =
          (traceEig N α i - cut N α * eig N α i)*⟪u,polyL2 (prob N) (coord N) p⟫) ∧
      ⟪y,u⟫ = (∑ i, E α (fun x => coord N i x * f x)) - cut N α * E α f := by
  obtain ⟨v,hv,hev⟩ := weighted_pair hn ha han f hf hb u hu 1
  simp only [ContinuousMap.one_apply, one_mul] at hv hev
  choose y hy he using fun i => weighted_pair hn ha han f hf hb u hu (coord N i)
  refine ⟨(∑ i, y i) - cut N α • v, ?_, ?_⟩
  · intro i p hp hl
    have hvp : ⟪v,polyL2 (prob N) (coord N) p⟫ =
        eig N α i * ⟪u,polyL2 (prob N) (coord N) p⟫ := by
      rw [(hev p).2, pair_L2 (prob N) hu (polyL2_coe (prob N) (coord N) p),
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [(spherical_eigen hn ha han).2 i p hp hl x]
      ring
    have hyp : (∑ j, ⟪y j,polyL2 (prob N) (coord N) p⟫) =
        traceEig N α i * ⟪u,polyL2 (prob N) (coord N) p⟫ := by
      let g := fun (j : Fin (N+1)) (x : Sphere N) =>
        f x * (coord N j x * act (prob N) (normalized α)
          (fun z => coord N j z * restrictPoly (coord N) p z) x)
      have hsum : (∑ j, ⟪y j,polyL2 (prob N) (coord N) p⟫) =
          ∫ x, ∑ j, g j x ∂prob N := by
        rw [integral_finsetSum _ (fun j _ => (he j p).1)]
        exact Finset.sum_congr rfl (fun j _ => (he j p).2)
      rw [hsum, pair_L2 (prob N) hu (polyL2_coe (prob N) (coord N) p),
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [g]
      rw [← Finset.mul_sum, trace_eigen hn ha han i p hp hl x]
      ring
    rw [inner_sub_left, real_inner_smul_left, sum_inner, hyp, hvp]
    ring
  · rw [inner_sub_left, real_inner_smul_left, sum_inner, hv]
    simp_rw [hy]

end RemarkTrace
end

noncomputable section
namespace RemarkTrace
open MeasureTheory TfcRemark11SphereAux TfcTf000.SphericalTests TfcTf000.PotentialComparison

abbrev axis (N : ℕ) := coord N (Fin.last N)

variable {N : ℕ}

lemma axis_abs_le_one (x : Sphere N) : |axis N x| ≤ 1 := by
  have h : (axis N x)^2 ≤ 1 := by
    have hx : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.2
    have hs := norm_sq_euc x.val
    rw [hx,one_pow] at hs
    refine le_trans ?_ hs.symm.le
    exact Finset.single_le_sum (f := fun i => x.val i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ (Fin.last N))
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma axis_mul_integrable {f : Sphere N → ℝ} (hf : Integrable f (prob N)) :
    Integrable (fun x => axis N x * f x) (prob N) :=
  hf.bdd_mul (axis N).continuous.aestronglyMeasurable
    (ae_of_all _ (fun x => (Real.norm_eq_abs _).trans_le (axis_abs_le_one x)))

lemma height_moments (hN : 0 < N) :
    (∫ x, height x ∂prob N) = 1 ∧
    (∫ x, axis N x * height x ∂prob N) = 1/((N:ℝ)+1) := by
  let := probability N
  have ht : Integrable (axis N) (prob N) :=
    (axis N).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 := coord_mean hN (Fin.last N)
  have h1 := coord_product hN (Fin.last N) (Fin.last N)
  constructor
  · unfold height
    rw [integral_add (integrable_const _) ht,h0,integral_const,probReal_univ,one_smul,add_zero]
  · unfold height axis
    simp_rw [mul_add,mul_one]
    rw [integral_add ht (axis_mul_integrable ht),h0,h1,ite_eq_left rfl,zero_add]

open MvPolynomial in
lemma height_image {α : ℝ} (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ)) (x : Sphere N) :
    act (prob N) (normalized α) height x = 1+eig N α 1*axis N x := by
  have he := (spherical_eigen hn ha han).2 1 (X (Fin.last N)) (isHomogeneous_X _ _)
    (by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : Fin.last N = j
      · rw [hj,pderiv_X_self,pderiv_one]
      · rw [pderiv_X_of_ne hj,map_zero]) x
  simp only [restrictPoly,aeval_X] at he
  have hi : Integrable (normalized α x) (prob N) :=
    Integrable.of_integral_ne_zero (by rw [rows_one hn ha han]; norm_num)
  have ht := hi.mul_bdd (axis N).continuous.aestronglyMeasurable
    (ae_of_all _ (fun y => (Real.norm_eq_abs _).trans_le (axis_abs_le_one y)))
  unfold act height
  simp_rw [mul_add,mul_one]
  rw [integral_add hi ht,rows_one hn ha han]
  exact congrArg (1+·) he

lemma height_energy {α : ℝ} (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ)) :
    (∫ y, height y * act (prob N) (normalized α) height y ∂prob N) =
      1+eig N α 1/((N:ℝ)+1) := by
  let := probability N
  have ht : Integrable height (prob N) :=
    (integrable_const (1 : ℝ)).add
      ((axis N).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have he (y : Sphere N) :
      height y * act (prob N) (normalized α) height y =
      height y + eig N α 1 * (axis N y * height y) := by
    rw [height_image hn ha han]; ring
  simp_rw [he]
  rw [integral_add ht ((axis_mul_integrable ht).const_mul _),
      integral_const_mul, (height_moments hn).1, (height_moments hn).2]
  ring

end RemarkTrace
end

noncomputable section
namespace RemarkTrace
open MeasureTheory TfcTf000.SphericalTests TfcTf000.PotentialComparison MvPolynomial
open scoped RealInnerProductSpace

variable {N : ℕ} {α : ℝ}

/-- Lower bound for the coordinate trace using only mass and one axial constraint.
No symmetry or regularity of the test beyond bounded measurability is required. -/
theorem trace_bound (hn : 0 < N) (ha : 0 < α) (han : α < (N:ℝ))
    (f : Sphere N → ℝ) (hf : Measurable f) {A : ℝ} (hb : ∀ x, |f x| ≤ A)
    (hm : 0 ≤ ∫ x, f x ∂prob N)
    (hm' : (∫ x, f x ∂prob N) ≤ 1)
    (hz : (∫ x, (1-coord N (Fin.last N) x)*f x ∂prob N) ≤ 1-1/((N:ℝ)+1)) :
    cut N α * E α f - (cut N α - upper N α) * E (N:=N) α height ≤
      ∑ i, E α (fun x => coord N i x * f x) := by
  let := probability N
  let j := Fin.last N
  let m := ∫ x, f x ∂prob N
  let z := ∫ x, f x * coord N j x ∂prob N
  have hfi := (bounded_L2 (prob N) f hf hb).integrable (by norm_num)
  have hmz : m-z ≤ 1-1/((N:ℝ)+1) := by
    have hs : (∫ x, (1-coord N j x)*f x ∂prob N) = m - z := by
      simp_rw [sub_mul,one_mul]
      rw [integral_sub hfi (axis_mul_integrable hfi)]
      simp only [m,z,mul_comm,axis,j]
    exact hs.ge.trans hz
  have hoff := trace_offset ha han hm hm' hmz
  let u := (bounded_L2 (prob N) f hf hb).toLp f
  have hu : (u : Sphere N → ℝ) =ᵐ[prob N] f := MemLp.coeFn_toLp _
  obtain ⟨y,he,hpair⟩ := trace_pair hn ha han f hf hb u hu
  let k : ℕ → ℝ := fun l => traceEig N α l - cut N α * eig N α l
  have hk : ∀ i, 0 < i → 0 ≤ k i := by
    intro i hi
    rcases eq_or_lt_of_le (show 1 ≤ i from hi) with hi'|hi'
    · subst i; exact bonus_nonneg ha han
    · exact sub_nonneg.mpr (traceEig_ge ha han hi')
  have h0 : ⟪u,polyL2 (prob N) (coord N) 1⟫ = m := by
    rw [pair_L2 _ hu (polyL2_coe _ _ 1)]
    simp [m]
  have h1 : ⟪u,polyL2 (prob N) (coord N) (X j)⟫ = z := by
    rw [pair_L2 _ hu (polyL2_coe _ _ (X j))]
    simp only [z,restrictPoly,aeval_X]
  have h := low_projection hn ha han u y k hk he j h0 h1
  have he0 : k 0 = eig N α 1 - cut N α := by
    simp [k,traceEig,show eig N α 0 = 1 by simp [eig]]
  have he1 : k 1 = bonus N α := rfl
  have hH : E (N:=N) α height = 1 + eig N α 1/((N:ℝ)+1) := height_energy hn ha han
  rw [he0,he1,hpair] at h
  rw [hH]
  change (cut N α - eig N α 1) * m^2 - bonus N α * ((N:ℝ)+1) * z^2 ≤ _ at hoff
  linarith only [h,hoff]

end RemarkTrace
end
