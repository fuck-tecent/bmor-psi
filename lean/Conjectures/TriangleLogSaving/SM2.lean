import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 1200000 in
private lemma tiltedI (Z V : ℝ → ℝ) (C b R t : ℝ) (tp : 0 ≤ t)
    (small : C*b*t < 2) (zp : ∀ s,0 < Z s) (z0 : Z 0 = 1)
    (zd : ∀ s, HasDerivAt Z (V s) s)
    (h : ∀ s ∈ Set.Icc 0 t, s*V s-Z s*Real.log (Z s) ≤ C*s^2/2*(b*V s+R*Z s)) :
    Real.log (Z t) ≤ (t*V 0+C*R*t^2/2)/(1-C*b*t/2) := by
  rcases tp.eq_or_lt with he|ht
  · subst t;simp [z0]
  let f := fun s => Real.log (Z s)
  have fd (s) : HasDerivAt f (V s/Z s) s := (zd s).log (zp s).ne'
  have f0 : f 0 = 0 := by simp [f,z0]
  let g := fun s : ℝ => f s/s-C*b/2*f s-C*R/2*s
  let dg := fun s : ℝ => ((V s/Z s)*s-f s)/s^2-C*b/2*(V s/Z s)-C*R/2
  have der (s : ℝ) (hs : 0 < s) : HasDerivAt g (dg s) s := by
    have a := (((fd s).div (hasDerivAt_id' s) hs.ne').sub ((fd s).const_mul (C*b/2))).sub
      ((hasDerivAt_id' s).const_mul (C*R/2))
    simpa only [mul_one,g,dg] using! a
  have mono : AntitoneOn g (Set.Ioc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=dg) (convex_Ioc _ _)
      (fun s hs => (der s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (der s (interior_subset hs).1).hasDerivWithinAt)
    intro s h'
    have hs : s ∈ Set.Ioc 0 t := interior_subset h'
    have sp := hs.1
    have p := zp s
    have a := h s ⟨sp.le,hs.2⟩
    unfold dg f
    field_simp
    linarith only [a]
  have lim : Tendsto g (𝓝[>] 0) (𝓝 (V 0)) := by
    have y : Tendsto (fun s => f s/s) (𝓝[>] 0) (𝓝 (V 0)) := by
      simpa only [zero_add,f0,sub_zero,smul_eq_mul,inv_mul_eq_div,z0,div_one] using
        (fd 0).tendsto_slope_zero_right
    have z : Tendsto f (𝓝[>] 0) (𝓝 0) := by simpa only [f0] using (show Tendsto f (𝓝[>] 0) (𝓝 (f 0)) from (fd 0).continuousAt.continuousWithinAt)
    have w : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,sub_zero,g] using (y.sub (z.const_mul (C*b/2))).sub (w.const_mul (C*R/2))
  have gt : g t ≤ V 0 := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hs'
    exact mono ⟨hs,le_of_lt hs'⟩ ⟨ht,le_rfl⟩ (le_of_lt hs')
  rw [le_div_iff₀ (by linarith : 0 < 1-C*b*t/2)]
  unfold g f at gt
  field_simp at gt
  linarith only [gt]

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SM2 : (∀ (n : ℕ) (Φ P A B D : (Fin n → ℝ) → ℝ) (b C M R t : ℝ),
0 ≤ b → 0 < C → 0 < M → 0 ≤ R → 0 ≤ t → C*b*t < 2 →
let I := Set.Icc (0 : Fin n → ℝ) 1
let Ψ := fun x => Φ x-P x
let J := fun x => if 0 < P x then (1:ℝ) else 0
(∀ f ∈ [Φ,P,A,B,D], MeasureTheory.IntegrableOn f I) →
(∀ x ∈ I, |Φ x| ≤ M ∧ 0 ≤ P x ∧ P x ≤ M ∧ 0 ≤ A x ∧ 0 ≤ B x ∧
 0 ≤ D x ∧ D x ≤ (1+J x)*A x+2*J x*B x) →
let E := fun (s : ℝ) (f : (Fin n → ℝ) → ℝ) => ∫ x in I, f x*Real.exp (s*Ψ x)
let Z := fun s => E s (fun _ => 1)
(∀ s ∈ Set.Icc 0 t,
 E s (fun x => (1+J x)*(A x-b*Φ x)) ≤ 0 ∧
 E s (fun x => J x*(b*Φ x+b*P x+2*B x)) ≤ R*Z s ∧
 s*E s Ψ-Z s*Real.log (Z s) ≤ C*s^2/2*E s D) →
(∀ s ∈ Set.Icc 0 t, E s D ≤ b*E s Ψ+R*Z s) ∧
Real.log (Z t) ≤ (t*E 0 Ψ+C*R*t^2/2)/(1-C*b*t/2)) := by
  intro n Φ P A B D b C M R t bp cp mp rp tp small I Ψ J hi h E Z hZ
  let μ := (volume : Measure (Fin n → ℝ)).restrict I
  have vol : volume I = 1 := by simp [I,Real.volume_Icc_pi]
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ,vol]⟩
  have iP : Integrable P μ := hi _ (by simp)
  have iΦ : Integrable Φ μ := hi _ (by simp)
  have iA : Integrable A μ := hi _ (by simp)
  have iB : Integrable B μ := hi _ (by simp)
  have iD : Integrable D μ := hi _ (by simp)
  have iΨ : Integrable Ψ μ := iΦ.sub iP
  have wt (s : ℝ) (g : (Fin n → ℝ) → ℝ) (ig : Integrable g μ) :
      Integrable (fun x => g x * Real.exp (s*Ψ x)) μ := by
    apply ig.mul_bdd (c:=Real.exp (|s| *(2*M)))
    · exact Real.continuous_exp.comp_aestronglyMeasurable (iΨ.const_mul s).aestronglyMeasurable
    · apply (ae_restrict_iff' measurableSet_Icc).mpr
      refine .of_forall fun x hx => ?_
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (h x hx).2.1];linarith [(h x hx).1,(h x hx).2.2.1])
  have expi (s) : Integrable (fun x => Real.exp (s*Ψ x)) μ := by
    simpa using wt s _ (integrable_const (μ:=μ) (1:ℝ))
  have ez : Z = mgf Ψ μ := by
    funext s
    simp [Z,E,mgf,μ]
  have zp (s) : 0 < Z s := by rw [ez];exact mgf_pos (expi s)
  have der (s) : HasDerivAt Z (E s Ψ) s := by
    rw [ez]
    apply hasDerivAt_mgf
    have u : integrableExpSet Ψ μ = Set.univ := Set.eq_univ_of_forall expi
    simp [u]
  have ij (g : (Fin n → ℝ) → ℝ) (ig : Integrable g μ) : Integrable (fun x => J x*g x) μ := by
    have a : NullMeasurableSet {x | 0 < P x} μ := nullMeasurableSet_lt aemeasurable_const iP.aemeasurable
    refine (ig.indicator₀ a).congr (.of_forall fun x => ?_)
    simp [Set.indicator,J,ite_mul]
  have main (s) (hs : s ∈ Set.Icc 0 t) : E s D ≤ b*E s Ψ+R*Z s := by
    let U := fun x => (1+J x)*(A x-b*Φ x)
    let V := fun x => J x*(b*Φ x+b*P x+2*B x)
    have iu : Integrable U μ := by
      have k := iA.sub (iΦ.const_mul b)
      simpa only [U,one_add_mul,Pi.add_apply,Pi.sub_apply] using! k.add (ij _ k)
    have iv : Integrable V μ := ij _ (((iΦ.const_mul b).add (iP.const_mul b)).add (iB.const_mul 2))
    let w := fun x => Real.exp (s*Ψ x)
    have l : (∫ x,D x*w x ∂μ) ≤ ∫ x,b*(Ψ x*w x)+(U x*w x+V x*w x) ∂μ := by
      apply integral_mono_ae (wt s _ iD) (((wt s _ iΨ).const_mul b).add ((wt s _ iu).add (wt s _ iv)))
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      refine .of_forall fun x hx => ?_
      obtain ⟨_,p,_,_,_,_,d⟩ := h x hx
      have jp : J x*P x = P x := by
        unfold J
        split
        · simp
        next h' => simp [le_antisymm (not_lt.mp h') p]
      have a : D x ≤ b*Ψ x+(U x+V x) := by
        unfold U V Ψ
        linarith only [d,congrArg (fun y : ℝ => b*y) jp]
      change D x*w x ≤ b*(Ψ x*w x)+(U x*w x+V x*w x)
      linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ w x from (Real.exp_pos _).le)]
    have both : Integrable (fun x => U x*w x+V x*w x) μ := (wt s _ iu).add (wt s _ iv)
    rw [integral_add ((wt s _ iΨ).const_mul b) both,
        integral_add (wt s _ iu) (wt s _ iv),integral_const_mul] at l
    change E s D ≤ b*E s Ψ+(E s U+E s V) at l
    have u : E s U ≤ 0 := (hZ s hs).1
    have v : E s V ≤ R*Z s := (hZ s hs).2.1
    linarith only [l,u,v]
  refine ⟨main,tiltedI Z (fun s => E s Ψ) C b R t tp small zp ?_ der ?_⟩
  · rw [ez];simp
  · intro s hs
    exact (hZ s hs).2.2.trans (mul_le_mul_of_nonneg_left (main s hs) (by positivity))
