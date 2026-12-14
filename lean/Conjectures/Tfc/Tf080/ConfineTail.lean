import Conjectures.Tfc.Tf082SmoothTests.Estimates
import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness

open MeasureTheory Real Filter Set Topology
namespace TF080
noncomputable section

def shape (x : ℝ → ℝ) (s : ℝ) := Real.sqrt (4*Real.pi) * Real.exp (3/2*s) * x s

structure Tight (x : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ n s, 0 < x n s
  mono : ∀ n, Antitone (x n)
  int : ∀ n, Integrable (fun s => shape (x n) s ^2) volume
  cap : ∀ n, (∫ s, shape (x n) s ^2) ≤ 1
  tight : ∃ f : ℝ → ℝ, Integrable f volume ∧ (∫ s, f s)=1 ∧
    ∀ᵐ s ∂volume, Tendsto (fun n => shape (x n) s ^2) atTop (𝓝 (f s))

variable {x : ℕ → ℝ → ℝ}

private lemma sqLower (hx : Tight x) (n : ℕ) (s : ℝ) :
    exp (3/2*s+log (x n s)-3/2)^2 ≤ ∫ u in Icc (s-1) s, shape (x n) u ^ 2 := by
  calc
    _ = ∫ _u in Icc (s-1) s, exp (3/2*s+log (x n s)-3/2)^2 := by
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul, sub_sub_cancel,
          max_eq_left zero_le_one, one_mul]
    _ ≤ _ := by
      apply integral_mono_ae (integrableOn_const (s := Icc (s-1) s)
        (by exact measure_Icc_lt_top.ne)) (hx.int n).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      apply pow_le_pow_left₀ (exp_pos _).le
      unfold shape
      rw [show 3/2*s+log (x n s)-3/2 = 3/2*(s-1)+log (x n s) by ring,
        exp_add,exp_log (hx.pos n s)]
      apply mul_le_mul _ (hx.mono n hu.2) (hx.pos n s).le (by positivity)
      exact (exp_le_exp.mpr (by linarith [hu.1] : 3/2*(s-1)≤3/2*u)).trans
        (le_mul_of_one_le_left (exp_pos _).le (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])))

lemma Tight.upper (hx : Tight x) (n : ℕ) (s : ℝ) : s+2/3*log (x n s) ≤ 1 := by
  have h := (sqLower hx n s).trans ((setIntegral_le_integral (hx.int n)
    (.of_forall fun _ => sq_nonneg _)).trans (hx.cap n))
  have hh := Real.exp_le_one_iff.mp
    (show exp (3/2*s+log (x n s)-3/2) ≤ 1 by nlinarith)
  linarith

private lemma tail_zero {f : ℝ → ℝ} (hi : Integrable f volume) :
    Tendsto (fun r : ℝ => ∫ u in (Icc (-r) r)ᶜ, f u) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone (s := fun r : ℝ => (Icc (-r) r)ᶜ)
    (fun _ => measurableSet_Icc.compl)
    (fun _ _ hab => compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg hab) hab))
    (show ∃ r : ℝ, IntegrableOn f (Icc (-r) r)ᶜ volume from ⟨0,hi.integrableOn⟩)
  have he : (⋂ r : ℝ, (Icc (-r) r)ᶜ) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun u hu => mem_iInter.mp hu |u| (abs_le.mp le_rfl)
  rwa [he,setIntegral_empty] at h

private lemma uniform_tail (hx : Tight x) {δ : ℝ} (hd : 0<δ) :
    ∃ R : ℝ, ∀ n, (∫ u in (Icc (-R) R)ᶜ, shape (x n) u ^ 2) < δ := by
  obtain ⟨f,hi,hf,hl⟩ := hx.tight
  obtain ⟨R,hR⟩ := ((tail_zero hi).eventually (gt_mem_nhds hd)).exists
  have he := integral_add_compl (measurableSet_Icc (a := -R) (b := R)) hi
  have hlt : 1-δ < ∫ u in Icc (-R) R, f u := by linarith
  have hp := TF082.lower_pass (ν := volume.restrict (Icc (-R) R))
    (F := fun n s => shape (x n) s ^2) (fun n => (hx.int n).integrableOn) hi.integrableOn
    (fun _ => .of_forall fun _ => sq_nonneg _) (ae_restrict_of_ae hl) hlt
  obtain ⟨N,hN⟩ := eventually_atTop.1 hp
  have hb : ∀ᶠ r in atTop, ∀ n ∈ Finset.range N,
      (∫ u in (Icc (-r) r)ᶜ, shape (x n) u ^ 2) < δ :=
    (eventually_all_finset _).mpr fun n _ =>
      (tail_zero (hx.int n)).eventually (gt_mem_nhds hd)
  obtain ⟨r,h1,h2⟩ := (hb.and (eventually_ge_atTop R)).exists
  refine ⟨r,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact h1 n (Finset.mem_range.mpr hn)
  · refine lt_of_le_of_lt (setIntegral_mono_set (t := (Icc (-R) R)ᶜ) (hx.int n).integrableOn
      (.of_forall fun _ => sq_nonneg _) (.of_forall (compl_subset_compl.mpr
        (Icc_subset_Icc (neg_le_neg h2) h2)))) ?_
    have he' := integral_add_compl (measurableSet_Icc (a := -R) (b := R)) (hx.int n)
    linarith only [he',hN n hn,hx.cap n]

lemma Tight.tail (hx : Tight x) (D : ℝ) :
    ∃ R : ℝ, ∀ n s, R < |s| → s+2/3*log (x n s) ≤ D := by
  obtain ⟨R,hR⟩ := uniform_tail hx (sq_pos_of_pos (exp_pos (3/2*D-3/2)))
  refine ⟨R+1,fun n s hs => ?_⟩
  have sub : Icc (s-1) s ⊆ (Icc (-R) R)ᶜ := by
    intro u hu hu'
    rcases lt_abs.mp hs with h|h <;> linarith [hu.1,hu.2,hu'.1,hu'.2]
  have h := (sqLower hx n s).trans_lt ((setIntegral_mono_set (hx.int n).integrableOn
    (.of_forall fun _ => sq_nonneg _) (.of_forall sub)).trans_lt (hR n))
  have ht := exp_lt_exp.mp
    (show exp (3/2*s+log (x n s)-3/2) < exp (3/2*D-3/2) by
      by_contra! h₁
      exact h.not_ge (pow_le_pow_left₀ (exp_pos _).le h₁ 2))
  linarith

end
end TF080
