import Conjectures.Tfc.Tf047.Data
import Conjectures.Tfc.Tf047.EntropyCross
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

theorem State.competeMeas (a : State s C) (i : ℕ) (f : Profile N) (hc : Measurable f)
    (hp : ∀ x, 0 ≤ f x) (hm : Integrable (fun x => f x^(2/p)) volume)
    (hn : Integrable (fun x => f x^(s.n i)) volume) :
    let F := fun z : Space N × Space N => rieszKernel N (s.α i) (z.1-z.2)*f z.1*f z.2
    Integrable F (volume.prod volume) ∧ (∫ z,F z ∂volume.prod volume) ≤
      C i*(∫ x,f x^(2/p))^(massExponent (s.par i))*(∫ x,f x^(s.n i))^(localExponent (s.par i)) := by
  intro F
  let u := fun x => (f x)^p⁻¹
  have h0 := zero_lt_one.trans s.hp
  have hu : Measurable u := hc.pow_const _
  have hn0 (x) : 0 ≤ u x := Real.rpow_nonneg (hp x) _
  have hr (x) (r : ℝ) : |u x|^r = f x^(r/p) := by
    rw [abs_of_nonneg (hn0 x)]
    unfold u
    rw [← Real.rpow_mul (hp x),div_eq_mul_inv,mul_comm]
  have h2 (x) : |u x|^2 = f x^(2/p) := by rw [← Real.rpow_two,hr]
  have ht (r : ℝ) (hr0 : 0 < r) (hi : Integrable (fun x => f x^(r/p)) volume) :
      MemLp u (ENNReal.ofReal r) volume := by
    apply (integrable_norm_rpow_iff hu.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hr0.le,hr] using hi
  have had : AdmissibleFunction (s.par i) u :=
    ⟨by have h := ht 2 two_pos hm; norm_num at h; exact h,ht (s.q i) (s.adm i).q_pos hn⟩
  have he : absPow (N:=N) p u = f := by
    funext x
    change |u x|^p = f x
    rw [hr,div_self h0.ne',Real.rpow_one]
  have hh := had.coulomb_integrable (s.adm i)
  have hk := had.interaction_eq_coulomb (s.adm i)
  simp only [Family.par,he] at hh hk
  have heq : F = fun z => f z.1 * (rieszKernel N (s.α i) (z.1-z.2) * f z.2) := by
    funext z
    unfold F
    ring
  rw [heq]
  refine ⟨hh,?_⟩
  have h := ground_quotient_bound (a.ground i) had
  have hv := (a.ground i).isPohozaevCompetitor
  have hC := a.sharp i
  rw [normalizedProfile_interaction_eq_quotient (a.ground i).isAdmissible hv.1 hv.2.1] at hC
  rw [← hC] at h
  unfold momentProduct at h
  rw [← mul_assoc] at h
  simp only [Family.par,hk,massL2,localLq,absPow,h2,hr] at h
  exact h
end TF47

namespace TF47
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

theorem State.selfInt (a : State s C) (i : ℕ) :
    Integrable (epair (s.α i) (a.ρ i) (a.ρ i)) (volume.prod volume) :=
  (a.competeMeas i _ (a.cont i).measurable (fun x => (a.pos i x).le)
    (Integrable.of_integral_ne_zero ((a.mone i).trans_ne one_ne_zero))
    (Integrable.of_integral_ne_zero ((a.none i).trans_ne one_ne_zero))).1

theorem State.localInt (a : State s C) (i : ℕ) (B : Set (Space N)) (hB : IsCompact (closure B))
    (h : MeasurableSet B) :
    let u := B.indicator (fun _ => (1:ℝ))
    Integrable (epair (s.α i) u (a.ρ i)) (volume.prod volume) ∧
      Integrable (epair (s.α i) u u) (volume.prod volume) := by
  intro u
  obtain ⟨m,hm,hh⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ B, m ≤ a.ρ i x := by
    by_cases hp : B.Nonempty
    · obtain ⟨x,_,hx⟩ := hB.exists_isMinOn hp.closure (a.cont i).continuousOn
      exact ⟨_,a.pos i x,fun _ hy => hx (subset_closure hy)⟩
    · exact ⟨1,one_pos,fun x hx => (hp ⟨x,hx⟩).elim⟩
  have hu : Measurable u := measurable_const.indicator h
  have ul (x) : 0 ≤ u x := indicator_nonneg (fun _ _ => zero_le_one) x
  have uu (x) : u x ≤ m⁻¹ * a.ρ i x := by
    by_cases hx : x ∈ B
    · rw [show u x = 1 from indicator_of_mem hx _,le_inv_mul_iff₀ hm,mul_one]
      exact hh x hx
    · rw [show u x = 0 from indicator_of_notMem hx _]
      exact mul_nonneg (by positivity) (a.pos i x).le
  have hk : Measurable (fun z : Space N × Space N => rieszKernel N (s.α i) (z.1-z.2)) :=
    (rieszKernel_measurable N (s.α i)).comp (measurable_fst.sub measurable_snd)
  have hk0 := rieszKernel_nonneg (s.ha i) (show s.α i < N from (s.adm i).alpha_lt_N)
  have im : Integrable (epair (s.α i) u (a.ρ i)) (volume.prod volume) := by
    refine ((a.selfInt i).const_mul m⁻¹).mono' ((hk.mul (hu.comp measurable_fst)).mul
      ((a.cont i).measurable.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    unfold epair
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hk0 _) (ul _)) (a.pos i _).le)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (uu _) (hk0 _))
      (a.pos i _).le).trans_eq (by ring)
  refine ⟨im,(im.const_mul m⁻¹).mono' ((hk.mul (hu.comp measurable_fst)).mul
    (hu.comp measurable_snd)).aestronglyMeasurable ?_⟩
  filter_upwards with z
  unfold epair
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hk0 _) (ul _)) (ul _))]
  exact (mul_le_mul_of_nonneg_left (uu _) (mul_nonneg (hk0 _) (ul _))).trans_eq (by ring)

end TF47
