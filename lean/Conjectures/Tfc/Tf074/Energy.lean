import Conjectures.Tfc.Tf074.Base
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75
variable {a p q : ℕ → ℝ} {v : ℕ → X → ℝ} {m : X → ℝ}

-- Moving-parameter versions of the trial and recovery arguments in
-- TF-024 by team109, using the TF-000 product integrals by kamyururi
-- and the TF-039 ball by epiclolia.
namespace EnergyLimit

def pair (r s : ℝ) (w : X → ℝ) (z : X × X) :=
  absPow s w z.1 * (rieszKernel 3 r (z.1-z.2) * absPow s w z.2)

lemma pair_limit (h : Window a p q) {w : X → ℝ}
    (hv : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (w x))) (z : X × X) :
    Tendsto (fun n => pair (a n) (p n) (v n) z) atTop (𝓝 (pair 1 (3/2) w z)) := by
  have hd (x : X) := (hv x).abs.rpow h.pl (Or.inr (by norm_num))
  have hk (x : X) : Tendsto (fun n => rieszKernel 3 (a n) x) atTop (𝓝 (rieszKernel 3 1 x)) := by
    by_cases hx : x = 0
    · simp [hx]
    simp only [rieszKernel_eq_of_ne_zero _ _ hx]
    exact (constant_tendsto h.al).mul (tendsto_const_nhds.rpow (h.al.sub_const _)
      (Or.inl (norm_ne_zero_iff.mpr hx)))
  exact (hd z.1).mul ((hk (z.1-z.2)).mul (hd z.2))

lemma kernel_bound {r B : ℝ} (hr : 0.99 ≤ r ∧ r ≤ 1.01) (hb : rieszConstant 3 r ≤ B)
    (x : X) : rieszKernel 3 r x ≤
      B / rieszConstant 3 0.9 * rieszKernel 3 0.9 x +
      B / rieszConstant 3 1.1 * rieszKernel 3 1.1 x := by
  by_cases hx : x = 0
  · simp [hx]
  have hB := (rieszConstant_pos (N := 3) (alpha := r)
    (by linarith [hr.1]) (by norm_num; linarith [hr.2])).trans_le hb
  have he {t : ℝ} (ht : 0 < t) (ht' : t < (↑(3:ℕ):ℝ)) :
      B / rieszConstant 3 t * rieszKernel 3 t x = B * ‖x‖ ^ (t - (↑(3:ℕ):ℝ)) := by
    rw [rieszKernel_eq_of_ne_zero _ _ hx, ←mul_assoc,
      div_mul_cancel₀ _ (rieszConstant_pos ht ht').ne']
  rw [he (t := 0.9) (by norm_num) (by norm_num),he (t := 1.1) (by norm_num) (by norm_num),
    rieszKernel_eq_of_ne_zero _ _ hx]
  rcases le_total ‖x‖ 1 with h1|h1
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hx) h1
      (by linarith [hr.1])) (by positivity) hB.le
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le h1
      (by linarith [hr.2])) (by positivity) hB.le

lemma power_bound {x y C s : ℝ} (hs : 1.49 ≤ s ∧ s ≤ 1.51)
    (hx : |x| ≤ |y|) (hy : |y| ≤ C) : |x|^s ≤ (1+C^2)*|y|^(1.49:ℝ) := by
  refine (Real.rpow_le_rpow (abs_nonneg x) hx (by linarith [hs.1] : 0 ≤ s)).trans ?_
  rcases le_total |y| 1 with h1|h1
  · refine (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h1 (by norm_num) hs.1).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  · refine (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.2] : s ≤ 2)).trans ?_
    rw [Real.rpow_two]
    refine le_trans (b := 1 + C^2) ?_ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow h1 (by norm_num)))
    nlinarith [abs_nonneg y]

lemma test_four (hm : MemLp m 2 volume) {C : ℝ} (hb : ∀ᵐ x ∂volume, |m x| ≤ C) :
    MemLp m (ENNReal.ofReal 4) volume := by
  have ht := memLp_top_of_bound hm.aestronglyMeasurable C hb
  have hi : Integrable (absPow 2 m) (lebesgue 3) := by
    change Integrable (fun x => |m x| ^ (2:ℝ)) volume
    simpa only [absPow,Real.rpow_two,sq_abs,lebesgue] using hm.integrable_sq
  have hf := SolutionRegularity.higher_power_integrable ht (by norm_num) (by norm_num : (2:ℝ) ≤ 4) hi
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : (0:ℝ) < 4)) ENNReal.ofReal_ne_top).1
  change Integrable (fun x => |m x| ^ (4:ℝ)) volume at hf
  simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 4),Real.norm_eq_abs,lebesgue,absPow] using hf


lemma pair_bound {r s C B : ℝ} (hr : 0.99 ≤ r ∧ r ≤ 1.01)
    (hs : 1.49 ≤ s ∧ s ≤ 1.51) (hb : rieszConstant 3 r ≤ B)
    {w : X → ℝ} {z : X × X}
    (h₁ : |w z.1| ≤ |m z.1| ∧ |m z.1| ≤ C)
    (h₂ : |w z.2| ≤ |m z.2| ∧ |m z.2| ≤ C) :
    ‖pair r s w z‖ ≤
      ((1+C^2)^2 * (B / rieszConstant 3 0.9)) * pair 0.9 1.49 m z +
      ((1+C^2)^2 * (B / rieszConstant 3 1.1)) * pair 1.1 1.49 m z := by
  have hk := rieszKernel_nonneg (N := 3) (alpha := r)
    (by linarith [hr.1]) (by norm_num; linarith [hr.2]) (z.1-z.2)
  unfold pair absPow
  rw [Real.norm_of_nonneg (by positivity)]
  have hh := kernel_bound hr hb (z.1-z.2)
  have hh' := mul_le_mul hh (power_bound hs h₂.1 h₂.2) (by positivity) (hk.trans hh)
  exact (mul_le_mul (power_bound hs h₁.1 h₁.2) hh' (by positivity) (by positivity)).trans_eq
    (by ring)

lemma pair_integrable (hm : MemLp m 2 volume) {C : ℝ} (hb : ∀ᵐ x ∂volume, |m x| ≤ C)
    {r : ℝ} (hr : (cfg75 r 1.49 4).IsAdmissible) :
    Integrable (pair r 1.49 m) (volume.prod volume) := by
  have had : AdmissibleFunction (cfg75 r 1.49 4) m := ⟨hm,test_four hm hb⟩
  exact had.coulomb_integrable hr

lemma hard_adm : (cfg75 1 (3/2) 4).IsAdmissible := by
  norm_num [cfg75,Parameters.IsAdmissible]

lemma hard_function {u : X → ℝ} (hw : MemLp u 2 volume) (hc : ∀ᵐ x ∂volume, |u x| ≤ 1) :
    AdmissibleFunction (cfg75 1 (3/2) 4) u := ⟨hw,test_four hw hc⟩

lemma interaction_limit (h : Profiles a p q v)
    {f : ℕ → X → ℝ} (hf : ∀ n, AdmissibleFunction (cfg75 (a n) (p n) (q n)) (f n))
    {C : ℝ} (hm : MemLp m 2 volume) (hb : ∀ᵐ x ∂volume, |m x| ≤ C)
    (hd : ∀ n, ∀ᵐ x ∂volume, |f n x| ≤ |m x|)
    {u : X → ℝ} (hu : MemLp u 2 volume) (hc : ∀ᵐ x ∂volume, |u x| ≤ 1)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => interaction (cfg75 (a n) (p n) (q n)) (f n)) atTop (𝓝 (D u)) := by
  obtain ⟨B,hB⟩ := (constant_tendsto h.al).bddAbove_range
  have hbi (n : ℕ) : rieszConstant 3 (a n) ≤ B := hB (mem_range_self n)
  have hl₀ := pair_integrable hm hb (r := 0.9) (by norm_num [cfg75,Parameters.IsAdmissible])
  have hl₁ := pair_integrable hm hb (r := 1.1) (by norm_num [cfg75,Parameters.IsAdmissible])
  let d (r : ℝ) := (1+C^2)^2 * (B / rieszConstant 3 r)
  have hmaj := (hl₀.const_mul (d 0.9)).add (hl₁.const_mul (d 1.1))
  have hi (n : ℕ) : Integrable (pair (a n) (p n) (f n)) (volume.prod volume) :=
    (hf n).coulomb_integrable (h.gr n).isAdmissible
  have ht : Tendsto (fun n => ∫ z, pair (a n) (p n) (f n) z ∂volume.prod volume) atTop
      (𝓝 (∫ z, pair 1 (3/2) u z ∂volume.prod volume)) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun n => (hi n).aestronglyMeasurable) hmaj _ (Eventually.of_forall (pair_limit h.toWindow hl))
    intro n
    have hnm := (hd n).and hb
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hnm,
      Measure.quasiMeasurePreserving_snd.ae hnm] with z hz hz'
    exact pair_bound (h.ab n) (h.pb n) (hbi n) hz hz'
  change Tendsto _ atTop (𝓝 (interaction (cfg75 1 (3/2) 4) u))
  rw [(hard_function hu hc).interaction_eq_coulomb hard_adm]
  exact ht.congr' (Eventually.of_forall fun n =>
    ((hf n).interaction_eq_coulomb (h.gr n).isAdmissible).symm)


lemma capped_function (h : Window a p q) {w : X → ℝ} (hw : MemLp w 2 volume)
    (hc : ∀ᵐ x ∂volume, |w x| ≤ 1) (n : ℕ) :
    AdmissibleFunction (cfg75 (a n) (p n) (q n)) w :=
  ⟨hw,(HardCap.capped_power (N := 3) hw hc (show 2 ≤ q n by linarith [h.qb n])).1⟩

lemma fixed_limit (h : Profiles a p q v) {w : X → ℝ} (hw : MemLp w 2 volume)
    (hc : ∀ᵐ x ∂volume, |w x| ≤ 1) :
    Tendsto (fun n => interaction (cfg75 (a n) (p n) (q n)) w) atTop (𝓝 (D w)) :=
  interaction_limit h (f := fun _ => w) (capped_function h.toWindow hw hc) hw hc
    (fun _ => Eventually.of_forall fun _ => le_rfl) hw hc (fun _ => tendsto_const_nhds)

lemma fixed_pos {w : X → ℝ} (hw : MemLp w 2 volume)
    (hc : ∀ᵐ x ∂volume, |w x| ≤ 1) (hz : NonzeroAE w) : 0 < D w :=
  (hard_function hw hc).interaction_pos hard_adm hz

open Restoration in
lemma restored_limit (h : Window a p q) {c d : ℕ → ℝ} {C J : ℝ}
    (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 J)) (hj : 0 < J) :
    Tendsto (fun n => restoredEnergy 3 (a n) (p n) (c n) (d n)) atTop
      (𝓝 (restoredEnergy 3 1 (3/2) C J)) := by
  have hs := h.al.const_add 3
  have hr : Tendsto (fun n => restoringRatio 3 (a n) (p n) (c n) (d n)) atTop
      (𝓝 (restoringRatio 3 1 (3/2) C J)) :=
    (((h.pl.const_mul 2).mul_const 3).mul hc).div (hs.mul hd) (by positivity)
  exact ((h.al.div hs (by norm_num)).mul hc).mul
    (hr.rpow (tendsto_const_nhds.div h.al one_ne_zero) (Or.inr (by norm_num)))

open AlphaZero Restoration in
lemma trial_limit (h : Profiles a p q v) :
    Tendsto (fun n => HardCap.momentBound 3 (a n) (p n)) atTop
      (𝓝 (HardCap.momentBound 3 1 (3/2))) := by
  have hw : MemLp (ballTrial 3) 2 volume := ballTrial_memLp 3 2
  have hc : ∀ᵐ x ∂volume, |ballTrial 3 x| ≤ 1 := by
    refine Eventually.of_forall fun x => ?_
    rw [abs_of_nonneg (ballTrial_bounds 3 x).1]
    exact (ballTrial_bounds 3 x).2
  have ht := restored_limit h.toWindow (tendsto_const_nhds (x := 1)) (fixed_limit h hw hc)
    (fixed_pos hw hc (ballTrial_nonzero (N := 3) (by decide)))
  have hp := ((h.pl.const_mul 2).mul_const 3).div h.al one_ne_zero
  unfold HardCap.momentBound HardCap.trialBound
  simp only [Nat.cast_ofNat]
  exact hp.mul ht

end EnergyLimit

theorem moment_bound (hp : Profiles a p q v) : BoundedMom p q v := by
  obtain ⟨B,hB⟩ := (EnergyLimit.trial_limit hp).bddAbove_range
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n => ?_⟩
  have h1 : 1 < p n := by linarith [(hp.pb n).1]
  have h2 : 2 ≤ q n := by linarith [hp.qb n]
  exact (HardCap.ground_uniform_moments (hp.gr n) h1 h2).trans
    ((hB (mem_range_self n)).trans (le_max_right _ _))


namespace EnergyLimit

lemma guard_two (h : Guard m) : MemLp m 2 volume := by
  obtain ⟨C,_,hb⟩ := h.bd
  have hme := h.integ.aestronglyMeasurable
  have hnorm : ∀ᵐ x ∂volume, ‖m x‖ ≤ C := by
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (h.nn x)]
    exact hb x
  exact (memLp_two_iff_integrable_sq hme).2
    (by simpa only [sq] using h.integ.mul_bdd hme hnorm)

lemma abs_under (h : Envelope p q v m) (n : ℕ) :
    ∀ᵐ x ∂volume, |v n x| ≤ |m x| :=
  (h.orig n).2.mono fun _ hx => hx.trans (le_abs_self _)

lemma mass_limit (h : Envelope p q v m) {u : X → ℝ}
    (hv : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) (hu : Continuous u) :
    MemLp u 2 volume ∧ Tendsto (fun n => massL2 (v n)) atTop (𝓝 (A u)) := by
  have hi := guard_two h.guard
  constructor
  · refine hi.mono hu.aestronglyMeasurable ?_
    filter_upwards [ae_all_iff.2 (abs_under h)] with x hx
    exact le_of_tendsto (hv x).abs (Eventually.of_forall hx)
  · unfold massL2 A lebesgue
    refine tendsto_integral_of_dominated_convergence (fun x => m x ^ 2)
      (fun n => ?_) hi.integrable_sq (fun n => ?_)
      (Eventually.of_forall fun x => (hv x).abs.pow 2)
    · exact ((h.orig n).1.norm.pow 2)
    · filter_upwards [abs_under h n] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs (m x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _

lemma cost_limit (h : Window a p q) {b L : ℝ}
    (ha : Tendsto (fun n => massL2 (v n)) atTop (𝓝 b))
    (hb : ∀ n, localLq (q n) (v n) ≤ L) :
    Tendsto (fun n => localEnergy (cfg75 (a n) (p n) (q n)) (v n)) atTop (𝓝 (b/2)) := by
  have hq : Tendsto (fun n => localLq (q n) (v n) / q n) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (localLq_nonneg _ _) (by linarith [h.qb n]))
      (fun n => div_le_div_of_nonneg_right (hb n) (by linarith [h.qb n]))
      ((tendsto_const_nhds (x := L)).div_atTop h.ql)
  simpa only [localEnergy,cfg75,add_zero] using (ha.div_const 2).add hq

lemma energy_limit (h : Profiles a p q v) (hm : BoundedMom p q v)
    (hen : Envelope p q v m) {u : X → ℝ}
    (hv : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) (hu : Continuous u)
    (hc : ∀ x, |u x| ≤ 1) (hne : ¬u =ᵐ[volume] (fun _ => 0)) :
    feasible u ∧ Tendsto (fun n => energy (cfg75 (a n) (p n) (q n)) (v n)) atTop
      (𝓝 (A u/2-D u/(2*(3/2)))) := by
  obtain ⟨L,_,hl⟩ := hm
  obtain ⟨C,_,hb⟩ := hen.guard.bd
  have hb' : ∀ᵐ x ∂volume, |m x| ≤ C := by
    refine Eventually.of_forall fun x => ?_
    rw [abs_of_nonneg (hen.guard.nn x)]
    exact hb x
  obtain ⟨hu2,ha⟩ := mass_limit hen hv hu
  have hcap := Eventually.of_forall (f := ae (volume : Measure X)) hc
  have hd := interaction_limit h (fun n => (h.gr n).isSolution.1)
    (guard_two hen.guard) hb' (abs_under hen) hu2 hcap hv
  have ht := cost_limit h.toWindow ha (L := L) (fun n =>
    (le_add_of_nonneg_left (massL2_nonneg _)).trans (hl n))
  have hp := h.pl.const_mul 2
  refine ⟨⟨hu2,hcap,hne,?_⟩,ht.sub (hd.div hp (by norm_num))⟩
  have hP := (ht.const_mul 3).sub (((h.al.const_add 3).mul hd).div hp (by norm_num))
  have he : 3 * (A u / 2) - (3+1) * D u / (2*(3/2)) = 0 := by
    refine tendsto_nhds_unique hP (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    have hpp := (h.gr n).isPohozaevCompetitor.2.2
    rw [pohozaev_eq_localEnergy] at hpp
    simpa only [cfg75,Nat.cast_ofNat,Pi.div_apply] using hpp.symm
  rw [mul_div_assoc]
  exact he


open Restoration in
lemma restored_value {w : X → ℝ} (hw : feasible w) :
    restoredEnergy 3 1 (3/2) (A w/2) (D w) = A w/2-D w/(2*(3/2)) := by
  obtain ⟨hw,hc,hn,hbal⟩ := hw
  have hd := fixed_pos hw hc hn
  have hr : restoringRatio 3 1 (3/2) (A w/2) (D w) = 1 :=
    (div_eq_one_iff_eq (by positivity)).2 (by linarith only [hbal])
  rw [restoredEnergy,hr,Real.one_rpow]
  linarith only [hbal]

open Restoration in
lemma compare (h : Profiles a p q v) {e : ℝ}
    (he : Tendsto (fun n => energy (cfg75 (a n) (p n) (q n)) (v n)) atTop (𝓝 e))
    {w : X → ℝ} (hw : feasible w) : e ≤ A w/2-D w/(2*(3/2)) := by
  rw [← restored_value hw]
  obtain ⟨hw,hc,hn,_⟩ := hw
  have hq (n : ℕ) : 2 ≤ q n := by linarith [h.qb n]
  have ht := cost_limit (v := fun _ => w) h.toWindow (tendsto_const_nhds (x := massL2 w))
    (fun n => (HardCap.capped_power (N := 3) hw hc (hq n)).2)
  have hr := restored_limit h.toWindow ht (fixed_limit h hw hc) (fixed_pos hw hc hn)
  refine le_of_tendsto_of_tendsto he hr (Eventually.of_forall fun n => ?_)
  have ha := (h.gr n).isAdmissible
  have hfn := capped_function h.toWindow hw hc n
  simpa only [cfg75,Nat.cast_ofNat] using
    ground_le_restored_energy (h.gr n) w hfn hn (hfn.localEnergy_pos ha hn)
      (hfn.interaction_pos ha hn)

end EnergyLimit

theorem optimal (hp : Profiles a p q v) (hm : BoundedMom p q v) (hen : Envelope p q v m)
    {u : X → ℝ} (hv : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) (hu : Continuous u)
    (hc : ∀ x, |u x| ≤ 1) (hne : ¬u =ᵐ[volume] (fun _ => 0)) : capMin u := by
  obtain ⟨hf,he⟩ := EnergyLimit.energy_limit hp hm hen hv hu hc hne
  exact ⟨hf,fun _ hw => EnergyLimit.compare hp he hw⟩

end Near75
