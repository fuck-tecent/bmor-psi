import Conjectures.Tfc.Tf055.Prior041Interaction

namespace Tf55Prior041

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033

variable {N : ℕ} {p α : ℝ} {u f g : Profile N} {y : Space N}

def target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground

def centered {N : ℕ} (u : Profile N) : Prop :=
  ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂volume, u x = f ‖x‖)
def M {N : ℕ} (m : ℝ) (f : Profile N) : Prop :=
  AEMeasurable f volume ∧ (∀ᵐ x ∂volume, 0 ≤ f x) ∧
    (∫ x, |f x|^m) = 1 ∧ (∫ x, |f x|^2) = 1

def amp {N : ℕ} (p : ℝ) (u : Profile N) :=
  (massL2 u / localLq (2*p) u)^(1/(2-2/p))
def rad {N : ℕ} (p : ℝ) (u : Profile N) :=
  (1/((amp p u)^2 * localLq (2*p) u))^(1/(N:ℝ))
def profile {N : ℕ} (p : ℝ) (u : Profile N) (y : Space N) (x : Space N) :=
  amp p u * |u (y+(rad p u)⁻¹ • x)|^p

def ent (z : ℝ) := z^2 * Real.log z
def entropy {N : ℕ} (f : Profile N) := ∫ x, ent (f x)
def J {N : ℕ} (t : ℝ) (f : Profile N) := criticalForm f - t * entropy f

structure Base {N : ℕ} (p : ℝ) (f : Profile N) : Prop where
  nn : NonnegativeAE f
  lm : MemLp f (ENNReal.ofReal (2/p)) (lebesgue N)
  l2 : MemLp f 2 (lebesgue N)
  unit : massL2 f = 1
  near : FiniteNearForm f

def Proper {N : ℕ} (t : ℝ) (f : Profile N) :=
  t ≠ 0 → Integrable (fun x => ent (f x)) (lebesgue N)

def strong {N : ℕ} (r : ℝ) (f : ℕ → Profile N) (g : Profile N) :=
  Tendsto (fun j => eLpNorm (fun x => f j x - g x) (ENNReal.ofReal r) volume) atTop (𝓝 0)

structure Raw {N : ℕ} (p : ℝ) (f : Profile N) : Prop where
  nn : NonnegativeAE f
  lm : MemLp f (ENNReal.ofReal (2/p)) (lebesgue N)
  l2 : MemLp f 2 (lebesgue N)
  mass_pos : 0 < localLq (2/p) f
  sq_pos : 0 < massL2 f
  near : FiniteNearForm f

def liftA (N : ℕ) (p t : ℝ) := (t+2/(N:ℝ))/(2-2/p)
def liftB (N : ℕ) (p t : ℝ) := 1/(N:ℝ)-liftA N p t

def objective {N : ℕ} (p t : ℝ) (f : Profile N) :=
  J t f / massL2 f - liftA N p t * Real.log (localLq (2/p) f) -
    liftB N p t * Real.log (massL2 f)

theorem Base.raw {N : ℕ} {p : ℝ} {f : Profile N} (h : Base p f) (hp : 1 < p) : Raw p f :=
  ⟨h.nn,h.lm,h.l2,partial_moment_pos (zero_lt_one.trans hp) h.nn h.lm h.l2 h.unit,
    zero_lt_one.trans_eq h.unit.symm,h.near⟩

theorem Base.objective_unit {N : ℕ} {p t : ℝ} {f : Profile N} (h : Base p f)
    (hm : localLq (2/p) f = 1) : objective p t f = J t f := by
  rw [objective,h.unit,hm,Real.log_one,div_one,mul_zero,mul_zero,sub_zero,sub_zero]

def Winner {N : ℕ} (p t : ℝ) (g : Profile N) :=
  ∀ f : Profile N, Raw p f → Proper t f → objective p t f ≤ J t g

theorem ground_from_target {m : Parameters} (hm : m.IsAdmissible) {v : Profile m.N}
    (hu : target m.N m.alpha m.p m.q v) : IsGroundState m v := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hp₀,he,hl⟩ := hu
  refine ⟨hm,⟨⟨h₂,hq⟩,hp₀,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem centered_to_radial (hN : 1 ≤ N) (hc : centered g) (hn : NonnegativeAE g) :
    CenteredRadial g := by
  obtain ⟨U,hU,he⟩ := hc
  have hw : RadialBoundary.WeakRadialWitness g := by
    refine ⟨fun r => max (U r) 0,?_,fun _ _ => le_max_right _ _,?_⟩
    · intro x hx z hz hxz
      exact max_le_max (hU (le_of_lt (show 0 < x from hx)) (le_of_lt (show 0 < z from hz)) hxz) le_rfl
    · filter_upwards [he,hn] with x hx hx'
      rw [← hx,max_eq_left hx']
  exact ⟨hw.radial,hw.antitone,hw.nonnegative,
    OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN hw⟩

theorem M.class_of (h : M (2/p) f) (hp : 1 < p) : DensityClass N (2/p) f := by
  obtain ⟨hm,hn,ha,hb⟩ := h
  have hA : Integrable (fun x => |f x|^(2/p)) volume := by
    by_contra hnot
    rw [integral_undef hnot] at ha
    exact zero_ne_one ha
  have hB : Integrable (fun x => |f x|^2) volume := by
    by_contra hnot
    rw [integral_undef hnot] at hb
    exact zero_ne_one hb
  have hq := div_pos two_pos (zero_lt_one.trans hp)
  refine ⟨hn,?_,?_,ha,hb⟩
  · apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hq.le,Real.norm_eq_abs] using hA
  · apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    simpa only [sq_abs] using hB

end Selection033
end
end

section
section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

def cap (M : ℝ) (g : Profile N) (x : Space N) := min (g x) M

theorem cap_nn (hg : NonnegativeAE g) (hM : 1 ≤ M) : NonnegativeAE (cap M g) := by
  filter_upwards [hg] with x hx
  exact le_min hx (zero_le_one.trans hM)

theorem cap_abs_le (g : Profile N) (hM : 1 ≤ M) (x : Space N) : |cap M g x| ≤ |g x| := by
  rcases le_total (g x) M with h|h
  · rw [cap, min_eq_left h]
  · rw [cap, min_eq_right h, abs_of_nonneg (zero_le_one.trans hM)]
    exact h.trans (le_abs_self _)

theorem cap_mem {r : ℝ≥0∞} (hg : MemLp g r (lebesgue N)) (hM : 1 ≤ M) :
    MemLp (cap M g) r (lebesgue N) := by
  apply hg.mono (hg.aestronglyMeasurable.inf aestronglyMeasurable_const)
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact cap_abs_le g hM x

theorem cap_inc (a b M : ℝ) : |min a M - min b M| ≤ |a - b| := by
  have h₁ := le_abs_self (a-b)
  have h₂ := neg_le_abs (a-b)
  rcases le_total a M with ha|ha <;> rcases le_total b M with hb|hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith
  · simp [min_eq_right ha, min_eq_right hb]

theorem cap_sq_int (hg : MemLp g 2 (lebesgue N)) :
    Integrable (fun x => |g x| ^ (2:ℕ)) (lebesgue N) := by
  simpa only [Real.norm_eq_abs] using hg.norm.integrable_sq

theorem cap_translation_le (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) (z : Space N) :
    translationError (cap M g) z ≤ translationError g z := by
  have hc := cap_mem hg hM
  apply integral_mono (cap_sq_int (hc.sub (memLp_translate hc z)))
    (cap_sq_int (hg.sub (memLp_translate hg z)))
  intro x
  exact pow_le_pow_left₀ (abs_nonneg _) (cap_inc (g x) (g (x-z)) M) 2

theorem nearK_nn (N : ℕ) (z : Space N) : 0 ≤ criticalNearKernel N 0 z := by
  unfold criticalNearKernel
  exact Set.indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem cap_near (hg : MemLp g 2 (lebesgue N)) (hn : FiniteNearForm g) (hM : 1 ≤ M) :
    FiniteNearForm (cap M g) := by
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  apply (show Integrable (nearIntegrand g) (lebesgue N) from hn).mono'
    (hk.mul (continuous_translationError (cap_mem hg hM)).measurable).aestronglyMeasurable
  filter_upwards with z
  change ‖criticalNearKernel N 0 z * translationError (cap M g) z‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nearK_nn N z)
    (show 0 ≤ translationError (cap M g) z from massL2_nonneg _))]
  exact mul_le_mul_of_nonneg_left (cap_translation_le hg hM z) (nearK_nn N z)

theorem cap_int {r : ℝ} (hr : 0 < r) (hg : MemLp g (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r g) (lebesgue N) := by
  unfold absPow
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using
    hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

theorem cap_moment_pos {r : ℝ} (hr : 0 < r) (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hn : 0 < massL2 g) (hM : 1 ≤ M) : 0 < localLq r (cap M g) := by
  refine lt_of_le_of_ne (localLq_nonneg _ _) ?_
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (cap_int hr (cap_mem hg hM))).mp hz.symm
  have hm : massL2 g = ∫ _x : Space N, (0:ℝ) ∂lebesgue N := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    have h := abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (cap M g x)) hr.ne').mp hx)
    unfold cap at h
    rcases le_total (g x) M with hh|hh
    · rw [min_eq_left hh] at h
      simp [h]
    · rw [min_eq_right hh] at h
      linarith
  simp only [integral_zero] at hm
  exact hn.ne' hm

theorem Raw.cap_raw (hg : Raw p g) (hp : 1 < p) (hM : 1 ≤ M) : Raw p (cap M g) := by
  have hp' := zero_lt_one.trans hp
  refine ⟨cap_nn hg.nn hM, cap_mem hg.lm hM, cap_mem hg.l2 hM,
    cap_moment_pos (by positivity) hg.lm hg.sq_pos hM, ?_, cap_near hg.l2 hg.near hM⟩
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    cap_moment_pos (by norm_num : (0:ℝ) < 2) (by simpa using hg.l2) hg.sq_pos hM

theorem cap_ent (hM : 1 ≤ M) (a : ℝ) :
    ent (min a M) ≤ ent a ∧ |ent (min a M)| ≤ |ent a| := by
  rcases le_total a M with h|h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    have h₁ := zero_lt_one.trans_le hM
    have h₂ := Real.log_nonneg hM
    have he : ent M ≤ ent a := mul_le_mul (pow_le_pow_left₀ h₁.le h 2)
      (Real.log_le_log h₁ h) h₂ (sq_nonneg _)
    exact ⟨he, by rw [abs_of_nonneg (show 0 ≤ ent M from mul_nonneg (sq_nonneg _) h₂)]
                  exact he.trans (le_abs_self _)⟩

theorem Proper.cap_proper (h : Proper t g) (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) :
    Proper t (cap M g) := by
  intro ht
  have hm := (cap_mem hg hM).aemeasurable
  apply (h ht).mono ((hm.pow_const (2:ℕ)).mul hm.log).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (cap_ent hM (g x)).2
end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

def deficit (M a : ℝ) := |a| ^ (2:ℕ) - |min a M| ^ (2:ℕ)
def loss (M : ℝ) (g : Profile N) := massL2 g - massL2 (cap M g)

theorem deficit_bound (hM : 1 ≤ M) (a : ℝ) : M * (a - min a M) ≤ deficit M a := by
  simp only [deficit, sq_abs]
  rcases le_total a M with h|h
  · simp [min_eq_left h]
  · rw [min_eq_right h]
    have ha : 0 ≤ a := (zero_le_one.trans hM).trans h
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]

theorem deficit_nn (hM : 1 ≤ M) (a : ℝ) : 0 ≤ deficit M a :=
  (mul_nonneg (zero_le_one.trans hM) (sub_nonneg.mpr (min_le_left a M))).trans
    (deficit_bound hM a)

theorem deficit_pair (hM : 1 ≤ M) {a b u : ℝ} (hu : 0 ≤ u) (huM : u ≤ M)
    (hl : a ≤ u ∨ b ≤ u) :
    M * (a*b - min a M * min b M) ≤ u * (deficit M a + deficit M b) := by
  have hm := zero_le_one.trans hM
  rcases hl with ha|hb
  · rw [min_eq_left (ha.trans huM)]
    calc
      _ = a * (M * (b - min b M)) := by ring
      _ ≤ u * deficit M b := mul_le_mul ha (deficit_bound hM b)
        (mul_nonneg hm (sub_nonneg.mpr (min_le_left _ _))) hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (deficit_nn hM a)) hu
  · rw [min_eq_left (hb.trans huM)]
    calc
      _ = b * (M * (a - min a M)) := by ring
      _ ≤ u * deficit M a := mul_le_mul hb (deficit_bound hM a)
        (mul_nonneg hm (sub_nonneg.mpr (min_le_left _ _))) hu
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (deficit_nn hM b)) hu

theorem deficit_int (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) :
    Integrable (fun x => deficit M (g x)) (lebesgue N) :=
  (cap_sq_int hg).sub (cap_sq_int (cap_mem hg hM))

theorem deficit_eq (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) :
    (∫ x, deficit M (g x) ∂lebesgue N) = loss M g :=
  integral_sub (cap_sq_int hg) (cap_sq_int (cap_mem hg hM))

theorem loss_nn (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) : 0 ≤ loss M g := by
  rw [← deficit_eq hg hM]
  exact integral_nonneg fun x => deficit_nn hM (g x)

theorem zero_loss (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) (hzero : loss M g = 0) :
    ∀ᵐ x ∂lebesgue N, g x ≤ M := by
  have he := (integral_eq_zero_iff_of_nonneg (fun x => deficit_nn hM (g x))
    (deficit_int hg hM)).mp ((deficit_eq hg hM).trans hzero)
  filter_upwards [he] with x hx
  by_contra! hh
  have h := deficit_bound hM (g x)
  rw [min_eq_right hh.le] at h
  exact (mul_pos (zero_lt_one.trans_le hM) (sub_pos.mpr hh)).not_ge (h.trans (le_of_eq hx))

structure RadialInfo (g : Profile N) (U : ℝ → ℝ) : Prop where
  anti : AntitoneOn U (Ioi 0)
  nn : ∀ r : ℝ, 0 < r → 0 ≤ U r
  rep : ∀ᵐ x ∂lebesgue N, 0 < ‖x‖ ∧ g x = U ‖x‖

theorem radial_info (hN : 1 ≤ N) (hr : CenteredRadial g) : ∃ U : ℝ → ℝ, RadialInfo g U := by
  obtain ⟨U,ha,hn,he⟩ := hr
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨U,ha,hn,?_⟩
  filter_upwards [he,hne] with x hx hx'
  exact ⟨norm_pos_iff.mpr hx', by simpa only [OriginalRearrangement.radialRepresentative, ite_eq_right hx'] using hx⟩

variable {U : ℝ → ℝ}
theorem RadialInfo.centered_of_bound (hr : RadialInfo g U)
    (hbound : ∀ᵐ x ∂lebesgue N, g x ≤ M) : centered g := by
  let V := fun r : ℝ => if r = 0 then M else min (U r) M
  refine ⟨V, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : 0 ≤ x := hx
    by_cases h : x = 0
    · by_cases h' : y = 0
      · simp [V, h, h']
      · simpa only [V, h, ite_eq_right h', ite_true] using min_le_right (U y) M
    · have h₁ : 0 < x := lt_of_le_of_ne hx' (Ne.symm h)
      have h₂ := h₁.trans_le hxy
      simp only [V, ite_eq_right h, ite_eq_right h₂.ne']
      exact min_le_min (hr.anti h₁ h₂ hxy) le_rfl
  · change ∀ᵐ x ∂lebesgue N, g x = V ‖x‖
    filter_upwards [hr.rep,hbound] with x hx hb
    rw [show V ‖x‖ = min (U ‖x‖) M by simp only [V, ite_eq_right hx.1.ne'],
      ← hx.2, min_eq_left hb]

theorem RadialInfo.pair (hr : RadialInfo g U) {z : Space N} (hz : 0 < ‖z‖) :
    ∀ᵐ x ∂lebesgue N, g x ≤ U (‖z‖/2) ∨ g (x-z) ≤ U (‖z‖/2) := by
  filter_upwards [hr.rep, (measurePreserving_translate z).quasiMeasurePreserving.ae hr.rep] with x hx hy
  have h : ‖z‖ ≤ ‖x‖ + ‖x-z‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x-z)
  change 0 < ‖x-z‖ ∧ g (x-z) = U ‖x-z‖ at hy
  rw [hx.2, hy.2]
  have hhalf : 0 < ‖z‖/2 := half_pos hz
  rcases le_total (‖z‖/2) ‖x‖ with hl|hl
  · exact Or.inl (hr.anti hhalf hx.1 hl)
  · have hh : ‖z‖ / 2 ≤ ‖x-z‖ := by linarith only [h,hl]
    exact Or.inr (hr.anti hhalf hy.1 hh)
end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

theorem deficit_translate (hg : MemLp g 2 (lebesgue N)) (hM : 1 ≤ M) (z : Space N) :
    (∫ x, deficit M (g (x-z)) ∂lebesgue N) = loss M g := by
  have h := deficit_eq (memLp_translate hg z) hM
  have he : cap M (TfcTf000.translate z g) = TfcTf000.translate z (cap M g) := rfl
  rw [loss, he, massL2_translate, massL2_translate] at h
  exact h

theorem RadialInfo.corr_bound (hr : RadialInfo g U) (hg : MemLp g 2 (lebesgue N))
    (hM : 1 ≤ M) {z : Space N} (hz : 0 < ‖z‖) (hum : U (‖z‖/2) ≤ M) :
    M * (correlation g z - correlation (cap M g) z) ≤ U (‖z‖/2) * (loss M g + loss M g) := by
  have h₂ : Integrable (fun x => deficit M (g (x-z))) (lebesgue N) :=
    deficit_int (memLp_translate hg z) hM
  have h₁ := deficit_int hg hM
  have hi := correlation_integrable hg z
  have hj := correlation_integrable (cap_mem hg hM) z
  have hh : (∫ x, M * (g x * g (x-z) - cap M g x * cap M g (x-z)) ∂lebesgue N) ≤
      ∫ x, U (‖z‖/2) * (deficit M (g x) + deficit M (g (x-z))) ∂lebesgue N := by
    apply integral_mono_ae ((hi.sub hj).const_mul _) ((h₁.add h₂).const_mul _)
    filter_upwards [hr.pair hz] with x hx
    exact deficit_pair hM (hr.nn _ (half_pos hz)) hum hx
  rw [integral_const_mul, integral_const_mul, integral_sub hi hj, integral_add h₁ h₂,
    deficit_eq hg hM, deficit_translate hg hM] at hh
  exact hh

theorem RadialInfo.translation_gap (hr : RadialInfo g U) (hg : MemLp g 2 (lebesgue N))
    (hM : 1 ≤ M) {z : Space N} (hz : 0 < ‖z‖) (hum : 4 * U (‖z‖/2) ≤ M) :
    loss M g ≤ translationError g z - translationError (cap M g) z := by
  have hu := hr.nn _ (half_pos hz)
  have hc := hr.corr_bound hg hM hz (by linarith)
  have hlt : 2 * (correlation g z - correlation (cap M g) z) ≤ loss M g := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hM)
    nlinarith only [hc, mul_le_mul_of_nonneg_right hum (loss_nn hg hM)]
  rw [translationError_eq hg, translationError_eq (cap_mem hg hM)]
  unfold loss at *
  linarith only [hlt]

theorem cap_corr_nn (hg : MemLp g 2 (lebesgue N)) (hn : NonnegativeAE g)
    (hM : 1 ≤ M) (z : Space N) : 0 ≤ correlation (cap M g) z ∧
    correlation (cap M g) z ≤ correlation g z := by
  have hc := cap_nn hn hM
  have hc' := (measurePreserving_translate z).quasiMeasurePreserving.ae hc
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hc,hc'] with x hx hy
    exact mul_nonneg hx hy
  · apply integral_mono_ae (correlation_integrable (cap_mem hg hM) z)
      (correlation_integrable hg z)
    filter_upwards [hn,hc'] with x hx hy
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hy hx

theorem cap_corr_cont (hg : MemLp g 2 (lebesgue N)) : Continuous (correlation g) := by
  have he : correlation g = fun z => massL2 g - translationError g z / 2 :=
    funext (correlation_eq_error hg)
  rw [he]
  exact continuous_const.sub ((continuous_translationError hg).div_const _)

theorem cap_far_int (hN : 1 ≤ N) (hp : 1 < p) (hg : Base p g)
    (hm : localLq (2/p) g = 1) (hM : 1 ≤ M) :
    Integrable (fun z => criticalFarKernel N 0 z * correlation (cap M g) z) (lebesgue N) := by
  have hclass : DensityClass N (2/p) g := ⟨hg.nn,hg.lm,hg.l2,hm,hg.unit⟩
  refine (full_class_far_integrable hN hp hclass).mono'
    ((criticalFarKernel_measurable N 0).mul (cap_corr_cont (cap_mem hg.l2 hM)).measurable).aestronglyMeasurable ?_
  filter_upwards with z
  obtain ⟨h₁,h₂⟩ := cap_corr_nn hg.l2 hg.nn hM z
  have hk := criticalFarKernel_nonneg N 0 z
  change ‖criticalFarKernel N 0 z * correlation (cap M g) z‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk h₁)]
  exact mul_le_mul_of_nonneg_left h₂ hk
end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

def farBudget (g : Profile N) := ∫ z, criticalFarKernel N 0 z * dilate 2 g z ∂lebesgue N

theorem farBudget_int (hN : 1 ≤ N) (hg : MemLp g 2 (lebesgue N)) :
    Integrable (fun z => criticalFarKernel N 0 z * dilate 2 g z) (lebesgue N) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk := criticalFarKernel_memLp (a := (N : ℝ)/4) (t := 2)
    hN (by positivity) (by linarith) (by norm_num) (by linarith)
  have h₀ := criticalTailKernel_memLp (R := 1) (alpha := 0) hk (by positivity)
  rw [criticalTailKernel_one, ENNReal.ofReal_ofNat] at h₀
  exact h₀.integrable_mul (memLp_dilate hg (by norm_num : (0:ℝ) < 2))

theorem RadialInfo.dilate_two (hr : RadialInfo g U) :
    ∀ᵐ z ∂lebesgue N, dilate 2 g z = U (‖z‖ / 2) := by
  have he : ∀ᵐ x ∂(volume : Measure (Space N)), 0 < ‖x‖ ∧ g x = U ‖x‖ := hr.rep
  have hd := (Measure.quasiMeasurePreserving_smul volume
    (show (2:ℝ)⁻¹ ≠ 0 by norm_num)).ae he
  change ∀ᵐ z ∂(volume : Measure (Space N)), g ((2:ℝ)⁻¹ • z) = U (‖z‖ / 2)
  filter_upwards [hd] with z hz
  change 0 < ‖(2:ℝ)⁻¹ • z‖ ∧ g ((2:ℝ)⁻¹ • z) = U ‖(2:ℝ)⁻¹ • z‖ at hz
  rw [hz.2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹),
    div_eq_mul_inv, mul_comm]

theorem RadialInfo.far_bound (hr : RadialInfo g U) (hN : 1 ≤ N) (hp : 1 < p)
    (hg : Base p g) (hm : localLq (2/p) g = 1) (hM : 1 ≤ M) (hbig : U (1/2) ≤ M) :
    farCorrelationIntegral 0 g - farCorrelationIntegral 0 (cap M g) ≤
      2 * farBudget g * loss M g := by
  have hi := full_class_far_integrable hN hp (show DensityClass N (2/p) g from
    ⟨hg.nn, hg.lm, hg.l2, hm, hg.unit⟩)
  have hj := cap_far_int hN hp hg hm hM
  have H : farCorrelationIntegral 0 g - farCorrelationIntegral 0 (cap M g) ≤
      farBudget g * (loss M g + loss M g) := by
    unfold farCorrelationIntegral farBudget
    rw [← integral_sub hi hj, ← integral_mul_const]
    apply integral_mono_ae (hi.sub hj) ((farBudget_int hN hg.l2).mul_const _)
    filter_upwards [hr.dilate_two] with z hz
    change criticalFarKernel N 0 z * correlation g z -
      criticalFarKernel N 0 z * correlation (cap M g) z ≤
      criticalFarKernel N 0 z * dilate 2 g z * _
    rw [← mul_sub, mul_assoc, hz]
    by_cases hb : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hz₁ : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hb
      have hz₀ := zero_lt_one.trans_le hz₁
      have hbig' : U (‖z‖ / 2) ≤ M :=
        (hr.anti (show 0 < (1:ℝ)/2 by norm_num) (half_pos hz₀)
          (show 1/2 ≤ ‖z‖/2 by linarith)).trans hbig
      have hΔ := (cap_corr_nn hg.l2 hg.nn hM z).2
      have hle := hr.corr_bound hg.l2 hM hz₀ hbig'
      exact mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_left (sub_nonneg.mpr hΔ) hM).trans hle)
        (criticalFarKernel_nonneg _ _ _)
    · simp [criticalFarKernel, indicator_of_notMem hb]
  linarith only [H]
end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

theorem cap_moment_le (hp : 1 < p) (hg : Base p g) (hM : 1 ≤ M) :
    localLq (2/p) (cap M g) ≤ localLq (2/p) g := by
  have hp₀ := zero_lt_one.trans hp
  have hr : 0 < 2/p := by positivity
  apply integral_mono (cap_int hr (cap_mem hg.lm hM)) (cap_int hr hg.lm)
  exact fun x => Real.rpow_le_rpow (abs_nonneg _) (cap_abs_le g hM x) hr.le

theorem cap_entropy_le (ht : 0 ≤ t) (hg : MemLp g 2 (lebesgue N))
    (hproper : Proper t g) (hM : 1 ≤ M) :
    t * entropy (cap M g) ≤ t * entropy g := by
  by_cases h : t = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left
      (integral_mono (hproper.cap_proper hg hM h) (hproper h)
        (fun x => (cap_ent hM (g x)).1)) ht

theorem log_mass_loss {B : ℝ} (hB : 0 < B) (hb : B ≤ 1) :
    |Real.log B * B| ≤ 1-B := by
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hB)) hB.le
  rw [Real.log_inv, sub_mul, inv_mul_cancel₀ hB.ne', one_mul] at h
  rw [abs_mul, abs_of_nonpos (Real.log_nonpos hB.le hb), abs_of_pos hB]
  exact h

theorem winner_loss {A B L R Y Y' : ℝ} (hA : 0 < A) (ha : A ≤ 1) (hB : 0 < B) (hb : B ≤ 1)
    (hL : 0 ≤ L) (h : Y' / B - L * Real.log A - R * Real.log B ≤ Y) :
    Y' - Y ≤ (|Y| + |R|) * (1-B) := by
  have hh : Y' / B ≤ Y + R * Real.log B := by
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos hL (Real.log_nonpos hA.le ha)]
  have h₁ := (div_le_iff₀ hB).mp hh
  have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs Y) (sub_nonneg.mpr hb)
  have h₃ : R * (Real.log B * B) ≤ |R| * (1-B) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (log_mass_loss hB hb) (abs_nonneg _)
  linarith only [h₁,h₂,h₃]

theorem cap_winner (hp : 1 < p) (ht : 0 ≤ t) (hg : Base p g) (hm : localLq (2/p) g = 1)
    (hproper : Proper t g) (hopt : Winner p t g) (hM : 1 ≤ M) :
    J t (cap M g) - J t g ≤ (|J t g| + |liftB N p t|) * loss M g := by
  have hc := (hg.raw hp).cap_raw hp hM
  have hh := hopt _ hc (hproper.cap_proper hg.l2 hM)
  have hp₀ := zero_lt_one.trans hp
  have hden : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp₀).mpr (by linarith))
  have hL : 0 ≤ liftA N p t := by unfold liftA; positivity
  have hB : massL2 (cap M g) ≤ 1 := (sub_nonneg.mp (loss_nn hg.l2 hM)).trans_eq hg.unit
  have hA := (cap_moment_le hp hg hM).trans_eq hm
  rw [loss, hg.unit]
  exact winner_loss hc.mass_pos hA hc.sq_pos hB hL hh

def capCost (p t : ℝ) (g : Profile N) : ℝ :=
  2 * sphereCoefficient N * (firstCoefficient N + (|J t g| + |liftB N p t|)) + 4 * farBudget g

theorem near_loss_algebra {S G D E F c d A B X Y : ℝ} (hS : 0 < S)
    (he : X ≤ Y)
    (hfar : E - F ≤ 2*d*G)
    (hj : (c*(1-G) - A/(2*S) + F/S - X) - (c*1 - B/(2*S) + E/S - Y) ≤ D*G) :
    B - A ≤ (2*S*(c+D) + 4*d) * G := by
  have hl := mul_le_mul_of_nonneg_left hj (show 0 ≤ 2*S by positivity)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*S by positivity)
  field_simp at hl
  linarith only [hl, he', hfar]

theorem RadialInfo.near_bound (hr : RadialInfo g U) (hN : 1 ≤ N) (hp : 1 < p)
    (ht : 0 ≤ t) (hg : Base p g) (hm : localLq (2/p) g = 1) (hproper : Proper t g)
    (hopt : Winner p t g) (hM : 1 ≤ M) (hbig : U (1/2) ≤ M) :
    nearTranslationIntegral 0 g - nearTranslationIntegral 0 (cap M g) ≤ capCost p t g * loss M g := by
  have hB : massL2 (cap M g) = 1 - loss M g := by rw [loss, hg.unit]; ring
  have hcost := cap_winner hp ht hg hm hproper hopt hM
  generalize hD : (|J t g| + |liftB N p t|) = D at hcost
  unfold J criticalForm at hcost
  rw [hB, hg.unit] at hcost
  unfold capCost
  rw [hD]
  exact near_loss_algebra (sphereCoefficient_pos hN) (cap_entropy_le ht hg.l2 hproper hM)
    (hr.far_bound hN hp hg hm hM hbig) hcost
end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033
variable {N : ℕ} {p t M : ℝ} {g : Profile N}

variable {U : ℝ → ℝ}

/-- A Fatou comparison requiring only an eventual pointwise lower bound. -/
theorem dominated_lower_limit {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {K : Y → ℝ} {F : ℕ → Y → ℝ} {C : ℝ}
    (hm : Measurable K) (hk : ∀ y, 0 ≤ K y)
    (hi : ∀ j, Integrable (F j) ν) (hn : ∀ j y, 0 ≤ F j y)
    (hl : ∀ᵐ y ∂ν, ∀ᶠ j in atTop, K y ≤ F j y)
    (hb : ∀ᶠ j in atTop, (∫ y, F j y ∂ν) ≤ C) :
    Integrable K ν := by
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hk)).2 ?_⟩
  let G := fun j y => ENNReal.ofReal (F j y)
  have hmG (j : ℕ) : AEMeasurable (G j) ν := (hi j).aemeasurable.ennreal_ofReal
  have h : (∫⁻ y, ENNReal.ofReal (K y) ∂ν) ≤ ∫⁻ y, liminf (fun j => G j y) atTop ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [hl] with y hy
    have H : ∀ᶠ j in atTop, ENNReal.ofReal (K y) ≤ G j y :=
      hy.mono (fun _ h' => ENNReal.ofReal_le_ofReal h')
    simpa only [liminf_const] using liminf_le_liminf H
  have h₁ : ∀ᶠ j in atTop, (∫⁻ y, G j y ∂ν) ≤ ENNReal.ofReal C := by
    filter_upwards [hb] with j hj
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (.of_forall (hn j))]
    exact ENNReal.ofReal_le_ofReal hj
  have h₂ : liminf (fun j => ∫⁻ y, G j y ∂ν) atTop ≤ ENNReal.ofReal C := by
    simpa only [liminf_const] using liminf_le_liminf h₁
  exact (h.trans ((lintegral_liminf_le' hmG).trans h₂)).trans_lt ENNReal.ofReal_lt_top

def nearRatio (M : ℝ) (g : Profile N) (z : Space N) : ℝ :=
  (nearIntegrand g z - nearIntegrand (cap M g) z) / loss M g

theorem ratio_int (hg : Base p g) (hM : 1 ≤ M) :
    Integrable (nearRatio M g) (lebesgue N) := by
  have hi : Integrable (nearIntegrand g) (lebesgue N) := hg.near
  exact (hi.sub (cap_near hg.l2 hg.near hM)).div_const _

theorem ratio_nn (hg : Base p g) (hM : 1 ≤ M) (z : Space N) :
    0 ≤ nearRatio M g z := by
  exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (cap_translation_le hg.l2 hM z) (nearK_nn N z))) (loss_nn hg.l2 hM)

theorem RadialInfo.ratio_ge (hr : RadialInfo g U) (hg : Base p g)
    (hM : 1 ≤ M) (hL : 0 < loss M g)
    {z : Space N} (hz : 0 < ‖z‖) (hbig : 4 * U (‖z‖/2) ≤ M) :
    criticalNearKernel N 0 z ≤ nearRatio M g z := by
  unfold nearRatio nearIntegrand
  rw [le_div_iff₀ hL, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hr.translation_gap hg.l2 hM hz hbig) (nearK_nn N z)

theorem RadialInfo.ratio_bound (hr : RadialInfo g U) (hN : 1 ≤ N) (hp : 1 < p)
    (ht : 0 ≤ t) (hg : Base p g) (hm : localLq (2/p) g = 1) (hproper : Proper t g)
    (hopt : Winner p t g) (hM : 1 ≤ M) (hbig : U (1/2) ≤ M) (hL : 0 < loss M g) :
    (∫ z, nearRatio M g z ∂lebesgue N) ≤ capCost p t g := by
  have hi : Integrable (nearIntegrand g) (lebesgue N) := hg.near
  have hj : Integrable (nearIntegrand (cap M g)) (lebesgue N) := cap_near hg.l2 hg.near hM
  unfold nearRatio
  rw [integral_div, integral_sub hi hj, div_le_iff₀ hL]
  exact hr.near_bound hN hp ht hg hm hproper hopt hM hbig

/-- The maximizing comparison prevents an unbounded peak:
    after clipping, the near gain divided by discarded mass would
    dominate the nonintegrable bare kernel, contradicting Fatou. -/
theorem optimizer_centered (hN : 1 ≤ N) (hp : 1 < p) (ht : 0 ≤ t)
    (hg : Base p g) (hm : localLq (2/p) g = 1) (hproper : Proper t g)
    (hr : CenteredRadial g) (hopt : Winner p t g) : centered g := by
  have hn : 1 ≤ N := hN
  obtain ⟨U,hu⟩ := radial_info hn hr
  by_contra h
  let m := fun j : ℕ => (j:ℝ) + 1
  have hm₁ (j : ℕ) : 1 ≤ m j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlim : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop)
  have hL (j : ℕ) : 0 < loss (m j) g := by
    refine (loss_nn hg.l2 (hm₁ j)).lt_of_ne ?_
    intro hz
    exact h (hu.centered_of_bound (zero_loss hg.l2 (hm₁ j) hz.symm))
  apply criticalNearKernel_zero_not_integrable hn
  refine dominated_lower_limit (F := fun j => nearRatio (m j) g) (C := capCost p t g)
    ((measurable_norm.pow_const _).indicator measurableSet_ball) (nearK_nn N)
    (fun j => ratio_int hg (hm₁ j)) (fun j => ratio_nn hg (hm₁ j)) ?_ ?_
  · filter_upwards [hu.rep] with z hz
    filter_upwards [hlim.eventually (eventually_ge_atTop (4 * U (‖z‖/2)))] with j hj
    exact hu.ratio_ge hg (hm₁ j) (hL j) hz.1 hj
  · filter_upwards [hlim.eventually (eventually_ge_atTop (U (1/2)))] with j hj
    exact hu.ratio_bound hn hp ht hg hm hproper hopt (hm₁ j) hj (hL j)


end Selection033
end
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033

variable {N : ℕ} {p α : ℝ} {u f g : Profile N} {y : Space N}

open OriginalRearrangement

theorem target_of_ground {m : Parameters} {v : Profile m.N} (hv : IsGroundState m v) :
    target m.N m.alpha m.p m.q v := by
  obtain ⟨_,⟨⟨h2,hq⟩,hpos,hn,he⟩,⟨_,_,hP⟩,hmin⟩ := hv
  rw [pohozaev_eq_localEnergy] at hP
  refine ⟨⟨h2,hq,hn,hP⟩,hpos,he,?_⟩
  rintro w ⟨hw2,hwq,hwn,hwP⟩
  apply hmin w
  exact ⟨⟨hw2,hwq⟩,hwn,(pohozaev_eq_localEnergy m w).trans hwP⟩

theorem shifted_ground {m : Parameters} {v : Profile m.N} (hv : IsGroundState m v) :
    ∃ z : Space m.N, centered (fun x => v (z+x)) := by
  obtain ⟨hg,hs,z,hz⟩ := original_ground_rearrangement hv
  obtain ⟨U,hU,hpos,he⟩ := hs.target_radial
  have hw : RadialBoundary.WeakRadialWitness (schwarzRearrangement v) := by
    letI : Nonempty (Fin m.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hv.isAdmissible.1⟩⟩
    have hne : ∀ᵐ x ∂lebesgue m.N, x ≠ (0 : Space m.N) := by
      simpa [lebesgue] using (volume : Measure (Space m.N)).ae_ne (0 : Space m.N)
    refine ⟨U,hU,hpos,?_⟩
    filter_upwards [hne] with x hx
    exact he x hx
  have hr : CenteredRadial (schwarzRearrangement v) :=
    ⟨hw.radial,hw.antitone,hw.nonnegative,weakRadialWitness_ae_radialRepresentative
      hv.isAdmissible.1 hw⟩
  obtain ⟨_,hi⟩ := radial_info hv.isAdmissible.1 hr
  have htop := hg.isSolution.memLp_top hg.isAdmissible
  have hb : eLpNormEssSup (schwarzRearrangement v) (lebesgue m.N) < ⊤ := by
    rw [← eLpNorm_exponent_top htop.aestronglyMeasurable]
    exact htop.eLpNorm_lt_top
  have hbound : ∀ᵐ x ∂lebesgue m.N, schwarzRearrangement v x ≤
      (eLpNormEssSup (schwarzRearrangement v) (lebesgue m.N)).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := schwarzRearrangement v)
      (μ := lebesgue m.N)] with x hx
    have h := ENNReal.toReal_mono hb.ne hx
    rw [toReal_eNorm,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  obtain ⟨V,hV,hrep⟩ := hi.centered_of_bound hbound
  refine ⟨z,V,hV,?_⟩
  have hmp := measurePreserving_add_left (volume : Measure (Space m.N)) z
  filter_upwards [hrep,hmp.quasiMeasurePreserving.ae hz] with x hx hx'
  simpa only [TfcTf000.translate,add_sub_cancel_left] using
    hx'.trans (by simpa only [TfcTf000.translate,add_sub_cancel_left] using hx)

theorem every_alpha (hN : 1 ≤ N) (hp : 1 < p) (ha : 0 < α)
    (hb : α < min (N : ℝ) ((N:ℝ)*(p-1))) :
    (∃ v, target N α p (2*p) v) ∧
      (∀ v, target N α p (2*p) v → ∃ z : Space N, centered (fun x => v (z+x))) := by
  obtain ⟨haN,hap⟩ := lt_min_iff.mp hb
  obtain ⟨v,hv⟩ := original_critical_ground_exists hN hp ha haN hap
  exact ⟨⟨v,target_of_ground hv⟩, fun _ hw =>
    shifted_ground (ground_from_target (criticalParameters_isAdmissible hN hp ha haN hap) hw)⟩

theorem canonical_shift {m : Parameters} {v : Profile m.N} {z : Space m.N}
    (hv : IsGroundState m v) (hc : centered (fun x => v (z+x))) :
    schwarzRearrangement v =ᵐ[lebesgue m.N] TfcTf000.translate (-z) v := by
  have ht := (isGroundState_translate_iff m (-z) v).mpr hv
  have hc' : centered (TfcTf000.translate (-z) v) := by
    have he : TfcTf000.translate (-z) v = fun x => v (z+x) := by
      funext x
      simp only [TfcTf000.translate,sub_neg_eq_add,add_comm]
    exact he.symm ▸ hc
  obtain ⟨U,hU,hpos,he⟩ := centered_to_radial hv.isAdmissible.1 hc' ht.isSolution.2.1
  have hm := hv.isSolution.1.1.aemeasurable
  have hmt := ht.isSolution.1.1.aemeasurable
  have hid := (identDistrib_translate hm (-z)).symm.trans
    (ProbabilityTheory.IdentDistrib.of_ae_eq hmt he)
  apply EventuallyEq.trans _ he.symm
  apply schwarzRearrangement_ae_eq_of_spec hv.isAdmissible.1
  refine ⟨hm,hv.isSolution.2.1,fun _ h => positive_superlevel_finite hv.isSolution.1
    hv.isSolution.2.1 h,hmt.congr he,radialRepresentative_nonnegative hpos,⟨U,hU,hpos,?_⟩,?_⟩
  · intro x hx
    simp only [radialRepresentative, ite_eq_right hx]
  · intro t _
    exact (hid.measure_mem_eq measurableSet_Ioi).symm

end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033

variable {N : ℕ} {p α : ℝ} {u f g : Profile N} {y : Space N}

open OriginalRearrangement

theorem scalar_scale {A B n : ℝ} (hp : 1 < p) (hA : 0 < A) (hB : 0 < B) :
    let c := (A / B)^((2*p-2)⁻¹)
    let a := (A / B)^(1/(2-2/p))
    a = c ^ p ∧ ((1/(a^2*B))^(1/n))⁻¹ = (c^2*A)^(n⁻¹) := by
  intro c a
  have h0 : 0 < p := zero_lt_one.trans hp
  have hq : 2 < 2*p := by linarith
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hA hB) _
  have hexp : 1/(2-2/p) = (2*p-2)⁻¹ * p := by
    have hD : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith))
    field_simp [(sub_pos.mpr hq).ne',hD.ne']
  have ha : a = c ^ p := by
    unfold a c
    rw [hexp,Real.rpow_mul (div_pos hA hB).le]
  have he : c^(2*p-2) = A / B :=
    Real.rpow_inv_rpow (div_pos hA hB).le (sub_pos.mpr hq).ne'
  rw [Real.rpow_sub hc,mul_comm (2:ℝ) p,Real.rpow_mul hc.le,Real.rpow_two,Real.rpow_two,
    div_eq_div_iff (sq_pos_of_pos hc).ne' hB.ne'] at he
  have hj : a^2 * B = c^2 * A := by rw [ha,he,mul_comm]
  refine ⟨ha,?_⟩
  rw [hj,one_div,one_div,Real.inv_rpow (mul_pos (sq_pos_of_pos hc) hA).le,inv_inv]

theorem literal_density_aux (hp : 1 < p) (hA : 0 < massL2 u) (hB : 0 < localLq (2*p) u)
    {v : Profile N} (hv : v =ᵐ[lebesgue N] TfcTf000.translate (-y) u) :
    let c := (massL2 v / localLq (2*p) v)^((2*p-2)⁻¹)
    let r := (c^2*massL2 v)^((N:ℝ)⁻¹)
    profile p u y =ᵐ[lebesgue N] fun x => |c * v (r • x)|^p := by
  have heA : massL2 v = massL2 u := (massL2_congr_ae hv).trans (massL2_translate _ _)
  have heB : localLq (2*p) v = localLq (2*p) u :=
    (localLq_congr_ae hv _).trans (localLq_translate _ _ _)
  rw [heA,heB]
  intro c r
  have he : amp p u = c^p ∧ (rad p u)⁻¹ = r :=
    scalar_scale (n := (N:ℝ)) hp hA hB
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos hA hB) _
  have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hc) hA) _
  have hmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hr.ne'
  filter_upwards [hmp.ae hv] with x hx
  change v (r • x) = u (r • x - -y) at hx
  rw [sub_neg_eq_add,add_comm] at hx
  rw [profile,hx,abs_mul,abs_of_pos hc,Real.mul_rpow hc.le (abs_nonneg _),he.1,he.2]

theorem literal_density_general {m : Parameters} {v : Profile m.N} {z : Space m.N}
    (hu : IsGroundState m v) (hq : m.q = 2*m.p) (hc : centered (fun x => v (z+x))) :
    profile m.p v z =ᵐ[lebesgue m.N] absPow m.p (normalizedProfile m (schwarzRearrangement v)) := by
  have hm := hu.isAdmissible
  have hp : 1 < m.p := by linarith only [hq,hm.q_gt_two]
  have hA := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have hB := P2Mass.localLq_pos hu.isSolution.1 hm.q_pos hu.isSolution.2.2.1
  rw [hq] at hB
  have he := literal_density_aux hp hA hB (canonical_shift hu hc)
  apply EventuallyEq.trans he
  filter_upwards with x
  rw [absPow,normalizedProfile_apply,normalizingRadius,normalizingAmplitude,hq]

theorem literal_density (hu : IsGroundState (zeroParameters N p (2*p) α) u)
    (hc : centered (fun x => u (y+x))) :
    profile p u y =ᵐ[lebesgue N] centeredNormalizedDensity N p α u := by
  have he := @literal_density_general (zeroParameters N p (2*p) α) u y hu rfl
  have hx : centered (fun x => u (y+x)) →
      profile p u y =ᵐ[lebesgue N] centeredNormalizedDensity N p α u := Eq.mp (by rfl) he
  exact hx hc

def rootProfile (p : ℝ) (u : Profile N) (y : Space N) (x : Space N) : ℝ :=
  (profile p u y x)^(1/p)

theorem literal_root (hu : IsGroundState (zeroParameters N p (2*p) α) u)
    (hc : centered (fun x => u (y+x))) :
    rootProfile p u y =ᵐ[lebesgue N] centeredNormalizedRoot N p α u := by
  have hp : 0 < p := hu.isAdmissible.p_pos
  have he : densityRoot p (centeredNormalizedDensity N p α u) = centeredNormalizedRoot N p α u :=
    densityRoot_absPow_eq hp (centeredNormalizedRoot_nonnegative hu)
  filter_upwards [literal_density hu hc] with x hx
  rw [rootProfile,hx]
  have hnn : 0 ≤ centeredNormalizedDensity N p α u x :=
    Real.rpow_nonneg (abs_nonneg _) _
  simpa only [densityRoot,absPow,abs_of_nonneg hnn] using congrFun he x

end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033

variable {N : ℕ} {p α : ℝ} {u f g : Profile N} {y : Space N}

/-- A uniform far majorant uses the finite moments, not unit normalization. -/
theorem Raw.far_first (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun a : ℝ => farCorrelationIntegral a g)
      (𝓝[>] 0) (𝓝 (farCorrelationIntegral 0 g)) := by
  let a := alphaZeroWindow N p
  have ha : 0 < a := alphaZeroWindow_pos hN hp
  have hpar := zeroParameters_isAdmissible hN hp le_rfl ha le_rfl
  have hi := (pairEnergy_first_order_identity hN ha (alphaZeroWindow_lt_N hN hp)
    hg.l2 (partial_density_riesz_pair_integrable hpar hg.nn hg.lm hg.l2)).1
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · exact .of_forall fun b => ((criticalFarKernel_measurable N b).mul
      (continuous_correlation hg.l2).measurable).aestronglyMeasurable
  · filter_upwards [hsmall] with b hb
    exact .of_forall fun z => by
      have h := criticalTailKernel_le_fixed (R := 1) hb.le z
      rw [criticalTailKernel_one, criticalTailKernel_one] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (correlation_nonneg hg.nn z)]
      exact mul_le_mul_of_nonneg_right h (correlation_nonneg hg.nn z)
  · refine .of_forall fun z => ?_
    have ht : Tendsto (fun b : ℝ => b) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · have hn : 1 ≤ ‖z‖ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz
      have hpow := (Real.continuousAt_const_rpow (zero_lt_one.trans_le hn).ne').tendsto.comp
        (ht.sub_const (N : ℝ))
      simpa only [criticalFarKernel, indicator_of_mem hz, Function.comp_def] using
        hpow.mul_const (correlation g z)
    · simp only [criticalFarKernel, indicator_of_notMem hz, zero_mul]
      exact tendsto_const_nhds

theorem Raw.pair_limit (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun b : ℝ => (rieszDensityEnergy N b g - massL2 g) / b)
      (𝓝[>] 0) (𝓝 (criticalForm g)) := by
  have hm := kernelMassFactor_first_order hN
  have hc := rieszConstant_div_alpha_tendsto hN
  have hn := finite_near_tendsto hN hg.l2 hg.near
  have hf := hg.far_first hN hp
  have he := ((hm.mul_const (massL2 g)).sub ((hc.div_const 2).mul hn)).add (hc.mul hf)
  have hlim : firstCoefficient N * massL2 g - (1/sphereCoefficient N/2) *
      nearTranslationIntegral 0 g + (1/sphereCoefficient N) * farCorrelationIntegral 0 g =
        criticalForm g := by unfold criticalForm; ring
  rw [hlim] at he
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < alphaZeroWindow N p :=
    (gt_mem_nhds (alphaZeroWindow_pos hN hp)).filter_mono nhdsWithin_le_nhds
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin,hsmall] with b hb hwin
  have hpar := zeroParameters_isAdmissible hN hp le_rfl hb hwin.le
  have hint := partial_density_riesz_pair_integrable hpar hg.nn hg.lm hg.l2
  unfold rieszDensityEnergy
  rw [(pairEnergy_first_order_identity hN hb hpar.alpha_lt_N hg.l2 hint).2]
  ring

theorem Raw.quotient_limit (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun b : ℝ => (densityRestoringQuotient p g b - 1) / b)
      (𝓝[>] 0) (𝓝 (criticalForm g / massL2 g +
        (Real.log (massL2 g) - p * Real.log (localLq (2/p) g)) / ((N:ℝ)*(p-1)))) :=
  critical_quotient_first_order_tendsto hN hp hg.mass_pos hg.sq_pos (hg.pair_limit hN hp)

theorem Raw.gauge_transfer (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), DensityClass N (2/p) (densityGauge p 0 g) ∧
      rieszDensityEnergy N b (densityGauge p 0 g) = densityRestoringQuotient p g b := by
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), b < alphaZeroWindow N p :=
    (gt_mem_nhds (alphaZeroWindow_pos hN hp)).filter_mono nhdsWithin_le_nhds
  have hlim : Tendsto (fun b : ℝ => rieszDensityEnergy N b g)
      (𝓝[>] 0) (𝓝 (massL2 g)) := by
    have ht : Tendsto (fun b : ℝ => b) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := (ht.mul (hg.pair_limit hN hp)).add_const (massL2 g)
    rw [zero_mul,zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [mul_div_cancel₀ _ (show (0:ℝ) < b from hb).ne', sub_add_cancel]
  filter_upwards [self_mem_nhdsWithin,hsmall,hlim.eventually_const_lt hg.sq_pos] with b hb hw hD
  exact (densityGauge_data hN hp hb (hw.trans (alphaZeroWindow_lt_N hN hp))
    (hw.trans (alphaZeroWindow_lt_critical hN hp)) hg.nn hg.lm hg.l2 hD).2.2

theorem Raw.gauge_limit (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    Tendsto (fun b : ℝ => (rieszDensityEnergy N b (densityGauge p 0 g) - 1) / b)
      (𝓝[>] 0) (𝓝 (criticalForm g / massL2 g +
        (Real.log (massL2 g) - p * Real.log (localLq (2/p) g)) / ((N:ℝ)*(p-1)))) := by
  apply (hg.quotient_limit hN hp).congr'
  filter_upwards [hg.gauge_transfer hN hp] with b hb
  rw [hb.2]

end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033

variable {N : ℕ} {p α : ℝ} {u f g : Profile N} {y : Space N}

/-- A finite right slope forces finite near form. The far term converges
    independently, so the identity traps the moving near integrals. -/
theorem finite_near_of_slope (hN : 1 ≤ N) (hp : 1 < p) (hf : DensityClass N (2/p) f)
    {L : ℝ} (hL : Tendsto (fun b : ℝ => (rieszDensityEnergy N b f - 1) / b)
      (𝓝[>] 0) (𝓝 L)) : FiniteNearForm f := by
  let a := originalCriticalAlphaSequence N p
  have ha : Tendsto a atTop (𝓝 (0 : ℝ)) := originalCriticalAlphaSequence_tendsto_zero N p
  have hpos (j : ℕ) : 0 < a j := (originalCriticalAlphaSequence_domain hN hp j).1
  have hsmall (j : ℕ) := lt_min_iff.mp (originalCriticalAlphaSequence_domain hN hp j).2
  have har : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall hpos⟩
  have hm := kernelMassFactor_first_order hN
  have hc := rieszConstant_div_alpha_tendsto hN
  have hfar := full_class_far_tendsto hN hp hf
  let t := 1/sphereCoefficient N
  have ht : 0 < t := one_div_pos.mpr (sphereCoefficient_pos hN)
  let Q := (firstCoefficient N + t * farCorrelationIntegral 0 f - L) / (t / 2)
  have hnear : Tendsto (fun j => nearTranslationIntegral (a j) f) atTop (𝓝 Q) := by
    have H := (((hm.add (hc.mul hfar)).sub hL).div (hc.div_const 2) (half_pos ht).ne').comp har
    apply H.congr'
    filter_upwards with j
    have hpar := criticalParameters_isAdmissible hN hp (hpos j) (hsmall j).1 (hsmall j).2
    have hx := (pairEnergy_first_order_identity hN (hpos j) (hsmall j).1 hf.memLp_two
      (hf.riesz_pair_integrable hpar)).2
    rw [hf.moment_two,mul_one] at hx
    have hd := div_pos (div_pos (rieszConstant_pos (hpos j) (hsmall j).1) (hpos j)) two_pos
    simp only [Function.comp_apply,Pi.div_apply,rieszDensityEnergy]
    rw [hx,div_eq_iff hd.ne']
    ring
  have hext : Tendsto (fun j => extendedNearTranslationIntegral (a j) f)
      atTop (𝓝 (ENNReal.ofReal Q)) := by
    apply (ENNReal.tendsto_ofReal hnear).congr'
    exact .of_forall fun j => nearTranslationIntegral_ofReal_eq hN (hpos j) (hsmall j).1 hf.memLp_two
  have hz : Tendsto (fun _ : ℕ => massL2 (f-f)) atTop (𝓝 (0 : ℝ)) := by
    simp only [sub_self,massL2,Pi.zero_apply,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero]
    exact tendsto_const_nhds
  have hfatou := critical_near_fatou_of_unit_density_limit (rho := fun _ => f) hN ha hpos
    (fun j => (hsmall j).1) (fun _ => ⟨hf.memLp_two,hf.moment_two⟩) hf.memLp_two hf.moment_two hz
  rw [hext.liminf_eq] at hfatou
  have hmeas : Measurable (nearIntegrand f) :=
    ((measurable_norm.pow_const _).indicator measurableSet_ball).mul
      (continuous_translationError hf.memLp_two).measurable
  exact ⟨hmeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall (criticalNearIntegrand_nonneg 0 f))).mpr
      (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩

theorem Raw.gauge (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p) :
    DensityClass N (2/p) (densityGauge p 0 g) ∧ FiniteNearForm (densityGauge p 0 g) ∧
      criticalForm (densityGauge p 0 g) = criticalForm g / massL2 g +
        (Real.log (massL2 g) - p * Real.log (localLq (2/p) g)) / ((N:ℝ)*(p-1)) := by
  obtain ⟨_,hc,_⟩ := (hg.gauge_transfer hN hp).exists
  have hl := hg.gauge_limit hN hp
  have hn := finite_near_of_slope hN hp hc hl
  exact ⟨hc,hn,tendsto_nhds_unique (full_class_pairEnergy_first_order_tendsto hN hp hc hn) hl⟩

theorem Raw.compare (hg : Raw p g) (hN : 1 ≤ N) (hp : 1 < p)
    (hf : IsGlobalMaximizer N (2/p) f) :
    criticalForm g / massL2 g + (Real.log (massL2 g) - p * Real.log (localLq (2/p) g)) /
      ((N:ℝ)*(p-1)) ≤ criticalForm f := by
  obtain ⟨hc,hn,he⟩ := hg.gauge hN hp
  have h := hf.2.2 _ hc
  rw [extendedEnergy_eq_coe hn, extendedEnergy_eq_coe hf.2.1,he] at h
  exact_mod_cast h

theorem winner_of_global (hN : 1 ≤ N) (hp : 1 < p)
    (hf : IsGlobalMaximizer N (2/p) f) : Winner p 0 f := by
  intro g hg _
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hp' : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 2-2/p := sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))
  have ha : liftA N p 0 = p / ((N:ℝ)*(p-1)) := by
    unfold liftA
    field_simp [hd.ne', (sub_pos.mpr hp).ne']
    ring
  have hb : liftB N p 0 = -(1 / ((N:ℝ)*(p-1))) := by
    unfold liftB
    rw [ha]
    field_simp [(sub_pos.mpr hp).ne']
    ring
  simp only [objective, J, zero_mul, sub_zero, ha, hb]
  refine le_trans (le_of_eq ?_) (hg.compare hN hp hf)
  ring

end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033

variable {N : ℕ} {p α : ℝ} {u f g : Profile N} {y : Space N}


def H (f : Profile N) : ℝ≥0∞ :=
  ∫⁻ z : Space N, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
    ENNReal.ofReal (‖z‖^(-(N:ℝ))*(∫ x : Space N, |f (x-z)-f x|^2)) else 0

def farPart (f : Profile N) : ℝ :=
  ∫ z : Space N, if 1 < ‖z‖ then
    ‖z‖^(-(N:ℝ))*(∫ x : Space N, f x * f (x-z)) else 0

def sigma (N : ℕ) : ℝ := (N:ℝ) * (volume (ball (0 : Space N) 1)).toReal

def literalJ (κ : ℝ) (f : Profile N) : ℝ :=
  κ*(∫ x : Space N, |f x|^2) - (H f).toReal / (2 * sigma N) + farPart f / sigma N

def maxer (κ m : ℝ) (f : Profile N) : Prop :=
  M m f ∧ centered f ∧ H f ≠ ⊤ ∧
    ∀ g : Profile N, M m g → H g ≠ ⊤ → literalJ κ g ≤ literalJ κ f

theorem translation_identity (f : Profile N) (z : Space N) :
    (∫ x : Space N, |f (x-z)-f x|^2) = translationError f z := by
  unfold translationError massL2
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply,TfcTf000.translate,abs_sub_comm]

theorem H_eq (hN : 1 ≤ N) (f : Profile N) :
    H f = extendedNearTranslationIntegral 0 f := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hne := (volume : Measure (Space N)).ae_ne (0 : Space N)
  apply lintegral_congr_ae
  filter_upwards [hne] with z hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  simp only [criticalNearKernel,Set.indicator,Metric.mem_ball,dist_zero_right,hn,true_and,
    zero_sub,translation_identity]
  split_ifs <;> simp

theorem H_iff (hN : 1 ≤ N) (hf : MemLp f 2 (lebesgue N)) :
    H f ≠ ⊤ ↔ FiniteNearForm f := by
  have hmeas : Measurable (nearIntegrand f) :=
    ((measurable_norm.pow_const _).indicator measurableSet_ball).mul
      (continuous_translationError hf).measurable
  have hnn : ∀ᵐ z ∂lebesgue N, 0 ≤ nearIntegrand f z :=
    .of_forall (criticalNearIntegrand_nonneg 0 f)
  rw [H_eq hN,← lt_top_iff_ne_top]
  exact (hasFiniteIntegral_iff_ofReal hnn).symm.trans
    ⟨fun h => ⟨hmeas.aestronglyMeasurable,h⟩, fun h => h.2⟩

theorem H_toReal (hN : 1 ≤ N) (hf : FiniteNearForm f) :
    (H f).toReal = nearTranslationIntegral 0 f := by
  have he : ENNReal.ofReal (nearTranslationIntegral 0 f) = extendedNearTranslationIntegral 0 f :=
    ofReal_integral_eq_lintegral_ofReal hf (.of_forall (criticalNearIntegrand_nonneg 0 f))
  rw [H_eq hN,← he, ENNReal.toReal_ofReal (nearTranslationIntegral_nonneg 0 f)]

theorem farPart_eq (hN : 1 ≤ N) (f : Profile N) :
    farPart f = farCorrelationIntegral 0 f := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hne : ∀ᵐ z ∂(volume : Measure (Space N)), z ∉ sphere (0 : Space N) 1 :=
    ae_iff.mpr (by
      simp only [not_not,Set.ofPred_mem_eq]
      exact (volume : Measure (Space N)).addHaar_sphere (0 : Space N) 1)
  apply integral_congr_ae
  filter_upwards [hne] with z hz
  have hn : ‖z‖ ≠ 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  simp only [criticalFarKernel,Set.indicator,mem_compl_iff,Metric.mem_ball,dist_zero_right,
    not_lt,zero_sub,correlation,lebesgue]
  rcases hn.lt_or_gt with h|h
  · simp only [ite_eq_right h.not_ge,ite_eq_right (not_lt.mpr h.le),zero_mul]
  · simp only [ite_eq_left h,ite_eq_left h.le]

theorem literalJ_eq (hN : 1 ≤ N) (κ : ℝ) (hf : FiniteNearForm f) (hm : massL2 f = 1) :
    literalJ κ f = criticalForm f + (κ-firstCoefficient N) := by
  have hs : sigma N = sphereCoefficient N := (sphereCoefficient_eq_dimension_ballVolume hN).symm
  change κ*massL2 f - (H f).toReal / (2 * sigma N) + farPart f / sigma N = _
  rw [criticalForm,H_toReal hN hf,farPart_eq hN,hs,hm]
  ring

theorem maxer_iff (hN : 1 ≤ N) (hp : 1 < p) (κ : ℝ) :
    maxer κ (2/p) f ↔ IsGlobalMaximizer N (2/p) f ∧ centered f := by
  constructor
  · rintro ⟨hm,hc,hH,hJ⟩
    have h := hm.class_of hp
    have hi := (H_iff hN h.memLp_two).mp hH
    refine ⟨⟨h,hi,?_⟩,hc⟩
    intro v hv
    by_cases hvi : FiniteNearForm v
    · have ht := hJ v ⟨hv.memLp_two.aemeasurable,hv.nonnegative,hv.moment_m,hv.moment_two⟩
        ((H_iff hN hv.memLp_two).mpr hvi)
      rw [literalJ_eq hN κ hvi hv.moment_two,literalJ_eq hN κ hi h.moment_two, add_le_add_iff_right] at ht
      rw [extendedEnergy_eq_coe hvi,extendedEnergy_eq_coe hi]
      exact_mod_cast ht
    · rw [extendedEnergy_eq_bot hvi]
      exact bot_le
  · rintro ⟨⟨h,hi,hh⟩,hc⟩
    refine ⟨⟨h.memLp_two.aemeasurable,h.nonnegative,h.moment_m,h.moment_two⟩,hc,
      (H_iff hN h.memLp_two).mpr hi,?_⟩
    intro v hv hH
    have hc' := hv.class_of hp
    have hv' := (H_iff hN hc'.memLp_two).mp hH
    have ht := hh v hc'
    rw [extendedEnergy_eq_coe hv',extendedEnergy_eq_coe hi] at ht
    rw [literalJ_eq hN κ hv' hc'.moment_two,literalJ_eq hN κ hi h.moment_two, add_le_add_iff_right]
    exact_mod_cast ht

theorem bounded_global (hN : 1 ≤ N) (hp : 1 < p)
    (hf : IsGlobalMaximizer N (2/p) f) (hr : CenteredRadial f) : centered f := by
  have hc := hf.1
  have hb : Base p f := ⟨hc.nonnegative,hc.memLp_m,hc.memLp_two,hc.moment_two,hf.2.1⟩
  exact optimizer_centered hN hp (le_refl 0) hb hc.moment_m
    (fun h => False.elim (h rfl)) hr (winner_of_global hN hp hf)
end Selection033
end
end

section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
noncomputable section
namespace Selection033

variable {N : ℕ} {p α : ℝ} {u f g : Profile N} {y : Space N}


variable {a : ℕ → ℝ} {v : ℕ → Profile N} {z : ℕ → Space N}

def Data (p : ℝ) (a : ℕ → ℝ) (v : ℕ → Profile N) (z : ℕ → Space N) : Prop :=
  ∀ j, 0 < a j ∧ a j < min (N : ℝ) ((N:ℝ)*(p-1)) ∧
    target N (a j) p (2*p) (v j) ∧ centered (fun x => v j (z j+x))

def Four (p : ℝ) (v : ℕ → Profile N) (z : ℕ → Space N) (f : Profile N) : Prop :=
  strong (2/p) (fun j => profile p (v j) (z j)) f ∧
  strong 2 (fun j => profile p (v j) (z j)) f ∧
  strong 2 (fun j => rootProfile p (v j) (z j)) (densityRoot p f) ∧
  strong (2*p) (fun j => rootProfile p (v j) (z j)) (densityRoot p f)

theorem strong_congr {d : ℝ} {w v : ℕ → Profile N}
    (he : ∀ j, v j =ᵐ[lebesgue N] w j) (hf : f =ᵐ[lebesgue N] g) (hw : strong d w g) :
    strong d v f := by
  apply Tendsto.congr' _ hw
  exact .of_forall fun j => eLpNorm_congr_ae ((he j).symm.sub hf.symm)

theorem tendsto_via_extractions {β : Type} {x : ℕ → β} {l : Filter β}
    (h : ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      ∃ j : ℕ → ℕ, Tendsto (fun n => x (τ (j n))) atTop l) :
    Tendsto x atTop l := by
  by_contra hnot
  obtain ⟨s,hs,hout⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨τ,hτ,havoid⟩ := exists_seq_forall_of_frequently hout
  obtain ⟨j,hj⟩ := h τ hτ
  obtain ⟨n,hn⟩ := (tendsto_iff_forall_eventually_mem.mp hj s hs).exists
  exact havoid (j n) hn
end Selection033
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033

theorem point_interp {m s : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hs : 0 ≤ s) :
    s ≤ (2-m)⁻¹ * s^m + (1-(2-m)⁻¹) * s^2 := by
  let a : ℝ := (2-m)⁻¹
  have hden : 0 < 2-m := by linarith
  have ha : 0 ≤ a := inv_nonneg.mpr hden.le
  have ha' : a ≤ 1 := by
    unfold a
    rw [inv_le_one₀ hden]
    linarith
  have hx := Real.geom_mean_le_arith_mean2_weighted ha (sub_nonneg.mpr ha')
    (Real.rpow_nonneg hs m) (sq_nonneg s) (by ring : a + (1-a) = 1)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs, ← Real.rpow_mul hs] at hx
  by_cases hz : s = 0
  · simp [hz, Real.zero_rpow hm0.ne']
  have hsum : m*a + (↑(2:ℕ):ℝ)*(1-a) = 1 := by
    dsimp [a]
    field_simp [hden.ne']
    ring
  rw [← Real.rpow_add (lt_of_le_of_ne hs (Ne.symm hz)), hsum, Real.rpow_one, Real.rpow_natCast] at hx
  exact hx

set_option maxHeartbeats 500000 in
theorem densityL1 {N : ℕ} {p : ℝ} (hp : 2 < p) {f : Profile N}
    (hf : DensityClass N (2/p) f) :
    Integrable f volume ∧ 0 < (∫ x, f x) ∧ (∫ x, f x) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  let m := 2/p
  have hm0 : 0 < m := by dsimp [m]; positivity
  have hm1 : m < 1 := (div_lt_one hp0).mpr hp
  let a : ℝ := (2-m)⁻¹
  have hMi : Integrable (fun x => |f x|^m) (lebesgue N) := by
    have h : Integrable (fun x : Space N => ‖f x‖ ^ (ENNReal.ofReal m).toReal) (lebesgue N) :=
      hf.memLp_m.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hm0) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hm0.le, Real.norm_eq_abs] using h
  have hSi : Integrable (fun x => |f x|^2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.memLp_two.integrable_norm_pow (p := 2) (by decide)
  let H : Profile N := fun x => a*|f x|^m+(1-a)*|f x|^2
  have hI : Integrable H (lebesgue N) := (hMi.const_mul a).add (hSi.const_mul (1-a))
  have hb : ∀ᵐ x ∂(lebesgue N), ‖f x‖ ≤ H x :=
    .of_forall fun x => by simpa only [H, a, Real.norm_eq_abs] using point_interp hm0 hm1 (abs_nonneg (f x))
  have hF := hI.mono' hf.memLp_two.aestronglyMeasurable hb
  have hnon : 0 ≤ (∫ x, f x) := integral_nonneg_of_ae hf.nonnegative
  have hpos : 0 < (∫ x, f x) := by
    refine lt_of_le_of_ne hnon ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hf.nonnegative hF).mp hz.symm
    have hh := massL2_congr_ae (v := (fun _ => 0)) he
    rw [hf.moment_two] at hh
    simp [massL2] at hh
  refine ⟨hF, hpos, ?_⟩
  have hM : (∫ x, H x) = 1 := by
    change (∫ x, H x ∂lebesgue N)=1
    dsimp only [H]
    rw [integral_add (hMi.const_mul _) (hSi.const_mul _), integral_const_mul, integral_const_mul]
    change a * localLq m f + (1-a) * massL2 f = 1
    rw [hf.moment_m,hf.moment_two]
    ring
  rw [← hM]
  exact integral_mono_ae hF hI (hb.mono fun x hx => (le_abs_self _).trans hx)

def heightScale (N : ℕ) (b : ℝ) : ℝ := b ^ (-2/(N:ℝ))
def hscale {N : ℕ} (b : ℝ) (f : Profile N) : Profile N :=
  P2Mass.amplitude b (dilate (heightScale N b) f)

theorem heightScale_pos {N : ℕ} {b : ℝ} (hb : 0 < b) : 0 < heightScale N b :=
  Real.rpow_pos_of_pos hb _

theorem heightScale_pow {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b) :
    heightScale N b ^ N = (b^2)⁻¹ := by
  unfold heightScale
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, div_mul_cancel₀ _ hN',
    Real.rpow_neg hb.le, Real.rpow_two]

theorem heightScale_ge_one {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    1 ≤ heightScale N b := by
  unfold heightScale
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hN'.le

theorem hscale_two {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b) (f : Profile N) :
    massL2 (hscale b f) = massL2 f := by
  unfold hscale
  rw [P2Mass.massL2_amplitude, massL2_dilate f (heightScale_pos hb), heightScale_pow hN hb]
  field_simp [hb.ne']

theorem hscale_local {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b) (q : ℝ) (f : Profile N) :
    localLq q (hscale b f) = b ^ (q-2) * localLq q f := by
  unfold hscale
  rw [P2Mass.localLq_amplitude q _ hb.le, localLq_dilate q f (heightScale_pos hb),
    heightScale_pow hN hb, ← mul_assoc, ← Real.rpow_two b, ← div_eq_mul_inv, ← Real.rpow_sub hb]

theorem hscale_Lp {N : ℕ} {b : ℝ} (hb : 0 < b) {r : ENNReal}
    {f : Profile N} (hf : MemLp f r volume) : MemLp (hscale b f) r volume :=
  (memLp_dilate (N := N) hf (heightScale_pos hb)).const_mul b

theorem hscale_nn {N : ℕ} {b : ℝ} (hb : 0 < b) {f : Profile N} (hf : NonnegativeAE f) :
    NonnegativeAE (hscale b f) := by
  have hs : 0 < heightScale N b := heightScale_pos hb
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (inv_ne_zero hs.ne')).ae hf] with x hx
  exact mul_nonneg hb.le hx

theorem hscale_rad {N : ℕ} {b : ℝ} (hb : 0 < b) {f : Profile N}
    (hc : ∃ F : ℝ → ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, f x = F ‖x‖) :
    ∃ F : ℝ → ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, hscale b f x = F ‖x‖ := by
  obtain ⟨F,hF,hfa⟩ := hc
  have hs : 0 < heightScale N b := heightScale_pos hb
  let s := (heightScale N b)⁻¹
  have hs' : 0 < s := inv_pos.mpr hs
  refine ⟨fun r => b*F (s*r),?_,?_⟩
  · intro r hr q hq hrq
    exact mul_le_mul_of_nonneg_left
      (hF (mul_nonneg hs'.le hr) (mul_nonneg hs'.le hq) (mul_le_mul_of_nonneg_left hrq hs'.le)) hb.le
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) hs'.ne').ae hfa] with x hx
    change b * f (s • x) = _
    change f (s • x) = F ‖s • x‖ at hx
    rw [hx, norm_smul, Real.norm_of_nonneg hs'.le]

end Height033
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033

theorem densityGauge_hscale {N : ℕ} {p b : ℝ} (hN : 1 ≤ N) (hp : 1 < p) (hb : 0 < b)
    {f : Profile N} (hf : DensityClass N (2/p) f) :
    densityGauge p 0 (hscale b f) =ᵐ[volume] f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let w : Profile N := hscale b f
  let P : Parameters := zeroParameters N p (2*p) 0
  let u : Profile N := densityRoot p w
  have hw : NonnegativeAE w := hscale_nn hb hf.nonnegative
  have hA : massL2 u = b^(2/p-2) := by
    rw [show u = densityRoot p w from rfl, partial_root_massL2 hp0 hw,
      show w = hscale b f from rfl, hscale_local hN hb, hf.moment_m, mul_one]
  have hB : localLq (2*p) u = 1 := by
    rw [show u = densityRoot p w from rfl, partial_root_localLq hp0 hw,
      show w = hscale b f from rfl, hscale_two hN hb, hf.moment_two]
  have hAmp : normalizingAmplitude P u = b^(-1/p) := by
    unfold normalizingAmplitude
    change (massL2 u / localLq (2*p) u) ^ (2*p-2)⁻¹ = _
    rw [hA,hB,div_one,← Real.rpow_mul hb.le]
    congr 1
    have hn : 2 * p - 2 ≠ 0 := by linarith
    field_simp [hp0.ne', hn]
    ring
  have hRad : normalizingRadius P u = heightScale N b := by
    change ((normalizingAmplitude P u)^2 * massL2 (N := N) u) ^ ((N : ℝ)⁻¹) =
      b ^ (-2/(N:ℝ))
    rw [hAmp,hA]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
    have hh : (-1 / p) * (↑(2:ℕ):ℝ) + (2 / p - 2) = -2 := by norm_num; ring
    rw [hh,← Real.rpow_mul hb.le]
    rfl
  have hposit : 0 < b ^ (-1/p) := Real.rpow_pos_of_pos hb _
  have hScale : 0 < heightScale N b := heightScale_pos hb
  filter_upwards [hf.nonnegative] with x hx
  change |normalizedProfile P u x| ^ p = f x
  have happ := normalizedProfile_apply P u (show Space P.N from x)
  rw [happ, hAmp, hRad, abs_mul, abs_of_pos hposit,
    Real.mul_rpow hposit.le (abs_nonneg _), ← Real.rpow_mul hb.le,
    div_mul_cancel₀ _ hp0.ne', Real.rpow_neg_one]
  have hu : |u (heightScale N b • x)| ^ p = |w (heightScale N b • x)| :=
    by
      change |(|w (heightScale N b • x)| ^ (1/p))| ^ p = |w (heightScale N b • x)|
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
  change b⁻¹ * |u (heightScale N b • x)| ^ p = f x
  rw [hu]
  change b⁻¹ * |b * f ((heightScale N b)⁻¹ • (heightScale N b • x))| = _
  rw [smul_smul, inv_mul_cancel₀ hScale.ne', one_smul, abs_mul, abs_of_pos hb,
    abs_of_nonneg hx, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

theorem hscale_injective_class {N : ℕ} {p b c : ℝ} (hN : 1 ≤ N) (hp : 2 < p)
    (hb : 0 < b) (hc : 0 < c) {f g : Profile N}
    (hf : DensityClass N (2/p) f) (hg : DensityClass N (2/p) g)
    (he : hscale b f =ᵐ[volume] hscale c g) :
    f =ᵐ[volume] g := by
  have hml := localLq_congr_ae he (2/p)
  rw [hscale_local hN hb, hscale_local hN hc, hf.moment_m, hg.moment_m, mul_one, mul_one] at hml
  have hne : 2/p - 2 ≠ 0 := by
    have hp0 : 0 < p := by linarith
    have hh := (div_lt_one hp0).mpr hp
    linarith
  have hbc : b = c := Real.rpow_left_injOn hne hb.le hc.le hml
  subst c
  have hS : 0 < heightScale N b := heightScale_pos hb
  have hpull := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space N)) hS.ne').ae_eq_comp he
  filter_upwards [hpull] with x hx
  change b*f ((heightScale N b)⁻¹ • ((heightScale N b) • x)) =
    b*g ((heightScale N b)⁻¹ • ((heightScale N b) • x)) at hx
  simp only [smul_smul, inv_mul_cancel₀ hS.ne',one_smul] at hx
  exact mul_left_cancel₀ hb.ne' hx

end Height033
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033

theorem integral_eq_localOne {N : ℕ} {w : Profile N} (hw : NonnegativeAE w) :
    (∫ x, w x) = localLq 1 w := by
  unfold localLq
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  simp [absPow, abs_of_nonneg hx]

theorem Field.raw {N : ℕ} {p : ℝ} {w : Profile N} (hw : Field p w) (hp : 1 < p) :
    Selection033.Raw p w :=
  ⟨hw.nonnegative,hw.lm,hw.l2,
    partial_moment_pos (zero_lt_one.trans hp) hw.nonnegative hw.lm hw.l2 hw.unit,
    zero_lt_one.trans_eq hw.unit.symm,hw.near⟩

theorem Field.profit_eq {N : ℕ} {p : ℝ} {w : Profile N} (hw : Field p w) :
    profit p w = criticalForm w / massL2 w +
      (Real.log (massL2 w) - p * Real.log (localLq (2/p) w)) / ((N:ℝ)*(p-1)) := by
  unfold profit
  rw [hw.unit, Real.log_one, div_one, zero_sub, sub_eq_add_neg, neg_div]
  ring
end Height033
end
end

end Tf55Prior041

-- Adapted from lean/Conjectures/Tfc/Tf041/Profiles.lean by @kamyururi (bc30d7a98, Apache-2.0).
-- Relocated the module and namespace to keep the proof package self-contained.
